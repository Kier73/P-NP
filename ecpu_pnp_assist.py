#!/usr/bin/env python3
"""ecpu_pnp_assist.py — Eccentric Proof-Carrying Bridge between P-NP-main and E-CPU-main.

Treats P-NP-main's Node.js multi-route SAT/RUP/#SAT engines (resolve_pnp.js,
SG-013 transition.js) as untrusted external synthesizers, while E-CPU-main's
HeadlessOS + VirtualLayerRuntime + HypervisorPolicy executes independent, pure,
capability-gated verifiers before admitting any witness, optimality proof,
control word, or trajectory count.

Capabilities:
  1. Scaled Proof-Carrying Intention Sufficiency (breaks E-CPU's K<=12 brute-force cap)
  2. Inverse INTENT-001 Moore Quotient Control Synthesis & RUP Unreachability Proofs
  3. Long-Horizon INTENT-001 Trajectory Counting via SG-013 Modular Matrix Jumps
  4. E-CPU HeadlessOS / VirtualLayerRuntime Pure Verification Operators
"""

from __future__ import annotations

from dataclasses import dataclass
import json
from pathlib import Path
import subprocess
import sys
from typing import Any, Mapping, Sequence

ROOT = Path(__file__).resolve().parent
ECPU_ROOT = ROOT / "E-CPU-main"
if str(ECPU_ROOT) not in sys.path:
    sys.path.insert(0, str(ECPU_ROOT))

from mailcpu import (  # noqa: E402
    Capability,
    HeadlessOS,
    HypervisorAction,
    LexicalDecisionModel,
    OperatorRegistry,
    OperatorSpec,
    SystemIdentity,
    SystemSeed,
    SystemSeedEnvelope,
    VirtualBudget,
    VirtualGroundRef,
    VirtualLayerRuntime,
    VirtualLayerWorkload,
    VirtualOperatorRef,
)
from mailcpu.intention_formed_fabric import FiniteObserverLaw, FormedObserverMachine, form_observer_machine  # noqa: E402
from mailcpu.intention_sufficiency import (  # noqa: E402
    FiniteGround,
    FiniteState,
    MeasurementCapability,
    SufficiencyRefused,
    _bytes as _ecpu_bytes,
    _name as _ecpu_name,
    plan_sufficiency,
)


# ---------------------------------------------------------------------------
# Pure Python Verifiers (executed inside E-CPU VirtualLayerRuntime Hypervisor)
# ---------------------------------------------------------------------------

def verify_cnf_witness_pure(cnf: Mapping[str, Any], witness: Sequence[int]) -> bool:
    """Independently check a SAT witness against every original CNF clause."""
    n = cnf["n"]
    if type(witness) not in (list, tuple) or len(witness) != n:
        return False
    if any(type(b) is not int or b not in (0, 1) for b in witness):
        return False
    for clause in cnf["clauses"]:
        if not any(witness[abs(lit) - 1] == (1 if lit > 0 else 0) for lit in clause):
            return False
    return True


def verify_rup_proof_pure(cnf: Mapping[str, Any], rows: Sequence[Sequence[int]]) -> bool:
    """Independent pure-Python two-watched-literal RUP verifier inside E-CPU."""
    n = cnf["n"]
    if not isinstance(rows, (list, tuple)) or not rows or len(rows[-1]) != 0:
        return False

    def canon(c: Sequence[int]) -> tuple[int, ...]:
        return tuple(sorted(set(c)))

    watch: list[list[int]] = [[] for _ in range(2 * n + 1)]
    clauses: list[tuple[tuple[int, ...], list[int]]] = []
    units: list[int] = []
    empty = False

    def add_clause(c: tuple[int, ...]) -> None:
        nonlocal empty
        if any(-lit in c for lit in c):
            return
        if not c:
            empty = True
            return
        if len(c) == 1:
            units.append(c[0])
            return
        cid = len(clauses)
        clauses.append((c, [0, 1]))
        watch[c[0] + n].append(cid)
        watch[c[1] + n].append(cid)

    for raw in cnf["clauses"]:
        add_clause(canon(raw))

    def is_rup(c: tuple[int, ...]) -> bool:
        if empty:
            return True
        assign = [-1] * (n + 1)
        queue: list[int] = []

        def put(lit: int) -> bool:
            v = abs(lit)
            b = 1 if lit > 0 else 0
            if assign[v] >= 0:
                return assign[v] == b
            assign[v] = b
            queue.append(lit)
            return True

        def val(lit: int) -> int:
            av = assign[abs(lit)]
            if av < 0:
                return -1
            return 1 if av == (1 if lit > 0 else 0) else 0

        for lit in c:
            if not put(-lit):
                return True
        for lit in units:
            if not put(lit):
                return True

        for q_lit in queue:
            neg = -q_lit
            bucket = watch[neg + n]
            k = 0
            while k < len(bucket):
                cid = bucket[k]
                cl, wpos = clauses[cid]
                b = 0 if cl[wpos[0]] == neg else 1
                if cl[wpos[b]] != neg:
                    return False
                other = cl[wpos[1 - b]]
                z = val(other)
                if z == 1:
                    k += 1
                    continue
                rep = -1
                for i, x in enumerate(cl):
                    if i != wpos[0] and i != wpos[1] and val(x) != 0:
                        rep = i
                        break
                if rep >= 0:
                    wpos[b] = rep
                    bucket[k] = bucket[-1]
                    bucket.pop()
                    watch[cl[rep] + n].append(cid)
                    continue
                if z == 0 or not put(other):
                    return True
                k += 1
        return False

    for raw_row in rows:
        if type(raw_row) not in (list, tuple):
            return False
        c = canon(raw_row)
        if list(c) != list(raw_row) or any(-lit in c for lit in c):
            return False
        if not is_rup(c):
            return False
        add_clause(c)
    return empty


@dataclass
class VerifierFabric:
    os_inst: HeadlessOS
    identity: SystemIdentity
    ground: VirtualGroundRef
    runtime: VirtualLayerRuntime
    pid: int
    step_counter: int = 0

    def next_step(self) -> int:
        self.step_counter += 1
        return self.step_counter


def build_ecpu_verifier_fabric() -> VerifierFabric:
    """Create a real E-CPU HeadlessOS + VirtualLayerRuntime hosting pure P-NP verifiers."""
    os_inst = HeadlessOS()
    os_inst.hypervisor.classifier = LexicalDecisionModel()
    identity = SystemIdentity("ecpu-pnp-verifier-fabric", 1)
    seed = SystemSeed.from_system(os_inst)
    envelope = SystemSeedEnvelope(identity, "executor", "virtual-layer", seed)
    admission = os_inst.seed_admission.admit(envelope)
    if not admission.accepted:
        raise RuntimeError("HeadlessOS refused seed admission")
    ground = VirtualGroundRef.from_envelope(envelope)

    registry = OperatorRegistry()
    registry.register(
        OperatorSpec(
            operator_id="pnp.verify_sat_witness",
            version=1,
            description="Independently verify a 3-CNF SAT witness inside E-CPU",
            input_kind="object",
            output_kind="boolean",
            substrates=("cpu",),
            required_rights=frozenset({"compute"}),
            base_energy=4,
            energy_per_byte=0,
            max_input_bytes=2 * 1024 * 1024,
            max_output_bytes=64,
            deterministic=True,
            effect_mode="pure",
        ),
        lambda value, _wl: verify_cnf_witness_pure(value["cnf"], value["witness"]),
    )
    registry.register(
        OperatorSpec(
            operator_id="pnp.verify_rup_proof",
            version=1,
            description="Independently replay a RUP UNSAT proof inside E-CPU",
            input_kind="object",
            output_kind="boolean",
            substrates=("cpu",),
            required_rights=frozenset({"compute"}),
            base_energy=8,
            energy_per_byte=0,
            max_input_bytes=4 * 1024 * 1024,
            max_output_bytes=64,
            deterministic=True,
            effect_mode="pure",
        ),
        lambda value, _wl: verify_rup_proof_pure(value["cnf"], value["proof"]),
    )

    runtime = VirtualLayerRuntime(registry, "ecpu-local-node", frozenset({"cpu"}))
    pid = os_inst.environment.kernel.spawn(
        "pnp-verifier-worker",
        capabilities=(Capability("/virtual-layer/operators", frozenset({"compute"})),),
        parent_pid=os_inst.environment.init_pid,
    )
    return VerifierFabric(os_inst, identity, ground, runtime, pid)


def admit_via_ecpu_hypervisor(fabric: VerifierFabric, operator_id: str, payload: dict[str, Any], step: int | None = None) -> bool:
    """Execute a pure verification operator through E-CPU's Hypervisor & journal."""
    seq = fabric.next_step() if step is None else step
    workload = VirtualLayerWorkload(
        workload_id=f"pnp-verify-{seq}",
        system=fabric.identity,
        ground=fabric.ground,
        intention={"goal": {"verify": operator_id}},
        operators=(VirtualOperatorRef(operator_id, 1, "cpu"),),
        input_value=payload,
        budget=VirtualBudget(max_energy=500000, max_bytes=4 * 1024 * 1024, max_virtual_ticks=10000),
        logical_time=100 + seq,
        eligible_nodes=("ecpu-local-node",),
        max_hops=2,
    )
    res = fabric.runtime.execute_operator(
        fabric.os_inst, fabric.pid, "pnp-bridge", "virtual-layer", seq, workload.logical_time, workload, operator_id
    )
    if res.action is not HypervisorAction.ALLOW or not res.executed:
        raise RuntimeError(f"E-CPU Hypervisor denied verification operator: {res.action}")
    if not fabric.os_inst.environment.kernel.journal.verify():
        raise RuntimeError("E-CPU kernel journal integrity check failed")
    if not isinstance(res.effect, Mapping) or "result" not in res.effect:
        raise RuntimeError(f"Unexpected E-CPU operator effect shape: {res.effect!r}")
    return bool(res.effect["result"] is True)


# ---------------------------------------------------------------------------
# Node.js Untrusted Producer Driver (resolve_pnp.js & SG-013 transition.js)
# ---------------------------------------------------------------------------

def run_pnp_solver(cnf: Mapping[str, Any], *, max_nodes: int = 12000) -> dict[str, Any]:
    """Invoke resolve_pnp.js as an untrusted external producer."""
    script = (
        'const R = require("./resolve_pnp.js");'
        'const inp = JSON.parse(require("fs").readFileSync(0, "utf8"));'
        'const out = R.resolveCNF(inp.cnf, { includeProof: true, requireRupProof: true, maxNodes: inp.maxNodes, restarts: 8, flipsPerRestart: 30000 });'
        'process.stdout.write(JSON.stringify(out));'
    )
    proc = subprocess.run(
        ["node", "-e", script],
        cwd=ROOT,
        input=json.dumps({"cnf": cnf, "maxNodes": max_nodes}),
        text=True,
        capture_output=True,
        check=True,
        timeout=60,
    )
    return json.loads(proc.stdout)


# ---------------------------------------------------------------------------
# 3-CNF Compilation Helpers (Tseitin Wide-OR + Binary Adder Tree + <= B)
# ---------------------------------------------------------------------------

class CnfBuilder:
    def __init__(self, num_vars: int = 0) -> None:
        self.n = num_vars
        self.clauses: list[list[int]] = []
        self._true_var: int | None = None

    def new_var(self) -> int:
        self.n += 1
        return self.n

    def true_lit(self) -> int:
        if self._true_var is None:
            self._true_var = self.new_var()
            self.clauses.append([self._true_var])
        return self._true_var

    def add_clause(self, lits: Sequence[int]) -> None:
        self.clauses.append(list(lits))

    def add_wide_or(self, lits: Sequence[int]) -> None:
        """Tseitin-split an arbitrary disjunction into exact width <= 3 clauses."""
        lits = list(lits)
        if len(lits) <= 3:
            self.clauses.append(lits)
            return
        cur = self.new_var()
        self.clauses.append([lits[0], lits[1], cur])
        # Wait: (lits[0] v lits[1] v cur) & (-cur v ...):
        # We want: if lits[0]=0 & lits[1]=0 => cur=1 => rest must hold!
        # Wait: standard chain: (a v b v cur) & (-cur v c v cur2) & ... & (-cur_last v y v z)
        # Note: setting cur=0 satisfies the tail; setting cur=1 satisfies [a, b, cur] only if forced!
        # Even simpler exact 3-CNF split:
        # [l0, l1, z1], [-z1, l2, z2], ..., [-z_{m-1}, l_{k-2}, l_{k-1}]
        prev = cur
        for j in range(2, len(lits) - 2):
            nxt = self.new_var()
            self.clauses.append([-prev, lits[j], nxt])
            prev = nxt
        self.clauses.append([-prev, lits[-2], lits[-1]])

    def add_xor2(self, x: int, y: int) -> int:
        s = self.new_var()
        self.clauses.extend([[-x, -y, -s], [x, y, -s], [-x, y, s], [x, -y, s]])
        return s

    def add_and2(self, x: int, y: int) -> int:
        z = self.new_var()
        self.clauses.extend([[-x, -y, z], [x, -z], [y, -z]])
        return z

    def full_adder(self, x: int, y: int, cin: int) -> tuple[int, int]:
        p = self.add_xor2(x, y)
        s = self.add_xor2(p, cin)
        c = self.new_var()
        self.clauses.extend([
            [-x, -y, c], [-x, -cin, c], [-y, -cin, c],
            [x, y, -c], [x, cin, -c], [y, cin, -c],
        ])
        return s, c

    def add_weighted_le_bound(self, var_lits: Sequence[int], weights: Sequence[int], bound: int) -> None:
        """Exact 3-CNF encoding of sum_k weights[k] * var_lits[k] <= bound."""
        if bound < 0:
            self.clauses.append([])
            return
        max_sum = sum(weights)
        if bound >= max_sum:
            return
        beta = max(1, max_sum.bit_length(), bound.bit_length())
        t_lit = self.true_lit()
        f_lit = -t_lit

        # Represent each weighted term as a beta-bit vector
        terms: list[list[int]] = []
        for v, w in zip(var_lits, weights):
            if w == 0:
                continue
            terms.append([v if ((w >> b) & 1) else f_lit for b in range(beta)])

        if not terms:
            return

        # Pairwise tree addition of beta-bit numbers without overflow
        while len(terms) > 1:
            nxt_terms: list[list[int]] = []
            for i in range(0, len(terms), 2):
                if i + 1 == len(terms):
                    nxt_terms.append(terms[i])
                    continue
                A, B = terms[i], terms[i + 1]
                S: list[int] = []
                carry = f_lit
                for b in range(beta):
                    if b == 0:
                        s_b = self.add_xor2(A[0], B[0])
                        carry = self.add_and2(A[0], B[0])
                    else:
                        s_b, carry = self.full_adder(A[b], B[b], carry)
                    S.append(s_b)
                # Forbid overflow beyond beta bits (since bound < 2^beta)
                self.clauses.append([-carry])
                nxt_terms.append(S)
            terms = nxt_terms

        S = terms[0]
        # Comparator S <= bound from MSB (beta-1) down to LSB (0)
        eq_above = t_lit
        for b in range(beta - 1, -1, -1):
            bit_b = (bound >> b) & 1
            if bit_b == 0:
                self.clauses.append([-eq_above, -S[b]])
                # eq_next is identical to eq_above because S[b] is forced 0 when eq_above=1
            else:
                eq_next = self.add_and2(eq_above, S[b])
                eq_above = eq_next

    def to_cnf(self) -> dict[str, Any]:
        return {"kind": "cnf", "n": self.n, "clauses": self.clauses}


# ---------------------------------------------------------------------------
# Capability 1: Scaled Proof-Carrying Intention Sufficiency (beyond E-CPU K<=12)
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class ScaledFiniteState:
    """Canonical finite-state row without E-CPU's _MAX_CAPABILITIES=12 ceiling."""

    state_id: str
    public_json: bytes
    target_json: bytes
    feature_json: tuple[tuple[str, bytes], ...]

    @classmethod
    def create(cls, state_id: str, public: Any, target: Any, features: Mapping[str, Any]) -> "ScaledFiniteState":
        _ecpu_name(state_id, "state id")
        if not isinstance(features, Mapping) or not features:
            raise SufficiencyRefused("scaled finite state requires a non-empty feature mapping")
        pairs = tuple(sorted((_ecpu_name(k, "feature"), _ecpu_bytes(v)) for k, v in features.items()))
        return cls(state_id, _ecpu_bytes(public), _ecpu_bytes(target), pairs)

    @property
    def features(self) -> dict[str, bytes]:
        return dict(self.feature_json)


def solve_scaled_sufficiency(
    states: Sequence[FiniteState | ScaledFiniteState],
    public_value: Any,
    offers: Sequence[MeasurementCapability],
    *,
    fabric: Any = None,
) -> dict[str, Any]:
    """Find and E-CPU-certify the EXACT minimum-cost sufficient feature subset.

    Works beyond E-CPU's _MAX_CAPABILITIES=12 brute-force cap via 3-CNF hitting-set
    + exact binary-adder pseudo-Boolean bounds verified inside E-CPU's Hypervisor.
    """
    if fabric is None:
        fabric = build_ecpu_verifier_fabric()

    public_bytes = json.dumps(public_value, ensure_ascii=False, sort_keys=True, separators=(",", ":"), allow_nan=False).encode("utf-8")
    candidates = [s for s in states if s.public_json == public_bytes]
    if not candidates:
        raise SufficiencyRefused("public observation outside finite Ground")

    catalogue = sorted(offers, key=lambda c: c.feature_id)
    K = len(catalogue)
    names = [c.feature_id for c in catalogue]
    costs = [c.cost_units for c in catalogue]

    # Build distinguishing pair hitting sets (subsuming duplicates for compactness)
    hitting_sets: set[tuple[int, ...]] = set()
    for i in range(len(candidates)):
        for j in range(i + 1, len(candidates)):
            if candidates[i].target_json == candidates[j].target_json:
                continue
            diff = tuple(
                k + 1 for k, name in enumerate(names)
                if candidates[i].features[name] != candidates[j].features[name]
            )
            if not diff:
                return {
                    "status": "REFUSE",
                    "selected_features": [],
                    "declared_cost_units": 0,
                    "counterexample_state_ids": [candidates[i].state_id, candidates[j].state_id],
                    "candidate_count": len(candidates),
                }
            hitting_sets.add(diff)

    if not hitting_sets:
        return {
            "status": "READY",
            "selected_features": [],
            "declared_cost_units": 0,
            "ready_result": json.loads(candidates[0].target_json.decode("utf-8")),
            "candidate_count": len(candidates),
            "ecpu_verified": True,
        }

    # Remove non-minimal supersets among hitting_sets for tighter CNF
    ordered_hs = sorted(hitting_sets, key=len)
    minimal_hs: list[tuple[int, ...]] = []
    min_sets: list[set[int]] = []
    for h in ordered_hs:
        hs = set(h)
        if any(ms.issubset(hs) for ms in min_sets):
            continue
        minimal_hs.append(h)
        min_sets.append(hs)

    def build_budget_cnf(bound: int) -> dict[str, Any]:
        cb = CnfBuilder(K)
        for h in minimal_hs:
            cb.add_wide_or(h)
        cb.add_weighted_le_bound(list(range(1, K + 1)), costs, bound)
        return cb.to_cnf()

    # Binary search over total cost [0, sum(costs)] with E-CPU Hypervisor verification at each step!
    lo, hi = 0, sum(costs)
    best_witness: list[int] | None = None
    best_cost = hi + 1
    best_cnf: dict[str, Any] | None = None

    # First verify feasibility at hi (every feature allowed)
    while lo <= hi:
        mid = (lo + hi) // 2
        cnf = build_budget_cnf(mid)
        res = run_pnp_solver(cnf)
        if res["status"] == "SAT":
            ok = admit_via_ecpu_hypervisor(fabric, "pnp.verify_sat_witness", {"cnf": cnf, "witness": res["witness"]})
            if not ok:
                raise RuntimeError("E-CPU rejected SAT witness")
            chosen = res["witness"][:K]
            actual_cost = sum(c for b, c in zip(chosen, costs) if b == 1)
            best_witness = chosen
            best_cost = actual_cost
            best_cnf = cnf
            hi = actual_cost - 1
        elif res["status"] == "UNSAT":
            ok = admit_via_ecpu_hypervisor(fabric, "pnp.verify_rup_proof", {"cnf": cnf, "proof": res["proof"]})
            if not ok:
                raise RuntimeError("E-CPU rejected RUP proof")
            lo = mid + 1
        else:
            raise RuntimeError(f"Solver returned UNKNOWN at bound {mid}")

    assert best_witness is not None and best_cnf is not None
    selected = [names[k] for k in range(K) if best_witness[k] == 1]

    # Also certify strict optimality (cost <= best_cost - 1 is UNSAT) with an explicit RUP proof
    optimality_rup_verified = True
    if best_cost > 0:
        opt_cnf = build_budget_cnf(best_cost - 1)
        opt_res = run_pnp_solver(opt_cnf)
        if opt_res["status"] != "UNSAT":
            raise RuntimeError("Optimality proof failed!")
        optimality_rup_verified = admit_via_ecpu_hypervisor(
            fabric, "pnp.verify_rup_proof", {"cnf": opt_cnf, "proof": opt_res["proof"]}
        )

    # Independent state-fiber check across all candidate rows
    seen: dict[tuple[bytes, ...], bytes] = {}
    for row in candidates:
        key = tuple(row.features[name] for name in selected)
        if key in seen and seen[key] != row.target_json:
            raise RuntimeError("Selected features fail sufficiency check!")
        seen[key] = row.target_json

    return {
        "status": "MEASURE",
        "selected_features": selected,
        "declared_cost_units": best_cost,
        "candidate_count": len(candidates),
        "num_features": K,
        "minimal_pair_constraints": len(minimal_hs),
        "ecpu_sat_verified": True,
        "ecpu_optimality_rup_verified": optimality_rup_verified,
    }


# ---------------------------------------------------------------------------
# Capability 2: Inverse INTENT-001 Moore Quotient Control Synthesis
# ---------------------------------------------------------------------------

def synthesize_observer_word(
    source: FiniteObserverLaw,
    fields: Sequence[str],
    initial_state: str,
    target_observation: Mapping[str, Any],
    horizon: int,
    *,
    fabric: Any = None,
) -> dict[str, Any]:
    """Invert E-CPU's formed quotient machine: synthesize a length-horizon action word
    reaching `target_observation`, or emit an E-CPU-verified RUP unreachability proof.
    """
    if fabric is None:
        fabric = build_ecpu_verifier_fabric()

    machine: FormedObserverMachine = form_observer_machine(source, fields)
    m = len(machine.groups)
    A = len(machine.actions)
    q0 = machine.state_groups[source.states.index(initial_state)]
    target_tuple = tuple(target_observation[f] for f in machine.fields)
    goal_states = [q for q in range(m) if machine.outputs[q] == target_tuple]

    cb = CnfBuilder(0)
    s_var = [[cb.new_var() for _ in range(m)] for _ in range(horizon + 1)]
    a_var = [[cb.new_var() for _ in range(A)] for _ in range(horizon)]

    # Initial quotient state
    for q in range(m):
        cb.add_clause([s_var[0][q]] if q == q0 else [-s_var[0][q]])

    for t in range(horizon):
        cb.add_wide_or(a_var[t])
        for i in range(A):
            for j in range(i + 1, A):
                cb.add_clause([-a_var[t][i], -a_var[t][j]])
        for q in range(m):
            for alpha in range(A):
                q_next = machine.transitions[q][alpha]
                cb.add_clause([-s_var[t][q], -a_var[t][alpha], s_var[t + 1][q_next]])
        for q1 in range(m):
            for q2 in range(q1 + 1, m):
                cb.add_clause([-s_var[t + 1][q1], -s_var[t + 1][q2]])

    if not goal_states:
        cb.add_clause([])
    else:
        cb.add_wide_or([s_var[horizon][q] for q in goal_states])

    cnf = cb.to_cnf()
    res = run_pnp_solver(cnf)

    if res["status"] == "SAT":
        ok = admit_via_ecpu_hypervisor(fabric, "pnp.verify_sat_witness", {"cnf": cnf, "witness": res["witness"]})
        if not ok:
            raise RuntimeError("E-CPU refused synthesized word witness")
        w_bits = res["witness"]
        word: list[str] = []
        for t in range(horizon):
            chosen = [machine.actions[alpha] for alpha in range(A) if w_bits[a_var[t][alpha] - 1] == 1]
            assert len(chosen) == 1
            word.append(chosen[0])
        # Independently replay on BOTH E-CPU's FormedObserverMachine and original FiniteObserverLaw!
        q_replay = machine.apply({"initial_state": initial_state, "word": word})
        orig_replay = source.replay(initial_state, word, fields)
        assert q_replay["observation"] == dict(target_observation)
        assert orig_replay == dict(target_observation)
        return {
            "status": "REACHABLE",
            "word": word,
            "quotient_states": m,
            "original_states": len(source.states),
            "observation": orig_replay,
            "ecpu_hypervisor_verified": True,
        }

    if res["status"] == "UNSAT":
        ok = admit_via_ecpu_hypervisor(fabric, "pnp.verify_rup_proof", {"cnf": cnf, "proof": res["proof"]})
        if not ok:
            raise RuntimeError("E-CPU refused unreachability RUP proof")
        return {
            "status": "UNREACHABLE",
            "horizon": horizon,
            "quotient_states": m,
            "original_states": len(source.states),
            "rup_rows": len(res["proof"]),
            "ecpu_hypervisor_verified": True,
        }

    return {"status": "UNKNOWN"}


# ---------------------------------------------------------------------------
# Capability 3: Exact Long-Horizon Trajectory Counting via SG-013 transition.js
# ---------------------------------------------------------------------------

def count_observer_trajectories(
    source: FiniteObserverLaw,
    fields: Sequence[str],
    initial_state: str,
    target_observation: Mapping[str, Any],
    horizon: int | str,
    *,
    modulus: str = "1000000007",
) -> dict[str, Any]:
    """Compile E-CPU's FormedObserverMachine into P-NP SG-013's temporal transition
    Ground and compute exact modular trajectory count at astronomical horizon T!
    """
    machine = form_observer_machine(source, fields)
    m = len(machine.groups)
    A = len(machine.actions)
    if not 2 <= m <= 16 or not 2 <= A <= 16:
        raise ValueError("SG-013 relational domain requires 2 <= |Q|, |A| <= 16")
    q0 = machine.state_groups[source.states.index(initial_state)]
    target_tuple = tuple(target_observation[f] for f in machine.fields)
    goal_states = [q for q in range(m) if machine.outputs[q] == target_tuple]

    # First coordinate varies fastest in SG-012/013 relation tables: index = q_in + m*q_out + m*m*alpha
    cells = [None] * (m * m * A)
    for q_in in range(m):
        for alpha in range(A):
            q_out = machine.transitions[q_in][alpha]
            cells[q_in + m * q_out + m * m * alpha] = "1"

    rel_source = {
        "kind": "relations",
        "domains": [m, m, A],
        "affine": [],
        "factors": [{"scope": [0, 1, 2], "cells": cells}],
    }
    script = (
        'const I = require("./approaches/adaptive-interpreter/src");'
        'const inp = JSON.parse(require("fs").readFileSync(0, "utf8"));'
        'const p = I.prepared.prepare(inp.source, [0, 1], { cells: 65536 });'
        'if (p.status !== "prepared") throw Error("prepare failed");'
        'const t = I.transition.openTransition(inp.source, p.plan, "count-mod", { modulus: inp.modulus });'
        'if (t.status !== "prepared") throw Error("transition open failed");'
        'const q = t.jump(String(inp.horizon));'
        'const ok = I.transition.verifyTransition(inp.source, p.plan, q);'
        'const mod = BigInt(inp.modulus);'
        'const m = inp.m;'
        'let total = 0n;'
        'for (const g of inp.goalStates) {'
        '  total = (total + BigInt(q.timeObservation.matrix[inp.q0][g])) % mod;'
        '}'
        'process.stdout.write(JSON.stringify({ ok, total: total.toString(), q0: inp.q0, goalStates: inp.goalStates }));'
    )
    proc = subprocess.run(
        ["node", "-e", script],
        cwd=ROOT,
        input=json.dumps({
            "source": rel_source,
            "modulus": str(modulus),
            "horizon": str(horizon),
            "m": m,
            "q0": q0,
            "goalStates": goal_states,
        }),
        text=True,
        capture_output=True,
        check=True,
        timeout=30,
    )
    out = json.loads(proc.stdout)
    if not out["ok"]:
        raise RuntimeError("SG-013 transition verifier refused trajectory jump")
    return {
        "quotient_states": m,
        "original_states": len(source.states),
        "horizon": str(horizon),
        "modulus": str(modulus),
        "trajectory_count_mod": out["total"],
        "sg013_verified": True,
    }


# ---------------------------------------------------------------------------
# Capability 4: Minimum Tractable Backdoor Quotient Collapse (2-SAT / Horn)
# ---------------------------------------------------------------------------

def _pure_up_check(n: int, clauses: Sequence[Sequence[int]], forced: Sequence[int]) -> tuple[bool, list[int]]:
    """Run unit propagation on `clauses` plus `forced`; return (conflict, assignment 1..n)."""
    assign = [-1] * (n + 1)
    q: list[int] = []

    def put(lit: int) -> bool:
        v = abs(lit)
        b = 1 if lit > 0 else 0
        if assign[v] != -1:
            return assign[v] == b
        assign[v] = b
        q.append(lit)
        return True

    for lit in forced:
        if not put(lit):
            return True, assign
    for c in clauses:
        if not c:
            return True, assign
        if len(c) == 1 and not put(c[0]):
            return True, assign

    occ: list[list[int]] = [[] for _ in range(2 * n + 1)]
    for cid, c in enumerate(clauses):
        for lit in c:
            occ[lit + n].append(cid)

    head = 0
    while head < len(q):
        false_lit = -q[head]
        head += 1
        for cid in occ[false_lit + n]:
            c = clauses[cid]
            sat = False
            un = 0
            u = 0
            for x in c:
                xv = assign[abs(x)]
                if xv == (1 if x > 0 else 0):
                    sat = True
                    break
                if xv == -1:
                    un += 1
                    u = x
                    if un > 1:
                        break
            if sat:
                continue
            if un == 0:
                return True, assign
            if un == 1 and not put(u):
                return True, assign
    return False, assign


def _solve_2sat_pure(
    n: int, clauses: Sequence[Sequence[int]], forced: Sequence[int]
) -> tuple[str, list[int] | int | None]:
    """Polynomial-time Tarjan 2-SAT solver on residual formula after UP under `forced`.

    Returns ("SAT", full_witness) or ("UNSAT", conflict_var_or_None).
    """
    conflict, assign = _pure_up_check(n, clauses, forced)
    if conflict:
        return "UNSAT", None

    # Build implication graph over 2*n nodes: 2*(v-1) for +v, 2*(v-1)+1 for -v
    adj: list[list[int]] = [[] for _ in range(2 * n)]
    for c in clauses:
        rem: list[int] = []
        sat = False
        for lit in c:
            av = assign[abs(lit)]
            if av == (1 if lit > 0 else 0):
                sat = True
                break
            if av == -1:
                rem.append(lit)
        if sat:
            continue
        if len(rem) == 0:
            return "UNSAT", None
        if len(rem) == 1:
            u = rem[0]
            node_u = 2 * (abs(u) - 1) + (0 if u > 0 else 1)
            adj[node_u ^ 1].append(node_u)
        elif len(rem) == 2:
            u, w = rem[0], rem[1]
            nu = 2 * (abs(u) - 1) + (0 if u > 0 else 1)
            nw = 2 * (abs(w) - 1) + (0 if w > 0 else 1)
            adj[nu ^ 1].append(nw)
            adj[nw ^ 1].append(nu)
        else:
            raise ValueError("Residual clause exceeds 2-SAT width under chosen backdoor")

    # Iterative Tarjan SCC (avoids Python recursion limit on large n)
    idx_counter = 0
    indices = [-1] * (2 * n)
    lowlink = [0] * (2 * n)
    on_stack = [False] * (2 * n)
    tarjan_stk: list[int] = []
    comp = [-1] * (2 * n)
    comp_count = 0

    for start in range(2 * n):
        if indices[start] != -1:
            continue
        call_stk: list[tuple[int, int]] = [(start, 0)]
        indices[start] = lowlink[start] = idx_counter
        idx_counter += 1
        on_stack[start] = True
        tarjan_stk.append(start)
        while call_stk:
            u, pos = call_stk[-1]
            if pos < len(adj[u]):
                w = adj[u][pos]
                call_stk[-1] = (u, pos + 1)
                if indices[w] == -1:
                    indices[w] = lowlink[w] = idx_counter
                    idx_counter += 1
                    on_stack[w] = True
                    tarjan_stk.append(w)
                    call_stk.append((w, 0))
                elif on_stack[w] and indices[w] < lowlink[u]:
                    lowlink[u] = indices[w]
            else:
                call_stk.pop()
                if call_stk:
                    parent = call_stk[-1][0]
                    if lowlink[u] < lowlink[parent]:
                        lowlink[parent] = lowlink[u]
                if lowlink[u] == indices[u]:
                    while True:
                        w = tarjan_stk.pop()
                        on_stack[w] = False
                        comp[w] = comp_count
                        if w == u:
                            break
                    comp_count += 1

    for v in range(1, n + 1):
        if comp[2 * (v - 1)] == comp[2 * (v - 1) + 1]:
            return "UNSAT", v

    # In Tarjan, sink SCCs get smaller comp IDs; setting pos if comp[pos] < comp[neg] obeys implications
    witness = [
        assign[v] if assign[v] != -1 else (1 if comp[2 * (v - 1)] < comp[2 * (v - 1) + 1] else 0)
        for v in range(1, n + 1)
    ]
    return "SAT", witness


def _solve_horn_pure(
    n: int, clauses: Sequence[Sequence[int]], forced: Sequence[int]
) -> tuple[str, list[int] | None]:
    """Polynomial-time Horn solver after UP under `forced`.

    Returns ("SAT", full_witness) or ("UNSAT", None).
    """
    conflict, assign = _pure_up_check(n, clauses, forced)
    if conflict:
        return "UNSAT", None
    for c in clauses:
        sat = False
        pos_rem = 0
        for lit in c:
            av = assign[abs(lit)]
            if av == (1 if lit > 0 else 0):
                sat = True
                break
            if av == -1 and lit > 0:
                pos_rem += 1
        if not sat and pos_rem > 1:
            raise ValueError("Residual clause violates Horn condition under chosen backdoor")
    witness = [assign[v] if assign[v] != -1 else 0 for v in range(1, n + 1)]
    return "SAT", witness


def _find_minimal_backdoor(
    cnf: Mapping[str, Any], target_class: str, fabric: VerifierFabric
) -> tuple[list[int], bool]:
    """Find a provably minimum deletion backdoor via E-CPU-verified CNF optimization."""
    n = cnf["n"]
    clauses = cnf["clauses"]
    hitting_clauses: set[tuple[int, ...]] = set()
    for raw in clauses:
        c = sorted(set(raw))
        if any(-l in c for l in c):
            continue
        if target_class == "2sat":
            if len(c) >= 3:
                vs = sorted({abs(l) for l in c})
                if len(vs) <= 2:
                    continue
                if len(vs) == 3:
                    hitting_clauses.add(tuple(vs))
                else:
                    from itertools import combinations
                    for sub in combinations(vs, 3):
                        hitting_clauses.add(sub)
        elif target_class == "horn":
            pos = sorted({l for l in c if l > 0})
            if len(pos) >= 2:
                for i in range(len(pos)):
                    for j in range(i + 1, len(pos)):
                        hitting_clauses.add((pos[i], pos[j]))
        else:
            raise ValueError("target_class must be '2sat' or 'horn'")

    if not hitting_clauses:
        return [], True

    hs_list = sorted(hitting_clauses)
    active_vars = sorted({v for h in hs_list for v in h})
    var_map = {v: i + 1 for i, v in enumerate(active_vars)}
    m_act = len(active_vars)
    # Compute tight greedy upper bound on backdoor size
    remaining = list(hs_list)
    greedy_k = 0
    while remaining:
        counts: dict[int, int] = {}
        for h in remaining:
            for v in h:
                counts[v] = counts.get(v, 0) + 1
        best_v = max(counts, key=lambda v: (counts[v], -v))
        greedy_k += 1
        remaining = [h for h in remaining if best_v not in h]

    def build_k_cnf(bound: int) -> dict[str, Any]:
        cb = CnfBuilder(m_act)
        for h in hs_list:
            cb.add_wide_or([var_map[v] for v in h])
        cb.add_weighted_le_bound(list(range(1, m_act + 1)), [1] * m_act, bound)
        return cb.to_cnf()

    lo, hi = 1, greedy_k
    best_vars: list[int] | None = None
    best_k = hi + 1
    while lo <= hi:
        mid = (lo + hi) // 2
        k_cnf = build_k_cnf(mid)
        res = run_pnp_solver(k_cnf)
        if res["status"] == "SAT":
            if not admit_via_ecpu_hypervisor(fabric, "pnp.verify_sat_witness", {"cnf": k_cnf, "witness": res["witness"]}):
                raise RuntimeError("E-CPU rejected backdoor witness")
            chosen = [active_vars[idx] for idx in range(m_act) if res["witness"][idx] == 1]
            best_vars = chosen
            best_k = len(chosen)
            hi = best_k - 1
        elif res["status"] == "UNSAT":
            if not admit_via_ecpu_hypervisor(fabric, "pnp.verify_rup_proof", {"cnf": k_cnf, "proof": res["proof"]}):
                raise RuntimeError("E-CPU rejected backdoor lower-bound RUP proof")
            lo = mid + 1
        else:
            raise RuntimeError(f"Backdoor search returned UNKNOWN at k={mid}")

    assert best_vars is not None
    minimality_rup = True
    if best_k > 1:
        opt_cnf = build_k_cnf(best_k - 1)
        opt_res = run_pnp_solver(opt_cnf)
        if opt_res["status"] != "UNSAT":
            raise RuntimeError("Backdoor minimality UNSAT check failed")
        minimality_rup = admit_via_ecpu_hypervisor(
            fabric, "pnp.verify_rup_proof", {"cnf": opt_cnf, "proof": opt_res["proof"]}
        )
    return best_vars, minimality_rup


def solve_backdoor_quotient(
    cnf: Mapping[str, Any],
    *,
    target_class: str = "2sat",
    max_backdoor_size: int = 12,
    fabric: VerifierFabric | None = None,
) -> dict[str, Any]:
    """Collapse an NP CNF via an E-CPU-certified minimum backdoor B* into 2^|B*| P-time fibers.

    Certifies:
      - Minimality of |B*| via RUP inside E-CPU Hypervisor
      - On SAT: full witness verified by pnp.verify_sat_witness
      - On UNSAT: compact <= 3*2^|B*| tree RUP proof verified by pnp.verify_rup_proof
    """
    if fabric is None:
        fabric = build_ecpu_verifier_fabric()

    n = cnf["n"]
    clauses = cnf["clauses"]
    backdoor, min_rup = _find_minimal_backdoor(cnf, target_class, fabric)
    if len(backdoor) > max_backdoor_size:
        raise ValueError(f"Minimum backdoor size {len(backdoor)} exceeds max_backdoor_size={max_backdoor_size}")

    proof_rows: list[list[int]] = []
    seen_rows: set[tuple[int, ...]] = set()
    leaves_explored = 0

    def emit_row(raw: Sequence[int]) -> None:
        r = sorted(set(raw))
        if any(-x in r for x in r):
            return
        key = tuple(r)
        if key not in seen_rows:
            seen_rows.add(key)
            proof_rows.append(r)

    def explore(depth: int, prefix: list[int]) -> tuple[str, list[int] | None]:
        nonlocal leaves_explored
        prefix_clause = [-lit for lit in prefix]
        if depth == len(backdoor):
            leaves_explored += 1
            if target_class == "2sat":
                st, payload = _solve_2sat_pure(n, clauses, prefix)
                if st == "SAT":
                    return "SAT", payload  # type: ignore[return-value]
                if payload is not None:
                    emit_row(prefix_clause + [-int(payload)])
                emit_row(prefix_clause)
                return "UNSAT", None
            st, payload = _solve_horn_pure(n, clauses, prefix)
            if st == "SAT":
                return "SAT", payload
            emit_row(prefix_clause)
            return "UNSAT", None

        # Early unit-propagation pruning before splitting deeper on backdoor
        if depth > 0:
            conflict, _ = _pure_up_check(n, clauses, prefix)
            if conflict:
                leaves_explored += 1
                emit_row(prefix_clause)
                return "UNSAT", None

        v = backdoor[depth]
        st_t, w_t = explore(depth + 1, prefix + [v])
        if st_t == "SAT":
            return "SAT", w_t
        st_f, w_f = explore(depth + 1, prefix + [-v])
        if st_f == "SAT":
            return "SAT", w_f
        emit_row(prefix_clause)
        return "UNSAT", None

    status, witness = explore(0, [])
    if status == "SAT":
        assert witness is not None
        ok = admit_via_ecpu_hypervisor(fabric, "pnp.verify_sat_witness", {"cnf": cnf, "witness": witness})
        if not ok:
            raise RuntimeError("E-CPU rejected backdoor quotient SAT witness")
        return {
            "status": "SAT",
            "target_class": target_class,
            "backdoor_vars": backdoor,
            "backdoor_size": len(backdoor),
            "leaves_explored": leaves_explored,
            "witness": witness,
            "ecpu_hypervisor_verified": True,
            "ecpu_backdoor_minimality_rup": min_rup,
        }

    ok = admit_via_ecpu_hypervisor(fabric, "pnp.verify_rup_proof", {"cnf": cnf, "proof": proof_rows})
    if not ok:
        raise RuntimeError("E-CPU rejected backdoor quotient RUP proof")
    return {
        "status": "UNSAT",
        "target_class": target_class,
        "backdoor_vars": backdoor,
        "backdoor_size": len(backdoor),
        "leaves_explored": leaves_explored,
        "rup_rows": len(proof_rows),
        "ecpu_hypervisor_verified": True,
        "ecpu_backdoor_minimality_rup": min_rup,
    }


# ---------------------------------------------------------------------------
# Capability 5: 1-WL Moore Variable/Clause Symmetry Quotient Analyzer
# ---------------------------------------------------------------------------

def analyze_cnf_quotient_shape(cnf: Mapping[str, Any]) -> dict[str, Any]:
    """Compute exact 1-WL symmetry orbits, defect counts, and verified variable involutions."""
    n = cnf["n"]
    clauses = cnf["clauses"]
    canon_set = frozenset(tuple(sorted(set(c))) for c in clauses if not any(-l in c for l in c))

    two_sat_defects = sum(1 for c in canon_set if len(c) >= 3)
    horn_defects = sum(1 for c in canon_set if sum(1 for l in c if l > 0) > 1)

    # Iterative 1-WL Moore color refinement over signed variable degrees
    colors = [1] * (n + 1)
    clause_sigs: list[tuple[int, ...]] = [tuple(c) for c in canon_set]
    for _ in range(n + 2):
        # First compute clause colors from sorted endpoint (var_color, sign)
        v_pos: list[list[int]] = [[] for _ in range(n + 1)]
        v_neg: list[list[int]] = [[] for _ in range(n + 1)]
        for c in clause_sigs:
            c_col = hash((len(c), tuple(sorted((colors[abs(l)], l > 0) for l in c))))
            for l in c:
                if l > 0:
                    v_pos[l].append(c_col)
                else:
                    v_neg[-l].append(c_col)
        new_sigs = [
            (colors[v], tuple(sorted(v_pos[v])), tuple(sorted(v_neg[v])))
            for v in range(1, n + 1)
        ]
        palette: dict[Any, int] = {}
        next_colors = [0] * (n + 1)
        for idx, sig in enumerate(new_sigs, start=1):
            if sig not in palette:
                palette[sig] = len(palette) + 1
            next_colors[idx] = palette[sig]
        if next_colors == colors:
            break
        colors = next_colors

    orbits_map: dict[int, list[int]] = {}
    for v in range(1, n + 1):
        orbits_map.setdefault(colors[v], []).append(v)
    non_trivial_orbits = [vs for vs in orbits_map.values() if len(vs) > 1]

    # Explicitly verify exact swap involutions (u <-> v) inside small 1-WL orbits
    verified_swaps: list[tuple[int, int]] = []
    for orbit in non_trivial_orbits:
        if len(orbit) > 32:
            continue
        for i in range(len(orbit)):
            u = orbit[i]
            for j in range(i + 1, len(orbit)):
                v = orbit[j]
                mapped = frozenset(
                    tuple(sorted(
                        (v if abs(l) == u else (u if abs(l) == v else abs(l))) * (1 if l > 0 else -1)
                        for l in c
                    ))
                    for c in canon_set
                )
                if mapped == canon_set:
                    verified_swaps.append((u, v))
                    break

    return {
        "n": n,
        "m": len(canon_set),
        "wl_orbits": len(orbits_map),
        "nontrivial_orbits": len(non_trivial_orbits),
        "verified_swap_involutions": verified_swaps,
        "two_sat_defect_clauses": two_sat_defects,
        "horn_defect_clauses": horn_defects,
    }


def _demo() -> None:
    fabric = build_ecpu_verifier_fabric()

    print("=== 1. Scaled E-CPU Intention Sufficiency (K=28 features -> beyond K<=12 cap!) ===")
    # 28 features, 80 states: planted 3-feature minimum hitting core of cost 6, vs decoys!
    K = 28
    offers = [
        MeasurementCapability(f"f{k:02d}", "a" * 64, "ecpu-sensor", 2 if k in (3, 11, 24) else (3 + (k % 5)))
        for k in range(K)
    ]
    rows: list[ScaledFiniteState] = []
    for idx in range(80):
        feats = {f"f{k:02d}": ((idx * (k + 1) + k) // 3) & 1 for k in range(K)}
        b3, b11, b24 = (idx >> 0) & 1, (idx >> 1) & 1, (idx >> 2) & 1
        feats["f03"], feats["f11"], feats["f24"] = b3, b11, b24
        target = b3 ^ b11 ^ b24
        rows.append(ScaledFiniteState.create(f"s{idx:03d}", 0, target, feats))
    res1 = solve_scaled_sufficiency(rows, 0, offers, fabric=fabric)
    print(" ", res1)

    print("\n=== 2. Inverse E-CPU INTENT-001 Word Synthesis & Unreachability (16 states -> 4 quotient states) ===")
    states = tuple(f"s{i}" for i in range(16))
    actions = ("inc", "dbl")
    fields = ("mod4", "hi")
    transitions = tuple(((i + 1) % 16, (2 * i + 1) % 16) for i in range(16))
    observations = tuple((i % 4, int(i >= 8)) for i in range(16))
    law = FiniteObserverLaw(states, actions, fields, transitions, observations)

    r_sat = synthesize_observer_word(law, ("mod4",), "s0", {"mod4": 3}, 5, fabric=fabric)
    print("  Reachable (horizon=5, goal mod4=3):", r_sat)
    r_unsat = synthesize_observer_word(law, ("mod4",), "s0", {"mod4": 2}, 1, fabric=fabric)
    print("  Unreachable (horizon=1, goal mod4=2):", r_unsat)

    print("\n=== 3. Long-Horizon Trajectory Count via SG-013 Matrix Jump (T = 2^128 + 17) ===")
    r_traj = count_observer_trajectories(law, ("mod4",), "s0", {"mod4": 3}, str((1 << 128) + 17))
    print(" ", r_traj)

    print("\n=== 4. Minimum Backdoor Quotient Collapse (400-var UNSAT -> |B*|=4 P-time 2-SAT fibers) ===")
    # Construct n=400 3-CNF with 4 disjoint 3-clauses forcing |B*| = 4 strictly (provably >= 4 by RUP!)
    # coupled through a 400-variable symmetric 2-SAT implication network.
    bd_clauses: list[list[int]] = []
    # Disjoint 3-clause defects requiring at least 1 variable from each block -> |B*| = 4
    bd_clauses.extend([
        [10, 11, 12],
        [80, 81, 82],
        [170, 171, 172],
        [-310, -311, -312],
    ])
    # Couple variables within each block + symmetric 2-SAT cycle across all 400 vars
    for a, b, c in ((10, 11, 12), (80, 81, 82), (170, 171, 172), (310, 311, 312)):
        bd_clauses.extend([[-a, b], [-b, a], [-b, c], [-c, b]])
    # Link 1..400 in long 2-SAT implication rings preserving involution pairs, making 10 = ~80 = 170 = 310
    for v in range(1, 395, 2):
        bd_clauses.extend([[-v, v + 1], [-(v + 1), v]])
    bd_clauses.extend([
        [10, 80], [-10, -80],
        [80, 170], [-80, -170],
        [-170, 310], [170, -310],
    ])
    cnf400 = {"kind": "cnf", "n": 400, "clauses": bd_clauses}
    res_bd = solve_backdoor_quotient(cnf400, target_class="2sat", fabric=fabric)
    print(" ", {k: v for k, v in res_bd.items() if k != "witness"})
    print("  1-WL Quotient Shape:", analyze_cnf_quotient_shape(cnf400))


if __name__ == "__main__":
    _demo()
