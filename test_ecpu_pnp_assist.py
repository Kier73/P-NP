"""Cross-system pytest suite verifying ecpu_pnp_assist.py against E-CPU-main invariants."""

from __future__ import annotations

import itertools
import json
import sys
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parent
ECPU_ROOT = ROOT / "E-CPU-main"
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))
if str(ECPU_ROOT) not in sys.path:
    sys.path.insert(0, str(ECPU_ROOT))

from ecpu_pnp_assist import (  # noqa: E402
    CnfBuilder,
    ScaledFiniteState,
    admit_via_ecpu_hypervisor,
    analyze_cnf_quotient_shape,
    build_ecpu_verifier_fabric,
    count_observer_trajectories,
    run_pnp_solver,
    solve_backdoor_quotient,
    solve_scaled_sufficiency,
    synthesize_observer_word,
    verify_cnf_witness_pure,
)
from mailcpu import Capability, VirtualBudget, VirtualLayerWorkload, VirtualOperatorRef  # noqa: E402
from mailcpu.intention_formed_fabric import FiniteObserverLaw, form_observer_machine  # noqa: E402
from mailcpu.intention_sufficiency import (  # noqa: E402
    FiniteGround,
    FiniteState,
    MeasurementCapability,
    SufficiencyRefused,
    plan_sufficiency,
)

DIGEST_A = "a" * 64
DIGEST_B = "b" * 64
DIGEST_C = "c" * 64
DIGEST_D = "d" * 64


def _make_16_state_mod4_law() -> FiniteObserverLaw:
    states = tuple(f"s{i}" for i in range(16))
    actions = ("inc", "dbl")
    fields = ("mod4", "hi")
    transitions = tuple(((i + 1) % 16, (2 * i + 1) % 16) for i in range(16))
    observations = tuple((i % 4, int(i >= 8)) for i in range(16))
    return FiniteObserverLaw(states, actions, fields, transitions, observations)


def test_scaled_sufficiency_matches_ecpu_native_plan_ready() -> None:
    offers = [
        MeasurementCapability("f0", DIGEST_A, "p1", 3),
        MeasurementCapability("f1", DIGEST_B, "p1", 5),
    ]
    rows = (
        FiniteState.create("s0", "obs", "same", {"f0": 0, "f1": 1}),
        FiniteState.create("s1", "obs", "same", {"f0": 1, "f1": 0}),
    )
    ground = FiniteGround(DIGEST_A, DIGEST_B, DIGEST_C, DIGEST_D, rows)
    native = plan_sufficiency(ground, "obs", offers, DIGEST_A)
    bridged = solve_scaled_sufficiency(rows, "obs", offers)
    assert native["status"] == "READY"
    assert bridged["status"] == "READY"
    assert bridged["declared_cost_units"] == native["declared_cost_units"] == 0
    assert bridged["ready_result"] == native["ready_result"] == "same"


def test_scaled_sufficiency_matches_ecpu_native_weighted_optimum() -> None:
    # Single expensive feature f0 separates, or cheaper pair (f1, f2) separates for lower cost (2+3=5 < 8).
    offers = [
        MeasurementCapability("f0", DIGEST_A, "p1", 8),
        MeasurementCapability("f1", DIGEST_B, "p1", 2),
        MeasurementCapability("f2", DIGEST_C, "p1", 3),
        MeasurementCapability("f3", DIGEST_D, "p1", 4),
    ]
    rows = (
        FiniteState.create("s0", "pub", "A", {"f0": 0, "f1": 0, "f2": 0, "f3": 0}),
        FiniteState.create("s1", "pub", "B", {"f0": 1, "f1": 1, "f2": 0, "f3": 0}),
        FiniteState.create("s2", "pub", "C", {"f0": 2, "f1": 0, "f2": 1, "f3": 0}),
        FiniteState.create("s3", "pub", "A", {"f0": 0, "f1": 0, "f2": 0, "f3": 1}),
        FiniteState.create("s4", "other", "D", {"f0": 9, "f1": 9, "f2": 9, "f3": 9}),
    )
    ground = FiniteGround(DIGEST_A, DIGEST_B, DIGEST_C, DIGEST_D, rows)
    native = plan_sufficiency(ground, "pub", offers, DIGEST_A)
    bridged = solve_scaled_sufficiency(rows, "pub", offers)

    assert native["status"] == "MEASURE"
    assert bridged["status"] == "MEASURE"
    assert bridged["declared_cost_units"] == native["declared_cost_units"] == 5
    assert set(bridged["selected_features"]) == set(native["selected_features"]) == {"f1", "f2"}
    assert bridged["ecpu_sat_verified"] is True
    assert bridged["ecpu_optimality_rup_verified"] is True


def test_scaled_sufficiency_refuse_and_missing_public() -> None:
    offers = [
        MeasurementCapability("f0", DIGEST_A, "p1", 2),
        MeasurementCapability("f1", DIGEST_B, "p1", 2),
    ]
    rows = (
        FiniteState.create("s0", "pub", "A", {"f0": 1, "f1": 0}),
        FiniteState.create("s1", "pub", "B", {"f0": 1, "f1": 0}),
    )
    ground = FiniteGround(DIGEST_A, DIGEST_B, DIGEST_C, DIGEST_D, rows)
    native = plan_sufficiency(ground, "pub", offers, DIGEST_A)
    bridged = solve_scaled_sufficiency(rows, "pub", offers)
    assert native["status"] == "REFUSE"
    assert bridged["status"] == "REFUSE"
    assert bridged["counterexample_state_ids"] == ["s0", "s1"]

    with pytest.raises(SufficiencyRefused):
        solve_scaled_sufficiency(rows, "missing-pub", offers)


def test_scaled_sufficiency_breaks_k12_cap_with_rup_optimality() -> None:
    # Check K=28 directly breaks native FiniteState._MAX_CAPABILITIES=12
    K = 28
    with pytest.raises(SufficiencyRefused):
        FiniteState.create("too-wide", 0, 0, {f"f{k:02d}": 0 for k in range(K)})

    offers = [
        MeasurementCapability(f"f{k:02d}", DIGEST_A, "ecpu-sensor", 2 if k in (3, 11, 24) else (3 + (k % 5)))
        for k in range(K)
    ]
    rows: list[ScaledFiniteState] = []
    for idx in range(80):
        feats = {f"f{k:02d}": ((idx * (k + 1) + k) // 3) & 1 for k in range(K)}
        b3, b11, b24 = (idx >> 0) & 1, (idx >> 1) & 1, (idx >> 2) & 1
        feats["f03"], feats["f11"], feats["f24"] = b3, b11, b24
        rows.append(ScaledFiniteState.create(f"s{idx:03d}", 0, b3 ^ b11 ^ b24, feats))

    res = solve_scaled_sufficiency(rows, 0, offers)
    assert res["status"] == "MEASURE"
    assert res["num_features"] == 28
    assert res["selected_features"] == ["f03", "f11", "f24"]
    assert res["declared_cost_units"] == 6
    assert res["ecpu_sat_verified"] is True
    assert res["ecpu_optimality_rup_verified"] is True


def test_inverse_observer_word_synthesis_and_nontrivial_unreachability() -> None:
    law = _make_16_state_mod4_law()
    fabric = build_ecpu_verifier_fabric()

    r_sat = synthesize_observer_word(law, ("mod4",), "s0", {"mod4": 3}, 5, fabric=fabric)
    assert r_sat["status"] == "REACHABLE"
    assert len(r_sat["word"]) == 5
    assert r_sat["observation"] == {"mod4": 3}
    assert law.replay("s0", r_sat["word"], ("mod4",)) == {"mod4": 3}
    assert r_sat["ecpu_hypervisor_verified"] is True

    # Build a 4-state directed cycle of period 4 -> from s0 (mod4=0), mod4=3 is UNREACHABLE in 2 steps,
    # and requires multi-step propagation/branching unreachability (not immediate unit-prop).
    cyc_law = FiniteObserverLaw(
        ("q0", "q1", "q2", "q3"),
        ("step0", "step1"),
        ("phase",),
        ((1, 2), (2, 2), (3, 3), (0, 0)),
        ((0,), (1,), (2,), (3,)),
    )
    # From q0 with horizon=2: step 1 goes to {q1, q2}; step 2 goes to {q2, q3, q0}? Wait: q1->q2, q2->q3!
    # Check instead an invariant barrier: odd/even partition trapping q0 in {q0, q1} forever!
    trap_law = FiniteObserverLaw(
        ("q0", "q1", "q2", "q3"),
        ("a", "b"),
        ("zone",),
        ((1, 0), (0, 1), (3, 2), (2, 3)),
        ((0,), (0,), (1,), (1,)),
    )
    # From q0 (zone 0), zone 1 is unreachable at any horizon (test horizon=4 with non-trivial RUP!)
    r_unsat = synthesize_observer_word(trap_law, ("zone",), "q0", {"zone": 1}, 4, fabric=fabric)
    assert r_unsat["status"] == "UNREACHABLE"
    assert r_unsat["ecpu_hypervisor_verified"] is True
    assert r_unsat["rup_rows"] >= 1


def test_sg013_trajectory_count_matches_bruteforce_and_scales_to_2_128() -> None:
    law = _make_16_state_mod4_law()

    for horizon in (1, 3, 4):
        expected = sum(
            1
            for word in itertools.product(law.actions, repeat=horizon)
            if law.replay("s0", word, ("mod4",)) == {"mod4": 3}
        )
        res = count_observer_trajectories(law, ("mod4",), "s0", {"mod4": 3}, horizon)
        assert res["sg013_verified"] is True
        assert int(res["trajectory_count_mod"]) == expected

    # Astronomical horizon T = 2^128 + 17 independently cross-checked via Python exponentiation of quotient matrix
    modulus = 1000000007
    horizon_big = (1 << 128) + 17
    machine = form_observer_machine(law, ("mod4",))
    m = len(machine.groups)
    q0 = machine.state_groups[law.states.index("s0")]
    goal_states = [q for q in range(m) if machine.outputs[q] == (3,)]

    mat = [[0] * m for _ in range(m)]
    for q_in in range(m):
        for q_out in machine.transitions[q_in]:
            mat[q_in][q_out] += 1

    def mat_mul(x: list[list[int]], y: list[list[int]]) -> list[list[int]]:
        return [
            [sum(x[i][k] * y[k][j] for k in range(m)) % modulus for j in range(m)]
            for i in range(m)
        ]

    def mat_pow(base: list[list[int]], exp: int) -> list[list[int]]:
        acc = [[1 if i == j else 0 for j in range(m)] for i in range(m)]
        cur = base
        while exp:
            if exp & 1:
                acc = mat_mul(acc, cur)
            cur = mat_mul(cur, cur)
            exp >>= 1
        return acc

    powered = mat_pow(mat, horizon_big)
    expected_big = sum(powered[q0][g] for g in goal_states) % modulus

    res_big = count_observer_trajectories(law, ("mod4",), "s0", {"mod4": 3}, str(horizon_big), modulus=str(modulus))
    assert res_big["sg013_verified"] is True
    assert int(res_big["trajectory_count_mod"]) == expected_big


def test_ecpu_hypervisor_rejects_forged_witness_forged_rup_and_unauthorized_pid() -> None:
    fabric = build_ecpu_verifier_fabric()

    # 1. Satisfiable 3-CNF (x1 v x2) & (-x1 v -x2): solver gives valid witness, tampered witness MUST fail
    cb_sat = CnfBuilder(2)
    cb_sat.add_clause([1, 2])
    cb_sat.add_clause([-1, -2])
    cnf_sat = cb_sat.to_cnf()
    sol = run_pnp_solver(cnf_sat)
    assert sol["status"] == "SAT"
    assert admit_via_ecpu_hypervisor(fabric, "pnp.verify_sat_witness", {"cnf": cnf_sat, "witness": sol["witness"]}) is True

    # Flip bit 0 and verify it fails if both equal (since x1 != x2 was required, flipping x1 violates both or x1==x2)
    tampered = list(sol["witness"])
    tampered[0] ^= 1
    assert admit_via_ecpu_hypervisor(fabric, "pnp.verify_sat_witness", {"cnf": cnf_sat, "witness": tampered}) is False

    # 2. Forged RUP proof on a satisfiable formula MUST be rejected by pnp.verify_rup_proof
    assert admit_via_ecpu_hypervisor(fabric, "pnp.verify_rup_proof", {"cnf": cnf_sat, "proof": [[]]}) is False

    # 3. Genuine UNSAT formula with forged RUP proof (skipping derivation) vs real RUP proof
    cb_unsat = CnfBuilder(2)
    cb_unsat.add_clause([1, 2])
    cb_unsat.add_clause([-1, 2])
    cb_unsat.add_clause([1, -2])
    cb_unsat.add_clause([-1, -2])
    cnf_unsat = cb_unsat.to_cnf()
    unsat_sol = run_pnp_solver(cnf_unsat)
    assert unsat_sol["status"] == "UNSAT"
    assert admit_via_ecpu_hypervisor(fabric, "pnp.verify_rup_proof", {"cnf": cnf_unsat, "proof": unsat_sol["proof"]}) is True
    # Tamper proof by replacing with fake direct empty clause (fails RUP under UP since CNF isn't UP-unsat directly without derived unit [2] / [-2])
    assert admit_via_ecpu_hypervisor(fabric, "pnp.verify_rup_proof", {"cnf": cnf_unsat, "proof": [[]]}) is False

    # 4. Unauthorized process without /virtual-layer/operators compute capability MUST be denied by Hypervisor
    unpriv_pid = fabric.os_inst.environment.kernel.spawn(
        "untrusted-agent",
        capabilities=(Capability("/other", frozenset({"read"})),),
        parent_pid=fabric.os_inst.environment.init_pid,
    )
    seq = fabric.next_step()
    wl = VirtualLayerWorkload(
        workload_id=f"unpriv-{seq}",
        system=fabric.identity,
        ground=fabric.ground,
        intention={"goal": {"verify": "pnp.verify_sat_witness"}},
        operators=(VirtualOperatorRef("pnp.verify_sat_witness", 1, "cpu"),),
        input_value={"cnf": cnf_sat, "witness": sol["witness"]},
        budget=VirtualBudget(max_energy=10000, max_bytes=4096, max_virtual_ticks=100),
        logical_time=100 + seq,
        eligible_nodes=("ecpu-local-node",),
        max_hops=2,
    )
    denied = fabric.runtime.execute_operator(
        fabric.os_inst, unpriv_pid, "pnp-bridge", "virtual-layer", seq, wl.logical_time, wl, "pnp.verify_sat_witness"
    )
    assert denied.executed is False
    assert denied.action.name == "DENY"


def test_backdoor_quotient_2sat_scc_unsat_and_sat_with_ecpu_certification() -> None:
    fabric = build_ecpu_verifier_fabric()

    # 1. UNSAT 2-SAT SCC core (variables 10, 20 are backdoor |B*|=2; 2-SAT cycle 50 <-> ~51 <-> 50 is ONLY false at SCC, NOT unit prop!)
    # Under ANY truth assignment to {10, 20}, (10 or 11 or 12) & (-10 or ... ) -> wait:
    # Make {10, 20} backdoor with disjoint 3-clauses [10, 11, 12], [20, 21, 22] AND 2-SAT SCC contradiction on vars 50, 51
    # conditioned WITHOUT early unit prop: clauses (50 v 51), (-50 v 51), (50 v -51), (-50 v -51) force SCC UNSAT at leaf!
    clauses_unsat: list[list[int]] = [
        [10, 11, 12],
        [20, 21, 22],
        [50, 51], [-50, 51], [50, -51], [-50, -51],
    ]
    for v in range(100, 240, 2):
        clauses_unsat.extend([[-v, v + 1], [-(v + 1), v]])
    cnf_u = {"kind": "cnf", "n": 240, "clauses": clauses_unsat}
    res_u = solve_backdoor_quotient(cnf_u, target_class="2sat", fabric=fabric)
    assert res_u["status"] == "UNSAT"
    assert res_u["backdoor_size"] == 2
    assert res_u["ecpu_hypervisor_verified"] is True
    assert res_u["ecpu_backdoor_minimality_rup"] is True

    # 2. SAT 2-SAT quotient over n=250 with |B*|=3 minimum backdoor
    clauses_sat: list[list[int]] = [
        [1, 2, 3],
        [-10, 11, 12],
        [30, -31, 32],
    ]
    for v in range(40, 248):
        clauses_sat.append([-v, v + 1])
    clauses_sat.extend([[-5, 6], [6, 7], [-7, 5]])
    cnf_s = {"kind": "cnf", "n": 250, "clauses": clauses_sat}
    res_s = solve_backdoor_quotient(cnf_s, target_class="2sat", fabric=fabric)
    assert res_s["status"] == "SAT"
    assert res_s["backdoor_size"] == 3
    assert res_s["ecpu_hypervisor_verified"] is True
    assert res_s["ecpu_backdoor_minimality_rup"] is True
    assert verify_cnf_witness_pure(cnf_s, res_s["witness"]) is True


def test_backdoor_quotient_horn_and_trivial_zero_backdoor() -> None:
    fabric = build_ecpu_verifier_fabric()

    # Pure Horn UP-UNSAT (|B*|=0)
    cnf_horn_u = {"kind": "cnf", "n": 6, "clauses": [[1], [-1, 2], [-2, -1]]}
    r_h0 = solve_backdoor_quotient(cnf_horn_u, target_class="horn", fabric=fabric)
    assert r_h0["status"] == "UNSAT"
    assert r_h0["backdoor_size"] == 0
    assert r_h0["ecpu_hypervisor_verified"] is True

    # Non-Horn CNF with |B*|=2 minimum Horn deletion backdoor: positive pairs (1, 2) and (3, 4)
    # coupled cleanly into Horn UNSAT
    cnf_horn_u2 = {
        "kind": "cnf",
        "n": 80,
        "clauses": [
            [1, 2], [-1, -2],
            [3, 4], [-3, -4],
            [-1, -3, 5], [-2, -3, 5], [-1, -4, 5], [-2, -4, 5],
            [-5],
        ],
    }
    r_h2 = solve_backdoor_quotient(cnf_horn_u2, target_class="horn", fabric=fabric)
    assert r_h2["status"] == "UNSAT"
    assert r_h2["backdoor_size"] == 2
    assert r_h2["ecpu_hypervisor_verified"] is True
    assert r_h2["ecpu_backdoor_minimality_rup"] is True

    # Satisfiable Horn backdoor on n=60
    cnf_horn_s = {"kind": "cnf", "n": 60, "clauses": [[1, 2], [-1, 3], [-2, 3], [-3, 4], [-10, -11, 12]]}
    r_hs = solve_backdoor_quotient(cnf_horn_s, target_class="horn", fabric=fabric)
    assert r_hs["status"] == "SAT"
    assert r_hs["backdoor_size"] == 1
    assert verify_cnf_witness_pure(cnf_horn_s, r_hs["witness"]) is True


def test_1wl_quotient_shape_and_verified_swap_involutions() -> None:
    # Symmetric ring/cliques on vars {1,2,3} and {4,5} with extra 3-clause defect
    cnf = {
        "kind": "cnf",
        "n": 5,
        "clauses": [
            [1, 2], [2, 3], [1, 3],
            [-1, -2], [-2, -3], [-1, -3],
            [4, 5, -4],  # tautology filtered out!
            [-4, -5],
            [1, 2, 4], [1, 3, 4], [2, 3, 4],
            [1, 2, 5], [1, 3, 5], [2, 3, 5],
        ],
    }
    shape = analyze_cnf_quotient_shape(cnf)
    assert shape["wl_orbits"] == 2
    assert shape["nontrivial_orbits"] == 2
    assert (1, 2) in shape["verified_swap_involutions"]
    assert (4, 5) in shape["verified_swap_involutions"]
    assert shape["two_sat_defect_clauses"] == 6

