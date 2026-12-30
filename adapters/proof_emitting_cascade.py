#!/usr/bin/env python3
r"""Proof-Emitting 6-Stage Non-Commutative Cascade & Extended-Resolution LRAT Engine.

Upgrades P-NP-main's 6-stage structural cascade (Renamable-Horn -> Unit Prop ->
Semantic k<=5 F_2 XOR Gaussian Elimination -> Spectral Leverage -> 3-Uniform
Hypergraph Independent-Set Split -> Tarjan 2-SAT Coset Oracle) from verdict-only
execution to **machine-verifiable LRAT & Extended-Resolution (ER) proof emission**.

Governing Proof-Emission Equations:
1. **Stage 1 (Renamable-Horn UNSAT -> O(n+m) 1-Step LRAT-RUP):**
   Under Lewis polarity flip $\pi$, Horn forward-chaining derives forced literals
   $u_1, \dots, u_k$ via clauses $c_{j_1}, \dots, c_{j_k}$ to a falsified negative
   clause $c_\bot$; backward antecedent cone extraction emits exact LRAT-RUP hints
   $[j'_1, \dots, j'_t, j_\bot] \vdash_{\text{RUP}} \emptyset$.
2. **Stage 2 (F_2 XOR Contradiction -> Polynomial Tseitin-XOR Extended Resolution):**
   For any inconsistent GF(2) subsystem $\bigoplus_{i \in S} E_i \equiv (0 = 1)$
   (which forces $2^{\Omega(n)}$ proof size in plain Resolution / plain RUP on
   expander/3-regular Tseitin graphs), introducing fresh anchor $z_0$ (`[-z_0]`
   pure-pivot RAT) and binary Tseitin XOR gates
   $$z \leftrightarrow a \oplus b \;\equiv\; \{\,[\neg z, a, b],\;[\neg z, \neg a, \neg b],\;
     [z, \neg a, b],\; [z, a, \neg b]\,\}$$
   via 4 zero-hint RAT steps each, followed by adjacent-swap associativity and
   self-cancellation with immediate `d` clause deletions, yields an
   $O(|S| \cdot w_{\text{cut}})$ polynomial-size Extended-Resolution LRAT refutation.
3. **Stage 5 (Tarjan 2-SAT Coset Oracle -> Implication-Path RUP + Resolution Tree):**
   Each unsatisfiable 2-SAT fiber SCC $x \leadsto \neg x \leadsto x$ under cutset
   assignment $\rho_W$ emits conflict-minimized clause $C_W \subseteq \neg \rho_W$
   in 2 LRAT-RUP steps; backtracking resolves $(C_L, C_R)$ on pivot $v \in W$ via
   2-hint LRAT-RUP all the way to $\emptyset$.

All emitted LRAT proofs conform strictly to standard LRAT text syntax (compatible with
`VL-64-main/src/vld64/micro_proof.py` AND `VL-Math`'s Lean 4.36.0 `checkLRAT` /
`checkLRATERTree` kernel checkers). Zero mandatory third-party dependencies.
"""

from __future__ import annotations

import hashlib
import json
import time
from collections import defaultdict, deque
from collections.abc import Sequence
from dataclasses import dataclass, field
from typing import Any

Clause = list[int]

CASCADE_RECEIPT_SCHEMA = "p-np.lrat-cascade-receipt.v1"


# =============================================================================
# 1. DIMACS / Canonical Normalization & Independent Built-In LRAT Verifier
# =============================================================================


def normalize_clause(clause: Sequence[int]) -> tuple[int, ...] | None:
    """Deduplicate literals preserving first-seen order; return None if tautological."""
    seen: dict[int, None] = {}
    for raw in clause:
        if type(raw) is not int or raw == 0:
            raise ValueError(f"Invalid DIMACS literal: {raw!r}")
        if -raw in seen:
            return None
        seen[raw] = None
    return tuple(seen.keys())


def format_dimacs_cnf(n_vars: int, clauses: Sequence[Sequence[int]]) -> str:
    """Serialize `(n_vars, clauses)` to strict DIMACS CNF text."""
    if type(n_vars) is not int or n_vars < 0:
        raise ValueError(f"n_vars must be a non-negative int, got {n_vars!r}")
    lines = [f"p cnf {n_vars} {len(clauses)}"]
    for cl in clauses:
        lines.append(" ".join(str(int(x)) for x in cl) + (" 0" if cl else "0"))
    return "\n".join(lines) + "\n"


def _sha256_text(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def verify_cnf_model(n_vars: int, clauses: Sequence[Sequence[int]], model: Sequence[int]) -> bool:
    """Independently verify a 0/1 model assignment against every raw CNF clause."""
    if len(model) != n_vars:
        return False
    for cl in clauses:
        ok = False
        for lit in cl:
            v = abs(lit) - 1
            if v < 0 or v >= n_vars:
                return False
            val = model[v]
            if (lit > 0 and val == 1) or (lit < 0 and val == 0):
                ok = True
                break
        if not ok:
            return False
    return True


def verify_lrat_text_local(n_vars: int, clauses: Sequence[Sequence[int]], lrat_text: str) -> dict[str, Any]:
    """Independent zero-dep fail-closed LRAT (RUP + RAT + Deletion) verifier."""
    db: dict[int, tuple[int, ...]] = {}
    for cid, raw in enumerate(clauses, start=1):
        nc = normalize_clause(raw)
        if nc is not None:
            db[cid] = nc
    max_id = len(clauses)
    derived_empty = False
    add_steps = 0
    rup_steps = 0
    rat_steps = 0
    del_steps = 0
    total_hints = 0
    max_var = n_vars

    parsed: list[tuple[str, int, tuple[int, ...], tuple[int, ...]]] = []
    for raw_line in lrat_text.splitlines():
        toks = raw_line.split()
        if not toks or toks[0] == "c":
            continue
        if toks[-1] != "0":
            return {"verified": False, "reason": "missing_trailing_zero"}
        sid = int(toks[0])
        if sid <= 0 or len(toks) < 3:
            return {"verified": False, "reason": "malformed_lrat_line"}
        if toks[1] == "d":
            dids = tuple(int(t) for t in toks[2:-1])
            if any(x <= 0 for x in dids):
                return {"verified": False, "reason": "invalid_delete_id"}
            parsed.append(("d", sid, dids, ()))
            continue
        nums = [int(t) for t in toks[1:]]
        if nums.count(0) != 2:
            return {"verified": False, "reason": "expected_two_zeros"}
        z = nums.index(0)
        lits = tuple(nums[:z])
        hints = tuple(nums[z + 1 : -1])
        for x in lits:
            max_var = max(max_var, abs(x))
        parsed.append(("a", sid, lits, hints))

    val = [0] * (2 * max_var + 1)

    def assign(trail: list[int], lit: int) -> None:
        val[lit] = 1
        val[-lit] = -1
        trail.append(lit)

    def undo(trail: list[int]) -> None:
        for lit in trail:
            val[lit] = 0
            val[-lit] = 0

    def prop_hints(hints: Sequence[int], trail: list[int], want_conflict: bool) -> bool:
        for idx, hid in enumerate(hints):
            cl = db.get(hid)
            if cl is None:
                return False
            u = 0
            for x in cl:
                if val[x] == 1:
                    return False
                if val[x] == 0:
                    if u != 0:
                        return False
                    u = x
            if u == 0:
                return want_conflict and (idx == len(hints) - 1)
            assign(trail, u)
        return not want_conflict

    for kind, sid, lits, hints in parsed:
        if kind == "d":
            for did in lits:
                db.pop(did, None)
                del_steps += 1
            continue
        if sid <= max_id:
            return {"verified": False, "reason": f"non_monotonic_id:{sid}<={max_id}"}
        max_id = sid
        add_steps += 1
        total_hints += len(hints)
        nc = normalize_clause(lits)
        if nc is None:
            if hints:
                return {"verified": False, "reason": "tautology_with_hints"}
            continue
        trail: list[int] = []
        for x in nc:
            assign(trail, -x)
        neg_pos = next((k for k, h in enumerate(hints) if h < 0), len(hints))
        if neg_pos == len(hints) and hints:
            rup_steps += 1
            if not prop_hints(hints, trail, True):
                undo(trail)
                return {"verified": False, "reason": f"rup_failed_at:{sid}"}
        else:
            rat_steps += 1
            if not nc:
                undo(trail)
                return {"verified": False, "reason": f"empty_clause_rat_at:{sid}"}
            pv = nc[0]
            if not prop_hints(hints[:neg_pos], trail, False):
                undo(trail)
                return {"verified": False, "reason": f"rat_phase1_failed_at:{sid}"}
            groups: dict[int, list[int]] = {}
            cur_ref: int | None = None
            for h in hints[neg_pos:]:
                if h < 0:
                    cur_ref = -h
                    if cur_ref in groups:
                        undo(trail)
                        return {"verified": False, "reason": f"dup_rat_group:{cur_ref}"}
                    groups[cur_ref] = []
                else:
                    if cur_ref is None:
                        undo(trail)
                        return {"verified": False, "reason": "orphan_rat_hint"}
                    groups[cur_ref].append(h)
            for rid, rcl in db.items():
                if -pv in rcl:
                    sh = groups.pop(rid, None)
                    if any(q != -pv and val[q] == 1 for q in rcl):
                        if sh:
                            undo(trail)
                            return {"verified": False, "reason": f"blocked_clause_has_hints:{rid}"}
                        continue
                    if sh is None:
                        undo(trail)
                        return {"verified": False, "reason": f"missing_rat_hint:{sid}:{rid}"}
                    sub_trail: list[int] = []
                    for q in rcl:
                        if q != -pv and val[q] == 0:
                            assign(sub_trail, -q)
                    ok = prop_hints(sh, sub_trail, True)
                    undo(sub_trail)
                    if not ok:
                        undo(trail)
                        return {"verified": False, "reason": f"rat_resolvent_failed:{sid}:{rid}"}
            if groups:
                undo(trail)
                return {"verified": False, "reason": f"unused_rat_hints:{sid}:{sorted(groups)}"}
        undo(trail)
        db[sid] = nc
        if not nc:
            derived_empty = True

    if not derived_empty:
        return {"verified": False, "reason": "no_empty_clause"}
    return {
        "verified": True,
        "add_steps": add_steps,
        "rup_steps": rup_steps,
        "rat_steps": rat_steps,
        "deletions": del_steps,
        "total_hints": total_hints,
        "max_var": max_var,
        "reason": None,
    }


# =============================================================================
# 2. Structured LRAT / Extended-Resolution Builder with Exact Hint Cone Extraction
# =============================================================================


@dataclass
class LRATBuilder:
    """Maintains an active clause DB and emits minimal, strictly valid LRAT/ER lines."""

    n_vars: int
    original_clauses: Sequence[Sequence[int]]
    db: dict[int, tuple[int, ...]] = field(default_factory=dict)
    lines: list[str] = field(default_factory=list)
    next_id: int = 0
    last_add_id: int = 0
    ext_var: int = 0
    rup_count: int = 0
    rat_count: int = 0
    del_count: int = 0
    tseitin_gates: int = 0
    total_hints: int = 0

    def __post_init__(self) -> None:
        self.ext_var = self.n_vars
        for idx, raw in enumerate(self.original_clauses, start=1):
            nc = normalize_clause(raw)
            if nc is not None:
                self.db[idx] = nc
        self.next_id = len(self.original_clauses) + 1
        self.last_add_id = len(self.original_clauses)

    def fresh_var(self) -> int:
        self.ext_var += 1
        return self.ext_var

    def emit_rat(
        self,
        clause: Sequence[int],
        rup_hints: Sequence[int] = (),
        rat_groups: Sequence[tuple[int, Sequence[int]]] = (),
    ) -> int:
        """Emit an LRAT RAT step (pivot = clause[0]) and record it in `db`."""
        nc = normalize_clause(clause)
        if nc is None or not nc:
            raise ValueError(f"RAT clause must be non-empty and non-tautological: {clause!r}")
        cid = self.next_id
        self.next_id += 1
        self.last_add_id = cid
        self.db[cid] = nc
        self.rat_count += 1

        hint_tokens: list[int] = [int(h) for h in rup_hints]
        for ref_id, sub_hints in rat_groups:
            hint_tokens.append(-int(ref_id))
            hint_tokens.extend(int(h) for h in sub_hints)
        self.total_hints += len(hint_tokens)

        lit_part = " ".join(str(x) for x in nc)
        hint_part = (" " + " ".join(str(h) for h in hint_tokens)) if hint_tokens else ""
        self.lines.append(f"{cid} {lit_part} 0{hint_part} 0")
        return cid

    def emit_rup_with_hints(self, clause: Sequence[int], hints: Sequence[int]) -> int:
        """Emit an LRAT-RUP step with pre-verified exact clause-ID hints."""
        nc = normalize_clause(clause)
        if nc is None:
            raise ValueError(f"Refusing to emit tautological RUP clause: {clause!r}")
        if not hints:
            raise ValueError("LRAT-RUP step requires at least one hint ID")
        cid = self.next_id
        self.next_id += 1
        self.last_add_id = cid
        self.db[cid] = nc
        self.rup_count += 1
        self.total_hints += len(hints)

        lit_part = (" " + " ".join(str(x) for x in nc)) if nc else ""
        hint_part = " ".join(str(int(h)) for h in hints)
        self.lines.append(f"{cid}{lit_part} 0 {hint_part} 0")
        return cid

    def find_rup_hints(
        self,
        clause: Sequence[int],
        candidate_cids: Sequence[int],
    ) -> list[int] | None:
        """Run exact local unit propagation over `candidate_cids` to extract minimal RUP hints.

        Returns an ordered list `[h_1, ..., h_k]` where every `h_i` (`i < k`) is strictly unit
        and `h_k` is falsified, with zero satisfied or redundant hints.
        """
        nc = normalize_clause(clause)
        if nc is None:
            return None

        # Assign negated literals of target clause
        assign: dict[int, bool] = {}
        reason: dict[int, int] = {}
        order: list[int] = []
        for lit in nc:
            v = abs(lit)
            want = lit < 0  # assign -lit = True
            if v in assign:
                if assign[v] != want:
                    return None
            else:
                assign[v] = want

        active_cids = [cid for cid in dict.fromkeys(candidate_cids) if cid in self.db]
        confl_cid: int | None = None

        changed = True
        while changed and confl_cid is None:
            changed = False
            for cid in active_cids:
                cl = self.db[cid]
                sat = False
                u_lit = 0
                undef = 0
                for lit in cl:
                    v = abs(lit)
                    if v in assign:
                        if assign[v] == (lit > 0):
                            sat = True
                            break
                    else:
                        undef += 1
                        u_lit = lit
                        if undef > 1:
                            break
                if sat:
                    continue
                if undef == 0:
                    confl_cid = cid
                    break
                if undef == 1:
                    uv = abs(u_lit)
                    assign[uv] = u_lit > 0
                    reason[uv] = cid
                    order.append(uv)
                    changed = True

        if confl_cid is None:
            return None

        # Backward cone extraction from confl_cid -> only strictly needed propagation clauses!
        needed_vars: set[int] = set()
        stack: list[int] = [confl_cid]
        seen_cids: set[int] = {confl_cid}
        while stack:
            cid = stack.pop()
            for lit in self.db[cid]:
                v = abs(lit)
                if v in reason and v not in needed_vars:
                    needed_vars.add(v)
                    rcid = reason[v]
                    if rcid not in seen_cids:
                        seen_cids.add(rcid)
                        stack.append(rcid)

        hints = [reason[v] for v in order if v in needed_vars]
        hints.append(confl_cid)
        return hints

    def emit_rup(self, clause: Sequence[int], candidate_cids: Sequence[int]) -> int:
        """Derive and emit `clause` via RUP over `candidate_cids` (fail-closed if not RUP)."""
        hints = self.find_rup_hints(clause, candidate_cids)
        if hints is None:
            raise RuntimeError(
                f"Failed to find RUP derivation for clause {list(clause)} using {len(candidate_cids)} candidates"
            )
        return self.emit_rup_with_hints(clause, hints)

    def emit_delete(self, cids: Sequence[int]) -> None:
        """Delete derived clause IDs (only active clauses; never emits empty delete lines)."""
        present = [int(cid) for cid in dict.fromkeys(cids) if cid in self.db]
        if not present:
            return
        for cid in present:
            del self.db[cid]
        self.del_count += len(present)
        ref_id = max(1, self.last_add_id)
        self.lines.append(f"{ref_id} d " + " ".join(str(x) for x in present) + " 0")

    def define_tseitin_xor(self, a: int, b: int) -> tuple[int, list[int]]:
        """Introduce fresh Tseitin XOR variable `z <-> a XOR b` via 4 zero-hint RAT clauses."""
        if abs(a) == abs(b):
            raise ValueError(f"Tseitin XOR operands must have distinct variables: a={a}, b={b}")
        z = self.fresh_var()
        # Exact order matching VLMath.LRATExtendedResolution.extended_resolution_xor_equisatisfiable:
        # 1-2: pure-pivot RAT on -z (no +z exists yet)
        # 3-4: blocked-resolvent RAT on +z (every clause with -z resolves tautologically)
        c1 = self.emit_rat([-z, a, b])
        c2 = self.emit_rat([-z, -a, -b])
        c3 = self.emit_rat([z, -a, b])
        c4 = self.emit_rat([z, a, -b])
        self.tseitin_gates += 1
        return z, [c1, c2, c3, c4]

    def to_lrat_text(self) -> str:
        return "\n".join(self.lines) + ("\n" if self.lines else "")


# =============================================================================
# 3. Stage 1: Renamable-Horn (Lewis 1978) with Linear-Time LRAT-RUP Emission
# =============================================================================


def solve_2sat_tarjan_with_graph(
    n_vars: int,
    clauses_2: Sequence[tuple[int, Clause]],
) -> tuple[bool, dict[int, bool] | None, tuple[int, list[int], list[int]] | None]:
    """Iterative O(n + m) Tarjan SCC 2-SAT solver.

    On UNSAT, also returns `(contradictory_var, cids_path_pos_to_neg, cids_path_neg_to_pos)`
    giving the exact shortest clause-ID implication paths `x ~> -x` and `-x ~> x`!
    """
    n_nodes = 2 * n_vars
    adj: list[list[tuple[int, int]]] = [[] for _ in range(n_nodes)]
    rev: list[list[int]] = [[] for _ in range(n_nodes)]

    def lit_node(lit: int) -> int:
        v = abs(lit) - 1
        return 2 * v if lit > 0 else 2 * v + 1

    for cid, cl in clauses_2:
        if len(cl) == 0:
            return False, None, (0, [cid], [cid])
        if len(cl) == 1:
            u = lit_node(cl[0])
            adj[u ^ 1].append((u, cid))
            rev[u].append(u ^ 1)
        else:
            u = lit_node(cl[0])
            v = lit_node(cl[1])
            adj[u ^ 1].append((v, cid))
            adj[v ^ 1].append((u, cid))
            rev[v].append(u ^ 1)
            rev[u].append(v ^ 1)

    index_counter = 0
    indices = [-1] * n_nodes
    lowlink = [0] * n_nodes
    on_stack = [False] * n_nodes
    stack: list[int] = []
    comp = [-1] * n_nodes
    comp_cnt = 0

    for start in range(n_nodes):
        if indices[start] != -1:
            continue
        call_stack: list[tuple[int, int]] = [(start, 0)]
        indices[start] = lowlink[start] = index_counter
        index_counter += 1
        stack.append(start)
        on_stack[start] = True
        while call_stack:
            u, ei = call_stack[-1]
            if ei < len(adj[u]):
                call_stack[-1] = (u, ei + 1)
                w = adj[u][ei][0]
                if indices[w] == -1:
                    indices[w] = lowlink[w] = index_counter
                    index_counter += 1
                    stack.append(w)
                    on_stack[w] = True
                    call_stack.append((w, 0))
                elif on_stack[w]:
                    lowlink[u] = min(lowlink[u], indices[w])
            else:
                call_stack.pop()
                if lowlink[u] == indices[u]:
                    while True:
                        w = stack.pop()
                        on_stack[w] = False
                        comp[w] = comp_cnt
                        if w == u:
                            break
                    comp_cnt += 1
                if call_stack:
                    parent = call_stack[-1][0]
                    lowlink[parent] = min(lowlink[parent], lowlink[u])

    def bfs_path_cids(src: int, dst: int) -> list[int]:
        pred: dict[int, tuple[int, int] | None] = {src: None}
        q: deque[int] = deque([src])
        while q:
            u = q.popleft()
            if u == dst:
                break
            for w, cid in adj[u]:
                if w not in pred:
                    pred[w] = (u, cid)
                    q.append(w)
        if dst not in pred:
            raise RuntimeError("Tarjan SCC path reconstruction failed")
        cids: list[int] = []
        cur = dst
        while cur != src:
            prev_u, cid = pred[cur]  # type: ignore[misc]
            cids.append(cid)
            cur = prev_u
        cids.reverse()
        return cids

    model: dict[int, bool] = {}
    for v in range(n_vars):
        cp = comp[2 * v]
        cn = comp[2 * v + 1]
        if cp == cn:
            p1 = bfs_path_cids(2 * v, 2 * v + 1)
            p2 = bfs_path_cids(2 * v + 1, 2 * v)
            return False, None, (v + 1, p1, p2)
        model[v + 1] = cp < cn
    return True, model, None


def check_renamable_horn(n_vars: int, clauses: Sequence[Clause]) -> tuple[bool, dict[int, bool] | None]:
    """Lewis (1978) O(sum |C|^2) Renamable-Horn recognition via 2-SAT."""
    c2: list[tuple[int, Clause]] = []
    for ci, cl in enumerate(clauses, start=1):
        nc = normalize_clause(cl)
        if nc is None:
            continue
        k = len(nc)
        for i in range(k):
            for j in range(i + 1, k):
                c2.append((ci, [nc[i], nc[j]]))
    ok, flip, _ = solve_2sat_tarjan_with_graph(n_vars, c2)
    return ok, flip


def solve_horn_linear_lrat(
    n_vars: int,
    clauses: Sequence[Clause],
    flip: dict[int, bool],
) -> tuple[bool, list[int] | None, str | None, dict[str, Any]]:
    """Solve a polarity-flipped Horn CNF in O(n + m) and emit exact LRAT-RUP on UNSAT."""
    val = [False] * (n_vars + 1)
    reason_cid = [0] * (n_vars + 1)
    neg_count: list[int] = []
    pos_lit: list[int] = []
    orig_cids: list[int] = []
    watchers: list[list[int]] = [[] for _ in range(n_vars + 1)]
    queue: list[int] = []

    confl_orig_cid: int | None = None
    confl_neg_vars: list[int] = []

    for orig_cid, raw in enumerate(clauses, start=1):
        nc = normalize_clause(raw)
        if nc is None:
            continue
        fc = [(-lit if flip.get(abs(lit), False) else lit) for lit in nc]
        negs = [-lit for lit in fc if lit < 0]
        poss = [lit for lit in fc if lit > 0]
        if len(poss) > 1:
            raise RuntimeError("Invalid Renamable-Horn flip produced >1 positive literal")
        pl = poss[0] if poss else 0
        idx = len(orig_cids)
        orig_cids.append(orig_cid)
        neg_count.append(len(negs))
        pos_lit.append(pl)
        for nv in negs:
            watchers[nv].append(idx)
        if len(negs) == 0:
            if pl == 0:
                confl_orig_cid = orig_cid
                confl_neg_vars = []
                break
            if not val[pl]:
                val[pl] = True
                reason_cid[pl] = orig_cid
                queue.append(pl)

    if confl_orig_cid is None:
        head = 0
        while head < len(queue) and confl_orig_cid is None:
            v = queue[head]
            head += 1
            for idx in watchers[v]:
                neg_count[idx] -= 1
                if neg_count[idx] == 0:
                    pl = pos_lit[idx]
                    ocid = orig_cids[idx]
                    if pl == 0:
                        confl_orig_cid = ocid
                        # Collect all variables in that original clause
                        nc = normalize_clause(clauses[ocid - 1]) or ()
                        confl_neg_vars = [abs(x) for x in nc]
                        break
                    if not val[pl]:
                        val[pl] = True
                        reason_cid[pl] = ocid
                        queue.append(pl)

    if confl_orig_cid is None:
        model = [int(not val[v] if flip.get(v, False) else val[v]) for v in range(1, n_vars + 1)]
        return True, model, None, {"forced_units": len(queue)}

    # Backward cone-of-influence extraction -> exact minimal 1-step LRAT-RUP proof!
    builder = LRATBuilder(n_vars=n_vars, original_clauses=clauses)
    needed_vars: set[int] = set()
    stack: list[int] = list(confl_neg_vars)
    while stack:
        v = stack.pop()
        if v in needed_vars or reason_cid[v] == 0:
            continue
        needed_vars.add(v)
        rcid = reason_cid[v]
        for lit in builder.db[rcid]:
            u = abs(lit)
            if u != v and reason_cid[u] != 0 and u not in needed_vars:
                stack.append(u)

    hints = [reason_cid[v] for v in queue if v in needed_vars]
    hints.append(confl_orig_cid)
    builder.emit_rup_with_hints([], hints)
    return (
        False,
        None,
        builder.to_lrat_text(),
        {
            "rup_steps": builder.rup_count,
            "rat_steps": builder.rat_count,
            "deletions": builder.del_count,
            "total_hints": builder.total_hints,
        },
    )


# =============================================================================
# 4. Stage 2: Semantic k<=5 XOR Extraction + Polynomial Tseitin-XOR ER LRAT Proof
# =============================================================================


def extract_semantic_xors_with_cids(
    n_vars: int,
    clauses: Sequence[Clause],
    max_k: int = 5,
) -> tuple[list[tuple[tuple[int, ...], int, tuple[int, ...]]], list[tuple[int, int, int]]]:
    """Subsumption-aware semantic XOR extractor preserving exact original clause IDs."""
    by_support: dict[tuple[int, ...], int] = defaultdict(int)
    cids_by_support: dict[tuple[int, ...], list[int]] = defaultdict(list)
    units: dict[int, tuple[int, int]] = {}  # var -> (val, cid)

    even_masks: dict[int, int] = {}
    odd_masks: dict[int, int] = {}
    for k in range(2, max_k + 1):
        em = 0
        om = 0
        for a in range(1 << k):
            if a.bit_count() & 1:
                om |= 1 << a
            else:
                em |= 1 << a
        even_masks[k] = em
        odd_masks[k] = om

    for cid, raw in enumerate(clauses, start=1):
        nc = normalize_clause(raw)
        if nc is None or not nc or len(nc) > max_k:
            continue
        if len(nc) == 1:
            lit = nc[0]
            v = abs(lit)
            if v not in units:
                units[v] = (1 if lit > 0 else 0, cid)
            continue
        supp = tuple(sorted(abs(lit) for lit in nc))
        pol = {abs(lit): (1 if lit > 0 else 0) for lit in nc}
        forb = 0
        for i, v in enumerate(supp):
            if pol[v] == 0:
                forb |= 1 << i
        by_support[supp] |= 1 << forb
        cids_by_support[supp].append(cid)

    # Propagate subsumption from units & binary clauses into larger supports, tracking provenance CIDs!
    if units:
        for supp in list(by_support.keys()):
            k = len(supp)
            if k < 2:
                continue
            mask = by_support[supp]
            for i, v in enumerate(supp):
                if v in units:
                    req, ucid = units[v]
                    changed_mask = False
                    for a in range(1 << k):
                        if ((a >> i) & 1) != req and not ((mask >> a) & 1):
                            mask |= 1 << a
                            changed_mask = True
                    if changed_mask:
                        cids_by_support[supp].append(ucid)
            by_support[supp] = mask

    bin_supports = {s: m for s, m in by_support.items() if len(s) == 2}
    if bin_supports:
        for supp in list(by_support.keys()):
            k = len(supp)
            if k <= 2:
                continue
            mask = by_support[supp]
            for i in range(k):
                for j in range(i + 1, k):
                    pair = (supp[i], supp[j])
                    bmask = bin_supports.get(pair)
                    if not bmask:
                        continue
                    changed_mask = False
                    for ba in range(4):
                        if (bmask >> ba) & 1:
                            bi, bj = ba & 1, (ba >> 1) & 1
                            for a in range(1 << k):
                                if ((a >> i) & 1) == bi and ((a >> j) & 1) == bj and not ((mask >> a) & 1):
                                    mask |= 1 << a
                                    changed_mask = True
                    if changed_mask:
                        cids_by_support[supp].extend(cids_by_support[pair])
            by_support[supp] = mask

    xors: list[tuple[tuple[int, ...], int, tuple[int, ...]]] = []
    for supp, mask in sorted(by_support.items()):
        k = len(supp)
        if k < 2:
            continue
        em = even_masks[k]
        om = odd_masks[k]
        forbids_even = (mask & em) == em
        forbids_odd = (mask & om) == om
        dedup_cids = tuple(dict.fromkeys(cids_by_support[supp]))
        if forbids_even and forbids_odd:
            xors.append((supp, 0, dedup_cids))
            xors.append((supp, 1, dedup_cids))
        elif forbids_even:
            xors.append((supp, 1, dedup_cids))
        elif forbids_odd:
            xors.append((supp, 0, dedup_cids))

    unit_list = [(v, val, cid) for v, (val, cid) in sorted(units.items())]
    return xors, unit_list


def find_gf2_conflict_subset(
    n_vars: int,
    equations: Sequence[tuple[tuple[int, ...], int, tuple[int, ...]]],
) -> list[int] | None:
    """GF(2) Gaussian elimination returning exact conflict equation indices (0 = 1), or None."""
    pivots: dict[int, tuple[int, int, int]] = {}  # bit_pos -> (var_mask, rhs, trace_mask)
    for idx, (supp, rhs, _) in enumerate(equations):
        vmask = 0
        for v in supp:
            vmask ^= 1 << (v - 1)
        r = rhs & 1
        trace = 1 << idx
        while vmask:
            p = vmask.bit_length() - 1
            if p in pivots:
                pm, pr, pt = pivots[p]
                vmask ^= pm
                r ^= pr
                trace ^= pt
            else:
                pivots[p] = (vmask, r, trace)
                break
        else:
            if r == 1:
                return [j for j in range(len(equations)) if (trace >> j) & 1]
    return None


def _order_equations_min_frontier(
    eqs: Sequence[tuple[tuple[int, ...], int, tuple[int, ...]]],
) -> list[tuple[tuple[int, ...], int, tuple[int, ...]]]:
    """Greedy cutwidth-minimizing ordering of conflict XOR equations."""
    remaining = list(eqs)
    ordered: list[tuple[tuple[int, ...], int, tuple[int, ...]]] = []
    frontier: set[int] = set()
    while remaining:
        best_i = 0
        best_key: tuple[int, int, int] = (10**9, 10**9, 0)
        for i, (supp, _, _) in enumerate(remaining):
            s = set(supp)
            new_frontier_size = len(frontier ^ s)
            added = len(s - frontier)
            key = (new_frontier_size, added, len(supp))
            if key < best_key:
                best_key = key
                best_i = i
        chosen = remaining.pop(best_i)
        ordered.append(chosen)
        frontier ^= set(chosen[0])
    return ordered


def emit_tseitin_xor_er_lrat(
    n_vars: int,
    clauses: Sequence[Clause],
    conflict_equations: Sequence[tuple[tuple[int, ...], int, tuple[int, ...]]],
) -> tuple[str, dict[str, Any]]:
    """Emit a polynomial-size Extended-Resolution Tseitin-XOR LRAT proof for an UNSAT F_2 subsystem.

    Uses:
    - Fresh anchor variable `z0` forced to 0 via pure-pivot RAT `[-z0]`,
    - Binary Tseitin XOR gates `z <-> a XOR b` via 4 zero-hint RAT steps each,
    - Recursive binary-tree local RUP folding of each width<=5 source parity block,
    - Adjacent-swap associativity (`q <-> p' XOR a`) & self-cancellation (`q <-> s`),
    - Immediate `d` deletion of superseded helper/gate clauses keeping active DB O(cutwidth).
    """
    ordered = _order_equations_min_frontier(conflict_equations)
    builder = LRATBuilder(n_vars=n_vars, original_clauses=clauses)

    # Fresh constant-0 anchor z0 via pure-pivot RAT [-z0]
    z0 = builder.fresh_var()
    cid_z0 = builder.emit_rat([-z0])

    # Running XOR chain: list of [var_x, out_z, gate_cids]
    # Invariant: chain[0].out_z <-> z0 XOR chain[0].var_x,
    #            chain[i].out_z <-> chain[i-1].out_z XOR chain[i].var_x,
    #            top_unit_cid proves [top_z] if top_val == 1 else [-top_z].
    chain: list[list[Any]] = []
    top_z = z0
    top_val = 0
    top_unit_cid = cid_z0
    max_frontier_width = 0
    swaps_done = 0
    cancellations_done = 0

    def swap_adjacent(i: int) -> None:
        nonlocal swaps_done
        swaps_done += 1
        s = z0 if i == 0 else chain[i - 1][1]
        a, _p, g_p = chain[i]
        b, q, g_q = chain[i + 1]
        p_new, g_p_new = builder.define_tseitin_xor(s, b)
        pool_all = list(g_p_new) + list(g_p) + list(g_q)

        # Derive 4 clauses of q <-> p_new XOR a, each via 1 helper (splitting on s) + 1 target
        target_clauses = [
            [-q, p_new, a],
            [-q, -p_new, -a],
            [q, -p_new, a],
            [q, p_new, -a],
        ]
        g_q_new: list[int] = []
        for tc in target_clauses:
            helper_cid = builder.emit_rup(tc + [s], pool_all)
            t_cid = builder.emit_rup(tc, [helper_cid] + pool_all)
            builder.emit_delete([helper_cid])
            g_q_new.append(t_cid)

        builder.emit_delete(list(g_p) + list(g_q))
        chain[i] = [b, p_new, g_p_new]
        chain[i + 1] = [a, q, g_q_new]

    def cancel_adjacent(i: int) -> None:
        nonlocal top_z, top_unit_cid, cancellations_done
        cancellations_done += 1
        s = z0 if i == 0 else chain[i - 1][1]
        a, _p, g_p = chain[i]
        b, q, g_q = chain[i + 1]
        assert a == b, "cancel_adjacent called on non-matching variables"
        pool = list(g_p) + list(g_q)

        # Derive equivalence q <-> s: [q, -s] and [-q, s]
        eq_cids: list[int] = []
        for tc in ([q, -s], [-q, s]):
            helper_cid = builder.emit_rup(tc + [a], pool)
            t_cid = builder.emit_rup(tc, [helper_cid] + pool)
            builder.emit_delete([helper_cid])
            eq_cids.append(t_cid)

        if i + 1 == len(chain) - 1:
            # q is the current top_z -> transfer unit directly to s!
            new_unit_lit = s if top_val == 1 else -s
            if s == z0 and top_val == 0:
                # We already have cid_z0 = [-z0]!
                new_unit_cid = cid_z0
            else:
                new_unit_cid = builder.emit_rup([new_unit_lit], [top_unit_cid] + eq_cids)
            to_del = list(g_p) + list(g_q) + eq_cids
            if top_unit_cid != cid_z0:
                to_del.append(top_unit_cid)
            builder.emit_delete(to_del)
            del chain[i : i + 2]
            top_z = s
            top_unit_cid = new_unit_cid
        else:
            # Substitute q -> s in chain[i+2] = [c, r, g_r]
            c_var, r, g_r = chain[i + 2]
            sub_pool = list(g_r) + eq_cids
            g_r_new = [
                builder.emit_rup([-r, s, c_var], sub_pool),
                builder.emit_rup([-r, -s, -c_var], sub_pool),
                builder.emit_rup([r, -s, c_var], sub_pool),
                builder.emit_rup([r, s, -c_var], sub_pool),
            ]
            builder.emit_delete(list(g_p) + list(g_q) + list(g_r) + eq_cids)
            chain[i + 2] = [c_var, r, g_r_new]
            del chain[i : i + 2]

    for supp, rhs, src_cids in ordered:
        old_top_unit_cid = top_unit_cid
        old_top_val = top_val
        new_gates_cids: list[int] = []

        # Append Tseitin XOR gates for each variable in supp
        for v in supp:
            prev_z = z0 if not chain else chain[-1][1]
            nz, gcids = builder.define_tseitin_xor(prev_z, v)
            chain.append([v, nz, gcids])
            new_gates_cids.extend(gcids)

        new_top_z = chain[-1][1]
        new_top_val = old_top_val ^ (rhs & 1)
        target_lit = new_top_z if new_top_val == 1 else -new_top_z
        local_pool = [old_top_unit_cid] + new_gates_cids + list(src_cids)

        # Recursive binary-tree local RUP proof of [target_lit] over supp
        def prove_target(
            prefix: list[int],
            idx: int,
            *,
            _tlit: int = target_lit,
            _pool: list[int] = local_pool,
            _supp: tuple[int, ...] = supp,
            _src: tuple[int, ...] = src_cids,
            _rhs: int = rhs,
        ) -> int:
            cl = [_tlit] + prefix
            hints = builder.find_rup_hints(cl, _pool)
            if hints is not None:
                return builder.emit_rup_with_hints(cl, hints)
            if idx >= len(_supp):
                raise RuntimeError(
                    f"Source clauses {_src} do not RUP-entail XOR parity on {_supp} == {_rhs}"
                )
            v = _supp[idx]
            c_pos = prove_target(prefix + [v], idx + 1)
            c_neg = prove_target(prefix + [-v], idx + 1)
            merged = builder.emit_rup(cl, [c_pos, c_neg])
            builder.emit_delete([c_pos, c_neg])
            return merged

        new_unit_cid = prove_target([], 0)
        if old_top_unit_cid != cid_z0:
            builder.emit_delete([old_top_unit_cid])
        top_z = new_top_z
        top_val = new_top_val
        top_unit_cid = new_unit_cid
        max_frontier_width = max(max_frontier_width, len(chain))

        # Bubble & cancel every duplicate variable in `chain`
        while True:
            last_seen: dict[int, int] = {}
            best_pair: tuple[int, int] | None = None
            for idx, entry in enumerate(chain):
                v = entry[0]
                if v in last_seen:
                    pair = (last_seen[v], idx)
                    if best_pair is None or (pair[1] - pair[0]) < (best_pair[1] - best_pair[0]):
                        best_pair = pair
                last_seen[v] = idx
            if best_pair is None:
                break
            i1, i2 = best_pair
            while i2 > i1 + 1:
                swap_adjacent(i2 - 1)
                i2 -= 1
            cancel_adjacent(i1)

    if chain or top_z != z0 or top_val != 1:
        raise RuntimeError(
            f"Tseitin XOR ER reduction invariant failed: len(chain)={len(chain)}, top_val={top_val}"
        )

    # Final 2-hint RUP contradiction: [-z0] (cid_z0) and [+z0] (top_unit_cid) |- []
    builder.emit_rup_with_hints([], [cid_z0, top_unit_cid])
    return builder.to_lrat_text(), {
        "conflict_equations": len(ordered),
        "extension_vars": builder.ext_var - n_vars,
        "tseitin_xor_gates": builder.tseitin_gates,
        "rup_steps": builder.rup_count,
        "rat_steps": builder.rat_count,
        "deletions": builder.del_count,
        "total_steps": builder.rup_count + builder.rat_count,
        "total_hints": builder.total_hints,
        "max_frontier_width": max_frontier_width,
        "adjacent_swaps": swaps_done,
        "cancellations": cancellations_done,
    }


# =============================================================================
# 5. Stage 2 Unit Prop + Stage 4/5 2-SAT Quotient Coset Oracle with LRAT Emission
# =============================================================================


def stage2_unit_prop_with_lrat(
    n_vars: int,
    clauses: Sequence[Clause],
) -> dict[str, Any]:
    """Run BCP fixed point tracking exact reason clause IDs; emit 1-step LRAT-RUP on UNSAT."""
    builder = LRATBuilder(n_vars=n_vars, original_clauses=clauses)
    assign: dict[int, bool] = {}
    reason: dict[int, int] = {}
    order: list[int] = []
    confl_cid: int | None = None

    changed = True
    while changed and confl_cid is None:
        changed = False
        for cid, cl in builder.db.items():
            sat = False
            u_lit = 0
            undef = 0
            for lit in cl:
                v = abs(lit)
                if v in assign:
                    if assign[v] == (lit > 0):
                        sat = True
                        break
                else:
                    undef += 1
                    u_lit = lit
                    if undef > 1:
                        break
            if sat:
                continue
            if undef == 0:
                confl_cid = cid
                break
            if undef == 1:
                uv = abs(u_lit)
                assign[uv] = u_lit > 0
                reason[uv] = cid
                order.append(uv)
                changed = True

    if confl_cid is not None:
        needed: set[int] = set()
        stack = [confl_cid]
        seen = {confl_cid}
        while stack:
            cid = stack.pop()
            for lit in builder.db[cid]:
                v = abs(lit)
                if v in reason and v not in needed:
                    needed.add(v)
                    rcid = reason[v]
                    if rcid not in seen:
                        seen.add(rcid)
                        stack.append(rcid)
        hints = [reason[v] for v in order if v in needed] + [confl_cid]
        builder.emit_rup_with_hints([], hints)
        return {
            "status": "UNSAT_UNIT",
            "lrat_text": builder.to_lrat_text(),
            "metrics": {
                "rup_steps": builder.rup_count,
                "rat_steps": 0,
                "deletions": 0,
                "total_hints": builder.total_hints,
            },
        }

    # Check if all original clauses are satisfied
    residual_cids: list[int] = []
    for cid, cl in builder.db.items():
        if not any(abs(lit) in assign and assign[abs(lit)] == (lit > 0) for lit in cl):
            residual_cids.append(cid)

    if not residual_cids:
        model = [int(assign.get(v, False)) for v in range(1, n_vars + 1)]
        return {"status": "SAT_UNIT", "model": model, "assigned": assign}

    return {
        "status": "RESIDUAL",
        "assigned": assign,
        "reason": reason,
        "order": order,
        "residual_cids": residual_cids,
    }


def hypergraph_2sat_split_standalone(
    n_vars: int,
    clauses: Sequence[Clause],
) -> tuple[list[int], list[int]]:
    """Zero-dep greedy independent-set split V (2-SAT layer) vs W (cutset) for 3+-clauses."""
    triples: list[tuple[int, ...]] = []
    active_vars: set[int] = set()
    for cl in clauses:
        nc = normalize_clause(cl)
        if nc is None:
            continue
        vs = sorted({abs(lit) for lit in nc})
        active_vars.update(vs)
        if len(vs) == 3:
            triples.append((vs[0], vs[1], vs[2]))
        elif len(vs) > 3:
            for i in range(len(vs) - 2):
                triples.append((vs[i], vs[i + 1], vs[i + 2]))

    if not active_vars:
        return [], []
    if not triples:
        return sorted(active_vars), []

    # Greedy hitting set for W (minimum-degree into V / maximum triple-degree into W)
    uncovered = set(range(len(triples)))
    var_to_triples: dict[int, list[int]] = defaultdict(list)
    for ti, t in enumerate(triples):
        for v in t:
            var_to_triples[v].append(ti)

    w_set: set[int] = set()
    while uncovered:
        best_v = max(
            (v for v in var_to_triples if v not in w_set),
            key=lambda v: (sum(1 for ti in var_to_triples[v] if ti in uncovered), -v),
        )
        w_set.add(best_v)
        for ti in var_to_triples[best_v]:
            uncovered.discard(ti)

    v_set = active_vars - w_set
    return sorted(v_set), sorted(w_set)


def order_cutset_leverage(clauses: Sequence[Clause], cutset: Sequence[int]) -> list[int]:
    """Order cutset W by clause incidence degree & balanced polarity leverage (zero-dep)."""
    if len(cutset) <= 1:
        return list(cutset)
    w_set = set(cutset)
    pos_deg: dict[int, int] = defaultdict(int)
    neg_deg: dict[int, int] = defaultdict(int)
    for cl in clauses:
        for lit in cl:
            v = abs(lit)
            if v in w_set:
                if lit > 0:
                    pos_deg[v] += 1
                else:
                    neg_deg[v] += 1
    return sorted(
        cutset,
        key=lambda v: (-(pos_deg[v] + neg_deg[v]), -(pos_deg[v] * neg_deg[v]), v),
    )


def solve_2sat_quotient_lrat(
    n_vars: int,
    clauses: Sequence[Clause],
    v_layer: Sequence[int],
    w_ordered: Sequence[int],
    *,
    max_cosets: int = 8192,
) -> dict[str, Any]:
    """Stage 5: Tarjan 2-SAT Coset Oracle emitting a complete LRAT-RUP proof on UNSAT!"""
    builder = LRATBuilder(n_vars=n_vars, original_clauses=clauses)
    w_set = set(w_ordered)
    v_remap = {v: i + 1 for i, v in enumerate(v_layer)}
    v_inv = {i + 1: v for i, v in enumerate(v_layer)}
    n_v = len(v_layer)

    # Pre-split original active clauses into (orig_cid, w_lits, v_lits_remapped)
    split_clauses: list[tuple[int, tuple[int, ...], tuple[int, ...]]] = []
    for cid, cl in builder.db.items():
        wl = tuple(lit for lit in cl if abs(lit) in w_set)
        vl = tuple((v_remap[abs(lit)] if lit > 0 else -v_remap[abs(lit)]) for lit in cl if abs(lit) not in w_set)
        split_clauses.append((cid, wl, vl))

    coset_checks = 0
    nodes_visited = 0
    aborted = False
    found_model: list[int] | None = None
    w_assign: dict[int, bool] = {}

    def emit_scc_conflict(
        bad_v_idx: int,
        p1_cids: list[int],
        p2_cids: list[int],
    ) -> tuple[int, tuple[int, ...]]:
        """Derive minimized conflict clause C_W from 2-SAT SCC paths x ~> -x and -x ~> x."""
        orig_x = v_inv[bad_v_idx]
        path_cids = list(dict.fromkeys(p1_cids + p2_cids))
        # Conflict clause minimization: include ONLY W-literals actually appearing in path_cids!
        c_w_lits: list[int] = []
        seen_w: set[int] = set()
        for cid in path_cids:
            for lit in builder.db[cid]:
                v = abs(lit)
                if v in w_assign and v not in seen_w:
                    seen_w.add(v)
                    c_w_lits.append(lit)  # falsified under w_assign!
        c_w_lits.sort(key=lambda x: (abs(x), x))

        # Check if C_W is already directly RUP without splitting on orig_x
        direct = builder.find_rup_hints(c_w_lits, path_cids)
        if direct is not None:
            cid_w = builder.emit_rup_with_hints(c_w_lits, direct)
            return cid_w, tuple(c_w_lits)

        # Step 1: derive [-orig_x] + C_W using path x ~> -x
        step1_clause = [-orig_x] + c_w_lits
        cid_s1 = builder.emit_rup(step1_clause, p1_cids)
        # Step 2: derive C_W using [cid_s1] + path -x ~> x
        cid_w = builder.emit_rup(c_w_lits, [cid_s1] + p2_cids)
        builder.emit_delete([cid_s1])
        return cid_w, tuple(c_w_lits)

    # Returns: ("SAT", None, None) | ("ABORT", None, None) | ("UNSAT", cid, clause_tuple)
    def dfs(depth: int) -> tuple[str, int | None, tuple[int, ...] | None]:
        nonlocal coset_checks, nodes_visited, aborted, found_model
        nodes_visited += 1
        if coset_checks >= max_cosets:
            aborted = True
            return "ABORT", None, None

        c2_forced: list[tuple[int, Clause]] = []
        any_open_w = False
        for cid, wl, vl in split_clauses:
            w_sat = False
            w_open = False
            for lit in wl:
                v = abs(lit)
                if v in w_assign:
                    if (lit > 0 and w_assign[v]) or (lit < 0 and not w_assign[v]):
                        w_sat = True
                        break
                else:
                    w_open = True
            if w_sat:
                continue
            if w_open:
                any_open_w = True
            else:
                if len(vl) == 0:
                    # Direct falsified clause under w_assign! Already in db!
                    return "UNSAT", cid, builder.db[cid]
                c2_forced.append((cid, list(vl)))

        if not any_open_w or depth == len(w_ordered):
            coset_checks += 1
            if n_v == 0:
                if not c2_forced:
                    found_model = [int(w_assign.get(v, False)) for v in range(1, n_vars + 1)]
                    return "SAT", None, None
                cid0 = c2_forced[0][0]
                return "UNSAT", cid0, builder.db[cid0]
            ok, v_mod, scc_info = solve_2sat_tarjan_with_graph(n_v, c2_forced)
            if ok and v_mod is not None:
                full = {v: False for v in range(1, n_vars + 1)}
                full.update(w_assign)
                for orig_v, idx_v in v_remap.items():
                    full[orig_v] = v_mod[idx_v]
                found_model = [int(full[v]) for v in range(1, n_vars + 1)]
                return "SAT", None, None
            assert scc_info is not None
            bad_v, p1, p2 = scc_info
            if bad_v == 0:
                return "UNSAT", p1[0], builder.db[p1[0]]
            cid_w, cl_w = emit_scc_conflict(bad_v, p1, p2)
            return "UNSAT", cid_w, cl_w

        # Early 2-SAT subcube pruning with exact LRAT conflict clause!
        if len(c2_forced) >= max(4, n_v // 2) and depth % 2 == 0 and n_v > 0:
            coset_checks += 1
            ok, _, scc_info = solve_2sat_tarjan_with_graph(n_v, c2_forced)
            if not ok and scc_info is not None:
                bad_v, p1, p2 = scc_info
                if bad_v == 0:
                    return "UNSAT", p1[0], builder.db[p1[0]]
                cid_w, cl_w = emit_scc_conflict(bad_v, p1, p2)
                return "UNSAT", cid_w, cl_w

        var = w_ordered[depth]
        w_assign[var] = True
        st_l, cid_l, cl_l = dfs(depth + 1)
        del w_assign[var]
        if st_l != "UNSAT":
            return st_l, None, None
        assert cid_l is not None and cl_l is not None
        # Non-chronological backjump: if -var not in cl_l, cl_l already refutes parent!
        if -var not in cl_l:
            return "UNSAT", cid_l, cl_l

        w_assign[var] = False
        st_r, cid_r, cl_r = dfs(depth + 1)
        del w_assign[var]
        if st_r != "UNSAT":
            return st_r, None, None
        assert cid_r is not None and cl_r is not None
        if var not in cl_r:
            return "UNSAT", cid_r, cl_r

        # Resolve cl_l (has -var) and cl_r (has +var) via 2-hint LRAT-RUP!
        resolvent = sorted(
            {l for l in cl_l if l != -var} | {l for l in cl_r if l != var},
            key=lambda x: (abs(x), x),
        )
        cid_res = builder.emit_rup(resolvent, [cid_l, cid_r])
        # Delete derived child clauses (never delete original formula clauses <= len(clauses))
        n_orig = len(clauses)
        to_del = [c for c in (cid_l, cid_r) if c > n_orig]
        if to_del:
            builder.emit_delete(to_del)
        return "UNSAT", cid_res, tuple(resolvent)

    st, root_cid, root_cl = dfs(0)
    if st == "ABORT":
        return {"status": "BUDGET_FALLBACK", "nodes": nodes_visited, "coset_checks": coset_checks}
    if st == "SAT":
        return {
            "status": "SAT",
            "model": found_model,
            "nodes": nodes_visited,
            "coset_checks": coset_checks,
        }
    assert root_cid is not None and root_cl is not None
    if root_cl != ():
        raise RuntimeError(f"Root 2-SAT quotient conflict non-empty: {root_cl}")
    # If root_cid was already an original empty clause in db, emit explicit empty RUP step
    if root_cid <= len(clauses):
        builder.emit_rup_with_hints([], [root_cid])
    return {
        "status": "UNSAT",
        "lrat_text": builder.to_lrat_text(),
        "nodes": nodes_visited,
        "coset_checks": coset_checks,
        "metrics": {
            "rup_steps": builder.rup_count,
            "rat_steps": builder.rat_count,
            "deletions": builder.del_count,
            "total_hints": builder.total_hints,
        },
    }


# =============================================================================
# 6. Unified Proof-Emitting 6-Stage Non-Commutative Cascade Entrypoint
# =============================================================================


def run_proof_emitting_cascade(
    n_vars: int,
    clauses: Sequence[Sequence[int]],
    *,
    max_xor_k: int = 5,
    max_cosets: int = 8192,
    verify_proof: bool = True,
) -> dict[str, Any]:
    """Run the 6-stage non-commutative cascade and emit a machine-verifiable LRAT/ER certificate."""
    t0 = time.perf_counter()
    clean_clauses = [[int(x) for x in cl] for cl in clauses]
    dimacs = format_dimacs_cnf(n_vars, clean_clauses)
    cnf_sha = _sha256_text(dimacs)

    def _finish(
        status: str,
        stage: str,
        *,
        model: list[int] | None = None,
        lrat_text: str | None = None,
        proof_kind: str = "none",
        stage_metrics: dict[str, Any] | None = None,
        v_dim: int = 0,
        w_dim: int = 0,
    ) -> dict[str, Any]:
        verified = False
        verify_info: dict[str, Any] = {}
        if status == "SAT" and model is not None:
            verified = verify_cnf_model(n_vars, clean_clauses, model)
            verify_info = {"model_verified": verified}
        elif status == "UNSAT" and lrat_text is not None:
            if verify_proof:
                verify_info = verify_lrat_text_local(n_vars, clean_clauses, lrat_text)
                verified = bool(verify_info["verified"])
                if not verified:
                    raise RuntimeError(f"Self-audit rejected emitted LRAT proof: {verify_info}")
            else:
                verified = False
        elapsed_us = max(1, round((time.perf_counter() - t0) * 1_000_000))
        receipt: dict[str, Any] = {
            "schema": CASCADE_RECEIPT_SCHEMA,
            "status": status,
            "resolved_stage": stage,
            "proof_kind": proof_kind,
            "verified": verified,
            "n_vars": n_vars,
            "n_clauses": len(clean_clauses),
            "v_2sat_dim": v_dim,
            "w_cutset_dim": w_dim,
            "cnf_sha256": cnf_sha,
            "lrat_sha256": _sha256_text(lrat_text) if lrat_text is not None else None,
            "elapsed_us": elapsed_us,
            "stage_metrics": stage_metrics or {},
            "verify_info": verify_info,
            "model": model,
            "dimacs_cnf": dimacs,
            "lrat_proof": lrat_text,
        }
        return receipt

    # Stage 0: direct empty clause check
    for cid, cl in enumerate(clean_clauses, start=1):
        if len(cl) == 0:
            b = LRATBuilder(n_vars=n_vars, original_clauses=clean_clauses)
            b.emit_rup_with_hints([], [cid])
            return _finish(
                "UNSAT",
                "STAGE_0_EMPTY_CLAUSE",
                lrat_text=b.to_lrat_text(),
                proof_kind="lrat_rup",
                stage_metrics={"rup_steps": 1, "rat_steps": 0, "deletions": 0, "total_hints": 1},
                v_dim=n_vars,
                w_dim=0,
            )

    # Stage 1: Renamable-Horn (Lewis 1978) with 1-step LRAT-RUP emission
    is_rh, flip = check_renamable_horn(n_vars, clean_clauses)
    if is_rh and flip is not None:
        sat, mod, lrat_txt, sm = solve_horn_linear_lrat(n_vars, clean_clauses, flip)
        return _finish(
            "SAT" if sat else "UNSAT",
            "STAGE_1_RENAMABLE_HORN",
            model=mod,
            lrat_text=lrat_txt,
            proof_kind="witness" if sat else "lrat_rup",
            stage_metrics=sm,
            v_dim=n_vars,
            w_dim=0,
        )

    # Stage 2a: Unit Propagation Fixed Point with LRAT-RUP emission
    s2u = stage2_unit_prop_with_lrat(n_vars, clean_clauses)
    if s2u["status"] == "UNSAT_UNIT":
        return _finish(
            "UNSAT",
            "STAGE_2_UNIT_PROP",
            lrat_text=s2u["lrat_text"],
            proof_kind="lrat_rup",
            stage_metrics=s2u["metrics"],
            v_dim=n_vars,
            w_dim=0,
        )
    if s2u["status"] == "SAT_UNIT":
        return _finish(
            "SAT",
            "STAGE_2_UNIT_PROP",
            model=s2u["model"],
            proof_kind="witness",
            v_dim=n_vars,
            w_dim=0,
        )

    # Stage 2b: Semantic k<=5 F_2 XOR Extraction + Tseitin-XOR Extended-Resolution LRAT Proof!
    xors, units = extract_semantic_xors_with_cids(n_vars, clean_clauses, max_k=max_xor_k)
    all_eqs: list[tuple[tuple[int, ...], int, tuple[int, ...]]] = [
        ((v,), val, (cid,)) for v, val, cid in units
    ] + list(xors)
    if all_eqs:
        conflict_idx = find_gf2_conflict_subset(n_vars, all_eqs)
        if conflict_idx is not None:
            conflict_eqs = [all_eqs[i] for i in conflict_idx]
            lrat_txt, sm = emit_tseitin_xor_er_lrat(n_vars, clean_clauses, conflict_eqs)
            return _finish(
                "UNSAT",
                "STAGE_2_GF2_TSEITIN_XOR_ER",
                lrat_text=lrat_txt,
                proof_kind="lrat_extended_resolution",
                stage_metrics={**sm, "xors_extracted": len(xors)},
                v_dim=n_vars,
                w_dim=0,
            )

    # Stage 3 & 4: Hypergraph Independent-Set 2-SAT Split (V, W) + Leverage Ordering
    v_layer, w_cutset = hypergraph_2sat_split_standalone(n_vars, clean_clauses)
    w_ord = order_cutset_leverage(clean_clauses, w_cutset)

    # Stage 5: Proof-Emitting Tarjan 2-SAT Quotient Coset Oracle
    qres = solve_2sat_quotient_lrat(
        n_vars, clean_clauses, v_layer, w_ord, max_cosets=max_cosets
    )
    if qres["status"] == "SAT":
        return _finish(
            "SAT",
            "STAGE_5_2SAT_QUOTIENT",
            model=qres["model"],
            proof_kind="witness",
            stage_metrics={"coset_checks": qres["coset_checks"], "nodes": qres["nodes"]},
            v_dim=len(v_layer),
            w_dim=len(w_ord),
        )
    if qres["status"] == "UNSAT":
        return _finish(
            "UNSAT",
            "STAGE_5_2SAT_QUOTIENT",
            lrat_text=qres["lrat_text"],
            proof_kind="lrat_rup",
            stage_metrics={
                **qres["metrics"],
                "coset_checks": qres["coset_checks"],
                "nodes": qres["nodes"],
            },
            v_dim=len(v_layer),
            w_dim=len(w_ord),
        )

    return _finish(
        "UNKNOWN",
        "STAGE_5_BUDGET_REFUSAL",
        proof_kind="none",
        stage_metrics={"coset_checks": qres["coset_checks"], "nodes": qres["nodes"]},
        v_dim=len(v_layer),
        w_dim=len(w_ord),
    )


# =============================================================================
# 7. Standard Structured Benchmark Generators (Tseitin Graph + Noise, Horn, 2-SAT)
# =============================================================================


def build_tseitin_ring_chord_cnf(
    n_nodes: int,
    *,
    noise_clauses: int = 0,
    seed: int = 42,
) -> tuple[int, list[Clause]]:
    """Build an UNSAT 3-regular ring+chord Tseitin parity formula (+ optional 3-SAT noise)."""
    import random

    if n_nodes < 4 or n_nodes % 2 != 0:
        raise ValueError("n_nodes must be an even integer >= 4")
    edges: list[tuple[int, int]] = [(i, (i + 1) % n_nodes) for i in range(n_nodes)]
    for i in range(n_nodes // 2):
        edges.append((i, i + n_nodes // 2))
    n_vars = len(edges)
    inc: dict[int, list[int]] = defaultdict(list)
    for ei, (u, v) in enumerate(edges, start=1):
        inc[u].append(ei)
        inc[v].append(ei)
    clauses: list[Clause] = []
    for u in range(n_nodes):
        rhs = 1 if u == 0 else 0
        ev = inc[u]
        for mask in range(8):
            if mask.bit_count() % 2 != rhs:
                clauses.append([(-ev[b] if (mask >> b) & 1 else ev[b]) for b in range(3)])
    if noise_clauses > 0:
        rng = random.Random(seed)
        for _ in range(noise_clauses):
            vs = rng.sample(range(1, n_vars + 1), 3)
            clauses.append([(v if rng.random() < 0.5 else -v) for v in vs])
    return n_vars, clauses


def build_tseitin_expander_cnf(
    n_nodes: int,
    *,
    seed: int = 7,
) -> tuple[int, list[Clause]]:
    """Build a random 3-regular connected expander Tseitin UNSAT formula (Urquhart 1987).

    Forces exponential 2^{Omega(n)} proof size in plain Resolution / plain RUP, while
    Extended-Resolution Tseitin-XOR LRAT refutes it in polynomial O(n^2) steps!
    """
    import random

    if n_nodes < 6 or n_nodes % 2 != 0:
        raise ValueError("n_nodes must be an even integer >= 6")
    rng = random.Random(seed)
    # Construct a connected random 3-regular simple graph via cycle + random chord matching
    for _attempt in range(256):
        edges_set: set[tuple[int, int]] = set()
        for i in range(n_nodes):
            a, b = i, (i + 1) % n_nodes
            edges_set.add((a, b) if a < b else (b, a))
        perm = list(range(n_nodes))
        rng.shuffle(perm)
        ok = True
        for i in range(0, n_nodes, 2):
            a, b = perm[i], perm[i + 1]
            e = (a, b) if a < b else (b, a)
            if e in edges_set:
                ok = False
                break
            edges_set.add(e)
        if ok:
            edges = sorted(edges_set)
            break
    else:
        raise RuntimeError(f"Failed to sample simple 3-regular graph on {n_nodes} nodes")

    n_vars = len(edges)
    inc: dict[int, list[int]] = defaultdict(list)
    for ei, (u, v) in enumerate(edges, start=1):
        inc[u].append(ei)
        inc[v].append(ei)
    clauses: list[Clause] = []
    for u in range(n_nodes):
        rhs = 1 if u == 0 else 0
        ev = inc[u]
        for mask in range(8):
            if mask.bit_count() % 2 != rhs:
                clauses.append([(-ev[b] if (mask >> b) & 1 else ev[b]) for b in range(3)])
    return n_vars, clauses


# =============================================================================
# 8. Capability Envelope Entrypoint (`vl.capability-envelope.v1`)
# =============================================================================


def run_capability_proof_cascade(payload: dict[str, Any]) -> dict[str, Any]:
    """Capability-envelope callable matching `pnp.proof-emitting-cascade` contract."""
    if not isinstance(payload, dict):
        raise TypeError("payload must be a dict")
    n_vars = int(payload["n_vars"])
    clauses = payload["clauses"]
    max_xor_k = int(payload.get("max_xor_k", 5))
    max_cosets = int(payload.get("max_cosets", 8192))
    rec = run_proof_emitting_cascade(
        n_vars, clauses, max_xor_k=max_xor_k, max_cosets=max_cosets, verify_proof=True
    )
    sm = rec["stage_metrics"]
    return {
        "status": rec["status"],
        "resolved_stage": rec["resolved_stage"],
        "proof_kind": rec["proof_kind"],
        "verified": rec["verified"],
        "n_vars": rec["n_vars"],
        "n_clauses": rec["n_clauses"],
        "cnf_sha256": rec["cnf_sha256"],
        "lrat_sha256": rec["lrat_sha256"] or ("0" * 64),
        "rup_steps": int(sm.get("rup_steps", 0)),
        "rat_steps": int(sm.get("rat_steps", 0)),
        "deletions": int(sm.get("deletions", 0)),
        "dimacs_cnf": rec["dimacs_cnf"],
        "lrat_proof": rec["lrat_proof"] or "",
        "elapsed_us": int(rec["elapsed_us"]),
    }


def _cli_main() -> int:
    import sys

    raw = sys.stdin.read().strip()
    if not raw:
        n_v, cls = build_tseitin_ring_chord_cnf(6)
        payload: dict[str, Any] = {"n_vars": n_v, "clauses": cls}
    else:
        payload = json.loads(raw)
    out = run_capability_proof_cascade(payload)
    sys.stdout.write(json.dumps(out, sort_keys=True, separators=(",", ":")))
    return 0


if __name__ == "__main__":
    raise SystemExit(_cli_main())
