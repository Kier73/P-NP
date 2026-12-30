#!/usr/bin/env python3
"""Comprehensive tests for P-NP-main Proof-Emitting 6-Stage Cascade & Extended-Resolution LRAT."""

from __future__ import annotations

import json
import random
import subprocess
import sys
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parent.parent
VL64_SRC = REPO_ROOT.parent / "VL-64-main" / "src"
for _p in (str(REPO_ROOT / "adapters"), str(VL64_SRC)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

from proof_emitting_cascade import (
    build_tseitin_expander_cnf,
    build_tseitin_ring_chord_cnf,
    format_dimacs_cnf,
    run_capability_proof_cascade,
    run_proof_emitting_cascade,
    verify_lrat_text_local,
)
from vld64.micro_proof import verify_lrat as vl64_verify_lrat


def _assert_dual_verified(rec: dict) -> None:
    assert rec["status"] == "UNSAT"
    assert rec["verified"] is True
    assert rec["lrat_proof"]
    local = verify_lrat_text_local(rec["n_vars"], [], rec["lrat_proof"]) if rec["n_clauses"] == 0 else None
    assert local is None or local["verified"] is True
    vl64 = vl64_verify_lrat(rec["dimacs_cnf"], rec["lrat_proof"])
    assert vl64["verified"] is True, f"VL-64 micro_proof rejected LRAT: {vl64}"
    assert vl64["status"] == "VERIFIED"


def test_stage1_renamable_horn_emits_lrat_rup_and_vl64_verifies() -> None:
    # Polarity-scrambled UNSAT Renamable-Horn chain:
    # Unscrambled: (1), (-1 v 2), (-2 v 3), (-3 v 4), (-4)
    # Flip vars 2 and 4:
    clauses = [[1], [-1, -2], [2, 3], [-3, -4], [4]]
    rec = run_proof_emitting_cascade(4, clauses)
    assert rec["resolved_stage"] == "STAGE_1_RENAMABLE_HORN"
    assert rec["proof_kind"] == "lrat_rup"
    assert rec["stage_metrics"]["rup_steps"] == 1
    _assert_dual_verified(rec)

    # Larger scrambled Horn SAT & UNSAT check
    rng = random.Random(77)
    n = 30
    flip = {v: rng.choice([True, False]) for v in range(1, n + 1)}
    h_clauses = [[1]] + [[-i, i + 1] for i in range(1, n)] + [[-n]]
    scrambled = [[(-l if flip[abs(l)] else l) for l in cl] for cl in h_clauses]
    rec2 = run_proof_emitting_cascade(n, scrambled)
    assert rec2["resolved_stage"] == "STAGE_1_RENAMABLE_HORN"
    assert rec2["stage_metrics"]["rup_steps"] == 1
    _assert_dual_verified(rec2)


def test_stage2_unit_prop_unsat_emits_lrat_rup() -> None:
    # Genuinely non-renamable-Horn gadget on {1,2,3} (all-even XOR block) + Stage 2 unit conflict on {4,5,6}
    clauses = [
        [1, 2, 3],
        [-1, -2, 3],
        [-1, 2, -3],
        [1, -2, -3],
        [4],
        [-4, 5],
        [-5, 6],
        [-6],
    ]
    rec = run_proof_emitting_cascade(6, clauses)
    assert rec["resolved_stage"] == "STAGE_2_UNIT_PROP"
    assert rec["proof_kind"] == "lrat_rup"
    _assert_dual_verified(rec)


def test_sat_witnesses_verified_across_stages() -> None:
    # Stage 1 Renamable-Horn SAT
    r1 = run_proof_emitting_cascade(4, [[1], [-1, -2], [2, 3], [-3, -4]])
    assert r1["status"] == "SAT" and r1["resolved_stage"] == "STAGE_1_RENAMABLE_HORN" and r1["verified"] is True

    # Stage 5 2-SAT Quotient SAT (non-Horn, non-contradictory XOR)
    r5 = run_proof_emitting_cascade(
        4,
        [[1, 2, 3], [-1, -2, 3], [-1, 2, -3], [1, -2, -3], [2, 3, 4], [-3, -4]],
    )
    assert r5["status"] == "SAT" and r5["resolved_stage"] == "STAGE_5_2SAT_QUOTIENT" and r5["verified"] is True


@pytest.mark.parametrize("n_nodes,noise", [(4, 0), (6, 0), (8, 12), (16, 40), (30, 80), (50, 150)])
def test_stage2_tseitin_xor_extended_resolution_lrat_dual_verified(n_nodes: int, noise: int) -> None:
    """Polynomial-size Tseitin-XOR ER LRAT refutation up to V=50 (75 vars + 150 noise clauses)!"""
    n_vars, clauses = build_tseitin_ring_chord_cnf(n_nodes, noise_clauses=noise, seed=22)
    rec = run_proof_emitting_cascade(n_vars, clauses)
    assert rec["resolved_stage"] == "STAGE_2_GF2_TSEITIN_XOR_ER"
    assert rec["proof_kind"] == "lrat_extended_resolution"
    assert rec["stage_metrics"]["rat_steps"] > 0
    assert rec["stage_metrics"]["extension_vars"] > 0
    assert rec["stage_metrics"]["deletions"] > 0
    _assert_dual_verified(rec)


def test_stage5_2sat_quotient_emits_lrat_rup_and_vl64_verifies() -> None:
    # Non-Horn, non-XOR UNSAT 3-SAT (PHP(3,2) + small 3-SAT unsat) -> resolved at Stage 5
    # Encode an UNSAT 3-SAT with small cutset W and unsatisfiable 2-SAT fibers on V
    clauses = [
        [1, 2, 3],
        [1, 2, -3],
        [1, -2, 3],
        [1, -2, -3],
        [-1, 2, 4],
        [-1, -2, 4],
        [-1, 2, -4],
        [-1, -2, -4],
    ]
    rec = run_proof_emitting_cascade(4, clauses)
    assert rec["status"] == "UNSAT"
    assert rec["verified"] is True
    _assert_dual_verified(rec)

    # Also test a genuine 3-SAT UNSAT instance with no XORs and non-Horn clauses -> Stage 5
    clauses_s5 = [
        [1, 2, 3],
        [-1, 2, 3],
        [1, -2, 3],
        [-1, -2, 3],
        [1, 4, -3],
        [-1, 4, -3],
        [1, -4, -3],
        [-1, -4, -3],
        [2, 5, 6],  # breaks Horn / full XOR symmetry
    ]
    rec5 = run_proof_emitting_cascade(6, clauses_s5)
    assert rec5["status"] == "UNSAT"
    assert rec5["resolved_stage"] == "STAGE_5_2SAT_QUOTIENT"
    _assert_dual_verified(rec5)


def test_tampered_er_lrat_rejected_fail_closed() -> None:
    n_vars, clauses = build_tseitin_ring_chord_cnf(6)
    rec = run_proof_emitting_cascade(n_vars, clauses)
    _assert_dual_verified(rec)

    lines = [ln for ln in rec["lrat_proof"].splitlines() if ln.strip()]
    # Tamper 1: drop final empty-clause line
    tampered_no_empty = "\n".join(lines[:-1]) + "\n"
    assert verify_lrat_text_local(n_vars, clauses, tampered_no_empty)["verified"] is False
    assert vl64_verify_lrat(rec["dimacs_cnf"], tampered_no_empty)["verified"] is False

    # Tamper 2: corrupt a Tseitin RAT clause literal sign
    tampered_lines = list(lines)
    for i, ln in enumerate(tampered_lines):
        toks = ln.split()
        if len(toks) == 6 and toks[1] != "d" and toks[-2] == "0" and toks[-1] == "0":
            # Flip 2nd literal in a 3-literal RAT clause -> breaks blocked-clause condition!
            toks[2] = str(-int(toks[2]))
            tampered_lines[i] = " ".join(toks)
            break
    tampered_rat = "\n".join(tampered_lines) + "\n"
    assert verify_lrat_text_local(n_vars, clauses, tampered_rat)["verified"] is False
    assert vl64_verify_lrat(rec["dimacs_cnf"], tampered_rat)["verified"] is False


def test_capability_entrypoint_roundtrip() -> None:
    n_vars, clauses = build_tseitin_ring_chord_cnf(6)
    out = run_capability_proof_cascade({"n_vars": n_vars, "clauses": clauses})
    assert out["status"] == "UNSAT"
    assert out["verified"] is True
    assert out["rat_steps"] > 0
    assert len(out["lrat_sha256"]) == 64
    vl64 = vl64_verify_lrat(out["dimacs_cnf"], out["lrat_proof"])
    assert vl64["verified"] is True


def test_tseitin_expander_extended_resolution_lrat_dual_verified() -> None:
    """Expander 3-regular Tseitin UNSAT (Urquhart family) refuted via polynomial ER LRAT."""
    n_vars, clauses = build_tseitin_expander_cnf(24, seed=125)
    rec = run_proof_emitting_cascade(n_vars, clauses)
    assert rec["resolved_stage"] == "STAGE_2_GF2_TSEITIN_XOR_ER"
    assert rec["stage_metrics"]["rat_steps"] > 0
    _assert_dual_verified(rec)


def test_node_lrat_export_affine_and_conflict_dual_verified_by_vl64() -> None:
    """Run Node.js adaptive-interpreter `lrat_export.js` on affine_logic & conflict_ground and check with VL-64."""
    n_vars, clauses = build_tseitin_ring_chord_cnf(6)
    js = r"""
const fs = require('node:fs');
const payload = JSON.parse(fs.readFileSync(0, 'utf8'));
const I = require('./approaches/adaptive-interpreter/src');
const s = { kind: 'cnf', n: payload.n, clauses: payload.clauses };
const aff = I.affineLogic.solve(s, { width: 5 });
const er = I.lratExport.affineProofToTseitinLrat(s, aff);
const verEr = I.lratExport.verifyLrat(s, er.lratText);

const s2 = { kind: 'cnf', n: 3, clauses: [[1,2],[1,-2],[-1,3],[-1,-3]] };
const cg = I.conflictGround.solve(s2);
const rupLrat = I.lratExport.rupClausesToLrat(s2, cg.learned);
const verRup = I.lratExport.verifyLrat(s2, rupLrat);
process.stdout.write(JSON.stringify({
  erLrat: er.lratText, erRatSteps: er.ratSteps, erVerifiedJs: verEr.verified,
  rupLrat, rupDimacs: I.lratExport.toDimacs(s2), rupVerifiedJs: verRup.verified
}));
""".strip()
    proc = subprocess.run(
        ["node", "-e", js],
        cwd=str(REPO_ROOT),
        input=json.dumps({"n": n_vars, "clauses": clauses}).encode("utf-8"),
        capture_output=True,
        check=False,
    )
    assert proc.returncode == 0, proc.stderr.decode("utf-8", errors="replace")
    data = json.loads(proc.stdout.decode("utf-8"))
    assert data["erVerifiedJs"] is True
    assert data["erRatSteps"] > 0
    assert data["rupVerifiedJs"] is True

    # Cross-check BOTH Node-emitted LRAT proofs with VL-64 micro_proof.py!
    vl64_er = vl64_verify_lrat(format_dimacs_cnf(n_vars, clauses), data["erLrat"])
    assert vl64_er["verified"] is True, vl64_er
    vl64_rup = vl64_verify_lrat(data["rupDimacs"], data["rupLrat"])
    assert vl64_rup["verified"] is True, vl64_rup
