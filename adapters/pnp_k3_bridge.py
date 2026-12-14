#!/usr/bin/env python3
"""Zero-dependency K3 Ground-Navigation adapter for The Virtual Layer and AlgoSolve.

Mathematical shape:
  G(F) = (S, T, O, I, E),  W(F) = {w in {0,1}^n : F(w) = 1},  I in {decision, count}
  K3(G, I) in {CERTIFIED_YES, CERTIFIED_NO, UNKNOWN}
  nu = SHA256(domain || 0x00 || canon(B \\ {nu}))
  C_total = C_form + C_nav + C_verify   (strictly integer, zero floats)

Contracts targeted:
  - The Virtual Layer (#43): canonical zero-float boundary (`contains_float == False`),
    domain-separated SHA-256 digest, fail-closed epistemic tier (`WITNESS_GROUNDED`
    vs `REFUSAL_GROUNDED`), and VLRouter task receipt envelope.
  - AlgoSolve (#42): `{"n_vars": n, "clauses": clauses}` solver entrypoint and
    structured `InvariantTaxonomy` / Complexity Obstruction Atlas record export.
"""

from __future__ import annotations

import hashlib
import json
import shutil
import subprocess
import sys
from pathlib import Path
from time import perf_counter_ns
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
DGN_DIR = REPO_ROOT / "approaches" / "direct-ground-navigation"
SPN_DIR = DGN_DIR / "spectral_phase_navigation"
SG037_MODULE = REPO_ROOT / "approaches" / "adaptive-interpreter" / "src" / "algorithm_formation.js"

for _p in (str(DGN_DIR), str(SPN_DIR)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

from direct_sat_compiler import source_digest, validate_cnf  # noqa: E402
from language_choice_sat import compile_language, verify_language_receipt  # noqa: E402

RECEIPT_SCHEMA = "p-np.k3-ground-receipt.v1"
OBSTRUCTION_SCHEMA = "p-np.obstruction-record.v1"
VL_TASK_SCHEMA = "vl.pnp-ground-task-receipt.v1"


def contains_float(value: Any) -> bool:
    """Return True iff any nested key or value is a Python float."""
    if isinstance(value, float):
        return True
    if isinstance(value, dict):
        return any(contains_float(k) or contains_float(v) for k, v in value.items())
    if isinstance(value, (list, tuple)):
        return any(contains_float(item) for item in value)
    return False


def _sanitize_zero_float(value: Any) -> Any:
    """Convert any observed_ms/total_ms floats from legacy ledgers into integer *_us."""
    if isinstance(value, bool) or value is None or isinstance(value, (int, str)):
        return value
    if isinstance(value, float):
        return int(round(value * 1000))
    if isinstance(value, list):
        return [_sanitize_zero_float(item) for item in value]
    if isinstance(value, tuple):
        return [_sanitize_zero_float(item) for item in value]
    if isinstance(value, dict):
        out: dict[str, Any] = {}
        for k, v in value.items():
            if isinstance(v, float) and isinstance(k, str) and k.endswith("_ms"):
                out[k[:-3] + "_us"] = int(round(v * 1000))
            else:
                out[k] = _sanitize_zero_float(v)
        return out
    raise TypeError(f"Unsupported non-canonical type: {type(value).__name__}")


def canonical_json_bytes(payload: Any) -> bytes:
    """Deterministic ASCII canonical JSON bytes; rejects floats fail-closed."""
    if contains_float(payload):
        raise ValueError("Canonical zero-float boundary violated: float detected")
    return json.dumps(
        payload,
        sort_keys=True,
        separators=(",", ":"),
        ensure_ascii=True,
        allow_nan=False,
    ).encode("utf-8")


def domain_digest(domain: str, payload: dict[str, Any], *, exclude_key: str = "receipt_digest") -> str:
    """Compute SHA256(domain || 0x00 || canon(payload \\ {exclude_key}))."""
    body = {k: v for k, v in payload.items() if k != exclude_key}
    h = hashlib.sha256()
    h.update(domain.encode("utf-8"))
    h.update(b"\x00")
    h.update(canonical_json_bytes(body))
    return h.hexdigest()


def source_cnf_digest(clauses: list[list[int]], n: int) -> str:
    """Canonical SHA-256 digest of a validated CNF source."""
    validate_cnf(clauses, n)
    return source_digest(clauses, n)


def _k3_from_outcome(goal: str, result: str) -> tuple[str, str]:
    """Map exact solver result to (k3_verdict, epistemic_tier)."""
    if result == "UNKNOWN":
        return "UNKNOWN", "REFUSAL_GROUNDED"
    if goal == "decision":
        if result == "SAT":
            return "CERTIFIED_YES", "WITNESS_GROUNDED"
        if result == "UNSAT":
            return "CERTIFIED_NO", "WITNESS_GROUNDED"
    elif goal == "count":
        count_val = int(result)
        if count_val > 0:
            return "CERTIFIED_YES", "WITNESS_GROUNDED"
        if count_val == 0:
            return "CERTIFIED_NO", "WITNESS_GROUNDED"
    raise ValueError(f"Invalid (goal={goal!r}, result={result!r}) combination")


def _extract_spn009_costs(raw_receipt: dict[str, Any], total_us: int) -> dict[str, int]:
    """Extract integer (form_units, nav_units, verify_units, total_us) from SPN-009."""
    ledger = raw_receipt.get("cost_ledger", {})
    attempts = ledger.get("attempts", [])
    form_units = 0
    nav_units = 0
    for att in attempts:
        lang = att.get("language", "")
        obs_us = int(round(float(att.get("observed_ms", 0)) * 1000))
        if any(tag in lang for tag in ("recognition", "preflight", "probe", "formation")):
            form_units += max(1, obs_us)
        else:
            nav_units += max(1, int(att.get("nodes", 0)) + int(att.get("projected_entries", 0)) + obs_us)
    verify_units = max(1, int(round(float(ledger.get("independent_check_ms", 0)) * 1000)))
    return {
        "form_units": int(form_units),
        "nav_units": int(nav_units),
        "verify_units": int(verify_units),
        "total_us": int(total_us),
    }


def _run_sg037_node(
    clauses: list[list[int]],
    n: int,
    *,
    work: int | None = None,
    pilot: bool = True,
    seed: int = 33033,
    route_excluded: bool = True,
) -> dict[str, Any]:
    """Execute SG-036/SG-037 algorithm_formation.js via Node.js and independently verify."""
    node_bin = shutil.which("node")
    if not node_bin:
        raise RuntimeError("Node.js runtime not found on PATH for sg037 backend")
    if not SG037_MODULE.is_file():
        raise FileNotFoundError(f"Missing SG-037 module: {SG037_MODULE}")

    js_script = r"""
const fs = require('node:fs');
const payload = JSON.parse(fs.readFileSync(0, 'utf8'));
const F = require(payload.modulePath);
const src = { kind: 'cnf', n: payload.n, clauses: payload.clauses };
const opts = { pilot: payload.pilot, seed: payload.seed, routeExcluded: payload.routeExcluded };
if (payload.work !== null) opts.work = payload.work;
const res = F.run(src, opts);
const audit = {};
let verified = false;
if (res.status === 'SAT' || res.status === 'UNSAT') {
  verified = F.verify(src, res, undefined, audit);
} else if (res.status === 'UNKNOWN' && res.reason === 'language-excluded') {
  verified = F.verifyFailure(src, res, undefined, audit);
} else {
  verified = true;
  audit.work = 0;
}
process.stdout.write(JSON.stringify({ result: res, verified: Boolean(verified), verifyWork: audit.work || 0 }));
""".strip()

    req = {
        "modulePath": str(SG037_MODULE),
        "n": n,
        "clauses": clauses,
        "work": work,
        "pilot": pilot,
        "seed": seed,
        "routeExcluded": route_excluded,
    }
    proc = subprocess.run(
        [node_bin, "-e", js_script],
        input=json.dumps(req, separators=(",", ":")).encode("utf-8"),
        capture_output=True,
        check=False,
    )
    if proc.returncode != 0:
        err = proc.stderr.decode("utf-8", errors="replace").strip()
        raise RuntimeError(f"SG-037 Node execution failed (rc={proc.returncode}): {err}")
    return json.loads(proc.stdout.decode("utf-8"))


def _verify_sg037_node(clauses: list[list[int]], n: int, raw_sg037: dict[str, Any]) -> bool:
    """Independently replay SG-037 verification in a fresh Node process."""
    node_bin = shutil.which("node")
    if not node_bin:
        return False
    js_script = r"""
const fs = require('node:fs');
const payload = JSON.parse(fs.readFileSync(0, 'utf8'));
const F = require(payload.modulePath);
const src = { kind: 'cnf', n: payload.n, clauses: payload.clauses };
const res = payload.raw;
let ok = false;
if (res.status === 'SAT' || res.status === 'UNSAT') {
  ok = F.verify(src, res);
} else if (res.status === 'UNKNOWN' && res.reason === 'language-excluded') {
  ok = F.verifyFailure(src, res);
} else if (res.status === 'UNKNOWN') {
  ok = res.source === JSON.stringify(src);
}
process.stdout.write(JSON.stringify({ ok: Boolean(ok) }));
""".strip()
    req = {"modulePath": str(SG037_MODULE), "n": n, "clauses": clauses, "raw": raw_sg037}
    proc = subprocess.run(
        [node_bin, "-e", js_script],
        input=json.dumps(req, separators=(",", ":")).encode("utf-8"),
        capture_output=True,
        check=False,
    )
    if proc.returncode != 0:
        return False
    return bool(json.loads(proc.stdout.decode("utf-8")).get("ok", False))


def solve_k3_ground(
    clauses: list[list[int]],
    n: int,
    *,
    goal: str = "decision",
    backend: str = "spn009",
    node_budget: int = 512,
    rank_cap: int = 3,
    spectral_state_cap: int = 512,
    frontier_cell_cap: int = 200000,
    sfi_free_cap: int = 12,
    sfi_partition_size: int = 512,
    allow_sfi: bool = True,
    sg037_work: int | None = None,
    sg037_pilot: bool = True,
    sg037_seed: int = 33033,
    sg037_route_excluded: bool = True,
) -> dict[str, Any]:
    """Solve a CNF Ground and emit a canonical zero-float K3 receipt."""
    validate_cnf(clauses, n)
    if goal not in ("decision", "count"):
        raise ValueError("goal must be 'decision' or 'count'")
    if backend not in ("spn009", "sg037"):
        raise ValueError("backend must be 'spn009' or 'sg037'")
    if backend == "sg037" and goal != "decision":
        raise ValueError("sg037 backend supports goal='decision' only")

    t0_ns = perf_counter_ns()
    src_sha = source_digest(clauses, n)

    if backend == "spn009":
        raw = compile_language(
            clauses,
            n,
            goal=goal,
            node_budget=node_budget,
            rank_cap=rank_cap,
            spectral_state_cap=spectral_state_cap,
            frontier_cell_cap=frontier_cell_cap,
            sfi_free_cap=sfi_free_cap,
            sfi_partition_size=sfi_partition_size,
            allow_sfi=allow_sfi,
        )
        total_us = max(1, (perf_counter_ns() - t0_ns) // 1000)
        result = str(raw["result"])
        k3_verdict, epistemic_tier = _k3_from_outcome(goal, result)
        language = str(raw["language"])
        cost_vector = _extract_spn009_costs(raw, total_us)
        refusal_reason = raw["proof"].get("reason") if result == "UNKNOWN" else None
        gate_info = None
        sanitized_proof = _sanitize_zero_float(raw["proof"])
        sanitized_ledger = _sanitize_zero_float(raw["cost_ledger"])
    else:
        if any(len(c) > 3 for c in clauses):
            raise ValueError("sg037 backend requires 3-CNF (clause length <= 3)")
        node_out = _run_sg037_node(
            clauses,
            n,
            work=sg037_work,
            pilot=sg037_pilot,
            seed=sg037_seed,
            route_excluded=sg037_route_excluded,
        )
        total_us = max(1, (perf_counter_ns() - t0_ns) // 1000)
        raw = node_out["result"]
        if not node_out["verified"]:
            raise AssertionError("SG-037 independent verification failed")
        result = str(raw["status"])
        k3_verdict, epistemic_tier = _k3_from_outcome("decision", result)
        language = str(raw.get("method") or raw.get("reason") or "sg037")
        metrics = raw.get("metrics", {})
        attempts = metrics.get("attempts", [])
        form_units = sum(
            int(a.get("work", 0))
            for a in attempts
            if a.get("method") in ("renamable-horn", "consensus-contraction", "algorithm-space-gate")
        )
        total_work = int(metrics.get("work", 0))
        nav_units = max(0, total_work - form_units)
        cost_vector = {
            "form_units": form_units,
            "nav_units": nav_units,
            "verify_units": int(node_out.get("verifyWork", 0)),
            "total_us": int(total_us),
        }
        refusal_reason = raw.get("reason") if result == "UNKNOWN" else None
        gate_attempt = next((a for a in attempts if a.get("method") == "algorithm-space-gate"), None)
        gate_info = (
            {
                "kind": "renamable-horn-backdoor-exclusion",
                "lower": int(raw["gate"]["lower"]),
                "bound": int(gate_attempt["bound"]) if gate_attempt and gate_attempt.get("bound") is not None else None,
            }
            if raw.get("gate")
            else None
        )
        sanitized_proof = _sanitize_zero_float(raw)
        sanitized_ledger = _sanitize_zero_float({"attempts": attempts, "cap": metrics.get("cap", 0)})

    receipt: dict[str, Any] = {
        "schema": RECEIPT_SCHEMA,
        "backend": backend,
        "goal": goal,
        "source_n": int(n),
        "source_clauses": len(clauses),
        "source_digest": src_sha,
        "result": result,
        "k3_verdict": k3_verdict,
        "epistemic_tier": epistemic_tier,
        "language": language,
        "refusal_reason": refusal_reason,
        "gate": gate_info,
        "cost_vector": cost_vector,
        "proof": sanitized_proof,
        "ledger": sanitized_ledger,
    }
    receipt["receipt_digest"] = domain_digest(RECEIPT_SCHEMA, receipt)
    if contains_float(receipt):
        raise AssertionError("Zero-float invariant violated in emitted K3 receipt")
    return receipt


def verify_k3_receipt(
    clauses: list[list[int]],
    n: int,
    receipt: dict[str, Any],
    *,
    frontier_cell_cap: int = 200000,
) -> bool:
    """Fail-closed independent verification of a K3 Ground-Navigation receipt."""
    try:
        validate_cnf(clauses, n)
        if not isinstance(receipt, dict) or contains_float(receipt):
            return False
        if receipt.get("schema") != RECEIPT_SCHEMA:
            return False
        if receipt.get("source_n") != int(n) or receipt.get("source_clauses") != len(clauses):
            return False
        if receipt.get("source_digest") != source_digest(clauses, n):
            return False
        expected_digest = domain_digest(RECEIPT_SCHEMA, receipt)
        if receipt.get("receipt_digest") != expected_digest:
            return False

        goal = receipt.get("goal")
        result = receipt.get("result")
        expected_k3, expected_tier = _k3_from_outcome(goal, result)
        if receipt.get("k3_verdict") != expected_k3 or receipt.get("epistemic_tier") != expected_tier:
            return False

        backend = receipt.get("backend")
        if backend == "spn009":
            reconstructed = {
                "version": "SPN-009-language-choice-v1",
                "source_sha256": receipt["source_digest"],
                "goal": goal,
                "result": result,
                "language": receipt["language"],
                "proof": receipt["proof"],
            }
            verified_result = verify_language_receipt(
                clauses, n, reconstructed, frontier_cell_cap=frontier_cell_cap
            )
            return str(verified_result) == str(result)
        if backend == "sg037":
            raw = receipt.get("proof")
            if not isinstance(raw, dict) or raw.get("status") != result:
                return False
            return _verify_sg037_node(clauses, n, raw)
        return False
    except Exception:
        return False


def to_algosolve_obstruction(
    receipt: dict[str, Any],
    *,
    atlas_id: str | None = None,
) -> dict[str, Any]:
    """Export an explicit refusal or language-exclusion receipt for AlgoSolve InvariantTaxonomy."""
    if contains_float(receipt):
        raise ValueError("Input receipt violates zero-float boundary")
    record: dict[str, Any] = {
        "schema": OBSTRUCTION_SCHEMA,
        "atlas_id": atlas_id,
        "source_digest": receipt["source_digest"],
        "source_n": receipt["source_n"],
        "source_clauses": receipt["source_clauses"],
        "backend": receipt["backend"],
        "language": receipt["language"],
        "k3_verdict": receipt["k3_verdict"],
        "reason": receipt.get("refusal_reason") or "language-excluded",
        "gate": receipt.get("gate"),
        "cost_vector": receipt["cost_vector"],
        "proposed_next_language": (
            "source_derived_nonlocal_quotient"
            if receipt.get("gate")
            else "radial_cascade_or_separator_quotient"
        ),
    }
    record["record_digest"] = domain_digest(OBSTRUCTION_SCHEMA, record, exclude_key="record_digest")
    return record


def to_vl_task_receipt(
    receipt: dict[str, Any],
    *,
    task_id: str | None = None,
) -> dict[str, Any]:
    """Wrap a verified K3 receipt into The Virtual Layer's canonical zero-float VLRouter envelope."""
    if contains_float(receipt):
        raise ValueError("Input receipt violates zero-float boundary")
    envelope: dict[str, Any] = {
        "schema": VL_TASK_SCHEMA,
        "task_id": task_id or f"pnp:{receipt['source_digest'][:16]}",
        "contains_float": False,
        "source_digest": receipt["source_digest"],
        "k3_verdict": receipt["k3_verdict"],
        "epistemic_tier": receipt["epistemic_tier"],
        "goal": receipt["goal"],
        "result": receipt["result"],
        "language": receipt["language"],
        "cost_vector": receipt["cost_vector"],
        "pnp_receipt_digest": receipt["receipt_digest"],
        "obstruction": (
            to_algosolve_obstruction(receipt)
            if receipt["k3_verdict"] == "UNKNOWN" or receipt.get("gate") is not None
            else None
        ),
    }
    envelope["receipt_digest"] = domain_digest(VL_TASK_SCHEMA, envelope)
    return envelope


def solve_for_algosolve(
    problem: dict[str, Any],
    *,
    goal: str = "decision",
    backend: str = "spn009",
    **kwargs: Any,
) -> dict[str, Any]:
    """AlgoSolve-compatible entrypoint accepting `{'n_vars': n, 'clauses': clauses}`."""
    if not isinstance(problem, dict) or "n_vars" not in problem or "clauses" not in problem:
        raise ValueError("problem must be a dict with 'n_vars' and 'clauses'")
    n = int(problem["n_vars"])
    clauses = problem["clauses"]
    receipt = solve_k3_ground(clauses, n, goal=goal, backend=backend, **kwargs)
    verified = verify_k3_receipt(clauses, n, receipt)
    obstruction = (
        to_algosolve_obstruction(receipt)
        if receipt["k3_verdict"] == "UNKNOWN" or receipt.get("gate") is not None
        else None
    )
    return {
        "status": receipt["result"],
        "k3_verdict": receipt["k3_verdict"],
        "epistemic_tier": receipt["epistemic_tier"],
        "verified": verified,
        "perspective": f"p-np:{receipt['backend']}:{receipt['language']}",
        "cost_vector": receipt["cost_vector"],
        "receipt": receipt,
        "vl_envelope": to_vl_task_receipt(receipt),
        "obstruction": obstruction,
    }
