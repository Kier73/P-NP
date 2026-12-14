#!/usr/bin/env python3
"""Unit tests for the zero-dependency P-NP K3 Ground-Navigation adapter."""

from __future__ import annotations

import copy
import shutil
import unittest

from adapters.pnp_k3_bridge import (
    OBSTRUCTION_SCHEMA,
    RECEIPT_SCHEMA,
    VL_TASK_SCHEMA,
    canonical_json_bytes,
    contains_float,
    domain_digest,
    solve_for_algosolve,
    solve_k3_ground,
    to_algosolve_obstruction,
    to_vl_task_receipt,
    verify_k3_receipt,
)


def _sg037_gadget_family(k: int, *, unsat: bool = False) -> tuple[list[list[int]], int]:
    """Exact SG-037 12-gadget Horn-backdoor exclusion family."""
    n = 6 * k + (3 if unsat else 0)
    clauses: list[list[int]] = []
    for j in range(k):
        a = 6 * j + 1
        b = a + 1
        for t, (sx, sy) in enumerate(((1, 1), (1, -1), (-1, 1), (-1, -1))):
            clauses.append([sx * a, sy * b, a + 2 + t])
    if unsat:
        x, y, z = 6 * k + 1, 6 * k + 2, 6 * k + 3
        clauses.extend([[-x, y], [x, -y], [-y, z], [y, -z], [x, z], [-x, -z]])
    return clauses, n


class TestPnpK3Bridge(unittest.TestCase):
    def test_zero_float_and_domain_digest(self) -> None:
        self.assertFalse(contains_float({"a": 1, "b": ["x", True, None]}))
        self.assertTrue(contains_float({"a": 1, "b": [0.5]}))
        with self.assertRaises(ValueError):
            canonical_json_bytes({"bad": 1.25})
        payload = {"schema": RECEIPT_SCHEMA, "x": 42}
        d1 = domain_digest(RECEIPT_SCHEMA, payload)
        d2 = domain_digest("other.domain.v1", payload)
        self.assertNotEqual(d1, d2)

    def test_spn009_xor_sat_and_exact_count(self) -> None:
        # x1 XOR x2 = 1  <=>  (x1 v x2) ^ (~x1 v ~x2)
        clauses = [[1, 2], [-1, -2]]
        n = 3  # x3 is free => 4 models
        rec_dec = solve_k3_ground(clauses, n, goal="decision", backend="spn009")
        self.assertFalse(contains_float(rec_dec))
        self.assertEqual(rec_dec["k3_verdict"], "CERTIFIED_YES")
        self.assertEqual(rec_dec["epistemic_tier"], "WITNESS_GROUNDED")
        self.assertEqual(rec_dec["result"], "SAT")
        self.assertTrue(verify_k3_receipt(clauses, n, rec_dec))

        rec_cnt = solve_k3_ground(clauses, n, goal="count", backend="spn009")
        self.assertFalse(contains_float(rec_cnt))
        self.assertEqual(rec_cnt["k3_verdict"], "CERTIFIED_YES")
        self.assertEqual(rec_cnt["result"], "4")
        self.assertTrue(verify_k3_receipt(clauses, n, rec_cnt))

    def test_spn009_unsat_and_empty_clause(self) -> None:
        # Inconsistent XOR: x1=1, x2=1, x1 XOR x2 = 1
        clauses = [[1], [2], [1, 2], [-1, -2]]
        rec = solve_k3_ground(clauses, 2, goal="decision", backend="spn009")
        self.assertEqual(rec["k3_verdict"], "CERTIFIED_NO")
        self.assertEqual(rec["epistemic_tier"], "WITNESS_GROUNDED")
        self.assertEqual(rec["result"], "UNSAT")
        self.assertTrue(verify_k3_receipt(clauses, 2, rec))

        rec_empty = solve_k3_ground([[]], 1, goal="count", backend="spn009")
        self.assertEqual(rec_empty["k3_verdict"], "CERTIFIED_NO")
        self.assertEqual(rec_empty["result"], "0")
        self.assertTrue(verify_k3_receipt([[]], 1, rec_empty))

    def test_spn009_explicit_refusal_and_obstruction_export(self) -> None:
        # Non-XOR 3-CNF with node_budget=1 forces explicit UNKNOWN refusal
        clauses = [
            [1, 2, 3], [-1, 2, 4], [1, -2, 5], [-1, -2, 6],
            [3, 4, -5], [-3, 5, -6], [2, -4, 6], [-2, -3, -6],
        ]
        rec = solve_k3_ground(clauses, 6, goal="decision", backend="spn009", node_budget=1)
        self.assertFalse(contains_float(rec))
        self.assertEqual(rec["result"], "UNKNOWN")
        self.assertEqual(rec["k3_verdict"], "UNKNOWN")
        self.assertEqual(rec["epistemic_tier"], "REFUSAL_GROUNDED")
        self.assertTrue(verify_k3_receipt(clauses, 6, rec))

        obs = to_algosolve_obstruction(rec, atlas_id="A-TEST-01")
        self.assertFalse(contains_float(obs))
        self.assertEqual(obs["schema"], OBSTRUCTION_SCHEMA)
        self.assertEqual(obs["atlas_id"], "A-TEST-01")
        self.assertEqual(obs["k3_verdict"], "UNKNOWN")

        vl_env = to_vl_task_receipt(rec, task_id="vl-task-refusal-1")
        self.assertFalse(contains_float(vl_env))
        self.assertEqual(vl_env["schema"], VL_TASK_SCHEMA)
        self.assertEqual(vl_env["epistemic_tier"], "REFUSAL_GROUNDED")
        self.assertIsNotNone(vl_env["obstruction"])

    def test_tamper_rejection(self) -> None:
        clauses = [[1, 2], [-1, 2]]
        rec = solve_k3_ground(clauses, 2, goal="decision", backend="spn009")
        self.assertTrue(verify_k3_receipt(clauses, 2, rec))

        # Tamper result without updating digest
        bad1 = copy.deepcopy(rec)
        bad1["result"] = "UNSAT"
        self.assertFalse(verify_k3_receipt(clauses, 2, bad1))

        # Tamper witness and recompute digest -> independent verifier must reject
        bad2 = copy.deepcopy(rec)
        bad2["k3_verdict"] = "CERTIFIED_NO"
        bad2["result"] = "UNSAT"
        bad2["receipt_digest"] = domain_digest(RECEIPT_SCHEMA, bad2)
        self.assertFalse(verify_k3_receipt(clauses, 2, bad2))

        # Float injection must be rejected fail-closed
        bad3 = copy.deepcopy(rec)
        bad3["cost_vector"]["total_us"] = 1.5
        self.assertFalse(verify_k3_receipt(clauses, 2, bad3))

    def test_algosolve_entrypoint(self) -> None:
        problem = {"n_vars": 3, "clauses": [[1, -2], [2, 3], [-1, -3]]}
        out = solve_for_algosolve(problem, goal="decision")
        self.assertTrue(out["verified"])
        self.assertEqual(out["k3_verdict"], "CERTIFIED_YES")
        self.assertEqual(out["epistemic_tier"], "WITNESS_GROUNDED")
        self.assertTrue(out["perspective"].startswith("p-np:spn009:"))
        self.assertFalse(contains_float(out["receipt"]))
        self.assertFalse(contains_float(out["vl_envelope"]))

    @unittest.skipUnless(shutil.which("node"), "Node.js required for SG-037 bridge test")
    def test_sg037_obstruction_routing_sat_and_unsat(self) -> None:
        for unsat, expected_k3 in ((False, "CERTIFIED_YES"), (True, "CERTIFIED_NO")):
            clauses, n = _sg037_gadget_family(12, unsat=unsat)
            # Legacy stop-at-gate -> explicit UNKNOWN with certified Horn backdoor gate
            legacy = solve_k3_ground(
                clauses, n, goal="decision", backend="sg037",
                sg037_pilot=False, sg037_route_excluded=False,
            )
            self.assertFalse(contains_float(legacy))
            self.assertEqual(legacy["k3_verdict"], "UNKNOWN")
            self.assertEqual(legacy["epistemic_tier"], "REFUSAL_GROUNDED")
            self.assertIsNotNone(legacy["gate"])
            self.assertGreater(legacy["gate"]["lower"], legacy["gate"]["bound"])
            self.assertTrue(verify_k3_receipt(clauses, n, legacy))

            # Routed portfolio -> certified SAT/UNSAT with preserved gate
            routed = solve_k3_ground(
                clauses, n, goal="decision", backend="sg037",
                sg037_pilot=False, sg037_route_excluded=True,
            )
            self.assertFalse(contains_float(routed))
            self.assertEqual(routed["k3_verdict"], expected_k3)
            self.assertEqual(routed["epistemic_tier"], "WITNESS_GROUNDED")
            self.assertEqual(routed["language"], "obstruction-portfolio")
            self.assertIsNotNone(routed["gate"])
            self.assertTrue(verify_k3_receipt(clauses, n, routed))

            vl_env = to_vl_task_receipt(routed)
            self.assertFalse(contains_float(vl_env))
            self.assertEqual(vl_env["k3_verdict"], expected_k3)
            self.assertIsNotNone(vl_env["obstruction"])


if __name__ == "__main__":
    unittest.main()
