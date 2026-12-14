"""Zero-dependency K3 Ground-Navigation adapters for The Virtual Layer and AlgoSolve."""

from .pnp_k3_bridge import (
    OBSTRUCTION_SCHEMA,
    RECEIPT_SCHEMA,
    VL_TASK_SCHEMA,
    canonical_json_bytes,
    contains_float,
    domain_digest,
    solve_for_algosolve,
    solve_k3_ground,
    source_cnf_digest,
    to_algosolve_obstruction,
    to_vl_task_receipt,
    verify_k3_receipt,
)

__all__ = [
    "OBSTRUCTION_SCHEMA",
    "RECEIPT_SCHEMA",
    "VL_TASK_SCHEMA",
    "canonical_json_bytes",
    "contains_float",
    "domain_digest",
    "solve_for_algosolve",
    "solve_k3_ground",
    "source_cnf_digest",
    "to_algosolve_obstruction",
    "to_vl_task_receipt",
    "verify_k3_receipt",
]
