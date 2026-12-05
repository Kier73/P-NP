# SG-036 — Bounded active learned-clause retention

**Experiment:** SG036-RETENTION-001  
**Sources:** four unchanged SG-035 dense residual targets  
**Work cap:** 3,000,000 per arm

## Question

Can the solver bound its active learned-clause database while preserving a complete, independently replayable proof archive?

## Design

The lbd-recency policy evicts the active learned clause with the highest LBD; ties are broken by least-recent use, then larger clause size. A clause used as the reason for any currently assigned variable is protected. The solver tombstones the active-database entry but preserves the ordered learned clause in the proof archive. Indexed and watched propagation skip tombstoned entries.

The test compares retain-all with active learned-clause budgets of 32, 64, and 128 on the same four SG-035 targets, using the original indexed propagation and activity branching. Each arm receives the same 3,000,000 work cap, including independent verification if a proposal appears. Small SAT and multi-conflict UNSAT fixtures explicitly test proof replay after eviction.

## Results

Pending cross-platform workflow. The test records work, decisions, conflicts, propagations, active and deleted clause counts, peak active count, protected-cap overflow, proof-archive length, and independent verification.

## Safety and interpretation

- The active cap applies to learned clauses, not original input clauses.
- A protected clause may temporarily cause cap overflow; this is recorded rather than violating a live reason reference.
- The proof archive is never pruned. Deletion changes search availability only.
- UNKNOWN(work) is not treated as UNSAT.
- The work meter is implementation-specific, not wall-clock time.

## Validation

Dedicated workflow runs on Ubuntu and Windows. Reproduction: node approaches/adaptive-interpreter/experiments/sg036_retention_ablation.js
