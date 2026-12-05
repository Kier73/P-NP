# SG-036 — Effective-use-aware learned-clause retention

**Experiment:** SG036-RETENTION-EFFECTIVENESS-001  
**Sources:** four unchanged SG-035 dense residual targets  
**Work cap:** 3,000,000 per arm  
**Active learned-clause cap:** 32 for all bounded policies

## Question

Within the same LBD tier, is a clause's effective-use rate a better retention signal than age or broad recency?

## Protocol

Compare retain-all with LBD/recency, LBD/FIFO, LBD/effective-use-rate, LBD/effective-use-count, and FIFO-only. All bounded policies share the same active cap, work cap, branching heuristic, propagation method, and fixed SG-035 sources.

The solver now distinguishes:
- **post-assertion touches:** later inspections in propagation indexes or watch lists after the learned clause's initial asserting assignment
- **effective uses:** later propagation assignments, use as a reason during conflict analysis, or conflict-clause triggers

The initial asserting propagation is excluded from both the effective-use numerator and post-assertion denominator. This avoids rewarding every learned clause equally for its mandatory first assertion. Effective-use-rate eviction removes the highest-LBD clauses first, then the clauses with the lowest effective-use / post-assertion-touch ratio, then oldest clause ID. Effective-use-count uses the same LBD-first ordering but breaks ties by lower raw effective-use count.

Proof-archive regressions apply every bounded policy to the small blocked UNSAT fixture under indexed and watched propagation. They require actual eviction, live-reason protection, independent RUP acceptance, and rejection of a tampered proof.

## Results

Pending cross-platform workflow.

## Interpretation discipline

The effective-use rate is a heuristic correlation, not a proof that a clause is globally useful. It may also depend on the amount of opportunity a clause had to participate. All hard residual outcomes must remain UNKNOWN unless independently verified. The work meter is implementation-specific, not wall-clock time, and increased search activity is not a solution.

## Validation

Dedicated workflow runs on Ubuntu and Windows. Reproduction: `node approaches/adaptive-interpreter/experiments/sg036_retention_effectiveness.js`.
