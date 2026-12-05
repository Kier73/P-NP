# SG-036 — Learned-clause retention-priority ablation

**Experiment:** SG036-RETENTION-PRIORITY-001  
**Sources:** four unchanged SG-035 dense residual targets  
**Work cap:** 3,000,000 per arm  
**Active learned-clause cap:** 32 for all bounded policies

## Question

Did the throughput gain in SG036-RETENTION-001 come from bounding the active database, or from the particular LBD/recency eviction ranking?

## Protocol

Compare retain-all with four bounded policies on the same four original residuals, using activity branching and indexed propagation. All bounded policies have the same active learned-clause cap (32), the same 3,000,000 work cap, the same starting formulas, and independent verification charged against that cap if a proposal appears.

- \`lbd-recency\`: evict highest LBD, then least-recently-used, then larger clause
- \`recency-lbd\`: evict least-recently-used, then highest LBD, then larger clause
- \`lbd-fifo\`: evict highest LBD, then oldest clause ID, then larger clause
- \`fifo\`: evict oldest clause ID, without quality ranking

The experiment separately measures retained and evicted clause populations at the end of the run, including LBD, subsequent propagation use, reason-analysis use, conflict triggers, never-reused count, and LRU touches. These are diagnostic descriptions, not proofs of clause utility.

Proof-archive regression applies each bounded policy to the same small blocked UNSAT fixture under indexed and watched propagation. It requires at least one actual eviction and live-reason protection, independent RUP acceptance, and rejection of a tampered proof.

## Results

Pending cross-platform workflow.

## Interpretation discipline

All hard residual outcomes remain explicitly UNKNOWN unless a proposal is independently verified. Work counts are implementation-specific and are not wall-clock time. A higher decision/conflict count indicates more search activity under this meter, not necessarily progress toward a proof. This is a four-instance heuristic ablation, not a universal optimality claim or a result about P vs NP.

## Validation

Dedicated workflow runs on Ubuntu and Windows. Reproduction: \`node approaches/adaptive-interpreter/experiments/sg036_retention_priority.js\`.
