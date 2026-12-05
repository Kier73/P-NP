# SG-036 — Learned-clause retention-priority ablation

**Experiment:** SG036-RETENTION-PRIORITY-001  
**Sources:** four unchanged SG-035 dense residual targets  
**Work cap:** 3,000,000 per arm  
**Active learned-clause cap:** 32 for all bounded policies

## Question

Did the throughput gain in SG036-RETENTION-001 come from bounding the active database, or from the particular LBD/recency eviction ranking?

## Protocol

Compare retain-all with four bounded policies on the same four original residuals, using activity branching and indexed propagation. All bounded policies have the same active learned-clause cap (32), the same 3,000,000 work cap, the same starting formulas, and independent verification charged against that cap if a proposal appears.

- `lbd-recency`: evict highest LBD, then least-recently-used, then larger clause
- `recency-lbd`: evict least-recently-used, then highest LBD, then larger clause
- `lbd-fifo`: evict highest LBD, then oldest clause ID, then larger clause
- `fifo`: evict oldest clause ID, without quality ranking

The experiment separately measures retained and evicted clause populations at the end of the run, including LBD, subsequent propagation use, reason-analysis use, conflict triggers, never-reused count, and LRU touches. These are diagnostic descriptions, not proofs of clause utility.

Proof-archive regression applies each bounded policy to the same small blocked UNSAT fixture under indexed and watched propagation. It requires at least one actual eviction and live-reason protection, independent RUP acceptance, and rejection of a tampered proof.

## Results

The dedicated workflow passed on Ubuntu and Windows with identical output. All 20 large-instance arms returned `UNKNOWN(work)`; no proposal was produced, so independent verification was not reached on the four residuals.

| Policy | Decisions | Conflicts | Propagations | Learned | Deleted |
|---|---:|---:|---:|---:|---:|
| Retain-all | 2,225 | 1,555 | 87,971 | 1,555 | 0 |
| LBD then recency | 6,817 | 4,696 | 272,715 | 4,696 | 4,568 |
| Recency then LBD | 5,418 | 3,578 | 193,244 | 3,578 | 3,449 |
| LBD then FIFO | 6,854 | 4,762 | 275,747 | 4,760 | 4,632 |
| FIFO only | 6,111 | 4,138 | 227,710 | 4,138 | 4,009 |

At the same nominal work cap and active cap, all bounded policies produced more search operations than retain-all. The ranking still mattered: recency-first produced about 20.5% fewer decisions than LBD-then-recency; pure FIFO produced about 10.4% fewer. LBD-then-FIFO was essentially tied with LBD-then-recency and slightly ahead in this sample (about 0.5% more decisions). This indicates that database size contributes to the gain, while an LBD-first quality signal adds a further benefit; recency as the primary ranking did not perform well here. The small difference between the two LBD-first tie-breakers is not enough to claim FIFO is generally superior.

### Which clauses stayed active?

The following summary combines the four source runs. “Subsequent uses” here means actual propagation assignments, use as a reason during conflict analysis, or conflict triggers; an LRU touch is broader and can include a clause merely inspected during propagation.

| Policy | Active mean LBD | Evicted mean LBD | Active propagations / clause | Evicted propagations / clause | Active reason uses / clause | Evicted reason uses / clause |
|---|---:|---:|---:|---:|---:|---:|
| LBD then recency | 5.53 | 10.09 | 15.46 | 0.88 | 7.69 | 1.26 |
| Recency then LBD | 11.35 | 9.81 | 0.46 | 0.87 | 0.82 | 1.28 |
| LBD then FIFO | 5.16 | 9.92 | 17.08 | 0.99 | 8.67 | 1.30 |
| FIFO only | 10.53 | 10.02 | 0.60 | 1.05 | 0.87 | 1.40 |

This is a useful diagnostic distinction. The recency-first active set accumulated many broad LRU touches but contained higher-LBD clauses and much lower subsequent propagation/reason use per clause. LBD-first retained substantially lower-LBD clauses, and the remaining active clauses were much more likely to participate in propagation and conflict analysis.

The “never reused” counts are subject to right-censoring: clauses still active at the end of a run are often younger and have had less time to be reused. They are not used here to rank the policies.

### Proof-archive regression

All eight small-fixture regressions passed: four policies under indexed propagation and the same four under watched propagation. Each run:
- derived UNSAT with a four-clause learned archive
- evicted one active learned clause under cap 1
- recorded one temporary live-reason overflow rather than deleting a clause still used by the trail
- passed independent RUP verification
- rejected a deliberately tampered proof archive

This demonstrates that these policy variants preserve the archive invariant on the regression fixture. It does not replace continued verification of future solver changes.

## Interpretation

- Database size alone appears to explain part of the increased search throughput: even FIFO is substantially ahead of retain-all.
- Among these policies, LBD-first selection appears to be the important quality signal. Recency-first performs noticeably worse, despite recording many broad clause touches.
- Whether the LBD-first active set is useful because it is lower-LBD, because it receives more effective use, or both remains open. The measurements are correlated and the experiment covers only four fixed sources.
- LBD-then-FIFO and LBD-then-recency are nearly tied. Do not infer a general win for either tie-breaker.
- Every large instance remains `UNKNOWN(work)`. More decisions, propagations, or conflicts under this implementation-specific meter are not a proof of progress or a wall-clock speedup. No claim about UNSAT or P vs NP follows.
- Two bounded arms ended one clause above target because the work cap interrupted the final eviction; this work-limited overflow is explicitly recorded in the run output.

## Validation

- Dedicated workflow [run 47546858634](https://github.com/Kier73/P-NP/actions/runs/47546858634) — passed on Ubuntu and Windows with identical aggregate and proof-regression results.
- The prior `lbd-recency` trajectory is asserted exactly against SG036-RETENTION-001 as a regression control.
- Reproduction: `node approaches/adaptive-interpreter/experiments/sg036_retention_priority.js`.
