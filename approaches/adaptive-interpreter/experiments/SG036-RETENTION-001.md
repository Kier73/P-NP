# SG-036 — Bounded active learned-clause retention

**Experiment:** SG036-RETENTION-001  
**Sources:** four unchanged SG-035 dense residual targets  
**Work cap:** 3,000,000 per arm

## Question

Can the active learned-clause database be bounded while preserving a complete, independently replayable proof archive?

## Design

The opt-in lbd-recency policy evicts the active learned clause with the highest LBD; ties are broken by least-recent use, then larger clause size. A clause used as the reason for any currently assigned variable is protected. Eviction removes the clause from the active literal-occurrence index and, in watched mode, both watch lists. The active clause payload is removed from the solver's working table. Its ordered clause remains in the learned proof archive.

The active learned-clause budgets are 32, 64, and 128. The test compares them with retain-all on the same four SG-035 sources, using indexed propagation and activity branching. Each arm receives the same 3,000,000 work cap; independent verification is charged against the same cap if a proposal appears.

The regression fixtures include a satisfiable unit formula and a small, fully blocked 3-variable UNSAT formula. The latter forces multiple learned clauses. Both are tested with retain-all and bounded retention; UNSAT is tested under both indexed and watched propagation. The fixtures check that the independent verifier accepts the retained proof/witness and rejects deliberately tampered evidence.

## Results

The dedicated workflow passed on Ubuntu and Windows with identical outputs.

All 16 large-instance arms returned UNKNOWN(work). No proposal was produced, so independent verification was not reached on those four residuals.

### Search throughput

| Source (n,j) | Retain-all decisions / conflicts | Cap 32 | Cap 64 | Cap 128 |
|---|---:|---:|---:|---:|
| 192,0 | 653 / 468 | 2,161 / 1,473 | 1,791 / 1,249 | 1,315 / 948 |
| 192,1 | 705 / 497 | 2,027 / 1,483 | 1,874 / 1,323 | 1,373 / 972 |
| 384,0 | 421 / 279 | 1,290 / 861 | 1,182 / 750 | 695 / 463 |
| 384,1 | 446 / 311 | 1,339 / 879 | 1,110 / 753 | 724 / 500 |
| **Total** | **2,225 / 1,555** | **6,817 / 4,696** | **5,957 / 4,075** | **4,107 / 2,883** |

Under the same nominal work cap, the cap-32 policy produced about 3.06 times as many decisions and 3.02 times as many conflicts as retain-all. Cap 64 produced 2.68 times as many decisions; cap 128 produced 1.85 times as many.

Across the four sources, cap 32 evicted 4,568 of 4,696 learned clauses while ending with exactly 32 active learned clauses per source. Cap 64 evicted 3,817 of 4,075; two arms hit the work limit during the final eviction and ended one clause over cap, explicitly recorded as work-limited overflow. Cap 128 evicted 2,371 of 2,883 and ended within cap in all four sources.

### Proof-archive regression

- The tiny SAT fixture returned SAT and its witness was independently accepted.
- The tiny UNSAT fixture returned UNSAT with four learned clauses. Under cap 1, indexed retention and watched retention each evicted one learned clause; both preserved a proof accepted by the independent RUP verifier.
- The cap-1 fixture also recorded one protected-reason overflow: a live assignment still depended on a learned clause, so the solver correctly retained it rather than breaking the trail.
- Cap 2 evicted one learned clause and completed without protected overflow.
- Deliberately tampered SAT witnesses and UNSAT proof archives were rejected by the verifier.

This demonstrates the separation on small constructed fixtures: operational search state can discard a learned clause while the proof archive preserves the independently checkable derivation. It does not prove that every future solver change will preserve this invariant; the regression must remain in CI.

## Interpretation

- Bounded active retention substantially increased search throughput on these four fixed residuals under the implementation-specific work meter.
- Smaller active budgets performed better in this sample, but this is not a universal optimality result. It is a four-instance ablation, and all large cases remain unresolved.
- LBD/recency is a heuristic for search retention, not a proof of clause usefulness.
- The cap applies to active learned clauses, not original input clauses. A live reason may temporarily exceed the cap; an eviction interrupted by the work budget may also leave a recorded work-limited overflow.
- The complete learned proof archive is never pruned. UNKNOWN(work) is not UNSAT and no claim about P vs NP follows.
- The work meter is implementation-specific, not wall-clock time.

## Validation

- Dedicated workflow [run 47546202053](https://github.com/Kier73/P-NP/actions/runs/47546202053) — passed on Ubuntu and Windows with identical outputs.
- Reproduction: node approaches/adaptive-interpreter/experiments/sg036_retention_ablation.js
