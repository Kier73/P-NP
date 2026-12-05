# SG-036 — Effective-use-aware learned-clause retention

**Experiment:** SG036-RETENTION-EFFECTIVENESS-001  
**Sources:** four unchanged SG-035 dense residual targets  
**Work cap:** 3,000,000 per arm  
**Active learned-clause cap:** 32 for all bounded policies

## Question

Within the same LBD tier, is a clause's effective-use rate a better retention signal than age or broad recency?

## Protocol

Compare retain-all with FIFO-only, LBD/recency, LBD/FIFO, LBD/effective-use-rate, and LBD/effective-use-count. All bounded policies share the same active cap, work cap, branching heuristic, propagation method, and fixed SG-035 sources.

The solver distinguishes:
- **post-assertion touches:** later inspections in propagation indexes or watch lists after the learned clause's initial asserting assignment
- **effective uses:** later propagation assignments, use as a reason during conflict analysis, or conflict-clause triggers

The initial asserting propagation is excluded from both the effective-use numerator and post-assertion denominator. This avoids rewarding every learned clause equally for its mandatory first assertion. Effective-use-rate eviction removes the highest-LBD clauses first, then clauses with the lowest effective-use / post-assertion-touch ratio, then the oldest clause ID. Effective-use-count uses the same LBD-first ordering but breaks ties by lower raw effective-use count.

The implementation records effective uses independently from its optional diagnostic counters. The experiment asserts exact equality between those two counts and also checks that effective uses never exceed post-assertion touches.

Proof-archive regressions apply every bounded policy to the small blocked UNSAT fixture under indexed and watched propagation. They require actual eviction, live-reason protection, independent RUP acceptance, and rejection of a tampered proof.

## Results

The dedicated workflow passed on Ubuntu and Windows with identical output. All 24 large-instance arms returned `UNKNOWN(work)`; no proposal was produced, so independent verification was not reached on the four residuals.

| Policy | Decisions | Conflicts | Propagations | Learned |
|---|---:|---:|---:|---:|
| Retain-all | 2,225 | 1,555 | 87,971 | 1,555 |
| FIFO | 6,111 | 4,138 | 227,710 | 4,138 |
| LBD then recency | 6,817 | 4,696 | 272,715 | 4,696 |
| LBD then FIFO | 6,854 | 4,762 | 275,747 | 4,760 |
| LBD then use-rate | 6,992 | 4,807 | 279,006 | 4,804 |
| LBD then use-count | 6,903 | 4,772 | 276,764 | 4,771 |

At the same nominal work and active-database caps, the effective-use-rate policy led this four-source aggregate. It produced about 2.0% more decisions than LBD/FIFO and 2.6% more than LBD/recency. The raw use-count policy was also slightly ahead of both older LBD tie-breakers, but behind use-rate.

The per-source decision counts show an important qualification:

| Source (n,j) | Retain-all | FIFO | LBD/recency | LBD/FIFO | LBD/use-rate | LBD/use-count |
|---|---:|---:|---:|---:|---:|---:|
| 192,0 | 653 | 1,862 | 2,161 | 2,067 | 2,214 | 2,068 |
| 192,1 | 705 | 1,860 | 2,027 | 2,114 | 2,157 | 2,118 |
| 384,0 | 421 | 1,221 | 1,290 | 1,286 | 1,269 | 1,305 |
| 384,1 | 446 | 1,168 | 1,339 | 1,387 | 1,352 | 1,412 |

Use-rate leads on both n=192 sources; use-count leads on both n=384 sources. This is evidence of source-scale sensitivity, not a universal best policy.

### Active versus evicted clause populations

| Policy | Active mean LBD | Evicted mean LBD | Active effective-use rate | Evicted effective-use rate |
|---|---:|---:|---:|---:|
| FIFO | 10.53 | 10.02 | 10.82% | 7.81% |
| LBD then recency | 5.53 | 10.09 | 9.77% | 13.92% |
| LBD then FIFO | 5.16 | 9.92 | 13.83% | 14.96% |
| LBD then use-rate | 5.23 | 10.00 | 19.17% | 14.99% |
| LBD then use-count | 5.20 | 10.08 | 16.49% | 13.76% |

The effective-use-rate policy selects clauses whose later visits are more likely to produce assignments, reasons, or conflicts. Its active population has a 19.17% effective-use rate versus 14.99% in the evicted population. This separation is partly expected because the score is used for selection; the relevant empirical observation is that the policy also produced the highest aggregate search throughput in this fixed matrix.

The rate is not a perfect usefulness measure. It can be affected by the number and type of opportunities a clause receives, and the four residuals are too few to establish robust generalization. The use-count policy winning both larger sources reinforces that caution.

### Proof-archive regression

All ten small-fixture tests passed: five bounded policies under indexed propagation and the same five under watched propagation. Each run derived UNSAT with a four-clause learned archive, evicted one active clause under cap 1, recorded one temporary live-reason overflow rather than breaking a current reason reference, passed independent RUP verification, and rejected a tampered proof archive.

## Interpretation

- LBD-first remains the dominant first-order signal in this test family.
- Effective-use-rate appears to be a useful tie-breaker in aggregate, but use-count performed better on the two larger targets. A single ranking is not yet justified.
- The active proof/search separation remains intact in the small independent-verification fixtures.
- Every large residual remains `UNKNOWN(work)`. Increased decisions, propagations, and conflicts under the implementation-specific meter are not a verified solution or a wall-clock speedup.
- No conclusion about UNSAT or P vs NP follows.

## Validation

- Dedicated workflow [run 47547459190](https://github.com/Kier73/P-NP/actions/runs/47547459190) — passed on Ubuntu and Windows with identical output.
- Prior LBD/recency and LBD/FIFO trajectories are asserted exactly as regression controls.
- Effective-use telemetry must equal the solver's subsequent-use diagnostic totals exactly.
- Reproduction: `node approaches/adaptive-interpreter/experiments/sg036_retention_effectiveness.js`.
