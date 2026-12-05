# SG-036-PROPAGATION-001 — Indexed versus two-watched propagation

**Observed:** 2026-12-05  
**Workflow:** [SG-036 indexed-vs-watched propagation](https://github.com/Kier73/P-NP/actions/runs/47543401694)

## Protocol

The existing conflict solver was run on each of the four unchanged SG-035 dense residuals with either indexed or two-watched-literal propagation. The branching heuristic, source, and 3,000,000 work cap were held fixed. The experiment charged proposal construction and (if a proposal existed) independent verification against one shared cap. No solver implementation or input formula was changed.

## Results

| Source | Propagation | Decisions | Conflicts / learned | Propagations | Proposal work | Final result |
|---|---|---:|---:|---:|---:|---|
| 192/0 | indexed | 653 | 468 | 22,006 | 2,999,988 | UNKNOWN (work) |
| 192/0 | watched | 2,679 | 1,985 | 92,400 | 3,000,000 | UNKNOWN (work) |
| 192/1 | indexed | 705 | 497 | 22,863 | 2,999,986 | UNKNOWN (work) |
| 192/1 | watched | 2,570 | 1,984 | 93,498 | 3,000,000 | UNKNOWN (work) |
| 384/0 | indexed | 421 | 279 | 20,345 | 2,999,979 | UNKNOWN (work) |
| 384/0 | watched | 1,841 | 1,284 | 92,565 | 3,000,000 | UNKNOWN (work) |
| 384/1 | indexed | 446 | 311 | 22,757 | 2,999,998 | UNKNOWN (work) |
| 384/1 | watched | 1,752 | 1,240 | 89,325 | 3,000,000 | UNKNOWN (work) |

No arm returned a decision proposal, so independent verification was not reached in any arm. Both implementations respected the cap. The watched variant reached the full cap; indexed stopped a few units below it due to the solver's operation granularity.

## Interpretation

The watched implementation performs roughly 4x as many decisions/conflicts under the same nominal meter, but this did not produce a decision before the cap. It also incurs more charged operations for watch maintenance and inspection. Therefore this is **not evidence that watched propagation is faster**. The work meter counts implementation-specific operations, not calibrated wall-clock time; a cross-implementation work comparison is informative about each implementation's own budget consumption, not a direct runtime comparison.

The hypothesis that indexed propagation alone explains the dense-residual failure is not supported. The next useful direction is to inspect conflict learning and branching together, and to compare proof production costs separately from search progress. In particular, a large number of learned clauses does not itself imply that the learned database is converging toward a refutation.

## Reproduction

```sh
node approaches/adaptive-interpreter/experiments/sg036_watched_propagation.js
```
