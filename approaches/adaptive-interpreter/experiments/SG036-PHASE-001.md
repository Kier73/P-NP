# SG-036-PHASE-001 — Initial-phase sensitivity

**Observed:** 2026-12-05  
**Workflow:** [SG-036 initial-phase ablation](https://github.com/Kier73/P-NP/actions/runs/47543508795)

## Protocol

For each unchanged SG-035 source, all four arms paid for the same deterministic repair prelude (seed 33033, work allowance floor(cap/64)). The unchanged indexed conflict solver then received one of four initial phases: all-zero, all-one, the repair's best partial phase, or its bitwise inverse. Proposal construction and independent verification were charged against the remaining shared 3,000,000 source-specific cap. The branching and propagation implementations were otherwise identical.

## Results

All 16 arms returned UNKNOWN (work); no proposal was produced, so no independent proof verification was reached.

| Source | Phase | Decisions | Conflicts / learned | Repair work | Conflict work |
|---|---|---:|---:|---:|---:|
| 192/0 | all-zero | 572 | 428 | 46,871 | 2,953,116 |
| 192/0 | all-one | 651 | 464 | 46,871 | 2,953,118 |
| 192/0 | repair-best | 636 | 469 | 46,871 | 2,953,129 |
| 192/0 | inverted repair-best | 754 | 530 | 46,871 | 2,953,113 |
| 192/1 | all-zero | 601 | 442 | 46,868 | 2,953,106 |
| 192/1 | all-one | 698 | 492 | 46,868 | 2,953,125 |
| 192/1 | repair-best | 553 | 415 | 46,868 | 2,953,130 |
| 192/1 | inverted repair-best | 680 | 467 | 46,868 | 2,953,130 |
| 384/0 | all-zero | 533 | 320 | 46,747 | 2,953,211 |
| 384/0 | all-one | 417 | 277 | 46,747 | 2,953,243 |
| 384/0 | repair-best | 470 | 325 | 46,747 | 2,953,251 |
| 384/0 | inverted repair-best | 507 | 342 | 46,747 | 2,953,221 |
| 384/1 | all-zero | 541 | 362 | 46,502 | 2,953,478 |
| 384/1 | all-one | 443 | 306 | 46,502 | 2,953,483 |
| 384/1 | repair-best | 509 | 319 | 46,502 | 2,953,482 |
| 384/1 | inverted repair-best | 516 | 325 | 46,502 | 2,953,466 |

## Interpretation

Initial phase changes the search trajectory, sometimes materially (for example, 192/0 ranges from 428 to 530 conflicts), but none of the four simple phase choices crosses the decision threshold. No one phase dominates consistently across all four sources. The repair-derived phase is not a reliable improvement over constant phases, and inverting it is not uniformly better or worse.

This weakens the hypothesis that the hard residuals are mainly an initialization problem. Together with the propagation ablation, it suggests the search's current branching/learning dynamics—not just the first assignment or the propagation data structure—are the more promising target. The result remains limited to four instances and four phase policies.

## Reproduction

```sh
node approaches/adaptive-interpreter/experiments/sg036_phase_ablation.js
```
