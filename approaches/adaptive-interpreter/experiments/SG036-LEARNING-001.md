# SG-036 — Conflict-learning diagnostics and branching ablation

**Experiment:** SG036-LEARNING-001  
**Sources:** the four unchanged SG-035 dense residual targets  
**Work cap:** 3,000,000 per arm  
**Seed/source generation:** unchanged; no formula construction changes

## Question

Are dense-residual UNKNOWN outcomes associated with learned clauses that are not reused, or with the existing conflict-activity branching policy?

## Protocol

Each source received three independent full-cap arms:

1. `activity-control`: existing activity branching, diagnostics disabled.
2. `activity-instrumented`: same activity branching, opt-in diagnostics enabled.
3. `occurrence-instrumented`: static original-clause occurrence score for variable selection, diagnostics enabled.

The activity control and instrumented arms must match exactly in proposal status, work, decisions, conflicts, propagations, jumps, learned count and reason. This is asserted by the experiment. Learned-clause size histograms must sum to the learned count. Proposal verification, if reached, is charged against the same source cap.

Diagnostic bookkeeping is allocated only when diagnostics are requested and is not charged by the solver's implementation-specific work meter. The default activity path does not allocate diagnostic or occurrence arrays. No learned-clause deletion or solver learning semantics were added.

A learned clause's first asserting propagation is counted separately. `learnedNeverReused` counts clauses that, after that initial assertion, were never subsequently used in propagation, conflict analysis, or as a conflict clause.

## Results

| Source (n,j) | Policy | Decisions | Conflicts | Learned | Never reused | Total work | Final |
|---|---|---:|---:|---:|---:|---:|---|
| 192,0 | Activity | 653 | 468 | 468 | 26 | 2,999,988 | UNKNOWN(work) |
| 192,0 | Occurrence | 619 | 499 | 499 | 14 | 2,999,999 | UNKNOWN(work) |
| 192,1 | Activity | 705 | 497 | 497 | 30 | 2,999,986 | UNKNOWN(work) |
| 192,1 | Occurrence | 598 | 450 | 450 | 10 | 2,999,986 | UNKNOWN(work) |
| 384,0 | Activity | 421 | 279 | 279 | 8 | 2,999,979 | UNKNOWN(work) |
| 384,0 | Occurrence | 521 | 325 | 325 | 11 | 2,999,983 | UNKNOWN(work) |
| 384,1 | Activity | 446 | 311 | 311 | 13 | 2,999,998 | UNKNOWN(work) |
| 384,1 | Occurrence | 419 | 280 | 280 | 12 | 2,999,993 | UNKNOWN(work) |

The instrumented activity arm exactly matched its uninstrumented control on all four sources. The learned-clause size histogram contained 26–49 distinct sizes per activity run; observed learned sizes ranged from 3 up to 53 literals.

Across the four activity runs, 77 of 1,555 learned clauses (4.95%) had no subsequent use after their asserting propagation. Across occurrence runs, 47 of 1,554 (3.02%) had no subsequent use. Thus most learned clauses were reused at least once. This is a bounded observation about these solver traces, not a claim that their reuse was strategically valuable.

## Interpretation

- The simple hypothesis that the solver learns clauses and then largely ignores them is **not supported**: approximately 95%–97% of learned clauses had a later recorded use.
- Static occurrence branching reduced conflicts on two targets and increased them on two. It is not a consistent improvement over activity branching.
- Both policies exhausted essentially the full cap on all four sources. No arm produced a decision proposal, so independent verification was not reached.
- The existing activity score has no per-variable decay; its global increment is rescaled only to avoid numeric overflow. This is a concrete next policy question, not yet a demonstrated cause of the UNKNOWN outcomes.
- The work meter is implementation-specific. These counts do not establish comparative wall-clock speed.

## Validation

- Dedicated GitHub Actions workflow: [run 47544492300](https://github.com/Kier73/P-NP/actions/runs/47544492300) — passed on both Ubuntu and Windows.
- Earlier Ubuntu-only validation: [run 47544362601](https://github.com/Kier73/P-NP/actions/runs/47544362601) — passed.
- Reproduction: `node approaches/adaptive-interpreter/experiments/sg036_learning_diagnostics.js`.
- The experiment asserts exact equality between uninstrumented and instrumented activity controls.

## Next experiment

Measure learned-clause LBD (number of distinct decision levels at creation) and activity trajectories, then compare a bounded retention/deletion policy against retain-all on the same four sources. Any policy change must preserve a matched work cap and independent verification. Keep UNKNOWN distinct from UNSAT.
