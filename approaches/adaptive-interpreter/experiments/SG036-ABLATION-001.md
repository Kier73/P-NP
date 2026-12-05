# SG-036-ABLATION-001 — Portfolio-stage ablation

**Observed:** 2026-12-05  
**Workflow:** [SG-036 portfolio-stage ablation](https://github.com/Kier73/P-NP/actions/runs/47543319461)  
**Question:** Is the dense-residual UNKNOWN result caused by a poor allocation among stages, or by the conflict backend itself?

## Protocol

The four unchanged SG-035 targets (192/0, 192/1, 384/0, 384/1) were each run independently under five policies: conflict, repair, hall, short, and composed. Each arm received the same source-specific 3,000,000 work cap and seed 33033. Any SAT/UNSAT result would have required independent portfolio verification. No source or solver code was changed.

## Full result matrix

Every arm returned UNKNOWN. Stage work is shown as charged work units.

| Source | Conflict | Repair | Hall | Short (repair + conflict) | Composed (Hall + repair + conflict) |
|---|---:|---:|---:|---:|---:|
| 192/0 | 2,996,526 | 2,996,540 | 5,937 (not-applicable) | 46,871 + 2,949,665 | 5,937 + 46,871 + 2,936,806 |
| 192/1 | 2,996,528 | 2,996,538 | 5,911 (not-applicable) | 46,868 + 2,949,654 | 5,911 + 46,868 + 2,936,836 |
| 384/0 | 2,993,045 | 2,993,076 | 11,828 (not-applicable) | 46,747 + 2,946,329 | 11,828 + 46,747 + 2,920,650 |
| 384/1 | 2,993,047 | 2,993,076 | 11,829 (not-applicable) | 46,502 + 2,946,540 | 11,829 + 46,502 + 2,920,878 |

Repair-only ran 33 restarts on the 192-variable sources and 17 on the 384-variable sources, still ending at repair-cap. The short/composed policies performed only one repair restart each. Hall-only was rejected as not-applicable after 5.9k–11.8k work units.

## Interpretation

The composed portfolio is not losing millions of units to an unfortunate division among its stages. Hall is quickly inapplicable; repair is intentionally a small probe in the composed policy; the conflict backend consumes almost all remaining work. Even standalone conflict and standalone repair independently return UNKNOWN at nearly the full cap.

This points to a narrower, testable hypothesis: the conflict backend's indexed propagation strategy may be the dominant avoidable cost on these instances. Its implementation scans the occurrence list of each newly assigned literal and then inspects clauses; a two-watched-literal strategy is already implemented in the same backend but is not selected by the portfolio default.

## Next experiment

Run the conflict backend directly with matched indexed and watched propagation, charging both proposal construction and independent proof verification to the same total cap. This isolates a concrete implementation choice without changing the search heuristic, source instances, or correctness standard.
