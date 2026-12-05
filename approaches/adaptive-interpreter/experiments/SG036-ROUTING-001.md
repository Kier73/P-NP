# SG-036-ROUTING-001 — Obstruction-directed composed fallback

**Status:** Observed in GitHub Actions on 2026-12-05  
**Question:** When SG-036 qualifies an obstruction to its bounded renamable-Horn language, can the composed CNF portfolio use the remaining shared work allowance to decide the original source?

## Protocol

- Source set: the four unchanged SG-035 dense residual targets (`n=192, j=0/1` and `n=384, j=0/1`).
- Matched baseline: `F.run(source, { pilot: false, routeExcluded: false })`.
- Routed treatment: `F.run(source, { pilot: false, routeExcluded: true })`.
- Both arms use the same per-source work cap, **3,000,000**. The weighted-witness pilot is disabled in both arms so it cannot confound the route comparison.
- The treatment must actually dispatch `P.run(source, { policy: "composed" })`. The harness checks total charged work, then independently verifies either a returned SAT/UNSAT decision together with the obstruction evidence, or the retained `language-excluded` refusal and its gate certificate.
- No source clauses, target labels, or algorithm implementations are changed.

Reproduce with:

```sh
node approaches/adaptive-interpreter/experiments/sg036_obstruction_routing.js
```

## Results

| Source | Baseline status / work | Composed fallback status / work | Routed total / cap | Final status |
|---|---:|---:|---:|---|
| 192 / 0 | UNKNOWN / 295,723 | UNKNOWN (`work`) / 2,697,353 | 2,993,076 / 3,000,000 | UNKNOWN |
| 192 / 1 | UNKNOWN / 292,618 | UNKNOWN (`work`) / 2,700,449 | 2,993,067 / 3,000,000 | UNKNOWN |
| 384 / 0 | UNKNOWN / 672,925 | UNKNOWN (`work`) / 2,313,215 | 2,986,140 / 3,000,000 | UNKNOWN |
| 384 / 1 | UNKNOWN / 687,872 | UNKNOWN (`work`) / 2,298,280 | 2,986,152 / 3,000,000 | UNKNOWN |

**All four routed runs dispatched the fallback, stayed within the shared cap, and independently verified the retained language-obstruction certificate.** The routed runs consumed approximately 99.5–99.8% of the cap. None returned a SAT or UNSAT decision.

## Interpretation

This closes the implementation/evidence gap around the existing `routeExcluded` path: the qualified language obstruction really does dispatch the original intention to the composed portfolio, and its work is charged against the same per-source allowance. The fallback's refusal does not erase or overstate the original obstruction.

The negative result is equally important: on these four dense residuals, the current composed portfolio spends nearly all remaining allowance and still returns UNKNOWN. This is evidence about this portfolio, these sources, and this meter only. It is **not** evidence that every alternative algorithm language fails, that the original formulas are unsatisfiable, or that P differs from NP.

## Next experiment

Instrument the composed portfolio's internal stages on these same four sources and run a matched policy ablation. The goal is to identify whether the remaining budget is consumed by witness repair, Hall proposal, conflict proof construction, or independent verification, then test a different source-preserving backend only if its full construction and verification costs fit the same envelope.
