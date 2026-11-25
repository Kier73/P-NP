# MMG-001 — strict nine-fourths counterexample target

## Intention

Improve the square formal arithmetic exponent below 9/4. This is a counterexample attempt against the November 24, 2026 [preprint](https://github.com/openai/math/tree/main/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026), not a claim that the attempt succeeded. A fixed-size rank witness with r^4 < n^9 suffices by tensor powering. Count scalar operations for the resulting algorithm separately from discovery work or communication depth.

Source inspection: [intro](https://github.com/openai/math/blob/main/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026/build/intro.tex), [obstruction](https://github.com/openai/math/blob/main/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026/build/obstruction.tex), [list distinctness](https://github.com/openai/math/blob/main/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026/build/list.tex), [Lean theorem](https://github.com/openai/math/blob/main/lean/OAI/LinearAlgebra/SpectralBooks/ExactExponent.lean), [network estimates](https://github.com/openai/math/blob/main/lean/OAI/LinearAlgebra/MatrixExponent/Obstruction.lean). The proof derives a contradiction between independent-list tensor-network hardness and compression from a strict matrix-multiplication saving. Source was inspected, not kernel-rebuilt.

## Reused mathematical contracts

- [SG-010](../spectral-grounds/papers/SG-010.md): full tensor identity, including forbidden coefficients. For F2 we use exact XOR coefficient reconstruction rather than complex Gram positivity.
- [DGN-015](../weighted-fiber-grounds/papers/DGN-015.md): preserve qualified computation and account for the acquisition/search work. The best candidate is retained and reused for the expanded search.
- [VGI sparse algebraic navigation](https://github.com/Kier73/Virtual-Ground-Interpreter/blob/main/virtual_ground_interpreter/docs/SPARSE_ALGEBRAIC_NAVIGATION.md): exact symbolic closure rather than sampled agreement.
- [E-CPU tensor paths](https://github.com/Kier73/E-CPU/blob/main/docs/TENSOR_COMPUTATION_PATHS.md): future independent candidate scheduling and receipts. No distributed fabric runtime was invoked here.

This is a standalone adaptation of these methods, not a runtime integration of their packages.

## Exact state-space

A state is a list of triples (a,b,c) of binary coefficient masks. The intention is equality of its XOR-summed rank-one tensors to T_n in the output-coordinate convention C_ik. All coefficient positions are checked by a bitset verifier and independently by an output-slice verifier. Rewrites are polynomial identities, not input samples.

A flip transforms a tensor pair sharing one factor:
a*b*c + a*d*e = a*(b+d)*c + a*d*(e+c).
Terms sharing two factors merge by XOR. A plus move from x=a*b*c and y=d*e*f replaces them with a*(b+e)*c + a*e*(c+f) + (a+d)*e*f. This introduces one term but preserves the tensor. Navigation uses seeded proposals, bounded expansion and restarts. Search is heuristic, and the rank count is not measured wall-clock improvement.

## Measured local campaign

Run `python mm_ground.py` to emit the actual factor masks and evidence. The local Python harness was executed before opening this PR. Source copied here with formatting/docstring-only changes; repository CI has not been run.

| n | start | end | proposals | plus moves |
|---:|---:|---:|---:|---:|
| 2 | 8 | 7 | 6,000 | 0 |
| 3 | 27 | 24 | 24,000 | 0 |
| 4 | 49 | 49 | 40,000 | 0 |
| 4 | 49 | 49 | 160,000 | 8,718 |
| 3 | 24 | 23 | 100,000 | 1,230 |

330,000 proposals; five complete result checks by two orientations, five explicit identity/tamper assertions. The 23-product witness was found after proposal 95,070 in the last stage. All runs miss the strict target, and neither the seven- nor the 23-product rank count is a record. Rank 49 is not optimal at n=4 over F2: a known 47-product scheme exists. The initial 49-term state has no shared-factor flips at all; the plus move makes 150,645 flips possible without obtaining a reduction.

## Structural coverage Ground

Fix output (i,k), restrict inputs to row i and column k. Its coefficient matrix is I_n. Each term that survives contributes rank at most one, so the count of terms with a nonzero row i in a, nonzero column k in b, and nonzero coordinate (i,k) in c must be >= n. Summing gives total incidence >= n^3. Hence a strict witness needs average coverage > n^(3/4) per term. Any scheme where each product belongs to only one row and one column necessarily takes n^3 products; this remains true in separately changed row/column bases.

Measured coverage totals for the retained witnesses: 7 terms -> 9 incidences; 24 -> 40; 23 -> 41; 49 -> 64. Coverage is necessary, never sufficient. It is a cheap candidate diagnostic, not a general rank lower bound. At n=64 a strict witness needs <=11,585 terms and >=262,144 incidences.

## Next frontier

1. Use learned multi-term identities rather than random individual flips; index by canonical local spans and quotient signatures, with exact replay of discovered reductions.
2. Work at the level of symbolic tensor-power and degeneration descriptions. The dense coefficient oracle scales as n^6 bits in the worst case; source-qualified identity DAGs and independent local proof checks are required for large targets.
3. Audit and challenge the list distinctness / tagged permutation compression obstruction directly. A finite small list test alone cannot refute its asymptotic quantified claim.
4. Evaluate a candidate against r^4 < n^9 and independently check its formal identity. Do not infer an arithmetic exponent from fabric latency or structured input performance.

No result below nine-fourths established.
