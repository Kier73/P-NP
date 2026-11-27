# HONEY-LANG — Generative computational language v0.1

## Grammar semantics
For characteristic two, a rule is L=R, where L,R are sums of rank-one tensors with |R|<|L|. For independent linear maps f,g,h, applying f tensor g tensor h preserves the identity. A match in a larger decomposition supplies injective maps from each factor span; replacing the matched terms preserves the full tensor and reduces the number of terms (possibly further after normalization). Injectivity is a matching constraint, not necessary for validity. Exact coefficient audit is independent of matching.

Example four-to-three identity:
[a,x,p]+[a,y,q]+[b,x,r]+[b,z,p+q+r]
= [a,x+y,q]+[b,x+z,p+q+r]+[a+b,x,p+q],
where brackets denote outer product. Direct expansion proves equality in characteristic two. This is an extracted flip-derived law, not a claim of novel mathematical rank.

## Results
HONEY-LANG-001: 342 training states (126 three-to-two and 216 four-to-three differences) quotient to 18 ordered canonical rules under independent factor-span basis maps and term permutations. 160 larger planted instances, all detected and compressed beyond immediate baseline. Planting uses training representatives embedded at random indices: held-out ambient coordinates, not held-out motifs. 160 natural short-walk states, no reduction by either method. 960 whole-tensor audits, 160 local substitutions. Count of instances vs rules is not a byte-size measure. Rule applicability tested in five shapes up to 5x5; GF(2).

HONEY-LANG-002: frozen grammar, independent seeds 101..112, five shapes, 320 rank-preserving random-walk steps sampled every 16. 1200 sampled states, 2 immediate reductions, 1198 plateau states. Exhaustive two-step and grammar each identify the same 12 positives: 9 in 2x2, 2 in 2x2x3, 1 in 2x3x3. None in 3x3/4x4. No misses in this sample is not universal completeness. Samples correlated; no IID claim. 1224 full tensor audits. Total candidate term probes 1200262; indexed move scans 9817277 and actual first flips 69048 for exhaustive baseline. Counts are different work units, not a runtime ratio. Both methods detect zero positive cases in 4x4, where rejecting candidates is the main measured work. No caps reached.

## Conjecture: generative computational language
For a specified distribution of evolving related tasks, a learner which discovers, verifies, abstracts and retains tensor-preserving rules can reduce cumulative total cost compared with a fixed baseline, after charging discovery, canonicalization, matching (including misses), verification, storage and execution. Let D be the up-front discovery cost; on task t let B_t be the baseline cost and L_t the learned-language total incremental cost. Break-even requires sum_t (B_t-L_t)>D. This inequality is a test criterion, not an assumption that savings exist. Distribution shift, cold-start novelty, and dictionary growth may reverse the advantage.

Next: (1) learn from residual failures, extend grammar to 5->4 and 6->5 patterns, and evaluate on independent walks and families (2) instrument actual wall time/memory using identical hardware and warmups, compare against optimized indexed flip search, explicit reverse-wave lookup and direct known block algorithms (3) train/test split by motif classes and maintain a budgeted language with pruning; evaluate cumulative cost across tasks. No new best-known rank, exponent, real physical simulation, or CI validation asserted.
