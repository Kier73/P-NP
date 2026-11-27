# PACK-006 — Partial flattenings and left geometry

Source: Rafael Pass, Matrix Multiplication from Polynomial Packings, arXiv:2610.28627v2, Definition 2.2, Lemma 3.2, Theorem 4.3, Remark 4.5.

## Theorem: unchanged-left balanced packing capacity

Let F=Full(a,b), M=F^23, s=a+b-1, B=b+t, S=s+t. Take n=2d left factors of dimension a; sources are u copies of a fixed tensor product of d F(a,B) and d M(a,B). Targets are w tensor products with d Full and d Mid factors of length b (arbitrary orientations). The same left coefficient tensor is copied unchanged to every source and target. Right encoder and output decoder may be arbitrary linear maps, including Laurent-polynomial maps for degeneration.

For each subset I of the n left indices, flatten the coefficient tensor with output and left indices in I on the row side, and right and remaining left indices on the column side. For a fixed I, right encoding and output decoding act by ordinary matrices tensored with identities on the corresponding left indices. Thus rank cannot increase under packing. In a degeneration, the rank of the constant coefficient tensor cannot exceed generic rank, by vanishing minors over F((epsilon)).

For one Full factor the two ranks are b and s, by disjoint nonzero coefficient supports in the right and output flattenings. Mid swaps the ranks. Each tensor product has rank equal to the product of local ranks at the chosen subset. The shared-left direct sum over right/output blocks gives additive ranks. Sum over all 2^n subsets: every target contributes (b+s)^n, every source (B+S)^n.

Therefore w (b+s)^(2d) <= u (B+S)^(2d), or

    w/u <= (1+2t/(a+2b-1))^(2d).

This holds over every field, without any assumption of separable E,D.

Univariate version: f b + h s <= u B, f s + h b <= u S. Their sum is tight for Pass's count when c t = a+2b-1.

For the more restrictive transition a=b'=rho b+O(1), b'=b+t, as b grows at fixed rho>1, Gamma=log(w/u)/(d log rho) <= 2 log(3rho/(rho+2))/log rho+o(1) <= 4/3+o(1), since rho+2 >= 3 rho^(1/3). Thus increasing the same-left target count inside these assumptions cannot improve the limiting compression statistic used by the existing cube recursion. This is NOT a lower bound for general matrix multiplication, general independent-left packings, or a new product family. It does not audit the independent 9/4 lower-bound claim.

## Escape direction: nonseparable left maps

Definition 2.2 requires copying the left input. If a new construction allows an arbitrary source left map, the partial flattening rank bound need not hold: a map mixing left indices across the flattening cut cannot be moved to only one side. Local factor maps or permutations preserve or permute the aggregate rank bound.

The companion JS experiment exhausts GL(4,2) for a=2,B=3. Identity ranks (12,16,9,12), sum 49. Maximum observed sum 72, attained 2592 times. This is an invariant-breaking example, not a packing.

## Exact 2-for-1 obstruction, all fields

For a=b=2,t=1,d=1, target F(2,2) tensor M(2,2) and its transpose each have right/output dimensions 6. Two copies (either orientation) and one source F(2,3) tensor M(2,3) have equal right/output dimensions 12. Conciseness forces E,D invertible in any exact packing; left conciseness forces an arbitrary 4x4 source left map G invertible as well. Choose nonzero A so G A is a decomposable nonzero tensor. The source slice is a tensor product of rank-3 full and rank-3 middle slices, hence rank 9. The two target slices are equal or transposed, so their direct-sum rank is even. Contradiction. This is an exact obstruction only, not a degeneration obstruction.

Over GF(2) the companion program also enumerates all 15 nonzero left slices: source ranks 9 (9 slices), 12 (6 slices); two-target ranks 8 (9 slices), 12 (6 slices).

## Next construction

Seek joint source-specific left transformations G_j and right/output maps satisfying sum_j D_j S_j(G_j A) E_j = T(A). For fixed G_j,E_j solve D_j by linear elimination; independently verify every coefficient. Start with u>=2 or nonsaturated dimensions to escape the exact 2-for-1 obstruction. Then derive a replacement for independent-left batching that preserves the source-specific G_j maps and account for all additional products. No exponent improvement established.
