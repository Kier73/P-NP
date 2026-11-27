# Honeycomb Multiplication Conjecture v0.1

## Objects and certificates

A task is (m,k,n,S_A,S_B,O), where support masks are certified structural zeros and O is the requested output mask. A honeycomb Ground consists of axial cells, layer tags, and signed/field-valued linear forms U_h,V_h,D_oh. A product cell evaluates (U_h A)(V_h B). The coefficient certificate for every observed o and allowed pair a,b is

    sum_h D[o,h] U[h,a] V[h,b] = T[o,a,b].

Here T is the restricted ordinary matrix multiplication tensor. Required coefficients are 1 and forbidden coefficients are 0. Negative space has distinct meanings: structural zero, unobserved output, displaced nonzero contribution, certified cancellation, and guard metadata. None implies another.

A geometric label on a bilinear decomposition does not prove an advantage. In a split cyclic group algebra, Fourier diagonalization converts convolution into independent pointwise products; arbitrary linear encoders and decoders make this equivalent to arbitrary bilinear decompositions. Thus the relevant extra constraint is a realizable, costed local grammar, not the cell labels. Require explicit adjacency/layer routing for linear operations, charge all arithmetic and communication, and record boundary interfaces at each recursive scale. HONEY-006/007 currently certify algebraic cells, not bounded-locality physical routing.

## Established baseline

Disjoint monomial routing family of HONEY-005 requires P Q L >= m k n for dense tasks. Classical Strassen supplies seven signed product cells for a 2x2 dense block, hence the weak existence conjecture (cancellation beats disjoint routing) is already established by a known algorithm. No novelty of rank is claimed.

HONEY-006: all 4096 support/observation triples for 2x2, 1544256 coefficient comparisons, 3649 GF(2) cases attained the output flattening bound via rank-one synthesis, zero additional product reductions vs best direct/permuted Strassen; 12 forbidden monomials canceled by 24 signed paths in the dense case. Conventional 18 Strassen additions/subtractions exclude standalone negations; HONEY-007 charges two such negations, hence 20 at 2x2.

HONEY-007: 31 task shapes, 1395 executions, 973350 requested-output comparisons, exact counters checked. Compare direct, fully recursive support-pruned Strassen, and adaptive direct/Strassen planner at multiplication weights 1,4,16. Rectangles padded with structural zeros. Counts exclude compilation, memory and wall time. The planner is optimal only over its two-rule recursion grammar at a given weight, not over all algorithms. Sparse and ragged fixtures favor direct. Dense 64: direct 262144 mul + 258048 add; hybrid weight 1 200704 mul + 244480 add; hybrid weight 4 153664 mul + 344048 add; fully signed 117649 mul + 757020 add. Repository CI unverified.

## Conjecture A: geometry-specific shared cancellation (open)

There is an explicit recursively reusable honeycomb stencil with at least two adjacent, independently specified tiles and an exact joint coefficient certificate whose charged arithmetic is strictly smaller than the best independent realization of those tiles under the same allowed rule dictionary and cost model. Require the improvement to persist after charging all boundary encoders, decoders, cancellation layers and any duplicated input observations. Specify the field, dimensions, support, and weights. A relabeling of an existing joint bilinear algorithm is a baseline, not evidence of novelty. Search first for rectangular and heterogeneous tile unions. Report the exact dictionary and compare also with conventional fast algorithms.

Falsifier for a proposed finite stencil: one failing coefficient or a nonpositive net saving after accounting. Exhaustive search may reject a particular dictionary or geometry, not the existential conjecture in general.

## Conjecture B: exponent frontier (open, ambitious)

There exists an explicit square recursive family with total arithmetic O(n^(9/4-delta)) for some fixed delta>0, for unrestricted dense inputs, exact over a specified field. This is a research target, not inferred from Conjecture A. Sufficient certificate: fixed b and rank r < b^(9/4), linear encoders/decoders with finite fixed costs, valid on matrix blocks (coefficients central, preserve A-before-B), and recursion with no hidden costs. T(n)=r T(n/b)+O(n^2) then gives exponent max(2,log_b r), with possible log factor at r=b^2. For varying heterogeneous stencils, bound both products and linear work at all levels; local savings do not imply an exponent gain. Any claimed new bound must be reconciled with the independent claimed 9/4 lower bound rather than assuming it invalid.

## Next experimental milestones

1. HONEY-008: synthesize joint signed stencils across adjacent 2x2/3x3/uneven tiles, compare with direct and known bilinear algorithms, search modulo several fields then verify integer/rational certificates where applicable.
2. HONEY-009: enforce bounded local interface and measure linear routing and storage; implement reproducible timing benchmark (warmup, repeated runs, environment, compile vs execution).
3. HONEY-010: recursively compose only certified candidates and derive recurrence with full arithmetic costs.
