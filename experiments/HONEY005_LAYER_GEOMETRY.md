# HONEY-005 — Layered honeycomb isolation and volume bound

## Exact routing family

For A of shape m*k and B of shape k*n, encode A_ik at (i-sk,-sk,+tau(k)) and B_lj at (sl,j+sl,-tau(l)). Coordinates may be taken in Z_P x Z_Q x Z_L, P>=m,Q>=n, or in the nonperiodic plane with cyclic layer. Read requested C_ij at (i,j,0). Known support masks omit only entries certified to be zero.

For every k != l add an edge to the conflict graph if an allowed pair A_ik B_lj lands at a requested axial output before checking the layer. Proper coloring is necessary and sufficient for coefficient-exact routing: matching k=l always yields the right axial coordinate and zero layer, and nonmatching pairs have distinct formal monomials, so cannot cancel with each other. The layer count within fixed geometry is the chromatic number. Exact coloring is exponential in general; toy search is not an efficient universal compiler.

## Dense rectangular volume theorem

In the periodic family above, suppose inputs and requested outputs are all dense. Let O={0,...,m-1} x {0,...,n-1} in the axial group. Let h_t=(st,st). For any two distinct t,l of the same color, the shifted sets O+h_t and O+h_l must be disjoint: intersection is equivalent to a shifted output colliding with an output, producing an unwanted monomial in layer zero. For each color c, its class of size k_c therefore satisfies mn*k_c <= P*Q. Summing over L colors yields m*k*n <= P*Q*L. This bound is attained by P=m,Q=n,L=k with distinct layer tags.

This is a lower bound on ambient group order for this particular monomial routing family, not a bilinear-rank lower bound for arbitrary algorithms. When a splitting Fourier transform is available, computing every spectral point uses PQL variable-variable products; total arithmetic also includes transforms. Structured/partial tasks need not obey the dense bound. A smaller direct intention compiler may outperform full convolution.

## Validation and next direction

HONEY-001: 50 geometry configurations and 31200 requested-output comparisons, with 21 geometry configurations having aliases under collapsed layers. HONEY-005: 1929 periodic geometries, 403797 input-pair coefficient checks, 10320 requested-output comparisons. Repository CI not checked.

Next: replace monomial encodings by signed/phase-weighted sums so that multiple routes of the SAME input monomial can cancel at forbidden outputs. Use universal coefficient certificates, record full product/linear costs, and compare against standard bilinear decompositions. This changes the assumptions of the disjointness theorem. Exact zero, unobserved, guard metadata, and nonzero displaced layers must remain distinct.
