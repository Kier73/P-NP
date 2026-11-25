# MGA-001/B — Dual-certified cut separation and minimal augmentation

Extends [MGA-001](MGA-001.md). Input: independent shared-label supply hyperedges with positive integer multiplicities and a single demand hyperedge D with k labels in the same alphabet. The target is the weakest capacity among cuts that split D, not general tensor conversion.

## Efficient exact separation

Fix root r in D. Every cut splitting D separates r from some other t in D. Hence lambda(D) = min_{t in D minus r} mincut(r,t). Hypergraph min-cut reduces exactly to directed ordinary min-cut: for each hyperedge e insert nodes a_e,b_e, arc a_e -> b_e of capacity k_e, and arcs i -> a_e and b_e -> i of capacity M = 1 + sum_e k_e for every incident site i. Any minimum cut has capacity < M, since a cut of original sites extends to a finite cut of capacity at most sum_e k_e. If e crosses the original cut, the two infinite-direction arcs force a_e on the source side and b_e on the sink side; otherwise both can be put on the corresponding side. Thus the projected min-cut has exactly the hypergraph capacity. All arithmetic is BigInt.

Edmonds-Karp computes each target flow using BFS augmenting paths. For N=n+2m and A=m+2 sum_e |e|, the bound is O((|D|-1) N A^2) arithmetic operations, apart from bit costs. No enumeration of the 2^(n-1)-1 cuts is needed. Each target returns both a feasible flow and a cut of equal capacity. The separate verifier reconstructs the gadget, checks arc capacities, node conservation, root/target identity and flow-cut equality without rerunning the search. The global minimum requires all target certificates. Its projected deficient cut provides MGA-001's separating two-coordinate observer geometry.

## Minimal repair theorem

Let delta=max(0,k-lambda(D)). Adding delta independent labels shared on D raises all D-splitting cut capacities by delta, hence removes every violated demand-cut inequality. Each newly added shared label, on any hyperedge, contributes at most one unit to the minimum witness cut, so no augmentation of fewer than delta labels can suffice. This is an exact minimum in the unit-count objective allowing new D hyperedges, not a cost-optimal physical deployment nor a proof of realizability. If the deficit is zero no repair is needed for this necessary test.

For a 3-site resource example with 3 AB labels and 1 AC label, demand 2 BC labels, the minimum capacity is 1 and one new BC label repairs the cut inequalities. The certificate identifies a mathematical modification rather than merely a rejected candidate.

## A stronger obstruction after the repair boundary

Three binary pairwise wires forming a triangle have capacity 2 across every nontrivial cut; the demand of two GHZ bits on all three sites passes. Yet the triangle tensor is not an exact local linear restriction to GHZ4 over any field. Both tensors have local flattening rank 4 at each party and local dimension 4, so such restriction maps would be invertible. Invertible local maps preserve the minimum nonzero matrix rank in the slice space of a party. Contracting the triangle tensor against a 2x2 coefficient matrix X gives, up to permutations/transposes, X tensor I_2; its nonzero ranks are 2 or 4. GHZ4 has a rank-one slice. Contradiction. The executable compares all 15 nonzero binary covectors for each tensor. This shows why ALL_DEMAND_CUTS_PASS cannot imply realization. The next verifier should exploit slice spaces and jointly certified local maps rather than treating cut repair as sufficient.

## Reproduction and integration

    node approaches/spectral-grounds/experiments/mga001_cut_repair.js

The independent brute oracle enumerates cuts only for small tests, the verifier checks primal/dual witnesses and tests forged values, missing targets and repairs. A 1024-site chain exercises polynomial separation without materializing the cut set. Counters are deterministic; arc scans count BFS adjacency visits, not wall-clock time or total bit complexity. Capacities above JS safe integer range are reconstructed exactly when each supplied multiplicity is safe.

The exported solve(n,supply,demand) and verify(n,supply,demand,result) form the next E-CPU preflight contract. A receiver must bind input inventory, label semantics, alphabet, and demand identity to its own admitted evidence. A valid witness authorizes no resource acquisition or effect by itself. Actual routing, authority, bytes, latency and conversion verification remain distinct. For multiple independent demand hyperedges the single-demand reduction does not establish joint feasibility.

Next: port the verifier to E-CPU's native Python fabric, bind certificates to actual resource offers, and test constructive local restrictions (start with one shared label in a connected incidence hypergraph). Extend obstruction vocabulary with slice rank and exact tensor identity.
