# SG-001 — Spectral Grounds, Fourier navigation and sharp Hilbert obstruction

Date: 2026-11-24. Research target: [Anthropic VP != VNP formalization](https://github.com/anthropics/formal-math/tree/main/vp-vnp), especially [Statement.lean](https://github.com/anthropics/formal-math/blob/main/vp-vnp/Statement.lean), [Prices.lean](https://github.com/anthropics/formal-math/blob/main/vp-vnp/Paper/Prices.lean), [Crossing.lean](https://github.com/anthropics/formal-math/blob/main/vp-vnp/Paper/Crossing.lean) and [Alternative.lean](https://github.com/anthropics/formal-math/blob/main/vp-vnp/Paper/Alternative.lean). The external claim is algebraic VP != VNP, not classical P != NP. Source links refer to main as examined on the date above.

## 1. First adversarial target: observer fusion

Flattening rank across a fixed cut is a spectral point. Two independent binary-coordinate cut prices d1,d2 on the four vertices 00,01,10,11 are individually admissible. Their arithmetic sum is Hamming distance, with squared diagonals summing to 8 and squared sides summing to 4, contrary to the quadrilateral inequality for prices. The same holds after a positive common rescaling.

The geometric mean of flattening ranks is not necessarily a spectral point. Over any field, use disjoint basis vectors and tensors T1=sum_{i=1}^q a_i b_0 c_i, T2=sum_{i=1}^q a_0 b_i c_{q+i}, q>1. Across cuts A|BC and B|AC, their ranks are (q,1) and (1,q). Their sum has ranks (q+1,q+1), so its geometric-mean rank is q+1 > 2 sqrt(q). This violates subadditivity.

These are exact exclusions of unrestricted observer fusion, not counterexamples to the external theorem: the fused object fails a premise. A Ground's admission contract must retain that distinction.

## 2. Observation space and exact navigation

Let M_n = Mat_n(F_2), N=2^(n^2), and S_r={W:rank W=r}. Use additive characters chi_B(A)=(-1)^<B,A>, where <B,A> is the entrywise inner product modulo two. For a Hilbert-valued map f, define

E_r(f) = mean_{A in M_n,W in S_r} ||f(A+W)-f(A)||^2.

Let p_r(B) = Pr_{W in S_r}(<B,W>=1). The character cut metric is |chi_B(A)-chi_B(A')|/2. The squared energy ratio for this metric is p_r(B)/p_1(B).

For Hilbert-valued f, normalize the Fourier transform by 1/N. Parseval, applied to the finite-dimensional span of its values, gives

E_r(f) = 4 sum_{B != 0} p_r(B) ||hat f(B)||^2.

All nonzero B have p_1(B)>0 since rank-one matrices span M_n. Thus E_r/E_1 for a nonconstant map is a weighted average of the character ratios. A maximum is attained by a character. This is an exact quotient of the optimization problem, not an assumption about the representation dimension.

Rank-class indicators have Fourier coefficients N-independent in definition: use their unnormalized Walsh transforms H_r(B)=sum_{W in S_r} chi_B(W). Recover odd counts as (|S_r|-H_r(B))/2. Classifying matrices by row elimination and applying n Walsh transforms costs O(nN log N) integer operations after rank classification (plus O(N n^3) elementary bit operations for naive elimination; packed rows accelerate it). This avoids N^2 pair checks but N remains exponential in n^2. Store O(nN) integers in the supplied experiment.

### Reproducible result

Run from repository root:

    node experiments/fourier_observers.js

The defining experiment function was executed in a JavaScript isolate before committing. It compares the transform with a direct parity-count oracle for n=2,3; n=4 uses integer counts and exact cross-multiplication checks. The checked source is dependency-free. No separate Node or Lean build is asserted.

| n | nonzero B | rank-class sizes r=0,...,n | max E_r/E_1, r=1,...,n |
|---|---:|---|---|
| 2 | 15 | 1,9,6 | 1,3/2 |
| 3 | 511 | 1,49,294,168 | 1,3/2,7/4 |
| 4 | 65535 | 1,225,7350,37800,20160 | 1,3/2,7/4,15/8 |

Each tested rank class has one observed Fourier profile. Rank-one characters maximize all tested ratios. The following argument establishes the endpoint r=n for arbitrary n, and proves optimal Hilbert distortion of the square-root rank distance. The more general statement that rank-one characters maximize every intermediate r in every n remains a separate question.

## 3. Sharp endpoint theorem, arbitrary n

**Theorem (Hilbert-observer contraction).** For n>=1 and every map f:M_n -> H into any real or complex Hilbert space,

E_n(f) <= 2(1-2^(-n)) E_1(f).

The constant is attained by any nonzero rank-one Fourier character.

**Proof.** A uniformly distributed rank-one matrix W=uv^T is obtained from independent uniformly distributed nonzero vectors u,v in F_2^n (over F_2 this factorization is unique). If rank B=k>=1, then Pr(Bv !=0)=(2^n-2^(n-k))/(2^n-1). Conditional on this, exactly 2^(n-1) nonzero vectors u pair to 1. Therefore

p_1(B) = 2^(n-1)(2^n-2^(n-k))/(2^n-1)^2,

which is minimized at k=1.

For full-rank W let lambda_n(B)=E chi_B(W) on GL_n(F_2). We evaluate it by Mobius inversion on the lattice of subspaces of V=F_2^n. For any subspace U of dimension d, the Mobius coefficient mu(U,V)=(-1)^(n-d) 2^((n-d)(n-d-1)/2). The indicator of im(W)=V is the sum of mu(U,V) over im(W) subset U subset V. Also sum_{im W subset U} chi_B(W) is 2^(nd) if U subset ker B^T and zero otherwise, by orthogonality on the linear space of maps into U. With Gaussian binomial coefficients [m choose d]_2, the unnormalized full-rank character sum is

S = sum_{d=0}^{n-k} [n-k choose d]_2 (-1)^(n-d) 2^((n-d)(n-d-1)/2 + nd)
  = (-1)^n 2^(n(n-1)/2) sum_{d=0}^{n-k} [n-k choose d]_2 (-1)^d 2^(d(d+1)/2)
  = (-1)^n 2^(n(n-1)/2) product_{i=1}^{n-k}(1-2^i)
  = (-1)^k 2^(n(n-1)/2) product_{i=1}^{n-k}(2^i-1).

The third equality is the finite q-binomial identity at q=2, t=-2: sum_d [m choose d]_q q^(d(d-1)/2)t^d=product_{j=0}^{m-1}(1+tq^j). It also follows by induction using the Gaussian-binomial recurrence. The stated lattice Mobius coefficient follows from the same identity at t=-1 and the defining Mobius recursion.

Divide S by |GL_n|=2^(n(n-1)/2) product_{i=1}^n(2^i-1). This yields

lambda_n(B)=(-1)^k / product_{i=n-k+1}^n (2^i-1).

For k>=1, the denominator includes 2^n-1 and all remaining factors are >=1. Hence p_n(B)=(1-lambda_n(B))/2 <= (1+1/(2^n-1))/2. Equality holds at k=1. Since p_1 is minimized at k=1, the ratio p_n/p_1 is maximized there. Substituting gives

max p_n/p_1 = 2(1-2^(-n)).

Apply the Fourier energy identity above. Constant maps have zero energy on both sides. QED.

### Rank-one construction for all ranks

For rank-one B=ab^T, a uniform rank-r matrix W maps a fixed nonzero b to zero with probability (2^(n-r)-1)/(2^n-1). Conditional on a nonzero image it is uniform over nonzero vectors, by GL_n invariance. Thus

p_r(B) = 2^(n-1)(2^n-2^(n-r))/(2^n-1)^2,
p_r(B)/p_1(B) = 2(1-2^(-r)).

This formula is exact in every n, independent of the unresolved intermediate-r maximum.

## 4. Exact Hilbert distortion of the square-root rank metric

Let d*(A,B)=sqrt(rank(A-B)). This is a metric by rank subadditivity and subadditivity of the square root. It has E_r(d*)=r, where here E_r means the mean squared distance rather than an embedding energy.

For an embedding f satisfying a d* <= ||f(A)-f(B)|| <= b d*, with a>0, distortion is b/a. The endpoint theorem implies a^2 n <= E_n(f) <= C_n E_1(f) <= C_n b^2 where C_n=2(1-2^(-n)). Hence distortion^2 >= n/C_n.

For the matching upper bound embed every A as the vector of all rank-one characters, rescaled so that every rank-one displacement has squared distance 1. Invariance under invertible row and column transformations makes the resulting squared distance for a displacement of rank r equal to the rank-one energy ratio 2(1-2^(-r)). Since this is the sum of the first r terms of the decreasing geometric sequence 1,1/2,1/4,..., the ratio 2(1-2^(-r))/r is decreasing in r. Thus b^2=1 and a^2=C_n/n attain the lower bound.

**Corollary.** The optimal Hilbert distortion is exactly sqrt(n/[2(1-2^(-n))]), with no restriction on target Hilbert dimension. The construction is explicit, though its coordinate count is (2^n-1)^2.

| n | optimal squared distortion |
|---|---|
| 2 | 4/3 |
| 3 | 12/7 |
| 4 | 32/15 |

A separate exact negative-type witness for n=2 uses B=I. The signed sum sum_W chi_I(W) rank(W)=1, so sum_{A,A'} chi_I(A)chi_I(A')d*(A,A')^2=16>0. A squared Hilbert distance with zero-sum coefficients must have nonpositive quadratic form. The experiment also finds such witnesses in dimensions 3 and 4.

## 5. Meaning for the external proof

Alternative.lean derives the square-root rank price under failure of the contracting case, and the flat case concerns finite Euclidean realizations, not a claim that the entire binary matrix rank geometry embeds into Hilbert space. A non-Hilbert price can be consistent with the theorem. The Hilbert exclusion above therefore isolates a class of observer representations; it neither establishes contraction of all prices nor disproves the separation theorem.

A finite exploratory search also tested the first crossing inequality in Crossing.lean against d* for n=2. With x fixed to zero by translation symmetry, all 16^3 endpoint triples and 17 ratios p:q=k:(16-k), k=0..16 were considered. For each pairing, maximize the required nonnegative hub coefficient over all hub pairs; a zero hub distance with positive residual would be an immediate violation. Compare the sum of squares of the two required coefficients with 2(p^2+q^2). No numerical violation was observed (69,632 endpoint/weight settings). This was a floating-point diagnostic, not an exact exhaustive check over all real weights and not a proof. It is not part of the committed reproducible Fourier experiment. The previous conversation's determinant regression counts were not independently reproduced in this round.

## 6. Next Virtual Ground: partial spectral functions

Represent candidate prices by finite observations of tensor restrictions and wire exponents. Admit only exact witnesses and preserve unknown values. The next implementation should source-pin the spectral definition, construct a registry of tensors and explicit restriction maps, and enforce multiplicativity, subadditivity, monotonicity and normalization as appropriate to that definition. Extract finite infeasibility certificates rather than interpreting a failed numerical optimization as a theorem.

Use GL_n row/column actions and translations to reduce candidate observations where admissibility and reconstruction justify the quotient. The target is not to assume a Hilbert representation, but to investigate whether square-root rank saturation is compatible with the actual spectral constraints. A finite compatible assignment is only partial evidence, while a finite exact obstruction to necessary constraints excludes the targeted assignment. A valid counterexample to any theorem requires all its premises.

## Evidence status

Analytical proofs in sections 3–4 are derived here and have not been independently peer-reviewed or Lean-formalized. The Walsh calculation and the separate floating-point crossing diagnostic were executed in this session. No claim is made that the source paper is false, or that a polynomial algorithm for an NP-complete problem has been found. This research records a sharp restriction on a particular class of observation geometries and a concrete next search target.
