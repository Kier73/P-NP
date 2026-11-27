# ATTEMPT-005 — Positive renormalization with controlled auxiliary loss (PRG-001)

Date: 2026-11-26. Private P-NP. Stacked on ATTEMPT-004 commit f79b06b469c93f843d53009f706f098f54eb2642. This round develops the positive auxiliary Ground tower suggested by the September/November singularity and GRH mechanisms audited in Attempt 4. It does not use those theorem conclusions as premises.

## 1. Correct the intended observation

Write C_P for the count of satisfying extensions of prefix P, Z_P(tau)=sum_{x extends P} tau^E(x), tau=2^-(n+2). Then 0 <= Z_P-C_P <= 1/4. Attempt 4's sufficient enclosure width U-L<3/4 is unnecessarily strong: C_P is an integer in [L-1/4,U], an interval of length <1. A uniform polynomial implementation of that enclosure would compute #SAT exactly, not merely decide SAT.

Instead admit either certified U<1 (no satisfying extension) or L>1/4 (positive extension). Large uncertainty entirely on one side is irrelevant. For integer count bounds l<=C_P<=u the finite-scale bounds l<=Z_P<=u+1/4 suffice whenever l>=1 or u=0. Positive certificates can be constructive; negative certificates need a complete upper-bound argument.

## 2. Positive auxiliary copy algebra

Use source Boolean indicator factors f_C(x_C)=1 if C satisfied, else 0; a marked prefix introduces original-source unit factors. Their sum-product contraction is exactly the leading coefficient C_P of the critical-line singularity. This is the zero-energy coefficient of the positive generating function, not a numerical approximation.

For a bucket of factors involving a variable v, partition into groups G_1,...,G_g with local products a_j(v,Y). For fixed retained coordinates Y:
    sum_v prod_j a_j(v,Y) <= prod_j sum_v a_j(v,Y).
The right side counts independent copies of the shared coordinate. The exact local excess consists of non-diagonal copy assignments. All factors are nonnegative, so replacing any bucket by this upper relation preserves a global upper bound under subsequent multiplication and summation. An upper bound of zero excludes a source solution.

Normalize the copies using one sum-owner (first group in deterministic scope ordering):
    sum_v prod_j a_j(v,Y)
      <= (sum_v a_1(v,Y)) prod_{j>1} max_v a_j(v,Y)
      <= prod_j sum_v a_j(v,Y).
Only one group per eliminated coordinate contributes its binary sum. Equivalently in the normalized uniform measure the owner averages and other copies take maxima. This is a standard sum-max mini-bucket upper relaxation; no claim of novelty for the inequality itself. It prevents artificial binary multiplicity from entering the total measure, without enforcing all consistency. For a fixed grouping/order the normalized contraction is no larger than the unnormalized one, by monotonicity and induction. A larger width may change the grouping and need not improve the bound: take min over independently verified levels. A completed unsplit contraction is exact. For a fixed width, integer factor sizes and row counts have polynomial bounds; all routes also have explicit diagnostic work refusal.

## 3. Singularity scale and structural loss are distinct

Power the original energy, keeping the assignment coordinate shared:
    Z_P(tau^k)=C_P+R_k, 0<=R_k<=2^(n-|P|) tau^k.
This is not independent replication Z_P(tau)^k. A certified integer interval [l,u] gives [l,u+2^(n-|P|)tau^k]. The residual tail decreases geometrically in k. The structural uncertainty u-l does not. Increasing singular growth or shrinking tau cannot itself remove positive spurious leading amplitude introduced by auxiliary coordinate copies.

Thus separate two ledgers: analytic tail and auxiliary consistency loss. The latter needs a source-qualified structural correction rather than additional amplification.

## 4. Constructive lower certificate and cheaper upper route

A source-checked satisfying assignment can be generalized to a cylinder (partial assignment) if every original non-tautological clause has at least one fixed satisfying literal. Then all 2^f completions, f free variables, are satisfying. Independent verification is a direct scan of the original clauses and the partial assignment. Disjoint certified cylinders can be added; overlapping cylinders may not be naively summed.

A simpler upper bound packs disjoint variable sets B_i, retaining source clauses wholly contained in each block. Compute exact local counts c_i by enumeration at fixed width. Ignoring all crossing clauses yields:
    C_empty <= 2^(n-sum_i |B_i|) prod_i c_i.
No external solver or oracle is needed. A distinct-variable and source-clause-index checker qualifies the upper product. This deliberately simple comparator is important: complexity of the auxiliary representation must pay for useful information.

## 5. Source-region correction

For a source variable v, exact substitution gives F_0,F_1 on n-1 variables with compact relabeling, and
    C(F)=C(F_0)+C(F_1).
If [l,u] is a parent interval and [l_b,u_b] valid child intervals, refine by
    l' = max(l,l_0+l_1)
    u' = min(u,u_0+u_1).
The lower bound combines only disjoint source regions. The upper bound is monotonically nonincreasing by construction even when local grouping changes. The producer chooses a coordinate with the most split groups, ties by original incidence then index; this is a heuristic observation of consistency loss, not a proof that this coordinate maximally reduces it. The checker need not trust the heuristic: it reconstitutes both restricted original sources and replays every completed node. Incomplete nodes retain trivial [0,2^n]. Fixed depth two gives at most seven local Grounds; growing unrestricted depth can be exponential.

## 6. Executed evidence

All campaigns executed actual JavaScript functions in a module shim. No Node hosted CI, Lean verification, or complete bit-clock. Integer computations and source receipt checks are exact, but diagnostic work excludes some control, allocation, sorting, bit costs, independent replay and the separate reused-witness cube formation. Width and work settings chosen by the assistant; small samples do not establish scaling or coverage.

- [tower.js](tower.js), [evidence.json](evidence.json): 240 small source/prefix inputs, 720 levels across widths 3,5,8, all matched exact exhaustive counts; 720 altered raw-count claims rejected. Small generator is dominated by easy negative/empty-clause cases; do not generalize these exact counts to dense SAT.
- Independent-pair source n=1024 exact count 3^512, 48,128 charged work, fixed scope 2. Parity contradiction n=383 exact zero, 59,654 units.
- [normalized-evidence.json](normalized-evidence.json): 120 denser small sources, 360 matched levels, 322 levels with splits. Normalized upper strictly improves clipped copy upper in 320/360; 360 nontrivial bounds, 38 exact intervals, 251 positive levels, 109 unknown, 0 negative. All 360 normalized tampered raw counts rejected. Sources have many solutions; not a balanced negative campaign.
- Retained 384-variable source: width 3/5 copy bounds both trivial 2^384; normalized log2 upper 382.0432/382.4058, charged work 406,995/864,301. Width 7 refuses at its 1M per-level cap. Wider bound not necessarily better. These are separate route comparisons, not a single new aggregate-budget solver.
- [pack.js](pack.js), [pack-evidence.json](pack-evidence.json): 480 exhaustive small upper-bound comparisons and 480 tamper rejections. Retained dense log2 upper by widths 3,5,7,9: 363.9649,359.6019,356.5693,356.3855, work 50,528,64,104,113,992,297,980 respectively. Disjoint blocks outperform normalized overlapping tower in bound tightness and charged work on this instance.
- Reuse the verified witness from Attempt 4 (not planted witness, not newly solved): admit a cylinder with 41 free bits, certifying at least 2^41=2199023255552 satisfying assignments. The one-sided positivity intention is already resolved despite a huge interval. Cube formation is unmetered here and separately verified.
- [loss-counterexample.json](loss-counterexample.json): independently exhaustive 14-variable,66-clause UNSAT source, true C=0. Normalized widths 3,5,7 give upper 5824,2800,58. Amplification powers 1,2,4,8 all remain UNKNOWN because structural leading amplitude persists. This refutes completeness of those fixed auxiliary policies, not all possible polynomial algorithms.
- [repair.js](repair.js), [repair-evidence.json](repair-evidence.json): width 7, depth 1 leaves upper 58; depth 2 obtains exact zero with 7 nodes and 267,181 diagnostic work, independent replay and modified root-bound rejection.
- [repair-campaign.js](repair-campaign.js), [repair-holdout.json](repair-holdout.json): frozen width 7/depth 2, 30 fresh dense 14-variable sources, all bounds independently verified and contain exact oracle count, all 30 tighten. Of 11 UNSAT sources, root proves 0 and correction proves 1, leaving 10 unresolved. Of 19 SAT sources, 18 establish positive lower and 1 refuses. Count comparison is not a witness-recovery benchmark; positive count certificates imply existence, not necessarily an already exported witness. This is a fixed-route failure corpus, not a full A1–A5 portfolio evaluation.

Reproduce original small/dense tower campaign with node attempts/005/tower.js, normalized campaign with node -e 'console.log(require("./attempts/005/tower.js").normalizedCampaign())', repair with node attempts/005/repair.js and fresh campaign with node attempts/005/repair-campaign.js. Pack module exports producer/checkers; pack small generator seed 51003, n=3+rnd(10), m=3n, 160 trials and widths 3,5,7; LCG update seed=(1664525*seed+1013904223) mod 2^32 and rnd=(seed>>>8)%bound, distinct variable triples and independent signs as in repair-campaign. Dense pack and cube receipts independently replay from retained source and earlier witness. Original copy receipts labeled with mode after extension.

## 7. Formal result and next obligation

The new theorem is a sound composition of count envelopes with explicit separation of analytic residual and auxiliary loss. The prototype is not a universal polynomial SAT algorithm; the fresh negatives make that failure concrete. It is also not a proof of uniform polynomial exact counting.

Next pursue **source-qualified overlap correction without binary region proliferation**: derive identities or affine/nonlinear interface quotients allowing multiple copy-equality constraints to be restored at once; test whether the same upper-bound improvement can be obtained by composing correction operators instead of enumerating both children. Retain certified loss progress, not only number of repaired splits. A uniform polynomial one-sided separation for every required prefix (including all formation/replay costs) would suffice for P=NP. The key missing lemma is a lower bound on useful structural correction per charged step, or another source-derived strategy guaranteeing polynomial completion. There is no established such lemma.
