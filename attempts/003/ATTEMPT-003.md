# ATTEMPT-003 — Critical-Line Singularity Ground (CLSG-001)

Date: 2026-11-26. Private. Stacked on ATTEMPT-002 commit 3e48ca5fa24766685fb01b21b7b6cd33b2541bf8. The user's proposed direction is controlled blow-up, a predetermined critical-line path, and a singularity jet carrying the variables in the Virtual Layer.

## 1. Fixed analytic path and source encoding

Fix s_* = 1/2 + i t_* independently of the formula's solution (t_* = 0 is sufficient). Approach along s(tau)=s_*+i tau, tau>0, tau->0. Use tau=-i(s-s_*) and the positive-real determination of rational powers. One can choose a fixed known critical-line zeta zero as the endpoint instead; the present coordinate is not the Riemann zeta function and requires no RH assumption. The construction is a synthetic Puiseux singularity on a ramified cover, not a meromorphic pole of zeta or a Navier–Stokes solution. The sources of inspiration are singular growth and predetermined geometry. See NIST DLMF 25.10 (https://dlmf.nist.gov/25.10), and Tao's 2026-11-20 discussion of the recent announced results (https://terrytao.wordpress.com/2026/11/20/unforced-euler-singularity-unforced-navier-stokes-singularity-and-the-generalized-riemann-hypothesis/). No claimed Millennium proof is used as a premise.

For explicit 3-CNF F with n variables and m clauses, let E(x)=number of violated clauses, D=2^n, b(x)=sum_{i=0}^{n-1}2^i x_i, and h(x)=E(x)+b(x)/D. Define the scalar function
    J_F(tau) = sum_{x in {0,1}^n} tau^{h(x)-(m+1)}.
Equivalently on u=tau^(1/D), this is a finite positive Laurent polynomial. The expression is given implicitly by local factors:
    J_F(tau) = tau^{-(m+1)} sum_x product_C tau^{1[C(x)=0]} product_i tau^{2^i x_i/D}.
The factor description has polynomial bit size. The expanded sum need not.

**Exact singularity encoding theorem.** Let q=min_x (D E(x)+b(x)). This integer has a unique minimizing assignment because distinct bit strings have distinct b and 0<=b<D. Put p=m+1-q/D. All coefficients are positive; no cancellation. Thus
    J_F(tau) = tau^{-p}(1+O(tau^(1/D))).
More precisely, if there are other terms, the relative correction is at most tau^(1/D)/(1-tau^(1/D)) for 0<tau<1 (all exponents differ by distinct positive integer multiples of 1/D). For n=0 the correction is zero.
    0 < p <= m+1.
    SAT iff p > m.
    min E = floor(q/D).
    b = q mod D; decode x_i from bit i of b.
This holds also for empty formula, empty clause, duplicate or tautological clauses. p is a rational blow-up exponent, not necessarily an integer pole order in s; on the ramified cover its pole order is D p. The bounded physical exponent and the O(n+log(m+1)) bit representation of p control magnitude symbolically, but the denominator (ramification) can be exponential. The leading coefficient is exactly one. The unique selected assignment is the minimum binary rank among minimum-energy assignments.

## 2. Controlled growth along the predetermined path

Set ell=-log tau. A mode j_x(ell)=exp((m+1-h(x))*ell) obeys dj_x/dell=(m+1-h(x))j_x. The relative distribution pi_x=j_x/J has replicator evolution
    dpi_x/dell=pi_x(E_pi[h]-h(x)),
    d E_pi[h]/dell=-Var_pi(h),
    d log J/dell=m+1-E_pi[h],
    d^2 log J/dell^2=Var_pi(h)>=0.
So singular growth selects the minimal energy and rank without altering the path; the normalized flow concentrates as ell->infinity. These exact finite-sum identities are inspiration from blow-up/rescaling, not a PDE equivalence. Direct numerical time evolution or evaluation is not the proposed processor.

**Resolution barrier.** Distinct h values can differ by 1/D. For example fix all variables other than x_0 to zero with unit clauses. The two satisfying assignments differing in x_0 have ratio exp(-ell/D). Reducing the smaller mode to at most half the larger requires ell>=D log 2. This is a barrier to extracting the witness by straightforward concentration with uniform ell budget, not an unconditional lower bound on evaluation algorithms. On u=tau^(1/D), fixed u can require tau exponentially small in D's bit length. Exact symbolic valuations avoid numerical precision and physical magnitude; the formation cost remains.

## 3. Virtual Layer jet algebra

For positive Laurent/Puiseux sums write nu(A) for the lowest exponent. Then
    nu(A B)=nu(A)+nu(B)
    nu(A+B)=min(nu(A),nu(B)).
No cancellation is allowed; the positive leading-coefficient law ensures exactness. This is the classical min-plus/tropical valuation, not claimed as new mathematics. The specific SAT rational encoding, source factors, bounded growth and independent decoding are the experiment. See for valuation background https://doi.org/10.1016/j.jsc.2025.102477.

In implementation store the integer numerator D*nu, separating a global gauge g and normalized local factors f_I. The represented residual valuation is g+sum_I f_I(x_I), with f_I>=0 after subtracting the minimum from each table and adding it to g. For a variable v,
    H(Y)=min_{x_v} sum_{I contains v} f_I(x_I).
Replace its incident factors by H-min H and update g <- g+min H. All unrelated factors remain unchanged. This is exact min-sum elimination, a direct consequence of positive valuation and factor independence. Local gauge shifts preserve the residual objective. The global offset is a valid lower bound after complete source formation, even if later elimination refuses. The exact final g is q, and the fractional part directly reconstructs every variable; no traceback or prefix SAT oracle needed. The indexed factor representation is the Virtual Layer; it never materializes the 2^n terms or any divergent floating-point value.

Variable-indexed incidence sets make fixed low-width paths local. General mode chooses minimal current interface width, then factor count, then index. Structured controls use a fixed source-described order; the path in s is always the same and is independent of the variable order. Each elimination may still require 2^w rows for its interface of width w. A compact scalar q is not a guarantee of cheap construction. The controlled exponent, low-width cases, and exact algebra prove no universal polynomial coverage theorem.

## 4. Executed experiments

[jet.js](jet.js) implements normalized BigInt jet contraction with bounded work and width, a separate unnormalized string-key factor replay, exhaustive small oracle, and deterministic campaign. [evidence.json](evidence.json) retains results.

- 320/320 small random exact minimum energy and binary-rank comparisons; 52 SAT, 268 UNSAT. Includes n=0, empty clauses, repeated literals and tautologies. Independent replay agreed in every case. 320/320 altered pole numerators rejected.
- Equality-chain controls at n=32,128,384 solved with a fixed forward order, exact all-one witness, peak scope 2, charged work 3786,15402,46378.
- Independent pairs at n=32,128,384,1024 solved with fixed pair order, peak scope 2, charged work 1440,5760,17280,46080; 1024-variable input has 2^1024 possible assignments.
- Retained ATTEMPT-002 fresh 384-variable, 1651-clause source: UNKNOWN under 3,000,000 diagnostic allowance after 13 committed eliminations, 46,433 evaluated rows, peak retained scope 13. Lower numerator bound 0; no witness or negative decision. Known planted witness not supplied to the jet function.
- Initial global-scan prototype exceeded an intended large structured test allowance; replaced factor scans with indexed incidence before executing the retained campaign.
- Work charges local factor-table scans, updates, normalization, row evaluation and final checking, not all bit operations, allocation, sorting, index maintenance, initial validation or independent replay. BigInt numerator length is O(n+log(m+1)); for fixed width a standard deterministic bit implementation is polynomial on the admitted family. The general bounded prototype is not a fully clocked formal machine. Independent replay uses its own 15M diagnostic cap. No Node CI or Lean run; executed actual function bodies in a JS runtime. Reproduce: node attempts/003/jet.js.

## 5. Formal outcome and next frontier

Exact singularity-to-witness identity established algebraically and tested. The present contraction route refuses the same satisfiable source that falsified A2; it is not a complete polynomial SAT algorithm. No new full portfolio campaign is claimed. The next problem is to derive a source-sufficient local jet renormalization algebra that prevents high-width overlapping factors from forcing exponential rows, rather than raise the cap or simulate ell. Candidate next mechanism: normalized jet gauges with nonlocal affine/functional quotients and symbolic mixed-interaction factorization. Check whether local jet identities commute with contraction, and charge recognition, translation, bit costs and reconstruction. If a uniform polynomial algorithm obtains the leading valuation (or simply the integer energy plus one witness), then P=NP follows. This remains the unproved requirement.

The controlled blow-up is real for the constructed analytic function, the line is predetermined, and the variables are encoded in its leading singularity. The unresolved issue has moved to the exact formation of the singularity jet within the Virtual Layer.
