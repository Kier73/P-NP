# Architectural & Mathematical Perspective on `P-NP-main`

*Independent test verification, structural audit, and mathematical perspective conducted on 2026-11-24 (Node `v25.2.1`, Python `3.14.0`, Windows).*

---

## 1. Executive Summary

This repository attempts to investigate four major complexity problems—classical $\mathrm{P} \stackrel{?}{=} \mathrm{NP}$ / $\#\mathrm{P}$, algebraic $\mathrm{VP} \stackrel{?}{=} \mathrm{VNP}$ (alongside an external Lean formalization's graph-tensor target), Skolem's recurrence zero-reachability problem, and the $\mathbb{F}_2$ matrix multiplication exponent $\omega < 9/4$—through a single unifying architecture: **source-qualified Virtual Grounds** separating untrusted *producers* from independent source-replaying *verifiers*.

Across **378 files** (~14,973 lines of dependency-free JavaScript and Python across `experiments/`, `checkpoints/`, and five `approaches/*` tracks), the codebase is **mathematically honest and unusually disciplined**: it never conflates `UNKNOWN` (budget/width/verification refusal) with `UNSAT`, separates finite/restricted-family successes from asymptotic claims, and maintains a 39-entry obstruction register ([COMPLEXITY_OBSTRUCTION_ATLAS.md](file:///c:/Users/kross/Downloads/P-NP-main/docs/COMPLEXITY_OBSTRUCTION_ATLAS.md)).

At the same time, running the entire suite and inspecting the underlying equations reveals two sharp realities:

1. **Reproducibility & Engineering Finding:** Out of **123 Python unit tests** and **100 campaign/verifier checks**, **123/123 unit tests** and **99/100 checks** pass (`75/76` JSON evidence replays match byte-for-byte, `23/23` standalone/inline checks pass, `README.md` title-only check passes). The sole failure—`SG-032 canonical fiber campaign`—is not a mathematical bug, but an **engine-dependent work meter**: [canonical_fiber.js](file:///c:/Users/kross/Downloads/P-NP-main/approaches/adaptive-interpreter/src/canonical_fiber.js) invokes `M.tick()` inside `Array.prototype.sort(...)` comparators, causing charged operation counts to vary between Node `22` (CI) and Node `v25.2.1` (local) by 6–104 ticks and shifting node allocations on capped `UNKNOWN` runs.
2. **Mathematical Bottom Line:** Every representation introduced across `SG-001`–`SG-036`, `DGN-001`–`DGN-025`, and `MMG-001` obeys a kind of **complexity conservation law**: changing the Virtual Ground transforms *which* structural invariant governs the exponential barrier (cutwidth, induced treewidth, ROBDD residual cardinality, deletion-backdoor size, local Hamming radius, or GF(2) translation stabilizer dimension), without dissolving the barrier on coupled near-threshold instances. Its strongest lasting contributions are its **exact obstruction theorems** and its **proof-carrying compiler discipline**, rather than a breach of the overarching conjectures.

---

## 2. Full Test & Reproducibility Results

All tests from [.github/workflows/reproducibility.yml](file:///c:/Users/kross/Downloads/P-NP-main/.github/workflows/reproducibility.yml), the Python unit test suites in `approaches/direct-ground-navigation`, and `approaches/matrix-multiplication-grounds/mm_ground.py` were executed directly.

| Suite / Category | Scope | Passed / Total | Elapsed | Notes |
|---|---|---:|---:|---|
| Python unit tests (`direct-ground-navigation`) | `test_algebraic_ground.py`, `test_derived_ground.py`, `test_frontier_ground.py`, `test_self_forming_sat.py` | **43 / 43** | 3.61 s | All assertions passed |
| Python unit tests (`spectral_phase_navigation`) | 10 `test_*.py` modules (`SPN-008`–`010`, rank/phase/parity bounds) | **80 / 80** | 12.27 s | Includes `certificate campaign: {'SAT': 102, 'UNSAT': 33, 'UNKNOWN': 0}` |
| Spectral Grounds JSON diffs (`SG-002`–`SG-010`) | 15 Node campaigns vs committed `evidence/*.json` | **15 / 15** | ~7.9 s | Exact byte-for-byte match |
| Adaptive Interpreter JSON diffs (`SG-011`–`SG-036`) | 36 Node campaigns vs committed `evidence/*.json` | **35 / 36** | ~119 s | `SG-032` failed diff (see §2.1); all 35 others exact match |
| Weighted Fiber Grounds JSON diffs (`DGN-002`–`DGN-025`) | 25 Node campaigns vs committed `evidence/*.json` | **25 / 25** | ~148 s | Exact byte-for-byte match |
| Standalone & inline checks | `SG-001`, `CP-001`, `SG-019`–`036` API smoke, `SG-025` Python TCP transport, `DGN-001` cross-language campaign, `MMG-001` | **23 / 23** | ~37 s | All exited 0 (`MMG-001` 24.40 s, `SG-025` TCP 5.85 s, `DGN-001` 4.44 s) |
| Root README invariant | `# P vs NP in the Virtual Layer\n` | **1 / 1** | <0.01 s | Exact match |

### 2.1 Root-Cause Analysis of the `SG-032` Mismatch

Diffing the fresh output of [canonical_fiber_campaign.js](file:///c:/Users/kross/Downloads/P-NP-main/approaches/adaptive-interpreter/experiments/canonical_fiber_campaign.js) against [SG-032.json](file:///c:/Users/kross/Downloads/P-NP-main/approaches/adaptive-interpreter/evidence/SG-032.json) produced **185 field diffs** restricted exclusively to the keys `work`, `verificationWork`, `total`, `mergeCalls`, `hits`, `allocated`, and `nodes`:

- **Zero semantic disagreements:** Every `status`, `reason`, `witness`, `diff`, `grids`, and `decisionControls` entry matched identically.
- **Why the numbers shifted:** In [canonical_fiber.js](file:///c:/Users/kross/Downloads/P-NP-main/approaches/adaptive-interpreter/src/canonical_fiber.js), `M.tick()` is called inside `Array.prototype.sort(...)` comparators in `arrange` (lines 11, 13), `ordering` (line 19), and `joinFirst` (lines 47, 102). Because V8's internal Timsort/sort comparison count differs slightly between Node `22` (pinned in CI) and Node `v25.2.1` (run locally), `work` and `verificationWork` differ by identical small deltas (e.g., `6` ticks on `equality[0].whole`, `58` ticks on `dense[0].forward`, `104` ticks on `dense[0].minDegree`), which in turn lets the `3,000,000`-capped `UNKNOWN` runs (`dense[4..11]`) execute a few dozen extra `mergeCalls`/`nodes` before hitting the ceiling.
- **Architectural takeaway:** A complexity-metering abstraction (`meter`) that is meant to be reproducible and machine-independent should charge deterministic algorithmic counts (e.g., $\lceil k \log_2 k \rceil$ or fixed comparison counts outside `.sort()`) rather than hooking into a host runtime's comparator callback schedule.

---

## 3. Shape of the Codebase & Unifying Equations

Every study in the repository follows a common architectural template ([VIRTUAL_LAYER_COMPLEXITY.md](file:///c:/Users/kross/Downloads/P-NP-main/docs/VIRTUAL_LAYER_COMPLEXITY.md), [VLD-CP-002-FOUNDATIONAL-STRUCTURE.md](file:///c:/Users/kross/Downloads/P-NP-main/checkpoints/VLD-CP-002-FOUNDATIONAL-STRUCTURE.md)):

$$\mathcal{G}(x) = (S, T, O, I, E), \qquad \mathcal{P}(x) \xrightarrow{\text{budget } B} (y, \pi), \qquad \mathcal{V}(x, y, \pi) \in \{\text{true}, \text{false}\}.$$

Mathematically, the framework attacks a target relation $f: X \to Y$ by attempting to discover an observation/quotient map $q: X \to Q$ and compressed evaluator $g: Q \to Y$ such that:

$$f(x) = g(q(x)) \iff \forall x, x' \in X:\; \bigl(q(x) = q(x') \implies f(x) = f(x')\bigr),$$

augmented according to the requested **intention** $I$:
- **Witness generation ($\mathrm{P}$ vs $\mathrm{NP}$):** A constructive section $s: q(X) \to X$ with $q(s(y)) = y$ and $F(s(y)) = 1$, under a uniform polynomial envelope:
  $$T_{\text{discover}}(F) + T_{\text{verify}}(F, \pi) + T_{\text{eval}}(F) \le C \cdot L^k, \qquad L = 1 + n + \sum_{c \in F}(1 + |c|).$$
- **Exact counting ($\#\mathrm{P}$ / weighted fibers):** Pushforward multiplicity preservation:
  $$w_Q(y) = \sum_{x \in q^{-1}(y)} w_X(x), \qquad |W(F)| = \sum_{y \in Q} w_Q(y).$$
- **Algebraic circuits ($\mathrm{VP}$ vs $\mathrm{VNP}$) & tensor identity:** Formal polynomial equivalence $\mathrm{perm}(X) = [\mathbf{1}] \prod_{i=1}^n \sum_j X_{ij} e_j$ (`SG-010`, `SG-011`) or whole-tensor Gram proportionality:
  $$\Delta = \|\psi\|^2 \|T\|^2 - |\langle T, \psi \rangle|^2 = 0 \quad \land \quad \langle T, \psi \rangle \neq 0 \pmod p.$$

### Inventory of Approaches

| Track | Path | Code / Docs | Core Mathematical Mechanism |
|---|---|---:|---|
| **Spectral Grounds** (`SG-001`–`010`) | [approaches/spectral-grounds/](file:///c:/Users/kross/Downloads/P-NP-main/approaches/spectral-grounds/) | 15 JS, 10 MD | Walsh/Fourier profiles on $\operatorname{Mat}_n(\mathbb{F}_2)$, CAT(0) / cut-cone bounds, shared edge-operator algebras, stabilizer & Choi-nullity rates, moving-frame Pauli frontiers |
| **Adaptive Interpreter** (`SG-011`–`036`) | [approaches/adaptive-interpreter/](file:///c:/Users/kross/Downloads/P-NP-main/approaches/adaptive-interpreter/) | 90 JS, 2 PY, 27 MD | Unified portfolio: XOR-SAT, singular-res + Hall, symbolic permanent DAGs, CRT/p-adic/norm Skolem certificates, ROBDD buckets, watched RUP, flip-radius balls, renamable-Horn backdoors & consensus contraction |
| **Direct Ground Navigation** (`DGN-001` / `PNG` / `SPN`) | [approaches/direct-ground-navigation/](file:///c:/Users/kross/Downloads/P-NP-main/approaches/direct-ground-navigation/) | 34 PY, 1 JS, 7 MD | Imported Python corpus: GF(2) algebraic grounds, spectral phase direct sums, and `SPN-010` meta-SAT self-use policy selection |
| **Weighted Fiber Grounds** (`DGN-002`–`025`) | [approaches/weighted-fiber-grounds/](file:///c:/Users/kross/Downloads/P-NP-main/approaches/weighted-fiber-grounds/) | 44 JS, 25 MD | Interface fiber tables, persistent region banks, coordinate/functional transport, symbolic preimages, retained plans, and GF(2) local translation-stabilizer basis changes |
| **Matrix Multiplication Grounds** (`MMG-001`) | [approaches/matrix-multiplication-grounds/](file:///c:/Users/kross/Downloads/P-NP-main/approaches/matrix-multiplication-grounds/) | 1 PY, 1 MD | Exact $\mathbb{F}_2$ rank-1 tensor flip + plus-move navigation targeting $r^4 < n^9$ ($\omega < 9/4$) |

---

## 4. Deep Perspective on Each Attempt

### 4.1 Algebraic Complexity & Spectral Graph Target (`SG-001`–`SG-010`, `SG-011`)

This is arguably the **most mathematically polished** part of the repository. Rather than guessing heuristics, it proves clean, exact structural theorems around the external $\mathrm{VP} \neq \mathrm{VNP}$ graph-tensor restriction target $X^a \to Y^b$ ($X = T_{K_{4,4}}(2)$, $Y = T_{K_4 \sqcup K_4}(2)$, critical ratio $\gamma = \frac{4\sqrt{2}+8\sqrt{3}}{8+8\sqrt{2}} \approx 1.010332154$):

- **What succeeded:**
  - `SG-001` / `SG-004` give exact closed-form Hilbert and $L_1$ cut-metric distortions for $d^*(A,B) = \sqrt{\operatorname{rank}(A-B)}$:
    $$\kappa_{\text{Hilbert}}(n) = \sqrt{\frac{n}{2(1 - 2^{-n})}}, \qquad D_n = \frac{3\sqrt{n}}{4\sqrt{2}(1 - 2^{-n})} \quad (n \ge 4).$$
  - `SG-005` proves an unconditional equal-power obstruction ($m \ge 3, q \ge 2$): pairing plus/minus parties forces grouped maps $M_i$ to be invertible, conjugating the intrinsic shared edge algebras $E_{i,j}$ forces $M_i = c_i \bigotimes_{j \neq i} F_{i,j}$, and operator Schmidt rank $R(S) = q^2$ on crossed bonds gives the contradiction:
    $$q^m \ge \prod_{i=1}^m R(M_i) = \prod_{i < j} R(F_{i,j})\, R(F_{j,i}) \ge q^{m(m-1)}.$$
    All $2^{2m}$ bipartition flattening cuts pass ($\text{cut}_X - \text{cut}_Y = (a-b)^2 \ge 0$), proving that cut ranks alone are strictly weaker than shared-algebra constraints.
  - `SG-007` and `SG-008` translate the problem into symplectic Pauli geometry: stabilizer maps obey $a/b \ge 2(m-1)/m$ ($3/2 > \gamma$ at $m=4$), and arbitrary complex maps require extensive Choi nullity $\sum_v \nu_v \ge 2m(m-1)b - m^2 a$ ($> 7.8347\, b$ at $m=4$).
- **Where the gap remains:**
  - Every obstruction proven here rules out *restricted* realizations (Hilbert embeddings, cut cones, equal-power maps, sparse/monomial maps, stabilizer maps, bounded non-Clifford resources). Non-stabilizer, unequal-power coherent maps ($a/b < \gamma$, e.g. $a=98, b=97$) remain untouched.
  - On the symbolic permanent (`SG-011`), [symbolic.js](file:///c:/Users/kross/Downloads/P-NP-main/approaches/adaptive-interpreter/src/symbolic.js) constructs an exact arithmetic DAG of size $O(n^2 2^w)$ for live-column cutwidth $w$. This handles $n=256$ tridiagonal matrices in $1{,}021$ arithmetic gates, but reverts to $w = n$ ($O(n^2 2^n)$) on the generic matrix—matching Ryser-like frontier scaling rather than offering a path to $\mathrm{VP}$.

### 4.2 Classical SAT / `#SAT` (`SG-011`–`012`, `SG-018`–`036`, `DGN-001`–`025`)

The classical track exhibits a remarkable evolution across 36 `SG` studies and 25 `DGN` studies, moving through six distinct mathematical lenses:

1. **Exact Frontier / Separator / Bucket Elimination (`SG-011`, `SG-020`–`024`, `SG-032`, `DGN-002`–`025`):**
   - Solves structured chains, grids, ladders, and hidden-parity OR-paths cleanly (e.g., 2,048-variable trees with width 2–3; 181-digit counts on 773 variables; `DGN-025` uncovering GF(2) translation stabilizers $H = \{d : f(x) = f(x+d)\}$ on local 8-variable scopes to re-coordinate shuffled parity OR-paths).
   - **Exact Obstruction Exposed (`SG-032`):** Even on *trivial* independent-set formulas $F_G = \bigwedge_{uv \in E}(\neg x_u \lor \neg x_v)$ where $\mathbf{0}$ is a solution, an induced crossing matching of size $t$ forces $\ge 2^t$ distinct residual functions at the cut. On a $k \times k$ grid ($n = k^2$), *every* variable ordering yields $t \ge \lceil k/160 \rceil$, proving $\Omega(2^{\sqrt{n}/160})$ ROBDD size. Global relational canonicalization is strictly harder than witness discovery.
2. **CDCL Conflict + Watched RUP + Adaptive Clause Weighting (`SG-023`–`025`, `SG-033`–`034`):**
   - `SG-033` and `SG-034` reach mature SAT engineering inside a strict budget envelope $B = \min(3\times 10^6, 16L^2)$: signed Hall matching solves 2,013-variable pigeonhole 3-CNFs; dynamic clause-weighted local search (`0 \le E_t \le 250m`) + phase transfer + watched CDCL + watched RUP solves 16/20 fresh sources up to $n=384$ (all 10 planted instances), leaving 4 unplanted 192/384-variable instances unresolved.
3. **Dual-Space Obstruction Geometry (`SG-035`–`036`):**
   - **`SG-035` (Solution-Space Flip Algebra):** Shifting coordinates $z = x \oplus a$ around a low-violation center $a$ turns clauses into $( \bigwedge_{i \in N(C)} z_i ) \implies ( \bigvee_{i \in P(C)} z_i )$. Exhausting a bounded Hamming ball $d_H(x,a) \le r$ with greedy disjoint-support packing leaves certifies a globally valid pseudo-Boolean cut:
     $$\sum_{i=1}^n (1 - 2a_i) x_i \;\ge\; r + 1 - \sum_{i=1}^n a_i.$$
     Crucially, this proves that scalar violation energy $E(a)$ is misleading: source `192/0` has $E(a) = 1$ violated clause yet $d_H(x, a) \ge 25$ for every satisfying assignment.
   - **`SG-036` (Algorithm-Space Hitting Constraints):** Recognizing renamable Horn via 2-SAT SCCs yields variable-disjoint contradictory implication supports $S_1, \dots, S_p$, certifying $\sum_{v \in S_j} b_v \ge 1$ on deletion-backdoor indicators $b_v$, and proving $|D| \ge 27, 27, 48, 48$ on the 4 retained 192/384-variable residuals while exact consensus contraction $(p \lor R) \land (\neg p \lor R) = R$ collapses concealed controls through $n = 1{,}025$.

**Critical Assessment of the Classical Track:**
Look at the structural shape across all 36 `SG` studies:
- `SG-031` (`complexity_intention.js`) gives a crisp formalization of the **universal witness miter**: encoding $\exists F, w:\; F(w) = 1 \land F(A(F)) = 0$ on the $M(n)$-bit universal 3-CNF mask space. It proves finite completeness at $n=2,3$ ($w=1,2$) and disproves bounded-width elimination at $n=4,5$.
- Yet from `SG-020` through `SG-036`, the **same class of dense near-threshold 3-CNF residuals** consistently escapes every polynomial-budget language:
  - Resolution width explodes (`A01`–`A02`),
  - Factored DAGs hit ~1M nodes (`A03`),
  - ROBDDs hit superpolynomial residual counts (`A04`),
  - Separator tables hit $2^k$ (`A05`),
  - Local parity stabilizers $H$ vanish on generic 3-clauses (`DGN-025`),
  - Flip-ball covering requires $\ge 2^{n - O(\log^2 n)}$ centers at radius $O(\log n)$ (`N06`),
  - Deletion backdoors hit $|D| \ge 27..48$ (`A17`) and consensus pairs find 0 contractions (`A18`).
- Notice also the **meta-complexity trap** in `VLD-CP-002` §11 and `SPN-010`: forming a new representation $(q, g, s, \pi)$ from an obstruction certificate is *itself* a computational problem (`Atlas C03`). If discovery requires solving a 2-copy SAT miter (`SG-028`) or meta-SAT (`SPN-010`) or exponential local table scans (`DGN-025` $2^8$ per group), the hardness simply migrates from the *evaluator* $g$ to the *compiler* $q$.

### 4.3 Temporal / Skolem Zero Reachability (`SG-013`–`SG-018`)

This sub-track is remarkably clean and grounded:
- `SG-013`–`SG-014` show how projected CRT frontiers ($g_j = \gcd(P_j, F_j)$) solve modular orbit exclusion without exploding the combined period, and then exhibit an explicit algebraic local-global obstruction $f(n) = (n^2 - 13)(n^2 - 17)(n^2 - 221)$, which vanishes $\bmod m$ for *every* positive integer $m$ while having no integer roots.
- `SG-015`–`SG-018` stack polynomial root isolation, cyclotomic decomposition, quadratic/general norm bounds, $p$-adic time classes, and coupled projective phases, reducing a 64-source corpus down to explicit remaining residuals. As with Skolem's problem generally (decidable only up to low orders), competing dominant algebraic roots with equal modulus remain the open wall.

### 4.4 $\mathbb{F}_2$ Matrix Multiplication (`MMG-001`)

[mm_ground.py](file:///c:/Users/kross/Downloads/P-NP-main/approaches/matrix-multiplication-grounds/mm_ground.py) tests exact rank-1 tensor flip navigation ($a \otimes b \otimes c + a \otimes d \otimes e = a \otimes (b+d) \otimes c + a \otimes d \otimes (e+c)$) plus 2-to-3 "plus" moves over $\mathbb{F}_2$, verified independently by both bitset tensor reconstruction and output-slice checks:
- Observed run reproduces: $n=2: 8 \to 7$; $n=3: 27 \to 24 \to 23$; $n=4: 49 \to 49$ (even with $8{,}718$ plus moves enabling $150{,}645$ flips).
- The structural coverage bound $\sum \text{incidences} \ge n^3$ requires average coverage $> n^{3/4}$ per rank-1 term to beat $r^4 < n^9$.
- **Why this attempt stalls:** Random pairwise flips over dense $\mathbb{F}_2$ tensor powers explore an astronomically large rank-neutral plateau (even at $n=4$, it does not reach the known $\mathbb{F}_2$ optimum of $47$, and beating $9/4$ at $n=64$ requires $r \le 11{,}585$ while dense verification scales as $n^6 \approx 6.87 \times 10^{10}$ bits). Without symmetry-quotiented multi-term identities or symbolic tensor-power degenerations, random local flip walks are far too myopic.

---

## 5. Architectural & Engineering Observations

1. **Duplicate / Siloed Evolution:** There are clear evolutionary overlaps between Python (`direct-ground-navigation`, `SPN-008`–`010`) and JavaScript (`adaptive-interpreter` `SG-011`–`036` and `weighted-fiber-grounds` `DGN-002`–`025`), plus unbridged silos: e.g., `SG-035` computes exact global pseudo-Boolean inequalities $\sum (1-2a_i)x_i \ge d_j$, and `SG-036` computes deletion-backdoor lower bounds and consensus contractions, yet neither feeds into `SG-034`'s watched CDCL or into a multi-center pseudo-Boolean / cutting-plane backend.
2. **Incomplete Index & CI Coverage:** As noted in `VLD-CP-002` §12, [RESEARCH_INDEX.md](file:///c:/Users/kross/Downloads/P-NP-main/RESEARCH_INDEX.md) omits `direct-ground-navigation`, `weighted-fiber-grounds`, and `matrix-multiplication-grounds` from its top `## Approaches` summary table, and `MMG-001` is not yet wired into [reproducibility.yml](file:///c:/Users/kross/Downloads/P-NP-main/.github/workflows/reproducibility.yml).
3. **Operation Meters vs. Bit Complexity:** `meter.tick()` omits `BigInt` word lengths (up to `4096`-bit masks), `JSON.stringify` binding/equality scans (`same(a,b)`), hash-map growth, and—in `SG-032`—relies on `Array.prototype.sort` comparator call counts. These meters are useful relative lab diagnostics within one Node version, not formal bit-complexity proofs.

---

## 6. Constructive Perspective: What Is Most Valuable Next

If the goal is to make genuine scientific progress rather than accumulate more single-heuristic SAT backends, three steps stand out directly from the codebase's own data:

1. **Fix Non-Deterministic Metering (`canonical_fiber.js`):** Remove `M.tick()` from inside `.sort(...)` comparators (charge a deterministic $\lceil m \log_2 m \rceil$ or fixed pass count instead) and regenerate `SG-032.json` so CI is invariant across V8/Node versions.
2. **Bridge the Two Most Original Ideas (`SG-035` + `SG-036` + Cutting Planes):** Today, `SG-035` stops at *one* center's inequality per residual source, and `SG-036` stops at `language-excluded`. Combining *multiple* qualified centers' pseudo-Boolean cuts $\sum_j \lambda_j \bigl((1-2a^{(j)}) \cdot x \ge r_j + 1 - |a^{(j)}|\bigr)$ with watched CDCL / resolution or parity quotients (`DGN-025`) directly attacks Atlas `N01` / `A16` without enlarging a raw flip ball.
3. **Shift `MMG-001` from Random Flips to Algebraic Quotient Search:** Replace dense $n^6$-bit tensor verification and random 2-term flips with symmetry-invariant (sandwiching / $\mathrm{GL}_n^3$-orbit) multi-term templates and symbolic degeneration checks, where the search space is tractable.

**Overall verdict:** As an attempt to resolve $\mathrm{P} \stackrel{?}{=} \mathrm{NP}$ or $\omega < 9/4$, this codebase—by its own strict accounting—does not break through the classical complexity barriers. As a **self-auditing, proof-carrying experimental mathematics environment**, however, its refusal discipline, dual-space obstruction certificates (`SG-035`/`SG-036`), and exact algebraic/spectral obstructions (`SG-001`–`SG-008`, `SG-014`) set an exceptionally high standard for intellectual honesty.
