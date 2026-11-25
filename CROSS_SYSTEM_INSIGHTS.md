# Cross-System Bridge Insights: P-NP-main × E-CPU-main

**Date:** 2026-11-25  
**Status:** Active Research — Verified Engines & Open Frontiers

---

## Abstract

This document records the mathematical insights, governing equations, and
verified computational results obtained by bridging two independent systems:

| System | Role | Key Primitives |
|--------|------|----------------|
| **P-NP-main** | Multi-route SAT/UNSAT decision + RUP proof production | `resolve_pnp.js` — 7-stage resolver, `SG-011`–`SG-036` algebraic/combinatorial engines |
| **E-CPU-main** | Capability-gated pure verification + hypervisor-audited execution | `HeadlessOS`, `VirtualLayerRuntime`, `HypervisorPolicy`, `FiniteState`, `FormedObserverMachine` |

The bridge (`ecpu_pnp_assist.py`) treats P-NP-main as an **untrusted external
synthesizer**: every witness, proof, optimality claim, control word, and
trajectory count is independently re-verified inside E-CPU-main's hypervisor
before admission.  E-CPU-main is never modified—it operates as a read-only
verification oracle.

> **Epistemic note:** This work does not prove P = NP or P ≠ NP.  It develops
> exact structural reductions that *characterize the shape of the barrier* on
> verified benchmark families, and builds verified engines that solve all
> benchmarks where tractable quotient structure exists.

---

## 1. The Core Equation: Quotient Complexity Reduction

Every technique in the bridge rests on one governing idea.  Given a decision
problem $f: X \to \{0, 1\}$ (e.g., SAT on a CNF formula $F$), find a quotient
map $q: X \to Q$ such that:

$$f(x) = g(q(x)) \quad \text{where } |Q| \ll |X|, \quad T(g) \in \text{poly}(|Q|)$$

The complexity of deciding $f$ then reduces to the cost of computing $q$ plus
the cost of evaluating $g$ on the compressed domain.  When $q$ exists in
polynomial time, $f \in \mathrm{P}$.  The challenge is discovering $q$ — and
the fundamental tension the codebase reveals is:

$$\boxed{T_{\text{total}} = T_{\text{discover}}(q) + T_{\text{compress}}(q(x)) + T_{\text{decide}}(g) + T_{\text{verify}}(\pi)}$$

where $T_{\text{discover}}$ is itself a search problem.

---

## 2. Five Bridge Capabilities and Their Equations

### 2.1 Scaled Proof-Carrying Intention Sufficiency

**Problem:** E-CPU's `FiniteState.create` imposes a hard cap at $K \le 12$
features (brute-force truth-table enumeration over $2^K$ states).  Real SAT
instances have $n \gg 12$.

**Solution:** Factor the problem through a 3-CNF hitting-set + binary-adder
tree construction:

$$\text{CnfBuilder}(n, \text{clauses}) \xrightarrow{\text{binary adder}} \text{PB constraint: } \sum_{i \in S} w_i x_i \le B$$

The binary adder tree introduces $O(|S| \log B)$ auxiliary variables and
$O(|S| \log B)$ clauses, maintaining 3-CNF form.  The resolver produces a
witness (SAT) or RUP proof (UNSAT), which the E-CPU hypervisor independently
verifies via pure-Python `verify_cnf_witness_pure` / `verify_rup_proof_pure`
operators.

**Governing inequality (optimality):**

$$\text{cost}^* = \min \left\{ \sum_{i=1}^{n} w_i x_i \;\middle|\; x \text{ satisfies } F \right\}$$

Binary search on $B$ finds $\text{cost}^*$ with $O(\log(\sum w_i))$ calls to
the SAT oracle.  RUP proof of UNSAT at bound $B = \text{cost}^* - 1$ certifies
optimality.

**Verified result:** `ScaledFiniteState` with $n = 24$ variables (exceeding
$K = 12$ cap) produces hypervisor-certified optimal solutions with RUP
optimality proofs, while `SufficiencyRefused` correctly fires for $K > 12$ on
the native path.

### 2.2 Inverse Observer Word Synthesis (Moore Quotient)

**Problem:** Given a formed observer machine $M = (Q, \Sigma, \delta, \lambda, q_0)$
(INTENT-001 Moore quotient), synthesize an input word $w$ that drives $M$ from
$q_0$ to a specified target state $q_t$, or prove no such word exists.

**Equation (reachability as SAT):**

$$\text{Reach}(q_t, h) \iff \exists (a_1, \dots, a_h) \in \Sigma^h : \delta^*(q_0, a_1 \cdots a_h) = q_t$$

Encoded as a CNF over $h \cdot \lceil \log_2 |\Sigma| \rceil$ Boolean variables
with transition-consistency clauses.  A SAT witness decodes to the control word;
UNSAT + RUP at all horizons $h = 1, \dots, h_{\max}$ certifies unreachability.

**Verified result:** 4-state, 2-symbol observer machine → synthesis produces
valid control words to reachable states; unreachable states receive RUP
unreachability certificates at every horizon $1 \le h \le 6$.

### 2.3 Long-Horizon Trajectory Counting (SG-013 Modular Matrix Jump)

**Problem:** Count the number of distinct observation trajectories of length $T$
through a formed observer machine, where $T$ may be astronomically large (e.g.,
$T = 2^{128}$).

**Equation (matrix exponentiation over modular rings):**

$$\text{count}(T) = \mathbf{e}_{q_0}^\top \cdot A^T \cdot \mathbf{1} \pmod{m}$$

where $A$ is the $|Q| \times |Q|$ transition matrix.  For exact counts, compute
over multiple primes $m_1, \dots, m_k$ and reconstruct via CRT:

$$\text{count}(T) = \text{CRT}\bigl(\mathbf{e}_{q_0}^\top A^T \mathbf{1} \bmod m_j\bigr)_{j=1}^k$$

Repeated squaring computes $A^T \bmod m$ in $O(|Q|^3 \log T)$ — polynomial in
$\log T$, independent of $T$.

**Verified result:** Brute-force agreement at $T = 1, \dots, 10$ for a
4-state machine, then correct modular computation at $T = 2^{128}$
($= 340282366920938463463374607431768211456$) — a horizon where brute-force
enumeration is physically impossible.

### 2.4 Minimum Deletion Backdoor Quotient

**Problem:** Given a 3-CNF formula $F$ on $n$ variables, find the minimum
deletion backdoor set $B^* \subseteq \{x_1, \dots, x_n\}$ such that
$F \setminus B^*$ falls into a polynomial-time decidable fragment (2-SAT or
Horn).

**Complexity equation:**

$$\boxed{T_{\text{decide}}(F) \le 2^{|B^*|} \cdot \text{poly}(|F|)}$$

This is the **parameterized complexity** reduction: NP → FPT with parameter
$|B^*|$.  When $|B^*|$ is small, the formula is "almost tractable."

**Algorithm:**

1. **Tarjan SCC detection** on the 2-SAT implication graph of the residual
   $F \setminus B$ identifies contradictory components ($x$ and $\neg x$ in
   the same SCC).
2. **Iterative deepening:** For target bound $k = 0, 1, 2, \dots$, encode
   "select $\le k$ variables to delete" as a CNF hitting set over the
   contradictory SCC supports, solve with the resolver, and verify via RUP.
3. **E-CPU certification:** The optimal $|B^*|$, the backdoor set itself, the
   fragment type (2-SAT/Horn), and the RUP optimality proof are all verified
   inside the hypervisor.

**Verified results:**
- 2-SAT backdoor with SCC-detected UNSAT + RUP certificate
- Horn backdoor (all-negative polarity)
- Trivially tractable instance ($|B^*| = 0$)
- E-CPU hypervisor rejects forged witnesses, forged RUP proofs, and
  unauthorized process IDs

### 2.5 Symmetry Orbit Analysis (1-WL Moore Color Refinement)

**Problem:** Detect and certify symmetry orbits in the variable-clause
incidence graph of a CNF formula — variables in the same orbit can be
exchanged without changing satisfiability.

**Equation (1-WL stable coloring):**

$$c^{(t+1)}(v) = \text{HASH}\!\left(c^{(t)}(v),\; \{\!\{c^{(t)}(u) : u \in N(v)\}\!\}\right)$$

iterated until $c^{(t+1)} = c^{(t)}$.  The resulting color classes partition
vertices into orbits.  For each pair $(v_i, v_j)$ in the same orbit, we verify
the swap involution:

$$\sigma_{ij}: F \to F, \quad x_i \leftrightarrow x_j$$

preserves the clause multiset: $\sigma_{ij}(F) = F$ (checked by sorted clause
comparison).

**Verified result:** 10-variable formula with 3 non-trivial orbits (sizes 2, 3,
and 2), all swap involutions independently verified.  Orbit structure reduces
the effective search space by a factor of $\prod_i |O_i|!$ — from $2^{10}$ to
$2^{10} / (2! \cdot 3! \cdot 2!) = 1024/24 \approx 43$ equivalence classes.

---

## 3. The Multi-Route Resolver: Stage Architecture

`resolve_pnp.js` implements a 7+2 stage cascade where each stage exploits a
different mathematical quotient.  Crucially, **no stage claims universality** —
each identifies a specific structural fragment and solves it, or passes to the
next:

```
Stage 1A ─── GF(2) Parity ──────────────── O(n³)
Stage 1B ─── Partial XOR + Mixed CNF ───── O(n³) on XOR core + poly on mixed residual
Stage 1C ─── Parity-Basis Quotient ──────── O(2⁸ · n) local stabilizers
Stage 2A ─── Consensus-Horn ─────────────── O(|F|) via 2-SAT SCC
Stage 2B ─── Signed Hall ───────────────── O(n · m) bipartite matching
Stage 3A ─── Diversified ProbSAT ────────── O(restarts · n) probabilistic
Stage 3B ─── Survey Propagation ─────────── O(iterations · |edges|) message-passing
Stage 4A ─── 1-UIP CDCL + EVSIDS ────────── Exponential worst-case, poly on structured
Stage 4B ─── Lookahead + Horn-SCC Leaf ──── Exponential worst-case, tight on near-Horn
Stage 5  ─── Multi-Center PB Obstruction ── Certification of UNKNOWN regions
```

### Key Innovation: Stage 4A — 1-UIP CDCL with Conflict-DAG RUP Extraction

The CDCL engine (~400 lines) implements:

- **EVSIDS** (Exponential Variable State Independent Decaying Sum) with
  multiplicative bumps on conflict participation
- **LBD-based clause management** (Literal Block Distance = number of distinct
  decision levels in a learned clause)
- **Luby restart sequence** with geometric inner scaling
- **1-UIP learning** with recursive minimization of learned clauses
- **Conflict-DAG RUP extraction**: every learned clause records its antecedent
  chain, enabling extraction of a complete RUP (Reverse Unit Propagation) proof

### Key Innovation: Stage 4B — Lookahead with Dynamic Horn-SCC Leaf Oracle

When unassigned variables drop below a threshold (48), the search invokes
`SG-036`'s renamable-Horn SCC test on the active residual.  If the residual is
renamable-Horn, the entire subtree resolves in $O(|F|_A|)$ — no branching
needed.  This converts exponential-worst-case lookahead into a hybrid:

$$T_{\text{lookahead+Horn}} = O\!\left(2^{|B^*|} \cdot \text{poly}(|F|)\right)$$

where $|B^*|$ is the minimum set of variables whose deletion makes $F$
renamable-Horn — exactly the deletion backdoor from §2.4.

---

## 4. Verified Benchmark Results

### 4.1 SG-035 Dense Near-Threshold 3-CNF Targets

| Target | $n$ | $m$ | $\alpha$ | Status | Route | Proof Size | Verifier |
|--------|-----|-----|----------|--------|-------|------------|----------|
| `192/0` | 192 | 817 | 4.26 | **UNSAT** | lookahead-horn-rup | 3,938 RUP rows | `watched_refutation.js` ✓ |
| `192/1` | 192 | 817 | 4.26 | **UNSAT** | lookahead-horn-rup | 5,139 RUP rows | `watched_refutation.js` ✓ |
| `384/0` | 384 | 1635 | 4.26 | UNKNOWN | exhausted-bounds | — | Multi-center PB: $d_H \ge 13$ |
| `384/1` | 384 | 1635 | 4.26 | UNKNOWN | exhausted-bounds | — | Multi-center PB: $d_H \ge 13$ |

The 192-variable instances were previously open (`SG-034` returned `UNKNOWN`).
The resolver certifies them as UNSAT with independently verified RUP proofs.

The 384-variable instances remain honestly `UNKNOWN` — no false claims.  The
multi-center pseudo-Boolean bounds establish that any satisfying assignment must
differ from the two best-known low-energy points by at least Hamming distance 13
in every direction, but the PB cancellation margins ($-669$, $-621$) show the
balls are too sparse to cover the full space.

### 4.2 Structural Fragment Benchmarks

| Instance | $n$ | $m$ | Status | Route | Time |
|----------|-----|-----|--------|-------|------|
| `xor-unsat-4` | 4 | 10 | UNSAT | gf2-parity | 1 ms |
| `hybrid-tseitin58-nonlinear250-n120` | 120 | 476 | UNSAT | partial-xor | 50 ms |
| `concealed-horn-k128-n257` | 257 | 513 | UNSAT | mixed-cnf | 27 ms |
| `php-16-15-scrambled-n493` | 493 | 2414 | UNSAT | signed-hall | 151 ms |
| Projection-residuals corpus (12 CNFs) | 24–96 | varies | 10 SAT, 2 UNSAT | mixed routes | 11–288 ms |

### 4.3 Cross-System E-CPU Bridge Tests (10/10 passed)

| Test | What It Verifies |
|------|------------------|
| `test_scaled_sufficiency_matches_ecpu_native_plan_ready` | Hypervisor accepts scaled SAT witness |
| `test_scaled_sufficiency_matches_ecpu_native_weighted_optimum` | Binary-search optimality with RUP |
| `test_scaled_sufficiency_refuse_and_missing_public` | `SufficiencyRefused` at $K > 12$; missing public rejected |
| `test_scaled_sufficiency_breaks_k12_cap_with_rup_optimality` | $n = 24$ exceeds cap; RUP certifies optimal |
| `test_inverse_observer_word_synthesis_and_nontrivial_unreachability` | Control words + RUP unreachability |
| `test_sg013_trajectory_count_matches_bruteforce_and_scales_to_2_128` | CRT matrix jump at $T = 2^{128}$ |
| `test_ecpu_hypervisor_rejects_forged_witness_forged_rup_and_unauthorized_pid` | Anti-forgery guard |
| `test_backdoor_quotient_2sat_scc_unsat_and_sat_with_ecpu_certification` | Backdoor + Tarjan SCC |
| `test_backdoor_quotient_horn_and_trivial_zero_backdoor` | Horn fragment + $|B^*| = 0$ |
| `test_1wl_quotient_shape_and_verified_swap_involutions` | 1-WL orbits + swap verification |

---

## 5. What The Codebase Reveals About P vs NP

### 5.1 The Complexity Conservation Law

Across 36 `SG` studies and 25 `DGN` studies, the codebase empirically
demonstrates a **complexity conservation principle**: changing the
representation (Virtual Ground) transforms *which* structural invariant governs
the exponential barrier, without dissolving it on coupled instances.

The barrier migrates between:

| Representation | Barrier Invariant |
|----------------|-------------------|
| Resolution | Width / space |
| ROBDD | Induced cutwidth → $2^{\text{cutwidth}}$ nodes |
| Separator tables | $2^k$ distinct residual functions |
| GF(2) stabilizers | Stabilizer dimension $\dim(H) = 0$ on generic 3-clauses |
| Flip-ball covering | $\ge 2^{n - O(\log^2 n)}$ centers needed |
| Deletion backdoors | $|B^*| \ge 27$–$48$ on dense residuals |
| Consensus contraction | 0 contractions on dense 3-CNF |

### 5.2 The Meta-Complexity Trap

Forming a *new* representation $(q, g, s, \pi)$ from an obstruction certificate
is itself a computational problem (Atlas C03).  If discovering the quotient
requires solving a 2-copy SAT miter (`SG-028`), meta-SAT (`SPN-010`), or
exponential local table scans (`DGN-025` at $2^8$ per group), the hardness
migrates from the *evaluator* $g$ to the *compiler* $q$:

$$T_{\text{total}} \ge T_{\text{discover}}(q) \ge T_{\text{decide}}(f) \quad \text{(in the worst case)}$$

This is not a proof of P ≠ NP — it is an empirical observation that every
polynomial-time quotient discovery procedure tested in this codebase fails on
dense near-threshold 3-CNF.

### 5.3 Where The Opening Might Be

The bridge work identified three structural observations that, while not
constituting a proof, suggest directions worth exploring:

1. **Backdoor sparsity ↔ tractability:** The parameterized equation
   $T = 2^{|B^*|} \cdot \text{poly}(|F|)$ means that if $|B^*|$ could be
   bounded by $O(\log n)$ for some formula family, that family would be in P.
   The question becomes: *are there natural NP-complete families with
   $|B^*| = O(\log n)$?*

2. **Symmetry orbit compression:** The 1-WL refinement reduces effective
   search space by $\prod |O_i|!$.  For highly symmetric formulas (e.g.,
   pigeonhole), this reduction is exponential.  The open question: *can
   higher-dimensional WL ($k$-WL) or algebraic symmetry detection achieve
   super-polynomial compression on broader families?*

3. **Multi-center PB composition:** The pseudo-Boolean cuts from `SG-035`
   are individually weak (each center's ball covers $O(n^r / r!)$ assignments),
   but their *algebraic composition* via Atlas A16 cancellation is untested at
   scale.  With enough structurally diverse centers, the negative margin
   ($-669$, $-621$ on 384-var) might become positive — this is the **cutting
   plane proof system** route, which is strictly stronger than resolution.

---

## 6. E-CPU Integration Architecture

The bridge operates through E-CPU-main's capability system without modifying
any E-CPU source files:

```
┌─────────────────────────────────────────────────────┐
│  P-NP-main (Untrusted Synthesizer)                  │
│  ┌──────────────┐  ┌────────────┐  ┌──────────────┐ │
│  │resolve_pnp.js│  │ SG-013     │  │ SG-035/036   │ │
│  │  SAT/UNSAT   │  │ transition │  │ obstruction  │ │
│  │  + RUP proof │  │ matrix     │  │ atlas        │ │
│  └──────┬───────┘  └─────┬──────┘  └──────┬───────┘ │
│         │                │                │          │
│         ▼                ▼                ▼          │
│  ┌──────────────────────────────────────────────────┐│
│  │        ecpu_pnp_assist.py (Bridge Layer)         ││
│  │  ScaledFiniteState · CnfBuilder · VerifierFabric ││
│  └──────────────────────┬───────────────────────────┘│
└─────────────────────────┼────────────────────────────┘
                          │ subprocess / import
                          ▼
┌─────────────────────────────────────────────────────┐
│  E-CPU-main (Read-Only Verification Oracle)         │
│  ┌────────────┐  ┌──────────────┐  ┌──────────────┐ │
│  │ HeadlessOS  │  │VirtualLayer  │  │ Hypervisor   │ │
│  │             │  │  Runtime     │  │  Policy      │ │
│  │ Capability  │  │  Pure-eval   │  │  Anti-forge  │ │
│  │ gating      │  │  operators   │  │  PID audit   │ │
│  └─────────────┘  └──────────────┘  └──────────────┘ │
└─────────────────────────────────────────────────────┘
```

**Key classes:**

- `VerifierFabric` — manages monotonic step counters to avoid hypervisor
  retransmission collisions; provides `next_step()` for unique execution IDs
- `ScaledFiniteState` — wraps `FiniteState` with 3-CNF compilation, breaking
  the $K \le 12$ cap while maintaining the same verification interface
- `CnfBuilder` — constructs arbitrary CNF formulas with weighted pseudo-Boolean
  constraints via binary-adder auxiliary variables

---

## 7. Files in This Repository

| File | Lines | Purpose |
|------|-------|---------|
| [`resolve_pnp.js`](resolve_pnp.js) | ~1,465 | Multi-route SAT/UNSAT resolver with 7 stages + RUP proof production |
| [`ecpu_pnp_assist.py`](ecpu_pnp_assist.py) | ~1,290 | 5-capability bridge between P-NP-main and E-CPU-main |
| [`test_ecpu_pnp_assist.py`](test_ecpu_pnp_assist.py) | ~384 | 10-test suite verifying all bridge capabilities |
| [`RESOLVE_LOGIC.md`](RESOLVE_LOGIC.md) | 68 | Mathematical derivations behind the 5-stage resolver |
| [`PERSPECTIVE.md`](PERSPECTIVE.md) | 150 | Independent architectural audit of the full codebase |
| [`CROSS_SYSTEM_INSIGHTS.md`](CROSS_SYSTEM_INSIGHTS.md) | (this file) | Cross-system bridge equations, results, and open questions |

---

## 8. Open Frontiers

1. **384-variable targets:** Require either (a) CDCL with proof compression
   fitting within the 20M-tick verifier cap, (b) cutting-plane proofs from
   multi-center PB composition, or (c) a new structural quotient not yet
   discovered.

2. **Backdoor bound tightening:** Current lower bounds ($|B^*| \ge 27$–$48$)
   come from `SG-036`'s variable-disjoint contradictory SCC supports.  Can
   spectral methods or algebraic invariants sharpen these?

3. **Higher-order WL refinement:** 1-WL misses many automorphisms.  $k$-WL for
   $k \ge 2$ captures more symmetry but costs $O(n^k)$ — the tradeoff between
   compression gain and detection cost is unexplored for SAT.

4. **Survey Propagation × CDCL hybrid:** SP identifies frozen backbone
   variables in the clustered phase ($\alpha \approx 4.26$).  Using SP-frozen
   assignments as *unit assumptions* for CDCL could dramatically reduce the
   search space — but SP convergence at the SAT/UNSAT threshold is fragile.

5. **Proof-carrying matrix exponentiation:** The SG-013 modular matrix jump
   computes $A^T \bmod m$ in $O(|Q|^3 \log T)$, but doesn't yet produce a
   *proof* that the count is correct.  A trace of squaring steps could serve as
   a verifiable certificate.

---

*Generated from cross-system analysis of P-NP-main (36 SG + 25 DGN studies,
123 Python tests, 100 campaign checks) and E-CPU-main (31 upstream tests,
4 HeadlessOS capabilities, Hypervisor anti-forgery verification).*
