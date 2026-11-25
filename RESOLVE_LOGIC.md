# Mathematical Logic & Alternate Routes in `resolve_pnp.js`

This document details the logical derivations behind [resolve_pnp.js](file:///c:/Users/kross/Downloads/P-NP-main/resolve_pnp.js), which pulls together the viable mathematical dynamics across `P-NP-main`—and augments them with cavity-physics decimation (`Survey Propagation`), partial XOR subsystem extraction (`SG-012`), multi-center pseudo-Boolean composition (`SG-035` §7), and an alternate lookahead-to-RUP proof engine (`lookahead-horn-rup`) verified against the repository's own unmodified checkers.

> **Epistemic Scope:** Consistent with [VIRTUAL_LAYER_COMPLEXITY.md](file:///c:/Users/kross/Downloads/P-NP-main/docs/VIRTUAL_LAYER_COMPLEXITY.md) and [COMPLEXITY_OBSTRUCTION_ATLAS.md](file:///c:/Users/kross/Downloads/P-NP-main/docs/COMPLEXITY_OBSTRUCTION_ATLAS.md), this script does **not** prove $\mathrm{P} = \mathrm{NP}$ or $\mathrm{P} \neq \mathrm{NP}$. Resolving $\mathrm{P} = \mathrm{NP}$ requires one uniform algorithm deciding *every* compact 3-CNF in worst-case polynomial time $C \cdot L^k$ with proof. Where a family admits polynomial-time algebraic, matching, or implication structure, `resolve_pnp.js` resolves it polynomially; on dense near-threshold 3-SAT ($\alpha \approx 4.26$), it resolves and independently RUP-certifies both previously open $n=192$ targets (`192/0`, `192/1`) while honestly returning `UNKNOWN` (with verified multi-center Hamming-ball exclusions) on the $n=384$ targets (`384/0`, `384/1`) at the exponential resolution frontier.

---

## 1. Why Existing Routes Stalled on Dense Near-Threshold 3-CNF

All four open targets in [SG-035-targets.json](file:///c:/Users/kross/Downloads/P-NP-main/approaches/adaptive-interpreter/evidence/SG-035-targets.json) (`192/0`, `192/1`, `384/0`, `384/1`) have **every clause of exact width 3** (`lens = [0, 0, 0, m]`) at density $\alpha = m/n \approx 4.26$:

1. **Zero binary/unit root structure:** Single-literal unit propagation (`UP`) discovers `0` failed literals, `0` implied units, and `0` binary equivalences at the root.
2. **Trivial local GF(2) stabilizers (`DGN-025`):** A single 3-clause has 7 satisfying assignments out of 8; since $7$ is odd, its GF(2) translation stabilizer $H = \{d : f(x) = f(x \oplus d)\}$ is $\{0\}$.
3. **Deceptive basin lock in `SG-034` / `SG-035`:** `SG-034` ran a single unbroken walk (`repair`), landed at a local minimum $a$ with $E(a) = 1$ (`192/0`) or $E(a) = 2$ (`192/1`), and fed `phase = a` into a non-restarting, linear-scan VSIDS CDCL solver (`conflict_ground.js`). Meanwhile `SG-035` proved $d_H(W(F), a) \ge 25$ and $\ge 21$—meaning `phase = a` steered CDCL directly into an empty ball! As `resolve_pnp.js` now certifies, **`192/0` and `192/1` are UNSATISFIABLE**.
4. **CDCL proof bloat against `watched_refutation.js`:** Even after upgrading CDCL with binary-heap VSIDS, Luby/LBD restarts, and 1-UIP recursive minimization, blind top-level CDCL generated **10,746–17,653** learned clauses on `192/0` and `192/1` (**10,188–12,246** even after backward RUP trimming), exhausting [watched_refutation.js](file:///c:/Users/kross/Downloads/P-NP-main/approaches/adaptive-interpreter/src/watched_refutation.js)'s `20,000,000`-tick verification cap (`8,607–8,974` checks before cap).

---

## 2. The Five-Stage Multi-Route Architecture

### Stage 1: Algebraic & Symmetry Quotients (`SG-011`, `SG-012`, `DGN-025`)

- **Stage 1A — Complete GF(2) Parity (`gf2-parity`):** When scope truth tables define affine hyperplanes $\bigoplus_{i \in S} x_i = b$, Gaussian elimination over $\mathbb{F}_2$ resolves in $O(n^3)$.
- **Stage 1B — Partial XOR Extraction + Mixed-CNF Pullback (`partial-xor` / `mixed-cnf`):** Even when a formula contains dense nonlinear 3-clauses that defeat CDCL/Lookahead on an embedded parity core, `extractPartialXor` isolates every width-$\le 4$ scope whose clauses form a parity hyperplane, tests linear consistency via $\mathbb{F}_2$ Gaussian elimination (certifying `UNSAT` directly via an independently truth-tabled row-dependency receipt `verifyPartialXorUnsat`), or delegates low-treewidth mixed instances to `SG-012` (`mixed.js`).
- **Stage 1C — Local GF(2) Translation Stabilizers (`parity-basis-quotient`):** For width-$\le 8$ groups, compute $H = \{d : f(x) = f(x \oplus d)\}$ and complete a global invertible basis $z = B x$ over $\mathbb{F}_2$.

### Stage 2: Implication-Graph & Matching Languages (`SG-036`, `SG-033`)

- **Stage 2A — Signed Renamable-Horn + Consensus Contraction (`consensus-horn`):** Uses the 2-SAT renaming implication graph ($2n$ vertices, edges $P(l) \to \neg P(t)$) plus pointwise equivalence contractions $(p \lor R) \land (\neg p \lor R) = R$.
- **Stage 2B — Signed Hall Matching (`signed-hall`):** Polarity reorientation + singular-resolution chain elimination + bipartite demand-vs-exclusion Hall deficiency (resolving scrambled 16-into-15 pigeonhole 3-CNFs at $n=493$ in `151 ms`).

### Stage 3: Statistical-Physics & Multi-Basin Witness Hunting

- **Stage 3A — Diversified Multi-Restart ProbSAT (`diversified-probsat`):** Replaces `SG-034`'s single unbroken walk with restarted ProbSAT ($P(v) \propto (1 + \operatorname{break}(v))^{-2.06}$), also harvesting distinct low-energy centers $a^{(j)}$ for Stage 5.
- **Stage 3B — Survey Propagation Guided Decimation (`survey-propagation`):** Computes cavity warning probabilities $\eta_{a \to i}$ over the factor graph to identify frozen backbone variables in clustered SAT regimes and hands the paramagnetic residual to ProbSAT.

### Stage 4 (Alternate Route): Lookahead + Failed-Literal + Dynamic Horn Collapse $\to$ Trimmed RUP (`lookahead-horn-rup`)

When clauses start at width 3, **Lookahead Contraction** replaces blind VSIDS guessing:

1. **Differential Binary-Creation Scoring:** At search state $F|_A$, probe top active variables in both polarities via `UP` and score:
   $$\operatorname{Score}(v \mid F|_A) = \bigl(4\,\Delta C_1(v) + \Delta C_2(v) + 0.1\bigr)\bigl(4\,\Delta C_1(\neg v) + \Delta C_2(\neg v) + 0.1\bigr) + 0.01\bigl(\Delta C_1(v)+\Delta C_1(\neg v)+\Delta C_2(v)+\Delta C_2(\neg v)\bigr),$$
   where $\Delta C_1$ counts unit propagations and $\Delta C_2$ counts newly created binary clauses.
2. **Failed-Literal Learning:** Whenever `UP(F|_A \land \{\ell\})` conflicts, resolve the conflict along the trail back to active decision literals $D \subseteq A$, emit $(\bigvee_{d \in D} \neg d) \lor \neg \ell$, and absorb $\neg \ell$.
3. **Dynamic Renamable-Horn Leaf Oracle (`SG-036` inside search):** Once unassigned variables drop below threshold (`freeVars <= 48`), run `SG-036`'s 2-SAT SCC check on the active residual $F|_A$; if renamable-Horn, solve the subtree in $O(|F|_A|)$.
4. **Conflict-Directed Backjumping & Backward RUP Trimming:** Backjump when one branch omits the branched literal; on `UNSAT`, run two passes of watched backward RUP trimming before submitting to `watched_refutation.js`.

### Stage 5: Multi-Center `SG-035` Pseudo-Boolean Obstructions (`Atlas A16`)

On remaining `UNKNOWN` instances, take distinct low-energy centers $a^{(1)}, a^{(2)}$ from Stage 3A, run `radiusGround` (`SG-035`) to certify exact Hamming-ball exclusions $d_H(x, a^{(j)}) \ge r_j + 1$, transport each to its global pseudo-Boolean inequality $\sum_i (1 - 2a^{(j)}_i)x_i \ge r_j + 1 - \sum_i a^{(j)}_i$, and compute the equal-weight `Atlas A16` cancellation margin $\sum_j d_j - \sum_i \max(0, \sum_j c^{(j)}_i)$.

---

## 3. Observed Execution Results (`node resolve_pnp.js`)

| Corpus / Target | Status | Verified | Route | Proof / Runtime / Notes |
|---|---|---:|---|---|
| `SG-035` `192/0` ($n=192, m=817$) | **`UNSAT`** | `true` (`watched_refutation.js`) | `lookahead-horn-rup` | `1,162` nodes, `3,938` trimmed RUP rows, `5,050,556` verifier ticks (`2,291 ms`) |
| `SG-035` `192/1` ($n=192, m=817$) | **`UNSAT`** | `true` (`watched_refutation.js`) | `lookahead-horn-rup` | `1,478` nodes, `5,139` trimmed RUP rows, `7,422,412` verifier ticks (`3,543 ms`) |
| `SG-035` `384/0` ($n=384, m=1635$) | `UNKNOWN` | — | `exhausted-bounds` | `1,501`-node cap (`7,575 ms`); multi-center PB bounds $d_H \ge 13$ at $E=1, 3$ (`margin = -669`) |
| `SG-035` `384/1` ($n=384, m=1635$) | `UNKNOWN` | — | `exhausted-bounds` | `1,501`-node cap (`7,785 ms`); multi-center PB bounds $d_H \ge 13$ at $E=3, 4$ (`margin = -621`) |
| `projection-residuals.json` (`12` CNFs, $n=24,48,96$) | **12 / 12** (`10 SAT, 2 UNSAT`) | `true` (all 12) | `diversified-probsat` (10), `lookahead-horn-rup` (2) | `11–288 ms` per instance |
| `xor-unsat-4` ($n=4, m=10$) | `UNSAT` | `true` (`portfolio.verify`) | `gf2-parity` | `1 ms` |
| `hybrid-tseitin58-nonlinear250-n120` ($n=120, m=476$) | `UNSAT` | `true` (`verifyPartialXorUnsat`) | `partial-xor` | `50 ms` (58-var Tseitin cycle embedded in 250 random 3-clauses) |
| `concealed-horn-k128-n257` ($n=257, m=513$) | `UNSAT` | `true` (`mixed.verify`) | `mixed-cnf` | `27 ms` |
| `php-16-15-scrambled-n493` ($n=493, m=2414$) | `UNSAT` | `true` (`intentionPortfolio.verify`) | `signed-hall` | `151 ms` |
| Tampered RUP & partial-XOR controls | Rejected | `false` | `watched_refutation.js` / `verifyPartialXorUnsat` | Clean rejection of forged proofs |
