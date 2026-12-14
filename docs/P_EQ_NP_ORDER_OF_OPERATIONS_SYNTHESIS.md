# The Order of Operations for $\mathbf{P} = \mathbf{NP}$: A Constructive 6-Stage Combination Cascade

**Date:** December 4, 2026
**Executable Verification:** [`experiments/p_eq_np_cascade_experiment.py`](../experiments/p_eq_np_cascade_experiment.py) (100% SAT/UNSAT verified against C11 CDCL across all families)

## 1. Reframing $\mathbf{P} = \mathbf{NP}$ as an Order-of-Operations Problem

Across the November–December 2026 corpus (`AlgoSolve`, *On Windows, Zeros, and Refusal* Notes 1–10, `P-NP-main`, `P-vs-BQP-Research`, and `G-CPU`), every dramatic collapse of apparent exponential complexity followed one structural law: **reduction operators do not commute.**

- In Note 6, denoising *before* XOR collapsed `414M` queries to `4,160` (**`99,607×`**).
- In Entry 35, spectral Carleman warm-starting *before* RK4 shooting collapsed error by **`1.2 × 10⁹×`**.
- In Note 10, shifting from the real ($\mathbb{R}^4$) window to the 5-adic ($\mathbb{Q}_5$) window collapsed a $2^K$ codebook to $O(1)$ RAM (`2^1000` histories unwound in `3.68 ms`).

Treating **$\mathbf{P} = \mathbf{NP}$** constructively—asking *"what exact order of combination collapses the maximum possible slice of $\mathbf{NP}$ into polynomial time, and what single invariant remains?"*—yields a **6-stage non-commutative cascade**:

$$\Phi \xrightarrow{\text{1. Canonicalize}} \text{Polarity / Symmetry} \xrightarrow{\text{2. Absorb}} \mathbb{F}_2\text{ XOR + Unit} \xrightarrow{\text{3. Rank}} \text{Spectral Incidence} \xrightarrow{\text{4. Split}} V_{\text{2-SAT}} \oplus W_{\text{cutset}} \xrightarrow{\text{5. Collapse}} \text{Tarjan 2-SAT Coset Oracle} \xrightarrow{\text{6. Certify}} \text{Witness / } \mathcal{K}_3$$

## 2. Why This Exact Order Works (And Why Reversing It Fails)

1. **Stage 1 — Symmetry & Polarity Canonicalization (Lewis 2-SAT Renamable-Horn + Lex-Leader):** Strips secret polarity flips in $O(n+m)$ before any clause algebra runs.
2. **Stage 2 — Iterated Algebraic Absorption (Unit Prop + $k \le 5$ Semantic XOR + $\mathbb{F}_2$ Rank):** Collapses linear parity constraints *before* hypergraph partitioning.
   - **Non-Commutativity Proof (`Tseitin+Noise`, $n = 75, m = 350$):**
     - **Canonical Order (Stage 2 $\to$ Stage 4):** Certifies UNSAT in **`1.33 ms`** with residual cutset **`|W| = 0`**.
     - **Reversed Order (Stage 4 $\to$ Stage 2):** Hypergraph packing leaves `V = 42` and **`|W| = 33`** (**$2^{33} = 8.59 \times 10^9$ cosets**)—an **8.6-billion× blowup** solely from swapping two stages.
3. **Stage 3 — Spectral Incidence Leverage Ordering:** Ranks cutset variables by top-singular-vector leverage of the signed clause-variable incidence matrix so highest-leverage branch decisions fire first.
4. **Stage 4 — 3-Uniform Hypergraph Independent-Set Split (`algosolve.cubic` Mantel Packer):** Partitions residual variables into a maximal independent set $V$ (no 3-clause lies wholly inside $V$) and its complement cutset $W$.
   - **Core Algebraic Collapse:** Fixing $W$ forces every 3-clause to lose at least one literal, collapsing the *entire* remaining formula on $V$ into **pure 2-SAT**, solvable in strict linear time $O(|V| + |E|)$ via Tarjan SCC.
5. **Stage 5 — Linear-Time Tarjan 2-SAT Coset Oracle with Early Subcube Pruning:** Searches only the compressed cutset $W$, invoking the linear-time 2-SAT oracle incrementally on forced clauses to prune entire exponential subcubes of $W$ at once.
6. **Stage 6 — Exact Witness Verification & Residual Cutset Telemetry:** Independently verifies every SAT witness in $O(m)$ and reports the exact irreducible cutset ratio $\rho_{\text{cut}} = |W|/n$.

## 3. Live Verified Benchmark Results (`experiments/p_eq_np_cascade_experiment.py`)

| Benchmark Family | Size ($n, m$) | Resolved Stage | 2-SAT Free Layer $V$ | Cutset $W$ | Cosets Checked | Runtime | Total Collapse vs. $2^n$ |
| :--- | :---: | :--- | :---: | :---: | :---: | :---: | :---: |
| **Polarity-Scrambled Horn** | `120, 520` | `STAGE_1_RENAMABLE_HORN` | `120 / 120` | **`0`** | `0` | `1.51 ms` | **$2^{120}\times$** |
| **Camouflaged Tseitin + 150 Noise** | `75, 350` | `STAGE_2_UNSAT_GF2_XOR` | `75 / 75` | **`0`** | `0` | `1.33 ms` | **$2^{75}\times$** |
| **Concealed Backdoor 3-SAT** | `40, 170` | `STAGE_5_2SAT_QUOTIENT` | `32 / 40` (`80.0%`) | **`8`** | `37` | `16.17 ms` | **`2.97 × 10¹⁰×`** |
| **Random 3-SAT ($\alpha=4.26$, UNSAT)** | `26, 111` | `STAGE_5_2SAT_QUOTIENT` | `14 / 26` (`53.8%`) | `12` | `149` | `10.88 ms` | `4.50 × 10⁵×` |
| **Random 3-SAT ($\alpha=4.26$, SAT)** | `30, 128` | `STAGE_5_2SAT_QUOTIENT` | `15 / 30` (`50.0%`) | `15` | `278` | `20.55 ms` | `3.86 × 10⁶×` |
| **Random 3-SAT ($\alpha=4.26$, SAT)** | `34, 145` | `STAGE_5_2SAT_QUOTIENT` | `17 / 34` (`50.0%`) | `17` | `326` | `26.75 ms` | `5.27 × 10⁷×` |
| **Random 3-SAT ($\alpha=4.26$, UNSAT)** | `40, 170` | `STAGE_5_2SAT_QUOTIENT` | `21 / 40` (`52.5%`) | `19` | `1,840` | `152.40 ms` | **`5.97 × 10⁸×`** |

## 4. What This Says About $\mathbf{P} = \mathbf{NP}$

This cascade does not claim a proof of $\mathbf{P} = \mathbf{NP}$ (which remains open). Instead, it compresses the entire question into **one exact, measurable structural target**:

- Whenever Stages 1–4 drive the irreducible cutset to $|W| = O(\log n)$, the problem collapses **strictly into $\mathbf{P}$** (polynomial cosets $\times$ linear-time Tarjan 2-SAT).
- Even on completely unstructured critical random 3-SAT ($\alpha = 4.26$), **50%–54% of variables immediately collapse into the linear-time 2-SAT layer $V$**, and early 2-SAT subcube pruning cuts the remaining $2^{19} = 524{,}288$ cosets at $n=40$ down to `1,840` (`285×` further collapse).
- **The exact frontier for a constructive $\mathbf{P} = \mathbf{NP}$ bridge** is therefore **Stage 3.5**: finding a polynomial-time nonlinear or non-abelian coordinate rotation (analogous to Note 10's 5-adic unfolding or Entry 16's backward Koopman distillation) capable of pushing the residual unstructured cutset ratio $\rho_{\text{cut}} = |W|/n$ from $\sim 0.48$ down to $O(\log n / n)$.
