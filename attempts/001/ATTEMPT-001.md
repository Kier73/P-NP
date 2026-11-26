# ATTEMPT-001 — Intention-formed polynomial witness construction

Date: 2026-11-26. Private research. Baseline main: 541bd8018cb4483e3512e7648e3db4f807262aab.
Research window: November 1–26, 2026. Historical source manifest: [VLD-CP-001](../../checkpoints/VLD-CP-001-2026-11-24.md). This attempt extends that representative audit with current repository READMEs, P-NP PR inventory and actual execution of 13 pinned native modules; it is not an exhaustive audit of every commit since November 1. No private research transferred to public repositories.

## 1. Formal intention

Let F be explicitly encoded 3-CNF, with used variables compactly relabelled; L=1+n+sum_C(1+|C|), polynomially related to encoded length N. Seek a fixed deterministic uniform machine A and constants C,k independent of F with
```
forall F,w: F(w)=1 => F(A(F))=1
forall F: T_A(F) <= C N^k.
```
A returns n bits on all inputs. SAT is decided by checking those bits, so this implies P=NP. Conversely polynomial SAT decision plus n prefix restrictions constructs a witness, returning arbitrary bits for unsatisfiable F. This equivalence does not require exact counting, canonical solution-space enumeration, or polynomial UNSAT proof size in a prescribed proof system.

Use fixed deterministic lanes, no input-specific advice, and source-check every positive output. On exhaustion return 0^n in the *total witness candidate*, but UNKNOWN in the diagnostic solver. An invalid output on an independently known satisfiable instance falsifies the candidate; a refusal on an unknown instance does not. To define a total bit-polynomial version, implement the new projection lane by the explicit polynomial algorithm below; run each of the five fixed native programs and their verification under a deterministic Turing simulation clock of L^12 steps per lane (truncate, not resume without charge). Include encoding, copying, memory, arithmetic, matching, verification and source checks in the clock. Any fixed reasonable interpreter and deterministic finite program implementations suffice to define this bounded candidate. The JS prototype uses operation meters and finite implementation bounds, not that bit-clock; a bit-exact interpreter and general-size implementations are outstanding. The clock alone proves termination, never coverage. The native finite ceilings are part of this frozen prototype, not asymptotic barriers.

## 2. Synthesis manifest

| Source | Mathematical operation adopted | Scope in Attempt 1 |
|---|---|---|
| VLD / TRACE-002 | observer equivalence; rank-aware inquiry; recurrence composition | exact coordinate identity and charged formation |
| E-CPU ITR-003 / DAG | selected dependency cone, reusable proof prefixes and independent receipts | route orchestration, not physical acceleration |
| VGI | source-relative admissibility, three-valued observation | no inference from refusal |
| IFS TDL-001–006 / CIG | rank deficit, constructive section and qualified refinement | choose additional observations only when sufficient |
| VL-I PFI-001 | problem-formed interpreter; z=Bx when row closure holds | affine representation lane design |
| VL-64 / VL-K | bounded operator realization and exact heterogeneous alternatives | deterministic resource contract, composition of realizers |
| NCR-015–023 | source-bound algebraic identities, cofactor rules, coalescent proof DAG | future shared vocabulary; no free training corpus |
| SG-001–010 | spectral/rank/Pauli/cut restrictions | obstruction discipline, not a reduction of SAT |
| SG-011–025 | Hall, affine, exact separator/weighted contraction, implication, proof DAG | native portfolio and canonical/factored routes |
| SG-026–030 | solution geometry, nonlinear functional sections, paired-source queries and memory | witness recovery rather than explicit global cube enumeration |
| SG-031–036 | universal witness miter, factored/canonical fibers, potential, language obstruction | actual integrated native lanes |
| SG-037–041 PR series | certified alternative-language and affine hot-start routes | reviewed PR descriptions; not imported into this pinned prototype |
| DGN-001–025 | constant-fiber pushforward, nonlinear factors, symbolic preimages, quotient frontiers | mathematical witness projection; counting not required |
| TSP-001–007 | source-priced future selectors and exact repair | inspiration for source-derived guard classes; no SAT proof |
| SGL-001–007 | proof program transfer, original witnesses, overlap quotient and revision deltas | candidate composition/refinement architecture, not direct module execution |
| MMG/PACK | algebraic resource accounting and representation-specific lower bounds | no inference from tensor rank to P vs NP |

Cross-repository sources: [VLD](https://github.com/Kier73/Virtual-Layer-Dynamics), [E-CPU](https://github.com/Kier73/E-CPU), [VGI](https://github.com/Kier73/Virtual-Ground-Interpreter), [IFS](https://github.com/Kier73/In-Formation-Space), [VL-I](https://github.com/Kier73/VL-I), [VL-64](https://github.com/Kier73/VL-64), [VL-K](https://github.com/Kier73/VL-K), [NCR](https://github.com/Kier73/Navigable-Compute), [VP](https://github.com/Kier73/E-CPU-Virtual-Processor). Private sources: [SG-031](../../approaches/adaptive-interpreter/papers/SG-031.md), [SG-036](../../approaches/adaptive-interpreter/papers/SG-036.md), [SG-041 PR](https://github.com/Kier73/P-NP/pull/31), [SGL-007](../../approaches/self-improving-ground-lifecycle/SGL-007.md), [research index](../../RESEARCH_INDEX.md).

## 3. Exact constructive projection lemma

Write the current formula as
F(x,Y)=R(Y) AND product_i(x OR A_i(Y)) AND product_j(not x OR B_j(Y)).
Then
G(Y)=exists x F(x,Y)=R(Y) AND product_{i,j}(A_i(Y) OR B_j(Y)).
If G(y)=1 choose x=1 iff some A_i(y)=0; otherwise x=0. If both a positive and a negative clause demanded opposite values, one resolvent would be false, contradicting G(y). This proves both directions and the constructive section. Tautologies and duplicate clauses may be removed exactly. Empty clauses certify contradiction. Repeated projection composes sections in reverse order; no enumeration of all original models is required.

The new projection implementation retains at most L distinct clauses in every committed intermediate. For each stage inspect every remaining pivot, compute all non-tautological distinct resolvents plus untouched clauses, abort that trial when the cap is exceeded, and choose the admissible pivot minimizing retained clause count, breaking ties by variable index. No admissible pivot => UNKNOWN, never UNSAT. At most n stages, n trials/stage, L^2 pairs/trial, at most O(L) literals/clause. Straight deterministic array implementations (including naive duplicate searches and bit representations) are polynomial in N; even a deliberately loose O(L^12) bit upper bound suffices. The replay checker independently reconstructs full projections from pivot indices for negative outputs; positive outputs are checked directly on original clauses. The algorithm is sound on every resolved input. No proof of universal termination with a witness under the cap follows.

## 4. Candidate A1: heterogeneous constructive closure

Ordered routes: bounded exact clause projection; SG-031 factored Boolean circuit; SG-032 canonical residual-function fiber; SG-036 obstruction-directed formation; SG-034 residual potential/watched proof; SG-033 Hall/conflict portfolio. Each lane uses source-relative admission; verified UNSAT may terminate diagnostics, SAT requires original witness, other outcomes advance. Native execution uses per-route diagnostic caps min(16 L^2, 3M, native cap), plus separately charged independent replay for accepted negative results. The fixed number of lanes keeps a correctly implemented bit-clock polynomial. No unbounded parallelism or amortization across unrelated sources.

General intended Ground interface: (source constraint, residual representation, exact observation map, constructive reverse section, proof dependencies, acquisition/realization/replay cost). For an existential step, either produce a checked equivalent projected residual and section, or an original source witness, or a checked contradiction. Composition is existential projection with reverse section composition. Boolean OR/AND suffice; exact counts and multiplicities are optional. A shared proof DAG can reduce repeated work but all new nodes and proof qualification are charged.

## 5. Attempted completeness proof and the point of failure

Try induction on eliminated variables: every source is initially a conjunction of O(N) bounded clauses. If every intermediate admits a polynomial-size constructive representation in the available languages, AND/OR and existential abstraction ought to yield the next representation without expanding raw histories. Since one variable is eliminated per successful step, a uniform polynomial-time compiler for these transitions would complete the witness construction after at most n steps.

The local exactness part is proved in section 3. The induction step is not: arbitrary overlap of scopes can create a large family of distinct residual functions, while an existentially quantified compact circuit need not have a cheap evaluation or a cheap constructive section. A small representation of F itself is not a cheap representation of exists X F. No bound on the number of new semantic features, intermediate DAG size, or time to discover translations follows from bounded source clause arity.

Concrete obstruction to an explicit future-equivalence-class bound: F_k(x,y)=AND_{i=1}^k(x_i OR y_i). Every assignment a to x induces the distinct residual AND_{i:a_i=0} y_i. Distinct subsets are separated by setting one distinguishing y_i=0 and all other y_j=1. Thus 2^k distinct residual functions occur despite an O(k)-clause factored source. A pure-variable projection eliminates these directly. This refutes universal polynomial *explicit class enumeration*, not factored symbolic closure or P=NP. Merely replacing class enumeration with an unevaluated quantified expression does not resolve the obstruction.

Proposed precise next lemma (not established): for a fixed finite set of source-certified constructive rewrite operators R (affine extraction, functional substitution, factor separation, shared cofactor, canonical quotient, proof-derived clause/guard transfer), there is a uniform deterministic selector S and constants c,d such that every satisfiable residual reached from a 3-CNF has an original witness or a certified existential-elimination path within c N^d total bit operations, including failed operator acquisition and reverse sections. To make this non-circular, specify R and S independently of SAT, prove the local operator laws, and prove a source-derived amortized potential that pays for new interfaces without querying the extendibility predicate as an oracle. Refute any fixed S by a satisfiable miter as in SG-031. The candidate above is one concrete fixed policy, not a proof of this lemma.

## 6. Executed evidence

- [projection.js](projection.js) and [projection-evidence.json](projection-evidence.json): executed exact function bodies in JS; 482 small inputs compared with exhaustive truth oracle (208 SAT, 274 UNSAT, zero refusal); 273 invalid-pivot negative tamper controls; five F_k controls through k=128, peak k clauses and zero resolution pairs. All 24 deterministic dense n=36,m=155 sources refused projection.
- [candidate.js](candidate.js), [candidate-evidence.json](candidate-evidence.json), [native-stress-evidence.json](native-stress-evidence.json): actual 13 native modules fetched at baseline SHA and loaded through a local JS module shim. First eight dense refusals all resolved by canonical residual fiber after factored refusal; five SAT, three independently replayed UNSAT. Remaining 16 not run through the composite.
- [planted-stress-evidence.json](planted-stress-evidence.json): fresh satisfiable sources n=64,128,256,384 with known original witnesses and m=floor(4.3n). First two resolved by SG-036's pilot; 256 resolved by SG-034 after language exclusion. 384 refused all six routes. A wrapper bug initially confused the SG-036 consensus contract function with a numeric budget; corrected and all four rerun. The 384 failure persists, and zero assignment is invalid. Original source and planted witness retained. This is a counterexample to the frozen prototype's witness coverage, not to a hypothetical scalable operator family.
- Reproduction: node attempts/001/projection.js; node attempts/001/candidate.js; for other retained sources import candidate.run and pass each source in the evidence JSON. Tests executed via JS module shim, not Node CI; no full repository suite or Lean kernel run. Native counters are heterogeneous diagnostic units, not measured bit operations, and their sum is not a complexity proof.

## 7. Formal outcome

Soundness of the new exact projection and the witness-to-decision implication: established by the displayed mathematical arguments. Universal witness coverage: falsified for the frozen executable A1. Uniform polynomial completeness for a future constructive closure compiler: open. This is a failed proof attempt with a specific failed induction step and a retained satisfiable counterexample.

ATTEMPT-002 target: do not raise the cap first. Inspect the 384-variable source; derive source-qualified affine/nonlinear coordinate maps and proof-derived overlapping factor interfaces (SG-039–041, DGN-025, SGL-004–007, NCR-023); test whether local projected *sections* can be composed without forming global residual-function classes. Charge discovery and all unsuccessful routes. Freeze a new policy, then use the SG-031 witness miter and retained adversarial controls before testing new held-out planted formulas.
