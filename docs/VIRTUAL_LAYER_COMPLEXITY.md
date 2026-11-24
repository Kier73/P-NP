# The Virtual Layer approach to complexity classes

Research direction, 2026-11-24.

## Intention forms the computation

The problem is not initially a program or a physical machine. It is a description of a required observation. A Virtual Ground gives that description operational meaning; a Virtual Layer selects a representation and constructs qualified transformations; E-CPU binds those transformations to observer-hosts and communication paths. The goal is to make the requested observation realizable by the structure of the description, rather than requiring replay of an arbitrary conventional algorithm.

For an input x, describe a Ground G(x) = (S, T, O, I, E), with semantic states S, typed transformations T, observations O, target intention I, and evidence contracts E. These may be finite, symbolic, implicit or distributed. An observation-equivalence relation may collapse states only if every observation needed by the intention (and every eligible continuation) agrees. A finite deterministic system can use a stable Moore quotient; a linear binary system can use a row-space quotient. Neither operation presupposes that an arbitrary instance has a small quotient.

A route is a finite composition of qualified transformations with evidence for the resulting observation. Structural memory preserves proven relations, representation identities and reconstruction certificates, not uncharged solutions. The observer-host is any locus capable of realizing a qualified transformation. Hypervisor-style admission distinguishes semantic identity from executor identity and refuses an unsupported observation.

## Decision, witness and arithmetic Grounds

- **P:** a uniform deterministic algorithm decides a language in polynomial time in the bit length of its input. A Ground may compress execution, but a polynomial-time claim must cover construction, navigation and verification on all inputs, including negative instances.
- **NP:** for input x, a polynomially bounded witness w is accepted by a polynomial-time verifier V(x,w). The Ground represents the fiber W(x) = {w : V(x,w)=1}. The intention is to realize a verified member or establish that the fiber is empty. A certificate of membership and a procedure for discovering membership are different resources.
- **coNP:** complements of NP languages. A failed search or missing observation is not a certificate of emptiness. Use three outcomes: certified yes, certified no, unknown.
- **VP:** polynomially bounded variable count, degree and arithmetic circuit size over a specified field. Circuit size counts field constants, variable inputs, and binary additions and multiplications under the target definition. Nonuniform circuits may be chosen per input size.
- **VNP:** polynomially bounded Boolean witness summation of a VP polynomial family: f_n(X) = sum_{e in {0,1}^{r(n)}} g_n(X,e). This is an identity of formal polynomials, not simply evaluation on Boolean points. The witness-sum representation is not itself a polynomial-size circuit for f_n.
- **Border VP:** polynomially bounded approximate arithmetic circuit complexity, with coefficientwise formal degeneration as specified by the target theorem. Numerical agreement at a finite sample is not such a degeneration.

Classical P/NP, arithmetic VP/VNP, and distributed execution are different resource models. Separation in one does not automatically settle separation in another. The bridge must be a proved uniform simulation or size-bounded circuit compiler as appropriate.

## Resource-accounting contract

For bit computation, record input length, construction/preprocessing work, navigation work, verification work, memory, communication bits, number of processors, depth/elapsed time and randomness/error. Distinguish cold and warm observations. Charge instance-dependent data and advice; amortized cost must name the workload. Parallel depth is not sequential work. An arbitrary oracle or an unbounded precomputed lookup table is an additional resource.

For arithmetic computation, compile each transformation to the target field and circuit model, preserving polynomial identity. Count all gates in the compiled graph, including representation construction when dependent on the polynomial variables. Nonuniform constant choice is allowed within the stated field, but extraction of arbitrary encoded bits is not a free field operation. Track degree and approximation semantics. An arithmetic operation over large integers or field elements need not be unit-cost in the bit model.

For reusable structural memory record origin, scope, input dependence, construction cost, storage and verification. A leap is useful only when its derivation, navigation and realization are cheaper than the compared route under the same model.

## Concrete navigation examples

**Affine constraints.** For A w = b over GF(2), row reduction provides a particular solution plus a null-space basis, or an inconsistency certificate y with y^T A = 0 and y^T b = 1. It addresses an exponentially large fiber through polynomial-size coordinates. This is a genuine polynomial realization for XOR-SAT, not a solver for arbitrary CNF. General CNF can be arithmetized by products of clause indicators, but arbitrary polynomial constraints do not inherit affine elimination.

**Finite automata.** Given transition law delta and desired observations, refine the equivalence partition until projected outputs and all successor classes agree. A quotient is a new processor suited to that intention. Its construction cost and quotient cardinality are evidence, not assumptions. A succinctly represented exponential state system need not permit explicit polynomial-time refinement.

**Orbit navigation.** A linear transition T permits T^t by repeated squaring and direct application. This changes the evaluation route while preserving the result, without promising analogous closure for arbitrary nonlinear maps. Count matrix dimensions, exponent bit length, coefficient size and repeated use.

**Arithmetic witness sums.** For a generic matrix X, perm(X) = sum_sigma product_i X_{sigma(i),i}. The sum is a compact description, but a valid smaller VP realization requires a compiled arithmetic circuit producing the identical polynomial. In characteristic 2 the determinant equals the permanent; over odd characteristic the sign disappears only from the permanent. Over finite fields, distinct formal polynomials can induce identical evaluation functions. For instance X^q-X vanishes on every element of F_q but is a nonzero polynomial. Verification must preserve the intended formal object.

## Counterexample search as a Ground

Represent each external theorem as premises, conclusion, quantifiers, mathematical domain and cost model. A search state is a partial assignment to those objects, with retained constraints and evidence. Navigate by symmetry, invariant refinement and discriminating observations.

1. Source-pin the statement and recover the exact admissibility conditions.
2. Construct a candidate satisfying the premises while violating the conclusion. Check the premises independently before calling it a counterexample.
3. Separate true counterexamples from failures of proposed extensions, incomplete hypotheses, finite regression tests and comparisons across resource models.
4. Reduce equivalent candidates by a proved invariance; preserve witness reconstruction.
5. Retain exact counterexample certificates, exclusion certificates and reproducible experiments. Keep numerical search separate from exact verification.
6. When a theorem survives, use the observed obstruction to refine the Ground and choose the next experiment.

The current spectral experiment is an example: rank-class symmetry and the Walsh basis turn a quadratic collection of observer measurements into a transform plus exact class profiles. The result is a mathematically justified navigation of a finite space, not a general reduction of exponential complexity to polynomial time in matrix dimension.

## Relevant implementations

- [Virtual Ground Interpreter](https://github.com/Kier73/Virtual-Ground-Interpreter): typed states, three-valued observations and executable Ground semantics.
- [E-CPU INTENT-001](https://github.com/Kier73/E-CPU/blob/main/docs/INTENT_001_OBSERVER_FORMED_FABRIC.md): intention-formed finite processor and observation-preserving quotient.
- [VL-I PFI-001](https://github.com/Kier73/VL-I/blob/main/docs/PROBLEM_FORMED_INTERPRETER_PFI001.md): problem-formed binary-affine interpreter with verification.
- [VL-I TDL-002](https://github.com/Kier73/VL-I/blob/main/docs/MINIMAL_REFINEMENT_TDL002.md): minimum additional affine observer information.
- [VL-I TDL-003](https://github.com/Kier73/VL-I/blob/main/docs/COST_AWARE_REFINEMENT_TDL003.md): cost-aware acquisition of sufficient observations.

These are implementation reference points, not claims of a solution to P vs NP. This repository initially keeps the mathematical research independent of runtime dependencies; adapters can be admitted once their required contracts are established.

## To Do

Construct a finite spectral-price constraint engine; implement exact premise and conclusion checks; refine candidate tensor observations by restriction witnesses; connect the resulting solver to the existing Ground and observer interfaces. In parallel, test complete SAT and arithmetic witness-sum families with cold/warm cost accounting, negative-instance handling, and compiler checks. The long-term question is whether a problem can generate a smaller computational language and realization from its own constraints, while preserving the resource model of the class being studied.
