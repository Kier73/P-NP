# Source-qualified adaptive interpreter

One entry point for source-qualified computational intentions. [SG-011 paper](papers/SG-011.md) · [numeric/Boolean evidence](evidence/SG-011.json) · [symbolic evidence](evidence/symbolic-campaign.json).

## Interface

```js
const interpreter = require("./approaches/adaptive-interpreter/src");
const source = {kind:"cnf", n:2, clauses:[[1,2],[-1]]};
const receipt = interpreter.run(source, "count", {
  work: 3000000, width: 12, verification: 10000000
});
if (receipt.status === "exact") {
  if (!interpreter.verify(source, "count", receipt)) throw Error("invalid");
  console.log(receipt.value); // "1"
}
```

| Source | Intention | Exact result |
|---|---|---|
| `{kind:"cnf", n, clauses}` | `decision` | SAT/UNSAT, checked witness, refutation or count |
| same | `count` | Decimal nonnegative integer (including all declared variables) |
| `{kind:"matrix", n, entries}` | `permanent` | Decimal signed integer; entries are canonical decimal strings |
| `{kind:"permanent-pattern", n, rows}` | `symbolic-permanent` | Arithmetic DAG over independent entries in the declared support; other entries fixed to zero |

CNF literals are one-based signed integers. Pattern rows contain strictly increasing zero-based column indices. The symbolic evaluator `evaluateCircuit(receipt.circuit, entries)` accepts an array of integer-compatible entries; only declared variables are read. Verify a receipt before evaluation. Example:

```js
const source = {kind:"permanent-pattern", n:2, rows:[[0,1],[0,1]]};
const r = interpreter.run(source, "symbolic-permanent");
if (interpreter.verify(source, "symbolic-permanent", r))
  console.log(interpreter.evaluateCircuit(r.circuit, [[1,2],[3,4]])); // 10n
```

The exact source binding includes the ordered semantic fields, not an external provenance assertion. Work counts measure charged operations in each backend, not all CPU instructions or bit complexity. Verification receives a separate per-attempt budget. UNKNOWN has no admitted value; distinguish not-applicable, width, budget and verification-refused in attempts. The interface is a bounded research prototype, not an untrusted-input production service.

## Composed relational Grounds (SG-012)

[Research paper](papers/SG-012.md) · [campaign evidence](evidence/SG-012.json).

```js
const s = {
  kind:"relations", domains:[2,2,3],
  affine:[{vars:[0,1],rhs:1}],
  factors:[{scope:[1,2],cells:["1","2",null,"3","4","5"]}]
};
const r = interpreter.run(s, "min-cost", {cells:64});
console.log(r.value); // "1", exact scalar optimum
console.log(interpreter.verify(s, "min-cost", r)); // true
```

Relation coordinates are zero-based, domains are cardinalities 2..16, and affine equations use binary coordinates only. Factor scope indices are strictly increasing; the first coordinate varies fastest in the table. A null cell forbids a tuple; an integer zero permits a tuple with value zero. Goals: `decision` (existence), `count` (number of allowed assignments), `partition` (signed sum-product), `min-cost` (minimum additive cost, exact null if infeasible). The relation backend returns scalar observations, not an optimizing witness. Use `{strategy:"composed"}` for CNF decision/count to enable partial parity recognition and affine pullback of nonlinear residuals; default CNF dispatch remains SG-011. The relation cell budget bounds each individual lifted/contracted table; it is not aggregate memory.

## Persistent and temporal Grounds (SG-013)

[Research paper](papers/SG-013.md) · [evidence](evidence/SG-013.json).

```js
const I = require("./approaches/adaptive-interpreter/src");
const prepared = I.prepared.prepare(source, [0,1], {cells:64});
if (prepared.status === "prepared") {
  const h = I.prepared.open(source, prepared.plan);
  const r = h.query(source, "count");
  console.log(I.prepared.verifyObservation(source, prepared.plan, r));
  // For a stationary relation with equal-sized input/output boundary domains:
  const t = I.transition.openTransition(source, prepared.plan,
    "count-mod", {modulus:"1000000007"});
  if (t.status === "prepared") {
    const q = t.jump("340282366920938463463374607431768223801");
    console.log(I.transition.verifyTransition(source, prepared.plan, q));
  }
}
```

Prepared plans bind domains, affine equations and scopes, not cell values. Query receipts bind current values. A handle caches observations separately for each algebra. Changed factor cells invalidate dependent nodes. Boundary variables must be independent free coordinates (or the affine source contradictory). The time bridge interprets the two sorted boundary coordinates as input then output; hidden coordinates are fresh at every repeated stationary step. Modular counts are residues, not integer counts.

`I.temporal.exclude({coeff,initial}, moduli, limit)` constructs a finite modular orbit nonzero certificate for an integer recurrence; `verifyExclusion` independently replays it. Coefficients and initial terms are decimal strings, ordered by increasing lag. UNKNOWN is not a zero witness.

## Collective temporal observers (SG-014)

[Research paper](papers/SG-014.md) · [evidence](evidence/SG-014.json).

```js
const I = require("./approaches/adaptive-interpreter/src");
const s = {
  coeff:["1","-7","21","-35","35","-21","7"],
  initial:["-48841","-42240","-25389","-6784","615","-18816","-80845"]
};
const r = I.recurrence.run(s);
console.log(r.method); // polynomial-factor
console.log(I.recurrence.verify(s,r)); // true
```

Collective modular observers retain CRT frontier classes modulo the gcd of past and future period lcms. Compatible observations retain a possible time; algebraic fallback checks exact polynomial factors against the source law and initial values. The example has a modular zero for every positive modulus and no integer zero. The failed modular attempt remains in the result.

## Exact spectral languages (SG-015)

[Research paper](papers/SG-015.md) · [root isolation evidence](evidence/SG-015.json) · [quadratic norm evidence](evidence/quadratic-norm.json).

```js
const I = require("./approaches/adaptive-interpreter/src");
const s = {coeff:["-2","1","-1","-2","1"],initial:["5","2","-2","-3","4"]};
const r = I.recurrence.run(s,{moduli:[2,3,5,7,11,13],factorLimit:50});
console.log(r.method); // quadratic-norm
console.log(I.recurrence.verify(s,r)); // true
```

The recurrence portfolio now adds exact discrete polynomial sign isolation, cyclotomic period decomposition, integer exponential dominance, scaled cyclotomic projection and quadratic norm certificates. Each fallback retains the earlier refusal. The first four additional paths use source characteristic identities; the norm path uses a quadratic-plus-periodic decomposition and an effective integer-square bound. See the paper for source formats, charged work, per-layer budgets, and residual factors. Zero witnesses need not identify the first zero except where a complete prefix scan is explicitly certified.

## Spectral projectors and prime-power time (SG-016)

[Research paper](papers/SG-016.md) · [general evidence](evidence/SG-016.json) · [norm cone evidence](evidence/norm-cone.json).

```js
const I = require("./approaches/adaptive-interpreter/src");
const s = {coeff:["3","-1","-2","1"],initial:["9","12","-27","-60"]};
const r = I.recurrence.run(s,{moduli:[2,3,5,7,11,13],factorLimit:50});
console.log(r.method); // general-norm
console.log(I.recurrence.verify(s,r)); // true
const p = I.padicTime.solve({A:"3",a:"1",x:"1",y:"1",target:"1",p:3,k:128});
console.log(p.period, p.residue); // exact tail time congruence, not an integer zero witness
```

The projector interface takes a source and monic coprime characteristic factors, producing exact scaled components. General norm certificates combine square bounds, valuation stabilization, modular norm orbits and lifted prime-power time observations. Equal-determinant quadratic pairs admit a homogeneous cancellation cone with primitive local certificates. Read the paper for source conditions, cutoffs and diagnostic cost accounting.

## Relative invariant spaces (SG-017)

[Research paper](papers/SG-017.md) · [projective evidence](evidence/SG-017.json) · [mixed-time evidence](evidence/mixed-time.json).

```js
const I = require("./approaches/adaptive-interpreter/src");
const s = {coeff:["-6859","2888","-1311","304","-69","8"],
           initial:["3","-1","-67","231","2823","1667"]};
const r = I.stateNorm.solve(s);
console.log(r.status, I.stateNorm.verify(s,r)); // proved-no-zero, true
```

`multiNorm` contracts primitive common-norm relations. `stateNorm` retains the actual state coordinates and source-allowed scale residues. `normalizedBlocks` removes a checked common transition scale, optionally in an admitted spectral projector chart. `mixedTime` joins finite source orbits and lifted time classes. Compatible residues are necessary conditions, not integer zero witnesses. The paper and evidence retain the 64-source comparative corpus and its residuals.

## Coupled phase and proof languages (SG-018)

[Research paper](papers/SG-018.md) · [phase evidence](evidence/SG-018.json) · [logic evidence](evidence/logic-closure.json) · [coloring evidence](evidence/color-logic.json).

```js
const I = require("./approaches/adaptive-interpreter/src");
const s = {kind:"cnf", n:2, clauses:[[1,2],[-1,2],[1,-2],[-1,-2]]};
const r = I.run(s, "decision", {strategy:"proof"});
console.log(r.decision, r.method, I.verify(s,"decision",r)); // UNSAT, local-affine, true
```

The opt-in proof strategy tries source-qualified local affine implications, graph coloring charts, and restricted Boolean quotient closure. It returns exact UNSAT only on an independently checked certificate; otherwise UNKNOWN. `I.phaseOrbit` joins coupled projective phase observations for the admitted recurrence family. The existing decision, count, symbolic and recurrence interfaces retain their earlier semantics. See the paper for proof-rule restrictions, cost accounting and direct comparisons.

## Shared mathematical consequence ledger (SG-019)

[Paper](papers/SG-019.md) · [Evidence](evidence/SG-019.json).

```js
const r = I.run(source, "decision", {strategy:"composed-proof", width:7});
console.log(r.status, I.verify(source,"decision",r));
```

Compose source-checked affine implications, unit resolution and renaming-independent coloring charts, or hand a residual component to the earlier CNF portfolio. The proof ledger binds every fact to its predecessors and independently replays the terminal certificate. This is a negative decision strategy; UNKNOWN does not imply SAT.

## Nonlinear implication Grounds (SG-020)

[Paper](papers/SG-020.md) · [Evidence](evidence/SG-020.json) · [Automatic proofs](evidence/projected-proof.json) · [Residual corpus](evidence/projection-residuals.json).

```js
const I = require("./approaches/adaptive-interpreter/src");
const s = {kind:"cnf",n:2,clauses:[[1,2],[-1,2]]};
const g = I.implicationGround.prepare(s,[2],{width:8,retainFrontier:true});
const h = I.implicationGround.admit(s,g);
console.log(h.observe([0]).status, h.observe([1]).witness);
```

An admitted exact projection supports reusable interface decisions and original witness reconstruction. With retained frontiers, use the actual interface in the receipt. The opt-in `projected-proof` strategy discovers candidate coloring interfaces, checks exact projection and verifies the terminal graph proof.

## Cost-aware projection and compositional complexity (SG-021)

[Paper](papers/SG-021.md) · [Evidence](evidence/SG-021.json).

```js
const I = require("./approaches/adaptive-interpreter/src");
const s = {kind:"cnf",n:4,clauses:[[1,2],[-2,3],[1,4],[-4,3]]};
const g = I.projectionFabric.prepare(s,[1,3],{policy:"growth"});
const h = I.projectionFabric.admit(s,g);
const q = h.query([-1,-2]); // assumptions in compact actual-interface coordinates
console.log(q.status, I.projectionFabric.verifyQuery(s,g,q));
```

The optional `policy:"growth"` uses subsumption, bounded candidate probes and literal-growth scoring. The fabric partitions hidden components, verifies exact coverage, and joins child projections and witnesses. Partial decisions may certify existence without a materialized witness. This is a local compositional prototype, not network dispatch.

## Discovered separators and exact multiplicity (SG-022)

[Paper](papers/SG-022.md) · [Evidence](evidence/SG-022.json).

```js
const I = require("./approaches/adaptive-interpreter/src");
const s = {kind:"cnf",n:4,clauses:[[1,2],[-2,3],[1,4],[-4,3]]};
const p = I.separatorGround.plan(s,[1,3]);
const g = I.separatorGround.prepare(s,[1,3]);
const h = I.separatorGround.admit(s,g);
const q = h.query([-1,-3]); // original variable identities
const c = I.separatorCount.prepare(s,p);
console.log(q.status, c.count, I.separatorCount.verify(s,c));
```

The planner discovers bounded cuts and verifies source coverage. Child requests may be realized independently and joined in arbitrary order. The count Ground preserves the number of original models, including shared-coordinate multiplicity, and supports repeated conditional counts. Local scope and shared interface widths are bounded. The local omission/retry campaign does not exercise remote hosts.

## Hierarchical weighted Grounds and indexed model navigation (SG-023)

[Paper](papers/SG-023.md) · [Evidence](evidence/SG-023.json).

```js
const I = require("./approaches/adaptive-interpreter/src");
const s = {kind:"cnf",n:3,clauses:[[1,2],[2,3]]};
const p = I.hierarchicalCount.plan(s);
const h = I.hierarchicalCount.admit(s,p);
const q = h.query([-1]); // original variable assumptions
const w = h.unrank("0"); // rank in the most recent successful query
console.log(q.count, I.hierarchicalCount.verifyRank(s,p,q,w));
const d = I.conflictGround.solve(s);
console.log(d.decision, I.conflictGround.verify(s,d));
```

Hierarchical elimination preserves exact multiplicity and supports localized cached updates, rank/unrank and independent replay. The ordering is plan-specific. The conflict-directed observer returns original witnesses or RUP-checkable contradiction proofs for dense SAT. Both are separate opt-in interfaces; earlier strategy semantics are unchanged.

## Persistent navigable mathematical memory (SG-024)

[Paper](papers/SG-024.md) · [Evidence](evidence/SG-024.json).

```js
const I = require("./approaches/adaptive-interpreter/src");
const s = {kind:"cnf",n:3,clauses:[[1,2],[2,3]]};
const p = I.hierarchicalCount.plan(s);
const h = I.hierarchicalCount.admit(s,p);
h.query([]);
const q = h.change([{v:1,mask:1}],{expectedRevision:1});
const state = h.checkpoint();
const bank = I.groundMemory.openBank(s);
bank.put("count",p,state);
const lanes = I.groundMemory.partition(s,p,state,2);
const w = h.unrank(lanes.intervals[0].start);
console.log(q.count, I.groundMemory.verifyLane(s,p,state,lanes,0,w));
```

Masks 0/1/2/3 admit neither/zero/one/both bits. Snapshots require independent full-cell replay. The bank compares alternative plans only at identical base assumptions and charges selection work. Lifted conflict consequences are independently admitted before reuse under other intentions. Rank manifests are plan-specific; local revision checks are not authenticated distributed storage.

## Rank transport and learned exact counting (SG-025)

[Paper](papers/SG-025.md) · [Exact evidence](evidence/SG-025.json) · [Local transport measurements](evidence/rank-transport-local.json).

```js
const I = require("./approaches/adaptive-interpreter/src");
const s = {kind:"cnf", n:3, clauses:[[1,2],[2,3]]};
const h = I.groundMemory.openConflict(s);
h.query([]);
const r = I.denseCount.solve(s,{ledger:h.checkpoint()});
console.log(r.count, I.denseCount.verify(s,r));
```

Exact residual counting uses qualified RUP consequences, unit restriction, free factors, component products and disjoint branch sums. The Python transport campaign realizes a specialized path rank Ground over actual local TCP worker processes, with HMAC and a durable SQLite assignment ledger. Its rank order is distinct from the general hierarchical plan. It is a prototype for native E-CPU integration, not native runtime dispatch.

## Active solution-space geometry (SG-026)

[Paper](papers/SG-026.md) · [Exact and partial evidence](evidence/SG-026.json).

```js
const I = require("./approaches/adaptive-interpreter/src");
const s = {kind:"cnf",n:103,clauses:[[1,2],[-1,2],[3]]};
const g = I.solutionGeometry.discover(s);
console.log(g.geometry.count, g.geometry.backbone, I.solutionGeometry.verify(s,g));
const lanes = I.solutionGeometry.partition(s,[1,2]);
const receipts = lanes.map(x=>({lane:x.lane,receipt:I.solutionGeometry.discover(x.source)}));
console.log(I.solutionGeometry.coalesce(s,[1,2],receipts).count);
```

A cube is a partial assignment satisfying every original clause under all completions. Independent tree replay qualifies unit steps, disjoint splits, contradiction leaves and cube soundness. Unresolved frontiers carry lower/upper volume bounds; only exact nonempty covers expose a complete backbone. Targeted opposite-polarity probes reuse the SG-024 RUP ledger. The observer-region interface is a local mathematical coalescence prototype; native E-CPU dispatch is separate work.

## Generative solution-space geometry (SG-027)

[Paper](papers/SG-027.md) · [Evidence](evidence/SG-027.json).

```js
const I = require("./approaches/adaptive-interpreter/src");
const s = {kind:"cnf",n:3,clauses:[[-1,-2,3],[1,-3],[2,-3]]};
const r = I.generativeGeometry.discover(s);
const h = I.generativeGeometry.admit(s,r);
console.log(r.free, r.gates, r.count, h.unrank("3"), h.rank([1,1,1]));
```

Discover complete total Boolean graphs from bounded local clause scopes, choose an acyclic reconstruction order, pull uncovered clauses back to independent coordinates, and invoke the SG-026 cube engine there. Each selected graph is independently verified in both directions. The free coordinates remain unchanged, making reconstruction injective; residual completeness is separately qualified. An admitted exact chart supports rank/unrank in residual cube order with little-endian free bits. Partial covers and width/budget refusal remain explicit. The chart need not be optimal, and nonlinear definitions are local truth tables rather than unrestricted executable code.

## Counterexample-guided dependency geometry (SG-028)

[Paper](papers/SG-028.md) · [Evidence](evidence/SG-028.json).

```js
const I = require("./approaches/adaptive-interpreter/src");
const s = {kind:"cnf",n:3,clauses:[[-1,-2,3],[1,-3],[2,-3]]};
const d = I.dependencyGeometry.discover(s,[3],[1,2]);
const k = I.dependencyGeometry.discoverKey(s);
const r = I.dependencyGeometry.compile(s,k.key,{unitContract:true});
const h = I.dependencyGeometry.admit(s,r);
console.log(d.inputs,k.inputs,r.count,h.rank(h.unrank("3")));
```

A two-copy SAT miter tests whether two models can agree on candidate inputs while differing on a target or anywhere outside the candidate key. Verified counterexamples induce hitting-set obligations; a checked UNSAT proof qualifies the dependency. For a whole-space key, an independently verified exact existential projection preserves original model multiplicity. Optional unit contraction uses every admitted RUP consequence, including wide clauses, before bounded projection. Exact residual cube covers support rank and unique original reconstruction. UNKNOWN means a pending obligation, not a positive dependency. See the paper for separate work and replay costs and the retained dense corpus results.

## Persistent paired-source mathematical investigation (SG-029)

[Paper](papers/SG-029.md) · [Evidence](evidence/SG-029.json).

```js
const I = require("./approaches/adaptive-interpreter/src");
const s = {kind:"cnf",n:3,clauses:[[-1,-2,3],[1,-3],[2,-3]]};
const r = I.persistentPaired.run(s,[
  {inputs:[],target:3}, {inputs:[1],target:3},
  {inputs:[1,2],target:3}, {inputs:[1,2],target:null}
],{mode:"atlas"});
console.log(r.rows.map(q=>q.status),r.cost,r.total);
console.log(I.persistentPaired.verify(s,r));
const continuation = I.persistentPaired.run(s,[{inputs:[],target:1}],
  {mode:"atlas",prior:r});
```

The two-copy CNF retains explicit XOR differences and a permanent nonidentity constraint. Null target tests a whole-space key. SAT pairs, assumption-monotone UNSAT proofs and individual models can be reused. Cross-pair atlas observations refer to two qualified root witnesses. Five policies use identical intention schedules and decision caps; admission, maintenance and independent replay diagnostics are charged. These are local mathematical receipts, not network execution.

## Utility-directed semantic memory and revision admission (SG-030)

[Paper](papers/SG-030.md) · [Evidence](evidence/SG-030.json).

```js
const I = require("./approaches/adaptive-interpreter/src");
const s = {kind:"cnf",n:3,clauses:[[-1,-2,3],[1,-3],[2,-3]]};
const r = I.utilityMemory.run(s,[
  {inputs:[],target:3}, {inputs:[1],target:3},
  {inputs:[1,2],target:3}, {inputs:[1,2],target:null}
],{mode:"utility",capacity:4,proofCapacity:4});
const observer = I.utilityMemory.open(s);
for (const row of r.checkpoint.rows)
  console.log(observer.apply(row,{expectedRevision:observer.revision()}));
console.log(r.heldOut,r.memory,r.withIndependentObserver);
const recovered = I.utilityMemory.restore(s,observer.checkpoint());
```

Bounded active models, implication subsumption, online lookup utility, independent revision admission and full checkpoint import. Active index capacity does not bound the audit history. Local logical observers, not network execution.

## Complexity-constrained mathematical intention (SG-031)

[Paper](papers/SG-031.md) · [Universal evidence](evidence/SG-031.json) · [Factored evidence](evidence/SG-031-factored.json).

```js
const I = require("./approaches/adaptive-interpreter/src");
const r = I.complexityIntention.inspect(3,{width:2,routes:["forward"]});
console.log(r.status,I.complexityIntention.verify(r));
const s = {kind:"cnf",n:5,clauses:[[1,2,3],[-1,4,5]]};
const q = I.complexityIntention.navigate(s,{width:3});
const f = I.factoredIntention.run(s);
console.log(q.status,f.status,I.factoredIntention.verify(s,f));
```

The universal witness-generation requirement is equivalent to P=NP when a single uniform polynomial-time algorithm meets it on all 3-CNF inputs. Finite clause-mask circuit miters test the candidate language, not merely selected sources. Exact elimination frontiers expose wide resolvents as checked obligations. Shared Boolean factor abstraction preserves the complete relationship under a fixed quadratic diagnostic meter, refusing excess growth or replay cost. Finite successes and restricted-language obstructions do not settle the universal obligation.

## Canonical residual-function Ground (SG-032)

[Paper](papers/SG-032.md) · [Evidence](evidence/SG-032.json).

```js
const I = require("./approaches/adaptive-interpreter/src");
const s = {kind:"cnf",n:3,clauses:[[1,2],[-1,3]]};
const r = I.canonicalFiber.run(s,{policy:"min-degree"});
console.log(r.status,I.canonicalFiber.verify(s,r),r.metrics);
const d = I.canonicalFiber.run(s,{policy:"min-fill",joinPolicy:"support",admission:"decision"});
console.log(I.canonicalFiber.verifyDecision(s,d));
const g = I.quotientObstruction.grid(8);
const cut = I.quotientObstruction.cut(g,Array.from({length:32},(_,i)=>i+1));
console.log(cut.lower,I.quotientObstruction.verify(g,cut));
```

Canonical ordered decision diagrams identify residual functions in a fixed variable order. Exact local bucket elimination and witness reconstruction operate within the SG-031 charged-work envelope. Decision-only SAT evidence proves existence, not the complete intermediate structural identity. Whole-function and induced-crossing-matching controls expose exponential residual cardinality independently of syntactic sharing. No general polynomial closure follows.

## Complexity-constrained composition (SG-033)

[Paper](papers/SG-033.md) · [Evidence](evidence/SG-033.json) · [Final holdout](evidence/SG-033-holdout.json).

```js
const I = require("./approaches/adaptive-interpreter/src");
const s = {kind:"cnf",n:3,clauses:[[1,2],[-1,3]]};
const r = I.intentionPortfolio.run(s,{policy:"composed"});
console.log(r.status,r.metrics,I.intentionPortfolio.verify(s,r));
```

The composed policy shares one diagnostic meter across signed Hall recognition, bounded incremental witness repair, conflict proposals and independent watched RUP qualification. Native conflict and Hall proposal APIs produce unqualified evidence, not admitted decisions. SAT requires the original-source model; UNSAT requires a qualified contradiction. Demand-directed proof checking is an alternative, not a complete consequence ledger admission. The fixed policy is partial, with saved 192-variable residuals.

## Adaptive residual potential (SG-034)

[Paper](papers/SG-034.md) · [Evidence](evidence/SG-034.json).

```js
const I = require("./approaches/adaptive-interpreter/src");
const s = {kind:"cnf",n:3,clauses:[[1,2],[-1,3]]};
const r = I.residualPotential.run(s,{policy:"composed"});
console.log(r.status,r.metrics,I.residualPotential.verify(s,r));
```

Dynamic positive clause weights reorient the witness potential without changing its zero set. A bounded weighted pilot feeds the optional persistent watched conflict producer; original-source witness admission or independent watched RUP qualifies decisions. The composed policy retains signed Hall recognition and shares the SG-033 diagnostic envelope. The original conflict propagation policy remains the default of the earlier API. Four fresh unplanted 192/384-variable residuals are retained.

## Source-relative flip algebra and obstruction atlas (SG-035)

[Mathematics](papers/SG-035.md) · [Evidence](evidence/SG-035.json) · [Residual sources](evidence/SG-035-targets.json) · [Live complexity obstruction atlas](../../docs/COMPLEXITY_OBSTRUCTION_ATLAS.md).

```js
const I = require("./approaches/adaptive-interpreter/src");
const s = {kind:"cnf",n:3,clauses:[[1,2],[3]]};
const r = I.radiusGround.run(s,[0,0,0],1);
console.log(r.status,r.lower,I.radiusGround.verify(s,r));
console.log(I.radiusGround.inequality(s,r));
```

Relative flips turn clauses into signed set implications. A bounded monotone flip tree, with checked disjoint-support packing leaves, admits a witness within the ball or an exact radius exclusion. A qualified exclusion is a globally valid signed pseudo-Boolean inequality, not a global UNSAT result. The fixed total envelope charges construction and initial admission; independent consumer transport charges a separate replay. Four residual sources now carry exact lower distance bounds from observed centers.

## Obstruction-directed algorithm formation (SG-036)

[Mathematics](papers/SG-036.md) · [Evidence](evidence/SG-036.json) · [Live atlas](../../docs/COMPLEXITY_OBSTRUCTION_ATLAS.md).

```js
const I = require("./approaches/adaptive-interpreter/src");
const s = {kind:"cnf",n:3,clauses:[[1,2,3],[-1,2,3],[1,-2,3],[-1,-2,3],[-3]]};
const r = I.algorithmFormation.run(s,{pilot:false});
console.log(r.status,r.metrics,I.algorithmFormation.verify(s,r));
const q = I.languageObstruction.run(s,{mode:"packing"});
console.log(q.status,q.lower,I.languageObstruction.verify(s,q));
```

Renamable-Horn recognition exposes source-indexed contradictory implication paths. Disjoint path supports lower-bound deletion backdoors. Exact consensus contractions can erase the obstruction and compile a different Horn-fiber algorithm. The paid default sequence is weighted pilot, renaming probe, contraction, then bounded backdoor formation or a qualified algorithm-space gate. `verifyFailure` checks a language exclusion independently; it is not a global UNSAT proof. This is a partial language-formation experiment, not a replacement for the general portfolio.

## Conditional product navigation (SG-038)

[Mathematics](papers/SG-038.md) · [Exact campaign](experiments/conditional_product_campaign.js) · [Evidence](evidence/SG-038.json) · [Obstruction atlas](../../docs/COMPLEXITY_OBSTRUCTION_ATLAS.md).

When a verified algorithm-space obstruction contains a coordinate whose observation splits the original connected CNF into exact independent factors, `algorithmFormation.run(source,{routePolicy:"conditional-product"})` forms and verifies the components under the same remaining work allowance. Its structural hot start stops evaluating pivots when it discovers strong factorization. All claimed SAT witnesses and negative proofs are reassembled against the original source, while no-useful-section outcomes remain qualified, scoped observations rather than false impossibility claims.

```sh
node approaches/adaptive-interpreter/experiments/conditional_product_campaign.js
```

## Certified affine quotients and symbolic separators (SG-039)

[Mathematics](papers/SG-039.md) · [Exact campaign](experiments/symbolic_separator_campaign.js) · [Evidence](evidence/SG-039.json).

Source-certified binary GF(2) identities can turn **several original bridge coordinates into one virtual coordinate**. The `algorithmFormation.run(source,{routePolicy:"symbolic-quotient"})` path constructs and independently replays this quotient before choosing a conditional product; contradictory parity cycles may directly certify UNSAT. A source without the required exact identities is never silently classified. The affine recognition rule is an experimental starting point, not a restriction on future representation languages.

```sh
node approaches/adaptive-interpreter/experiments/symbolic_separator_campaign.js
```

## Higher-arity source-affine consequence formation (SG-040)

[Mathematical paper](papers/SG-040.md) · [Exact campaign](experiments/higher_affine_campaign.js) · [Evidence](evidence/SG-040.json).

`algorithmFormation.run(source,{pilot:false,routePolicy:"higher-affine"})` admits a new parity-based interpretation only after the original SG-036 algorithm-space gate. The local extractor learns exact GF(2) consequences from source clause groups of up to three coordinates; each equation includes its source clause IDs. Gaussian XOR composition can derive binary equalities and complemented equalities **absent from the original clauses**, or derive source-qualified UNSAT. The quotient's SAT/UNSAT result is independently reconstructed against the original source.

This is a proof-producing local semantic language, not a statement that all affine consequences are visible in a three-variable local window. Later stages may admit a verified affine Ground **directly** without first disqualifying Horn representations.

```sh
node approaches/adaptive-interpreter/experiments/higher_affine_campaign.js
```

## Direct source-qualified affine admission (SG-041)

[Mathematics and architecture](papers/SG-041.md) · [Exact campaign](experiments/affine_hot_start_campaign.js) · [Evidence](evidence/SG-041.json).

`algorithmFormation.run(source,{routePolicy:"affine-hot-start"})` constructs and verifies source-backed affine Grounds **before** spending resources trying to exclude a Horn-based compiler. A local parity contradiction is an exact negative proof. Otherwise, a proven binary virtual-coordinate identity can reveal independent quotient factors, with fully reconstructed original-source SAT or UNSAT proofs. This is an explicit, opt-in source-derived algorithm language; earlier default and gate-conditioned routes are left unchanged.

The finite controls with 2,308 and 2,314 original variables now return independently checked SAT/UNSAT at 331,326 and 237,216 diagnostic work, where the preceding gate-conditioned algorithm returned UNKNOWN after about two million units. Source-independent claims or unconditional worst-case complexity bounds do not follow.

```sh
node approaches/adaptive-interpreter/experiments/affine_hot_start_campaign.js
```

## Reproduce

```sh
node approaches/adaptive-interpreter/experiments/campaign.js
node approaches/adaptive-interpreter/experiments/symbolic_campaign.js
node approaches/adaptive-interpreter/experiments/composed_campaign.js
node approaches/adaptive-interpreter/experiments/prepared_temporal_campaign.js
node approaches/adaptive-interpreter/experiments/observer_campaign.js
node approaches/adaptive-interpreter/experiments/root_isolation_campaign.js
node approaches/adaptive-interpreter/experiments/quadratic_norm_campaign.js
node approaches/adaptive-interpreter/experiments/general_norm_campaign.js
node approaches/adaptive-interpreter/experiments/norm_cone_campaign.js
node approaches/adaptive-interpreter/experiments/projective_campaign.js
node approaches/adaptive-interpreter/experiments/mixed_time_campaign.js
node approaches/adaptive-interpreter/experiments/phase_campaign.js
node approaches/adaptive-interpreter/experiments/logic_campaign.js
node approaches/adaptive-interpreter/experiments/color_campaign.js
node approaches/adaptive-interpreter/experiments/composer_campaign.js
node approaches/adaptive-interpreter/experiments/implication_campaign.js
node approaches/adaptive-interpreter/experiments/projected_proof_campaign.js
node approaches/adaptive-interpreter/experiments/projection_residual_campaign.js
node approaches/adaptive-interpreter/experiments/cost_fabric_campaign.js
node approaches/adaptive-interpreter/experiments/separator_campaign.js
node approaches/adaptive-interpreter/experiments/hierarchy_campaign.js
node approaches/adaptive-interpreter/experiments/memory_campaign.js
node approaches/adaptive-interpreter/experiments/dense_count_campaign.js
node approaches/adaptive-interpreter/experiments/solution_geometry_campaign.js
node approaches/adaptive-interpreter/experiments/generative_geometry_campaign.js
node approaches/adaptive-interpreter/experiments/dependency_geometry_campaign.js
node approaches/adaptive-interpreter/experiments/persistent_paired_campaign.js
node approaches/adaptive-interpreter/experiments/utility_memory_campaign.js
node approaches/adaptive-interpreter/experiments/complexity_intention_campaign.js
node approaches/adaptive-interpreter/experiments/factored_intention_campaign.js
node approaches/adaptive-interpreter/experiments/canonical_fiber_campaign.js
node approaches/adaptive-interpreter/experiments/intention_portfolio_campaign.js
node approaches/adaptive-interpreter/experiments/intention_portfolio_holdout.js
node approaches/adaptive-interpreter/experiments/residual_potential_campaign.js
node approaches/adaptive-interpreter/experiments/radius_ground_campaign.js
node approaches/adaptive-interpreter/experiments/algorithm_formation_campaign.js
node approaches/adaptive-interpreter/experiments/obstruction_routing_campaign.js
node approaches/adaptive-interpreter/experiments/obstruction_routing_dense_campaign.js
node approaches/adaptive-interpreter/experiments/conditional_product_campaign.js
node approaches/adaptive-interpreter/experiments/symbolic_separator_campaign.js
node approaches/adaptive-interpreter/experiments/higher_affine_campaign.js
node approaches/adaptive-interpreter/experiments/affine_hot_start_campaign.js
python approaches/adaptive-interpreter/experiments/rank_transport_campaign.py
```

The CI workflow compares deterministic exact JSON to the committed evidence. Transport assertions rerun with fresh timing measurements. See the [CP-001 checkpoint](../../checkpoints/CP-001.md) for original refusal cases and scope of the conjectures. See [research obligations](../../docs/RESEARCH_OBLIGATIONS.md) for acceptance criteria and concrete realization targets.
