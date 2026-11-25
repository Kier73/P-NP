# Exact TSP Grounds

A focused research environment for the **minimum-cost symmetric Traveling Salesperson Problem**. Every `OPTIMAL` result includes a source-bound tour and independently replayable optimality proof—not merely a short route.

[Mathematics](TSP-001.md) · [Exact code](src/tsp_ground.js) · [Experiment](experiments/tsp_campaign.js) · [Evidence](evidence/TSP-001.json)

Run from repository root:

```sh
node approaches/tsp-grounds/experiments/tsp_campaign.js
```

Use directly:

```js
const T = require('./approaches/tsp-grounds/src/tsp_ground.js');
const s = {kind:'symmetric-tsp',costs:[
  [0,1,6,1], [1,0,1,6], [6,1,0,1], [1,6,1,0]
]};
const r = T.solve(s);
console.log(r.status, r.cost, r.tour, r.method);
console.log(T.verify(s,r));
```

The example admits an optimal tour `[0,1,2,3]` with cost 4. Source-qualified exclusion of both diagonal edges leaves one connected degree-two cycle, proving the result without subset DP.

## TSP-002 — Priced nested cuts and exact path-boundary Grounds

[Mathematical theorem and results](TSP-002.md) · [Source](src/cut_path_ground.js) · [Reproducible experiment](experiments/cut_path_campaign.js) · [Evidence](evidence/TSP-002.json).

TSP-001's paired-city family defeats individual forced-edge exclusion. TSP-002 constructs nonnegative prices for **nested cuts** directly from the original edge-cost matrix. If the source-checked price lower bound and a feasible tour imply that every competitive tour crosses each cut exactly twice, a **two-frontier path DP** computes a globally minimum tour without searching all vertex subsets. The source verifier independently checks every cut-price inequality and recomputes the restricted optimum using a separate top-down recurrence.

```js
const C = require('./approaches/tsp-grounds/src/cut_path_ground.js');
const r = C.solve(source);
if (r.status === 'OPTIMAL') {
  console.log(r.cost, r.tour, C.verify(source,r));
} else {
  console.log(r.reason, r.upper?.cost);
}
```

Run its full campaign:

```sh
node approaches/tsp-grounds/experiments/cut_path_campaign.js
```

The **unchanged 16-city paired source** goes from 3,972,437 to **2,422 charged producer operations**, with the same exact optimum 70,585 and an independent verifier cost of 6,664 operations. The family also has checked 128-city results. Source graphs without a sufficiently strong cut-price certificate return `UNKNOWN` rather than falsely reporting the restricted-path optimum as global. This specialized method currently requires an even number of cities; TSP-001 remains available for general instances.

## Contract

The source is a complete undirected symmetric, nonnegative *safe integer* cost matrix, with depot 0. The solver does **not** assume metricity or Euclidean geometry. `solve(source,{maxWork,rounds,skipThreshold,forceDP})` returns `OPTIMAL` with a proof or `UNKNOWN` with a scoped reason. `verify(source,receipt,{maxWork})` replays the source, tour, all edge exclusions, and the final optimality proof. `denseReference(source)` supplies a complete-graph Held–Karp benchmark.

Three realization methods: `degree-two-ground`, `sparse-held-karp`, and `dense-held-karp`. The pilot may change its *selection* policy, but no heuristic is accepted as an optimality proof.

The input parser currently permits 3–128 cities and the demonstration DP implementation supports 3–19; source-certified degree-two structural proofs work on larger instances. These are engineering envelopes, not mathematical limits. Charged work counts selected operations, not elapsed seconds, full bit complexity, or a universal runtime bound.

**Next task:** when only some cuts have sufficient prices, construct a partial two-frontier separator Ground without assuming the unqualified cuts are exact. The saved 128-city 5,000-spacing refusal is the first counterexample.
