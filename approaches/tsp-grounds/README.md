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

## Contract

The source is a complete undirected symmetric, nonnegative *safe integer* cost matrix, with depot 0. The solver does **not** assume metricity or Euclidean geometry. `solve(source,{maxWork,rounds,skipThreshold,forceDP})` returns `OPTIMAL` with a proof or `UNKNOWN` with a scoped reason. `verify(source,receipt,{maxWork})` replays the source, tour, all edge exclusions, and the final optimality proof. `denseReference(source)` supplies a complete-graph Held–Karp benchmark.

Three realization methods: `degree-two-ground`, `sparse-held-karp`, and `dense-held-karp`. The pilot may change its *selection* policy, but no heuristic is accepted as an optimality proof.

The input parser currently permits 3–128 cities and the demonstration DP implementation supports 3–19; source-certified degree-two structural proofs work on larger instances. These are engineering envelopes, not mathematical limits. Charged work counts selected operations, not elapsed seconds, full bit complexity, or a universal runtime bound.

**Next test:** discover reusable cutset, subtour and forced-path Grounds from cases where the 1-tree edge certificate cannot prune. Preserve direct DP and structurally failed cases as controls.
