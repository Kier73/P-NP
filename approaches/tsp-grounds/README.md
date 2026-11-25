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

## TSP-003 — One-exception priced-cut path forests

[Mathematical proof and results](TSP-003.md) · [Source and independent verifier](src/exception_frontier_ground.js) · [Campaign](experiments/exception_frontier_campaign.js) · [Evidence](evidence/TSP-003.json).

TSP-002's 128-city 5,000-spacing instance refused because its nonnegative cut-price proof could not guarantee two crossings at **every** prefix. TSP-003 treats the gap as an exact budget for **additional path components**. If `S = U - 2*sum(lambda)` is nonnegative and `S < 4*min(lambda)`, then any tour costing no more than the original feasible tour `U` has **at most one prefix with two path components** (four cut crossings); all other prefixes are one path (two crossings). The proof holds for the original edge-cost matrix, without metricity assumptions.

The route carries a source-certified forest of one or two paths, using only endpoint pairs plus a used-exception bit. The producer uses union-find and persistent edge histories; its independent verifier re-enumerates exact edge masks and reconstructs prefix connectivity by BFS. Both solve the full minimum-cost tour intention, not a heuristic local route.

```js
const P = require('./approaches/tsp-grounds/src/exception_frontier_ground.js');
const result = P.solve(source);
if (result.status === 'OPTIMAL') {
  console.log(result.cost, result.tour, P.verify(source,result));
} else {
  console.log(result.reason);
}
```

```sh
node approaches/tsp-grounds/experiments/exception_frontier_campaign.js
```

The original **128-city retained refusal** now has a verified exact global optimum **630,491**, using **6,813,046** charged producer and **5,905,614** independently replayed verifier operations, with only **1,236 peak frontier states**. Its cheapest tour actually uses no exception; the new state space is required to **rule out cheaper exceptional competitors**. A separate fixed **8-city source** has a restricted all-two-crossing minimum **238**, while the newly admitted one-exception exact tour costs **236**, matching dense Held–Karp and crossing its nested cuts `(2,4,2)`. The exception is necessary to **find** the optimum in that source.

This is a source-qualified width-two algorithm, not a generic polynomial-time TSP result. Rejected nonqualifying sources remain explicitly UNKNOWN.

## TSP-004 — Layered weighted path and future-selector Grounds

[Mathematics](TSP-004.md) · [Min-plus operator/compiler](src/layered_path_ground.js) · [Reproducible campaign](experiments/layered_path_campaign.js) · [Evidence](evidence/TSP-004.json).

The cut prices admit two distinct exact computations: **what path-component choices may still be made**, and **which weighted original-edge path transformations realize those choices**. TSP-004 forms the first as a finite *future-action selector quotient*. Two raw budget states are equivalent only when they admit exactly the same remaining sequences of component counts. The second is a layered min-plus operator on endpoint-pair forests and selector class, with a Bellman reduced-cost normalization preserving exact tour cost. The independent verifier reconstructs the selector's future congruence and separately reruns exact original-source path-forest optimization using edge-mask/BFS enumeration.

```js
const Q=require('./approaches/tsp-grounds/src/layered_path_ground.js');
const r=Q.solve(source); // source: same symmetric TSP cost matrix as TSP-001
if(r.status==='OPTIMAL') console.log(r.cost,r.tour,Q.verify(source,r));
else console.log(r.reason);
```

```sh
node approaches/tsp-grounds/experiments/layered_path_campaign.js
```

The original eight-city separating source retains exact optimum **236**. The unchanged 128-city paired-source control retains optimum **630,491**, with **2,027 raw cumulative selector states reduced to 126 future-distinct classes across 64 layers**; the compiled weighted processor has 1,216 peak frontier states. Producer work is **8,555,671** and separately replayed verifier work is **5,907,641** diagnostic operations. The generic layered implementation is not yet faster than TSP-003's specialized implementation; its key capability is certified future-selector normalization and reusable ordered min-plus layers. No general-TSP uniform complexity claim is made.

## TSP-005 — Direct symbolic future-selector formation

[Proof and evidence](TSP-005.md) · [Source](src/symbolic_selector_ground.js) · [Campaign](experiments/symbolic_selector_campaign.js) · [Recorded results](evidence/TSP-005.json).

TSP-004 constructs the exact priced-cut selector by listing all reachable historical budget spends and minimizing their future action languages. TSP-005 **constructs the same future language classes directly from original-source cut prices**, with no historical budget enumeration.

Under `0<=U-L<4*min(price)`, any competitive tour can spend an exceptional two-path cut budget at most once. A state has two possible meanings—exception **FREE** or **SPENT**—and they require different future classes only when an earlier affordable cut exists and some later affordable cut remains. This gives an **O(number of cuts) symbolic selector compiler** with independently verified future congruence and minimality.

```js
const S=require('./approaches/tsp-grounds/src/symbolic_selector_ground.js');
const result=S.solve(source);
if(result.status==='OPTIMAL') console.log(result.cost,result.tour,S.verify(source,result));
else console.log(result.reason);
```

```sh
node approaches/tsp-grounds/experiments/symbolic_selector_campaign.js
```

On the unchanged **128-city** difficult TSP source, the symbolic compiler forms the 126 source-qualified future selector classes using 63 price guards, versus **2,027 raw historical spend states** in TSP-004. The original-source verified minimum remains **630,491**. Full producer work changes from 8,555,671 to 8,553,707 diagnostic operations; the exact weighted path processor remains the dominant cost. This is a genuine reduction in selector *construction*, not a large full-TSP runtime speedup.

## TSP-006 — Symbolic suffix thresholds and persistent path repair

[Mathematical proof](TSP-006.md) · [Processor](src/threshold_path_ground.js) · [Campaign](experiments/threshold_path_campaign.js) · [Evidence](evidence/TSP-006.json).

The two-unit price envelope `0<=B<6*min(price)` admits two extra components over all cuts: either two four-crossing prefixes or one six-crossing prefix. A selector class is the rank of remaining capacity among the affordable **future suffix price thresholds**. This gives exact future-action equivalence without enumerating historical spend totals. An independent verifier reconstructs suffix thresholds and original-source tour optimality.

```js
const R=require('./approaches/tsp-grounds/src/threshold_path_ground.js');
const result=R.solve(source);
if(result.status==='OPTIMAL') console.log(result.cost,result.tour,R.verify(source,result));

// A persistent fixed-envelope processor; each snapshot must admit a witness.
const session=R.createSession(groups,prices,budget);
const first=session.update(source,feasibleTour);
const next=session.update(changedSource,changedFeasibleTour);
```

Two constructed eight-city sources, under explicitly supplied and independently checked price/order Grounds, each certify the global optimum **100** versus **110** in their narrower restricted classes. The second requires three simultaneous prefix paths. On a separate 16-city changing-cost source, four successive edge changes force new exact optimal routes. A final-layer revision reuses seven of eight layers, charging **144,254** update operations versus **491,695** for a fresh solve. Full source observation/price validation is retained; independent optimum replay costs 131,291 diagnostic operations. An invalid envelope refuses without corrupting the prior cache. This solves revised complete snapshots, not an online moving-agent tour with unknown future costs.

```sh
node approaches/tsp-grounds/experiments/threshold_path_campaign.js
```

## TSP-007 — Revision-bound moving-agent Ground

[Mathematical contract](TSP-007.md) · [Processor](src/moving_agent_ground.js) · [Campaign](experiments/moving_agent_campaign.js) · [Evidence](evidence/TSP-007.json).

A moving agent now commits its travelled prefix and retains an exact completion DAG indexed by current city and remaining cities. A trusted ordered cost delta identifies affected states directly; repair propagates only changed minimum values through the active future cone. Movement selects an existing child state. Revision-bound plans cannot be committed after an intervening observation or move. Invalid and work-exhausted updates leave the previous admitted state intact.

```js
const A=require('./approaches/tsp-grounds/src/moving_agent_ground.js');
const agent=A.createAgent(source);
const state=agent.status();
const revision=agent.revise({
  kind:'revision', parent:state.head, seq:state.revision+1,
  changes:[[1,2,source.costs[1][2],42]]
});
if(revision.ok) console.log(agent.commit(agent.plan()));
```

On a deliberately disruptive fixed schedule of 12-city cost changes, actual travelled cost is **776** for the causal adaptive agent, versus **3,628** for a frozen initial route and **372** with full foresight. Each movement independently matches fresh exact completion optimization. A reactive environment targeting the agent's proposed edge instead makes the adaptive agent pay **781**, with a frozen-route evaluation of 511 on that realized schedule; this is a negative control, not a comparison of independently rerun feedback policies. The initial completion table is exponential and bounded to 16 cities. No live telemetry, authentication, wall-clock sensing latency, or unknown-future optimality is claimed.

```sh
node approaches/tsp-grounds/experiments/moving_agent_campaign.js
```

## Contract

The source is a complete undirected symmetric, nonnegative *safe integer* cost matrix, with depot 0. The solver does **not** assume metricity or Euclidean geometry. `solve(source,{maxWork,rounds,skipThreshold,forceDP})` returns `OPTIMAL` with a proof or `UNKNOWN` with a scoped reason. `verify(source,receipt,{maxWork})` replays the source, tour, all edge exclusions, and the final optimality proof. `denseReference(source)` supplies a complete-graph Held–Karp benchmark.

Three realization methods: `degree-two-ground`, `sparse-held-karp`, and `dense-held-karp`. The pilot may change its *selection* policy, but no heuristic is accepted as an optimality proof.

The input parser currently permits 3–128 cities and the demonstration DP implementation supports 3–19; source-certified degree-two structural proofs work on larger instances. These are engineering envelopes, not mathematical limits. Charged work counts selected operations, not elapsed seconds, full bit complexity, or a universal runtime bound.

**Next task:** form a source-priced layered completion Ground conditioned on a committed travelled prefix, combine it with sparse dependency certificates and authenticated revision transport, and evaluate action-dependent environmental feedback under common causal dynamics.
