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

## Reproduce

```sh
node approaches/adaptive-interpreter/experiments/campaign.js
node approaches/adaptive-interpreter/experiments/symbolic_campaign.js
node approaches/adaptive-interpreter/experiments/composed_campaign.js
```

The CI workflow compares the exact JSON to the committed evidence. See the [CP-001 checkpoint](../../checkpoints/CP-001.md) for original refusal cases and scope of the conjectures. Neither conjecture is resolved by SG-011.
