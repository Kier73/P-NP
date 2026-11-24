# Source-qualified adaptive interpreter

One entry point for four computational intentions. [SG-011 paper](papers/SG-011.md) · [numeric/Boolean evidence](evidence/SG-011.json) · [symbolic evidence](evidence/symbolic-campaign.json).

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

## Reproduce

```sh
node approaches/adaptive-interpreter/experiments/campaign.js
node approaches/adaptive-interpreter/experiments/symbolic_campaign.js
```

The CI workflow compares the exact JSON to the committed evidence. See the [CP-001 checkpoint](../../checkpoints/CP-001.md) for original refusal cases and scope of the conjectures. Neither conjecture is resolved by SG-011.
