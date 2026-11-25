# Cross-repository research note: representational obstruction versus navigation obstruction

Public source: [VL-I CLT-006](https://github.com/Kier73/VL-I/pull/80), commit 8f33c7afb64d7f70a1292b21e2bfb48e1deed0d7; predecessor [CLT-005](https://github.com/Kier73/VL-I/pull/79).

SG-031/036 and DGN-024/025 suggest distinguishing a failure of a selected language from failure of the mathematical intention. CLT-005's degree-four pullback closure stops with rank 77; CLT-006 changes to exact closed coordinate dependencies and shared ordered decision diagrams. Ten-bit coupled source: 123 sparse transition responses, 68 live powered nodes, 4098 allocated nodes, 1024 exact long-horizon comparisons. At 14/20 bits the source-local laws are learned with 227/443 responses, but powering exceeds the 150000-node cap. No global impossibility or speedup follows.

## Independent structural route

The same public fixture has a triangular map (l,h) -> (L_h(l), R(h)), with four low bits and n-4 high bits. R is rotation by three per three-action word, and each L_h is a permutation of the sixteen low states (rotation or a controlled bit flip with control independent of its target). For P=(n-4)/gcd(n-4,3), R^P=id. After P steps the low map is a permutation, so each complete source orbit returns in at most 16P word repetitions. This is a source-family structural certificate; it is not inferred from sparse observations alone. Thus the BDD node-budget failure is not even a navigation obstruction for this family. Direct source-cycle navigation suffices, with a proved finite bound. Separate runtime control executes exact anchor return, modulo time selection, and independent retained orbit indexing; 257-step direct comparisons provide an additional check. Counts are source-action calls, not equivalent to BDD work units. Sampled starts for n>10, all 1024 for n=10; no arbitrary-system claim.

[
  {
    "n": 10,
    "seed": 17,
    "starts": 1024,
    "highPeriod": 2,
    "provedBound": 32,
    "maxCycle": 18,
    "checks": 1024,
    "sourceActionCalls": 49020,
    "independentAuditCalls": 812304
  },
  {
    "n": 14,
    "seed": 41,
    "starts": 128,
    "highPeriod": 10,
    "provedBound": 160,
    "maxCycle": 90,
    "checks": 128,
    "sourceActionCalls": 31314,
    "independentAuditCalls": 112554
  },
  {
    "n": 20,
    "seed": 93,
    "starts": 128,
    "highPeriod": 16,
    "provedBound": 256,
    "maxCycle": 144,
    "checks": 128,
    "sourceActionCalls": 38832,
    "independentAuditCalls": 120192
  }
]

## Implication for complexity research

A language-selection Ground should retain three distinct objects: (1) a qualified obstruction to a particular representation and resource envelope, (2) a source dependency/fiber structure sufficient for the intention, and (3) a certificate of the cost of an alternate realization, including its construction. Peak intermediate size and live retained size must be separate. The obstruction may direct an alternate route without implying any complexity lower bound. This is a concrete companion to SG-036's separation of language variables from source variables and DGN-024's paid retained plans. For SAT, investigate whether a residual family admits a bounded conditional transition/decision representation, then compare a factored compiler, separator contraction and direct search under matched construction, proof and reuse costs. No general SAT result is asserted. The fixture's periodic structure is deliberately strong; the next control should remove or conceal the short-period assumption and permit refusal.
