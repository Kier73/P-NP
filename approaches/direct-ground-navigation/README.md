# DGN-001 — Direct Ground navigation

This approach consolidates source-checked SAT and #SAT mechanisms into a local research corpus. The [manifest](SOURCE_MANIFEST.json) pins the 39 imported files to ccf7dfb88a52c458ee9dd00e26ffbaecf5b2af9c; their Git blob identities match upstream. Original relative imports are preserved. Imported papers are historical records; links to non-imported experiments resolve in the upstream repository.

## Mathematical interface

For CNF F over n declared Boolean variables, W(F) = {x in {0,1}^n : F(x)}. An intention selects decision or exact cardinality. A producer emits a source-bound receipt; its verifier independently checks the original CNF. UNKNOWN carries no truth claim.

| Study | Implementation | Exact operation |
|---|---|---|
| [PNG-002](PNG-002.md) | algebraic_ground.py, ground_verifier.py | GF(2) elimination, affine decoding, residual factor frontier |
| [PNG-003](PNG-003.md) | derived_ground.py, derived_verifier.py | Proof-derived affine constraints |
| [SFI-001](SFI-001.md) | self_forming_sat.py | Rank-dependent formed machine, complete source-evaluated partitions |
| [SPN-008](spectral_phase_navigation/SPN-008_DIRECT_SAT_AND_PNP.md) | direct_sat_compiler.py | Witness, DPLL refutation or XOR dependency |
| [SPN-009](spectral_phase_navigation/SPN-009_PROBLEM_FORMED_LANGUAGE_SELECTION.md) | language_choice_sat.py | Spectral direct sums, exact factor frontiers, intention-specific selection |
| [SPN-010](spectral_phase_navigation/SPN-010_SELF_USE_GROUND_COMPILATION.md) | self_use_cycle.py | Bounded meta-SAT policy selection, checked admission and holdouts |

For consistent affine Ax=b of rank r, cardinality is 2^(n-r); inconsistency yields zero. Spectral decomposition replaces Cartesian enumeration with component-state enumeration and kernel multiplicity. Factor elimination costs grow exponentially in induced separator width. DPLL negative decisions retain a complete refutation tree. Construction, selection, verification and receipt materialization are chargeable.

## Reproduction

From this directory:

```sh
python -m unittest discover -s . -p 'test_*.py'
cd spectral_phase_navigation
python -m unittest discover -s . -p 'test_*.py'
python ../cross_language_campaign.py
```

The campaign invokes the native SG-012 mixed CNF interpreter in Node and SPN-009 in Python on the same 21 sources, for both decision and count. It uses an exhaustive independent oracle only on small inputs, charges both external verification and cold process roundtrip, and records receipt bytes. An exact result must match the oracle; refusal is recorded separately. Timing is descriptive, not proof authority or an asymptotic result.

## Integration map

- [CIG-024 temporal algebra](https://github.com/Kier73/In-Formation-Space/blob/ccf7dfb88a52c458ee9dd00e26ffbaecf5b2af9c/experiments/pnp-ground-navigation/cut_intention/CIG-024.md): compile realizable time sets using CRT decision diagrams. Next: translate qualified SAT fibers into exact time-set algebra and measure diagram construction.
- [Navigable-Compute NCR-009](https://github.com/Kier73/Navigable-Compute/blob/main/navigable_compute/complexity_navigation.py): setup, warm query, retained bits and read prices. Next: compare strategies using explicit cost vectors instead of only fixed thresholds.
- [VGI ProofGround](https://github.com/Kier73/Virtual-Ground-Interpreter/blob/main/virtual_ground_interpreter/docs/PROOFGROUND_NAVIGATION.md): dependency-specific evidence retention. Next: compose refutations with shared subgoal identities.
- [VL-I PFI-004](https://github.com/Kier73/VL-I/blob/main/docs/PROBLEM_FORMED_SAT_PFI004.md): source-formed SAT machines distributed over E-CPU DAGs. Next: transport typed partitions with complete coverage, total work and communication accounting.
- PGI and VL-64: explore observer portfolios with source-disjoint admission, total work and depth accounting.

These integration targets are design references, not runtime dependencies. The classical target is a uniform polynomial bound on every encoded input, including negative instances and all preparation and verification, or a general-model lower bound. Restricted-family theorems and empirical improvements retain their actual scope.
