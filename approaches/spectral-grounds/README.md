# Spectral Grounds

**Research question:** Can a partially observed spectral function be navigated, reconstructed or excluded using verified tensor relationships, and can the resulting constraints resolve which price geometries are realizable?

## Read in order

| Study | Manuscript | Reproduction |
|---|---|---|
| SG-001: Fourier navigation and Hilbert obstruction | [Paper](../../docs/SG_001_SPECTRAL_GROUNDS.md) | [Experiment](../../experiments/fourier_observers.js) |
| SG-002: finite spectral Ground and cut-fusion obstruction | [Paper](papers/SG-002.md) | [Constraint Ground](experiments/constraint_ground.js), [cut fusion](experiments/cut_fusion.js) |
| SG-003: building geometry and cut-cone obstruction | [Paper](papers/SG-003.md) | [Experiment](experiments/building_and_cut.js) |
| SG-004: symbolic cut distortion and graph-tensor target | [Paper](papers/SG-004.md) | [Experiment](experiments/symbolic_cut_distortion.js) |
| SG-005: intrinsic shared operator algebras | [Paper](papers/SG-005.md) | [Experiment](experiments/shared_operator_algebra.js) |
| SG-006: sparse translation and quotient algebras | [Paper](papers/SG-006.md) | [Sparse translation](experiments/sparse_translation.js), [quotient recovery](experiments/quotient_algebra.js) |
| SG-007: stabilizer translation rate | [Paper](papers/SG-007.md) | [Experiment](experiments/stabilizer_translation.js) |
| SG-008: nullity budgets and ordered Pauli Grounds | [Paper](papers/SG-008.md) | [Moving frame](experiments/ordered_pauli_ground.js), [routing controls](experiments/nullity_routing_control.js) |
| SG-009: intention-conditioned Pauli frontiers | [Paper](papers/SG-009.md) | [Experiment](experiments/intentional_frontier.js) |
| SG-010: joint affine observations and whole-state identity | [Paper](papers/SG-010.md) | [Joint observations](experiments/joint_observation.js), [benchmarks](experiments/conjecture_benchmarks.js), [adaptive](experiments/adaptive_checkpoint.js), [graph identity](experiments/graph_identity_checkpoint.js) |
| SG-011: source-qualified adaptive portfolio | Planned in [SG-010, section 8](papers/SG-010.md#8-scope-and-next-frontier) | In development |

## Run

From the repository root, with Node.js:

    node experiments/fourier_observers.js
    node approaches/spectral-grounds/experiments/constraint_ground.js
    node approaches/spectral-grounds/experiments/cut_fusion.js
    node approaches/spectral-grounds/experiments/building_and_cut.js
    node approaches/spectral-grounds/experiments/symbolic_cut_distortion.js
    node approaches/spectral-grounds/experiments/shared_operator_algebra.js
    node approaches/spectral-grounds/experiments/sparse_translation.js
    node approaches/spectral-grounds/experiments/quotient_algebra.js
    node approaches/spectral-grounds/experiments/stabilizer_translation.js
    node approaches/spectral-grounds/experiments/ordered_pauli_ground.js
    node approaches/spectral-grounds/experiments/nullity_routing_control.js
    node approaches/spectral-grounds/experiments/intentional_frontier.js
    node approaches/spectral-grounds/experiments/joint_observation.js
    node approaches/spectral-grounds/experiments/conjecture_benchmarks.js
    node approaches/spectral-grounds/experiments/adaptive_checkpoint.js
    node approaches/spectral-grounds/experiments/graph_identity_checkpoint.js
    node checkpoints/verify_cp001.js

No third-party dependencies. [Evidence](evidence/) contains exact JSON outputs of the SG-002 through SG-010 experiments. A compatible partial assignment is not a globally admitted spectral function.

[Research index](../../RESEARCH_INDEX.md)

Direct conjecture status and benchmark ledger: [CP-001](../../checkpoints/CP-001.md).
