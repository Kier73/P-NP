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
| SG-006: asymptotic shared-algebra preservation | Planned in [SG-005, section 7](papers/SG-005.md#7-scope-and-next-research-question) | In development |

## Run

From the repository root, with Node.js:

    node experiments/fourier_observers.js
    node approaches/spectral-grounds/experiments/constraint_ground.js
    node approaches/spectral-grounds/experiments/cut_fusion.js
    node approaches/spectral-grounds/experiments/building_and_cut.js
    node approaches/spectral-grounds/experiments/symbolic_cut_distortion.js
    node approaches/spectral-grounds/experiments/shared_operator_algebra.js

No third-party dependencies. [Evidence](evidence/) contains exact JSON outputs of the SG-002 through SG-005 experiments. A compatible partial assignment is not a globally admitted spectral function.

[Research index](../../RESEARCH_INDEX.md)
