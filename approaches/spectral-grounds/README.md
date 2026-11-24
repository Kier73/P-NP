# Spectral Grounds

**Research question:** Can a partially observed spectral function be navigated, reconstructed or excluded using verified tensor relationships, and can the resulting constraints resolve which price geometries are realizable?

## Read in order

| Study | Manuscript | Reproduction |
|---|---|---|
| SG-001: Fourier navigation and Hilbert obstruction | [Paper](../../docs/SG_001_SPECTRAL_GROUNDS.md) | [Experiment](../../experiments/fourier_observers.js) |
| SG-002: finite spectral Ground and cut-fusion obstruction | [Paper](papers/SG-002.md) | [Constraint Ground](experiments/constraint_ground.js), [cut fusion](experiments/cut_fusion.js) |
| SG-003: building geometry and cut-cone obstruction | [Paper](papers/SG-003.md) | [Experiment](experiments/building_and_cut.js) |
| SG-004: tensor-specific price closure | Planned in [SG-003, section 8](papers/SG-003.md#8-to-do-sg-004) | In development |

## Run

From the repository root, with Node.js:

    node experiments/fourier_observers.js
    node approaches/spectral-grounds/experiments/constraint_ground.js
    node approaches/spectral-grounds/experiments/cut_fusion.js
    node approaches/spectral-grounds/experiments/building_and_cut.js

No third-party dependencies. [Evidence](evidence/) contains exact JSON outputs of the SG-002 and SG-003 experiments. A compatible partial assignment is not a globally admitted spectral function.

[Research index](../../RESEARCH_INDEX.md)
