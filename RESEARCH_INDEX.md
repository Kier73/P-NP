# Research index

The root README is intentionally title-only. This file is the navigational entry point for methods, papers, experiments and verified evidence.

## Foundations

[The Virtual Layer approach to complexity classes](docs/VIRTUAL_LAYER_COMPLEXITY.md) — intention, observation, representation, realization and the resource contracts for P, NP, coNP, VP, VNP and border VP.

## Approaches

| Approach | Current studies | Current direction |
|---|---|---|
| [Spectral Grounds](approaches/spectral-grounds/) | SG-001, SG-002 | Exact constraints on spectral points; rank geometry and observer composition; price-closure navigation |

## Papers and research results

| ID | Manuscript | Result and status |
|---|---|---|
| SG-001 | [Spectral Grounds](docs/SG_001_SPECTRAL_GROUNDS.md) | Sharp Hilbert-observer contraction and rank-metric distortion; analytical proof and finite checks |
| SG-002 | [Witness-checked spectral constraint Grounds](approaches/spectral-grounds/papers/SG-002.md) | Finite exact propagation, general cut-fusion obstruction; analytical proof and executable evidence |
| SG-003 | [Research plan](approaches/spectral-grounds/papers/SG-002.md#6-to-do-sg-003) | Price closure and active observation; in development |

## Organization convention

New methods live in `approaches/<method>/` with an approach README and, as needed, `papers/`, `experiments/`, `evidence/`, `src/`, and `tests/`. Papers use stable study IDs and describe mathematical claims, executable evidence, source references and the next development. Shared theory remains in `docs/`. The initial SG-001 files retain their original paths so earlier links remain valid. Add new studies to the index, rather than expanding the root README.

Research artifacts distinguish theorem derivations, finite exact tests, numerical observations, hypotheses and open work. A counterexample requires verification of premises as well as falsification of the conclusion. Cost comparisons must preserve the computational model and charge the construction and navigation work.

## Verification

Each approach README lists commands. Evidence files are reproducible outputs, not independent proofs of general theorems. The current work concerns the observer geometry used in an algebraic separation claim; no classical P vs NP resolution or counterexample to the external VP/VNP theorem is claimed.
