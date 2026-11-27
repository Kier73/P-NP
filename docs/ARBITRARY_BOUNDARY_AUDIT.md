# Boundary audit — 2026-11-25

**Scope:** private `Kier73/P-NP` main at `f0768ed57df038e1199b1db6b0a9c75bfa4dcbbc`. Targeted static review of the root research map, complexity obligations, algorithm-formation source, SPN-009/SFI-001 and MMG-001; **not** an exhaustive file-by-file proof audit or a claim of a fully executed repository suite.

The issue is not that empirical safeguards exist. It is when a provisional engineering allocation masquerades as mathematical structure or makes a viable alternate Ground unreachable.

## Corrected in this audit

| ID | Previously imposed restriction | Change | Evidence / follow-up |
|---|---|---|---|
| D01 | Title-only root README hid the active intention and required readers to discover the index | Give the private laboratory a direct, ambitious research entry point, while retaining precise complexity obligations | [README](../README.md), [doctrine](DISCOVERY_DOCTRINE.md) |
| D02 | The primary “Approaches” table listed only SG-series programs, despite direct-ground, weighted-fiber and matrix-multiplication implementations already existing | Restore all active families to the top-level map and link MMG-001 directly | [research index](../RESEARCH_INDEX.md) |
| C01 | SPN-009 admitted SFI-001 counting only when original CNF `n <= 32`, even though SFI forms a possibly much smaller free-coordinate architecture | Remove the source-variable gate. Admit by observed consensus structure and let SFI's own verified formation decide free dimension and partition feasibility | [language-choice compiler](../approaches/direct-ground-navigation/spectral_phase_navigation/language_choice_sat.py) |
| C02 | SPN-009 rejected more than 32 SFI partitions in both producer and checker, while SFI-001's own `MAX_PARTS` is 128 | Remove the contradictory wrapper ceiling. Reconstruct the source-bound program independently and require every admitted partition; SFI's original finite allocation remains | [SFI](../approaches/direct-ground-navigation/self_forming_sat.py), [regressions](../approaches/direct-ground-navigation/spectral_phase_navigation/test_language_choice_sat.py) |
| C03 | CLI exposed no SFI free-coordinate or partition-size knobs, despite supporting them in `compile_language` | Expose `--sfi-free-cap` and `--sfi-partition-size`, retaining previous defaults | [CLI](../approaches/direct-ground-navigation/spectral_phase_navigation/language_choice_cli.py) |

The code changes do not assert that SFI can realize every source: a formed program still needs valid source equivalence, full partition coverage and independently checked counts. `UNKNOWN` remains distinct from `UNSAT`.

## Open engineering restrictions — candidates for future correction

| ID | Location | Current restriction | Why it deserves investigation | To Do / decisive experiment |
|---|---|---|---|---|
| C04 | [SFI-001](../approaches/direct-ground-navigation/self_forming_sat.py) | `MAX_PARTS=128`, `MAX_SOURCE=4_000_000`, maximum formed free dimension 20, original-source verifier allowance 16 | These are implementation, memory and replay allocations, not properties of SAT | Parameterize with independently enforced verifier budgets; compare symbolic/partitioned counts rather than unrestricted materialization |
| C05 | [SPN-009](../approaches/direct-ground-navigation/spectral_phase_navigation/language_choice_sat.py) | Spectral preflight requires `len(clauses) <= 2500`; heuristic uses `n >= 20` and a pilot of at most 16 DPLL nodes | Fixed syntax-size and selection thresholds can hide a cheaper language on a source family | Select by costed structural diagnostics, with matched holdouts and replays; preserve refusal and total price |
| C06 | [SG-036 formation](../approaches/adaptive-interpreter/src/algorithm_formation.js) | Source admits at most 4096 coordinates / 50000 clauses; proof/miter and source work are subject to fixed laboratory meters | Only the chosen 3-CNF language is part of the stated formulation; fixed source-size ceilings are not general complexity impossibility results | Decouple source validity from experiment allocation; make bounded exploration resumable and qualify claims under each requested meter |
| C07 | [SG-036 formation](../approaches/adaptive-interpreter/src/algorithm_formation.js) | Early gate tests one bounded renamable-Horn family; if excluded, does not dispatch to another backend | A *language-space* obstruction is not a *solution-space* obstruction | Route qualified failures into a second source-preserving exact language within a shared measured allowance |
| C08 | [MMG-001](../approaches/matrix-multiplication-grounds/mm_ground.py) | Expansion ceiling defaults to 2, restarts every 2500 proposals, plus moves near probability 0.012 | These are useful heuristic settings, not an exhaustion of tensor rank representations | Sweep move languages, expansion schedules and symbolic tensor powers; verify whole-tensor identities and strict rank target independently |

### Prioritization

First, make algorithm-forming gates into paid, information-bearing routing signals (C07). Next, test experimentally where structural capacity—not raw source dimension—determines success (C04–C06). On MMG-001, ask whether the representation's move language itself excludes the sought rank reduction (C08).

The intended P=NP and VP=VNP obligations remain unchanged. An implementation that returns `UNKNOWN` is an explicit statement about the present attempt. It is also a request to invent the next computation.
