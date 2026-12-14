# P-NP K3 Ground-Navigation Adapter (`adapters/pnp_k3_bridge.py`)

Zero-dependency Python bridge exposing P-NP's exact SAT / `#SAT` and obstruction-routing engines to **The Virtual Layer** (`VLRouter`, canonical zero-float boundary) and **AlgoSolve** (`RadialCascade` / `InvariantTaxonomy`).

## Mathematical Contract

For a CNF Ground $G(F) = (S, T, O, I, E)$ with solution fiber $W(F) = \{w \in \{0,1\}^n : F(w)=1\}$ and intention $I \in \{\texttt{decision}, \texttt{count}\}$:

$$\mathcal{K}_3(G, I) \in \{\texttt{CERTIFIED\_YES},\; \texttt{CERTIFIED\_NO},\; \texttt{UNKNOWN}\}$$

- **Fail-closed epistemic tiers:** `WITNESS_GROUNDED` for independently verified SAT/UNSAT/exact counts; `REFUSAL_GROUNDED` for explicit `UNKNOWN` refusals (never conflated with `UNSAT`).
- **Canonical zero-float boundary:** `contains_float(receipt) == False`; all timings are integer microseconds (`total_us`) and charged work is an integer vector $C = (C_{\text{form}}, C_{\text{nav}}, C_{\text{verify}}, t_{\mu\text{s}})$.
- **Domain-separated integrity digest:**
  $$\nu = \mathrm{SHA256}\!\left(\text{domain} \parallel \texttt{0x00} \parallel \operatorname{canon}(B_{\setminus\nu})\right)$$

## Backends

1. `spn009` (pure Python, default): Wraps `approaches/direct-ground-navigation/spectral_phase_navigation/language_choice_sat.py` (`source_xor`, `spectral_direct_sum`, `source_formed_interpreter` SFI-001, `factor_frontier`, `source_dpll`, and explicit refusal).
2. `sg037` (optional Node.js bridge for 3-CNF): Wraps `approaches/adaptive-interpreter/src/algorithm_formation.js` (certified renamable-Horn backdoor exclusion gates routing to the composed backend under a shared work meter).

## Tests

```sh
python -m unittest discover -s adapters -p "test_*.py" -v
```
