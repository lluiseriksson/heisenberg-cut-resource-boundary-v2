# The Heisenberg Cut as a Resource Boundary (ARR-2025-1Q29S482V08T1VV0 v2)

Self-contained manuscript, standalone zero-Mathlib Lean 4.36.0 formalization (35 audited theorems), AST-audited zero-float exact rational SymPy verification suite, and separated deterministic numerical campaign for:

> **Lluis Eriksson**, *The Heisenberg Cut as a Resource Boundary: Exact Evanescent Rate Inheritance, Parity-Resolved Coherence Maintenance, and Causal-Window Diagnostics*, AIRR.SCIENCE Record [ARR-2025-1Q29S482V08T1VV0](https://airr.science/papers/ARR-2025-1Q29S482V08T1VV0/) (v2, December 2026).

Companion geometric Zeno-holonomy study: [ARR-2026-0FF03PQCTD89KBTM](https://airr.science/papers/ARR-2026-0FF03PQCTD89KBTM/) (v2).

## Repository Structure

- `paper.pdf`, `paper.tex`, `references.bib`, `paper.txt`, `paper.md`: Stamped publication manuscript and sources.
- `lean/HeisenbergCutResourceBoundary.lean`: Standalone zero-Mathlib Lean 4.36.0 formalization (35 theorems across 6 layers, `-DwarningAsError=true`, `0 sorry`, `0 native_decide`).
- `lean/AuditAxioms.lean`: Axiom audit printing `#print axioms` for all 35 theorems (strictly within `[propext, Classical.choice, Quot.sound]`).
- `src/ast_zero_float_audit.py`: AST auditor enforcing 0 float literals, 0 `float()` calls, and 0 float-library imports in `src/exact_verify.py` and `tests/test_heisenberg_cut.py`.
- `src/exact_verify.py`: Exact `Fraction` / `sympy.Rational` verification across 6 suites writing `data/exact_certificates.json`.
- `tests/test_heisenberg_cut.py`: 8 `pytest -W error` tests verifying AST compliance, all 6 exact suites, and Lean declaration audit integrity.
- `src/numerical_campaign_and_figures.py`: Separated deterministic floating-point eigenvalue validation, `n=3` Fock-space RK4 cross-check (`6.66e-16` max deviation), `N=7` TFIM critical-point & fixed-window controls, and vector PDF figure generation (`figures/`).

## Quick Verification

```bash
# 1. Standalone zero-Mathlib Lean 4.36.0 build + axiom audit
cd lean
lean -DwarningAsError=true -o HeisenbergCutResourceBoundary.olean HeisenbergCutResourceBoundary.lean
LEAN_PATH=. lean -DwarningAsError=true AuditAxioms.lean
cd ..

# 2. AST zero-float audit + exact SymPy verifier + pytest
python src/ast_zero_float_audit.py
python src/exact_verify.py
pytest -W error -v

# 3. Separated deterministic numerical campaign & vector PDF figures
python src/numerical_campaign_and_figures.py
```
