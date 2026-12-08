# Verification Report — ARR-2025-1Q29S482V08T1VV0 (v2)

## 1. Standalone Zero-Mathlib Lean 4.36.0 Formalization

- **Toolchain:** `leanprover/lean4:v4.36.0` (zero external packages, `Init.Grind.Ring` and `Init.Grind.Ordered` only).
- **Files:** `lean/HeisenbergCutResourceBoundary.lean`, `lean/AuditAxioms.lean`.
- **Flags:** `-DwarningAsError=true`.
- **Result:** 35/35 theorems compiled with `0 sorry`, `0 warnings`, `0 native_decide`, and axioms strictly within `[propext, Classical.choice, Quot.sound]`.

## 2. AST Zero-Float Exact Rational & Symbolic Verification

- **Auditor:** `src/ast_zero_float_audit.py` passes with `0` float literals, `0` `float()` calls, and `0` floating-point library imports across `src/exact_verify.py` and `tests/test_heisenberg_cut.py`.
- **Exact Suites:** `src/exact_verify.py` passes 6/6 suites and exports exact rational certificates to `data/exact_certificates.json`:
  1. Exact rational determinants of `lam*I - X_eps` matching `P4*E_{eps-1} + 4*P3*O_{eps-1}` for `eps = 1..6`.
  2. Exact Groebner reduction modulo Vieta confirming rank-1 factorization `lam*C_plus = F_plus*B_R(rm)`, `lam*C_minus = F_minus*B_R(rp)`, and exact Zeno numerator identity (`0` remainder).
  3. Exact symbolic Taylor expansion at `lam = 0` deriving `P_ZM` and exact rational evaluations at `mu=1, w0=1/2, g=3/10` (`gam=2/5`: `2172144/68405`, minimum `gam=2`: `167088/13681`, `gam=20`: `4218972/68405`).
  4. Exact symbolic derivative of `h_2`, rational Taylor interval certificate of the two-sided qubit dephasing sandwich at `(z, r) = (1/5, 3/5)`, and exact 3-level dual-rail Lindbladian (`Gamma_coh = (1/2) kappa`).
  5. Exact Bohr operator-system counterexample `(0, 9/10, 9/5)` vs. clustered Type-I subalgebra `(0, 2/5, 2, 12/5)`.
  6. Exact rational ballistic co-moving-window decay rates (`eps_0 = 20`) and single-site lifetime doubling (`4/9 < 1/2`, `1/4 < 1/2`).
- **Pytest:** `pytest -W error -v` passes 8/8 tests.

## 3. Separated Deterministic Numerical Validation

- `src/numerical_campaign_and_figures.py` confirms:
  - Brute-force `8x8` Fock-space Lindblad RK4 vs. Majorana Lyapunov equation (`n=3`, `dt=0.01`, `200` steps): max deviation `6.66e-16`.
  - Zero-fit analytic `P_inf e^{-2q(omega_b)eps}` and `P_ZM (mu/2)^{2 eps}` vs. exact eigenvalues of `X_eps` across 11 trivial, strong-Zeno, topological, and Majorana zero-mode benchmarks: relative error `8.04e-9` to `3.52e-4`.
  - Exact `N=7` TFIM full-density-matrix RK4 control: co-moving excess slope `0.164/site` (gapped `h=1.5`) vs. `0.237/site` (gapless critical `h=1.0`), confirming withdrawal of co-moving-window proxies.
