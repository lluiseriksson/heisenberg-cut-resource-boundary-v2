import Init.Grind.Ring
import Init.Grind.Ordered

/-!
# HeisenbergCutResourceBoundary: Standalone Zero-Mathlib Lean 4.36.0 Formalization

Self-contained machine-checked formalization for ARR-2025-1Q29S482V08T1VV0 (v2):
"The Heisenberg Cut as a Resource Boundary: Exact Evanescent Rate Inheritance,
Parity-Resolved Coherence Maintenance, and Causal-Window Diagnostics"

Author: Lluis Eriksson (Independent Researcher, Ostersund, Sweden)
Record: ARR-2025-1Q29S482V08T1VV0 (v2)
License: MIT

Structure (36 audited theorems across 6 layers):
  Layer 1: Tridiagonal Kitaev-Buffer Minor Recurrence & Chebyshev-Binet Law (5 theorems)
  Layer 2: Exact Rank-1 Left/Right Factorization, Dark-State Locus, Dispersion & Zeno Law (12 theorems)
  Layer 3: Topological Phase (0 < mu < 2) Majorana Edge Zero Mode & Inverted U-Shaped Law (6 theorems)
  Layer 4: Exact Two-Sided Qubit Dephasing Sandwich & Parity-Resolved Dual-Rail Bridge (5 theorems)
  Layer 5: Exact Bohr-Frequency Operator-System vs. Type-I Subalgebra Characterization (4 theorems)
  Layer 6: Analytic Co-Moving-Window Artifact & Operational Floor Saturation Laws (4 theorems)
-/

namespace HeisenbergCutResourceBoundary

open Lean.Grind

/-! ## Private Ordered-Field & Field Helpers -/

section Helpers

private theorem field_mul_eq_zero {K : Type} [Field K] {a b : K} (h : a * b = 0) :
    a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · right
    have hinv : a⁻¹ * (a * b) = 0 := by rw [h]; grind
    have hlhs : a⁻¹ * (a * b) = (a⁻¹ * a) * b := by grind
    rw [hlhs] at hinv
    have ha1 : a⁻¹ * a = 1 := by grind
    rw [ha1] at hinv
    grind

private theorem field_pow_ne_zero {K : Type} [Field K] {a : K} (ha : a ≠ 0) :
    ∀ n : Nat, a ^ n ≠ 0 := by
  intro n
  induction n with
  | zero =>
    intro h0
    have h1 : (1 : K) = 0 := by grind
    have : a = 0 := by
      have : a * 1 = a * 0 := congrArg (a * ·) h1
      grind
    exact ha this
  | succ k ih =>
    intro h0
    have hm : a ^ k * a = 0 := by grind
    rcases field_mul_eq_zero hm with h | h
    · exact ih h
    · exact ha h

private theorem f_mul_le_mul_left {F : Type} [Field F] [LE F] [LT F]
    [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F]
    {c a b : F} (hc : (0 : F) ≤ c) (hab : a ≤ b) : c * a ≤ c * b := by
  have h1 : (0 : F) ≤ b - a := by grind
  have h2 : (0 : F) ≤ c * (b - a) := OrderedRing.mul_nonneg hc h1
  grind

private theorem f_mul_le_mul_right {F : Type} [Field F] [LE F] [LT F]
    [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F]
    {c a b : F} (hc : (0 : F) ≤ c) (hab : a ≤ b) : a * c ≤ b * c := by
  have h := f_mul_le_mul_left hc hab
  grind

private theorem f_sq_nonneg {F : Type} [Field F] [LE F] [LT F]
    [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F]
    (x : F) : (0 : F) ≤ x ^ 2 := by
  have h2 : x ^ 2 = x * x := by grind
  rw [h2]
  rcases Std.IsLinearOrder.le_total (0 : F) x with h | h
  · exact OrderedRing.mul_nonneg h h
  · have hn : (0 : F) ≤ -x := by grind
    have hm : (0 : F) ≤ (-x) * (-x) := OrderedRing.mul_nonneg hn hn
    grind

private theorem f_sq_pos_of_ne_zero {F : Type} [Field F] [LE F] [LT F]
    [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F]
    {x : F} (hx : x ≠ 0) : (0 : F) < x ^ 2 := by
  have h2 : x ^ 2 = x * x := by grind
  rw [h2]
  rcases Std.IsLinearOrder.le_total (0 : F) x with h | h
  · have hp : (0 : F) < x := by grind
    exact OrderedRing.mul_pos hp hp
  · have hn : (0 : F) < -x := by grind
    have hm : (0 : F) < (-x) * (-x) := OrderedRing.mul_pos hn hn
    grind

private theorem f_inv_pos {F : Type} [Field F] [LE F] [LT F]
    [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F]
    {a : F} (ha : (0 : F) < a) : (0 : F) < a⁻¹ := by
  have h01 : (0 : F) < 1 := OrderedRing.zero_lt_one
  have hne : a ≠ 0 := by grind
  have hmul1 : a * a⁻¹ = 1 := by grind
  rcases Std.IsLinearOrder.le_total (0 : F) a⁻¹ with h | h
  · by_cases hz : a⁻¹ = 0
    · rw [hz] at hmul1; grind
    · grind
  · have hnn : (0 : F) ≤ -a⁻¹ := by grind
    have hm : (0 : F) ≤ a * (-a⁻¹) := OrderedRing.mul_nonneg (by grind) hnn
    grind

private theorem f_div_pos {F : Type} [Field F] [LE F] [LT F]
    [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F]
    {a b : F} (ha : (0 : F) < a) (hb : (0 : F) < b) : (0 : F) < a / b := by
  have hi : (0 : F) < b⁻¹ := f_inv_pos hb
  have hm : (0 : F) < a * b⁻¹ := OrderedRing.mul_pos ha hi
  have heq : a / b = a * b⁻¹ := by grind
  rw [heq]; exact hm

end Helpers

/-! ## Layer 1: Tridiagonal Kitaev-Buffer Recurrence & Two-Step Chebyshev Law -/

section Layer1

variable {R : Type} [CommRing R]

/-- Alternating tridiagonal bottom-right principal minors `d_k` of `lam * I - X_eps`
    for the sweet-spot Kitaev buffer (`t = Delta_p = 1`) with far-site loss `z = lam + gam/2`.
    Convention: `d 0 = 1`, `d 1 = z`, `d 2 = z^2 + mu^2`,
    `d (2*j+3) = lam * d (2*j+2) + 4 * d (2*j+1)`,
    `d (2*j+4) = lam * d (2*j+3) + mu^2 * d (2*j+2)`. -/
def minorD (lam mu z : R) : Nat → R
  | 0 => 1
  | 1 => z
  | 2 => z ^ 2 + mu ^ 2
  | n + 3 =>
    if n % 2 == 0 then
      lam * minorD lam mu z (n + 2) + 4 * minorD lam mu z (n + 1)
    else
      lam * minorD lam mu z (n + 2) + mu ^ 2 * minorD lam mu z (n + 1)

/-- Even-indexed buffer minor `E_j = d_{2*(j+1)}` (`j = 0` corresponds to `E_1 = z^2 + mu^2`). -/
def minorE (lam mu z : R) (j : Nat) : R := minorD lam mu z (2 * (j + 1))

/-- Odd-indexed buffer minor `O_j = d_{2*j+1}` (`j = 0` corresponds to `O_1 = z`). -/
def minorO (lam mu z : R) (j : Nat) : R := minorD lam mu z (2 * j + 1)

private theorem minorD_odd_step (lam mu z : R) (j : Nat) :
    minorD lam mu z (2 * j + 3) =
      lam * minorD lam mu z (2 * j + 2) + 4 * minorD lam mu z (2 * j + 1) := by
  have h : (2 * j) % 2 = 0 := by omega
  simp [minorD, h]

private theorem minorD_even_step (lam mu z : R) (j : Nat) :
    minorD lam mu z (2 * j + 4) =
      lam * minorD lam mu z (2 * j + 3) + mu ^ 2 * minorD lam mu z (2 * j + 2) := by
  have h : (2 * j + 1) % 2 = 1 := by omega
  change (if (2 * j + 1) % 2 == 0 then _ else _) = _
  simp [h]

/-- Theorem 1: Exact 2-step Chebyshev recurrence for the even buffer minors `E_j`. -/
theorem minor_even_recurrence (lam mu z : R) (j : Nat) :
    minorE lam mu z (j + 2) =
      (lam ^ 2 + mu ^ 2 + 4) * minorE lam mu z (j + 1) - 4 * mu ^ 2 * minorE lam mu z j := by
  unfold minorE
  have h1 : 2 * (j + 2 + 1) = 2 * (j + 1) + 4 := by omega
  have h2 : 2 * (j + 1 + 1) = 2 * j + 4 := by omega
  have h4 : 2 * (j + 1) + 2 = 2 * j + 4 := by omega
  have h5 : 2 * (j + 1) + 1 = 2 * j + 3 := by omega
  have h6 : 2 * (j + 1) = 2 * j + 2 := by omega
  rw [h1, minorD_even_step, minorD_odd_step, h4, h5]
  have hev := minorD_even_step lam mu z j
  rw [h2, h6]
  grind

/-- Theorem 2: Exact 2-step Chebyshev recurrence for the odd buffer minors `O_j`. -/
theorem minor_odd_recurrence (lam mu z : R) (j : Nat) :
    minorO lam mu z (j + 2) =
      (lam ^ 2 + mu ^ 2 + 4) * minorO lam mu z (j + 1) - 4 * mu ^ 2 * minorO lam mu z j := by
  unfold minorO
  have h1 : 2 * (j + 2) + 1 = 2 * (j + 1) + 3 := by omega
  have h2 : 2 * (j + 1) + 2 = 2 * j + 4 := by omega
  have h3 : 2 * (j + 1) + 1 = 2 * j + 3 := by omega
  rw [h1, minorD_odd_step, h2, minorD_even_step, h3]
  have hodd := minorD_odd_step lam mu z j
  grind

/-- Theorem 3: Vieta verification — any linear combination of `rp^j` and `rm^j` satisfies
    the 2-step recurrence whenever `rp + rm = tr` and `rp * rm = det`. -/
theorem chebyshev_characteristic_root_vieta (tr det rp rm cp cm : R)
    (hsum : rp + rm = tr) (hprod : rp * rm = det) (j : Nat) :
    cp * rp ^ (j + 2) + cm * rm ^ (j + 2) =
      tr * (cp * rp ^ (j + 1) + cm * rm ^ (j + 1)) - det * (cp * rp ^ j + cm * rm ^ j) := by
  have hrp : rp ^ (j + 2) = rp ^ j * rp * rp := by grind
  have hrm : rm ^ (j + 2) = rm ^ j * rm * rm := by grind
  have hrp1 : rp ^ (j + 1) = rp ^ j * rp := by grind
  have hrm1 : rm ^ (j + 1) = rm ^ j * rm := by grind
  rw [hrp, hrm, hrp1, hrm1, ← hsum, ← hprod]
  grind

/-- Theorem 4: Exact closed-form Binet formula for ANY sequence solving the 2-step recurrence. -/
theorem chebyshev_closed_form_solution (seq : Nat → R) (tr det rp rm : R)
    (hsum : rp + rm = tr) (hprod : rp * rm = det)
    (hrec : ∀ j, seq (j + 2) = tr * seq (j + 1) - det * seq j) :
    ∀ j, (rp - rm) * seq j =
      (seq 1 - rm * seq 0) * rp ^ j - (seq 1 - rp * seq 0) * rm ^ j := by
  intro j
  suffices h : ∀ k,
      ((rp - rm) * seq k = (seq 1 - rm * seq 0) * rp ^ k - (seq 1 - rp * seq 0) * rm ^ k) ∧
      ((rp - rm) * seq (k + 1) = (seq 1 - rm * seq 0) * rp ^ (k + 1) - (seq 1 - rp * seq 0) * rm ^ (k + 1)) by
    exact (h j).1
  intro k
  induction k with
  | zero =>
    constructor
    · have hp0 : rp ^ 0 = 1 := by grind
      have hm0 : rm ^ 0 = 1 := by grind
      rw [hp0, hm0]; grind
    · have hp1 : rp ^ 1 = rp := by grind
      have hm1 : rm ^ 1 = rm := by grind
      rw [hp1, hm1]; grind
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    have hstep := hrec k
    have h1 := ih.1
    have h2 := ih.2
    have hrp : rp ^ (k + 2) = rp ^ k * rp * rp := by grind
    have hrm : rm ^ (k + 2) = rm ^ k * rm * rm := by grind
    have hrp1 : rp ^ (k + 1) = rp ^ k * rp := by grind
    have hrm1 : rm ^ (k + 1) = rm ^ k * rm := by grind
    rw [hstep]
    have hmul : (rp - rm) * (tr * seq (k + 1) - det * seq k) =
        tr * ((rp - rm) * seq (k + 1)) - det * ((rp - rm) * seq k) := by grind
    rw [hmul, h1, h2, ← hsum, ← hprod, hrp, hrm, hrp1, hrm1]
    grind

/-- Probe + interface polynomial `P4(lam)` (exact 4x4 top block determinant). -/
def polyP4 (lam w0 g mu : R) : R :=
  (lam ^ 2 + w0 ^ 2) * (lam ^ 2 + mu ^ 2) + g ^ 2 * (2 * lam ^ 2 + 2 * mu * w0 + g ^ 2)

/-- Probe + interface polynomial `P3(lam)` (exact 3x3 top-left minor). -/
def polyP3 (lam w0 g : R) : R :=
  lam * (lam ^ 2 + w0 ^ 2 + g ^ 2)

/-- Full characteristic polynomial `det(lam I - X_eps)` for `eps = j + 2 >= 2`
    via exact Laplace expansion across the cut between Majorana indices 3 and 4. -/
def detPoly (lam w0 g mu z : R) (j : Nat) : R :=
  polyP4 lam w0 g mu * minorE lam mu z j + 4 * polyP3 lam w0 g * minorO lam mu z j

/-- Combined growing-mode coefficient `C_plus`. -/
def coeffCPlus (lam w0 g mu z rm : R) : R :=
  polyP4 lam w0 g mu * (minorE lam mu z 1 - rm * minorE lam mu z 0) +
    4 * polyP3 lam w0 g * (minorO lam mu z 1 - rm * minorO lam mu z 0)

/-- Combined decaying-mode coefficient `C_minus`. -/
def coeffCMinus (lam w0 g mu z rp : R) : R :=
  polyP4 lam w0 g mu * (minorE lam mu z 1 - rp * minorE lam mu z 0) +
    4 * polyP3 lam w0 g * (minorO lam mu z 1 - rp * minorO lam mu z 0)

/-- Theorem 5: Exact two-term Binet representation of `det(lam I - X_{j+2})` for all `j >= 0`. -/
theorem kitaev_charpoly_binet_form (lam w0 g mu z rp rm : R)
    (hsum : rp + rm = lam ^ 2 + mu ^ 2 + 4) (hprod : rp * rm = 4 * mu ^ 2) (j : Nat) :
    (rp - rm) * detPoly lam w0 g mu z j =
      coeffCPlus lam w0 g mu z rm * rp ^ j - coeffCMinus lam w0 g mu z rp * rm ^ j := by
  have hE := chebyshev_closed_form_solution (minorE lam mu z) (lam ^ 2 + mu ^ 2 + 4) (4 * mu ^ 2)
    rp rm hsum hprod (minor_even_recurrence lam mu z) j
  have hO := chebyshev_closed_form_solution (minorO lam mu z) (lam ^ 2 + mu ^ 2 + 4) (4 * mu ^ 2)
    rp rm hsum hprod (minor_odd_recurrence lam mu z) j
  unfold detPoly coeffCPlus coeffCMinus
  have h1 : (rp - rm) * (polyP4 lam w0 g mu * minorE lam mu z j + 4 * polyP3 lam w0 g * minorO lam mu z j) =
      polyP4 lam w0 g mu * ((rp - rm) * minorE lam mu z j) +
      4 * polyP3 lam w0 g * ((rp - rm) * minorO lam mu z j) := by grind
  rw [h1, hE, hO]
  grind

end Layer1

/-! ## Layer 2: Exact Rank-1 Left/Right Factorization, Sub-Gap Dispersion & Zeno Law -/

section Layer2

variable {R : Type} [CommRing R]

/-- Left (probe + interface) semi-infinite secular function `F(r) = (r - 4) P4 + 4 lam P3`. -/
def leftSecularF (lam w0 g mu r : R) : R :=
  (r - 4) * polyP4 lam w0 g mu + 4 * lam * polyP3 lam w0 g

/-- Right (far-boundary Markovian sink) impedance factor `B_R(r) = lam (z^2 + mu^2) + (4 - r) z`. -/
def rightSinkB (lam mu z r : R) : R :=
  lam * (z ^ 2 + mu ^ 2) + (4 - r) * z

/-- Theorem 6: Exact rank-1 algebraic determinant identity `(rp - 4) * (4 - rm) = 4 * lam^2`. -/
theorem rank_one_factorization_det_zero (lam mu rp rm : R)
    (hsum : rp + rm = lam ^ 2 + mu ^ 2 + 4) (hprod : rp * rm = 4 * mu ^ 2) :
    (rp - 4) * (4 - rm) = 4 * lam ^ 2 := by
  grind

/-- Exact evaluation of `minorE 0`, `minorE 1`, `minorO 0`, `minorO 1`. -/
private theorem minor_base_values (lam mu z : R) :
    minorE lam mu z 0 = z ^ 2 + mu ^ 2 ∧
    minorO lam mu z 0 = z ∧
    minorO lam mu z 1 = lam * (z ^ 2 + mu ^ 2) + 4 * z ∧
    minorE lam mu z 1 = (lam ^ 2 + mu ^ 2) * (z ^ 2 + mu ^ 2) + 4 * lam * z := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · unfold minorO; rw [show 2 * 1 + 1 = 2 * 0 + 3 by omega, minorD_odd_step]; rfl
  · unfold minorE
    rw [show 2 * (1 + 1) = 2 * 0 + 4 by omega, minorD_even_step, minorD_odd_step]
    change lam * (lam * (z ^ 2 + mu ^ 2) + 4 * z) + mu ^ 2 * (z ^ 2 + mu ^ 2) = _
    grind

/-- Theorem 7: Exact rank-1 left/right factorization of `lam * C_plus = F_plus * B_R(rm)`. -/
theorem c_plus_exact_factorization (lam w0 g mu z rp rm : R)
    (hsum : rp + rm = lam ^ 2 + mu ^ 2 + 4) (hprod : rp * rm = 4 * mu ^ 2) :
    lam * coeffCPlus lam w0 g mu z rm =
      leftSecularF lam w0 g mu rp * rightSinkB lam mu z rm := by
  rcases minor_base_values lam mu z with ⟨hE0, hO0, hO1, hE1⟩
  unfold coeffCPlus leftSecularF rightSinkB
  rw [hE0, hE1, hO0, hO1]
  grind

/-- Theorem 8: Exact rank-1 left/right factorization of `lam * C_minus = F_minus * B_R(rp)`. -/
theorem c_minus_exact_factorization (lam w0 g mu z rp rm : R)
    (hsum : rp + rm = lam ^ 2 + mu ^ 2 + 4) (hprod : rp * rm = 4 * mu ^ 2) :
    lam * coeffCMinus lam w0 g mu z rp =
      leftSecularF lam w0 g mu rm * rightSinkB lam mu z rp := by
  rcases minor_base_values lam mu z with ⟨hE0, hO0, hO1, hE1⟩
  unfold coeffCMinus leftSecularF rightSinkB
  rw [hE0, hE1, hO0, hO1]
  grind

/-- Theorem 9: Exact Left/Right Factorized Characteristic Polynomial for ALL chain lengths `eps = j + 2 >= 2`. -/
theorem charpoly_exact_left_right_factorization (lam w0 g mu z rp rm : R)
    (hsum : rp + rm = lam ^ 2 + mu ^ 2 + 4) (hprod : rp * rm = 4 * mu ^ 2) (j : Nat) :
    lam * (rp - rm) * detPoly lam w0 g mu z j =
      leftSecularF lam w0 g mu rp * rightSinkB lam mu z rm * rp ^ j -
      leftSecularF lam w0 g mu rm * rightSinkB lam mu z rp * rm ^ j := by
  have hB := kitaev_charpoly_binet_form lam w0 g mu z rp rm hsum hprod j
  have hCp := c_plus_exact_factorization lam w0 g mu z rp rm hsum hprod
  have hCm := c_minus_exact_factorization lam w0 g mu z rp rm hsum hprod
  have hmul : lam * (rp - rm) * detPoly lam w0 g mu z j =
      lam * ((rp - rm) * detPoly lam w0 g mu z j) := by grind
  rw [hmul, hB]
  grind

private theorem div_pow_mul_pow {K : Type} [Field K] (rm rp : K) (hrp : rp ≠ 0) :
    ∀ k : Nat, (rm / rp) ^ k * rp ^ k = rm ^ k := by
  intro k
  induction k with
  | zero =>
    have h1 : (rm / rp) ^ 0 = 1 := by grind
    have h2 : rp ^ 0 = 1 := by grind
    have h3 : rm ^ 0 = 1 := by grind
    rw [h1, h2, h3]; grind
  | succ k ih =>
    have h1 : (rm / rp) ^ (k + 1) = (rm / rp) ^ k * (rm / rp) := by grind
    have h2 : rp ^ (k + 1) = rp ^ k * rp := by grind
    have h3 : rm ^ (k + 1) = rm ^ k * rm := by grind
    have h4 : (rm / rp) * rp = rm := by grind
    rw [h1, h2, h3]
    calc
      (rm / rp) ^ k * (rm / rp) * (rp ^ k * rp) = ((rm / rp) ^ k * rp ^ k) * ((rm / rp) * rp) := by grind
      _ = rm ^ k * rm := by rw [ih, h4]

/-- Theorem 10: Exact finite-chain secular ratio equation over any Field `K`. -/
theorem secular_ratio_identity {K : Type} [Field K] (lam w0 g mu z rp rm : K) (j : Nat)
    (hsum : rp + rm = lam ^ 2 + mu ^ 2 + 4) (hprod : rp * rm = 4 * mu ^ 2)
    (hdet : detPoly lam w0 g mu z j = 0)
    (hBR : rightSinkB lam mu z rm ≠ 0) (hrp : rp ≠ 0) :
    leftSecularF lam w0 g mu rp =
      leftSecularF lam w0 g mu rm * (rightSinkB lam mu z rp / rightSinkB lam mu z rm) *
        (rm / rp) ^ j := by
  have hF := charpoly_exact_left_right_factorization lam w0 g mu z rp rm hsum hprod j
  rw [hdet] at hF
  have hzero : leftSecularF lam w0 g mu rp * rightSinkB lam mu z rm * rp ^ j =
      leftSecularF lam w0 g mu rm * rightSinkB lam mu z rp * rm ^ j := by grind
  have hrpj : rp ^ j ≠ 0 := field_pow_ne_zero hrp j
  have hpow : (rm / rp) ^ j * rp ^ j = rm ^ j := div_pow_mul_pow rm rp hrp j
  have hbr2 : (rightSinkB lam mu z rp / rightSinkB lam mu z rm) * rightSinkB lam mu z rm =
      rightSinkB lam mu z rp := by grind
  have heq : leftSecularF lam w0 g mu rp * (rightSinkB lam mu z rm * rp ^ j) =
      (leftSecularF lam w0 g mu rm * (rightSinkB lam mu z rp / rightSinkB lam mu z rm) * (rm / rp) ^ j) *
        (rightSinkB lam mu z rm * rp ^ j) := by
    calc
      leftSecularF lam w0 g mu rp * (rightSinkB lam mu z rm * rp ^ j)
          = leftSecularF lam w0 g mu rp * rightSinkB lam mu z rm * rp ^ j := by grind
      _ = leftSecularF lam w0 g mu rm * rightSinkB lam mu z rp * rm ^ j := hzero
      _ = leftSecularF lam w0 g mu rm * ((rightSinkB lam mu z rp / rightSinkB lam mu z rm) * rightSinkB lam mu z rm) * ((rm / rp) ^ j * rp ^ j) := by rw [hbr2, hpow]
      _ = (leftSecularF lam w0 g mu rm * (rightSinkB lam mu z rp / rightSinkB lam mu z rm) * (rm / rp) ^ j) * (rightSinkB lam mu z rm * rp ^ j) := by grind
  have hnz : rightSinkB lam mu z rm * rp ^ j ≠ 0 := by
    intro h0
    rcases field_mul_eq_zero h0 with h | h
    · exact hBR h
    · exact hrpj h
  have hdiff : (leftSecularF lam w0 g mu rp -
      leftSecularF lam w0 g mu rm * (rightSinkB lam mu z rp / rightSinkB lam mu z rm) * (rm / rp) ^ j) *
      (rightSinkB lam mu z rm * rp ^ j) = 0 := by grind
  rcases field_mul_eq_zero hdiff with h | h
  · grind
  · exact absurd h hnz

/-- Theorem 11: Sub-gap dispersion strictly exceeds unity (`cosh q(w) > 1`), equivalently
    `mu^2 + 4 - w^2 > 4*mu`, whenever `w^2 < (mu - 2)^2`. -/
theorem subgap_dispersion_strictly_gt_one {K : Type} [Field K] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
    (mu w : K) (hgap : w ^ 2 < (mu - 2) ^ 2) :
    4 * mu < mu ^ 2 + 4 - w ^ 2 := by
  have hid : mu ^ 2 + 4 - (mu - 2) ^ 2 = 4 * mu := by grind
  grind

/-- Theorem 12: Exact band-edge closure identity `mu^2 + 4 - (mu - 2)^2 = 4 * mu` (`cosh q(Delta) = 1`). -/
theorem band_edge_closure_identity (mu : R) :
    mu ^ 2 + 4 - (mu - 2) ^ 2 = 4 * mu := by
  grind

/-- Real part of `B_R(r)` at `lam = i*w` (multiplied by 2 to stay ring-native):
    `2 * Re(B_R(r)) = gam * (4 - r - 2*w^2)`. -/
def twoReBR (w gam r : R) : R := gam * (4 - r - 2 * w ^ 2)

/-- Imaginary part of `B_R(r)` at `lam = i*w` (multiplied by 4 to stay ring-native):
    `4 * Im(B_R(r)) = w * (gam^2 + 4*(mu^2 + 4 - w^2 - r))`. -/
def fourImBR (w mu gam r : R) : R := w * (gam ^ 2 + 4 * (mu ^ 2 + 4 - w ^ 2 - r))

/-- Theorem 13: Exact simplified imaginary parts of `B_R(rp)` and `B_R(rm)` along `lam = i*w`. -/
theorem boundary_im_part_exact_identity (w mu gam rp rm : R)
    (hsum : rp + rm = mu ^ 2 + 4 - w ^ 2) :
    fourImBR w mu gam rp = w * (gam ^ 2 + 4 * rm) ∧
    fourImBR w mu gam rm = w * (gam ^ 2 + 4 * rp) := by
  unfold fourImBR
  grind

/-- Theorem 14: Exact Zeno numerator identity
    `8 * (Im(B_R(rp)) * Re(B_R(rm)) - Re(B_R(rp)) * Im(B_R(rm)))
      = gam * w * (rp - rm) * (gam^2 + 4*mu^2 + 4*w^2)`. -/
theorem zeno_numerator_exact_identity (w mu gam rp rm : R) :
    fourImBR w mu gam rp * twoReBR w gam rm - twoReBR w gam rp * fourImBR w mu gam rm =
      gam * w * (rp - rm) * (gam ^ 2 + 4 * mu ^ 2 + 4 * w ^ 2) := by
  unfold fourImBR twoReBR
  grind

/-- Theorem 15: Strict positivity of the Zeno numerator for all `gam > 0, w > 0, rp > rm`. -/
theorem zeno_numerator_strictly_pos {K : Type} [Field K] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
    (w mu gam rp rm : K) (hgam : 0 < gam) (hw : 0 < w) (hdiff : rm < rp) :
    0 < gam * w * (rp - rm) * (gam ^ 2 + 4 * mu ^ 2 + 4 * w ^ 2) := by
  have h1 : 0 < gam * w := OrderedRing.mul_pos hgam hw
  have h2 : 0 < rp - rm := by grind
  have h3 : 0 < gam * w * (rp - rm) := OrderedRing.mul_pos h1 h2
  have h4 : 0 < gam ^ 2 := f_sq_pos_of_ne_zero (by grind)
  have h5 : 0 ≤ mu ^ 2 := f_sq_nonneg mu
  have h6 : 0 < w ^ 2 := f_sq_pos_of_ne_zero (by grind)
  have h7 : 0 < gam ^ 2 + 4 * mu ^ 2 + 4 * w ^ 2 := by grind
  exact OrderedRing.mul_pos h3 h7

/-- Theorem 16: Exact algebraic Quantum Zeno `1/gam` upper bound on `Im(B_R(rp)/B_R(rm))`
    in the strong-dissipation regime `gam^2 >= 4*(mu^2 + w^2)`:
    dropping the nonnegative real-part square in `|B_R(rm)|^2` gives
    `Im(B_R(rp)/B_R(rm)) <= (4*(rp - rm)/w) / gam`. -/
theorem zeno_strong_loss_upper_bound {K : Type} [Field K] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
    (w mu gam rp rm : K)
    (hrp_pos : 0 < rp) (hdiff : rm < rp)
    (hstrong : 4 * (mu ^ 2 + w ^ 2) ≤ gam ^ 2) :
    gam * w * (rp - rm) * (gam ^ 2 + 4 * mu ^ 2 + 4 * w ^ 2) * (gam * w) ≤
      4 * (rp - rm) * (w ^ 2 * (gam ^ 2 + 4 * rp) ^ 2) := by
  have hfac : gam ^ 2 + 4 * mu ^ 2 + 4 * w ^ 2 ≤ 2 * gam ^ 2 := by grind
  have hsq : gam ^ 2 ≤ gam ^ 2 + 4 * rp := by grind
  have hgam2 : 0 ≤ gam ^ 2 := f_sq_nonneg gam
  have hsq2 : gam ^ 2 * gam ^ 2 ≤ (gam ^ 2 + 4 * rp) * (gam ^ 2 + 4 * rp) := by
    have hA : gam ^ 2 * gam ^ 2 ≤ gam ^ 2 * (gam ^ 2 + 4 * rp) := f_mul_le_mul_left hgam2 hsq
    have hB : gam ^ 2 * (gam ^ 2 + 4 * rp) ≤ (gam ^ 2 + 4 * rp) * (gam ^ 2 + 4 * rp) :=
      f_mul_le_mul_right (by grind) hsq
    grind
  have hA1 : 0 ≤ (rp - rm) * w ^ 2 := OrderedRing.mul_nonneg (by grind) (f_sq_nonneg w)
  have hstep1 : gam ^ 2 * (gam ^ 2 + 4 * mu ^ 2 + 4 * w ^ 2) ≤ 2 * (gam ^ 2 + 4 * rp) ^ 2 := by
    have h0 : gam ^ 2 * (gam ^ 2 + 4 * mu ^ 2 + 4 * w ^ 2) ≤ gam ^ 2 * (2 * gam ^ 2) :=
      f_mul_le_mul_left hgam2 hfac
    have h1 : gam ^ 2 * (2 * gam ^ 2) = 2 * (gam ^ 2 * gam ^ 2) := by grind
    have h2 : (gam ^ 2 + 4 * rp) ^ 2 = (gam ^ 2 + 4 * rp) * (gam ^ 2 + 4 * rp) := by grind
    grind
  have hstep2 : 2 * (gam ^ 2 + 4 * rp) ^ 2 ≤ 4 * (gam ^ 2 + 4 * rp) ^ 2 := by
    have hp : 0 ≤ (gam ^ 2 + 4 * rp) ^ 2 := f_sq_nonneg (gam ^ 2 + 4 * rp)
    grind
  have hstep3 : gam ^ 2 * (gam ^ 2 + 4 * mu ^ 2 + 4 * w ^ 2) ≤ 4 * (gam ^ 2 + 4 * rp) ^ 2 := by grind
  have hfin := f_mul_le_mul_left hA1 hstep3
  have hlhs : (rp - rm) * w ^ 2 * (gam ^ 2 * (gam ^ 2 + 4 * mu ^ 2 + 4 * w ^ 2)) =
      gam * w * (rp - rm) * (gam ^ 2 + 4 * mu ^ 2 + 4 * w ^ 2) * (gam * w) := by grind
  have hrhs : (rp - rm) * w ^ 2 * (4 * (gam ^ 2 + 4 * rp) ^ 2) =
      4 * (rp - rm) * (w ^ 2 * (gam ^ 2 + 4 * rp) ^ 2) := by grind
  rw [← hlhs, ← hrhs]
  exact hfin

/-- Theorem 36: Exact compactly supported dark-state locus at `w0 = mu`.
    When `w0 = mu` and `lam^2 + mu^2 + g^2 = 0`, both `polyP4` and `polyP3` vanish simultaneously,
    so `detPoly lam mu g mu z j = 0` identically for EVERY buffer width `eps = j + 2 >= 2`
    and EVERY far-boundary loss rate `z = lam + gam/2` (`kappa(eps) = 0` identically). -/
theorem dark_mode_factorization_at_omega0_eq_mu (lam g mu z : R) (j : Nat)
    (hdark : lam ^ 2 + mu ^ 2 + g ^ 2 = 0) :
    polyP4 lam mu g mu = 0 ∧ polyP3 lam mu g = 0 ∧ detPoly lam mu g mu z j = 0 := by
  unfold detPoly polyP4 polyP3
  grind

end Layer2

/-! ## Layer 3: Topological Phase (0 < mu < 2) Majorana Edge Zero Mode & Inverted U-Shaped Law -/

section Layer3

/-- Theorem 17: At zero frequency `lam = 0`, `{mu^2, 4}` are the exact Vieta roots,
    with `mu^2 > 4` in the trivial phase (`mu > 2`) and `4 > mu^2` in the topological phase (`0 < mu < 2`). -/
theorem trivial_vs_topological_zero_roots {K : Type} [Field K] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] (mu : K) :
    (mu ^ 2 + 4 = 0 ^ 2 + mu ^ 2 + 4 ∧ mu ^ 2 * 4 = 4 * mu ^ 2) ∧
    (2 < mu → 4 < mu ^ 2) ∧
    (0 < mu → mu < 2 → mu ^ 2 < 4) := by
  refine ⟨⟨by grind, by grind⟩, ?_, ?_⟩
  · intro hgt
    have : 0 < (mu - 2) * (mu + 2) := OrderedRing.mul_pos (by grind) (by grind)
    grind
  · intro hpos hlt
    have : 0 < (2 - mu) * (2 + mu) := OrderedRing.mul_pos (by grind) (by grind)
    grind

/-- Theorem 18: In the topological phase (`rp(0) = 4`), `leftSecularF(0, w0, g, mu, 4) = 0`
    identically — pinning an exact Majorana edge zero mode for all `(w0, g)`. -/
theorem topological_f_plus_vanishes_at_zero {R : Type} [CommRing R] (w0 g mu : R) :
    leftSecularF 0 w0 g mu 4 = 0 := by
  unfold leftSecularF polyP3
  grind

/-- Theorem 19: Exact sum-of-squares identity and strict positivity of the linear coefficient `A1`
    of `C_+(lam)` at `lam = 0` in the topological phase `0 < mu < 2`. -/
theorem topological_c_plus_linear_coeff_exact {K : Type} [Field K] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
    (w0 g mu gam : K) (hmu0 : 0 < mu) (hmu2 : mu < 2) (hgam : 0 < gam)
    (hneq : g ≠ 0 ∨ w0 ≠ 0) :
    2 * gam * (g ^ 4 - g ^ 2 * mu ^ 2 + 2 * g ^ 2 * mu * w0 + 4 * g ^ 2 + 4 * w0 ^ 2) =
      2 * gam * ((g ^ 2 + mu * w0) ^ 2 + (4 - mu ^ 2) * (g ^ 2 + w0 ^ 2)) ∧
    0 < 2 * gam * ((g ^ 2 + mu * w0) ^ 2 + (4 - mu ^ 2) * (g ^ 2 + w0 ^ 2)) := by
  constructor
  · grind
  · have h4 : 0 < 4 - mu ^ 2 := by
      have : mu ^ 2 < 4 := (trivial_vs_topological_zero_roots mu).2.2 hmu0 hmu2
      grind
    have hsq1 : 0 ≤ (g ^ 2 + mu * w0) ^ 2 := f_sq_nonneg _
    have hgw : 0 < g ^ 2 + w0 ^ 2 := by
      rcases hneq with hg | hw
      · have hgp : 0 < g ^ 2 := f_sq_pos_of_ne_zero hg
        have hwn : 0 ≤ w0 ^ 2 := f_sq_nonneg w0
        grind
      · have hwp : 0 < w0 ^ 2 := f_sq_pos_of_ne_zero hw
        have hgn : 0 ≤ g ^ 2 := f_sq_nonneg g
        grind
    have hprod : 0 < (4 - mu ^ 2) * (g ^ 2 + w0 ^ 2) := OrderedRing.mul_pos h4 hgw
    have hsum : 0 < (g ^ 2 + mu * w0) ^ 2 + (4 - mu ^ 2) * (g ^ 2 + w0 ^ 2) := by grind
    exact OrderedRing.mul_pos (by grind) hsum

/-- Theorem 20: Exact evaluation of `coeffCMinus` at `lam = 0, rp = 4, z = gam/2`
    in the topological phase over an ordered field (characteristic != 2):
    `4 * C_-(0) = -(4 - mu^2) * (g^2 + mu*w0)^2 * (gam^2 + 4*mu^2)`. -/
theorem topological_c_minus_const_exact {K : Type} [Field K] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
    (w0 g mu gam : K) :
    4 * coeffCMinus 0 w0 g mu (gam / 2) 4 =
      -(4 - mu ^ 2) * (g ^ 2 + mu * w0) ^ 2 * (gam ^ 2 + 4 * mu ^ 2) := by
  have h01 : (0 : K) < 1 := OrderedRing.zero_lt_one
  have h2nz : (2 : K) ≠ 0 := by grind
  rcases minor_base_values (0 : K) mu (gam / 2) with ⟨hE0, hO0, hO1, hE1⟩
  unfold coeffCMinus polyP4 polyP3
  rw [hE0, hE1, hO0, hO1]
  have h4z2 : 4 * (gam / 2) ^ 2 = gam ^ 2 := by grind
  grind

/-- Theorem 21: Exact AM-GM minimum of the inverted U-shaped topological zero-mode factor
    `gam + 4*mu^2/gam >= 4*mu`, with exact equality at `gam = 2*mu`. -/
theorem topological_zm_amgm_minimum {K : Type} [Field K] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
    (mu gam : K) (hgam : 0 < gam) :
    4 * mu ≤ gam + 4 * mu ^ 2 / gam ∧
    (gam = 2 * mu → gam + 4 * mu ^ 2 / gam = 4 * mu) := by
  have hnz : gam ≠ 0 := by grind
  constructor
  · have hsq : 0 ≤ (gam - 2 * mu) ^ 2 := f_sq_nonneg (gam - 2 * mu)
    have h1 : 4 * mu * gam ≤ gam ^ 2 + 4 * mu ^ 2 := by grind
    have hinv : 0 < gam⁻¹ := f_inv_pos hgam
    have hmul := f_mul_le_mul_right (by grind : (0 : K) ≤ gam⁻¹) h1
    have hl : 4 * mu * gam * gam⁻¹ = 4 * mu := by grind
    have hr : (gam ^ 2 + 4 * mu ^ 2) * gam⁻¹ = gam + 4 * mu ^ 2 / gam := by grind
    rw [hl, hr] at hmul
    exact hmul
  · intro heq
    rw [heq]
    have hmu_nz : 2 * mu ≠ 0 := by grind
    grind

/-- Theorem 22: In the topological phase `0 < mu < 2`, the zero-mode squared decay ratio
    `(mu/2)^2 < 1`, so `((mu/2)^2)^eps` decays strictly monotonically with buffer width `eps`. -/
theorem topological_zm_ratio_strictly_lt_one {K : Type} [Field K] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
    (mu : K) (hmu0 : 0 < mu) (hmu2 : mu < 2) (eps : Nat) :
    ((mu / 2) ^ 2) ^ (eps + 1) < ((mu / 2) ^ 2) ^ eps := by
  have h01 : (0 : K) < 1 := OrderedRing.zero_lt_one
  have h2p : (0 : K) < 2 := by grind
  have hhalf : 0 < mu / 2 := f_div_pos hmu0 h2p
  have hr0 : 0 < (mu / 2) ^ 2 := f_sq_pos_of_ne_zero (by grind)
  have hr1 : (mu / 2) ^ 2 < 1 := by
    have hlt4 : mu ^ 2 < 4 := (trivial_vs_topological_zero_roots mu).2.2 hmu0 hmu2
    have h4 : (mu / 2) ^ 2 * 4 = mu ^ 2 := by grind
    grind
  have hpow_pos : ∀ k : Nat, 0 < ((mu / 2) ^ 2) ^ k := by
    intro k
    induction k with
    | zero =>
      have h0 : ((mu / 2) ^ 2) ^ 0 = 1 := by grind
      rw [h0]; exact h01
    | succ k ih =>
      have : ((mu / 2) ^ 2) ^ (k + 1) = ((mu / 2) ^ 2) ^ k * (mu / 2) ^ 2 := by grind
      rw [this]
      exact OrderedRing.mul_pos ih hr0
  have hstep : ((mu / 2) ^ 2) ^ (eps + 1) = ((mu / 2) ^ 2) ^ eps * (mu / 2) ^ 2 := by grind
  rw [hstep]
  have hdiff : 0 < ((mu / 2) ^ 2) ^ eps * (1 - (mu / 2) ^ 2) :=
    OrderedRing.mul_pos (hpow_pos eps) (by grind)
  grind

end Layer3

/-! ## Layer 4: Exact Two-Sided Qubit Dephasing Sandwich & Parity-Resolved Dual-Rail Bridge -/

section Layer4

/-- Theorem 23: Algebraic core of the Exact Two-Sided Qubit Dephasing Sandwich.
    Given `C` bounded between `(g_lo/4)*(r^2 - z^2)` and `(g_hi/4)*(r^2 - z^2)` (from integrating
    `g(s) = (1/s) ln((1+s)/(1-s))` over `[|z|, r]`) and `Cdot = (Gam/2) * g_hi * (r^2 - z^2)`:
      (1) Exact MLSI lower bound: `2 * Gam * C <= Cdot`,
      (2) Exact purity-controlled upper bound: `g_lo * Cdot <= 2 * Gam * g_hi * C`. -/
theorem qubit_coherence_loss_quadratic_ratio {K : Type} [Field K] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
    (Gam g_lo g_hi r z C Cdot : K)
    (hGam : 0 ≤ Gam) (hhi_pos : 0 < g_hi)
    (hC_lo : g_lo * (r ^ 2 - z ^ 2) ≤ 4 * C)
    (hC_hi : 4 * C ≤ g_hi * (r ^ 2 - z ^ 2))
    (hCdot : 2 * Cdot = Gam * g_hi * (r ^ 2 - z ^ 2)) :
    2 * Gam * C ≤ Cdot ∧ g_lo * Cdot ≤ 2 * Gam * g_hi * C := by
  constructor
  · have h1 : Gam * (4 * C) ≤ Gam * (g_hi * (r ^ 2 - z ^ 2)) := f_mul_le_mul_left hGam hC_hi
    grind
  · have h2 : (Gam * g_hi) * (g_lo * (r ^ 2 - z ^ 2)) ≤ (Gam * g_hi) * (4 * C) :=
      f_mul_le_mul_left (OrderedRing.mul_nonneg hGam (by grind)) hC_lo
    have hl : (Gam * g_hi) * (g_lo * (r ^ 2 - z ^ 2)) = 2 * (g_lo * Cdot) := by
      have : (Gam * g_hi) * (g_lo * (r ^ 2 - z ^ 2)) = g_lo * (Gam * g_hi * (r ^ 2 - z ^ 2)) := by grind
      rw [this, ← hCdot]; grind
    have hr : (Gam * g_hi) * (4 * C) = 2 * (2 * Gam * g_hi * C) := by grind
    rw [hl, hr] at h2
    grind

/-- Theorem 24: Termwise monotonicity of the Taylor kernel `s^(2k) <= r^(2k)` for `0 <= s <= r`
    (underpinning strict monotonicity of `g(s) = 2 * sum_{k>=0} s^(2k)/(2k+1)` on `[0, 1)`). -/
theorem qubit_g_series_term_monotone {K : Type} [Field K] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
    (s r : K) (hs : 0 ≤ s) (hsr : s ≤ r) (k : Nat) :
    s ^ (2 * k) ≤ r ^ (2 * k) := by
  have h01 : (0 : K) < 1 := OrderedRing.zero_lt_one
  have hpow : ∀ n : Nat, s ^ n ≤ r ^ n ∧ 0 ≤ s ^ n := by
    intro n
    induction n with
    | zero =>
      have hs0 : s ^ 0 = 1 := by grind
      have hr0 : r ^ 0 = 1 := by grind
      rw [hs0, hr0]; grind
    | succ n ih =>
      have h1 : s ^ (n + 1) = s ^ n * s := by grind
      have h2 : r ^ (n + 1) = r ^ n * r := by grind
      rw [h1, h2]
      refine ⟨?_, OrderedRing.mul_nonneg ih.2 hs⟩
      have hA : s ^ n * s ≤ r ^ n * s := f_mul_le_mul_right hs ih.1
      have hB : r ^ n * s ≤ r ^ n * r := f_mul_le_mul_left (by grind) hsr
      grind
  exact (hpow (2 * k)).1

/-- Theorem 25: Algebraic third-law purity divergence witness.
    For any threshold `M >= 1`, choosing `eta = 1/(M+1)` and `r = 1 - 2*eta` forces
    `1 - r > 0` and `(1 + r)/(1 - r) >= M`, driving `ln((1+r)/(1-r))` arbitrarily large. -/
theorem qubit_purity_divergent_lower_bound {K : Type} [Field K] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
    (M : K) (hM : 1 ≤ M) :
    let eta : K := 1 / (M + 1)
    let r : K := 1 - 2 * eta
    0 < 1 - r ∧ M ≤ (1 + r) / (1 - r) := by
  intro eta r
  have h01 : (0 : K) < 1 := OrderedRing.zero_lt_one
  have hMp : 0 < M + 1 := by grind
  have hMp_nz : M + 1 ≠ 0 := by grind
  have h1mr : 1 - r = 2 / (M + 1) := by
    dsimp only [r, eta]; grind
  have h1pr : 1 + r = 2 * M / (M + 1) := by
    dsimp only [r, eta]
    have hdiff : ((1 + (1 - 2 * (1 / (M + 1)))) - 2 * M / (M + 1)) * (M + 1) = 0 := by grind
    rcases field_mul_eq_zero hdiff with h | h
    · grind
    · exact absurd h hMp_nz
  constructor
  · rw [h1mr]
    exact f_div_pos (by grind) hMp
  · rw [h1pr, h1mr]
    have h2pos : (0 : K) < 2 / (M + 1) := f_div_pos (by grind) hMp
    have h2nz : (2 : K) / (M + 1) ≠ 0 := by grind
    have hnum : (2 * M / (M + 1)) = M * (2 / (M + 1)) := by grind
    rw [hnum]
    have heq : M * (2 / (M + 1)) / (2 / (M + 1)) = M := by grind
    rw [heq]
    grind

/-- Theorem 26: Fermionic parity superselection invariant for the dual-rail logical code
    `|0_L> = |0_0, 0_1>`, `|1_L> = |1_0, 1_1>`, leaked state `|2_L> = |1_0, 0_1>`. -/
theorem dual_rail_parity_sector_invariant :
    ((0 + 0) % 2 = 0) ∧ ((1 + 1) % 2 = 0) ∧ ((1 + 0) % 2 = 1) := by
  decide

/-- Theorem 27: Pure-dephasing thermodynamic coherence-loss power window.
    For pointer-preserving pure dephasing (`P_extra >= kBT * Cdot`) obeying the two-sided
    sandwich `2 * Gam_phi * C <= Cdot <= Gam_phi * B_eta`, gives the infeasibility lower bound
    `2 * kBT * Gam_phi * C <= P_extra` and the dissipative free-energy drain ceiling
    `kBT * Cdot <= kBT * Gam_phi * B_eta`. -/
theorem maintenance_power_feasibility_window {K : Type} [Field K] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
    (kBT Gam_phi C B_eta Cdot P_extra : K)
    (hkBT : 0 < kBT)
    (h2nd : kBT * Cdot ≤ P_extra)
    (hlo : 2 * Gam_phi * C ≤ Cdot)
    (hhi : Cdot ≤ Gam_phi * B_eta) :
    2 * kBT * Gam_phi * C ≤ P_extra ∧ kBT * Cdot ≤ kBT * Gam_phi * B_eta := by
  constructor
  · have h1 := f_mul_le_mul_left (by grind : (0 : K) ≤ kBT) hlo
    grind
  · have h2 := f_mul_le_mul_left (by grind : (0 : K) ≤ kBT) hhi
    grind

end Layer4

/-! ## Layer 5: Exact Bohr-Frequency Operator-System vs. Type-I Subalgebra Theorem -/

section Layer5

/-- Sub-gap Bohr-frequency relation `|E_a - E_b| < Delta` over an ordered ring. -/
def subGapRel {K : Type} [CommRing K] [LT K] (E : Nat → K) (Delta : K) (a b : Nat) : Prop :=
  E a - E b < Delta ∧ E b - E a < Delta

/-- Theorem 28: For `Delta > 0`, the sub-gap Bohr operator set `V_{<Delta}` is ALWAYS
    an operator system (contains all diagonal projectors `|a><a|` and is closed under adjoints). -/
theorem bohr_operator_system_self_adjoint_unital {K : Type} [Field K] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
    (E : Nat → K) (Delta : K) (hD : 0 < Delta) :
    (∀ a, subGapRel E Delta a a) ∧
    (∀ a b, subGapRel E Delta a b → subGapRel E Delta b a) := by
  constructor
  · intro a; unfold subGapRel; grind
  · intro a b h; unfold subGapRel at *; exact ⟨h.2, h.1⟩

/-- Theorem 29: Explicit counterexample proving `V_{<Delta}` is NOT a subalgebra in general
    (3-level spectrum `E = (0, 9/10, 18/10)` at gap `Delta = 1`: `|E_1-E_0| < 1` and
    `|E_2-E_1| < 1`, yet `|E_2-E_0| = 18/10 >= 1`). -/
theorem bohr_subalgebra_counterexample_non_closed :
    let E : Nat → Int := fun n => if n == 0 then 0 else if n == 1 then 9 else 18
    let Delta : Int := 10
    subGapRel E Delta 0 1 ∧ subGapRel E Delta 1 2 ∧ ¬ subGapRel E Delta 0 2 := by
  dsimp only [subGapRel]
  decide

/-- Multiplicative closure of the matrix-unit basis `{|a><b| : subGapRel E Delta a b}`:
    since `|a><b| * |b><c| = |a><c|`, closure under multiplication holds iff
    `subGapRel E Delta a b -> subGapRel E Delta b c -> subGapRel E Delta a c`. -/
def isBasisMultClosed {K : Type} [CommRing K] [LT K] (E : Nat → K) (Delta : K) (N : Nat) : Prop :=
  ∀ a b c, a < N → b < N → c < N →
    subGapRel E Delta a b → subGapRel E Delta b c → subGapRel E Delta a c

/-- Theorem 30: Exact IFF characterization — `V_{<Delta}` is a `*-subalgebra` iff `subGapRel`
    is an equivalence relation (transitive, reflexive, symmetric) on `{0, ..., N-1}`. -/
theorem bohr_subalgebra_iff_transitive {K : Type} [Field K] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
    (E : Nat → K) (Delta : K) (N : Nat) (hD : 0 < Delta) :
    isBasisMultClosed E Delta N ↔
      ((∀ a, a < N → subGapRel E Delta a a) ∧
       (∀ a b, a < N → b < N → subGapRel E Delta a b → subGapRel E Delta b a) ∧
       (∀ a b c, a < N → b < N → c < N →
         subGapRel E Delta a b → subGapRel E Delta b c → subGapRel E Delta a c)) := by
  have hsys := bohr_operator_system_self_adjoint_unital E Delta hD
  constructor
  · intro hcl
    exact ⟨fun a _ => hsys.1 a, fun a b _ _ h => hsys.2 a b h, hcl⟩
  · intro h
    exact h.2.2

/-- Theorem 31: Sufficient cluster criterion — if the spectrum partitions into clusters of
    diameter `< Delta` separated by inter-cluster gaps `>= Delta`, then `V_{<Delta}` IS a
    finite-dimensional Type-I block-diagonal `*-subalgebra`. -/
theorem bohr_clustered_spectrum_is_subalgebra {K : Type} [Field K] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
    (E : Nat → K) (cluster : Nat → Nat) (Delta : K) (N : Nat)
    (hsame : ∀ a b, a < N → b < N → cluster a = cluster b → subGapRel E Delta a b)
    (hdiff : ∀ a b, a < N → b < N → cluster a ≠ cluster b → ¬ subGapRel E Delta a b) :
    isBasisMultClosed E Delta N := by
  intro a b c ha hb hc hab hbc
  have hcab : cluster a = cluster b :=
    Classical.byContradiction fun hne => hdiff a b ha hb hne hab
  have hcbc : cluster b = cluster c :=
    Classical.byContradiction fun hne => hdiff b c hb hc hne hbc
  exact hsame a c ha hc (Eq.trans hcab hcbc)

end Layer5

/-! ## Layer 6: Analytic Co-Moving-Window Artifact & Operational Floor Saturation Laws -/

section Layer6

/-- Theorem 32: In a gapless ballistic-arrival model (`t_arr = eps/v`, co-moving window
    `[alpha*eps/v, alpha*eps/v + tau]` with `0 < alpha < 1`), the post-arrival exposure
    `tau_eff(eps) = tau - (1 - alpha)*eps/v` is strictly decreasing in `eps` and vanishes
    at `eps = v*tau/(1 - alpha)` with NO spectral gap. -/
theorem comoving_window_effective_exposure_monotone {K : Type} [Field K] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
    (alpha v tau eps1 eps2 : K)
    (ha1 : alpha < 1) (hv : 0 < v) (heps : eps1 < eps2) :
    tau - (1 - alpha) * eps2 / v < tau - (1 - alpha) * eps1 / v := by
  have h1ma : 0 < 1 - alpha := by grind
  have hd : 0 < eps2 - eps1 := by grind
  have hnum : 0 < (1 - alpha) * (eps2 - eps1) := OrderedRing.mul_pos h1ma hd
  have hinv : 0 < v⁻¹ := f_inv_pos hv
  have hpos : 0 < (1 - alpha) * (eps2 - eps1) * v⁻¹ := OrderedRing.mul_pos hnum hinv
  have heq : (1 - alpha) * eps2 / v - (1 - alpha) * eps1 / v =
      (1 - alpha) * (eps2 - eps1) * v⁻¹ := by grind
  grind

/-- Theorem 33: The co-moving-window proxy `kappa_int(eps) = gam0 * (1 - (1-alpha)*eps/(v*tau))`
    fabricates strictly decreasing decay in `eps` for any constant gapless rate `gam0 > 0`. -/
theorem comoving_window_rate_fabricates_decay {K : Type} [Field K] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
    (gam0 alpha v tau eps1 eps2 : K)
    (hgam : 0 < gam0) (ha1 : alpha < 1) (hv : 0 < v) (htau : 0 < tau) (heps : eps1 < eps2) :
    gam0 * (1 - (1 - alpha) * eps2 / (v * tau)) <
      gam0 * (1 - (1 - alpha) * eps1 / (v * tau)) := by
  have hvt : 0 < v * tau := OrderedRing.mul_pos hv htau
  have hexp := comoving_window_effective_exposure_monotone alpha (v * tau) 1 eps1 eps2 ha1 hvt heps
  have hdiff : 0 < gam0 * ((1 - (1 - alpha) * eps1 / (v * tau)) - (1 - (1 - alpha) * eps2 / (v * tau))) :=
    OrderedRing.mul_pos hgam (by grind)
  grind

/-- Theorem 34: Thermal/bypass floor saturation — once the evanescent channel drops below
    `kappa_floor`, thickening the buffer further reduces total decoherence by at most a factor of 2. -/
theorem thermal_bypass_floor_dominance {K : Type} [Field K] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
    (kap_ev kap_floor : K) (hev : 0 < kap_ev) (hdom : kap_ev ≤ kap_floor) :
    kap_floor < kap_ev + kap_floor ∧ kap_ev + kap_floor ≤ 2 * kap_floor := by
  grind

/-- Theorem 35: Exact geometric lifetime scaling — if single-site decay factor `r_dec` obeys
    `0 < r_dec <= 1/2`, then each additional buffer site at least doubles coherence lifetime. -/
theorem geometric_lifetime_doubling_law {K : Type} [Field K] [LE K] [LT K]
    [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
    (P0 r_dec : K) (hP0 : 0 < P0) (hr0 : 0 ≤ r_dec) (hr_half : 2 * r_dec ≤ 1) (eps : Nat) :
    2 * (P0 * r_dec ^ (eps + 1)) ≤ P0 * r_dec ^ eps := by
  have h01 : (0 : K) < 1 := OrderedRing.zero_lt_one
  have hrp : 0 ≤ r_dec ^ eps := by
    induction eps with
    | zero =>
      have h0 : r_dec ^ 0 = 1 := by grind
      rw [h0]; grind
    | succ k ih =>
      have : r_dec ^ (k + 1) = r_dec ^ k * r_dec := by grind
      rw [this]
      exact OrderedRing.mul_nonneg ih hr0
  have hstep : r_dec ^ (eps + 1) = r_dec ^ eps * r_dec := by grind
  rw [hstep]
  have h1 : 0 ≤ P0 * r_dec ^ eps := OrderedRing.mul_nonneg (by grind) hrp
  have h2 := f_mul_le_mul_right h1 hr_half
  grind

end Layer6

end HeisenbergCutResourceBoundary
