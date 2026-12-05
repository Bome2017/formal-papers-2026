module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina Zubrilina,
   "Improved lattice-packing bounds in small dimensions", arXiv:2610.35830 (v1),
   https://arxiv.org/abs/2610.35830. Original paper copyright (c) 2026 Nina Zubrilina,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Data.Nat.Factorial.DoubleFactorial

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Exponential Certificate Majorants, Parity Reductions, and Machin Rational Bounds for $\pi$

Rational-arithmetic analytic bounds used to verify exact polynomial certificates for Euclidean
lattice packing density in Nina Zubrilina, *Improved lattice-packing bounds in small dimensions*
(`arXiv:2610.35830v1`, Section 3):

1. **Quadratic and degree-`512` exponential Taylor lower bounds**: the quadratic lower bound
   `1 + u / 2 + u ^ 2 / 8 ≤ exp (u / 2)` converting the polynomial annulus check into the pointwise
   Gaussian-weighted majorant inequality `p_val * exp (-t / 2) ≤ Γ * exp (-τ_b / 2)`, together with
   the rational truncated exponential series `ratExpTruncSum` and its reciprocal majorant
   `Γ * (ratExpTruncSum 512 (τ_b / 2))⁻¹ ≥ Γ * exp (-τ_b / 2)`.
2. **Even and odd dimension reductions of the lattice density bound**: exact reduction of
   `τ₀ ^ (n / 2) * ρ_plus / (8 ^ (n / 2) * Γ(n / 2 + 1))` to the rational expression
   `τ₀ ^ m * ρ_plus / (8 ^ m * m!)` for `n = 2 * m`, and via the half-integer Gamma evaluation
   `Γ(m + 3 / 2) = ((2 * m + 1)‼ / 2 ^ (m + 1)) * √π` to
   `(2 * τ₀ ^ m * ρ_plus / (4 ^ m * (2 * m + 1)‼)) * √(τ₀ / (8 * π))` for `n = 2 * m + 1`, together
   with the exact rational squaring test replacing `π` by a rational lower bound `0 < ξ < π`.
3. **Machin's formula and alternating Taylor lower bounds for `π`**: John Machin's identity
   `π = 16 * arctan (1 / 5) - 4 * arctan (1 / 239)`, the rational alternating Taylor partial sums
   `ratArctanPartial` with strict even/odd bracketing of `Real.arctan` on `(0, ∞)`, and the
   monotone rational lower-bound family `machinPiLower` satisfying `3.14 < machinPiLower 1`
   and `(machinPiLower k : ℝ) < π` for all `k : ℕ`.

## Main declarations

- **Exponential Taylor bounds and rational height majorants (`Papers.arxiv_2610_35830`)**:
  `one_add_add_sq_div_two_le_exp`, `one_add_half_add_sq_div_eight_le_exp_half`,
  `poly_mul_exp_neg_half_le_of_quad_check`, `ratExpTruncSum`,
  `ratExpTruncSum_def`, `ratExpTruncSum_zero_left`, `ratExpTruncSum_zero_right`,
  `ratExpTruncSum_succ`, `one_le_ratExpTruncSum`, `ratExpTruncSum_pos`,
  `cast_ratExpTruncSum_le_exp`, `mul_exp_neg_half_le_div_ratExpTruncSum`,
  `mul_exp_neg_half_le_div_ratExpTruncSum_512`.
- **Half-integer Gamma and even/odd density reductions (`Papers.arxiv_2610_35830`)**:
  `gamma_add_three_halves`, `claims_bound_even`,
  `claims_bound_odd`, `claims_bound_odd_le_of_sq_le`,
  `claims_bound_odd_lt_of_sq_le`.
- **Machin's identity and alternating Taylor lower bounds on `π` (`Papers.arxiv_2610_35830`)**:
  `pi_eq_sixteen_arctan_inv_five_sub_four_arctan_inv_239`, `ratArctanPartial`,
  `ratArctanPartial_def`, `ratArctanPartial_zero_left`,
  `ratArctanPartial_zero_right`, `ratArctanPartial_succ`,
  `ratArctanPartial_two_mul_mono`, `ratArctanPartial_two_mul_add_one_anti`,
  `cast_ratArctanPartial_two_mul_lt_arctan`,
  `arctan_lt_cast_ratArctanPartial_two_mul_add_one`, `machinPiLower`,
  `machinPiLower_def`, `machinPiLower_zero`, `machinPiLower_mono`,
  `machinPiLower_lt_pi`, `three_add_fourteen_hundredths_lt_machinPiLower_one`,
  `three_add_fourteen_hundredths_lt_machinPiLower`, `machinPiLower_pos`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2610.35830v1`, Section 3
`\label{sec:certificates}`):
- `\label{eq:checks}` and pointwise Gaussian-weighted height majorants
  (`R_b ≥ Γ_b e^{-\tau_b / 2}`):
  `one_add_add_sq_div_two_le_exp`, `one_add_half_add_sq_div_eight_le_exp_half`,
  `poly_mul_exp_neg_half_le_of_quad_check`, `ratExpTruncSum`,
  `ratExpTruncSum_pos`, `cast_ratExpTruncSum_le_exp`,
  `mul_exp_neg_half_le_div_ratExpTruncSum_512`.
- `\label{eq:claims}` even/odd Gamma reduction and rational squaring test:
  `gamma_add_three_halves`, `claims_bound_even`,
  `claims_bound_odd`, `claims_bound_odd_le_of_sq_le`,
  `claims_bound_odd_lt_of_sq_le`.
- Machin-`π` rational lower bounds (`π = 16 arctan(1/5) - 4 arctan(1/239)`):
  `pi_eq_sixteen_arctan_inv_five_sub_four_arctan_inv_239`, `ratArctanPartial`,
  `cast_ratArctanPartial_two_mul_lt_arctan`,
  `arctan_lt_cast_ratArctanPartial_two_mul_add_one`, `machinPiLower`,
  `machinPiLower_lt_pi`, `three_add_fourteen_hundredths_lt_machinPiLower_one`,
  `machinPiLower_pos`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_35830

open scoped Nat

/-! ### 1. Exponential Taylor Lower Bounds for Certificate Majorants and Heights -/

/-- Quadratic Taylor lower bound `1 + u + u ^ 2 / 2 ≤ exp u` for `0 ≤ u`. -/
theorem one_add_add_sq_div_two_le_exp {u : ℝ} (hu : 0 ≤ u) :
    1 + u + u ^ 2 / 2 ≤ Real.exp u := by
  calc 1 + u + u ^ 2 / 2
      = ∑ i ∈ Finset.range 3, u ^ i / (i ! : ℝ) := by
        simp [Finset.sum_range_succ, Nat.factorial]
    _ ≤ Real.exp u := Real.sum_le_exp_of_nonneg hu 3

/-- Quadratic Taylor lower bound `1 + u / 2 + u ^ 2 / 8 ≤ exp (u / 2)` for `0 ≤ u`. -/
theorem one_add_half_add_sq_div_eight_le_exp_half {u : ℝ} (hu : 0 ≤ u) :
    1 + u / 2 + u ^ 2 / 8 ≤ Real.exp (u / 2) := by
  calc 1 + u / 2 + u ^ 2 / 8
      = 1 + (u / 2) + (u / 2) ^ 2 / 2 := by ring
    _ ≤ Real.exp (u / 2) := one_add_add_sq_div_two_le_exp (by positivity)

/-- Pointwise Gaussian-weighted polynomial bound from a quadratic Taylor certificate check:
if `0 ≤ Γ`, `τ_b ≤ t`, and `0 ≤ Γ * (1 + (t - τ_b) / 2 + (t - τ_b) ^ 2 / 8) - p_val`, then
`p_val * exp (-t / 2) ≤ Γ * exp (-τ_b / 2)`. -/
theorem poly_mul_exp_neg_half_le_of_quad_check {p_val Γ τ_b t : ℝ} (hΓ : 0 ≤ Γ) (ht : τ_b ≤ t)
    (hcheck : 0 ≤ Γ * (1 + (t - τ_b) / 2 + (t - τ_b) ^ 2 / 8) - p_val) :
    p_val * Real.exp (-t / 2) ≤ Γ * Real.exp (-τ_b / 2) := by
  have hquad : 1 + (t - τ_b) / 2 + (t - τ_b) ^ 2 / 8 ≤ Real.exp ((t - τ_b) / 2) :=
    one_add_half_add_sq_div_eight_le_exp_half (sub_nonneg.mpr ht)
  have hp : p_val ≤ Γ * Real.exp ((t - τ_b) / 2) :=
    (sub_nonneg.mp hcheck).trans (mul_le_mul_of_nonneg_left hquad hΓ)
  calc p_val * Real.exp (-t / 2)
      ≤ Γ * Real.exp ((t - τ_b) / 2) * Real.exp (-t / 2) :=
        mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le
    _ = Γ * (Real.exp ((t - τ_b) / 2) * Real.exp (-t / 2)) := mul_assoc _ _ _
    _ = Γ * Real.exp (-τ_b / 2) := by
        rw [← Real.exp_add]
        congr 2
        ring

/-- Rational truncated exponential partial sum `∑_{j = 0}^n x ^ j / j!` over `ℚ`. -/
def ratExpTruncSum (n : ℕ) (x : ℚ) : ℚ :=
  ∑ j ∈ Finset.range (n + 1), x ^ j / (j ! : ℚ)

/-- Definitional unfolding of `ratExpTruncSum`. -/
theorem ratExpTruncSum_def (n : ℕ) (x : ℚ) :
    ratExpTruncSum n x = ∑ j ∈ Finset.range (n + 1), x ^ j / (j ! : ℚ) := rfl

@[simp, grind =]
theorem ratExpTruncSum_zero_left (x : ℚ) : ratExpTruncSum 0 x = 1 := by
  simp [ratExpTruncSum_def]

/-- Step recurrence for `ratExpTruncSum` at `n + 1`. -/
theorem ratExpTruncSum_succ (n : ℕ) (x : ℚ) :
    ratExpTruncSum (n + 1) x = ratExpTruncSum n x + x ^ (n + 1) / ((n + 1)! : ℚ) :=
  Finset.sum_range_succ _ (n + 1)

@[simp, grind =]
theorem ratExpTruncSum_zero_right (n : ℕ) : ratExpTruncSum n 0 = 1 := by
  induction n with
  | zero => simp
  | succ n ih => simp [ratExpTruncSum_succ, ih]

/-- For `0 ≤ x`, the rational truncated exponential sum `ratExpTruncSum n x` is at least `1`. -/
theorem one_le_ratExpTruncSum {n : ℕ} {x : ℚ} (hx : 0 ≤ x) : 1 ≤ ratExpTruncSum n x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ratExpTruncSum_succ]
    have hterm : 0 ≤ x ^ (n + 1) / ((n + 1)! : ℚ) := by positivity
    linarith

/-- For `0 ≤ x`, the rational truncated exponential sum `ratExpTruncSum n x` is strictly
positive. -/
theorem ratExpTruncSum_pos {n : ℕ} {x : ℚ} (hx : 0 ≤ x) : 0 < ratExpTruncSum n x :=
  zero_lt_one.trans_le (one_le_ratExpTruncSum hx)

/-- Casting `ratExpTruncSum n x` to `ℝ` yields a lower bound on `Real.exp x` for `0 ≤ x`. -/
theorem cast_ratExpTruncSum_le_exp {n : ℕ} {x : ℚ} (hx : 0 ≤ x) :
    (ratExpTruncSum n x : ℝ) ≤ Real.exp (x : ℝ) := by
  calc (ratExpTruncSum n x : ℝ)
      = ∑ j ∈ Finset.range (n + 1), (x : ℝ) ^ j / (j ! : ℝ) := by
        simp [ratExpTruncSum_def]
    _ ≤ Real.exp (x : ℝ) := Real.sum_le_exp_of_nonneg (Rat.cast_nonneg.mpr hx) (n + 1)

/-- For any truncation degree `n : ℕ` and nonnegative rationals `Γ, τ_b`, the rational reciprocal
height `Γ * (ratExpTruncSum n (τ_b / 2))⁻¹` majorizes `Γ * exp (-τ_b / 2)` in `ℝ`. -/
theorem mul_exp_neg_half_le_div_ratExpTruncSum (n : ℕ) {Γ τ_b : ℚ} (hΓ : 0 ≤ Γ) (hτ : 0 ≤ τ_b) :
    (Γ : ℝ) * Real.exp (-(τ_b : ℝ) / 2) ≤ ((Γ * (ratExpTruncSum n (τ_b / 2))⁻¹ : ℚ) : ℝ) := by
  have hx : 0 ≤ τ_b / 2 := by positivity
  have hpos : 0 < (ratExpTruncSum n (τ_b / 2) : ℝ) := Rat.cast_pos.mpr (ratExpTruncSum_pos hx)
  have hle : (ratExpTruncSum n (τ_b / 2) : ℝ) ≤ Real.exp ((τ_b : ℝ) / 2) := by
    simpa [Rat.cast_div, Rat.cast_ofNat] using cast_ratExpTruncSum_le_exp (n := n) hx
  have hinv : (Real.exp ((τ_b : ℝ) / 2))⁻¹ ≤ (ratExpTruncSum n (τ_b / 2) : ℝ)⁻¹ :=
    inv_anti₀ hpos hle
  rw [show -(τ_b : ℝ) / 2 = -((τ_b : ℝ) / 2) by ring, Real.exp_neg]
  push_cast
  exact mul_le_mul_of_nonneg_left hinv (Rat.cast_nonneg.mpr hΓ)

/-- Degree-`512` rational truncated exponential height bound: for nonnegative rationals `Γ, τ_b`,
`(Γ : ℝ) * exp (-τ_b / 2) ≤ Γ * (ratExpTruncSum 512 (τ_b / 2))⁻¹`. -/
theorem mul_exp_neg_half_le_div_ratExpTruncSum_512 {Γ τ_b : ℚ} (hΓ : 0 ≤ Γ) (hτ : 0 ≤ τ_b) :
    (Γ : ℝ) * Real.exp (-(τ_b : ℝ) / 2) ≤ ((Γ * (ratExpTruncSum 512 (τ_b / 2))⁻¹ : ℚ) : ℝ) :=
  mul_exp_neg_half_le_div_ratExpTruncSum 512 hΓ hτ

/-- Half-integer Gamma evaluation `Γ(m + 3 / 2) = ((2 * m + 1)‼ / 2 ^ (m + 1)) * √π`. -/
theorem gamma_add_three_halves (m : ℕ) :
    Real.Gamma ((m : ℝ) + 3 / 2) =
      (((2 * m + 1)‼ : ℝ) / (2 : ℝ) ^ (m + 1)) * Real.sqrt Real.pi := by
  induction m with
  | zero =>
    have h1 : ((0 : ℕ) : ℝ) + 3 / 2 = 1 / 2 + 1 := by norm_num
    rw [h1, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    norm_num
  | succ m ih =>
    have hshift : ((m + 1 : ℕ) : ℝ) + 3 / 2 = ((m : ℝ) + 3 / 2) + 1 := by
      push_cast
      ring
    have hpos : ((m : ℝ) + 3 / 2) ≠ 0 := by positivity
    have hdf : (2 * (m + 1) + 1)‼ = (2 * m + 3) * (2 * m + 1)‼ := by
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, Nat.doubleFactorial_add_two]
    rw [hshift, Real.Gamma_add_one hpos, ih, hdf]
    push_cast
    rw [pow_succ]
    field_simp
    ring

/-! ### 2. Even and Odd Dimension Reductions of the Lattice Packing Density Bound -/

/-- Even-dimension (`n = 2 * m`) reduction of the certificate lattice-packing density bound:
for `0 ≤ τ₀`, `τ₀ ^ (n / 2) * ρ_plus / (8 ^ (n / 2) * Γ(n / 2 + 1))` simplifies to the rational
expression `τ₀ ^ m * ρ_plus / (8 ^ m * m!)`. -/
theorem claims_bound_even (m : ℕ) {τ₀ : ℝ} (hτ₀ : 0 ≤ τ₀) (ρ_plus : ℝ) :
    τ₀ ^ (((2 * m : ℕ) : ℝ) / 2) * ρ_plus /
        ((8 : ℝ) ^ (((2 * m : ℕ) : ℝ) / 2) * Real.Gamma (((2 * m : ℕ) : ℝ) / 2 + 1)) =
      τ₀ ^ m * ρ_plus / ((8 : ℝ) ^ m * (m ! : ℝ)) := by
  have hexp : ((2 * m : ℕ) : ℝ) / 2 = (m : ℝ) := by
    push_cast
    ring
  calc τ₀ ^ (((2 * m : ℕ) : ℝ) / 2) * ρ_plus /
        ((8 : ℝ) ^ (((2 * m : ℕ) : ℝ) / 2) * Real.Gamma (((2 * m : ℕ) : ℝ) / 2 + 1))
      = (τ₀ ^ (((2 * m : ℕ) : ℝ) / 2) / (8 : ℝ) ^ (((2 * m : ℕ) : ℝ) / 2)) *
          (ρ_plus / Real.Gamma (((2 * m : ℕ) : ℝ) / 2 + 1)) := by ring
    _ = (τ₀ / 8) ^ (((2 * m : ℕ) : ℝ) / 2) *
          (ρ_plus / Real.Gamma (((2 * m : ℕ) : ℝ) / 2 + 1)) := by
        rw [Real.div_rpow hτ₀ (by positivity)]
    _ = (τ₀ / 8) ^ m * (ρ_plus / (m ! : ℝ)) := by
        rw [hexp, Real.rpow_natCast, Real.Gamma_nat_eq_factorial]
    _ = τ₀ ^ m * ρ_plus / ((8 : ℝ) ^ m * (m ! : ℝ)) := by
        rw [div_pow]
        ring

/-- Odd-dimension (`n = 2 * m + 1`) reduction of the certificate lattice-packing density bound:
for `0 ≤ τ₀`, `τ₀ ^ (n / 2) * ρ_plus / (8 ^ (n / 2) * Γ(n / 2 + 1))` equals
`(2 * τ₀ ^ m * ρ_plus / (4 ^ m * (2 * m + 1)‼)) * √(τ₀ / (8 * π))`. -/
theorem claims_bound_odd (m : ℕ) {τ₀ : ℝ} (hτ₀ : 0 ≤ τ₀) (ρ_plus : ℝ) :
    τ₀ ^ (((2 * m + 1 : ℕ) : ℝ) / 2) * ρ_plus /
        ((8 : ℝ) ^ (((2 * m + 1 : ℕ) : ℝ) / 2) *
          Real.Gamma (((2 * m + 1 : ℕ) : ℝ) / 2 + 1)) =
      (2 * τ₀ ^ m * ρ_plus / ((4 : ℝ) ^ m * ((2 * m + 1)‼ : ℝ))) *
        Real.sqrt (τ₀ / (8 * Real.pi)) := by
  rcases eq_or_lt_of_le hτ₀ with rfl | hτ₀_pos
  · have hexp_ne : (((2 * m + 1 : ℕ) : ℝ) / 2) ≠ 0 := by positivity
    rw [Real.zero_rpow hexp_ne]
    simp
  · have hexp : ((2 * m + 1 : ℕ) : ℝ) / 2 = (m : ℝ) + 1 / 2 := by
      push_cast
      ring
    have hexp1 : (m : ℝ) + 1 / 2 + 1 = (m : ℝ) + 3 / 2 := by ring
    have hτ_rpow : τ₀ ^ ((m : ℝ) + 1 / 2) = τ₀ ^ m * Real.sqrt τ₀ := by
      rw [Real.rpow_add hτ₀_pos, Real.rpow_natCast, Real.sqrt_eq_rpow]
    have h8_rpow : (8 : ℝ) ^ ((m : ℝ) + 1 / 2) = (4 : ℝ) ^ m * (2 : ℝ) ^ m * Real.sqrt 8 := by
      rw [Real.rpow_add (by positivity), Real.rpow_natCast, Real.sqrt_eq_rpow,
        show (8 : ℝ) = 4 * 2 by norm_num, mul_pow]
    have hdf_pos : (0 : ℝ) < ((2 * m + 1)‼ : ℝ) := by positivity
    have hsqrt8_pos : 0 < Real.sqrt 8 := by positivity
    have hsqrtpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    rw [hexp, hexp1, hτ_rpow, h8_rpow, gamma_add_three_halves, Real.sqrt_div hτ₀_pos.le,
      Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 8), pow_succ]
    field_simp

/-- Exact rational squaring test for an odd-dimension (`n = 2 * m + 1`) density bound: if `0 < τ₀`,
`0 ≤ ρ_plus`, `0 < ξ`, `(ξ : ℝ) < π`, `0 < D`, and the squared rational bound with `π` replaced by
`ξ` is at most `D ^ 2`, then the odd-dimension density bound is at most `D`. -/
theorem claims_bound_odd_le_of_sq_le (m : ℕ) {τ₀ ρ_plus ξ D : ℚ}
    (hτ₀ : 0 < τ₀) (hρ : 0 ≤ ρ_plus) (hξ_pos : 0 < ξ) (hξ_lt : (ξ : ℝ) < Real.pi)
    (hD : 0 < D)
    (hsq : (2 * τ₀ ^ m * ρ_plus / (4 ^ m * ((2 * m + 1)‼ : ℚ))) ^ 2 * (τ₀ / (8 * ξ)) ≤ D ^ 2) :
    (2 * (τ₀ : ℝ) ^ m * (ρ_plus : ℝ) / ((4 : ℝ) ^ m * ((2 * m + 1)‼ : ℝ))) *
      Real.sqrt ((τ₀ : ℝ) / (8 * Real.pi)) ≤ (D : ℝ) := by
  let A : ℝ := 2 * (τ₀ : ℝ) ^ m * (ρ_plus : ℝ) / ((4 : ℝ) ^ m * ((2 * m + 1)‼ : ℝ))
  have hτ_real : (0 : ℝ) < τ₀ := Rat.cast_pos.mpr hτ₀
  have hρ_real : (0 : ℝ) ≤ ρ_plus := Rat.cast_nonneg.mpr hρ
  have hξ_real : (0 : ℝ) < ξ := Rat.cast_pos.mpr hξ_pos
  have hD_real : (0 : ℝ) < D := Rat.cast_pos.mpr hD
  have hA_nonneg : 0 ≤ A := by positivity
  have hrad_nonneg : 0 ≤ (τ₀ : ℝ) / (8 * Real.pi) :=
    div_nonneg hτ_real.le (mul_pos (by norm_num) Real.pi_pos).le
  have hdiv_le : (τ₀ : ℝ) / (8 * Real.pi) ≤ (τ₀ : ℝ) / (8 * (ξ : ℝ)) :=
    (div_lt_div_of_pos_left hτ_real (by positivity) (by linarith)).le
  have hsq_real : A ^ 2 * ((τ₀ : ℝ) / (8 * (ξ : ℝ))) ≤ (D : ℝ) ^ 2 := by
    have hcast : (((2 * τ₀ ^ m * ρ_plus / (4 ^ m * ((2 * m + 1)‼ : ℚ))) ^ 2 *
        (τ₀ / (8 * ξ)) : ℚ) : ℝ) ≤ ((D ^ 2 : ℚ) : ℝ) := Rat.cast_le.mpr hsq
    simpa [A] using hcast
  have hlhs_sq : (A * Real.sqrt ((τ₀ : ℝ) / (8 * Real.pi))) ^ 2 ≤ (D : ℝ) ^ 2 := by
    calc (A * Real.sqrt ((τ₀ : ℝ) / (8 * Real.pi))) ^ 2
        = A ^ 2 * ((τ₀ : ℝ) / (8 * Real.pi)) := by rw [mul_pow, Real.sq_sqrt hrad_nonneg]
      _ ≤ A ^ 2 * ((τ₀ : ℝ) / (8 * (ξ : ℝ))) :=
          mul_le_mul_of_nonneg_left hdiv_le (sq_nonneg A)
      _ ≤ (D : ℝ) ^ 2 := hsq_real
  exact (sq_le_sq₀ (mul_nonneg hA_nonneg (Real.sqrt_nonneg _)) hD_real.le).mp hlhs_sq

/-- Strict form of the odd-dimension rational squaring test when `0 < ρ_plus`: replacing `π` by a
strict rational lower bound `0 < ξ < π` yields a strict inequality `< (D : ℝ)`. -/
theorem claims_bound_odd_lt_of_sq_le (m : ℕ) {τ₀ ρ_plus ξ D : ℚ}
    (hτ₀ : 0 < τ₀) (hρ : 0 < ρ_plus) (hξ_pos : 0 < ξ) (hξ_lt : (ξ : ℝ) < Real.pi)
    (hD : 0 < D)
    (hsq : (2 * τ₀ ^ m * ρ_plus / (4 ^ m * ((2 * m + 1)‼ : ℚ))) ^ 2 * (τ₀ / (8 * ξ)) ≤ D ^ 2) :
    (2 * (τ₀ : ℝ) ^ m * (ρ_plus : ℝ) / ((4 : ℝ) ^ m * ((2 * m + 1)‼ : ℝ))) *
      Real.sqrt ((τ₀ : ℝ) / (8 * Real.pi)) < (D : ℝ) := by
  let A : ℝ := 2 * (τ₀ : ℝ) ^ m * (ρ_plus : ℝ) / ((4 : ℝ) ^ m * ((2 * m + 1)‼ : ℝ))
  have hτ_real : (0 : ℝ) < τ₀ := Rat.cast_pos.mpr hτ₀
  have hρ_real : (0 : ℝ) < ρ_plus := Rat.cast_pos.mpr hρ
  have hξ_real : (0 : ℝ) < ξ := Rat.cast_pos.mpr hξ_pos
  have hD_real : (0 : ℝ) < D := Rat.cast_pos.mpr hD
  have hA_pos : 0 < A := by positivity
  have hrad_nonneg : 0 ≤ (τ₀ : ℝ) / (8 * Real.pi) :=
    div_nonneg hτ_real.le (mul_pos (by norm_num) Real.pi_pos).le
  have hdiv_lt : (τ₀ : ℝ) / (8 * Real.pi) < (τ₀ : ℝ) / (8 * (ξ : ℝ)) :=
    div_lt_div_of_pos_left hτ_real (by positivity) (by linarith)
  have hsq_real : A ^ 2 * ((τ₀ : ℝ) / (8 * (ξ : ℝ))) ≤ (D : ℝ) ^ 2 := by
    have hcast : (((2 * τ₀ ^ m * ρ_plus / (4 ^ m * ((2 * m + 1)‼ : ℚ))) ^ 2 *
        (τ₀ / (8 * ξ)) : ℚ) : ℝ) ≤ ((D ^ 2 : ℚ) : ℝ) := Rat.cast_le.mpr hsq
    simpa [A] using hcast
  have hlhs_sq : (A * Real.sqrt ((τ₀ : ℝ) / (8 * Real.pi))) ^ 2 < (D : ℝ) ^ 2 := by
    calc (A * Real.sqrt ((τ₀ : ℝ) / (8 * Real.pi))) ^ 2
        = A ^ 2 * ((τ₀ : ℝ) / (8 * Real.pi)) := by rw [mul_pow, Real.sq_sqrt hrad_nonneg]
      _ < A ^ 2 * ((τ₀ : ℝ) / (8 * (ξ : ℝ))) :=
          mul_lt_mul_of_pos_left hdiv_lt (sq_pos_of_pos hA_pos)
      _ ≤ (D : ℝ) ^ 2 := hsq_real
  exact (sq_lt_sq₀ (mul_nonneg hA_pos.le (Real.sqrt_nonneg _)) hD_real.le).mp hlhs_sq

/-! ### 3. Machin's Formula and Alternating Taylor Rational Lower Bounds on $\pi$ -/

/-- **Machin's formula for `π`**: `π = 16 * arctan (1 / 5) - 4 * arctan (1 / 239)`. -/
theorem pi_eq_sixteen_arctan_inv_five_sub_four_arctan_inv_239 :
    Real.pi = 16 * Real.arctan (1 / 5) - 4 * Real.arctan (1 / 239) := by
  have h := Real.four_mul_arctan_inv_5_sub_arctan_inv_239
  simp only [← one_div] at h
  linarith

/-- Alternating Taylor partial sum of `arctan x` of length `N` over `ℚ`:
`∑_{j = 0}^{N - 1} (-1) ^ j * x ^ (2 * j + 1) / (2 * j + 1)`. -/
def ratArctanPartial (N : ℕ) (x : ℚ) : ℚ :=
  ∑ j ∈ Finset.range N, (-1 : ℚ) ^ j * x ^ (2 * j + 1) / (2 * j + 1)

/-- Definitional unfolding of `ratArctanPartial`. -/
theorem ratArctanPartial_def (N : ℕ) (x : ℚ) :
    ratArctanPartial N x = ∑ j ∈ Finset.range N, (-1 : ℚ) ^ j * x ^ (2 * j + 1) / (2 * j + 1) :=
  rfl

@[simp, grind =]
theorem ratArctanPartial_zero_left (x : ℚ) : ratArctanPartial 0 x = 0 := by
  simp [ratArctanPartial_def]

/-- Step recurrence for `ratArctanPartial` at `N + 1`. -/
theorem ratArctanPartial_succ (N : ℕ) (x : ℚ) :
    ratArctanPartial (N + 1) x =
      ratArctanPartial N x + (-1 : ℚ) ^ N * x ^ (2 * N + 1) / (2 * N + 1) :=
  Finset.sum_range_succ _ N

@[simp, grind =]
theorem ratArctanPartial_zero_right (N : ℕ) : ratArctanPartial N 0 = 0 := by
  induction N with
  | zero => simp
  | succ N ih => simp [ratArctanPartial_succ, ih]

private lemma inv_one_add_sq_eq_sum_add_rem (N : ℕ) (t : ℝ) :
    1 / (1 + t ^ 2) =
      (∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * t ^ (2 * j)) +
        (-1 : ℝ) ^ N * t ^ (2 * N) / (1 + t ^ 2) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hpos : (1 : ℝ) + t ^ 2 ≠ 0 := by positivity
    rw [Finset.sum_range_succ, ih, add_assoc]
    congr 1
    rw [pow_succ, show 2 * (N + 1) = 2 * N + 2 by ring, pow_add]
    field_simp
    ring

private lemma hasDerivAt_arctan_sub_partial (N : ℕ) (t : ℝ) :
    HasDerivAt
      (fun u : ℝ ↦
        Real.arctan u - ∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * u ^ (2 * j + 1) / (2 * (j : ℝ) + 1))
      ((-1 : ℝ) ^ N * t ^ (2 * N) / (1 + t ^ 2)) t := by
  have hsum : HasDerivAt
      (fun u : ℝ ↦ ∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * u ^ (2 * j + 1) / (2 * (j : ℝ) + 1))
      (∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * t ^ (2 * j)) t := by
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    have hj_ne : (2 : ℝ) * (j : ℝ) + 1 ≠ 0 := by positivity
    have hpow : HasDerivAt (fun u : ℝ ↦ (-1 : ℝ) ^ j * u ^ (2 * j + 1) / (2 * (j : ℝ) + 1))
        ((-1 : ℝ) ^ j * (((2 * j + 1 : ℕ) : ℝ) * t ^ (2 * j)) / (2 * (j : ℝ) + 1)) t :=
      ((hasDerivAt_pow (2 * j + 1) t).const_mul ((-1 : ℝ) ^ j)).div_const (2 * (j : ℝ) + 1)
    convert hpow using 1
    push_cast
    field_simp
  have hsub := (Real.hasDerivAt_arctan t).sub hsum
  convert hsub using 1
  have hrem := inv_one_add_sq_eq_sum_add_rem N t
  linarith

/-- Even alternating Taylor partial sums strictly underestimate `Real.arctan` for `0 < x`:
`(ratArctanPartial (2 * m) x : ℝ) < arctan x`. -/
theorem cast_ratArctanPartial_two_mul_lt_arctan (m : ℕ) {x : ℚ} (hx : 0 < x) :
    (ratArctanPartial (2 * m) x : ℝ) < Real.arctan (x : ℝ) := by
  let f : ℝ → ℝ := fun u ↦
    Real.arctan u -
      ∑ j ∈ Finset.range (2 * m), (-1 : ℝ) ^ j * u ^ (2 * j + 1) / (2 * (j : ℝ) + 1)
  have hmono : StrictMonoOn f (Set.Ici 0) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0)
      (fun t _ ↦ (hasDerivAt_arctan_sub_partial (2 * m) t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hasDerivAt_arctan_sub_partial (2 * m) t).hasDerivWithinAt) ?_
    intro t ht
    rw [interior_Ici] at ht
    have ht_pos : 0 < t := ht
    have hsign : (-1 : ℝ) ^ (2 * m) = 1 := Even.neg_one_pow ⟨m, by ring⟩
    rw [hsign, one_mul]
    positivity
  have hx_real : (0 : ℝ) < x := Rat.cast_pos.mpr hx
  have h0x : f 0 < f (x : ℝ) := hmono (Set.mem_Ici.mpr le_rfl) hx_real.le hx_real
  have hf0 : f 0 = 0 := by simp [f]
  have hfx : f (x : ℝ) = Real.arctan (x : ℝ) - (ratArctanPartial (2 * m) x : ℝ) := by
    simp [f, ratArctanPartial_def]
  linarith

/-- Odd alternating Taylor partial sums strictly overestimate `Real.arctan` for `0 < x`:
`arctan x < (ratArctanPartial (2 * m + 1) x : ℝ)`. -/
theorem arctan_lt_cast_ratArctanPartial_two_mul_add_one (m : ℕ) {x : ℚ} (hx : 0 < x) :
    Real.arctan (x : ℝ) < (ratArctanPartial (2 * m + 1) x : ℝ) := by
  let f : ℝ → ℝ := fun u ↦
    Real.arctan u -
      ∑ j ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ j * u ^ (2 * j + 1) / (2 * (j : ℝ) + 1)
  have hanti : StrictAntiOn f (Set.Ici 0) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici 0)
      (fun t _ ↦ (hasDerivAt_arctan_sub_partial (2 * m + 1) t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hasDerivAt_arctan_sub_partial (2 * m + 1) t).hasDerivWithinAt) ?_
    intro t ht
    rw [interior_Ici] at ht
    have ht_pos : 0 < t := ht
    have hsign : (-1 : ℝ) ^ (2 * m + 1) = -1 := Odd.neg_one_pow ⟨m, rfl⟩
    rw [hsign, neg_one_mul, neg_div]
    exact neg_lt_zero.mpr (by positivity)
  have hx_real : (0 : ℝ) < x := Rat.cast_pos.mpr hx
  have h0x : f (x : ℝ) < f 0 := hanti (Set.mem_Ici.mpr le_rfl) hx_real.le hx_real
  have hf0 : f 0 = 0 := by simp [f]
  have hfx : f (x : ℝ) = Real.arctan (x : ℝ) - (ratArctanPartial (2 * m + 1) x : ℝ) := by
    simp [f, ratArctanPartial_def]
  linarith

private lemma odd_pow_div_sub_next_nonneg (n : ℕ) {x : ℚ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    0 ≤ x ^ (2 * n + 1) / (2 * (n : ℚ) + 1) - x ^ (2 * n + 3) / (2 * (n : ℚ) + 3) := by
  have hsq : x ^ 2 ≤ 1 := by nlinarith
  have hpow : x ^ (2 * n + 3) ≤ x ^ (2 * n + 1) := by
    calc x ^ (2 * n + 3)
        = x ^ (2 * n + 1) * x ^ 2 := by ring
      _ ≤ x ^ (2 * n + 1) * 1 := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = x ^ (2 * n + 1) := mul_one _
  have hd1 : (0 : ℚ) < 2 * (n : ℚ) + 1 := by positivity
  have hd3 : (0 : ℚ) < 2 * (n : ℚ) + 3 := by positivity
  have hstep1 : x ^ (2 * n + 3) / (2 * (n : ℚ) + 3) ≤ x ^ (2 * n + 1) / (2 * (n : ℚ) + 3) :=
    div_le_div_of_nonneg_right hpow hd3.le
  have hstep2 : x ^ (2 * n + 1) / (2 * (n : ℚ) + 3) ≤ x ^ (2 * n + 1) / (2 * (n : ℚ) + 1) :=
    div_le_div_of_nonneg_left (by positivity) hd1 (by linarith)
  linarith

/-- For `0 ≤ x ≤ 1`, the even partial sums `k ↦ ratArctanPartial (2 * k) x` form a monotone
nondecreasing sequence over `ℚ`. -/
theorem ratArctanPartial_two_mul_mono {x : ℚ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    Monotone fun k ↦ ratArctanPartial (2 * k) x := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  have h2k : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
  rw [h2k, ratArctanPartial_succ, ratArctanPartial_succ]
  have hs0 : (-1 : ℚ) ^ (2 * k) = 1 := Even.neg_one_pow ⟨k, by ring⟩
  have hs1 : (-1 : ℚ) ^ (2 * k + 1) = -1 := Odd.neg_one_pow ⟨k, rfl⟩
  have hexp_eq : 2 * (2 * k + 1) + 1 = 2 * (2 * k) + 3 := by omega
  have hden_eq : (2 : ℚ) * ((2 * k + 1 : ℕ) : ℚ) + 1 = 2 * ((2 * k : ℕ) : ℚ) + 3 := by
    push_cast
    ring
  have hdiff := odd_pow_div_sub_next_nonneg (2 * k) hx₀ hx₁
  rw [hs0, hs1, one_mul, neg_one_mul, neg_div, hexp_eq, hden_eq]
  push_cast at *
  linarith

/-- For `0 ≤ x ≤ 1`, the odd partial sums `k ↦ ratArctanPartial (2 * k + 1) x` form an antitone
nonincreasing sequence over `ℚ`. -/
theorem ratArctanPartial_two_mul_add_one_anti {x : ℚ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    Antitone fun k ↦ ratArctanPartial (2 * k + 1) x := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have h2k : 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 := by omega
  rw [h2k, ratArctanPartial_succ, ratArctanPartial_succ]
  have hs1 : (-1 : ℚ) ^ (2 * k + 1) = -1 := Odd.neg_one_pow ⟨k, rfl⟩
  have hs2 : (-1 : ℚ) ^ (2 * k + 1 + 1) = 1 := Even.neg_one_pow ⟨k + 1, by ring⟩
  have hexp_eq : 2 * (2 * k + 1 + 1) + 1 = 2 * (2 * k + 1) + 3 := by omega
  have hden_eq : (2 : ℚ) * ((2 * k + 1 + 1 : ℕ) : ℚ) + 1 = 2 * ((2 * k + 1 : ℕ) : ℚ) + 3 := by
    push_cast
    ring
  have hdiff := odd_pow_div_sub_next_nonneg (2 * k + 1) hx₀ hx₁
  rw [hs1, hs2, one_mul, neg_one_mul, neg_div, hexp_eq, hden_eq]
  push_cast at *
  linarith

/-- Rational Machin lower-bound sequence for `π`:
`16 * ratArctanPartial (2 * k) (1 / 5) - 4 * ratArctanPartial (2 * k + 1) (1 / 239)`. -/
def machinPiLower (k : ℕ) : ℚ :=
  16 * ratArctanPartial (2 * k) (1 / 5) - 4 * ratArctanPartial (2 * k + 1) (1 / 239)

/-- Definitional unfolding of `machinPiLower`. -/
theorem machinPiLower_def (k : ℕ) :
    machinPiLower k =
      16 * ratArctanPartial (2 * k) (1 / 5) - 4 * ratArctanPartial (2 * k + 1) (1 / 239) :=
  rfl

@[simp, grind =]
theorem machinPiLower_zero : machinPiLower 0 = -4 / 239 := by
  simp [machinPiLower_def, ratArctanPartial_def]
  norm_num

/-- `machinPiLower` is monotone nondecreasing in the truncation index `k : ℕ`. -/
theorem machinPiLower_mono : Monotone machinPiLower := by
  intro j k hjk
  have h5 : ratArctanPartial (2 * j) (1 / 5) ≤ ratArctanPartial (2 * k) (1 / 5) :=
    ratArctanPartial_two_mul_mono (by norm_num) (by norm_num) hjk
  have h239 : ratArctanPartial (2 * k + 1) (1 / 239) ≤ ratArctanPartial (2 * j + 1) (1 / 239) :=
    ratArctanPartial_two_mul_add_one_anti (by norm_num) (by norm_num) hjk
  simp only [machinPiLower_def]
  linarith

/-- Every term of `machinPiLower` is a strict rational lower bound on `Real.pi`. -/
theorem machinPiLower_lt_pi {k : ℕ} : (machinPiLower k : ℝ) < Real.pi := by
  have h5 : (ratArctanPartial (2 * k) (1 / 5) : ℝ) < Real.arctan (1 / 5 : ℝ) := by
    simpa using cast_ratArctanPartial_two_mul_lt_arctan k (show (0 : ℚ) < 1 / 5 by norm_num)
  have h239 : Real.arctan (1 / 239 : ℝ) < (ratArctanPartial (2 * k + 1) (1 / 239) : ℝ) := by
    simpa using
      arctan_lt_cast_ratArctanPartial_two_mul_add_one k (show (0 : ℚ) < 1 / 239 by norm_num)
  rw [machinPiLower_def, pi_eq_sixteen_arctan_inv_five_sub_four_arctan_inv_239]
  push_cast
  linarith

/-- Concrete benchmark at `k = 1`: `3.14 < machinPiLower 1`. -/
theorem three_add_fourteen_hundredths_lt_machinPiLower_one :
    (314 / 100 : ℚ) < machinPiLower 1 := by
  simp only [machinPiLower_def, ratArctanPartial_def, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty]
  norm_num

/-- Every Machin lower bound with `1 ≤ k` strictly exceeds `3.14`. -/
theorem three_add_fourteen_hundredths_lt_machinPiLower {k : ℕ} (hk : 1 ≤ k) :
    (314 / 100 : ℚ) < machinPiLower k :=
  three_add_fourteen_hundredths_lt_machinPiLower_one.trans_le (machinPiLower_mono hk)

/-- Every Machin lower bound with `1 ≤ k` is strictly positive (`0 < machinPiLower k`). -/
theorem machinPiLower_pos {k : ℕ} (hk : 1 ≤ k) : 0 < machinPiLower k :=
  (show (0 : ℚ) < 314 / 100 by norm_num).trans
    (three_add_fourteen_hundredths_lt_machinPiLower hk)

end Papers.arxiv_2610_35830
