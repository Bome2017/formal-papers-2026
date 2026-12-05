module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. R. Mane, "Power series for roots of a
   trinomial and Kummer-like identities for higher order hypergeometric series",
   arXiv:2606.23750, https://arxiv.org/abs/2606.23750. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_23750.TrinomialDefs
public import Papers.arxiv_2606_23750.HypergeometricIdentities
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Summation

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Cubic Root Helpers, Hypergeometric Convergence, and Gamma Ratios

Shared algebraic, analytic convergence, and Euler-reflection/duplication Gamma identities
supporting Section 2 (`CubicSmallRoots`, `CubicLargeRoots`) and Appendix B (`BirkelandCubic`)
of S. R. Mane (`arXiv:2606.23750`, `CC26_4.tex`).
-/

public section

open Filter Topology

namespace Papers.arxiv_2606_23750

noncomputable section

/-! ### 1. Primitive Third Root of Unity and Cardano Helpers -/

/-- Primitive third root of unity `ω = (-1 + i √3) / 2`. -/
def omega3 : ℂ := (-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2

/-- Defining formula for `omega3`. -/
theorem omega3_def : omega3 = (-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2 := by
  unfold omega3
  rfl

/-- Explicit expression for `omega3^2 = (-1 - i √3) / 2`. -/
theorem omega3_sq : omega3 ^ 2 = (-1 - Complex.I * (Real.sqrt 3 : ℂ)) / 2 := by
  rw [omega3_def]
  have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  calc
    ((-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2) ^ 2
      = (1 - 2 * Complex.I * (Real.sqrt 3 : ℂ) +
          Complex.I ^ 2 * (Real.sqrt 3 : ℂ) ^ 2) / 4 := by ring
    _ = (1 - 2 * Complex.I * (Real.sqrt 3 : ℂ) + (-1) * 3) / 4 := by rw [hI, h3]
    _ = (-1 - Complex.I * (Real.sqrt 3 : ℂ)) / 2 := by ring

/-- Cube identity `ω^3 = 1`. -/
theorem omega3_cube : omega3 ^ 3 = 1 := by
  rw [show omega3 ^ 3 = omega3 * omega3 ^ 2 by ring, omega3_sq, omega3_def]
  have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  calc
    ((-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2) *
        ((-1 - Complex.I * (Real.sqrt 3 : ℂ)) / 2)
      = (1 - Complex.I ^ 2 * (Real.sqrt 3 : ℂ) ^ 2) / 4 := by ring
    _ = (1 - (-1) * 3) / 4 := by rw [hI, h3]
    _ = 1 := by norm_num

/-- Cyclotomic sum `1 + ω + ω^2 = 0`. -/
theorem one_add_omega3_add_sq : 1 + omega3 + omega3 ^ 2 = 0 := by
  rw [omega3_sq, omega3_def]
  ring

/-- Complex conjugate `star ω = ω^2`. -/
theorem star_omega3 : star omega3 = omega3 ^ 2 := by
  rw [omega3_sq, omega3_def]
  simp [Complex.conj_ofReal]
  ring

/-- Vieta/Cardano cubic equation for `u + v` whenever `u^3 + v^3 = -q` and `u * v = -p / 3`. -/
theorem cardano_root_zero {p q u v : ℂ} (hsum : u ^ 3 + v ^ 3 = -q)
    (hprod : u * v = -p / 3) :
    (u + v) ^ 3 + p * (u + v) + q = 0 := by
  have hid : (u + v) ^ 3 + p * (u + v) + q =
      (u ^ 3 + v ^ 3 + q) + 3 * (u * v + p / 3) * (u + v) := by ring
  rw [hid]
  linear_combination hsum + 3 * (u + v) * hprod

/-- Vieta/Cardano cubic equation for `ω * u + ω^2 * v`. -/
theorem cardano_root_one {p q u v : ℂ} (hsum : u ^ 3 + v ^ 3 = -q)
    (hprod : u * v = -p / 3) :
    (omega3 * u + omega3 ^ 2 * v) ^ 3 + p * (omega3 * u + omega3 ^ 2 * v) + q = 0 := by
  refine cardano_root_zero ?_ ?_
  · calc
      (omega3 * u) ^ 3 + (omega3 ^ 2 * v) ^ 3
        = omega3 ^ 3 * u ^ 3 + (omega3 ^ 3) ^ 2 * v ^ 3 := by ring
      _ = u ^ 3 + v ^ 3 := by rw [omega3_cube]; ring
      _ = -q := hsum
  · calc
      (omega3 * u) * (omega3 ^ 2 * v) = omega3 ^ 3 * (u * v) := by ring
      _ = -p / 3 := by rw [omega3_cube, one_mul, hprod]

/-- Vieta/Cardano cubic equation for `ω^2 * u + ω * v`. -/
theorem cardano_root_two {p q u v : ℂ} (hsum : u ^ 3 + v ^ 3 = -q)
    (hprod : u * v = -p / 3) :
    (omega3 ^ 2 * u + omega3 * v) ^ 3 + p * (omega3 ^ 2 * u + omega3 * v) + q = 0 := by
  refine cardano_root_zero ?_ ?_
  · calc
      (omega3 ^ 2 * u) ^ 3 + (omega3 * v) ^ 3
        = (omega3 ^ 3) ^ 2 * u ^ 3 + omega3 ^ 3 * v ^ 3 := by ring
      _ = u ^ 3 + v ^ 3 := by rw [omega3_cube]; ring
      _ = -q := hsum
  · calc
      (omega3 ^ 2 * u) * (omega3 * v) = omega3 ^ 3 * (u * v) := by ring
      _ = -p / 3 := by rw [omega3_cube, one_mul, hprod]

/-- Expansion of `ω * u + ω^2 * v` in terms of `u + v` and `v - u`. -/
theorem omega_combo_eq {u v : ℂ} :
    omega3 * u + omega3 ^ 2 * v =
      -(u + v) / 2 - (Complex.I * (Real.sqrt 3 : ℂ) / 2) * (v - u) := by
  rw [omega3_sq, omega3_def]
  ring

/-- Expansion of `ω^2 * u + ω * v` in terms of `u + v` and `v - u`. -/
theorem omega_combo_conj_eq {u v : ℂ} :
    omega3 ^ 2 * u + omega3 * v =
      -(u + v) / 2 + (Complex.I * (Real.sqrt 3 : ℂ) / 2) * (v - u) := by
  rw [omega3_sq, omega3_def]
  ring

/-- Principal cube root cubed equals `z` when `0 < z.re`. -/
theorem cpow_third_cube_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    (z ^ ((1 : ℂ) / 3)) ^ 3 = z := by
  have hne : z ≠ 0 := fun h0 ↦ by simp [h0] at hz
  rw [pow_three, ← mul_assoc, ← Complex.cpow_add _ _ hne, ← Complex.cpow_add _ _ hne]
  norm_num

/-- Principal square root of a negative real `-r` (`r > 0`) is `i * √r`. -/
theorem ofReal_neg_cpow_half {r : ℝ} (hr : 0 < r) :
    ((-r : ℝ) : ℂ) ^ ((1 : ℂ) / 2) = Complex.I * (Real.sqrt r : ℂ) := by
  have hne : ((-r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hnorm : ‖((-r : ℝ) : ℂ)‖ = r := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith), neg_neg]
  have hlog : Complex.log ((-r : ℝ) : ℂ) = (Real.log r : ℂ) + (Real.pi : ℂ) * Complex.I := by
    apply Complex.ext
    · rw [Complex.log_re, hnorm, Complex.add_re, Complex.ofReal_re, mul_comm, Complex.I_mul_re,
        Complex.ofReal_im, neg_zero, add_zero]
    · rw [Complex.log_im, Complex.arg_ofReal_of_neg (by linarith), Complex.add_im,
        Complex.ofReal_im, zero_add, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero]
  rw [Complex.cpow_def_of_ne_zero hne, hlog]
  have hexp :
      ((Real.log r : ℂ) + (Real.pi : ℂ) * Complex.I) * ((1 : ℂ) / 2) =
        ((1 / 2 * Real.log r : ℝ) : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hexp, Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hre : Complex.exp ((1 / 2 * Real.log r : ℝ) : ℂ) = (Real.sqrt r : ℂ) := by
    rw [← Complex.ofReal_exp, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hr]
    congr 1
    ring
  rw [hre, mul_comm]
  simp

/-- Product `(1 - i y)^(1/3) * (1 + i y)^(1/3) = (1 + y^2)^(1/3)` for `|y| < 1`. -/
theorem cpow_third_mul_of_norm_lt_one {y : ℝ} (_hy : |y| < 1) :
    ((1 : ℂ) - Complex.I * y) ^ ((1 : ℂ) / 3) *
      ((1 : ℂ) + Complex.I * y) ^ ((1 : ℂ) / 3) =
      (((1 + y ^ 2 : ℝ) ^ ((1 : ℝ) / 3) : ℝ) : ℂ) := by
  set w : ℂ := 1 + Complex.I * y
  have hw_re : 0 < w.re := by simp [w]
  have hw_slit : w ∈ Complex.slitPlane := Or.inl hw_re
  have hw_arg : w.arg ≠ Real.pi := by
    have hlt := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw_re)
    linarith [(abs_lt.mp hlt).2, Real.pi_pos]
  have hstar : (1 : ℂ) - Complex.I * y = (starRingEnd ℂ) w := by
    simp [w, Complex.conj_ofReal]
    ring
  have hconj : ((starRingEnd ℂ) w) ^ ((1 : ℂ) / 3) =
      (starRingEnd ℂ) (w ^ ((1 : ℂ) / 3)) := by
    have h := Complex.conj_cpow w ((1 : ℂ) / 3) hw_arg
    have h1 : (starRingEnd ℂ) ((1 : ℂ) / 3) = (1 : ℂ) / 3 := by
      simp only [map_div₀, map_one, map_ofNat]
    rw [h1] at h
    exact h
  rw [hstar, hconj, mul_comm, Complex.mul_conj']
  have hnorm : ‖w‖ = Real.sqrt (1 + y ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp [w, pow_two]
  have hnorm3 : ‖w ^ ((1 : ℂ) / 3)‖ = ‖w‖ ^ ((1 : ℝ) / 3) := by
    rw [Complex.norm_cpow_of_ne_zero (Complex.slitPlane_ne_zero hw_slit)]
    have hre : ((1 : ℂ) / 3).re = (1 : ℝ) / 3 := by norm_num
    have him : ((1 : ℂ) / 3).im = 0 := by norm_num
    rw [hre, him, mul_zero, Real.exp_zero, div_one]
  rw [hnorm3, hnorm]
  have h1y : 0 ≤ 1 + y ^ 2 := by positivity
  rw [← Complex.ofReal_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul h1y,
    ← Real.rpow_mul h1y]
  norm_cast
  congr 1
  ring

/-- Coercing the real cubic discriminant to `ℂ` matches the complex discriminant. -/
theorem trinomialDiscriminant_three_ofReal (p q : ℝ) :
    ((trinomialDiscriminant 3 p q : ℝ) : ℂ) = trinomialDiscriminant 3 (p : ℂ) (q : ℂ) := by
  rw [trinomialDiscriminant_three_eq, trinomialDiscriminant_three_eq]
  push_cast
  ring

/-! ### 2. Convergence Theorems on `‖z‖ ≤ 1` and `1 < ‖z‖` -/

private lemma ascPochhammer_eval_ofReal (a : ℝ) (n : ℕ) :
    (ascPochhammer ℂ n).eval (a : ℂ) = (((ascPochhammer ℝ n).eval a : ℝ) : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ih]
    push_cast
    ring

/-- Coercing `ordinaryHypergeometricCoefficient` from `ℝ` to `ℂ`. -/
theorem ordinaryHypergeometricCoefficient_ofReal (a b c : ℝ) (n : ℕ) :
    ordinaryHypergeometricCoefficient (a : ℂ) b c n =
      ((ordinaryHypergeometricCoefficient a b c n : ℝ) : ℂ) := by
  rw [ordinaryHypergeometricCoefficient, ordinaryHypergeometricCoefficient,
    ascPochhammer_eval_ofReal, ascPochhammer_eval_ofReal, ascPochhammer_eval_ofReal]
  push_cast
  rfl

/-- Absolute convergence of `∑ coeff(a,b,c;n) z^n` on `‖z‖ ≤ 1` when `0 < c - a - b`. -/
theorem summable_norm_ordinaryHypergeometric_of_norm_le_one {a b c : ℝ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hcab : 0 < c - a - b) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Summable (fun n : ℕ ↦ ‖ordinaryHypergeometricCoefficient (a : ℂ) b c n * z ^ n‖) := by
  have hR := Real.summable_ordinaryHypergeometricCoefficient hc hcab
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hR
  rw [norm_mul, ordinaryHypergeometricCoefficient_ofReal, Complex.norm_real, Real.norm_eq_abs,
    norm_pow]
  calc
    |ordinaryHypergeometricCoefficient a b c n| * ‖z‖ ^ n
      ≤ |ordinaryHypergeometricCoefficient a b c n| * 1 ^ n :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz n) (abs_nonneg _)
    _ = |ordinaryHypergeometricCoefficient a b c n| := by ring

/-- Real absolute convergence of `∑ coeff(a,b,c;n) x^n` on `|x| ≤ 1` when `0 < c - a - b`. -/
theorem summable_abs_ordinaryHypergeometric_of_abs_le_one {a b c : ℝ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hcab : 0 < c - a - b) {x : ℝ} (hx : |x| ≤ 1) :
    Summable (fun n : ℕ ↦ |ordinaryHypergeometricCoefficient a b c n * x ^ n|) := by
  have hR := Real.summable_ordinaryHypergeometricCoefficient hc hcab
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun n ↦ ?_) hR
  rw [abs_mul, abs_pow]
  calc
    |ordinaryHypergeometricCoefficient a b c n| * |x| ^ n
      ≤ |ordinaryHypergeometricCoefficient a b c n| * 1 ^ n :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) hx n) (abs_nonneg _)
    _ = |ordinaryHypergeometricCoefficient a b c n| := by ring

/-- Non-convergence of `∑ coeff(a,b,c;n) z^n` outside the unit disk (`1 < ‖z‖`) whenever none
of `a, b, c` is a nonpositive integer. -/
theorem not_summable_ordinaryHypergeometric_of_one_lt_norm {a b c z : ℂ}
    (ha : ∀ n : ℕ, a + n ≠ 0) (hb : ∀ n : ℕ, b + n ≠ 0) (hc : ∀ n : ℕ, c + n ≠ 0)
    (hz : 1 < ‖z‖) :
    ¬ Summable (fun n : ℕ ↦ ordinaryHypergeometricCoefficient a b c n * z ^ n) := by
  intro hs
  have ht := hs.tendsto_atTop_zero.norm
  rw [norm_zero] at ht
  let f : ℕ → ℂ := fun n ↦ ordinaryHypergeometricCoefficient a b c n * z ^ n
  have hfnz : ∀ n : ℕ, f n ≠ 0 := by
    intro n
    have ha' : (ascPochhammer ℂ n).eval a ≠ 0 := by
      rw [Ne, ascPochhammer_eval_eq_zero_iff]
      rintro ⟨j, _, hj⟩
      exact ha j (by simpa [add_comm] using eq_neg_iff_add_eq_zero.mp hj)
    have hb' : (ascPochhammer ℂ n).eval b ≠ 0 := by
      rw [Ne, ascPochhammer_eval_eq_zero_iff]
      rintro ⟨j, _, hj⟩
      exact hb j (by simpa [add_comm] using eq_neg_iff_add_eq_zero.mp hj)
    have hc' : (ascPochhammer ℂ n).eval c ≠ 0 := by
      rw [Ne, ascPochhammer_eval_eq_zero_iff]
      rintro ⟨j, _, hj⟩
      exact hc j (by simpa [add_comm] using eq_neg_iff_add_eq_zero.mp hj)
    have hn' : (Nat.factorial n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hz' : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hf_eq : f n =
        (ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval b /
          ((ascPochhammer ℂ n).eval c * (Nat.factorial n : ℂ)) * z ^ n := by
      simp only [f, ordinaryHypergeometricCoefficient]
      ring
    rw [hf_eq]
    exact mul_ne_zero (div_ne_zero (mul_ne_zero ha' hb') (mul_ne_zero hc' hn')) (pow_ne_zero n hz')
  have hratio : ∀ n : ℕ,
      f (n + 1) = ((a + n) * (b + n) / ((c + n) * (n + 1 : ℂ)) * z) * f n := by
    intro n
    simp only [f, ordinaryHypergeometricCoefficient, ascPochhammer_succ_eval,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    field_simp [hc n, Nat.cast_ne_zero.mpr n.factorial_ne_zero,
      show (n : ℂ) + 1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero n]
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℂ)⁻¹)) atTop (𝓝 0) := by
    have hR : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa [Function.comp_def] using
      (Complex.continuous_ofReal.continuousAt.tendsto.comp hR)
  have hlim_q :
      Tendsto (fun n : ℕ ↦ (a + n) * (b + n) / ((c + n) * (n + 1 : ℂ))) atTop (𝓝 1) := by
    have hEq : ∀ᶠ n : ℕ in atTop,
        (a + n) * (b + n) / ((c + n) * (n + 1 : ℂ)) =
          ((a * (n : ℂ)⁻¹ + 1) * (b * (n : ℂ)⁻¹ + 1)) /
            ((c * (n : ℂ)⁻¹ + 1) * ((n : ℂ)⁻¹ + 1)) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hnp1 : (n : ℂ) + 1 ≠ 0 := by
        intro h0
        have hnat : ((n + 1 : ℕ) : ℂ) = 0 := by push_cast; exact h0
        exact absurd (Nat.cast_eq_zero.mp hnat) (by omega)
      have ha_q : a * (n : ℂ)⁻¹ + 1 = (a + n) / n := by field_simp [hnC]
      have hb_q : b * (n : ℂ)⁻¹ + 1 = (b + n) / n := by field_simp [hnC]
      have hc_q : c * (n : ℂ)⁻¹ + 1 = (c + n) / n := by field_simp [hnC]
      have hn_q : (n : ℂ)⁻¹ + 1 = (n + 1) / n := by field_simp [hnC]; ring
      rw [ha_q, hb_q, hc_q, hn_q]
      field_simp [hnC, hc n, hnp1]
    have hlim' :
        Tendsto (fun n : ℕ ↦
          ((a * (n : ℂ)⁻¹ + 1) * (b * (n : ℂ)⁻¹ + 1)) /
            ((c * (n : ℂ)⁻¹ + 1) * ((n : ℂ)⁻¹ + 1))) atTop (𝓝 1) := by
      have hnum :
          Tendsto (fun n : ℕ ↦ (a * (n : ℂ)⁻¹ + 1) * (b * (n : ℂ)⁻¹ + 1))
            atTop (𝓝 ((a * 0 + 1) * (b * 0 + 1))) :=
        ((tendsto_const_nhds.mul hinv).add tendsto_const_nhds).mul
          ((tendsto_const_nhds.mul hinv).add tendsto_const_nhds)
      have hden :
          Tendsto (fun n : ℕ ↦ (c * (n : ℂ)⁻¹ + 1) * ((n : ℂ)⁻¹ + 1))
            atTop (𝓝 ((c * 0 + 1) * (0 + 1))) :=
        ((tendsto_const_nhds.mul hinv).add tendsto_const_nhds).mul (hinv.add tendsto_const_nhds)
      have hdiv : Tendsto (fun n : ℕ ↦
          ((a * (n : ℂ)⁻¹ + 1) * (b * (n : ℂ)⁻¹ + 1)) /
            ((c * (n : ℂ)⁻¹ + 1) * ((n : ℂ)⁻¹ + 1)))
          atTop (𝓝 (((a * 0 + 1) * (b * 0 + 1)) / ((c * 0 + 1) * (0 + 1)))) :=
        hnum.div hden (by norm_num)
      simpa using hdiv
    exact hlim'.congr' (hEq.mono fun _ h ↦ h.symm)
  have hlim_r :
      Tendsto (fun n : ℕ ↦ ‖(a + n) * (b + n) / ((c + n) * (n + 1 : ℂ)) * z‖)
        atTop (𝓝 ‖z‖) := by
    simpa using (hlim_q.mul tendsto_const_nhds).norm
  have hge : ∀ᶠ n : ℕ in atTop,
      1 ≤ ‖(a + n) * (b + n) / ((c + n) * (n + 1 : ℂ)) * z‖ :=
    (hlim_r.eventually (lt_mem_nhds hz)).mono fun _ h ↦ h.le
  rw [eventually_atTop] at hge
  obtain ⟨N, hN⟩ := hge
  have hmono : ∀ m : ℕ, ‖f N‖ ≤ ‖f (N + m)‖ := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hstep : ‖f (N + (m + 1))‖ =
          ‖(a + ↑(N + m)) * (b + ↑(N + m)) / ((c + ↑(N + m)) * (↑(N + m) + 1)) * z‖ *
            ‖f (N + m)‖ := by
        rw [← add_assoc, hratio, norm_mul]
      rw [hstep]
      calc
        ‖f N‖ ≤ 1 * ‖f (N + m)‖ := by simpa using ih
        _ ≤ ‖(a + ↑(N + m)) * (b + ↑(N + m)) /
                ((c + ↑(N + m)) * (↑(N + m) + 1)) * z‖ * ‖f (N + m)‖ :=
            mul_le_mul_of_nonneg_right (hN (N + m) (Nat.le_add_right N m)) (norm_nonneg _)
  have hpos : 0 < ‖f N‖ := norm_pos_iff.mpr (hfnz N)
  have hlt := (ht.eventually (gt_mem_nhds hpos)).and (eventually_ge_atTop N)
  obtain ⟨k, hlt_k, hNk⟩ := hlt.exists
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hNk
  have : ‖f (N + m)‖ < ‖f N‖ := hlt_k
  linarith [hmono m]

/-- Real non-convergence outside `[-1, 1]`. -/
theorem not_summable_real_ordinaryHypergeometric_of_one_lt_abs {a b c x : ℝ}
    (ha : ∀ n : ℕ, a + n ≠ 0) (hb : ∀ n : ℕ, b + n ≠ 0) (hc : ∀ n : ℕ, c + n ≠ 0)
    (hx : 1 < |x|) :
    ¬ Summable (fun n : ℕ ↦ ordinaryHypergeometricCoefficient a b c n * x ^ n) := by
  intro hs
  have hsC : Summable (fun n : ℕ ↦
      ordinaryHypergeometricCoefficient (a : ℂ) b c n * (x : ℂ) ^ n) := by
    have h1 := Complex.ofRealCLM.summable hs
    refine h1.congr fun n ↦ ?_
    change ((ordinaryHypergeometricCoefficient a b c n * x ^ n : ℝ) : ℂ) = _
    rw [ordinaryHypergeometricCoefficient_ofReal]
    push_cast
    rfl
  refine not_summable_ordinaryHypergeometric_of_one_lt_norm (a := (a : ℂ)) (b := (b : ℂ))
    (c := (c : ℂ)) (z := (x : ℂ)) ?_ ?_ ?_
    (by simpa [Complex.norm_real, Real.norm_eq_abs] using hx) hsC
  · exact fun n h ↦ ha n (Complex.ofReal_injective (by simpa using h))
  · exact fun n h ↦ hb n (Complex.ofReal_injective (by simpa using h))
  · exact fun n h ↦ hc n (Complex.ofReal_injective (by simpa using h))

/-! ### 3. Exact Gamma Coefficient Identities for Section 2 and Appendix B -/

private lemma gamma_three_halves : Real.Gamma (3 / 2 : ℝ) = Real.sqrt Real.pi / 2 := by
  rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq]
  ring

private lemma gamma_seven_sixths : Real.Gamma (7 / 6 : ℝ) = (1 / 6 : ℝ) * Real.Gamma (1 / 6) := by
  rw [show (7 / 6 : ℝ) = 1 / 6 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]

private lemma gamma_neg_half : Real.Gamma (-(1 / 2 : ℝ)) = -2 * Real.sqrt Real.pi := by
  have h := Real.Gamma_add_one (by norm_num : (-(1 / 2 : ℝ)) ≠ 0)
  rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Real.Gamma_one_half_eq] at h
  linarith

private lemma gamma_neg_third : Real.Gamma (-(1 / 3 : ℝ)) = -3 * Real.Gamma (2 / 3) := by
  have h := Real.Gamma_add_one (by norm_num : (-(1 / 3 : ℝ)) ≠ 0)
  rw [show -(1 / 3 : ℝ) + 1 = 2 / 3 by norm_num] at h
  linarith

private lemma gamma_neg_sixth : Real.Gamma (-(1 / 6 : ℝ)) = -6 * Real.Gamma (5 / 6) := by
  have h := Real.Gamma_add_one (by norm_num : (-(1 / 6 : ℝ)) ≠ 0)
  rw [show -(1 / 6 : ℝ) + 1 = 5 / 6 by norm_num] at h
  linarith

private lemma gamma_sixth_mul_five_sixths :
    Real.Gamma (1 / 6 : ℝ) * Real.Gamma (5 / 6 : ℝ) = 2 * Real.pi := by
  have h := Real.Gamma_mul_Gamma_one_sub (1 / 6 : ℝ)
  rw [show (1 : ℝ) - 1 / 6 = 5 / 6 by norm_num,
    show Real.pi * (1 / 6 : ℝ) = Real.pi / 6 by ring, Real.sin_pi_div_six] at h
  linarith

private lemma gamma_third_mul_two_thirds :
    Real.Gamma (1 / 3 : ℝ) * Real.Gamma (2 / 3 : ℝ) = 2 * Real.pi / Real.sqrt 3 := by
  have h := Real.Gamma_mul_Gamma_one_sub (1 / 3 : ℝ)
  rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num,
    show Real.pi * (1 / 3 : ℝ) = Real.pi / 3 by ring, Real.sin_pi_div_three] at h
  have h3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  field_simp [h3] at h ⊢
  linarith

/-- First Gamma coefficient in `eq:rho0 → eq:rhoprime` (`CC26_4.tex:322,326`). -/
theorem gamma_ratio_rho0_first :
    Real.Gamma (3 / 2 : ℝ) * Real.Gamma (1 / 3 : ℝ) /
        (Real.Gamma (7 / 6 : ℝ) * Real.Gamma (2 / 3 : ℝ)) =
      3 / (2 : ℝ) ^ ((2 : ℝ) / 3) := by
  have hdup := Real.Gamma_two_mul_eq (1 / 6 : ℝ)
  rw [show 2 * (1 / 6 : ℝ) = 1 / 3 by norm_num,
    show (1 / 6 : ℝ) + 1 / 2 = 2 / 3 by norm_num,
    show (1 / 3 : ℝ) - 1 = -(2 / 3 : ℝ) by norm_num,
    Real.Gamma_one_half_eq, Real.rpow_neg (by norm_num)] at hdup
  have hg16 : Real.Gamma (1 / 6 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hg23 : Real.Gamma (2 / 3 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hpi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have h2 : (2 : ℝ) ^ ((2 : ℝ) / 3) ≠ 0 := by positivity
  rw [gamma_three_halves, gamma_seven_sixths, hdup]
  field_simp [hg16, hg23, hpi, h2]
  ring

/-- Second Gamma coefficient in `eq:rho0 → eq:rhoprime` (`CC26_4.tex:324,327`). -/
theorem gamma_ratio_rho0_second :
    Real.Gamma (3 / 2 : ℝ) * Real.Gamma (-(1 / 3 : ℝ)) /
        (Real.Gamma (1 / 3 : ℝ) * Real.Gamma (5 / 6 : ℝ)) =
      -3 / (2 : ℝ) ^ ((4 : ℝ) / 3) := by
  have hdup := Real.Gamma_two_mul_eq (1 / 3 : ℝ)
  rw [show 2 * (1 / 3 : ℝ) = 2 / 3 by norm_num,
    show (1 / 3 : ℝ) + 1 / 2 = 5 / 6 by norm_num,
    show (2 / 3 : ℝ) - 1 = -(1 / 3 : ℝ) by norm_num,
    Real.Gamma_one_half_eq, Real.rpow_neg (by norm_num)] at hdup
  have hg13 : Real.Gamma (1 / 3 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hg56 : Real.Gamma (5 / 6 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hpi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have h243 : (2 : ℝ) ^ ((4 : ℝ) / 3) = 2 * (2 : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [show (4 : ℝ) / 3 = 1 + 1 / 3 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one]
  have h2 : (2 : ℝ) ^ ((1 : ℝ) / 3) ≠ 0 := by positivity
  rw [gamma_three_halves, gamma_neg_third, hdup, h243]
  field_simp [hg13, hg56, hpi, h2]

/-- First Gamma coefficient in `eq:Fsprime` (`CC26_4.tex:345,349`). -/
theorem gamma_ratio_fs_first :
    Real.Gamma (1 / 2 : ℝ) * Real.Gamma (1 / 3 : ℝ) /
        (Real.Gamma (2 / 3 : ℝ) * Real.Gamma (1 / 6 : ℝ)) =
      1 / (2 : ℝ) ^ ((2 : ℝ) / 3) := by
  have hdup := Real.Gamma_two_mul_eq (1 / 6 : ℝ)
  rw [show 2 * (1 / 6 : ℝ) = 1 / 3 by norm_num,
    show (1 / 6 : ℝ) + 1 / 2 = 2 / 3 by norm_num,
    show (1 / 3 : ℝ) - 1 = -(2 / 3 : ℝ) by norm_num,
    Real.Gamma_one_half_eq, Real.rpow_neg (by norm_num)] at hdup
  have hg16 : Real.Gamma (1 / 6 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hg23 : Real.Gamma (2 / 3 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hpi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have h2 : (2 : ℝ) ^ ((2 : ℝ) / 3) ≠ 0 := by positivity
  rw [Real.Gamma_one_half_eq, hdup]
  field_simp [hg16, hg23, hpi, h2]

/-- Second Gamma coefficient in `eq:Fsprime` (`CC26_4.tex:347,350`). -/
theorem gamma_ratio_fs_second :
    Real.Gamma (1 / 2 : ℝ) * Real.Gamma (-(1 / 3 : ℝ)) /
        (Real.Gamma (-(1 / 6 : ℝ)) * Real.Gamma (1 / 3 : ℝ)) =
      1 / (2 : ℝ) ^ ((4 : ℝ) / 3) := by
  have hdup := Real.Gamma_two_mul_eq (1 / 3 : ℝ)
  rw [show 2 * (1 / 3 : ℝ) = 2 / 3 by norm_num,
    show (1 / 3 : ℝ) + 1 / 2 = 5 / 6 by norm_num,
    show (2 / 3 : ℝ) - 1 = -(1 / 3 : ℝ) by norm_num,
    Real.Gamma_one_half_eq, Real.rpow_neg (by norm_num)] at hdup
  have hg13 : Real.Gamma (1 / 3 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hg56 : Real.Gamma (5 / 6 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hpi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have h243 : (2 : ℝ) ^ ((4 : ℝ) / 3) = 2 * (2 : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [show (4 : ℝ) / 3 = 1 + 1 / 3 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one]
  have h2 : (2 : ℝ) ^ ((1 : ℝ) / 3) ≠ 0 := by positivity
  rw [Real.Gamma_one_half_eq, gamma_neg_third, gamma_neg_sixth, hdup, h243]
  field_simp [hg13, hg56, hpi, h2]
  ring

/-- First Gamma ratio in Appendix B connection for `₂F₁(1/3, 2/3; 3/2; ·)` (`CC26_4.tex:1024`). -/
theorem gamma_ratio_birk_one_first :
    Real.Gamma (3 / 2 : ℝ) * Real.Gamma (1 / 2 : ℝ) /
        (Real.Gamma (7 / 6 : ℝ) * Real.Gamma (5 / 6 : ℝ)) = 3 / 2 := by
  have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
  rw [gamma_three_halves, Real.Gamma_one_half_eq, gamma_seven_sixths, mul_assoc (1 / 6 : ℝ),
    gamma_sixth_mul_five_sixths]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  calc
    Real.sqrt Real.pi / 2 * Real.sqrt Real.pi / (1 / 6 * (2 * Real.pi))
      = (Real.sqrt Real.pi * Real.sqrt Real.pi) / 2 / (Real.pi / 3) := by ring
    _ = Real.pi / 2 / (Real.pi / 3) := by rw [hsq]
    _ = 3 / 2 := by field_simp [hpi_ne]

/-- Second Gamma ratio in Appendix B connection for `₂F₁(1/3, 2/3; 3/2; ·)` (`CC26_4.tex:1026`). -/
theorem gamma_ratio_birk_one_second :
    Real.Gamma (3 / 2 : ℝ) * Real.Gamma (-(1 / 2 : ℝ)) /
        (Real.Gamma (1 / 3 : ℝ) * Real.Gamma (2 / 3 : ℝ)) = -Real.sqrt 3 / 2 := by
  have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
  have h3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [gamma_three_halves, gamma_neg_half, gamma_third_mul_two_thirds]
  calc
    Real.sqrt Real.pi / 2 * (-2 * Real.sqrt Real.pi) / (2 * Real.pi / Real.sqrt 3)
      = -(Real.sqrt Real.pi * Real.sqrt Real.pi) / (2 * Real.pi / Real.sqrt 3) := by ring
    _ = -Real.pi / (2 * Real.pi / Real.sqrt 3) := by rw [hsq]
    _ = -Real.sqrt 3 / 2 := by field_simp [hpi_ne, h3]

/-- First Gamma ratio in Appendix B connection for `₂F₁(-1/6, 1/6; 1/2; ·)` (`CC26_4.tex:1059`). -/
theorem gamma_ratio_birk_two_first :
    Real.Gamma (1 / 2 : ℝ) * Real.Gamma (1 / 2 : ℝ) /
        (Real.Gamma (2 / 3 : ℝ) * Real.Gamma (1 / 3 : ℝ)) = Real.sqrt 3 / 2 := by
  have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
  have h3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [Real.Gamma_one_half_eq, hsq, mul_comm (Real.Gamma (2 / 3 : ℝ)), gamma_third_mul_two_thirds]
  field_simp [hpi_ne, h3]

/-- Second Gamma ratio in Appendix B connection for `₂F₁(-1/6, 1/6; 1/2; ·)` (`CC26_4.tex:1060`). -/
theorem gamma_ratio_birk_two_second :
    Real.Gamma (1 / 2 : ℝ) * Real.Gamma (-(1 / 2 : ℝ)) /
        (Real.Gamma (-(1 / 6 : ℝ)) * Real.Gamma (1 / 6 : ℝ)) = 1 / 6 := by
  have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [Real.Gamma_one_half_eq, gamma_neg_half, gamma_neg_sixth, mul_assoc (-6 : ℝ),
    mul_comm (Real.Gamma (5 / 6 : ℝ)), gamma_sixth_mul_five_sixths]
  calc
    Real.sqrt Real.pi * (-2 * Real.sqrt Real.pi) / (-6 * (2 * Real.pi))
      = (-2 * (Real.sqrt Real.pi * Real.sqrt Real.pi)) / (-12 * Real.pi) := by ring
    _ = (-2 * Real.pi) / (-12 * Real.pi) := by rw [hsq]
    _ = 1 / 6 := by field_simp [hpi_ne]; norm_num

end

end Papers.arxiv_2606_23750
