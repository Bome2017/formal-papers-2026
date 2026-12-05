module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Meikle, Adri Olde Daalhuis,
   "Second-Order Linear $q$-Difference Equations", arXiv:2611.12688 (v1),
   https://arxiv.org/abs/2611.12688v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_12688.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Papers.arxiv_2611_12688.UniversalPeriodic

/-!
# $\tau$-Integrals, $\hat{q}$, and Universal Periodic Factor Bounds (§11.4)

Logarithmic $\tau$-integral representation (11.10) of $v_{n,E}(z)$ and $v_{n,\theta}(z)$, and
sharp 8-digit numerical bounds at $q = 1/2$, $z = 1/1000$, $\lambda = 6/5$ for $\hat{q}(1/2)$,
$P_q^{(c)}(z)$, and $P_q^{(d)}(z; \lambda)$.
-/

public section

namespace Papers.arxiv_2611_12688

open Complex Filter MeasureTheory Metric Set
open scoped BigOperators Real Topology

private lemma integral_Ioi_eq_integral_univ_exp (f : ℝ → ℂ) :
    (∫ t in Set.Ioi (0 : ℝ), f t) = ∫ τ : ℝ, (Real.exp τ : ℂ) * f (Real.exp τ) := by
  have hderiv : ∀ τ ∈ (Set.univ : Set ℝ),
      HasDerivWithinAt Real.exp (Real.exp τ) Set.univ τ := fun τ _ ↦
    (Real.hasDerivAt_exp τ).hasDerivWithinAt
  rw [← Real.range_exp, ← Set.image_univ,
    MeasureTheory.integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hderiv
      Real.exp_injective.injOn,
    MeasureTheory.setIntegral_univ]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
  dsimp only; rw [abs_of_pos (Real.exp_pos τ), Complex.real_smul]

/-- Logarithmic $\tau$-integral representation (11.10) of $v_{n,E}(z)$ via $t = e^\tau$. -/
theorem vHyperE_eq_tau_integral (q : ℝ) (n : ℕ) (z : ℂ) :
    vHyperE q n z =
      (q : ℂ) ^ (((n : ℤ) * ((n : ℤ) - 5)) / 2) *
        ∫ τ : ℝ, (Real.exp ((n : ℝ) * τ) : ℂ) *
          kappaE q ((Real.exp τ : ℂ) / ((q : ℂ) * z)) / (1 + (Real.exp τ : ℂ)) := by
  rw [vHyperE_def, integral_Ioi_eq_integral_univ_exp]
  refine congr_arg _ (MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_))
  have hne : (Real.exp τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero τ)
  dsimp only
  rw [show ((Real.exp τ : ℂ) ^ ((n : ℤ) - 1)) =
      (Real.exp τ : ℂ) ^ (n : ℤ) * (Real.exp τ : ℂ)⁻¹ by
    rw [sub_eq_add_neg, zpow_add₀ hne, zpow_neg_one],
    zpow_natCast, ← Complex.ofReal_pow, ← Real.exp_nat_mul]
  field_simp [hne]

/-- Logarithmic $\tau$-integral representation (11.10) of $v_{n,\theta}(z)$ via $t = e^\tau$. -/
theorem vHyperTheta_eq_tau_integral (q : ℝ) (n : ℕ) (z : ℂ) :
    vHyperTheta q n z =
      (q : ℂ) ^ (((n : ℤ) * ((n : ℤ) - 5)) / 2) *
        ∫ τ : ℝ, (Real.exp ((n : ℝ) * τ) : ℂ) *
          kappaTheta q ((Real.exp τ : ℂ) / ((q : ℂ) * z)) / (1 + (Real.exp τ : ℂ)) := by
  rw [vHyperTheta_def, integral_Ioi_eq_integral_univ_exp]
  refine congr_arg _ (MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_))
  have hne : (Real.exp τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero τ)
  dsimp only
  rw [show ((Real.exp τ : ℂ) ^ ((n : ℤ) - 1)) =
      (Real.exp τ : ℂ) ^ (n : ℤ) * (Real.exp τ : ℂ)⁻¹ by
    rw [sub_eq_add_neg, zpow_add₀ hne, zpow_neg_one],
    zpow_natCast, ← Complex.ofReal_pow, ← Real.exp_nat_mul]
  field_simp [hne]

private lemma log_half_eq : Real.log (1 / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]

private lemma log_milli_eq : Real.log (1 / 1000) = -3 * (Real.log 2 + Real.log 5) := by
  rw [one_div, Real.log_inv, show (1000 : ℝ) = 10 ^ 3 by norm_num, Real.log_pow, Real.log_ten_eq]
  ring

private lemma log_six_fifths_eq : Real.log (6 / 5) = Real.log 2 + Real.log 3 - Real.log 5 := by
  rw [Real.log_div (by norm_num) (by norm_num), show (6 : ℝ) = 2 * 3 by norm_num,
    Real.log_mul (by norm_num) (by norm_num)]

private lemma log_1200_eq : Real.log 1200 = 4 * Real.log 2 + Real.log 3 + 2 * Real.log 5 := by
  rw [show (1200 : ℝ) = 2 ^ 4 * 3 * 5 ^ 2 by norm_num,
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow]
  norm_num

private lemma two_pi_div_log_two_bounds :
    |(2 * Real.pi / Real.log 2) - 9064720284 / 10 ^ 9| < 1 / 10 ^ 8 := by
  obtain ⟨_, _⟩ := abs_sub_le_iff.mp Real.log_two_near_10
  have hpi_lo := Real.pi_gt_d20; have hpi_hi := Real.pi_lt_d20
  have h1 : (9064720284 / 10 ^ 9 - 1 / 10 ^ 8 : ℝ) < 2 * Real.pi / Real.log 2 :=
    (by norm_num : (9064720284 / 10 ^ 9 - 1 / 10 ^ 8 : ℝ) <
      2 * 3.14159265358979323846 / (287209 / 414355 + 1 / 10 ^ 10)).trans_le
      (div_le_div₀ (by positivity) (by linarith) (Real.log_pos one_lt_two) (by linarith))
  have hc : 2 * Real.pi / Real.log 2 ≤
      2 * 3.14159265358979323847 / (287209 / 414355 - 1 / 10 ^ 10) :=
    div_le_div₀ (by norm_num) (by linarith) (by norm_num) (by linarith)
  have h2 : 2 * Real.pi / Real.log 2 < 9064720284 / 10 ^ 9 + 1 / 10 ^ 8 :=
    hc.trans_lt (by norm_num)
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Sharp 8-digit bound $\hat{q}(1/2) = 4.2885452 \times 10^{-13} \pm 10^{-20}$. -/
theorem qHat_half_bounds :
    |qHat (1 / 2) - 42885452 / 10 ^ 20| < 1 / 10 ^ 20 := by
  obtain ⟨_, _⟩ := abs_sub_le_iff.mp Real.log_two_near_10
  have hpi_lo := Real.pi_gt_d20; have hpi_hi := Real.pi_lt_d20
  have hx_lo : (28 + 47765864 / 10 ^ 8 : ℝ) ≤ 2 * Real.pi ^ 2 / Real.log 2 :=
    (by norm_num : (28 + 47765864 / 10 ^ 8 : ℝ) ≤
      2 * (3.14159265358979323846 : ℝ) ^ 2 / (287209 / 414355 + 1 / 10 ^ 10)).trans
      (div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hpi_lo.le) (by norm_num))
        (Real.log_pos one_lt_two) (by linarith))
  have hxc : 2 * Real.pi ^ 2 / Real.log 2 ≤
      2 * (3.14159265358979323847 : ℝ) ^ 2 / (287209 / 414355 - 1 / 10 ^ 10) :=
    div_le_div₀ (by norm_num)
      (mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [Real.pi_pos]) hpi_hi.le) (by norm_num))
      (by norm_num) (by linarith)
  have hx_hi : 2 * Real.pi ^ 2 / Real.log 2 ≤ 28 + 47765866 / 10 ^ 8 :=
    hxc.trans (by norm_num)
  have hq : qHat (1 / 2) =
      (Real.exp 1)⁻¹ ^ 28 * Real.exp (-(2 * Real.pi ^ 2 / Real.log 2 - 28)) := by
    rw [qHat_def, log_half_eq, div_neg,
      show -(2 * Real.pi ^ 2 / Real.log 2) =
        -(((28 : ℕ) : ℝ) * 1) + -(2 * Real.pi ^ 2 / Real.log 2 - 28) by norm_num; ring,
      Real.exp_add, Real.exp_neg, Real.exp_nat_mul, inv_pow]
  obtain ⟨_, _⟩ := abs_sub_le_iff.mp Real.exp_one_near_20
  have he_inv_lo : (133877442384 / 363916618873 - 1 / 10 ^ 20 : ℝ) ≤ (Real.exp 1)⁻¹ := by
    rw [le_inv_comm₀ (by positivity) (Real.exp_pos 1)]; linarith
  have he_inv_hi : (Real.exp 1)⁻¹ ≤ (133877442384 / 363916618873 + 1 / 10 ^ 20 : ℝ) := by
    rw [inv_le_comm₀ (Real.exp_pos 1) (by positivity)]; linarith
  have ha := abs_sub_le_iff.mp (Real.exp_bound (x := -(47765864 / 10 ^ 8 : ℝ)) (by norm_num)
    (n := 12) (by positivity))
  have hb := abs_sub_le_iff.mp (Real.exp_bound (x := -(47765866 / 10 ^ 8 : ℝ)) (by norm_num)
    (n := 12) (by positivity))
  have hea_hi : Real.exp (-(47765864 / 10 ^ 8 : ℝ)) ≤
      (∑ m ∈ Finset.range 12, (-(47765864 / 10 ^ 8 : ℝ)) ^ m / (m.factorial : ℝ)) +
        (47765864 / 10 ^ 8 : ℝ) ^ 12 * (13 / (Nat.factorial 12 * 12 : ℝ)) := by
    have := ha.2
    rw [abs_neg, abs_of_nonneg (by norm_num), Nat.succ_eq_add_one] at this
    push_cast at this; linarith
  have heb_lo : (∑ m ∈ Finset.range 12, (-(47765866 / 10 ^ 8 : ℝ)) ^ m / (m.factorial : ℝ)) -
      (47765866 / 10 ^ 8 : ℝ) ^ 12 * (13 / (Nat.factorial 12 * 12 : ℝ)) ≤
      Real.exp (-(47765866 / 10 ^ 8 : ℝ)) := by
    have := hb.1
    rw [abs_neg, abs_of_nonneg (by norm_num), Nat.succ_eq_add_one] at this
    push_cast at this; linarith
  have hlo : (42885452 / 10 ^ 20 - 1 / 10 ^ 20 : ℝ) < qHat (1 / 2) := by
    rw [hq]
    have hexp_lo : Real.exp (-(47765866 / 10 ^ 8 : ℝ)) ≤
        Real.exp (-(2 * Real.pi ^ 2 / Real.log 2 - 28)) :=
      Real.exp_le_exp.mpr (by linarith)
    have hm := mul_le_mul (pow_le_pow_left₀ (by norm_num) he_inv_lo 28)
      (heb_lo.trans hexp_lo)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by positivity)
    refine lt_of_lt_of_le ?_ hm
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hhi : qHat (1 / 2) < 42885452 / 10 ^ 20 + 1 / 10 ^ 20 := by
    rw [hq]
    have hexp_hi : Real.exp (-(2 * Real.pi ^ 2 / Real.log 2 - 28)) ≤
        Real.exp (-(47765864 / 10 ^ 8 : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith)
    have hm := mul_le_mul (pow_le_pow_left₀ (by positivity) he_inv_hi 28)
      (hexp_hi.trans hea_hi) (Real.exp_pos _).le (by positivity)
    refine lt_of_le_of_lt hm ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

private def sinPolyQ (u : ℚ) : ℚ :=
  u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040 + u ^ 9 / 362880 - u ^ 11 / 39916800 +
    u ^ 13 / 6227020800

private def cosPolyQ (u : ℚ) : ℚ :=
  1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 + u ^ 8 / 40320 - u ^ 10 / 3628800 +
    u ^ 12 / 479001600

private lemma real_sin_cos_poly_err {u : ℚ} (hu : |u| ≤ 1) :
    |Real.sin (u : ℝ) - (sinPolyQ u : ℝ)| ≤ 2 / 10 ^ 11 ∧
      |Real.cos (u : ℝ) - (cosPolyQ u : ℝ)| ≤ 2 / 10 ^ 11 := by
  have hx : ‖(u : ℂ) * Complex.I‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_I, mul_one, ← Complex.ofReal_ratCast, Complex.norm_real,
      Real.norm_eq_abs]
    exact_mod_cast hu
  have hI : ∀ k : ℕ, Complex.I ^ (k + 2) = -Complex.I ^ k := fun k ↦ by
    rw [pow_add, Complex.I_sq]; ring
  have hsum : ∑ m ∈ Finset.range 14, ((u : ℂ) * Complex.I) ^ m / (m.factorial : ℂ) =
      (cosPolyQ u : ℂ) + (sinPolyQ u : ℂ) * Complex.I := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, mul_pow, hI]
    dsimp [cosPolyQ, sinPolyQ]; push_cast; ring
  have hb0 := Complex.exp_bound hx (n := 14) (by positivity)
  have hb : ‖Complex.exp ((u : ℂ) * Complex.I) -
      ∑ m ∈ Finset.range 14, ((u : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)‖ ≤ 2 / 10 ^ 11 :=
    hb0.trans ((mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg _) hx)).trans
      (by norm_num [Nat.factorial]))
  rw [hsum] at hb
  have him := (Complex.abs_im_le_norm _).trans hb
  have hre := (Complex.abs_re_le_norm _).trans hb
  simp only [← Complex.ofReal_ratCast, Complex.sub_im, Complex.add_im, Complex.mul_im,
    Complex.ofReal_im, Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero,
    zero_add, Complex.exp_ofReal_mul_I_im] at him
  simp only [← Complex.ofReal_ratCast, Complex.sub_re, Complex.add_re, Complex.mul_re,
    Complex.ofReal_im, Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_zero,
    Complex.exp_ofReal_mul_I_re] at hre
  rw [mul_one, sub_self, add_zero] at hre
  exact ⟨him, hre⟩

private def ratGeomHarmSum (r : ℚ) : ℕ → ℚ
  | 0 => 0
  | n + 1 => ratGeomHarmSum r n + r ^ (n + 1) / ((n + 1 : ℕ) : ℚ)

private lemma ratGeomHarmSum_eq (r : ℚ) (N : ℕ) :
    ∑ i ∈ Finset.range N, r ^ (i + 1) / ((i + 1 : ℕ) : ℚ) = ratGeomHarmSum r N := by
  induction N with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ih, ratGeomHarmSum]

private lemma log_rat_sub_sum_le {r : ℚ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    |-Real.log (1 - (r : ℝ)) - ((ratGeomHarmSum r N : ℚ) : ℝ)| ≤
      (r : ℝ) ^ (N + 1) / (1 - (r : ℝ)) := by
  have hr_nn : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr0
  have hr_abs : |(r : ℝ)| < 1 := by rw [abs_of_nonneg hr_nn]; exact_mod_cast hr1
  have z := Real.abs_log_sub_add_sum_range_le hr_abs N
  rw [abs_of_nonneg hr_nn, add_comm] at z
  rw [← ratGeomHarmSum_eq]
  have heq : -Real.log (1 - (r : ℝ)) -
      ((∑ i ∈ Finset.range N, r ^ (i + 1) / ((i + 1 : ℕ) : ℚ) : ℚ) : ℝ) =
      -(Real.log (1 - (r : ℝ)) +
        ∑ i ∈ Finset.range N, (r : ℝ) ^ (i + 1) / ((i : ℝ) + 1)) := by
    push_cast; ring
  rw [heq, abs_neg]; exact z

private def saLogQ : ℚ := ratGeomHarmSum (1 / 3) 29
private def sbLogQ : ℚ := ratGeomHarmSum (1 / 5) 20
private def scLogQ : ℚ := ratGeomHarmSum (1 / 9) 15

private lemma log_two_three_five_near_13 :
    |Real.log 2 - 69314718055995 / 10 ^ 14| < 1 / 10 ^ 13 ∧
      |Real.log 3 - 109861228866810 / 10 ^ 14| < 1 / 10 ^ 13 ∧
      |Real.log 5 - 160943791243410 / 10 ^ 14| < 1 / 10 ^ 13 := by
  have ha0 := log_rat_sub_sum_le (r := 1 / 3) (by norm_num) (by norm_num) 29
  have hb0 := log_rat_sub_sum_le (r := 1 / 5) (by norm_num) (by norm_num) 20
  have hc0 := log_rat_sub_sum_le (r := 1 / 9) (by norm_num) (by norm_num) 15
  have hla : -Real.log (1 - ((1 / 3 : ℚ) : ℝ)) = Real.log 3 - Real.log 2 := by
    rw [show (1 - ((1 / 3 : ℚ) : ℝ)) = (2 / 3 : ℝ) by norm_num,
      Real.log_div (by norm_num) (by norm_num)]
    ring
  have hlb : -Real.log (1 - ((1 / 5 : ℚ) : ℝ)) = Real.log 5 - 2 * Real.log 2 := by
    rw [show (1 - ((1 / 5 : ℚ) : ℝ)) = (4 / 5 : ℝ) by norm_num,
      Real.log_div (by norm_num) (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hlc : -Real.log (1 - ((1 / 9 : ℚ) : ℝ)) = 2 * Real.log 3 - 3 * Real.log 2 := by
    rw [show (1 - ((1 / 9 : ℚ) : ℝ)) = (8 / 9 : ℝ) by norm_num,
      Real.log_div (by norm_num) (by norm_num),
      show (8 : ℝ) = 2 ^ 3 by norm_num, show (9 : ℝ) = 3 ^ 2 by norm_num,
      Real.log_pow, Real.log_pow]
    norm_num
  rw [hla] at ha0; rw [hlb] at hb0; rw [hlc] at hc0
  have ha' : |Real.log 3 - Real.log 2 - (saLogQ : ℝ)| ≤ 1 / 10 ^ 14 := ha0.trans (by norm_num)
  have hb' : |Real.log 5 - 2 * Real.log 2 - (sbLogQ : ℝ)| ≤ 1 / 10 ^ 14 := hb0.trans (by norm_num)
  have hc' : |2 * Real.log 3 - 3 * Real.log 2 - (scLogQ : ℝ)| ≤ 1 / 10 ^ 14 :=
    hc0.trans (by norm_num)
  have hq2 : |(2 * saLogQ - scLogQ) - 69314718055995 / 10 ^ 14| < 1 / 10 ^ 14 := by
    norm_num [saLogQ, scLogQ, ratGeomHarmSum]
  have hq3 : |(3 * saLogQ - scLogQ) - 109861228866810 / 10 ^ 14| < 1 / 10 ^ 14 := by
    norm_num [saLogQ, scLogQ, ratGeomHarmSum]
  have hq5 : |(4 * saLogQ + sbLogQ - 2 * scLogQ) - 160943791243410 / 10 ^ 14| < 1 / 10 ^ 14 := by
    norm_num [saLogQ, sbLogQ, scLogQ, ratGeomHarmSum]
  have hq2' : |2 * (saLogQ : ℝ) - (scLogQ : ℝ) - 69314718055995 / 10 ^ 14| < 1 / 10 ^ 14 := by
    simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
      Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr hq2
  have hq3' : |3 * (saLogQ : ℝ) - (scLogQ : ℝ) - 109861228866810 / 10 ^ 14| < 1 / 10 ^ 14 := by
    simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
      Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr hq3
  have hq5' :
      |4 * (saLogQ : ℝ) + (sbLogQ : ℝ) - 2 * (scLogQ : ℝ) - 160943791243410 / 10 ^ 14| <
        1 / 10 ^ 14 := by
    simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_add, Rat.cast_mul, Rat.cast_div,
      Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr hq5
  rw [abs_le] at ha' hb' hc'; rw [abs_lt] at hq2' hq3' hq5'
  refine ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩,
    abs_lt.mpr ⟨by linarith, by linarith⟩⟩

private lemma qHat_half_sinh_lb (m : ℕ) (hm : 1 ≤ m) :
    (1 / 4 : ℝ) * (qHat (1 / 2)) ^ (-(m : ℤ)) ≤
      |Real.sinh ((m : ℝ) * Real.log (qHat (1 / 2)))| := by
  have hqh := abs_lt.mp qHat_half_bounds
  have hqh_pos : 0 < qHat (1 / 2) := by rw [qHat_def]; exact Real.exp_pos _
  have hlog_neg : Real.log (qHat (1 / 2)) < 0 := Real.log_neg hqh_pos (by linarith)
  have hexp : Real.exp ((m : ℝ) * Real.log (qHat (1 / 2))) = (qHat (1 / 2)) ^ m := by
    rw [mul_comm, Real.exp_mul, Real.exp_log hqh_pos, Real.rpow_natCast]
  have hexp_neg :
      Real.exp (-((m : ℝ) * Real.log (qHat (1 / 2)))) = (qHat (1 / 2)) ^ (-(m : ℤ)) := by
    rw [Real.exp_neg, hexp, zpow_neg, zpow_natCast]
  have hneg_lt : (qHat (1 / 2)) ^ m ≤ (1 / 2 : ℝ) * (qHat (1 / 2)) ^ (-(m : ℤ)) := by
    have h1 : (qHat (1 / 2)) ^ m ≤ 1 / 2 :=
      (pow_le_pow_of_le_one hqh_pos.le (by linarith) hm).trans (by linarith)
    have h2 : (1 : ℝ) ≤ (qHat (1 / 2)) ^ (-(m : ℤ)) := by
      rw [zpow_neg, zpow_natCast]
      exact (one_le_inv₀ (pow_pos hqh_pos m)).mpr (pow_le_one₀ hqh_pos.le (by linarith))
    nlinarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  rw [Real.sinh_eq, hexp, hexp_neg,
    abs_of_neg (by linarith [hneg_lt, zpow_pos hqh_pos (-(m : ℤ))])]
  linarith

private lemma summable_sin_div_sinh_half (x : ℝ) :
    Summable fun n : ℕ ↦
      Complex.sin (2 * Real.pi * ((n + 1 : ℕ) : ℂ) * ((x : ℂ) / (Real.log (1 / 2) : ℂ))) /
        Complex.sinh (((n + 1 : ℕ) : ℂ) * (Real.log (qHat (1 / 2)) : ℂ)) := by
  have hqh := abs_lt.mp qHat_half_bounds
  have hqh_pos : 0 < qHat (1 / 2) := by rw [qHat_def]; exact Real.exp_pos _
  have hqh_lt : qHat (1 / 2) < 1 / 10 ^ 12 := by linarith
  refine Summable.of_norm_bounded (g := fun n ↦ 4 * (1 / 10 ^ 12 : ℝ) * (1 / 10 ^ 12 : ℝ) ^ n)
    ((summable_geometric_of_lt_one (by positivity)
      (by norm_num : (1 / 10 ^ 12 : ℝ) < 1)).mul_left _)
    fun n ↦ ?_
  rw [show (2 * Real.pi * ((n + 1 : ℕ) : ℂ) * ((x : ℂ) / (Real.log (1 / 2) : ℂ))) =
      (((2 * Real.pi * ((n + 1 : ℕ) : ℝ) * (x / Real.log (1 / 2)) : ℝ)) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_sin,
    show (((n + 1 : ℕ) : ℂ) * (Real.log (qHat (1 / 2)) : ℂ)) =
      ((((n + 1 : ℕ) : ℝ) * Real.log (qHat (1 / 2)) : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_sinh, ← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs, abs_div]
  refine (div_le_div₀ (by positivity) (Real.abs_sin_le_one _) (by positivity)
    (qHat_half_sinh_lb (n + 1) (by omega))).trans ?_
  rw [zpow_neg, zpow_natCast, div_mul_eq_div_mul_one_div, div_inv_eq_mul, one_mul,
    show (1 : ℝ) / (1 / 4) * (qHat (1 / 2)) ^ (n + 1) =
      4 * (qHat (1 / 2)) * (qHat (1 / 2)) ^ n by rw [pow_succ']; ring]
  gcongr

private lemma sin_double_near_poly {x : ℝ} {u : ℚ} (hu : |u| ≤ 1)
    (hx : |x - (u : ℝ)| < 1 / 10 ^ 11) :
    |Real.sin (2 * x) - 2 * (sinPolyQ u : ℝ) * (cosPolyQ u : ℝ)| < 2 / 10 ^ 10 := by
  rw [Real.sin_two_mul]
  obtain ⟨hps, hpc⟩ := real_sin_cos_poly_err hu
  have hlip := Real.abs_sin_sub_sin_le x (u : ℝ)
  have hlipc := Real.abs_cos_sub_cos_le x (u : ℝ)
  have hs_err : |Real.sin x - (sinPolyQ u : ℝ)| < 3 / 10 ^ 11 := by
    linarith [abs_sub_le (Real.sin x) (Real.sin (u : ℝ)) (sinPolyQ u : ℝ)]
  have hc_err : |Real.cos x - (cosPolyQ u : ℝ)| < 3 / 10 ^ 11 := by
    linarith [abs_sub_le (Real.cos x) (Real.cos (u : ℝ)) (cosPolyQ u : ℝ)]
  have hsp_b : |(sinPolyQ u : ℝ)| ≤ 10001 / 10000 := by
    have h1 := abs_sub_le (sinPolyQ u : ℝ) (Real.sin (u : ℝ)) 0
    simp only [sub_zero] at h1
    rw [abs_sub_comm] at h1
    linarith [h1, Real.abs_sin_le_one (u : ℝ), hps]
  have hcp_b : |(cosPolyQ u : ℝ)| ≤ 10001 / 10000 := by
    have h1 := abs_sub_le (cosPolyQ u : ℝ) (Real.cos (u : ℝ)) 0
    simp only [sub_zero] at h1
    rw [abs_sub_comm] at h1
    linarith [h1, Real.abs_cos_le_one (u : ℝ), hpc]
  have hdecomp : Real.sin x * Real.cos x - (sinPolyQ u : ℝ) * (cosPolyQ u : ℝ) =
      (Real.sin x - (sinPolyQ u : ℝ)) * Real.cos x +
        (sinPolyQ u : ℝ) * (Real.cos x - (cosPolyQ u : ℝ)) := by ring
  have htri : |Real.sin x * Real.cos x - (sinPolyQ u : ℝ) * (cosPolyQ u : ℝ)| ≤
      |Real.sin x - (sinPolyQ u : ℝ)| * |Real.cos x| +
        |(sinPolyQ u : ℝ)| * |Real.cos x - (cosPolyQ u : ℝ)| := by
    rw [hdecomp]; exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
  have h1 : |Real.sin x - (sinPolyQ u : ℝ)| * |Real.cos x| ≤ |Real.sin x - (sinPolyQ u : ℝ)| :=
    mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one x)
  have h2 : |(sinPolyQ u : ℝ)| * |Real.cos x - (cosPolyQ u : ℝ)| ≤
      (10001 / 10000 : ℝ) * (3 / 10 ^ 11) :=
    mul_le_mul hsp_b hc_err.le (abs_nonneg _) (by norm_num)
  rw [show 2 * Real.sin x * Real.cos x - 2 * (sinPolyQ u : ℝ) * (cosPolyQ u : ℝ) =
      2 * (Real.sin x * Real.cos x - (sinPolyQ u : ℝ) * (cosPolyQ u : ℝ)) by ring, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

/-- Sharp 8-digit bound $P_{1/2}^{(c)}(1/1000) = -7.1131070 \times 10^{-25} \pm 10^{-30}$. -/
theorem pUniversalC_example_bounds :
    ‖pUniversalC (1 / 2) (1 / 1000 : ℂ) - (-7113107 / 10 ^ 31 : ℂ)‖ < 1 / 10 ^ 30 := by
  have hqh := abs_lt.mp qHat_half_bounds
  have hqh_pos : 0 < qHat (1 / 2) := by rw [qHat_def]; exact Real.exp_pos _
  have hqh_lt : qHat (1 / 2) < 1 / 10 ^ 12 := by linarith
  let f : ℕ → ℝ := fun n ↦ (-1 : ℝ) ^ (n + 1) * (qHat (1 / 2)) ^ ((n + 1) ^ 2) *
    Real.sin (2 * Real.pi * (n + 1 : ℝ) * (Real.log (1 / 1000) / Real.log (1 / 2))) /
    Real.sinh ((n + 1 : ℝ) * Real.log (qHat (1 / 2)))
  have hp_real : pUniversalC (1 / 2) (1 / 1000 : ℂ) =
      ((-2 * Real.pi / Real.log (1 / 2)) * ∑' n : ℕ, f n : ℝ) := by
    rw [pUniversalC_def]
    have hlogz : Complex.log (1 / 1000 : ℂ) = (Real.log (1 / 1000) : ℂ) := by
      rw [show (1 / 1000 : ℂ) = ((1 / 1000 : ℝ) : ℂ) by push_cast; rfl,
        Complex.ofReal_log (by norm_num)]
    rw [show (∑' n : ℕ, (-1 : ℂ) ^ (n + 1) * (qHat (1 / 2) : ℂ) ^ ((n + 1) ^ 2) *
        Complex.sin (2 * Real.pi * (n + 1 : ℂ) * (Complex.log (1 / 1000 : ℂ) /
          (Real.log (1 / 2) : ℂ))) /
        Complex.sinh ((n + 1 : ℂ) * (Real.log (qHat (1 / 2)) : ℂ))) =
        ((∑' n : ℕ, f n : ℝ) : ℂ) from by
      rw [Complex.ofReal_tsum]; refine tsum_congr fun n ↦ ?_
      dsimp [f]; rw [hlogz]
      simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg,
        Complex.ofReal_one, Complex.ofReal_sin, Complex.ofReal_sinh, Complex.ofReal_natCast,
        Complex.ofReal_add, Complex.ofReal_ofNat]]
    push_cast; rfl
  have hterm_bd : ∀ n : ℕ, |f (n + 1)| ≤ 4 * (1 / 10 ^ 12 : ℝ) ^ 6 * (1 / 10 ^ 12 : ℝ) ^ n :=
    fun n ↦ by
      dsimp [f]
      rw [abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow,
        abs_of_pos hqh_pos, show n + 1 + 1 = n + 2 by omega,
        show (((n + 1 : ℕ) : ℝ) + 1) = ((n + 2 : ℕ) : ℝ) by push_cast; ring]
      refine ((div_le_div₀ (by positivity)
        (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _))
        (by positivity) (qHat_half_sinh_lb (n + 2) (by omega))).trans_eq (by
          rw [zpow_neg, zpow_natCast, div_mul_eq_div_mul_one_div, div_inv_eq_mul, one_mul,
            show (qHat (1 / 2)) ^ (n + 2) ^ 2 / (1 / 4 : ℝ) * (qHat (1 / 2)) ^ (n + 2) =
              4 * (qHat (1 / 2)) ^ ((n + 2) ^ 2 + (n + 2)) by rw [pow_add]; ring])).trans ?_
      have hpow_le : (qHat (1 / 2)) ^ ((n + 2) ^ 2 + (n + 2)) ≤ (1 / 10 ^ 12 : ℝ) ^ (6 + n) :=
        (pow_le_pow_of_le_one hqh_pos.le (by linarith) (by nlinarith)).trans
          (pow_le_pow_left₀ hqh_pos.le hqh_lt.le (6 + n))
      rw [pow_add (1 / 10 ^ 12 : ℝ) 6 n] at hpow_le
      have := mul_le_mul_of_nonneg_left hpow_le (by norm_num : (0 : ℝ) ≤ 4)
      linarith
  have hs_shift : Summable fun n : ℕ ↦ f (n + 1) :=
    (Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hterm_bd
      ((summable_geometric_of_lt_one (by positivity)
        (by norm_num : (1 / 10 ^ 12 : ℝ) < 1)).mul_left _)).of_norm
  have hsplit : ∑' n : ℕ, f n = f 0 + ∑' n : ℕ, f (n + 1) :=
    (((summable_nat_add_iff 1).mp hs_shift).sum_add_tsum_nat_add 1).symm.trans (by simp)
  have htail : |∑' n : ℕ, f (n + 1)| ≤ 1 / 10 ^ 32 := by
    have hts := (norm_tsum_le_tsum_norm hs_shift.norm).trans
      ((hs_shift.norm).tsum_le_tsum hterm_bd
        ((summable_geometric_of_lt_one (by positivity)
          (by norm_num : (1 / 10 ^ 12 : ℝ) < 1)).mul_left _))
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)] at hts
    exact hts.trans (by norm_num)
  have hf0 : f 0 = (qHat (1 / 2)) ^ 2 *
      (2 * Real.sin (2 * Real.pi * (Real.log (1 / 1000) / Real.log (1 / 2))) /
        (1 - (qHat (1 / 2)) ^ 2)) := by
    dsimp [f]
    have hsh : Real.sinh (Real.log (qHat (1 / 2))) =
        -(1 - (qHat (1 / 2)) ^ 2) / (2 * qHat (1 / 2)) := by
      rw [Real.sinh_eq, Real.exp_neg, Real.exp_log hqh_pos]; field_simp [hqh_pos.ne']; ring
    have h1q : (1 : ℝ) - (qHat (1 / 2)) ^ 2 ≠ 0 := by nlinarith only [hqh_pos, hqh_lt]
    rw [Nat.cast_zero, zero_add, pow_one, pow_one, one_mul, mul_one, hsh]
    field_simp [hqh_pos.ne', h1q]
  have harg : |2 * Real.pi * (Real.log (1 / 1000) / Real.log (1 / 2)) - (10 : ℤ) * (2 * Real.pi) -
      ((-21498368 / 10 ^ 8 : ℚ) : ℝ)| < 1 / 10 ^ 8 := by
    rw [log_milli_eq, log_half_eq,
      show 2 * Real.pi * (-3 * (Real.log 2 + Real.log 5) / -Real.log 2) =
        6 * Real.pi * (1 + Real.log 5 / Real.log 2) by
        field_simp [(Real.log_pos one_lt_two).ne']; ring]
    obtain ⟨_, _⟩ := abs_sub_le_iff.mp Real.log_two_near_10
    obtain ⟨_, _⟩ := abs_sub_le_iff.mp Real.log_five_near_10
    have hpi_lo := Real.pi_gt_d20; have hpi_hi := Real.pi_lt_d20
    have hl2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hr_lo : (160943791243 / 10 ^ 11 - 1 / 10 ^ 10 : ℝ) / (287209 / 414355 + 1 / 10 ^ 10) ≤
        Real.log 5 / Real.log 2 :=
      div_le_div₀ (Real.log_nonneg (by norm_num)) (by linarith) hl2_pos (by linarith)
    have hr_hi : Real.log 5 / Real.log 2 ≤
        (160943791243 / 10 ^ 11 + 1 / 10 ^ 10 : ℝ) / (287209 / 414355 - 1 / 10 ^ 10) :=
      div_le_div₀ (by positivity) (by linarith) (by norm_num) (by linarith)
    have h1 : 6 * (3.14159265358979323846 : ℝ) * (1 + (160943791243 / 10 ^ 11 - 1 / 10 ^ 10) /
        (287209 / 414355 + 1 / 10 ^ 10)) ≤ 6 * Real.pi * (1 + Real.log 5 / Real.log 2) := by
      gcongr
    have h2 : 6 * Real.pi * (1 + Real.log 5 / Real.log 2) ≤ 6 * (3.14159265358979323847 : ℝ) *
        (1 + (160943791243 / 10 ^ 11 + 1 / 10 ^ 10) / (287209 / 414355 - 1 / 10 ^ 10)) := by
      gcongr
    push_cast; rw [abs_lt]; constructor <;> linarith
  have hsin_val : |Real.sin (2 * Real.pi * (Real.log (1 / 1000) / Real.log (1 / 2))) -
      (-0.2133314839 : ℝ)| < 2 / 10 ^ 8 := by
    rw [← Real.sin_sub_int_mul_two_pi _ 10]
    have hlip := Real.abs_sin_sub_sin_le
      (2 * Real.pi * (Real.log (1 / 1000) / Real.log (1 / 2)) - (10 : ℤ) * (2 * Real.pi))
      ((-21498368 / 10 ^ 8 : ℚ) : ℝ)
    have hpoly := (real_sin_cos_poly_err (u := -21498368 / 10 ^ 8) (by norm_num)).1
    have hq_num : |(sinPolyQ (-21498368 / 10 ^ 8) : ℝ) - (-0.2133314839 : ℝ)| < 5 / 10 ^ 9 := by
      dsimp [sinPolyQ]; norm_num
    linarith only [harg, hlip, hpoly, hq_num,
      abs_sub_le (Real.sin (2 * Real.pi * (Real.log (1 / 1000) / Real.log (1 / 2)) -
        (10 : ℤ) * (2 * Real.pi))) (Real.sin ((-21498368 / 10 ^ 8 : ℚ) : ℝ))
      (sinPolyQ (-21498368 / 10 ^ 8) : ℝ),
      abs_sub_le (Real.sin (2 * Real.pi * (Real.log (1 / 1000) / Real.log (1 / 2)) -
        (10 : ℤ) * (2 * Real.pi))) (sinPolyQ (-21498368 / 10 ^ 8) : ℝ) (-0.2133314839 : ℝ)]
  have hpref_abs : |(-2 * Real.pi / Real.log (1 / 2)) - 9064720284 / 10 ^ 9| < 1 / 10 ^ 8 := by
    rw [show -2 * Real.pi / Real.log (1 / 2) = 2 * Real.pi / Real.log 2 by rw [log_half_eq]; ring]
    exact two_pi_div_log_two_bounds
  obtain ⟨hpref_lo, hpref_hi⟩ := abs_lt.mp hpref_abs
  obtain ⟨hsin_lo, hsin_hi⟩ := abs_lt.mp hsin_val
  have hq2_lo : (4.2885451e-13 : ℝ) ^ 2 ≤ (qHat (1 / 2)) ^ 2 := by nlinarith only [hqh.1, hqh_pos]
  have hq2_hi : (qHat (1 / 2)) ^ 2 ≤ (4.2885453e-13 : ℝ) ^ 2 := by nlinarith only [hqh.2, hqh_pos]
  have hden_lo : (0.999999999 : ℝ) ≤ 1 - (qHat (1 / 2)) ^ 2 := by nlinarith only [hqh_pos, hqh_lt]
  have hden_hi : 1 - (qHat (1 / 2)) ^ 2 ≤ 1 := by linarith only [sq_nonneg (qHat (1 / 2))]
  have hneg_s_lo : (0.42666292 : ℝ) ≤
      -(2 * Real.sin (2 * Real.pi * (Real.log (1 / 1000) / Real.log (1 / 2))) /
        (1 - (qHat (1 / 2)) ^ 2)) := by
    rw [← neg_div, le_div_iff₀ (by linarith only [hden_lo])]
    nlinarith only [hsin_hi, hden_lo, hden_hi]
  have hneg_s_hi : -(2 * Real.sin (2 * Real.pi * (Real.log (1 / 1000) / Real.log (1 / 2))) /
      (1 - (qHat (1 / 2)) ^ 2)) ≤ 0.42666302 := by
    rw [← neg_div, div_le_iff₀ (by linarith only [hden_lo])]
    nlinarith only [hsin_lo, hden_lo, hden_hi]
  have hf0_lo : (-7.847025e-26 : ℝ) ≤ f 0 := by
    have hm := mul_le_mul hq2_hi hneg_s_hi (by linarith only [hneg_s_lo]) (by positivity)
    rw [mul_neg] at hm; rw [hf0]; linarith only [hm]
  have hf0_hi : f 0 ≤ (-7.847021e-26 : ℝ) := by
    have hm := mul_le_mul hq2_lo hneg_s_lo (by norm_num) (by positivity)
    rw [mul_neg] at hm; rw [hf0]; linarith only [hm]
  rw [hp_real, show (-7113107 / 10 ^ 31 : ℂ) = ((-7113107 / 10 ^ 31 : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, hsplit]
  obtain ⟨ht1, ht2⟩ := abs_le.mp htail
  have hneg_f_lo : (7.847021e-26 - 1 / 10 ^ 32 : ℝ) ≤ -(f 0 + ∑' n : ℕ, f (n + 1)) := by
    linarith only [hf0_hi, ht2]
  have hneg_f_hi : -(f 0 + ∑' n : ℕ, f (n + 1)) ≤ 7.847025e-26 + 1 / 10 ^ 32 := by
    linarith only [hf0_lo, ht1]
  have hmul_lo := mul_le_mul (by linarith only [hpref_lo] :
      (9.06472027 : ℝ) ≤ -2 * Real.pi / Real.log (1 / 2))
    hneg_f_lo (by norm_num) (by linarith only [hpref_lo])
  have hmul_hi := mul_le_mul (by linarith only [hpref_hi] :
      -2 * Real.pi / Real.log (1 / 2) ≤ (9.06472030 : ℝ))
    hneg_f_hi (by linarith only [hneg_f_lo]) (by norm_num)
  rw [mul_neg] at hmul_lo hmul_hi
  rw [abs_lt]; constructor <;> linarith only [hmul_lo, hmul_hi]

/-- Sharp 8-digit bound $P_{1/2}^{(d)}(1/1000; 6/5) = 4.2693156 \times 10^{-14} \pm 10^{-20}$. -/
theorem pUniversalD_example_bounds :
    ‖pUniversalD (1 / 2) (1 / 1000 : ℂ) (6 / 5 : ℂ) - (42693156 / 10 ^ 21 : ℂ)‖ <
      1 / 10 ^ 20 := by
  have hq0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hq1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hlam : (0 : ℝ) < 6 / 5 := by norm_num
  have hz_slit : (1 / 1000 : ℂ) ∈ Complex.slitPlane := Or.inl (by norm_num)
  have hlam_slit : ((6 / 5 : ℝ) : ℂ) ∈ Complex.slitPlane := by
    push_cast; exact Or.inl (by norm_num)
  have hlz_slit : (1200 : ℂ) ∈ Complex.slitPlane := Or.inl (by norm_num)
  rw [show (6 / 5 : ℂ) = ((6 / 5 : ℝ) : ℂ) by push_cast; rfl,
    pUniversalD_ofReal_eq_qPeriodicP hq0 hq1 hlam hz_slit,
    show ((6 / 5 : ℝ) : ℂ) / (1 / 1000 : ℂ) = (1200 : ℂ) by norm_num,
    show ((6 / 5 : ℝ) : ℂ) * deriv (qPeriodicP (1 / 2)) 1200 /
        (1 / 1000 * qPeriodicP (1 / 2) 1200) =
      1200 * deriv (qPeriodicP (1 / 2)) 1200 / qPeriodicP (1 / 2) 1200 by push_cast; ring,
    deriv_qPeriodicP_div hq0 hq1 hlam_slit, deriv_qPeriodicP_div hq0 hq1 hlz_slit]
  have hqh := abs_lt.mp qHat_half_bounds
  have hqh_pos : 0 < qHat (1 / 2) := by rw [qHat_def]; exact Real.exp_pos _
  have hqh_lt : qHat (1 / 2) < 1 / 10 ^ 12 := by linarith
  let g : ℕ → ℝ := fun n ↦
    (Real.sin (2 * Real.pi * (n + 1 : ℝ) * (Real.log (6 / 5) / Real.log (1 / 2))) -
      Real.sin (2 * Real.pi * (n + 1 : ℝ) * (Real.log 1200 / Real.log (1 / 2)))) /
      Real.sinh ((n + 1 : ℝ) * Real.log (qHat (1 / 2)))
  have hlog65 : Complex.log ((6 / 5 : ℝ) : ℂ) = (Real.log (6 / 5) : ℂ) :=
    (Complex.ofReal_log (by norm_num)).symm
  have hlog1200 : Complex.log (1200 : ℂ) = (Real.log 1200 : ℂ) := by
    have h := (Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 1200)).symm
    rwa [show ((1200 : ℝ) : ℂ) = (1200 : ℂ) by norm_num] at h
  have hterm_bd : ∀ n : ℕ, |g (n + 1)| ≤ 8 * (1 / 10 ^ 12 : ℝ) ^ 2 * (1 / 10 ^ 12 : ℝ) ^ n :=
    fun n ↦ by
      dsimp [g]
      rw [abs_div, show (((n + 1 : ℕ) : ℝ) + 1) = ((n + 2 : ℕ) : ℝ) by push_cast; ring]
      have hnum : |Real.sin (2 * Real.pi * ((n + 2 : ℕ) : ℝ) *
            (Real.log (6 / 5) / Real.log (1 / 2))) -
          Real.sin (2 * Real.pi * ((n + 2 : ℕ) : ℝ) * (Real.log 1200 / Real.log (1 / 2)))| ≤ 2 :=
        (abs_sub_le _ 0 _).trans (by
          rw [sub_zero, zero_sub, abs_neg]
          linarith [Real.abs_sin_le_one
            (2 * Real.pi * ((n + 2 : ℕ) : ℝ) * (Real.log (6 / 5) / Real.log (1 / 2))),
            Real.abs_sin_le_one (2 * Real.pi * ((n + 2 : ℕ) : ℝ) *
              (Real.log 1200 / Real.log (1 / 2)))])
      refine (div_le_div₀ (by positivity) hnum (by positivity)
        (qHat_half_sinh_lb (n + 2) (by omega))).trans ?_
      rw [zpow_neg, zpow_natCast, div_mul_eq_div_mul_one_div, div_inv_eq_mul, one_mul,
        show (2 : ℝ) / (1 / 4) * (qHat (1 / 2)) ^ (n + 2) =
          8 * (qHat (1 / 2)) ^ 2 * (qHat (1 / 2)) ^ n by
          rw [Nat.add_comm n 2, pow_add]; ring]
      gcongr
  have hs_shift : Summable fun n : ℕ ↦ g (n + 1) :=
    (Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hterm_bd
      ((summable_geometric_of_lt_one (by positivity)
        (by norm_num : (1 / 10 ^ 12 : ℝ) < 1)).mul_left _)).of_norm
  have h1_c := summable_sin_div_sinh_half (Real.log (6 / 5))
  have h2_c := summable_sin_div_sinh_half (Real.log 1200)
  have hp_real : (-2 * Real.pi / (Real.log (1 / 2) : ℂ)) * (∑' n : ℕ,
        Complex.sin (2 * Real.pi * ((n + 1 : ℕ) : ℂ) *
          (Complex.log ((6 / 5 : ℝ) : ℂ) / (Real.log (1 / 2) : ℂ))) /
        Complex.sinh (((n + 1 : ℕ) : ℂ) * (Real.log (qHat (1 / 2)) : ℂ))) -
      (-2 * Real.pi / (Real.log (1 / 2) : ℂ)) * (∑' n : ℕ,
        Complex.sin (2 * Real.pi * ((n + 1 : ℕ) : ℂ) *
          (Complex.log (1200 : ℂ) / (Real.log (1 / 2) : ℂ))) /
        Complex.sinh (((n + 1 : ℕ) : ℂ) * (Real.log (qHat (1 / 2)) : ℂ))) =
      ((-2 * Real.pi / Real.log (1 / 2)) * ∑' n : ℕ, g n : ℝ) := by
    have h1' : Summable fun n : ℕ ↦ Complex.sin (2 * Real.pi * ((n + 1 : ℕ) : ℂ) *
        (Complex.log ((6 / 5 : ℝ) : ℂ) / (Real.log (1 / 2) : ℂ))) /
        Complex.sinh (((n + 1 : ℕ) : ℂ) * (Real.log (qHat (1 / 2)) : ℂ)) := by
      simpa only [← hlog65] using h1_c
    have h2' : Summable fun n : ℕ ↦ Complex.sin (2 * Real.pi * ((n + 1 : ℕ) : ℂ) *
        (Complex.log (1200 : ℂ) / (Real.log (1 / 2) : ℂ))) /
        Complex.sinh (((n + 1 : ℕ) : ℂ) * (Real.log (qHat (1 / 2)) : ℂ)) := by
      simpa only [← hlog1200] using h2_c
    rw [← mul_sub, ← h1'.tsum_sub h2', show (∑' n : ℕ, _) = ((∑' n : ℕ, g n : ℝ) : ℂ) from by
      rw [Complex.ofReal_tsum]; refine tsum_congr fun n ↦ ?_
      dsimp [g]; rw [hlog65, hlog1200]
      simp only [Nat.cast_add, Nat.cast_one, Complex.ofReal_sub, Complex.ofReal_div,
        Complex.ofReal_sin, Complex.ofReal_sinh, Complex.ofReal_mul, Complex.ofReal_natCast,
        Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_ofNat, sub_div]]
    push_cast; rfl
  have hsplit : ∑' n : ℕ, g n = g 0 + ∑' n : ℕ, g (n + 1) :=
    (((summable_nat_add_iff 1).mp hs_shift).sum_add_tsum_nat_add 1).symm.trans (by simp)
  have htail : |∑' n : ℕ, g (n + 1)| ≤ 1 / 10 ^ 22 := by
    have hts := (norm_tsum_le_tsum_norm hs_shift.norm).trans
      ((hs_shift.norm).tsum_le_tsum hterm_bd
        ((summable_geometric_of_lt_one (by positivity)
          (by norm_num : (1 / 10 ^ 12 : ℝ) < 1)).mul_left _))
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)] at hts
    exact hts.trans (by norm_num)
  obtain ⟨hl2, hl3, hl5⟩ := log_two_three_five_near_13
  obtain ⟨_, _⟩ := abs_lt.mp hl2; obtain ⟨_, _⟩ := abs_lt.mp hl3; obtain ⟨_, _⟩ := abs_lt.mp hl5
  have hpi_lo := Real.pi_gt_d20; have hpi_hi := Real.pi_lt_d20
  have hl2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have harg1 : |Real.pi * (Real.log (6 / 5) / Real.log (1 / 2)) -
      ((-826346957009 / 10 ^ 12 : ℚ) : ℝ)| < 1 / 10 ^ 11 := by
    rw [log_six_fifths_eq, log_half_eq, div_neg, mul_neg,
      show Real.pi * ((Real.log 2 + Real.log 3 - Real.log 5) / Real.log 2) =
        Real.pi * (1 - (Real.log 5 - Real.log 3) / Real.log 2) by field_simp [hl2_pos.ne']; ring]
    have h53_pos : (0 : ℝ) ≤ Real.log 5 - Real.log 3 := by linarith
    have hr_lo : (160943791243410 / 10 ^ 14 - 1 / 10 ^ 13 -
        (109861228866810 / 10 ^ 14 + 1 / 10 ^ 13) : ℝ) /
        (69314718055995 / 10 ^ 14 + 1 / 10 ^ 13) ≤ (Real.log 5 - Real.log 3) / Real.log 2 :=
      div_le_div₀ h53_pos (by linarith) hl2_pos (by linarith)
    have hr_hi : (Real.log 5 - Real.log 3) / Real.log 2 ≤
        (160943791243410 / 10 ^ 14 + 1 / 10 ^ 13 -
          (109861228866810 / 10 ^ 14 - 1 / 10 ^ 13) : ℝ) /
          (69314718055995 / 10 ^ 14 - 1 / 10 ^ 13) :=
      div_le_div₀ (by norm_num) (by linarith) (by norm_num) (by linarith)
    have h1_nonneg : 0 ≤ 1 - (Real.log 5 - Real.log 3) / Real.log 2 := by
      norm_num at hr_hi; linarith
    have h1 : Real.pi * (1 - (Real.log 5 - Real.log 3) / Real.log 2) ≤
        (3.14159265358979323847 : ℝ) * (1 - (160943791243410 / 10 ^ 14 - 1 / 10 ^ 13 -
          (109861228866810 / 10 ^ 14 + 1 / 10 ^ 13)) /
          (69314718055995 / 10 ^ 14 + 1 / 10 ^ 13)) :=
      mul_le_mul hpi_hi.le (by linarith) h1_nonneg (by norm_num)
    have h2 : (3.14159265358979323846 : ℝ) * (1 - (160943791243410 / 10 ^ 14 + 1 / 10 ^ 13 -
        (109861228866810 / 10 ^ 14 - 1 / 10 ^ 13)) / (69314718055995 / 10 ^ 14 - 1 / 10 ^ 13)) ≤
        Real.pi * (1 - (Real.log 5 - Real.log 3) / Real.log 2) :=
      mul_le_mul hpi_lo.le (by linarith) (by norm_num) (by positivity)
    push_cast; rw [abs_lt]; constructor <;> linarith
  have harg2 : |Real.pi * (Real.log 1200 / Real.log (1 / 2)) + (10 : ℤ) * Real.pi -
      ((-718855117066 / 10 ^ 12 : ℚ) : ℝ)| < 1 / 10 ^ 11 := by
    rw [log_1200_eq, log_half_eq, div_neg, mul_neg,
      show Real.pi * ((4 * Real.log 2 + Real.log 3 + 2 * Real.log 5) / Real.log 2) =
        Real.pi * (4 + (Real.log 3 + 2 * Real.log 5) / Real.log 2) by
        field_simp [hl2_pos.ne']; ring]
    have hr_lo : (109861228866810 / 10 ^ 14 - 1 / 10 ^ 13 +
        2 * (160943791243410 / 10 ^ 14 - 1 / 10 ^ 13) : ℝ) /
        (69314718055995 / 10 ^ 14 + 1 / 10 ^ 13) ≤ (Real.log 3 + 2 * Real.log 5) / Real.log 2 :=
      div_le_div₀ (by linarith) (by linarith) hl2_pos (by linarith)
    have hr_hi : (Real.log 3 + 2 * Real.log 5) / Real.log 2 ≤
        (109861228866810 / 10 ^ 14 + 1 / 10 ^ 13 +
          2 * (160943791243410 / 10 ^ 14 + 1 / 10 ^ 13) : ℝ) /
          (69314718055995 / 10 ^ 14 - 1 / 10 ^ 13) :=
      div_le_div₀ (by linarith) (by linarith) (by norm_num) (by linarith)
    have h1 : (3.14159265358979323846 : ℝ) * (4 + (109861228866810 / 10 ^ 14 - 1 / 10 ^ 13 +
        2 * (160943791243410 / 10 ^ 14 - 1 / 10 ^ 13)) /
        (69314718055995 / 10 ^ 14 + 1 / 10 ^ 13)) ≤
        Real.pi * (4 + (Real.log 3 + 2 * Real.log 5) / Real.log 2) := by gcongr
    have h2 : Real.pi * (4 + (Real.log 3 + 2 * Real.log 5) / Real.log 2) ≤
        (3.14159265358979323847 : ℝ) * (4 + (109861228866810 / 10 ^ 14 + 1 / 10 ^ 13 +
          2 * (160943791243410 / 10 ^ 14 + 1 / 10 ^ 13)) /
          (69314718055995 / 10 ^ 14 - 1 / 10 ^ 13)) := by gcongr
    push_cast; rw [abs_lt]; constructor <;> linarith
  have hs1 := sin_double_near_poly (u := -826346957009 / 10 ^ 12) (by norm_num) harg1
  have hs2 := sin_double_near_poly (u := -718855117066 / 10 ^ 12) (by norm_num) harg2
  rw [show 2 * (Real.pi * (Real.log (6 / 5) / Real.log (1 / 2))) =
    2 * Real.pi * (Real.log (6 / 5) / Real.log (1 / 2)) by ring] at hs1
  rw [show 2 * (Real.pi * (Real.log 1200 / Real.log (1 / 2)) + (10 : ℤ) * Real.pi) =
    2 * Real.pi * (Real.log 1200 / Real.log (1 / 2)) + (10 : ℤ) * (2 * Real.pi) by ring,
    Real.sin_add_int_mul_two_pi] at hs2
  have hq_diff : |(2 * (sinPolyQ (-826346957009 / 10 ^ 12) : ℝ) *
        (cosPolyQ (-826346957009 / 10 ^ 12) : ℝ) -
      2 * (sinPolyQ (-718855117066 / 10 ^ 12) : ℝ) * (cosPolyQ (-718855117066 / 10 ^ 12) : ℝ)) -
      (-5491157056 / 10 ^ 12 : ℝ)| < 1 / 10 ^ 11 := by dsimp [sinPolyQ, cosPolyQ]; norm_num
  have hsin_diff : |(Real.sin (2 * Real.pi * (Real.log (6 / 5) / Real.log (1 / 2))) -
      Real.sin (2 * Real.pi * (Real.log 1200 / Real.log (1 / 2)))) -
      (-5491157056 / 10 ^ 12 : ℝ)| < 5 / 10 ^ 10 := by
    rw [abs_lt] at hs1 hs2 hq_diff ⊢
    constructor <;> linarith only [hs1.1, hs1.2, hs2.1, hs2.2, hq_diff.1, hq_diff.2]
  have hg0 : g 0 = -2 * qHat (1 / 2) / (1 - (qHat (1 / 2)) ^ 2) *
      (Real.sin (2 * Real.pi * (Real.log (6 / 5) / Real.log (1 / 2))) -
        Real.sin (2 * Real.pi * (Real.log 1200 / Real.log (1 / 2)))) := by
    dsimp [g]
    have hsh : Real.sinh (1 * Real.log (qHat (1 / 2))) =
        -(1 - (qHat (1 / 2)) ^ 2) / (2 * qHat (1 / 2)) := by
      rw [one_mul, Real.sinh_eq, Real.exp_neg, Real.exp_log hqh_pos]
      field_simp [hqh_pos.ne']; ring
    have h1q : (1 : ℝ) - (qHat (1 / 2)) ^ 2 ≠ 0 := by nlinarith only [hqh_pos, hqh_lt]
    rw [Nat.cast_zero, zero_add, mul_one, hsh]
    field_simp [hqh_pos.ne', h1q]
  have hpref_abs : |(-2 * Real.pi / Real.log (1 / 2)) - 9064720284 / 10 ^ 9| < 1 / 10 ^ 8 := by
    rw [show -2 * Real.pi / Real.log (1 / 2) = 2 * Real.pi / Real.log 2 by rw [log_half_eq]; ring]
    exact two_pi_div_log_two_bounds
  obtain ⟨hpref_lo, hpref_hi⟩ := abs_lt.mp hpref_abs
  obtain ⟨hsd_lo, hsd_hi⟩ := abs_lt.mp hsin_diff
  have hden_lo : (0.999999999 : ℝ) ≤ 1 - (qHat (1 / 2)) ^ 2 := by nlinarith only [hqh_pos, hqh_lt]
  have hden_hi : 1 - (qHat (1 / 2)) ^ 2 ≤ 1 := by linarith only [sq_nonneg (qHat (1 / 2))]
  have hfrac_lo : 2 * (4.2885451e-13 : ℝ) ≤ 2 * qHat (1 / 2) / (1 - (qHat (1 / 2)) ^ 2) :=
    (div_one _).symm.trans_le
      (div_le_div₀ (by linarith only [hqh_pos]) (by linarith only [hqh.1])
        (by linarith only [hden_lo]) hden_hi)
  have hfrac_hi : 2 * qHat (1 / 2) / (1 - (qHat (1 / 2)) ^ 2) ≤
      2 * (4.2885453e-13 : ℝ) / 0.999999999 :=
    div_le_div₀ (by norm_num) (by linarith only [hqh.2]) (by norm_num) hden_lo
  let sdiff : ℝ := -(Real.sin (2 * Real.pi * (Real.log (6 / 5) / Real.log (1 / 2))) -
    Real.sin (2 * Real.pi * (Real.log 1200 / Real.log (1 / 2))))
  have hg0' : g 0 = (2 * qHat (1 / 2) / (1 - (qHat (1 / 2)) ^ 2)) * sdiff := by
    dsimp [sdiff]; rw [hg0]; ring
  have hg0_lo : (4.7098144e-15 : ℝ) ≤ g 0 := by
    have hs_lo : (5491157056 / 10 ^ 12 - 5 / 10 ^ 10 : ℝ) ≤ sdiff := by
      dsimp [sdiff]; linarith only [hsd_hi]
    have hm := mul_le_mul hfrac_lo hs_lo (by norm_num) (by linarith only [hfrac_lo])
    rw [← hg0'] at hm; linarith only [hm]
  have hg0_hi : g 0 ≤ (4.7098156e-15 : ℝ) := by
    have hs_hi : sdiff ≤ 5491157056 / 10 ^ 12 + 5 / 10 ^ 10 := by
      dsimp [sdiff]; linarith only [hsd_lo]
    have hm := mul_le_mul hfrac_hi hs_hi (by dsimp [sdiff]; linarith only [hsd_hi])
      (by linarith only [hfrac_lo])
    rw [← hg0'] at hm; linarith only [hm]
  rw [hp_real, show (42693156 / 10 ^ 21 : ℂ) = ((42693156 / 10 ^ 21 : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, hsplit]
  obtain ⟨ht1, ht2⟩ := abs_le.mp htail
  have hmul_lo := mul_le_mul (by linarith only [hpref_lo] :
      (9.06472027 : ℝ) ≤ -2 * Real.pi / Real.log (1 / 2))
    (by linarith only [hg0_lo, ht1] :
      (4.7098144e-15 - 1 / 10 ^ 22 : ℝ) ≤ g 0 + ∑' n : ℕ, g (n + 1))
    (by norm_num) (by linarith only [hpref_lo])
  have hmul_hi := mul_le_mul (by linarith only [hpref_hi] :
      -2 * Real.pi / Real.log (1 / 2) ≤ (9.06472030 : ℝ))
    (by linarith only [hg0_hi, ht2] :
      g 0 + ∑' n : ℕ, g (n + 1) ≤ (4.7098156e-15 + 1 / 10 ^ 22 : ℝ))
    (by linarith only [hg0_lo, ht1]) (by norm_num)
  rw [abs_lt]; constructor <;> linarith only [hmul_lo, hmul_hi]

end Papers.arxiv_2611_12688
