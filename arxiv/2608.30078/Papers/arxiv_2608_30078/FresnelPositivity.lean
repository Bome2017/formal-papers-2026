module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khalid Younis, "Sets whose differences
   avoid a bracket quadratic", arXiv:2608.30078, https://arxiv.org/abs/2608.30078. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2608_30078.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generalized Fresnel Cosine Integral Positivity Bounds

Formalization of the explicit Fresnel cosine integral lower bounds for all integer degrees
$d \ge 2$ used in the major-arc positivity analysis of Khalid Younis, *Sets whose differences
avoid a bracket quadratic* (`arXiv:2608.30078`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2608.30078».integral_cos_two_pi_sq_ge`:
  $\int_0^{1/2} \cos(2\pi w^2)\,dw \ge 38/100$.
* `Papers.«arxiv-2608.30078».abs_integral_cos_two_pi_sq_le`:
  $\left|\int_{1/2}^{\sqrt{3/4}} \cos(2\pi w^2)\,dw\right| \le 23/100$.
* `Papers.«arxiv-2608.30078».integral_cos_two_pi_pow_ge`:
  $\int_0^{(1/4)^{1/d}} \cos(2\pi w^d)\,dw \ge 38/100$ for all $d \ge 2$.
* `Papers.«arxiv-2608.30078».abs_integral_cos_two_pi_pow_le_sub`,
  `Papers.«arxiv-2608.30078».rpow_three_fourths_sub_one_fourth_le_sqrt`,
  `Papers.«arxiv-2608.30078».sqrt_three_fourths_sub_sqrt_one_fourth_le`, and
  `Papers.«arxiv-2608.30078».abs_integral_cos_two_pi_pow_le`:
  the three-step bound $\left|\int_{(1/4)^{1/d}}^{(3/4)^{1/d}} \cos(2\pi w^d)\,dw\right|
  \le (3/4)^{1/d} - (1/4)^{1/d} \le \sqrt{3/4} - \sqrt{1/4} \le 37/100$.
* `Papers.«arxiv-2608.30078».integral_cos_two_pi_pow_alternating_ge`:
  alternating-block nonnegativity between consecutive zeros $((4k-1)/4)^{1/d}$ and
  $((4k+3)/4)^{1/d}$ for all $d \ge 2$ and $k \ge 1$.
* `Papers.«arxiv-2608.30078».integral_cos_two_pi_pow_pos_lower_bound`:
  uniform lower bound $\int_0^T \cos(2\pi w^d)\,dw \ge 1/200$ for all $d \ge 2$ and $T \ge 1/100$.
* `Papers.«arxiv-2608.30078».re_avg_integral_e_pow_ge`:
  major-arc oscillatory integral lower bound
  $\Re\left(X^{-1} \int_0^X e(s v^d)\,dv\right) \ge (1/200) / \max(1, |s|^{1/d} X)$.

## Source correspondence

* `main.tex` (`arXiv:2608.30078`):
  - Section 5 (lines 663–668): `integral_cos_two_pi_sq_ge`, `abs_integral_cos_two_pi_sq_le`,
    `integral_cos_two_pi_pow_alternating_ge`, `integral_cos_two_pi_pow_pos_lower_bound`,
    `re_avg_integral_e_pow_ge`.
  - Section 7.4 (lines 920–923): `integral_cos_two_pi_pow_ge`,
    `abs_integral_cos_two_pi_pow_le_sub`, `rpow_three_fourths_sub_one_fourth_le_sqrt`,
    `sqrt_three_fourths_sub_sqrt_one_fourth_le`, `abs_integral_cos_two_pi_pow_le`.
-/

public section

open Set
open scoped BigOperators

namespace Papers.arxiv_2608_30078

/-! ### Section 1: Elementary Taylor and Monotonicity Helpers -/

private lemma integral_nonpos_of_nonpos {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, f x ≤ 0) : ∫ x in a..b, f x ≤ 0 := by
  have h : 0 ≤ ∫ x in a..b, -f x :=
    intervalIntegral.integral_nonneg hab fun x hx ↦ neg_nonneg.mpr (hf x hx)
  rw [intervalIntegral.integral_neg] at h
  linarith

private lemma nonneg_of_deriv_nonneg_on_Ici {f f' : ℝ → ℝ}
    (hderiv : ∀ x : ℝ, HasDerivAt f (f' x) x) (h0 : 0 ≤ f 0)
    (hnonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ f' x) : ∀ x : ℝ, 0 ≤ x → 0 ≤ f x := by
  have hmono : MonotoneOn f (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hderiv x).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [(hderiv x).deriv]
        exact hnonneg x (interior_subset hx))
  intro x hx
  exact h0.trans (hmono (le_rfl : (0 : ℝ) ∈ Ici 0) hx hx)

private lemma cos_ge_one_sub_sq_div_two {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 ≤ Real.cos x := by
  have h1 : ∀ t : ℝ, 0 ≤ t → 0 ≤ t - Real.sin t :=
    nonneg_of_deriv_nonneg_on_Ici
      (f := fun t ↦ t - Real.sin t) (f' := fun t ↦ 1 - Real.cos t)
      (fun t ↦ (hasDerivAt_id' t).sub (Real.hasDerivAt_sin t))
      (by simp)
      (fun t _ ↦ sub_nonneg.mpr (Real.cos_le_one t))
  have h2 : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.cos t - (1 - t ^ 2 / 2) :=
    nonneg_of_deriv_nonneg_on_Ici
      (f := fun t ↦ Real.cos t - (1 - t ^ 2 / 2)) (f' := fun t ↦ t - Real.sin t)
      (fun t ↦ by
        have hd := (Real.hasDerivAt_cos t).sub
          ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2))
        convert hd using 1; norm_num; ring)
      (by simp)
      h1
  linarith [h2 x hx]

private lemma cos_ge_taylor6 {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  have h2 : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.cos t - (1 - t ^ 2 / 2) :=
    fun t ht ↦ sub_nonneg.mpr (cos_ge_one_sub_sq_div_two ht)
  have h3 : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.sin t - (t - t ^ 3 / 6) :=
    nonneg_of_deriv_nonneg_on_Ici
      (f := fun t ↦ Real.sin t - (t - t ^ 3 / 6))
      (f' := fun t ↦ Real.cos t - (1 - t ^ 2 / 2))
      (fun t ↦ by
        have hd := (Real.hasDerivAt_sin t).sub
          ((hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6))
        convert hd using 1; norm_num; ring)
      (by simp) h2
  have h4 : ∀ t : ℝ, 0 ≤ t → 0 ≤ (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t :=
    nonneg_of_deriv_nonneg_on_Ici
      (f := fun t ↦ (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t)
      (f' := fun t ↦ Real.sin t - (t - t ^ 3 / 6))
      (fun t ↦ by
        have hd := (((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 4 t).div_const 24)).sub (Real.hasDerivAt_cos t)
        convert hd using 1; norm_num; ring)
      (by simp) h3
  have h5 : ∀ t : ℝ, 0 ≤ t → 0 ≤ (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t :=
    nonneg_of_deriv_nonneg_on_Ici
      (f := fun t ↦ (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t)
      (f' := fun t ↦ (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t)
      (fun t ↦ by
        have hd := (((hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
          ((hasDerivAt_pow 5 t).div_const 120)).sub (Real.hasDerivAt_sin t)
        convert hd using 1; norm_num; ring)
      (by simp) h4
  have h6 : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720) :=
    nonneg_of_deriv_nonneg_on_Ici
      (f := fun t ↦ Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
      (f' := fun t ↦ (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t)
      (fun t ↦ by
        have hd := (Real.hasDerivAt_cos t).sub
          ((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
            ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720))
        convert hd using 1; norm_num; ring)
      (by simp) h5
  linarith [h6 x hx]

private lemma rpow_inv_nat_pow {x : ℝ} (hx : 0 ≤ x) {d : ℕ} (hd : 1 ≤ d) :
    (x ^ (1 / (d : ℝ))) ^ d = x := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, one_div_mul_cancel hd0, Real.rpow_one]

private lemma continuous_cos_two_pi_pow (d : ℕ) :
    Continuous fun w : ℝ ↦ Real.cos (2 * Real.pi * w ^ d) :=
  Real.continuous_cos.comp (continuous_const.mul (continuous_pow d))

/-! ### Section 2: Quadratic Fresnel Bounds on `[0, 1/2]` and `[1/2, √(3/4)]` -/

/-- Explicit lower bound for the first positive arch of the quadratic Fresnel integral
(Section 5): $\int_0^{1/2} \cos(2\pi w^2)\,dw \ge 38/100$. -/
theorem integral_cos_two_pi_sq_ge :
    (38 / 100 : ℝ) ≤ ∫ w in (0 : ℝ)..(1 / 2 : ℝ), Real.cos (2 * Real.pi * w ^ 2) := by
  let p : ℝ → ℝ := fun w ↦
    1 - 2 * Real.pi ^ 2 * w ^ 4 + (2 / 3) * Real.pi ^ 4 * w ^ 8 -
      (4 / 45) * Real.pi ^ 6 * w ^ 12
  let P : ℝ → ℝ := fun w ↦
    w - (2 / 5) * Real.pi ^ 2 * w ^ 5 + (2 / 27) * Real.pi ^ 4 * w ^ 9 -
      (4 / 585) * Real.pi ^ 6 * w ^ 13
  have hp_le : ∀ w ∈ Icc (0 : ℝ) (1 / 2 : ℝ), p w ≤ Real.cos (2 * Real.pi * w ^ 2) := by
    intro w _
    have hx : 0 ≤ 2 * Real.pi * w ^ 2 := by positivity
    have h := cos_ge_taylor6 hx
    have hring : p w = 1 - (2 * Real.pi * w ^ 2) ^ 2 / 2 + (2 * Real.pi * w ^ 2) ^ 4 / 24 -
        (2 * Real.pi * w ^ 2) ^ 6 / 720 := by
      dsimp only [p]; ring
    linarith
  have hp_int : IntervalIntegrable p MeasureTheory.volume 0 (1 / 2) := by
    refine (((continuous_const.sub (continuous_const.mul (continuous_pow 4))).add
      (continuous_const.mul (continuous_pow 8))).sub
      (continuous_const.mul (continuous_pow 12))).intervalIntegrable 0 (1 / 2)
  have hcos_int : IntervalIntegrable (fun w : ℝ ↦ Real.cos (2 * Real.pi * w ^ 2))
      MeasureTheory.volume 0 (1 / 2) :=
    (continuous_cos_two_pi_pow 2).intervalIntegrable 0 (1 / 2)
  have hmono : ∫ w in (0 : ℝ)..(1 / 2 : ℝ), p w ≤
      ∫ w in (0 : ℝ)..(1 / 2 : ℝ), Real.cos (2 * Real.pi * w ^ 2) :=
    intervalIntegral.integral_mono_on (by norm_num) hp_int hcos_int hp_le
  have hPderiv : ∀ w ∈ uIcc (0 : ℝ) (1 / 2 : ℝ), HasDerivAt P (p w) w := by
    intro w _
    have hd := (((hasDerivAt_id' w).sub
      ((hasDerivAt_pow 5 w).const_mul ((2 / 5) * Real.pi ^ 2))).add
      ((hasDerivAt_pow 9 w).const_mul ((2 / 27) * Real.pi ^ 4))).sub
      ((hasDerivAt_pow 13 w).const_mul ((4 / 585) * Real.pi ^ 6))
    convert hd using 1
    dsimp only [p]
    norm_num
    ring
  have heval : ∫ w in (0 : ℝ)..(1 / 2 : ℝ), p w =
      1 / 2 - Real.pi ^ 2 / 80 + Real.pi ^ 4 / 6912 - Real.pi ^ 6 / 1198080 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hPderiv hp_int]
    dsimp only [P]
    ring
  have hpi_lo : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  have hpi_hi : Real.pi < (315 / 100 : ℝ) := by linarith [Real.pi_lt_d2]
  have hpi2_hi : Real.pi ^ 2 < (315 / 100 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ hpi_hi (by positivity) (by norm_num)
  have hpi4_lo : (314 / 100 : ℝ) ^ 4 < Real.pi ^ 4 :=
    pow_lt_pow_left₀ hpi_lo (by positivity) (by norm_num)
  have hpi6_hi : Real.pi ^ 6 < (315 / 100 : ℝ) ^ 6 :=
    pow_lt_pow_left₀ hpi_hi (by positivity) (by norm_num)
  have hnum : (38 / 100 : ℝ) ≤
      1 / 2 - Real.pi ^ 2 / 80 + Real.pi ^ 4 / 6912 - Real.pi ^ 6 / 1198080 := by
    linarith
  linarith

private lemma sqrt_half_symm_upper {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 4) :
    (2 * Real.sqrt (1 / 2 + t))⁻¹ + (2 * Real.sqrt (1 / 2 - t))⁻¹ ≤
      (Real.sqrt 2)⁻¹ * (2 + 3 * t ^ 2 + 16 * t ^ 4) := by
  set s : ℝ := 2 * t
  have hs0 : 0 ≤ s := by linarith
  have hs1 : s ≤ 1 / 2 := by linarith
  set x : ℝ := s ^ 2
  have hx0 : 0 ≤ x := sq_nonneg s
  have hx1 : x ≤ 1 / 4 := by nlinarith
  have h1ps : 0 < 1 + s := by linarith
  have h1ms : 0 < 1 - s := by linarith
  have h1mx : 0 < 1 - x := by linarith
  have hrewrite1 : 2 * Real.sqrt (1 / 2 + t) = Real.sqrt 2 * Real.sqrt (1 + s) := by
    rw [← Real.sqrt_mul zero_le_two]
    have h2 : Real.sqrt (2 * (1 + s)) = Real.sqrt (4 * (1 / 2 + t)) := by
      congr 1; dsimp only [s]; ring
    rw [h2, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
  have hrewrite2 : 2 * Real.sqrt (1 / 2 - t) = Real.sqrt 2 * Real.sqrt (1 - s) := by
    rw [← Real.sqrt_mul zero_le_two]
    have h2 : Real.sqrt (2 * (1 - s)) = Real.sqrt (4 * (1 / 2 - t)) := by
      congr 1; dsimp only [s]; ring
    rw [h2, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
  rw [hrewrite1, hrewrite2, mul_inv, mul_inv, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hmain : (Real.sqrt (1 + s))⁻¹ + (Real.sqrt (1 - s))⁻¹ ≤ 2 + (3 / 4) * x + x ^ 2 := by
    have hsq_eq : ((Real.sqrt (1 + s))⁻¹ + (Real.sqrt (1 - s))⁻¹) ^ 2 =
        2 / (1 - x) + 2 / Real.sqrt (1 - x) := by
      have h1 : ((Real.sqrt (1 + s))⁻¹) ^ 2 = (1 + s)⁻¹ := by
        rw [inv_pow, Real.sq_sqrt h1ps.le]
      have h2 : ((Real.sqrt (1 - s))⁻¹) ^ 2 = (1 - s)⁻¹ := by
        rw [inv_pow, Real.sq_sqrt h1ms.le]
      have h3 : Real.sqrt (1 + s) * Real.sqrt (1 - s) = Real.sqrt (1 - x) := by
        rw [← Real.sqrt_mul h1ps.le]
        congr 1; dsimp only [x]; ring
      calc ((Real.sqrt (1 + s))⁻¹ + (Real.sqrt (1 - s))⁻¹) ^ 2
        _ = ((Real.sqrt (1 + s))⁻¹) ^ 2 + ((Real.sqrt (1 - s))⁻¹) ^ 2 +
              2 * ((Real.sqrt (1 + s))⁻¹ * (Real.sqrt (1 - s))⁻¹) := by ring
        _ = (1 + s)⁻¹ + (1 - s)⁻¹ + 2 * (Real.sqrt (1 + s) * Real.sqrt (1 - s))⁻¹ := by
            rw [h1, h2, mul_inv]
        _ = (1 + s)⁻¹ + (1 - s)⁻¹ + 2 / Real.sqrt (1 - x) := by rw [h3, div_eq_mul_inv]
        _ = 2 / (1 - x) + 2 / Real.sqrt (1 - x) := by
            congr 1
            have h1mx_eq : 1 - x = (1 + s) * (1 - s) := by dsimp only [x]; ring
            rw [h1mx_eq]
            field_simp [h1ps.ne', h1ms.ne']
            ring
    have hb1 : 1 / (1 - x) ≤ 1 + x + (4 / 3) * x ^ 2 := by
      rw [div_le_iff₀ h1mx]
      nlinarith [sq_nonneg x]
    have hb2 : 1 / Real.sqrt (1 - x) ≤ 1 + x / 2 + x ^ 2 / 2 := by
      have hsqrt_pos : 0 < Real.sqrt (1 - x) := Real.sqrt_pos.mpr h1mx
      rw [div_le_iff₀ hsqrt_pos]
      have hsq_ge : 1 ≤ (1 - x) * (1 + x / 2 + x ^ 2 / 2) ^ 2 := by
        have hrem : 0 ≤ 1 - 3 * x - x ^ 2 - x ^ 3 := by
          have hx2 : x ^ 2 ≤ 1 / 16 := by nlinarith
          have hx3 : x ^ 3 ≤ 1 / 64 := by nlinarith
          linarith
        nlinarith [sq_nonneg x]
      have hsq_lhs : (1 : ℝ) ^ 2 ≤ ((1 + x / 2 + x ^ 2 / 2) * Real.sqrt (1 - x)) ^ 2 := by
        rw [one_pow, mul_pow, Real.sq_sqrt h1mx.le]
        linarith
      nlinarith [mul_nonneg (by positivity : 0 ≤ 1 + x / 2 + x ^ 2 / 2) hsqrt_pos.le]
    have hsq_le : ((Real.sqrt (1 + s))⁻¹ + (Real.sqrt (1 - s))⁻¹) ^ 2 ≤
        (2 + (3 / 4) * x + x ^ 2) ^ 2 := by
      rw [hsq_eq]
      have hcomb : 2 / (1 - x) + 2 / Real.sqrt (1 - x) ≤ 4 + 3 * x + (11 / 3) * x ^ 2 := by
        rw [show 2 / (1 - x) = 2 * (1 / (1 - x)) by ring,
          show 2 / Real.sqrt (1 - x) = 2 * (1 / Real.sqrt (1 - x)) by ring]
        linarith
      nlinarith [sq_nonneg x, pow_nonneg hx0 3, pow_nonneg hx0 4]
    have hlhs_nn : 0 ≤ (Real.sqrt (1 + s))⁻¹ + (Real.sqrt (1 - s))⁻¹ := by positivity
    have hrhs_nn : 0 ≤ 2 + (3 / 4) * x + x ^ 2 := by positivity
    nlinarith
  have hpoly_eq : 2 + (3 / 4) * x + x ^ 2 = 2 + 3 * t ^ 2 + 16 * t ^ 4 := by
    dsimp only [x, s]; ring
  linarith

/-- Explicit upper bound for the first negative arch of the quadratic Fresnel integral
(Section 5): $\left|\int_{1/2}^{\sqrt{3/4}} \cos(2\pi w^2)\,dw\right| \le 23/100$. -/
theorem abs_integral_cos_two_pi_sq_le :
    |∫ w in (1 / 2 : ℝ)..(Real.sqrt (3 / 4 : ℝ)), Real.cos (2 * Real.pi * w ^ 2)| ≤ 23 / 100 := by
  have hsqrt14 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hle_end : (1 / 2 : ℝ) ≤ Real.sqrt (3 / 4 : ℝ) := by
    rw [← hsqrt14]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hcos_nonpos : ∀ w ∈ Icc (1 / 2 : ℝ) (Real.sqrt (3 / 4 : ℝ)),
      Real.cos (2 * Real.pi * w ^ 2) ≤ 0 := by
    intro w hw
    have hw2_lo : (1 / 4 : ℝ) ≤ w ^ 2 := by nlinarith [hw.1]
    have hw2_hi : w ^ 2 ≤ (3 / 4 : ℝ) := by
      have := pow_le_pow_left₀ (by linarith [hw.1]) hw.2 2
      rwa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 4)] at this
    have hmem : 2 * Real.pi * w ^ 2 - Real.pi ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := by
      constructor <;> nlinarith [Real.pi_pos]
    have hge := Real.cos_nonneg_of_mem_Icc hmem
    rw [Real.cos_sub_pi] at hge
    linarith
  have hint_nonpos : ∫ w in (1 / 2 : ℝ)..(Real.sqrt (3 / 4 : ℝ)),
      Real.cos (2 * Real.pi * w ^ 2) ≤ 0 :=
    integral_nonpos_of_nonpos hle_end hcos_nonpos
  rw [abs_of_nonpos hint_nonpos, ← intervalIntegral.integral_neg]
  have hsubst : ∫ w in (1 / 2 : ℝ)..(Real.sqrt (3 / 4 : ℝ)), -Real.cos (2 * Real.pi * w ^ 2) =
      ∫ u in (1 / 4 : ℝ)..(3 / 4 : ℝ), (-Real.cos (2 * Real.pi * u)) * (2 * Real.sqrt u)⁻¹ := by
    have hderiv : ∀ u ∈ uIcc (1 / 4 : ℝ) (3 / 4 : ℝ),
        HasDerivAt Real.sqrt (2 * Real.sqrt u)⁻¹ u := by
      intro u hu
      rw [uIcc_of_le (by norm_num : (1 / 4 : ℝ) ≤ 3 / 4)] at hu
      simpa [one_div] using Real.hasDerivAt_sqrt (by linarith [hu.1])
    have hcont' : ContinuousOn (fun u : ℝ ↦ (2 * Real.sqrt u)⁻¹) (uIcc (1 / 4) (3 / 4)) := by
      refine ContinuousOn.inv₀ (continuousOn_const.mul Real.continuous_sqrt.continuousOn) ?_
      intro u hu
      rw [uIcc_of_le (by norm_num : (1 / 4 : ℝ) ≤ 3 / 4)] at hu
      have : 0 < Real.sqrt u := Real.sqrt_pos.mpr (by linarith [hu.1])
      positivity
    have hgcont : Continuous fun w : ℝ ↦ -Real.cos (2 * Real.pi * w ^ 2) :=
      (continuous_cos_two_pi_pow 2).neg
    have hcomp := intervalIntegral.integral_comp_mul_deriv'
      (a := (1 / 4 : ℝ)) (b := (3 / 4 : ℝ))
      (f := Real.sqrt) (f' := fun u ↦ (2 * Real.sqrt u)⁻¹)
      (g := fun w ↦ -Real.cos (2 * Real.pi * w ^ 2))
      hderiv hcont' hgcont.continuousOn
    rw [hsqrt14] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le (by norm_num : (1 / 4 : ℝ) ≤ 3 / 4)] at hu
    simp only [Function.comp_apply]
    rw [Real.sq_sqrt (by linarith [hu.1])]
  rw [hsubst]
  let g : ℝ → ℝ := fun u ↦ (-Real.cos (2 * Real.pi * u)) * (2 * Real.sqrt u)⁻¹
  have hg_cont : ContinuousOn g (Icc (1 / 4 : ℝ) (3 / 4 : ℝ)) := by
    refine ContinuousOn.mul
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).neg.continuousOn)
      (ContinuousOn.inv₀ (continuousOn_const.mul Real.continuous_sqrt.continuousOn) ?_)
    intro u hu
    have : 0 < Real.sqrt u := Real.sqrt_pos.mpr (by linarith [hu.1])
    positivity
  have hint_left : IntervalIntegrable g MeasureTheory.volume (1 / 4) (1 / 2) :=
    (hg_cont.mono (by rw [uIcc_of_le (by norm_num)]; exact Icc_subset_Icc_right (by norm_num)))
      |>.intervalIntegrable
  have hint_right : IntervalIntegrable g MeasureTheory.volume (1 / 2) (3 / 4) :=
    (hg_cont.mono (by rw [uIcc_of_le (by norm_num)]; exact Icc_subset_Icc_left (by norm_num)))
      |>.intervalIntegrable
  have hsplit : ∫ u in (1 / 4 : ℝ)..(3 / 4 : ℝ), g u =
      (∫ u in (1 / 4 : ℝ)..(1 / 2 : ℝ), g u) + (∫ u in (1 / 2 : ℝ)..(3 / 4 : ℝ), g u) :=
    (intervalIntegral.integral_add_adjacent_intervals hint_left hint_right).symm
  have hleft_eq : ∫ u in (1 / 4 : ℝ)..(1 / 2 : ℝ), g u =
      ∫ t in (0 : ℝ)..(1 / 4 : ℝ), Real.cos (2 * Real.pi * t) * (2 * Real.sqrt (1 / 2 - t))⁻¹ := by
    have hsub := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := (1 / 4 : ℝ))
      (f := g) (1 / 2 : ℝ)
    rw [show (1 / 2 : ℝ) - 1 / 4 = 1 / 4 by norm_num, sub_zero] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp only [g]
    have hcos : -Real.cos (2 * Real.pi * (1 / 2 - t)) = Real.cos (2 * Real.pi * t) := by
      rw [show 2 * Real.pi * (1 / 2 - t) = Real.pi - 2 * Real.pi * t by ring,
        Real.cos_pi_sub, neg_neg]
    rw [hcos]
  have hright_eq : ∫ u in (1 / 2 : ℝ)..(3 / 4 : ℝ), g u =
      ∫ t in (0 : ℝ)..(1 / 4 : ℝ), Real.cos (2 * Real.pi * t) * (2 * Real.sqrt (1 / 2 + t))⁻¹ := by
    have hadd := intervalIntegral.integral_comp_add_left (a := (0 : ℝ)) (b := (1 / 4 : ℝ))
      (f := g) (1 / 2 : ℝ)
    rw [add_zero, show (1 / 2 : ℝ) + 1 / 4 = 3 / 4 by norm_num] at hadd
    rw [← hadd]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp only [g]
    have hcos : -Real.cos (2 * Real.pi * (1 / 2 + t)) = Real.cos (2 * Real.pi * t) := by
      rw [show 2 * Real.pi * (1 / 2 + t) = 2 * Real.pi * t + Real.pi by ring,
        Real.cos_add_pi, neg_neg]
    rw [hcos]
  have hI1 : IntervalIntegrable
      (fun t : ℝ ↦ Real.cos (2 * Real.pi * t) * (2 * Real.sqrt (1 / 2 - t))⁻¹)
      MeasureTheory.volume 0 (1 / 4) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    refine ContinuousOn.mul
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn)
      (ContinuousOn.inv₀
        (continuousOn_const.mul
          (Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).continuousOn) ?_)
    intro t ht
    have : 0 < Real.sqrt (1 / 2 - t) := Real.sqrt_pos.mpr (by linarith [ht.2])
    positivity
  have hI2 : IntervalIntegrable
      (fun t : ℝ ↦ Real.cos (2 * Real.pi * t) * (2 * Real.sqrt (1 / 2 + t))⁻¹)
      MeasureTheory.volume 0 (1 / 4) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    refine ContinuousOn.mul
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn)
      (ContinuousOn.inv₀
        (continuousOn_const.mul
          (Real.continuous_sqrt.comp (continuous_const.add continuous_id)).continuousOn) ?_)
    intro t ht
    have : 0 < Real.sqrt (1 / 2 + t) := Real.sqrt_pos.mpr (by linarith [ht.1])
    positivity
  have hsymm : ∫ u in (1 / 4 : ℝ)..(3 / 4 : ℝ), g u =
      ∫ t in (0 : ℝ)..(1 / 4 : ℝ),
        Real.cos (2 * Real.pi * t) *
          ((2 * Real.sqrt (1 / 2 + t))⁻¹ + (2 * Real.sqrt (1 / 2 - t))⁻¹) := by
    rw [hsplit, hleft_eq, hright_eq, add_comm, ← intervalIntegral.integral_add hI2 hI1]
    refine intervalIntegral.integral_congr fun t _ ↦ by ring
  change ∫ u in (1 / 4 : ℝ)..(3 / 4 : ℝ), g u ≤ 23 / 100
  rw [hsymm]
  let q : ℝ → ℝ := fun t ↦ (Real.sqrt 2)⁻¹ * ((2 + 3 * t ^ 2 + 16 * t ^ 4) *
    Real.cos (2 * Real.pi * t))
  have hq_int : IntervalIntegrable q MeasureTheory.volume 0 (1 / 4) := by
    have hc : Continuous q :=
      continuous_const.mul
        ((((continuous_const.add (continuous_const.mul (continuous_pow 2))).add
          (continuous_const.mul (continuous_pow 4)))).mul
          (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
    exact hc.intervalIntegrable 0 (1 / 4)
  have hpt_le : ∀ t ∈ Icc (0 : ℝ) (1 / 4 : ℝ),
      Real.cos (2 * Real.pi * t) *
        ((2 * Real.sqrt (1 / 2 + t))⁻¹ + (2 * Real.sqrt (1 / 2 - t))⁻¹) ≤ q t := by
    intro t ht
    have hcos_nn : 0 ≤ Real.cos (2 * Real.pi * t) :=
      Real.cos_nonneg_of_mem_Icc
        ⟨by nlinarith [Real.pi_pos, ht.1], by nlinarith [Real.pi_pos, ht.2]⟩
    have hbd := sqrt_half_symm_upper ht.1 ht.2
    have := mul_le_mul_of_nonneg_left hbd hcos_nn
    dsimp only [q]
    linarith
  have hsymm_int : IntervalIntegrable
      (fun t : ℝ ↦ Real.cos (2 * Real.pi * t) *
        ((2 * Real.sqrt (1 / 2 + t))⁻¹ + (2 * Real.sqrt (1 / 2 - t))⁻¹))
      MeasureTheory.volume 0 (1 / 4) := by
    have heq : (fun t : ℝ ↦ Real.cos (2 * Real.pi * t) *
        ((2 * Real.sqrt (1 / 2 + t))⁻¹ + (2 * Real.sqrt (1 / 2 - t))⁻¹)) =
        (fun t : ℝ ↦ Real.cos (2 * Real.pi * t) * (2 * Real.sqrt (1 / 2 + t))⁻¹ +
          Real.cos (2 * Real.pi * t) * (2 * Real.sqrt (1 / 2 - t))⁻¹) := by
      funext t; ring
    rw [heq]
    exact hI2.add hI1
  have hmono := intervalIntegral.integral_mono_on (by norm_num) hsymm_int hq_int hpt_le
  set ω : ℝ := 2 * Real.pi
  have hω0 : ω ≠ 0 := by positivity
  let F : ℝ → ℝ := fun t ↦
    ((2 + 3 * t ^ 2 + 16 * t ^ 4) / ω - (6 + 192 * t ^ 2) / ω ^ 3 + 384 / ω ^ 5) *
      Real.sin (ω * t) +
    ((6 * t + 64 * t ^ 3) / ω ^ 2 - 384 * t / ω ^ 4) * Real.cos (ω * t)
  have hFderiv : ∀ t ∈ uIcc (0 : ℝ) (1 / 4 : ℝ),
      HasDerivAt F ((2 + 3 * t ^ 2 + 16 * t ^ 4) * Real.cos (ω * t)) t := by
    intro t _
    have hωt : HasDerivAt (fun x : ℝ ↦ ω * x) ω t := by
      simpa [mul_one] using (hasDerivAt_id' t).const_mul ω
    have hsin : HasDerivAt (fun x : ℝ ↦ Real.sin (ω * x)) (Real.cos (ω * t) * ω) t :=
      (Real.hasDerivAt_sin (ω * t)).comp t hωt
    have hcos : HasDerivAt (fun x : ℝ ↦ Real.cos (ω * x)) (-Real.sin (ω * t) * ω) t :=
      (Real.hasDerivAt_cos (ω * t)).comp t hωt
    have hA : HasDerivAt
        (fun x : ℝ ↦ (2 + 3 * x ^ 2 + 16 * x ^ 4) / ω - (6 + 192 * x ^ 2) / ω ^ 3 + 384 / ω ^ 5)
        ((6 * t + 64 * t ^ 3) / ω - 384 * t / ω ^ 3) t := by
      have hd1 : HasDerivAt (fun x : ℝ ↦ 2 + 3 * x ^ 2 + 16 * x ^ 4) (6 * t + 64 * t ^ 3) t := by
        have := ((hasDerivAt_const t (2 : ℝ)).add ((hasDerivAt_pow 2 t).const_mul 3)).add
          ((hasDerivAt_pow 4 t).const_mul 16)
        convert this using 1; norm_num; ring
      have hd2 : HasDerivAt (fun x : ℝ ↦ 6 + 192 * x ^ 2) (384 * t) t := by
        have := (hasDerivAt_const t (6 : ℝ)).add ((hasDerivAt_pow 2 t).const_mul 192)
        convert this using 1; norm_num; ring
      have := ((hd1.div_const ω).sub (hd2.div_const (ω ^ 3))).add
        (hasDerivAt_const t (384 / ω ^ 5))
      convert this using 1; ring
    have hB : HasDerivAt
        (fun x : ℝ ↦ (6 * x + 64 * x ^ 3) / ω ^ 2 - 384 * x / ω ^ 4)
        ((6 + 192 * t ^ 2) / ω ^ 2 - 384 / ω ^ 4) t := by
      have hd1 : HasDerivAt (fun x : ℝ ↦ 6 * x + 64 * x ^ 3) (6 + 192 * t ^ 2) t := by
        have := ((hasDerivAt_id' t).const_mul 6).add ((hasDerivAt_pow 3 t).const_mul 64)
        convert this using 1; norm_num; ring
      have hd2 : HasDerivAt (fun x : ℝ ↦ 384 * x) 384 t := by
        simpa [mul_one] using (hasDerivAt_id' t).const_mul 384
      exact (hd1.div_const (ω ^ 2)).sub (hd2.div_const (ω ^ 4))
    have hprod := (hA.mul hsin).add (hB.mul hcos)
    convert hprod using 1
    field_simp [hω0]
    ring
  have hpoly_int : IntervalIntegrable
      (fun t : ℝ ↦ (2 + 3 * t ^ 2 + 16 * t ^ 4) * Real.cos (2 * Real.pi * t))
      MeasureTheory.volume 0 (1 / 4) := by
    have hc : Continuous fun t : ℝ ↦ (2 + 3 * t ^ 2 + 16 * t ^ 4) * Real.cos (2 * Real.pi * t) :=
      (((continuous_const.add (continuous_const.mul (continuous_pow 2))).add
        (continuous_const.mul (continuous_pow 4)))).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))
    exact hc.intervalIntegrable 0 (1 / 4)
  have hq_eval : ∫ t in (0 : ℝ)..(1 / 4 : ℝ), q t =
      (Real.sqrt 2)⁻¹ * (9 / (8 * Real.pi) - 9 / (4 * Real.pi ^ 3) + 12 / Real.pi ^ 5) := by
    dsimp only [q]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hFderiv hpoly_int]
    congr 1
    dsimp only [F, ω]
    have hsin1 : Real.sin (2 * Real.pi * (1 / 4 : ℝ)) = 1 := by
      rw [show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    have hcos1 : Real.cos (2 * Real.pi * (1 / 4 : ℝ)) = 0 := by
      rw [show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.cos_pi_div_two]
    rw [hsin1, hcos1]
    simp only [mul_zero, zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 3 ≠ 0),
      zero_pow (by norm_num : 4 ≠ 0), Real.sin_zero, Real.cos_zero, mul_one, zero_div,
      add_zero, sub_zero]
    field_simp [Real.pi_ne_zero]
    ring
  have hpi_lo : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have hpi_hi : Real.pi < (31416 / 10000 : ℝ) := by linarith [Real.pi_lt_d4]
  have hsqrt2_lo : (14142 / 10000 : ℝ) < Real.sqrt 2 := by
    have hsq : ((14142 / 10000 : ℝ)) ^ 2 < (Real.sqrt 2) ^ 2 := by
      rw [Real.sq_sqrt zero_le_two]
      norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hinv_pi1 : 9 / (8 * Real.pi) ≤ 9 / (8 * (31415 / 10000 : ℝ)) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  have hpi3_hi : Real.pi ^ 3 ≤ (31416 / 10000 : ℝ) ^ 3 :=
    (pow_lt_pow_left₀ hpi_hi (by positivity) (by norm_num)).le
  have hinv_pi3 : 9 / (4 * (31416 / 10000 : ℝ) ^ 3) ≤ 9 / (4 * Real.pi ^ 3) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  have hpi5_lo : (31415 / 10000 : ℝ) ^ 5 ≤ Real.pi ^ 5 :=
    (pow_lt_pow_left₀ hpi_lo (by positivity) (by norm_num)).le
  have hinv_pi5 : 12 / Real.pi ^ 5 ≤ 12 / (31415 / 10000 : ℝ) ^ 5 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) hpi5_lo
  have hnum_inner :
      9 / (8 * Real.pi) - 9 / (4 * Real.pi ^ 3) + 12 / Real.pi ^ 5 ≤
        (23 / 100 : ℝ) * (14142 / 10000 : ℝ) := by
    have hrat :
        9 / (8 * (31415 / 10000 : ℝ)) - 9 / (4 * (31416 / 10000 : ℝ) ^ 3) +
          12 / (31415 / 10000 : ℝ) ^ 5 ≤ (23 / 100 : ℝ) * (14142 / 10000 : ℝ) := by
      norm_num
    linarith
  have hfinal : (Real.sqrt 2)⁻¹ *
      (9 / (8 * Real.pi) - 9 / (4 * Real.pi ^ 3) + 12 / Real.pi ^ 5) ≤ 23 / 100 := by
    rw [inv_mul_le_iff₀ (Real.sqrt_pos.mpr zero_lt_two)]
    nlinarith
  linarith [hmono, hq_eval, hfinal]

/-! ### Section 3: Higher-Degree Fresnel Bounds (`d ≥ 2`) -/

/-- Lower bound for the first positive arch of the degree-`d` Fresnel integral (Section 6.4):
$\int_0^{(1/4)^{1/d}} \cos(2\pi w^d)\,dw \ge 38/100$ for all $d \ge 2$. -/
theorem integral_cos_two_pi_pow_ge {d : ℕ} (hd : 2 ≤ d) :
    (38 / 100 : ℝ) ≤
      ∫ w in (0 : ℝ)..((1 / 4 : ℝ) ^ (1 / (d : ℝ))), Real.cos (2 * Real.pi * w ^ d) := by
  set a : ℝ := (1 / 4 : ℝ) ^ (1 / (d : ℝ))
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hhalf_le_a : (1 / 2 : ℝ) ≤ a := by
    have h12 : (1 / 2 : ℝ) = (1 / 4 : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [h12]
    exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
      (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hd))
  have hsplit : ∫ w in (0 : ℝ)..a, Real.cos (2 * Real.pi * w ^ d) =
      (∫ w in (0 : ℝ)..(1 / 2 : ℝ), Real.cos (2 * Real.pi * w ^ d)) +
        (∫ w in (1 / 2 : ℝ)..a, Real.cos (2 * Real.pi * w ^ d)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((continuous_cos_two_pi_pow d).intervalIntegrable 0 (1 / 2))
      ((continuous_cos_two_pi_pow d).intervalIntegrable (1 / 2) a)).symm
  have hfirst : ∫ w in (0 : ℝ)..(1 / 2 : ℝ), Real.cos (2 * Real.pi * w ^ 2) ≤
      ∫ w in (0 : ℝ)..(1 / 2 : ℝ), Real.cos (2 * Real.pi * w ^ d) := by
    refine intervalIntegral.integral_mono_on (by norm_num)
      ((continuous_cos_two_pi_pow 2).intervalIntegrable 0 (1 / 2))
      ((continuous_cos_two_pi_pow d).intervalIntegrable 0 (1 / 2)) fun w hw ↦ ?_
    have hwd : w ^ d ≤ w ^ 2 := pow_le_pow_of_le_one hw.1 (by linarith [hw.2]) hd
    have hw2 : w ^ 2 ≤ 1 / 4 := by nlinarith [hw.1, hw.2]
    have h2pi_le : 2 * Real.pi * w ^ 2 ≤ Real.pi := by nlinarith [Real.pi_pos, hw2]
    exact Real.antitoneOn_cos
      ⟨mul_nonneg (by positivity) (pow_nonneg hw.1 d), by nlinarith [Real.pi_pos, hwd, hw2]⟩
      ⟨mul_nonneg (by positivity) (sq_nonneg w), h2pi_le⟩
      (mul_le_mul_of_nonneg_left hwd (by positivity))
  have hsecond : 0 ≤ ∫ w in (1 / 2 : ℝ)..a, Real.cos (2 * Real.pi * w ^ d) := by
    refine intervalIntegral.integral_nonneg hhalf_le_a fun w hw ↦ ?_
    have hwd : w ^ d ≤ 1 / 4 := by
      have ha_pow : a ^ d = 1 / 4 := rpow_inv_nat_pow (by norm_num) (by omega)
      calc w ^ d ≤ a ^ d := pow_le_pow_left₀ (by linarith [hw.1]) hw.2 d
        _ = 1 / 4 := ha_pow
    exact Real.cos_nonneg_of_mem_Icc
      ⟨by nlinarith [Real.pi_pos, pow_nonneg (by linarith [hw.1] : 0 ≤ w) d],
       by nlinarith [Real.pi_pos, hwd]⟩
  linarith [integral_cos_two_pi_sq_ge, hsplit, hfirst, hsecond]

/-- Trivial length bound on the first negative arch of the degree-`d` Fresnel integral
(Section 6.4):
$\left|\int_{(1/4)^{1/d}}^{(3/4)^{1/d}} \cos(2\pi w^d)\,dw\right| \le (3/4)^{1/d} - (1/4)^{1/d}$. -/
theorem abs_integral_cos_two_pi_pow_le_sub {d : ℕ} (hd : 2 ≤ d) :
    |∫ w in ((1 / 4 : ℝ) ^ (1 / (d : ℝ)))..((3 / 4 : ℝ) ^ (1 / (d : ℝ))),
      Real.cos (2 * Real.pi * w ^ d)| ≤
      (3 / 4 : ℝ) ^ (1 / (d : ℝ)) - (1 / 4 : ℝ) ^ (1 / (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hle : (1 / 4 : ℝ) ^ (1 / (d : ℝ)) ≤ (3 / 4 : ℝ) ^ (1 / (d : ℝ)) :=
    Real.rpow_le_rpow (by norm_num) (by norm_num) (by positivity)
  have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := MeasureTheory.volume) hle
    (f := fun w : ℝ ↦ Real.cos (2 * Real.pi * w ^ d))
  have h2 : ∫ w in ((1 / 4 : ℝ) ^ (1 / (d : ℝ)))..((3 / 4 : ℝ) ^ (1 / (d : ℝ))),
      |Real.cos (2 * Real.pi * w ^ d)| ≤
      ∫ _w in ((1 / 4 : ℝ) ^ (1 / (d : ℝ)))..((3 / 4 : ℝ) ^ (1 / (d : ℝ))), (1 : ℝ) := by
    refine intervalIntegral.integral_mono_on hle
      ((continuous_abs.comp (continuous_cos_two_pi_pow d)).intervalIntegrable _ _)
      intervalIntegrable_const fun w _ ↦ Real.abs_cos_le_one _
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h2
  exact h1.trans h2

/-- Monotonicity of the arch width $(3/4)^{1/d} - (1/4)^{1/d}$ for $d \ge 2$ (Section 6.4). -/
theorem rpow_three_fourths_sub_one_fourth_le_sqrt {d : ℕ} (hd : 2 ≤ d) :
    (3 / 4 : ℝ) ^ (1 / (d : ℝ)) - (1 / 4 : ℝ) ^ (1 / (d : ℝ)) ≤
      Real.sqrt (3 / 4) - Real.sqrt (1 / 4) := by
  let g : ℝ → ℝ := fun t ↦ (3 / 4 : ℝ) ^ t - (1 / 4 : ℝ) ^ t
  let g' : ℝ → ℝ := fun t ↦
    (3 / 4 : ℝ) ^ t * Real.log (3 / 4) - (1 / 4 : ℝ) ^ t * Real.log (1 / 4)
  have hderiv : ∀ t : ℝ, HasDerivAt g (g' t) t := by
    intro t
    exact (Real.hasStrictDerivAt_const_rpow (by norm_num : (0 : ℝ) < 3 / 4) t).hasDerivAt.sub
      (Real.hasStrictDerivAt_const_rpow (by norm_num : (0 : ℝ) < 1 / 4) t).hasDerivAt
  have hderiv_nn : ∀ t ∈ Icc (0 : ℝ) (1 / 2 : ℝ), 0 ≤ g' t := by
    intro t ht
    dsimp only [g']
    have hlog4 : (3 / 4 : ℝ) ≤ -Real.log (1 / 4 : ℝ) := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 4)
      linarith
    have hlog43 : -Real.log (3 / 4 : ℝ) ≤ 1 / 3 := by
      have h1 : Real.log (4 / 3 : ℝ) ≤ 4 / 3 - 1 :=
        Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3)
      have h2 : Real.log (4 / 3 : ℝ) = -Real.log (3 / 4 : ℝ) := by
        rw [← Real.log_inv]; norm_num
      linarith
    have h3t : (3 : ℝ) ^ t ≤ 2 := by
      calc (3 : ℝ) ^ t ≤ (3 : ℝ) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) ht.2
        _ = Real.sqrt 3 := (Real.sqrt_eq_rpow 3).symm
        _ ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
        _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    have h34_eq : (3 / 4 : ℝ) ^ t = (3 : ℝ) ^ t * (1 / 4 : ℝ) ^ t := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]
      norm_num
    have h14_pos : 0 < (1 / 4 : ℝ) ^ t := Real.rpow_pos_of_pos (by norm_num) t
    have hneg_log34_nn : 0 ≤ -Real.log (3 / 4 : ℝ) := by
      have : Real.log (3 / 4 : ℝ) ≤ 3 / 4 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      linarith
    have hprod : (3 : ℝ) ^ t * (-Real.log (3 / 4 : ℝ)) ≤ -Real.log (1 / 4 : ℝ) := by
      calc (3 : ℝ) ^ t * (-Real.log (3 / 4 : ℝ))
        _ ≤ 2 * (1 / 3 : ℝ) :=
            mul_le_mul h3t hlog43 hneg_log34_nn zero_le_two
        _ ≤ 3 / 4 := by norm_num
        _ ≤ -Real.log (1 / 4 : ℝ) := hlog4
    have hmul := mul_le_mul_of_nonneg_right hprod h14_pos.le
    rw [h34_eq]
    nlinarith
  have hmono : MonotoneOn g (Icc 0 (1 / 2)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
      (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [(hderiv t).deriv]
        exact hderiv_nn t (interior_subset ht))
  have hd_le : 1 / (d : ℝ) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hd)
  have hmem : 1 / (d : ℝ) ∈ Icc (0 : ℝ) (1 / 2 : ℝ) :=
    ⟨by positivity, hd_le⟩
  have hle := hmono hmem ⟨by norm_num, le_rfl⟩ hd_le
  dsimp only [g] at hle
  rwa [← Real.sqrt_eq_rpow (3 / 4), ← Real.sqrt_eq_rpow (1 / 4)] at hle

/-- Numerical bound $\sqrt{3/4} - \sqrt{1/4} \le 37/100$ (Section 6.4). -/
theorem sqrt_three_fourths_sub_sqrt_one_fourth_le :
    Real.sqrt (3 / 4) - Real.sqrt (1 / 4) ≤ 37 / 100 := by
  have h14 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h34 : Real.sqrt (3 / 4 : ℝ) ≤ 87 / 100 := by
    have hsq : (Real.sqrt (3 / 4 : ℝ)) ^ 2 ≤ (87 / 100 : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [Real.sqrt_nonneg (3 / 4 : ℝ)]
  linarith

/-- Combined upper bound on the first negative arch of the degree-`d` Fresnel integral
(Section 6.4):
$\left|\int_{(1/4)^{1/d}}^{(3/4)^{1/d}} \cos(2\pi w^d)\,dw\right| \le 37/100$ for all $d \ge 2$. -/
theorem abs_integral_cos_two_pi_pow_le {d : ℕ} (hd : 2 ≤ d) :
    |∫ w in ((1 / 4 : ℝ) ^ (1 / (d : ℝ)))..((3 / 4 : ℝ) ^ (1 / (d : ℝ))),
      Real.cos (2 * Real.pi * w ^ d)| ≤ 37 / 100 :=
  (abs_integral_cos_two_pi_pow_le_sub hd).trans
    ((rpow_three_fourths_sub_one_fourth_le_sqrt hd).trans
      sqrt_three_fourths_sub_sqrt_one_fourth_le)

/-! ### Section 4: Alternating-Block Nonnegativity and Uniform Lower Bound -/

/-- Alternating-block nonnegativity between consecutive zeros $((4k - 1)/4)^{1/d}$ and
$((4k + 3)/4)^{1/d}$ for all $d \ge 2$ and $k \ge 1$ (Section 5). -/
theorem integral_cos_two_pi_pow_alternating_ge {d k : ℕ} (hd : 2 ≤ d) (hk : 1 ≤ k) :
    0 ≤ ∫ w in (((4 * (k : ℝ) - 1) / 4) ^ (1 / (d : ℝ)))..
        (((4 * (k : ℝ) + 3) / 4) ^ (1 / (d : ℝ))),
        Real.cos (2 * Real.pi * w ^ d) := by
  set a : ℝ := (4 * (k : ℝ) - 1) / 4
  set b : ℝ := a + 1 / 2
  set c : ℝ := a + 1
  have hc_eq : c = (4 * (k : ℝ) + 3) / 4 := by dsimp only [c, a]; ring
  rw [← hc_eq]
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have ha_pos : 0 < a := by dsimp only [a]; linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hsubst : ∫ w in (a ^ (1 / (d : ℝ)))..(c ^ (1 / (d : ℝ))), Real.cos (2 * Real.pi * w ^ d) =
      ∫ u in a..c, Real.cos (2 * Real.pi * u) *
        ((1 / (d : ℝ)) * u ^ (1 / (d : ℝ) - 1)) := by
    have hderiv : ∀ u ∈ uIcc a c,
        HasDerivAt (fun x : ℝ ↦ x ^ (1 / (d : ℝ))) ((1 / (d : ℝ)) * u ^ (1 / (d : ℝ) - 1)) u := by
      intro u hu
      rw [uIcc_of_le (by dsimp only [c]; linarith)] at hu
      exact Real.hasDerivAt_rpow_const (Or.inl (by linarith [hu.1]))
    have hcont' : ContinuousOn (fun u : ℝ ↦ (1 / (d : ℝ)) * u ^ (1 / (d : ℝ) - 1)) (uIcc a c) := by
      refine ContinuousOn.mul continuousOn_const ?_
      refine ContinuousOn.rpow_const continuousOn_id fun u hu ↦ Or.inl ?_
      rw [uIcc_of_le (by dsimp only [c]; linarith)] at hu
      linarith [hu.1]
    have hcomp := intervalIntegral.integral_comp_mul_deriv'
      (a := a) (b := c)
      (f := fun x : ℝ ↦ x ^ (1 / (d : ℝ)))
      (f' := fun u : ℝ ↦ (1 / (d : ℝ)) * u ^ (1 / (d : ℝ) - 1))
      (g := fun w : ℝ ↦ Real.cos (2 * Real.pi * w ^ d))
      hderiv hcont' (continuous_cos_two_pi_pow d).continuousOn
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le (by dsimp only [c]; linarith)] at hu
    simp only [Function.comp_apply]
    rw [rpow_inv_nat_pow (by linarith [hu.1]) (by omega)]
  rw [hsubst]
  let hfun : ℝ → ℝ := fun u ↦ Real.cos (2 * Real.pi * u) * ((1 / (d : ℝ)) * u ^ (1 / (d : ℝ) - 1))
  have hh_cont : ContinuousOn hfun (Icc a c) := by
    refine ContinuousOn.mul
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn)
      (ContinuousOn.mul continuousOn_const
        (ContinuousOn.rpow_const continuousOn_id fun u hu ↦ Or.inl (by linarith [hu.1])))
  have hint1 : IntervalIntegrable hfun MeasureTheory.volume a b :=
    (hh_cont.mono (by
      rw [uIcc_of_le (by dsimp only [b]; linarith)]
      exact Icc_subset_Icc_right (by dsimp only [b, c]; linarith))).intervalIntegrable
  have hint2 : IntervalIntegrable hfun MeasureTheory.volume b c :=
    (hh_cont.mono (by
      rw [uIcc_of_le (by dsimp only [b, c]; linarith)]
      exact Icc_subset_Icc_left (by dsimp only [b]; linarith))).intervalIntegrable
  have hsplit : ∫ u in a..c, hfun u = (∫ u in a..b, hfun u) + (∫ u in b..c, hfun u) :=
    (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
  have hpart1 : ∫ u in a..b, hfun u =
      ∫ t in (0 : ℝ)..(1 / 2 : ℝ),
        Real.sin (2 * Real.pi * t) * ((1 / (d : ℝ)) * (a + t) ^ (1 / (d : ℝ) - 1)) := by
    have hadd := intervalIntegral.integral_comp_add_left (a := (0 : ℝ)) (b := (1 / 2 : ℝ))
      (f := hfun) a
    rw [add_zero] at hadd
    rw [show b = a + 1 / 2 by rfl, ← hadd]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp only [hfun]
    have hcos : Real.cos (2 * Real.pi * (a + t)) = Real.sin (2 * Real.pi * t) := by
      have harg : 2 * Real.pi * (a + t) =
          (2 * Real.pi * t - Real.pi / 2) + (k : ℤ) * (2 * Real.pi) := by
        dsimp only [a]; push_cast; ring
      rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_sub_pi_div_two]
    rw [hcos]
  have hpart2 : ∫ u in b..c, hfun u =
      ∫ t in (0 : ℝ)..(1 / 2 : ℝ),
        -(Real.sin (2 * Real.pi * t) * ((1 / (d : ℝ)) * (b + t) ^ (1 / (d : ℝ) - 1))) := by
    have hadd := intervalIntegral.integral_comp_add_left (a := (0 : ℝ)) (b := (1 / 2 : ℝ))
      (f := hfun) b
    rw [add_zero, show b + 1 / 2 = c by dsimp only [b, c]; ring] at hadd
    rw [← hadd]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp only [hfun]
    have hcos : Real.cos (2 * Real.pi * (b + t)) = -Real.sin (2 * Real.pi * t) := by
      have harg : 2 * Real.pi * (b + t) =
          (2 * Real.pi * t + Real.pi / 2) + (k : ℤ) * (2 * Real.pi) := by
        dsimp only [b, a]; push_cast; ring
      rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_add_pi_div_two]
    rw [hcos]; ring
  have hI1 : IntervalIntegrable
      (fun t : ℝ ↦ Real.sin (2 * Real.pi * t) * ((1 / (d : ℝ)) * (a + t) ^ (1 / (d : ℝ) - 1)))
      MeasureTheory.volume 0 (1 / 2) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    refine ContinuousOn.mul
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn)
      (ContinuousOn.mul continuousOn_const
        (ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id)
          fun t ht ↦ Or.inl (by linarith [ht.1])))
  have hI2 : IntervalIntegrable
      (fun t : ℝ ↦ -(Real.sin (2 * Real.pi * t) * ((1 / (d : ℝ)) * (b + t) ^ (1 / (d : ℝ) - 1))))
      MeasureTheory.volume 0 (1 / 2) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    refine ContinuousOn.neg (ContinuousOn.mul
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn)
      (ContinuousOn.mul continuousOn_const
        (ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id)
          fun t ht ↦ Or.inl (by dsimp only [b]; linarith [ht.1]))))
  change 0 ≤ ∫ u in a..c, hfun u
  rw [hsplit, hpart1, hpart2, ← intervalIntegral.integral_add hI1 hI2]
  refine intervalIntegral.integral_nonneg (by norm_num) fun t ht ↦ ?_
  have hsin_nn : 0 ≤ Real.sin (2 * Real.pi * t) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos, ht.1])
      (by nlinarith [Real.pi_pos, ht.2])
  have hexp_neg : 1 / (d : ℝ) - 1 ≤ 0 := by
    have : 1 / (d : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hd_ge2
    linarith
  have hrpow_le : (b + t) ^ (1 / (d : ℝ) - 1) ≤ (a + t) ^ (1 / (d : ℝ) - 1) :=
    Real.rpow_le_rpow_of_nonpos (by linarith [ht.1]) (by dsimp only [b]; linarith) hexp_neg
  have hdiff_nn : 0 ≤ (1 / (d : ℝ)) * (a + t) ^ (1 / (d : ℝ) - 1) -
      (1 / (d : ℝ)) * (b + t) ^ (1 / (d : ℝ) - 1) := by
    have := mul_le_mul_of_nonneg_left hrpow_le (by positivity : (0 : ℝ) ≤ 1 / (d : ℝ))
    linarith
  have hprod_nn := mul_nonneg hsin_nn hdiff_nn
  linarith

private lemma integral_cos_two_pi_pow_partial_block_nonneg {d k : ℕ} (hd : 2 ≤ d) (hk : 1 ≤ k)
    {T : ℝ} (hT_lo : ((4 * (k : ℝ) - 1) / 4) ^ (1 / (d : ℝ)) ≤ T)
    (hT_hi : T ≤ ((4 * (k : ℝ) + 3) / 4) ^ (1 / (d : ℝ))) :
    0 ≤ ∫ w in (((4 * (k : ℝ) - 1) / 4) ^ (1 / (d : ℝ)))..T, Real.cos (2 * Real.pi * w ^ d) := by
  set a : ℝ := ((4 * (k : ℝ) - 1) / 4) ^ (1 / (d : ℝ))
  set m : ℝ := ((4 * (k : ℝ) + 1) / 4) ^ (1 / (d : ℝ))
  set c : ℝ := ((4 * (k : ℝ) + 3) / 4) ^ (1 / (d : ℝ))
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have ha_nn : 0 ≤ a := Real.rpow_nonneg (by linarith) _
  have hm_nn : 0 ≤ m := Real.rpow_nonneg (by linarith) _
  have ha_pow : a ^ d = (4 * (k : ℝ) - 1) / 4 :=
    rpow_inv_nat_pow (by linarith) (by omega)
  have hm_pow : m ^ d = (4 * (k : ℝ) + 1) / 4 :=
    rpow_inv_nat_pow (by linarith) (by omega)
  have hc_pow : c ^ d = (4 * (k : ℝ) + 3) / 4 :=
    rpow_inv_nat_pow (by linarith) (by omega)
  by_cases hTm : T ≤ m
  · refine intervalIntegral.integral_nonneg hT_lo fun w hw ↦ ?_
    have hw_nn : 0 ≤ w := ha_nn.trans hw.1
    have hwd_lo : (4 * (k : ℝ) - 1) / 4 ≤ w ^ d := by
      rw [← ha_pow]; exact pow_le_pow_left₀ ha_nn hw.1 d
    have hwd_hi : w ^ d ≤ (4 * (k : ℝ) + 1) / 4 := by
      rw [← hm_pow]; exact pow_le_pow_left₀ hw_nn (hw.2.trans hTm) d
    have harg : 2 * Real.pi * w ^ d =
        (2 * Real.pi * (w ^ d - (k : ℝ))) + (k : ℤ) * (2 * Real.pi) := by
      push_cast; ring
    rw [harg, Real.cos_add_int_mul_two_pi]
    exact Real.cos_nonneg_of_mem_Icc
      ⟨by nlinarith [Real.pi_pos, hwd_lo], by nlinarith [Real.pi_pos, hwd_hi]⟩
  · have hmT : m ≤ T := le_of_not_ge hTm
    have htail_nonpos : ∫ w in T..c, Real.cos (2 * Real.pi * w ^ d) ≤ 0 := by
      refine integral_nonpos_of_nonpos hT_hi fun w hw ↦ ?_
      have hw_nn : 0 ≤ w := hm_nn.trans (hmT.trans hw.1)
      have hwd_lo : (4 * (k : ℝ) + 1) / 4 ≤ w ^ d := by
        rw [← hm_pow]; exact pow_le_pow_left₀ hm_nn (hmT.trans hw.1) d
      have hwd_hi : w ^ d ≤ (4 * (k : ℝ) + 3) / 4 := by
        rw [← hc_pow]; exact pow_le_pow_left₀ hw_nn hw.2 d
      have harg : 2 * Real.pi * w ^ d =
          (2 * Real.pi * (w ^ d - (k : ℝ) - 1 / 2) + Real.pi) + (k : ℤ) * (2 * Real.pi) := by
        push_cast; ring
      rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_add_pi]
      have hge := Real.cos_nonneg_of_mem_Icc
        (x := 2 * Real.pi * (w ^ d - (k : ℝ) - 1 / 2))
        ⟨by nlinarith [Real.pi_pos, hwd_lo], by nlinarith [Real.pi_pos, hwd_hi]⟩
      linarith
    have hsplit : ∫ w in a..c, Real.cos (2 * Real.pi * w ^ d) =
        (∫ w in a..T, Real.cos (2 * Real.pi * w ^ d)) +
          (∫ w in T..c, Real.cos (2 * Real.pi * w ^ d)) :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((continuous_cos_two_pi_pow d).intervalIntegrable a T)
        ((continuous_cos_two_pi_pow d).intervalIntegrable T c)).symm
    have hfull := integral_cos_two_pi_pow_alternating_ge hd hk
    linarith

private lemma integral_cos_two_pi_pow_blocks_nonneg {d : ℕ} (hd : 2 ≤ d) (m : ℕ) :
    0 ≤ ∫ w in ((3 / 4 : ℝ) ^ (1 / (d : ℝ)))..(((4 * ((m + 1 : ℕ) : ℝ) - 1) / 4) ^ (1 / (d : ℝ))),
        Real.cos (2 * Real.pi * w ^ d) := by
  induction m with
  | zero =>
    have heq : (4 * ((0 + 1 : ℕ) : ℝ) - 1) / 4 = 3 / 4 := by norm_num
    rw [heq, intervalIntegral.integral_same]
  | succ m ih =>
    have hsplit :
        ∫ w in ((3 / 4 : ℝ) ^ (1 / (d : ℝ)))..
            (((4 * ((m + 2 : ℕ) : ℝ) - 1) / 4) ^ (1 / (d : ℝ))),
            Real.cos (2 * Real.pi * w ^ d) =
          (∫ w in ((3 / 4 : ℝ) ^ (1 / (d : ℝ)))..
              (((4 * ((m + 1 : ℕ) : ℝ) - 1) / 4) ^ (1 / (d : ℝ))),
              Real.cos (2 * Real.pi * w ^ d)) +
          (∫ w in (((4 * ((m + 1 : ℕ) : ℝ) - 1) / 4) ^ (1 / (d : ℝ)))..
              (((4 * ((m + 1 : ℕ) : ℝ) + 3) / 4) ^ (1 / (d : ℝ))),
              Real.cos (2 * Real.pi * w ^ d)) := by
      have hend : (4 * ((m + 2 : ℕ) : ℝ) - 1) / 4 = (4 * ((m + 1 : ℕ) : ℝ) + 3) / 4 := by
        push_cast; ring
      rw [hend]
      exact (intervalIntegral.integral_add_adjacent_intervals
        ((continuous_cos_two_pi_pow d).intervalIntegrable _ _)
        ((continuous_cos_two_pi_pow d).intervalIntegrable _ _)).symm
    rw [hsplit]
    exact add_nonneg ih (integral_cos_two_pi_pow_alternating_ge hd (by omega))

/-- Uniform positive lower bound for the generalized Fresnel cosine integral (Sections 5 and 6.4):
for all integers $d \ge 2$ and all $T \ge 1/100$,
$\int_0^T \cos(2\pi w^d)\,dw \ge 1/200$. -/
theorem integral_cos_two_pi_pow_pos_lower_bound {d : ℕ} (hd : 2 ≤ d) {T : ℝ}
    (hT : (1 / 100 : ℝ) ≤ T) :
    (1 / 200 : ℝ) ≤ ∫ w in (0 : ℝ)..T, Real.cos (2 * Real.pi * w ^ d) := by
  set w₀ : ℝ := (1 / 4 : ℝ) ^ (1 / (d : ℝ))
  set w₁ : ℝ := (3 / 4 : ℝ) ^ (1 / (d : ℝ))
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hw₀_ge_half : (1 / 2 : ℝ) ≤ w₀ := by
    have h12 : (1 / 2 : ℝ) = (1 / 4 : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [h12]
    exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
      (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hd))
  have hw₀_le_w₁ : w₀ ≤ w₁ := Real.rpow_le_rpow (by norm_num) (by norm_num) (by positivity)
  have hw₀_pow : w₀ ^ d = 1 / 4 := rpow_inv_nat_pow (by norm_num) (by omega)
  have hw₁_pow : w₁ ^ d = 3 / 4 := rpow_inv_nat_pow (by norm_num) (by omega)
  have hfirst_two : (1 / 100 : ℝ) ≤ ∫ w in (0 : ℝ)..w₁, Real.cos (2 * Real.pi * w ^ d) := by
    have hsplit : ∫ w in (0 : ℝ)..w₁, Real.cos (2 * Real.pi * w ^ d) =
        (∫ w in (0 : ℝ)..w₀, Real.cos (2 * Real.pi * w ^ d)) +
          (∫ w in w₀..w₁, Real.cos (2 * Real.pi * w ^ d)) :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((continuous_cos_two_pi_pow d).intervalIntegrable 0 w₀)
        ((continuous_cos_two_pi_pow d).intervalIntegrable w₀ w₁)).symm
    have h1 := integral_cos_two_pi_pow_ge hd
    have h2 := (abs_le.mp (abs_integral_cos_two_pi_pow_le hd)).1
    linarith
  by_cases hTw₀ : T ≤ w₀
  · have hsplit : ∫ w in (0 : ℝ)..T, Real.cos (2 * Real.pi * w ^ d) =
        (∫ w in (0 : ℝ)..(1 / 100 : ℝ), Real.cos (2 * Real.pi * w ^ d)) +
          (∫ w in (1 / 100 : ℝ)..T, Real.cos (2 * Real.pi * w ^ d)) :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((continuous_cos_two_pi_pow d).intervalIntegrable 0 (1 / 100))
        ((continuous_cos_two_pi_pow d).intervalIntegrable (1 / 100) T)).symm
    have hinit : (1 / 200 : ℝ) ≤ ∫ w in (0 : ℝ)..(1 / 100 : ℝ), Real.cos (2 * Real.pi * w ^ d) := by
      have hmono : ∫ _w in (0 : ℝ)..(1 / 100 : ℝ), (1 / 2 : ℝ) ≤
          ∫ w in (0 : ℝ)..(1 / 100 : ℝ), Real.cos (2 * Real.pi * w ^ d) := by
        refine intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
          ((continuous_cos_two_pi_pow d).intervalIntegrable 0 (1 / 100)) fun w hw ↦ ?_
        have hwd_nn : 0 ≤ w ^ d := pow_nonneg hw.1 d
        have hwd : w ^ d ≤ (1 / 100 : ℝ) ^ 2 := by
          calc w ^ d ≤ w ^ 2 := pow_le_pow_of_le_one hw.1 (by linarith [hw.2]) hd
            _ ≤ (1 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ hw.1 hw.2 2
        have harg_nn : 0 ≤ 2 * Real.pi * w ^ d := mul_nonneg (by positivity) hwd_nn
        have harg : 2 * Real.pi * w ^ d ≤ 1 := by
          have hpi : Real.pi < 4 := by linarith [Real.pi_lt_d2]
          nlinarith [Real.pi_pos, hwd_nn, hwd]
        have hcos := cos_ge_one_sub_sq_div_two harg_nn
        have hsq : (2 * Real.pi * w ^ d) ^ 2 ≤ 1 := by nlinarith
        linarith
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      linarith
    have hrest : 0 ≤ ∫ w in (1 / 100 : ℝ)..T, Real.cos (2 * Real.pi * w ^ d) := by
      refine intervalIntegral.integral_nonneg hT fun w hw ↦ ?_
      have hwd : w ^ d ≤ 1 / 4 := by
        rw [← hw₀_pow]
        exact pow_le_pow_left₀ (by linarith [hw.1]) (hw.2.trans hTw₀) d
      exact Real.cos_nonneg_of_mem_Icc
        ⟨by nlinarith [Real.pi_pos, pow_nonneg (by linarith [hw.1] : 0 ≤ w) d],
         by nlinarith [Real.pi_pos, hwd]⟩
    linarith
  · have hw₀T : w₀ ≤ T := le_of_not_ge hTw₀
    by_cases hTw₁ : T ≤ w₁
    · have htail : ∫ w in T..w₁, Real.cos (2 * Real.pi * w ^ d) ≤ 0 := by
        refine integral_nonpos_of_nonpos hTw₁ fun w hw ↦ ?_
        have hw_nn : 0 ≤ w := by linarith [hw₀_ge_half, hw₀T, hw.1]
        have hwd_lo : 1 / 4 ≤ w ^ d := by
          rw [← hw₀_pow]; exact pow_le_pow_left₀ (by positivity) (hw₀T.trans hw.1) d
        have hwd_hi : w ^ d ≤ 3 / 4 := by
          rw [← hw₁_pow]; exact pow_le_pow_left₀ hw_nn hw.2 d
        have hge := Real.cos_nonneg_of_mem_Icc
          (x := 2 * Real.pi * w ^ d - Real.pi)
          ⟨by nlinarith [Real.pi_pos, hwd_lo], by nlinarith [Real.pi_pos, hwd_hi]⟩
        rw [Real.cos_sub_pi] at hge
        linarith
      have hsplit : ∫ w in (0 : ℝ)..w₁, Real.cos (2 * Real.pi * w ^ d) =
          (∫ w in (0 : ℝ)..T, Real.cos (2 * Real.pi * w ^ d)) +
            (∫ w in T..w₁, Real.cos (2 * Real.pi * w ^ d)) :=
        (intervalIntegral.integral_add_adjacent_intervals
          ((continuous_cos_two_pi_pow d).intervalIntegrable 0 T)
          ((continuous_cos_two_pi_pow d).intervalIntegrable T w₁)).symm
      linarith
    · have hw₁T : w₁ < T := lt_of_not_ge hTw₁
      have hTd_gt : 3 / 4 < T ^ d := by
        rw [← hw₁_pow]
        exact pow_lt_pow_left₀ hw₁T (by positivity) (by omega)
      set K : ℕ := ⌊T ^ d + 1 / 4⌋₊
      have hK_ge1 : 1 ≤ K :=
        (Nat.le_floor_iff (by linarith)).mpr (by norm_num; linarith)
      have hK_le : (K : ℝ) ≤ T ^ d + 1 / 4 := Nat.floor_le (by linarith)
      have hK_gt : T ^ d + 1 / 4 < (K : ℝ) + 1 := Nat.lt_floor_add_one _
      set bK : ℝ := ((4 * (K : ℝ) - 1) / 4) ^ (1 / (d : ℝ))
      have hT_lo : bK ≤ T := by
        have h1 : (4 * (K : ℝ) - 1) / 4 ≤ T ^ d := by linarith
        have h2 := Real.rpow_le_rpow (by
          have : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge1
          linarith) h1 (by positivity : (0 : ℝ) ≤ 1 / (d : ℝ))
        rwa [← Real.rpow_natCast T d, ← Real.rpow_mul (by linarith),
          mul_one_div_cancel hd_pos.ne', Real.rpow_one] at h2
      have hT_hi : T ≤ ((4 * (K : ℝ) + 3) / 4) ^ (1 / (d : ℝ)) := by
        have h1 : T ^ d ≤ (4 * (K : ℝ) + 3) / 4 := by linarith
        have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ 1 / (d : ℝ))
        rwa [← Real.rpow_natCast T d, ← Real.rpow_mul (by linarith),
          mul_one_div_cancel hd_pos.ne', Real.rpow_one] at h2
      have hblocks : 0 ≤ ∫ w in w₁..bK, Real.cos (2 * Real.pi * w ^ d) := by
        have hKm : K = (K - 1) + 1 := by omega
        have hbK_eq : bK = ((4 * (((K - 1) + 1 : ℕ) : ℝ) - 1) / 4) ^ (1 / (d : ℝ)) := by
          dsimp only [bK]; rw [← hKm]
        rw [hbK_eq]
        exact integral_cos_two_pi_pow_blocks_nonneg hd (K - 1)
      have hpartial := integral_cos_two_pi_pow_partial_block_nonneg hd hK_ge1 hT_lo hT_hi
      have hsplit1 : ∫ w in (0 : ℝ)..T, Real.cos (2 * Real.pi * w ^ d) =
          (∫ w in (0 : ℝ)..bK, Real.cos (2 * Real.pi * w ^ d)) +
            (∫ w in bK..T, Real.cos (2 * Real.pi * w ^ d)) :=
        (intervalIntegral.integral_add_adjacent_intervals
          ((continuous_cos_two_pi_pow d).intervalIntegrable 0 bK)
          ((continuous_cos_two_pi_pow d).intervalIntegrable bK T)).symm
      have hsplit2 : ∫ w in (0 : ℝ)..bK, Real.cos (2 * Real.pi * w ^ d) =
          (∫ w in (0 : ℝ)..w₁, Real.cos (2 * Real.pi * w ^ d)) +
            (∫ w in w₁..bK, Real.cos (2 * Real.pi * w ^ d)) :=
        (intervalIntegral.integral_add_adjacent_intervals
          ((continuous_cos_two_pi_pow d).intervalIntegrable 0 w₁)
          ((continuous_cos_two_pi_pow d).intervalIntegrable w₁ bK)).symm
      linarith

/-- Major-arc oscillatory integral lower bound (Sections 5 and 6.4): for all integers $d \ge 2$,
real phases $s \in \mathbb{R}$, and $X > 0$,
$\frac{1/200}{\max(1, |s|^{1/d} X)} \le \Re\left(\frac{1}{X} \int_0^X e(s v^d)\,dv\right)$. -/
theorem re_avg_integral_e_pow_ge {d : ℕ} (hd : 2 ≤ d) (s : ℝ) {X : ℝ} (hX : 0 < X) :
    (1 / 200 : ℝ) / max 1 ((|s| ^ (1 / (d : ℝ))) * X) ≤
      ((X : ℝ)⁻¹ * ∫ v in (0 : ℝ)..X, e (s * v ^ d)).re := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hre_eq : ((X : ℝ)⁻¹ * ∫ v in (0 : ℝ)..X, e (s * v ^ d)).re =
      X⁻¹ * ∫ v in (0 : ℝ)..X, Real.cos (2 * Real.pi * (|s| * v ^ d)) := by
    have hcont : Continuous fun v : ℝ ↦ e (s * v ^ d) :=
      continuous_e.comp (continuous_const.mul (continuous_pow d))
    rw [Complex.re_ofReal_mul, ← Complex.reCLM_apply,
      ← Complex.reCLM.intervalIntegral_comp_comm (hcont.intervalIntegrable 0 X)]
    congr 1
    refine intervalIntegral.integral_congr fun v _ ↦ ?_
    rw [Complex.reCLM_apply, re_e]
    rcases le_total 0 s with hs | hs
    · rw [abs_of_nonneg hs]
    · rw [abs_of_nonpos hs, show 2 * Real.pi * (-s * v ^ d) = -(2 * Real.pi * (s * v ^ d)) by ring,
        Real.cos_neg]
  rw [hre_eq]
  set c : ℝ := |s| ^ (1 / (d : ℝ))
  set T : ℝ := c * X
  have hc_nn : 0 ≤ c := by positivity
  have hc_pow : c ^ d = |s| := rpow_inv_nat_pow (abs_nonneg s) (by omega)
  by_cases hT : T < 1 / 100
  · have hmax : max 1 T = 1 := max_eq_left (by linarith)
    rw [hmax, div_one]
    have hmono : ∫ _v in (0 : ℝ)..X, (1 / 200 : ℝ) ≤
        ∫ v in (0 : ℝ)..X, Real.cos (2 * Real.pi * (|s| * v ^ d)) := by
      refine intervalIntegral.integral_mono_on hX.le intervalIntegrable_const
        ((Real.continuous_cos.comp
          (continuous_const.mul (continuous_const.mul (continuous_pow d)))).intervalIntegrable 0 X)
        fun v hv ↦ ?_
      have hvd_nn : 0 ≤ |s| * v ^ d := mul_nonneg (abs_nonneg s) (pow_nonneg hv.1 d)
      have harg_nn : 0 ≤ 2 * Real.pi * (|s| * v ^ d) := mul_nonneg (by positivity) hvd_nn
      have harg_le : 2 * Real.pi * (|s| * v ^ d) ≤ 1 := by
        have hvd : |s| * v ^ d ≤ T ^ d := by
          calc |s| * v ^ d ≤ |s| * X ^ d :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv.1 hv.2 d) (abs_nonneg s)
            _ = (c * X) ^ d := by rw [mul_pow, hc_pow]
            _ = T ^ d := rfl
        have hTd : T ^ d ≤ (1 / 100 : ℝ) ^ 2 := by
          have hTnn : 0 ≤ T := by positivity
          calc T ^ d ≤ (1 / 100 : ℝ) ^ d := pow_le_pow_left₀ hTnn hT.le d
            _ ≤ (1 / 100 : ℝ) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hd
        have hpi : Real.pi < 4 := by linarith [Real.pi_lt_d2]
        nlinarith [Real.pi_pos, hvd_nn, hvd, hTd]
      have hcos := cos_ge_one_sub_sq_div_two harg_nn
      have hsq : (2 * Real.pi * (|s| * v ^ d)) ^ 2 ≤ 1 := by nlinarith
      linarith
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
    have hmul := mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hX.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hX.ne', one_mul] at hmul
  · have hT_ge : (1 / 100 : ℝ) ≤ T := le_of_not_gt hT
    have hT_pos : 0 < T := by linarith
    have hc_pos : 0 < c := by
      by_contra h0
      have hc0 : c = 0 := le_antisymm (not_lt.mp h0) hc_nn
      have : T = 0 := by dsimp only [T]; rw [hc0, zero_mul]
      linarith
    have hsubst : ∫ v in (0 : ℝ)..X, Real.cos (2 * Real.pi * (|s| * v ^ d)) =
        c⁻¹ * ∫ w in (0 : ℝ)..T, Real.cos (2 * Real.pi * w ^ d) := by
      have heq : (fun v : ℝ ↦ Real.cos (2 * Real.pi * (|s| * v ^ d))) =
          fun v : ℝ ↦ Real.cos (2 * Real.pi * (c * v) ^ d) := by
        funext v; rw [mul_pow, hc_pow]
      rw [heq]
      have hcomp := intervalIntegral.integral_comp_mul_left
        (f := fun w : ℝ ↦ Real.cos (2 * Real.pi * w ^ d)) (a := (0 : ℝ)) (b := X) hc_pos.ne'
      rw [mul_zero, smul_eq_mul] at hcomp
      exact hcomp
    rw [hsubst, ← mul_assoc, ← mul_inv, show X * c = T by dsimp only [T]; ring]
    have hlb := integral_cos_two_pi_pow_pos_lower_bound hd hT_ge
    calc (1 / 200 : ℝ) / max 1 T
      _ ≤ (1 / 200 : ℝ) / T :=
          div_le_div_of_nonneg_left (by norm_num) hT_pos (le_max_right 1 T)
      _ = T⁻¹ * (1 / 200 : ℝ) := by rw [div_eq_inv_mul]
      _ ≤ T⁻¹ * ∫ w in (0 : ℝ)..T, Real.cos (2 * Real.pi * w ^ d) :=
          mul_le_mul_of_nonneg_left hlb (inv_nonneg.mpr hT_pos.le)

end Papers.arxiv_2608_30078
