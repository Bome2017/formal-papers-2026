module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haibin Ye, Hao Ge, Gong Cheng, "A Note on
   the Point-Clothoid Distance Algorithm", arXiv:2609.10179, https://arxiv.org/abs/2609.10179.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_10179.DivisionInequalities

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Linked Division Inequalities, Zero Initial Curvature, and Evolute Branch Separation

Formalizes the remaining geometric separation theorems for the evolute division points
`e(s_β)` (`β = 0, π/2, π, 3π/2, 2π`) from Section 3.1 of `arXiv:2609.10179`:
- Linked comparison `x₁ ≤ x₄ → y₃ < y₀` for `k₀ > 0` (`divY_three_lt_zero_of_divX_one_le_four`),
  restricting relative division-point configurations to Cases A, B, and C.
- Zero-initial-curvature comparison `x₁ < x₄` when `k₀ = 0` (`divX_one_lt_four_of_k0_eq_zero`),
  confirming limiting Case A.
- Branch separation `evolute_four_above_seg0`: whenever `x₄ < x₁`, the terminal division point
  `e(s_{2π})` lies strictly above the first evolute branch `Γ₁`.

## Main declarations

- `divY_three_lt_zero_of_divX_one_le_four`: `x_e(s_{π/2}) ≤ x_e(s_{2π}) → y_e(s_{3π/2}) < y_e(s_0)`
  for `k₀ > 0`, `k > 0`.
- `divX_one_lt_four_of_k0_eq_zero`: `x_e(s_{π/2}) < x_e(s_{2π})` when `k₀ = 0`, `k > 0`.
- `evolute_four_above_seg0`: `x_e(s_α) = x_e(s_{2π}) → y_e(s_α) < y_e(s_{2π})` for `α ∈ (0, π/2)`.

## Source correspondence

Corresponds to `main.tex` (arXiv:2609.10179), Section 3.1
(`L351-L360` and `L433-L435`).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped Real

namespace Papers.arxiv_2609_10179

private lemma sep_rad_pos {k₀ k t : ℝ} (hk : 0 < k) (ht : 0 < t) : 0 < k₀ ^ 2 + 2 * k * t :=
  add_pos_of_nonneg_of_pos (sq_nonneg k₀) (mul_pos (mul_pos two_pos hk) ht)

private lemma sep_rad_pos_of_pos_left {k₀ k t : ℝ} (hk₀ : 0 < k₀) (hk : 0 < k) (ht : 0 ≤ t) :
    0 < k₀ ^ 2 + 2 * k * t :=
  add_pos_of_pos_of_nonneg (sq_pos_of_pos hk₀) (mul_nonneg (mul_nonneg two_pos.le hk.le) ht)

private lemma integral_sin_eq (a b : ℝ) :
    (∫ u in a..b, Real.sin u) = Real.cos a - Real.cos b := by
  have hd : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun t : ℝ ↦ -Real.cos t) (Real.sin x) x :=
    fun x _ ↦ (Real.hasDerivAt_cos x).neg.congr_deriv (neg_neg _)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Real.continuous_sin.intervalIntegrable a b)
  linarith

/-! ### 1. Linked Comparison (`x₁ ≤ x₄ → y₃ < y₀`) for `k₀ > 0` -/

private lemma divX_four_sub_one_eq_shifted {k₀ k : ℝ} (hk : 0 < k) :
    evolute 0 0 k₀ k (divParam k₀ k 4) 0 - evolute 0 0 k₀ k (divParam k₀ k 1) 0 =
      ∫ t in (0 : ℝ)..(3 * Real.pi / 2),
        evoluteWeight k₀ k (t + Real.pi / 2) * Real.cos t := by
  have hpi := Real.pi_pos
  rw [divParam_def, divParam_def, divAngle_one, divAngle_four,
    evolute_zero_sub_eq_integral hk (by linarith) (sep_rad_pos hk (by positivity))]
  have hsub := intervalIntegral.integral_comp_add_right
    (fun θ ↦ evoluteWeight k₀ k θ * Real.sin θ) (Real.pi / 2)
    (a := 0) (b := 3 * Real.pi / 2)
  rw [zero_add, show 3 * Real.pi / 2 + Real.pi / 2 = 2 * Real.pi by ring] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [Real.sin_add_pi_div_two]

private lemma evoluteWeight_ratio_strict_pos_lobe {k₀ k t : ℝ} (hk₀ : 0 < k₀) (hk : 0 < k)
    (ht_nn : 0 ≤ t) (ht_lt : t < Real.pi / 2) :
    (evoluteWeight k₀ k (Real.pi / 2) / evoluteWeight k₀ k Real.pi) *
        evoluteWeight k₀ k (t + Real.pi / 2) <
      evoluteWeight k₀ k t := by
  have hpi := Real.pi_pos
  have hw_pi : 0 < evoluteWeight k₀ k Real.pi :=
    evoluteWeight_pos hk (sep_rad_pos hk hpi)
  rw [div_mul_eq_mul_div, div_lt_iff₀ hw_pi]
  have h1 : 0 < k₀ ^ 2 + 2 * k * (Real.pi / 2) := sep_rad_pos hk (by positivity)
  have h2 : 0 < k₀ ^ 2 + 2 * k * (t + Real.pi / 2) := sep_rad_pos hk (by linarith)
  have h3 : 0 < k₀ ^ 2 + 2 * k * t := sep_rad_pos_of_pos_left hk₀ hk ht_nn
  have h4 : 0 < k₀ ^ 2 + 2 * k * Real.pi := sep_rad_pos hk (by positivity)
  have hmul_lt : (k₀ ^ 2 + 2 * k * t) * (k₀ ^ 2 + 2 * k * Real.pi) <
      (k₀ ^ 2 + 2 * k * (Real.pi / 2)) * (k₀ ^ 2 + 2 * k * (t + Real.pi / 2)) := by
    have hdiff : (k₀ ^ 2 + 2 * k * (Real.pi / 2)) * (k₀ ^ 2 + 2 * k * (t + Real.pi / 2)) -
        (k₀ ^ 2 + 2 * k * t) * (k₀ ^ 2 + 2 * k * Real.pi) =
        k ^ 2 * Real.pi * (Real.pi - 2 * t) := by ring
    have hpos : 0 < k ^ 2 * Real.pi * (Real.pi - 2 * t) :=
      mul_pos (mul_pos (sq_pos_of_pos hk) hpi) (by linarith)
    linarith
  have hrpow_lt : ((k₀ ^ 2 + 2 * k * (Real.pi / 2)) *
        (k₀ ^ 2 + 2 * k * (t + Real.pi / 2))) ^ (-(3 : ℝ) / 2) <
      ((k₀ ^ 2 + 2 * k * t) * (k₀ ^ 2 + 2 * k * Real.pi)) ^ (-(3 : ℝ) / 2) := by
    rw [show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring,
      Real.rpow_neg (mul_pos h1 h2).le, Real.rpow_neg (mul_pos h3 h4).le,
      inv_lt_inv₀ (Real.rpow_pos_of_pos (mul_pos h1 h2) _)
        (Real.rpow_pos_of_pos (mul_pos h3 h4) _)]
    exact Real.rpow_lt_rpow (mul_pos h3 h4).le hmul_lt (by norm_num)
  have hlhs : evoluteWeight k₀ k (Real.pi / 2) * evoluteWeight k₀ k (t + Real.pi / 2) =
      k ^ 2 * ((k₀ ^ 2 + 2 * k * (Real.pi / 2)) *
        (k₀ ^ 2 + 2 * k * (t + Real.pi / 2))) ^ (-(3 : ℝ) / 2) := by
    rw [evoluteWeight_def, evoluteWeight_def, Real.mul_rpow h1.le h2.le]
    ring
  have hrhs : evoluteWeight k₀ k t * evoluteWeight k₀ k Real.pi =
      k ^ 2 * ((k₀ ^ 2 + 2 * k * t) * (k₀ ^ 2 + 2 * k * Real.pi)) ^ (-(3 : ℝ) / 2) := by
    rw [evoluteWeight_def, evoluteWeight_def, Real.mul_rpow h3.le h4.le]
    ring
  rw [hlhs, hrhs]
  exact mul_lt_mul_of_pos_left hrpow_lt (sq_pos_of_pos hk)

private lemma evoluteWeight_ratio_le_neg_lobe {k₀ k t : ℝ} (hk : 0 < k)
    (ht_ge : Real.pi / 2 ≤ t) :
    evoluteWeight k₀ k t ≤
      (evoluteWeight k₀ k (Real.pi / 2) / evoluteWeight k₀ k Real.pi) *
        evoluteWeight k₀ k (t + Real.pi / 2) := by
  have hpi := Real.pi_pos
  have hw_pi : 0 < evoluteWeight k₀ k Real.pi :=
    evoluteWeight_pos hk (sep_rad_pos hk hpi)
  rw [div_mul_eq_mul_div, le_div_iff₀ hw_pi]
  have h1 : 0 < k₀ ^ 2 + 2 * k * (Real.pi / 2) := sep_rad_pos hk (by positivity)
  have h2 : 0 < k₀ ^ 2 + 2 * k * (t + Real.pi / 2) := sep_rad_pos hk (by linarith)
  have h3 : 0 < k₀ ^ 2 + 2 * k * t := sep_rad_pos hk (by linarith)
  have h4 : 0 < k₀ ^ 2 + 2 * k * Real.pi := sep_rad_pos hk (by positivity)
  have hmul_le : (k₀ ^ 2 + 2 * k * (Real.pi / 2)) * (k₀ ^ 2 + 2 * k * (t + Real.pi / 2)) ≤
      (k₀ ^ 2 + 2 * k * t) * (k₀ ^ 2 + 2 * k * Real.pi) := by
    have hdiff : (k₀ ^ 2 + 2 * k * t) * (k₀ ^ 2 + 2 * k * Real.pi) -
        (k₀ ^ 2 + 2 * k * (Real.pi / 2)) * (k₀ ^ 2 + 2 * k * (t + Real.pi / 2)) =
        k ^ 2 * Real.pi * (2 * t - Real.pi) := by ring
    have hnn : 0 ≤ k ^ 2 * Real.pi * (2 * t - Real.pi) :=
      mul_nonneg (mul_nonneg (sq_nonneg k) hpi.le) (by linarith)
    linarith
  have hrpow_le : ((k₀ ^ 2 + 2 * k * t) * (k₀ ^ 2 + 2 * k * Real.pi)) ^ (-(3 : ℝ) / 2) ≤
      ((k₀ ^ 2 + 2 * k * (Real.pi / 2)) *
        (k₀ ^ 2 + 2 * k * (t + Real.pi / 2))) ^ (-(3 : ℝ) / 2) := by
    rw [show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring,
      Real.rpow_neg (mul_pos h3 h4).le, Real.rpow_neg (mul_pos h1 h2).le,
      inv_le_inv₀ (Real.rpow_pos_of_pos (mul_pos h3 h4) _)
        (Real.rpow_pos_of_pos (mul_pos h1 h2) _)]
    exact Real.rpow_le_rpow (mul_pos h1 h2).le hmul_le (by norm_num)
  have hlhs : evoluteWeight k₀ k t * evoluteWeight k₀ k Real.pi =
      k ^ 2 * ((k₀ ^ 2 + 2 * k * t) * (k₀ ^ 2 + 2 * k * Real.pi)) ^ (-(3 : ℝ) / 2) := by
    rw [evoluteWeight_def, evoluteWeight_def, Real.mul_rpow h3.le h4.le]
    ring
  have hrhs : evoluteWeight k₀ k (Real.pi / 2) * evoluteWeight k₀ k (t + Real.pi / 2) =
      k ^ 2 * ((k₀ ^ 2 + 2 * k * (Real.pi / 2)) *
        (k₀ ^ 2 + 2 * k * (t + Real.pi / 2))) ^ (-(3 : ℝ) / 2) := by
    rw [evoluteWeight_def, evoluteWeight_def, Real.mul_rpow h1.le h2.le]
    ring
  rw [hlhs, hrhs]
  exact mul_le_mul_of_nonneg_left hrpow_le (sq_nonneg k)

/-- Linked division-point comparison (`Section 3.1`): for `k₀ > 0` and `k > 0`,
`x_e(s_{π/2}) ≤ x_e(s_{2π})` implies `y_e(s_{3π/2}) < y_e(s_0)`. -/
theorem divY_three_lt_zero_of_divX_one_le_four {k₀ k : ℝ} (hk₀ : 0 < k₀) (hk : 0 < k)
    (hx : evolute 0 0 k₀ k (divParam k₀ k 1) 0 ≤ evolute 0 0 k₀ k (divParam k₀ k 4) 0) :
    evolute 0 0 k₀ k (divParam k₀ k 3) 1 < evolute 0 0 k₀ k (divParam k₀ k 0) 1 := by
  have hpi := Real.pi_pos
  let lam : ℝ := evoluteWeight k₀ k (Real.pi / 2) / evoluteWeight k₀ k Real.pi
  have hlam_pos : 0 < lam := div_pos
    (evoluteWeight_pos hk (sep_rad_pos hk (by positivity)))
    (evoluteWeight_pos hk (sep_rad_pos hk hpi))
  have hx_int : 0 ≤ ∫ t in (0 : ℝ)..(3 * Real.pi / 2),
      evoluteWeight k₀ k (t + Real.pi / 2) * Real.cos t := by
    linarith [divX_four_sub_one_eq_shifted (k₀ := k₀) hk]
  have hy_eq : evolute 0 0 k₀ k (divParam k₀ k 0) 1 - evolute 0 0 k₀ k (divParam k₀ k 3) 1 =
      ∫ t in (0 : ℝ)..(3 * Real.pi / 2), evoluteWeight k₀ k t * Real.cos t := by
    rw [divParam_def, divParam_def, divAngle_zero, divAngle_three,
      ← neg_sub (evolute 0 0 k₀ k (sAlpha k₀ k (3 * Real.pi / 2)) 1),
      evolute_one_sub_eq_integral hk (by linarith) (sep_rad_pos_of_pos_left hk₀ hk le_rfl),
      neg_neg]
  have hc_y : ContinuousOn (fun t ↦ evoluteWeight k₀ k t * Real.cos t)
      (Set.Icc 0 (3 * Real.pi / 2)) :=
    (continuousOn_evoluteWeight.mono fun t (ht : t ∈ Set.Icc 0 (3 * Real.pi / 2)) ↦
      sep_rad_pos_of_pos_left hk₀ hk ht.1).mul Real.continuous_cos.continuousOn
  have hc_x : ContinuousOn (fun t ↦ lam * (evoluteWeight k₀ k (t + Real.pi / 2) * Real.cos t))
      (Set.Icc 0 (3 * Real.pi / 2)) :=
    continuousOn_const.mul (((continuousOn_evoluteWeight.comp
      (continuousOn_id.add continuousOn_const) fun t (ht : t ∈ Set.Icc 0 (3 * Real.pi / 2)) ↦ by
        simp only [Pi.add_apply, id_eq]
        exact sep_rad_pos hk (by linarith [ht.1])).mono Subset.rfl).mul
      Real.continuous_cos.continuousOn)
  have hi_y : IntervalIntegrable (fun t ↦ evoluteWeight k₀ k t * Real.cos t)
      volume 0 (3 * Real.pi / 2) := by
    exact (hc_y.mono (by rw [Set.uIcc_of_le (by linarith)])).intervalIntegrable
  have hi_x : IntervalIntegrable
      (fun t ↦ lam * (evoluteWeight k₀ k (t + Real.pi / 2) * Real.cos t))
      volume 0 (3 * Real.pi / 2) := by
    exact (hc_x.mono (by rw [Set.uIcc_of_le (by linarith)])).intervalIntegrable
  have hdiff_pos : 0 < ∫ t in (0 : ℝ)..(3 * Real.pi / 2),
      (evoluteWeight k₀ k t * Real.cos t -
        lam * (evoluteWeight k₀ k (t + Real.pi / 2) * Real.cos t)) := by
    refine intervalIntegral.integral_pos (by linarith) (hc_y.sub hc_x) (fun t ht ↦ ?_) ?_
    · rcases lt_or_ge t (Real.pi / 2) with hlt | hge
      · have hcos : 0 ≤ Real.cos t :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1], hlt.le⟩
        have hw := (evoluteWeight_ratio_strict_pos_lobe hk₀ hk ht.1.le hlt).le
        rw [← mul_assoc]
        exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right hw hcos)
      · have hcos : Real.cos t ≤ 0 := by
          have h1 := Real.sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ t - Real.pi / 2 by linarith)
            (show t - Real.pi / 2 ≤ Real.pi by linarith [ht.2])
          rw [Real.sin_sub_pi_div_two] at h1
          linarith
        have hw := evoluteWeight_ratio_le_neg_lobe (k₀ := k₀) hk hge
        rw [← mul_assoc]
        exact sub_nonneg.mpr (mul_le_mul_of_nonpos_right hw hcos)
    · refine ⟨Real.pi / 4, ⟨by linarith, by linarith⟩, ?_⟩
      have hcos : 0 < Real.cos (Real.pi / 4) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
      have hw := evoluteWeight_ratio_strict_pos_lobe (t := Real.pi / 4) hk₀ hk
        (by positivity) (by linarith)
      rw [← mul_assoc]
      exact sub_pos.mpr (mul_lt_mul_of_pos_right hw hcos)
  rw [intervalIntegral.integral_sub hi_y hi_x, intervalIntegral.integral_const_mul] at hdiff_pos
  have hmul_nn : 0 ≤ lam * ∫ t in (0 : ℝ)..(3 * Real.pi / 2),
      evoluteWeight k₀ k (t + Real.pi / 2) * Real.cos t :=
    mul_nonneg hlam_pos.le hx_int
  linarith

/-! ### 2. Zero Initial Curvature (`k₀ = 0`) Comparison: `x₁ < x₄` -/

private lemma hasDerivAt_neg_two_rpow_neg_half {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x : ℝ ↦ -2 * x ^ (-(1 : ℝ) / 2)) (t ^ (-(3 : ℝ) / 2)) t := by
  have h := (Real.hasDerivAt_rpow_const (p := -(1 : ℝ) / 2) (Or.inl ht.ne')).const_mul (-2)
  convert h using 1
  rw [show -(1 : ℝ) / 2 - 1 = -(3 : ℝ) / 2 by ring]
  ring

private lemma hasDerivAt_two_rpow_half {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x : ℝ ↦ 2 * x ^ ((1 : ℝ) / 2)) (t ^ (-(1 : ℝ) / 2)) t := by
  have h := (Real.hasDerivAt_rpow_const (p := (1 : ℝ) / 2) (Or.inl ht.ne')).const_mul 2
  convert h using 1
  rw [show (1 : ℝ) / 2 - 1 = -(1 : ℝ) / 2 by ring]
  ring

private lemma hasDerivAt_two_thirds_rpow_three_halves {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x : ℝ ↦ (2 / 3 : ℝ) * x ^ ((3 : ℝ) / 2)) (t ^ ((1 : ℝ) / 2)) t := by
  have h := (Real.hasDerivAt_rpow_const (p := (3 : ℝ) / 2) (Or.inl ht.ne')).const_mul (2 / 3 : ℝ)
  convert h using 1
  rw [show (3 : ℝ) / 2 - 1 = (1 : ℝ) / 2 by ring]
  ring

private lemma rpow_continuousOn_of_pos (a b p : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    ContinuousOn (fun t : ℝ ↦ t ^ p) (Set.uIcc a b) := by
  rw [Set.uIcc_of_le hab]
  exact continuousOn_id.rpow continuousOn_const fun _ ht ↦ Or.inl (ha.trans_le ht.1).ne'

/-- When `k₀ = 0` and `k > 0`, `x_e(s_{π/2}) < x_e(s_{2π})` (confirming limiting Case A). -/
theorem divX_one_lt_four_of_k0_eq_zero {k : ℝ} (hk : 0 < k) :
    evolute 0 0 0 k (divParam 0 k 1) 0 < evolute 0 0 0 k (divParam 0 k 4) 0 := by
  have hpi := Real.pi_pos
  have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_hi : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have hsqrt2_lo : (141 / 100 : ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsqrt2_hi : √2 < (142 / 100 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hc_pos : 0 < k * (2 * k) ^ (-(3 : ℝ) / 2) := by positivity
  rw [divParam_def, divParam_def, divAngle_one, divAngle_four, ← sub_pos,
    evolute_zero_sub_eq_integral hk (by linarith) (sep_rad_pos hk (by positivity))]
  have hi1 : IntervalIntegrable (fun t ↦ t ^ (-(3 : ℝ) / 2) * Real.sin t)
      volume (Real.pi / 2) Real.pi :=
    ((rpow_continuousOn_of_pos (Real.pi / 2) Real.pi _ (by positivity) (by linarith)).mul
      Real.continuous_sin.continuousOn).intervalIntegrable
  have hi23 : IntervalIntegrable (fun t ↦ t ^ (-(3 : ℝ) / 2) * Real.sin t)
      volume Real.pi (2 * Real.pi) :=
    ((rpow_continuousOn_of_pos Real.pi (2 * Real.pi) _ hpi (by linarith)).mul
      Real.continuous_sin.continuousOn).intervalIntegrable
  have hi2 : IntervalIntegrable (fun t ↦ t ^ (-(3 : ℝ) / 2) * Real.sin t)
      volume Real.pi (3 * Real.pi / 2) :=
    ((rpow_continuousOn_of_pos Real.pi (3 * Real.pi / 2) _ hpi (by linarith)).mul
      Real.continuous_sin.continuousOn).intervalIntegrable
  have hi3 : IntervalIntegrable (fun t ↦ t ^ (-(3 : ℝ) / 2) * Real.sin t)
      volume (3 * Real.pi / 2) (2 * Real.pi) :=
    ((rpow_continuousOn_of_pos (3 * Real.pi / 2) (2 * Real.pi) _ (by positivity) (by linarith)).mul
      Real.continuous_sin.continuousOn).intervalIntegrable
  let A : ℝ := 1 - Real.pi ^ 2 / 8
  let B : ℝ := Real.pi / 2
  let C : ℝ := -(1 / 2 : ℝ)
  let G : ℝ → ℝ := fun t ↦
    A * (-2 * t ^ (-(1 : ℝ) / 2)) + B * (2 * t ^ ((1 : ℝ) / 2)) +
      C * ((2 / 3 : ℝ) * t ^ ((3 : ℝ) / 2))
  have hG_deriv : ∀ t ∈ Set.uIcc (Real.pi / 2) Real.pi,
      HasDerivAt G (A * t ^ (-(3 : ℝ) / 2) + B * t ^ (-(1 : ℝ) / 2) +
        C * t ^ ((1 : ℝ) / 2)) t := fun t ht ↦ by
    rw [Set.uIcc_of_le (by linarith)] at ht
    have ht_pos : 0 < t := by linarith [ht.1]
    exact (((hasDerivAt_neg_two_rpow_neg_half ht_pos).const_mul A).add
      ((hasDerivAt_two_rpow_half ht_pos).const_mul B)).add
      ((hasDerivAt_two_thirds_rpow_three_halves ht_pos).const_mul C)
  have hG_cont : ContinuousOn
      (fun t ↦ A * t ^ (-(3 : ℝ) / 2) + B * t ^ (-(1 : ℝ) / 2) + C * t ^ ((1 : ℝ) / 2))
      (Set.uIcc (Real.pi / 2) Real.pi) :=
    ((continuousOn_const.mul
      (rpow_continuousOn_of_pos (Real.pi / 2) Real.pi _ (by positivity) (by linarith))).add
      (continuousOn_const.mul
        (rpow_continuousOn_of_pos (Real.pi / 2) Real.pi _ (by positivity) (by linarith)))).add
      (continuousOn_const.mul
        (rpow_continuousOn_of_pos (Real.pi / 2) Real.pi _ (by positivity) (by linarith)))
  have hleft_ge : G Real.pi - G (Real.pi / 2) ≤
      ∫ t in (Real.pi / 2)..Real.pi, t ^ (-(3 : ℝ) / 2) * Real.sin t := by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv hG_cont.intervalIntegrable]
    refine intervalIntegral.integral_mono_on (by linarith) hG_cont.intervalIntegrable hi1
      fun t ht ↦ ?_
    have ht_pos : 0 < t := by linarith [ht.1]
    have hsin_ge : 1 - (t - Real.pi / 2) ^ 2 / 2 ≤ Real.sin t := by
      have hcos := Real.one_sub_sq_div_two_le_cos (x := t - Real.pi / 2)
      rw [Real.cos_sub_pi_div_two] at hcos; exact hcos
    have hquad_eq : A * t ^ (-(3 : ℝ) / 2) + B * t ^ (-(1 : ℝ) / 2) + C * t ^ ((1 : ℝ) / 2) =
        t ^ (-(3 : ℝ) / 2) * (1 - (t - Real.pi / 2) ^ 2 / 2) := by
      have ht1 : t ^ (-(1 : ℝ) / 2) = t ^ (-(3 : ℝ) / 2) * t := by
        rw [← Real.rpow_add_one ht_pos.ne']; ring_nf
      have ht2 : t ^ ((1 : ℝ) / 2) = t ^ (-(3 : ℝ) / 2) * t ^ 2 := by
        have h := Real.rpow_add ht_pos (-(3 : ℝ) / 2) 2
        rw [show -(3 : ℝ) / 2 + 2 = (1 : ℝ) / 2 by ring, Real.rpow_two] at h
        exact h
      rw [ht1, ht2]
      dsimp only [A, B, C]; ring
    rw [hquad_eq]
    exact mul_le_mul_of_nonneg_left hsin_ge (Real.rpow_nonneg ht_pos.le _)
  let p : ℝ := Real.pi ^ (-(1 : ℝ) / 2)
  have hp_pos : 0 < p := Real.rpow_pos_of_pos hpi _
  have hG_diff : G Real.pi - G (Real.pi / 2) =
      p * (2 * (√2 - 1) + Real.pi ^ 2 * (11 - 8 * √2) / 12) := by
    have hpi_neg : Real.pi ^ (-(1 : ℝ) / 2) = p := rfl
    have hpi_half : Real.pi ^ ((1 : ℝ) / 2) = Real.pi * p := by
      have h := Real.rpow_add hpi (-(1 : ℝ) / 2) 1
      rw [show -(1 : ℝ) / 2 + 1 = (1 : ℝ) / 2 by ring, Real.rpow_one] at h
      rw [h]; dsimp only [p]; ring
    have hpi_three_halves : Real.pi ^ ((3 : ℝ) / 2) = Real.pi ^ 2 * p := by
      have h := Real.rpow_add hpi (-(1 : ℝ) / 2) 2
      rw [show -(1 : ℝ) / 2 + 2 = (3 : ℝ) / 2 by ring, Real.rpow_two] at h
      rw [h]; dsimp only [p]; ring
    have hhalf_neg : (Real.pi / 2) ^ (-(1 : ℝ) / 2) = √2 * p := by
      rw [div_eq_mul_inv, Real.mul_rpow hpi.le (by positivity),
        show (2 : ℝ)⁻¹ ^ (-(1 : ℝ) / 2) = 2 ^ ((1 : ℝ) / 2) by
          rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.inv_rpow (by positivity),
            Real.rpow_neg (by positivity), inv_inv],
        ← Real.sqrt_eq_rpow]
      dsimp only [p]; ring
    have hhalf_pos : (Real.pi / 2) ^ ((1 : ℝ) / 2) = (Real.pi / 2) * (√2 * p) := by
      have h := Real.rpow_add (half_pos hpi) (-(1 : ℝ) / 2) 1
      rw [show -(1 : ℝ) / 2 + 1 = (1 : ℝ) / 2 by ring, Real.rpow_one] at h
      rw [h, hhalf_neg]; ring
    have hhalf_three : (Real.pi / 2) ^ ((3 : ℝ) / 2) = (Real.pi / 2) ^ 2 * (√2 * p) := by
      have h := Real.rpow_add (half_pos hpi) (-(1 : ℝ) / 2) 2
      rw [show -(1 : ℝ) / 2 + 2 = (3 : ℝ) / 2 by ring, Real.rpow_two] at h
      rw [h, hhalf_neg]; ring
    dsimp only [G, A, B, C]
    rw [hpi_neg, hpi_half, hpi_three_halves, hhalf_neg, hhalf_pos, hhalf_three]
    ring
  have hpi_neg_three_halves : Real.pi ^ (-(3 : ℝ) / 2) = p / Real.pi := by
    have h := Real.rpow_add hpi (-(1 : ℝ) / 2) (-1)
    rw [show -(1 : ℝ) / 2 + -1 = -(3 : ℝ) / 2 by ring, Real.rpow_neg_one] at h
    rw [h, ← div_eq_mul_inv]
  have hmid_ge : -(p / Real.pi) ≤
      ∫ t in Real.pi..(3 * Real.pi / 2), t ^ (-(3 : ℝ) / 2) * Real.sin t := by
    have hmono := intervalIntegral.integral_mono_on (by linarith)
      ((Real.continuous_sin.const_mul (p / Real.pi)).intervalIntegrable Real.pi (3 * Real.pi / 2))
      hi2 fun t ht ↦ by
        have hsin : Real.sin t ≤ 0 := by
          have h1 := Real.sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ t - Real.pi by linarith [ht.1])
            (show t - Real.pi ≤ Real.pi by linarith [ht.2])
          rw [Real.sin_sub_pi] at h1; linarith
        have hw : t ^ (-(3 : ℝ) / 2) ≤ p / Real.pi := by
          rw [← hpi_neg_three_halves, show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring,
            Real.rpow_neg (by linarith [ht.1]), Real.rpow_neg hpi.le,
            inv_le_inv₀ (Real.rpow_pos_of_pos (by linarith [ht.1]) _) (Real.rpow_pos_of_pos hpi _)]
          exact Real.rpow_le_rpow hpi.le ht.1 (by norm_num)
        exact mul_le_mul_of_nonpos_right hw hsin
    have hcos32 : Real.cos (3 * Real.pi / 2) = 0 := by
      rw [show 3 * Real.pi / 2 = Real.pi + Real.pi / 2 by ring,
        Real.cos_add_pi_div_two, Real.sin_pi, neg_zero]
    rw [intervalIntegral.integral_const_mul, integral_sin_eq, Real.cos_pi, hcos32] at hmono
    linarith
  have hright_ge : -(55 / 100 : ℝ) * (p / Real.pi) ≤
      ∫ t in (3 * Real.pi / 2)..(2 * Real.pi), t ^ (-(3 : ℝ) / 2) * Real.sin t := by
    have hmono := intervalIntegral.integral_mono_on (by linarith)
      ((Real.continuous_sin.const_mul ((55 / 100 : ℝ) * (p / Real.pi))).intervalIntegrable
        (3 * Real.pi / 2) (2 * Real.pi))
      hi3 fun t ht ↦ by
        have hsin : Real.sin t ≤ 0 := by
          have h1 := Real.sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ t - Real.pi by linarith [ht.1])
            (show t - Real.pi ≤ Real.pi by linarith [ht.2])
          rw [Real.sin_sub_pi] at h1; linarith
        have hw : t ^ (-(3 : ℝ) / 2) ≤ (55 / 100 : ℝ) * (p / Real.pi) := by
          have hle1 : t ^ (-(3 : ℝ) / 2) ≤ (3 * Real.pi / 2) ^ (-(3 : ℝ) / 2) := by
            rw [show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring,
              Real.rpow_neg (by linarith [ht.1]), Real.rpow_neg (by positivity),
              inv_le_inv₀ (Real.rpow_pos_of_pos (by linarith [ht.1]) _)
                (Real.rpow_pos_of_pos (by positivity) _)]
            exact Real.rpow_le_rpow (by positivity) ht.1 (by norm_num)
          have hle2 : (3 * Real.pi / 2) ^ (-(3 : ℝ) / 2) =
              ((2 / 3 : ℝ) ^ ((3 : ℝ) / 2)) * (p / Real.pi) := by
            rw [← hpi_neg_three_halves,
              show 3 * Real.pi / 2 = (3 / 2 : ℝ) * Real.pi by ring,
              Real.mul_rpow (by positivity) hpi.le]
            congr 1
            rw [show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring, Real.rpow_neg (by positivity),
              ← Real.inv_rpow (by positivity), inv_div]
          have hle3 : (2 / 3 : ℝ) ^ ((3 : ℝ) / 2) < 55 / 100 := by
            rw [show (3 : ℝ) / 2 = ((3 : ℕ) : ℝ) * (1 / 2 : ℝ) by norm_num,
              Real.rpow_mul (by positivity), Real.rpow_natCast, ← Real.sqrt_eq_rpow]
            rw [Real.sqrt_lt' (by norm_num)]; norm_num
          nlinarith [div_pos hp_pos hpi]
        exact mul_le_mul_of_nonpos_right hw hsin
    have hcos32 : Real.cos (3 * Real.pi / 2) = 0 := by
      rw [show 3 * Real.pi / 2 = Real.pi + Real.pi / 2 by ring,
        Real.cos_add_pi_div_two, Real.sin_pi, neg_zero]
    rw [intervalIntegral.integral_const_mul, integral_sin_eq, Real.cos_two_pi, hcos32] at hmono
    linarith
  have htot : 0 < ∫ t in (Real.pi / 2)..(2 * Real.pi), t ^ (-(3 : ℝ) / 2) * Real.sin t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi23,
      ← intervalIntegral.integral_add_adjacent_intervals hi2 hi3]
    have hlb : (51 / 100 : ℝ) * p < G Real.pi - G (Real.pi / 2) := by
      rw [hG_diff]
      have hnum : (51 / 100 : ℝ) < 2 * (√2 - 1) + Real.pi ^ 2 * (11 - 8 * √2) / 12 := by
        nlinarith [sq_nonneg Real.pi]
      nlinarith
    have hub : (155 / 100 : ℝ) * (p / Real.pi) < (50 / 100 : ℝ) * p := by
      rw [mul_div_assoc', div_lt_iff₀ hpi]; nlinarith
    linarith
  have heq_int : (∫ t in (Real.pi / 2)..(2 * Real.pi), evoluteWeight 0 k t * Real.sin t) =
      (k * (2 * k) ^ (-(3 : ℝ) / 2)) *
        ∫ t in (Real.pi / 2)..(2 * Real.pi), t ^ (-(3 : ℝ) / 2) * Real.sin t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le (by linarith)] at ht
    rw [evoluteWeight_def, zero_pow two_ne_zero, zero_add,
      Real.mul_rpow (by positivity) (by linarith [ht.1])]
    ring
  rw [heq_int]
  exact mul_pos hc_pos htot

/-! ### 3. Geometric Separation: `e(s_{2π})` Lies Strictly Above `Γ₁` -/

/-- Whenever `0 ≤ k₀`, `0 < k`, and `α ∈ (0, π/2)` satisfies `x_e(s_α) = x_e(s_{2π})`, we have
`y_e(s_α) < y_e(s_{2π})`, i.e. `e(s_{2π})` lies strictly above the first evolute branch `Γ₁`. -/
theorem evolute_four_above_seg0 {k₀ k α : ℝ} (hk : 0 < k)
    (hα_pos : 0 < α) (hα_lt : α < Real.pi / 2)
    (hx_eq : evolute 0 0 k₀ k (sAlpha k₀ k α) 0 = evolute 0 0 k₀ k (divParam k₀ k 4) 0) :
    evolute 0 0 k₀ k (sAlpha k₀ k α) 1 < evolute 0 0 k₀ k (divParam k₀ k 4) 1 := by
  have hpi := Real.pi_pos
  rw [divParam_def, divAngle_four] at hx_eq ⊢
  have hint_x : (∫ t in α..(2 * Real.pi), evoluteWeight k₀ k t * Real.sin t) = 0 := by
    rw [← evolute_zero_sub_eq_integral hk (by linarith) (sep_rad_pos hk hα_pos), hx_eq, sub_self]
  rw [← sub_pos, evolute_one_sub_eq_integral hk (by linarith) (sep_rad_pos hk hα_pos), neg_pos]
  let φ : ℝ := α / 2
  have hφ_pos : 0 < φ := half_pos hα_pos
  have hφ_lt : φ < Real.pi / 4 := by dsimp only [φ]; linarith
  have hsinφ_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ_pos (by linarith)
  have hrot_id : (∫ t in α..(2 * Real.pi), evoluteWeight k₀ k t * Real.sin (t - φ)) =
      -(Real.sin φ * ∫ t in α..(2 * Real.pi), evoluteWeight k₀ k t * Real.cos t) := by
    have hi_sin : IntervalIntegrable (fun t ↦ evoluteWeight k₀ k t * Real.sin t)
        volume α (2 * Real.pi) :=
      ((continuousOn_evoluteWeight.mono fun t ht ↦ by
        rw [Set.uIcc_of_le (by linarith)] at ht; exact sep_rad_pos hk (by linarith [ht.1])).mul
        Real.continuous_sin.continuousOn).intervalIntegrable
    have hi_cos : IntervalIntegrable (fun t ↦ evoluteWeight k₀ k t * Real.cos t)
        volume α (2 * Real.pi) :=
      ((continuousOn_evoluteWeight.mono fun t ht ↦ by
        rw [Set.uIcc_of_le (by linarith)] at ht; exact sep_rad_pos hk (by linarith [ht.1])).mul
        Real.continuous_cos.continuousOn).intervalIntegrable
    have hcongr : (∫ t in α..(2 * Real.pi), evoluteWeight k₀ k t * Real.sin (t - φ)) =
        ∫ t in α..(2 * Real.pi),
          (Real.cos φ * (evoluteWeight k₀ k t * Real.sin t) -
            Real.sin φ * (evoluteWeight k₀ k t * Real.cos t)) := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [Real.sin_sub]; ring
    rw [hcongr, intervalIntegral.integral_sub (hi_sin.const_mul _) (hi_cos.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hint_x]
    ring
  have hi_l : IntervalIntegrable (fun t ↦ evoluteWeight k₀ k t * Real.sin (t - φ))
      volume α (Real.pi + φ) :=
    ((continuousOn_evoluteWeight.mono fun t ht ↦ by
      rw [Set.uIcc_of_le (by linarith)] at ht; exact sep_rad_pos hk (by linarith [ht.1])).mul
      (Real.continuous_sin.comp
        (continuous_id.sub continuous_const)).continuousOn).intervalIntegrable
  have hi_r : IntervalIntegrable (fun t ↦ evoluteWeight k₀ k t * Real.sin (t - φ))
      volume (Real.pi + φ) (2 * Real.pi) :=
    ((continuousOn_evoluteWeight.mono fun t ht ↦ by
      rw [Set.uIcc_of_le (by linarith)] at ht; exact sep_rad_pos hk (by linarith [ht.1])).mul
      (Real.continuous_sin.comp
        (continuous_id.sub continuous_const)).continuousOn).intervalIntegrable
  have hi_ref : IntervalIntegrable
      (fun t ↦ evoluteWeight k₀ k (2 * Real.pi + α - t) * Real.sin (t - φ))
      volume α (Real.pi + φ) :=
    (((continuousOn_evoluteWeight.comp (continuous_const.sub continuous_id).continuousOn
      fun t ht ↦ by
        rw [Set.uIcc_of_le (by linarith)] at ht
        simp only [Pi.sub_apply, id_eq]
        exact sep_rad_pos hk (by linarith [ht.2])).mono Subset.rfl).mul
      (Real.continuous_sin.comp
        (continuous_id.sub continuous_const)).continuousOn).intervalIntegrable
  have hcomp : (∫ t in (Real.pi + φ)..(2 * Real.pi), evoluteWeight k₀ k t * Real.sin (t - φ)) =
      -(∫ t in α..(Real.pi + φ),
        evoluteWeight k₀ k (2 * Real.pi + α - t) * Real.sin (t - φ)) := by
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun t ↦ evoluteWeight k₀ k t * Real.sin (t - φ)) (2 * Real.pi + α)
      (a := α) (b := Real.pi + φ)
    rw [show 2 * Real.pi + α - α = 2 * Real.pi by ring,
      show 2 * Real.pi + α - (Real.pi + φ) = Real.pi + φ by dsimp only [φ]; ring] at hsub
    rw [← hsub, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hsin : Real.sin (2 * Real.pi + α - t - φ) = -Real.sin (t - φ) := by
      rw [show 2 * Real.pi + α - t - φ = (-(t - φ)) + 2 * Real.pi by dsimp only [φ]; ring,
        Real.sin_add_two_pi, Real.sin_neg]
    simp [hsin]
  have hrot_pos : 0 < ∫ t in α..(2 * Real.pi), evoluteWeight k₀ k t * Real.sin (t - φ) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hi_l hi_r, hcomp, ← sub_eq_add_neg,
      ← intervalIntegral.integral_sub hi_l hi_ref]
    refine intervalIntegral.integral_pos (by linarith) ?_ (fun t ht ↦ ?_) ?_
    · refine (((continuousOn_evoluteWeight.mono fun t ht ↦
        sep_rad_pos hk (by linarith [ht.1])).mul
        (Real.continuous_sin.comp (continuous_id.sub continuous_const)).continuousOn).sub
        (((continuousOn_evoluteWeight.comp (continuous_const.sub continuous_id).continuousOn
          fun t ht ↦ by
            simp only [Pi.sub_apply, id_eq]
            have hpos : 0 < 2 * Real.pi + α - t := by linarith [ht.2]
            exact sep_rad_pos hk hpos).mono Subset.rfl).mul
          (Real.continuous_sin.comp (continuous_id.sub continuous_const)).continuousOn))
    · have hsin : 0 ≤ Real.sin (t - φ) := by
        have hlo : 0 ≤ t - φ := by dsimp only [φ]; linarith [ht.1]
        exact Real.sin_nonneg_of_nonneg_of_le_pi hlo (by linarith [ht.2])
      have hw : evoluteWeight k₀ k (2 * Real.pi + α - t) ≤ evoluteWeight k₀ k t := by
        rcases eq_or_lt_of_le ht.2 with rfl | hlt
        · rw [show 2 * Real.pi + α - (Real.pi + φ) = Real.pi + φ by dsimp only [φ]; ring]
        · have hpos1 : 0 < 2 * Real.pi + α - t := by dsimp only [φ] at hlt; linarith
          have hlt1 : t < 2 * Real.pi + α - t := by dsimp only [φ] at hlt; linarith
          exact (strictAntiOn_evoluteWeight hk (sep_rad_pos hk (by linarith [ht.1]))
            (sep_rad_pos hk hpos1) hlt1).le
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right hw hsin)
    · refine ⟨Real.pi / 2 + φ, ⟨by linarith, by linarith⟩, ?_⟩
      have hpos1 : 0 < Real.pi / 2 + φ := by dsimp only [φ]; linarith
      have hpos2 : 0 < 2 * Real.pi + α - (Real.pi / 2 + φ) := by dsimp only [φ]; linarith
      have hlt1 : Real.pi / 2 + φ < 2 * Real.pi + α - (Real.pi / 2 + φ) := by
        dsimp only [φ]; linarith
      have hw := strictAntiOn_evoluteWeight (k₀ := k₀) hk
        (sep_rad_pos (k₀ := k₀) hk hpos1) (sep_rad_pos (k₀ := k₀) hk hpos2) hlt1
      have hsin : Real.sin (Real.pi / 2 + φ - φ) = 1 := by
        rw [add_sub_cancel_right, Real.sin_pi_div_two]
      rw [hsin, mul_one, mul_one]
      exact sub_pos.mpr hw
  rw [hrot_id] at hrot_pos
  by_contra! hnonneg
  have hmul := mul_nonneg hsinφ_pos.le hnonneg
  linarith

end Papers.arxiv_2609_10179
