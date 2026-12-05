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

public import Papers.arxiv_2609_10179.EvoluteIntegrals

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Evolute Division-Point Coordinate Inequalities

Formalizes the ten unconditional relative coordinate comparisons between the evolute division
points `e(s_β)` (`β = 0, π/2, π, 3π/2, 2π`) from Section 3.1 of `arXiv:2609.10179`:
- Horizontal ordering: `x₁ < x₂`, `x₄ < x₃`, `x₃ < x₂`, and `x₁ < x₃`.
- Vertical ordering: `y₁ < y₂ < y₃`, `y₂ < y₄ < y₃`, `y₁ < y₄`, and `y₂ < y₀` (for `k₀ > 0`).

## Main declarations

- **Horizontal ordering**: `divX_one_lt_two`, `divX_four_lt_three`, `divX_three_lt_two`,
  `divX_one_lt_three`.
- **Vertical ordering**: `divY_one_lt_two`, `divY_two_lt_three`, `divY_four_lt_three`,
  `divY_two_lt_four`, `divY_one_lt_four`, `divY_two_lt_zero`.

## Source correspondence

Corresponds to `main.tex` (arXiv:2609.10179), Section 3.1
(`L344-L351`).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped Real

namespace Papers.arxiv_2609_10179

private lemma div_rad_pos {k₀ k t : ℝ} (hk : 0 < k) (ht : 0 < t) : 0 < k₀ ^ 2 + 2 * k * t :=
  add_pos_of_nonneg_of_pos (sq_nonneg k₀) (mul_pos (mul_pos two_pos hk) ht)

private lemma div_rad_pos_of_pos_left {k₀ k t : ℝ} (hk₀ : 0 < k₀) (hk : 0 < k) (ht : 0 ≤ t) :
    0 < k₀ ^ 2 + 2 * k * t :=
  add_pos_of_pos_of_nonneg (sq_pos_of_pos hk₀) (mul_nonneg (mul_nonneg two_pos.le hk.le) ht)

private lemma cos_nonneg_of_bounds {x : ℝ} (h1 : -(Real.pi / 2) ≤ x) (h2 : x ≤ Real.pi / 2) :
    0 ≤ Real.cos x :=
  Real.cos_nonneg_of_mem_Icc ⟨h1, h2⟩

/-! ### Unconditional Coordinate Comparisons Between Division Points -/

/-- `x_e(s_{π/2}) < x_e(s_π)` for all `k₀ ≥ 0`, `k > 0`. -/
theorem divX_one_lt_two {k₀ k : ℝ} (hk : 0 < k) :
    evolute 0 0 k₀ k (divParam k₀ k 1) 0 < evolute 0 0 k₀ k (divParam k₀ k 2) 0 := by
  have hpi := Real.pi_pos
  rw [divParam_def, divParam_def, divAngle_one, divAngle_two, ← sub_pos,
    evolute_zero_sub_eq_integral hk (by linarith) (div_rad_pos hk (by positivity))]
  refine intervalIntegral.integral_pos (by linarith) ?_ (fun t ht ↦ ?_) ?_
  · exact (continuousOn_evoluteWeight.mono fun _ ht ↦
      div_rad_pos hk (by linarith [ht.1])).mul Real.continuous_sin.continuousOn
  · exact mul_nonneg (evoluteWeight_pos hk (div_rad_pos hk (by linarith [ht.1]))).le
      (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) ht.2)
  · refine ⟨3 * Real.pi / 4, ⟨by linarith, by linarith⟩, mul_pos
      (evoluteWeight_pos hk (div_rad_pos hk (by positivity)))
      (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))⟩

/-- `x_e(s_{2π}) < x_e(s_{3π/2})` for all `k₀ ≥ 0`, `k > 0`. -/
theorem divX_four_lt_three {k₀ k : ℝ} (hk : 0 < k) :
    evolute 0 0 k₀ k (divParam k₀ k 4) 0 < evolute 0 0 k₀ k (divParam k₀ k 3) 0 := by
  have hpi := Real.pi_pos
  rw [divParam_def, divParam_def, divAngle_three, divAngle_four, ← sub_neg,
    evolute_zero_sub_eq_integral hk (by linarith) (div_rad_pos hk (by positivity)),
    ← neg_pos, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_pos (by linarith) ?_ (fun t ht ↦ ?_) ?_
  · exact ((continuousOn_evoluteWeight.mono fun _ ht ↦
      div_rad_pos hk (by linarith [ht.1])).mul Real.continuous_sin.continuousOn).neg
  · have hsin : Real.sin t ≤ 0 := by
      have h1 := Real.sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ t - Real.pi by linarith [ht.1])
        (show t - Real.pi ≤ Real.pi by linarith [ht.2])
      rw [Real.sin_sub_pi] at h1; linarith
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
      (evoluteWeight_pos hk (div_rad_pos hk (by linarith [ht.1]))).le hsin)
  · refine ⟨7 * Real.pi / 4, ⟨by linarith, by linarith⟩, ?_⟩
    have hsin : Real.sin (7 * Real.pi / 4) < 0 := by
      have h1 := Real.sin_pos_of_pos_of_lt_pi (show 0 < 3 * Real.pi / 4 by linarith)
        (show 3 * Real.pi / 4 < Real.pi by linarith)
      rw [show 7 * Real.pi / 4 = 3 * Real.pi / 4 + Real.pi by ring, Real.sin_add_pi] at *
      linarith
    exact neg_pos.mpr (mul_neg_of_pos_of_neg
      (evoluteWeight_pos hk (div_rad_pos hk (by positivity))) hsin)

/-- `x_e(s_{3π/2}) < x_e(s_π)` for all `k₀ ≥ 0`, `k > 0`. -/
theorem divX_three_lt_two {k₀ k : ℝ} (hk : 0 < k) :
    evolute 0 0 k₀ k (divParam k₀ k 3) 0 < evolute 0 0 k₀ k (divParam k₀ k 2) 0 := by
  have hpi := Real.pi_pos
  rw [divParam_def, divParam_def, divAngle_two, divAngle_three, ← sub_neg,
    evolute_zero_sub_eq_integral hk (by linarith) (div_rad_pos hk (by positivity)),
    ← neg_pos, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_pos (by linarith) ?_ (fun t ht ↦ ?_) ?_
  · exact ((continuousOn_evoluteWeight.mono fun _ ht ↦
      div_rad_pos hk (by linarith [ht.1])).mul Real.continuous_sin.continuousOn).neg
  · have hsin : Real.sin t ≤ 0 := by
      have h1 := Real.sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ t - Real.pi by linarith [ht.1])
        (show t - Real.pi ≤ Real.pi by linarith [ht.2])
      rw [Real.sin_sub_pi] at h1; linarith
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
      (evoluteWeight_pos hk (div_rad_pos hk (by linarith [ht.1]))).le hsin)
  · refine ⟨5 * Real.pi / 4, ⟨by linarith, by linarith⟩, ?_⟩
    have hsin : Real.sin (5 * Real.pi / 4) < 0 := by
      have h1 := Real.sin_pos_of_pos_of_lt_pi (show 0 < Real.pi / 4 by linarith)
        (show Real.pi / 4 < Real.pi by linarith)
      rw [show 5 * Real.pi / 4 = Real.pi / 4 + Real.pi by ring, Real.sin_add_pi] at *
      linarith
    exact neg_pos.mpr (mul_neg_of_pos_of_neg
      (evoluteWeight_pos hk (div_rad_pos hk (by positivity))) hsin)

/-- `x_e(s_{π/2}) < x_e(s_{3π/2})` for all `k₀ ≥ 0`, `k > 0`. -/
theorem divX_one_lt_three {k₀ k : ℝ} (hk : 0 < k) :
    evolute 0 0 k₀ k (divParam k₀ k 1) 0 < evolute 0 0 k₀ k (divParam k₀ k 3) 0 := by
  have hpi := Real.pi_pos
  rw [divParam_def, divParam_def, divAngle_one, divAngle_three, ← sub_pos,
    evolute_zero_sub_eq_integral hk (by linarith) (div_rad_pos hk (by positivity))]
  have hi1 : IntervalIntegrable (fun t ↦ evoluteWeight k₀ k t * Real.sin t)
      volume (Real.pi / 2) Real.pi :=
    ((continuousOn_evoluteWeight.mono fun _ ht ↦ by
      rw [Set.uIcc_of_le (by linarith)] at ht; exact div_rad_pos hk (by linarith [ht.1])).mul
      Real.continuous_sin.continuousOn).intervalIntegrable
  have hi2 : IntervalIntegrable (fun t ↦ evoluteWeight k₀ k t * Real.sin t)
      volume Real.pi (3 * Real.pi / 2) :=
    ((continuousOn_evoluteWeight.mono fun _ ht ↦ by
      rw [Set.uIcc_of_le (by linarith)] at ht; exact div_rad_pos hk (by linarith [ht.1])).mul
      Real.continuous_sin.continuousOn).intervalIntegrable
  have hi_ref : IntervalIntegrable (fun t ↦ evoluteWeight k₀ k (2 * Real.pi - t) * Real.sin t)
      volume (Real.pi / 2) Real.pi :=
    (((continuousOn_evoluteWeight.comp (continuous_const.sub continuous_id).continuousOn
      fun _ ht ↦ by
        rw [Set.uIcc_of_le (by linarith)] at ht
        dsimp; exact div_rad_pos hk (by linarith [ht.2])).mono Subset.rfl).mul
      Real.continuous_sin.continuousOn).intervalIntegrable
  have hcomp : (∫ t in Real.pi..(3 * Real.pi / 2), evoluteWeight k₀ k t * Real.sin t) =
      -(∫ t in (Real.pi / 2)..Real.pi, evoluteWeight k₀ k (2 * Real.pi - t) * Real.sin t) := by
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun t ↦ evoluteWeight k₀ k t * Real.sin t) (2 * Real.pi)
      (a := Real.pi / 2) (b := Real.pi)
    rw [show 2 * Real.pi - Real.pi / 2 = 3 * Real.pi / 2 by ring,
      show 2 * Real.pi - Real.pi = Real.pi by ring] at hsub
    rw [← hsub, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp [Real.sin_two_pi_sub]
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, hcomp, ← sub_eq_add_neg,
    ← intervalIntegral.integral_sub hi1 hi_ref]
  refine intervalIntegral.integral_pos (by linarith) ?_ (fun t ht ↦ ?_) ?_
  · refine (((continuousOn_evoluteWeight.mono fun _ ht ↦
      div_rad_pos hk (by linarith [ht.1])).mul Real.continuous_sin.continuousOn).sub
      (((continuousOn_evoluteWeight.comp (continuous_const.sub continuous_id).continuousOn
        fun _ ht ↦ div_rad_pos hk (by simp only [Pi.sub_apply, id_eq]; linarith [ht.2])).mono
        Subset.rfl).mul Real.continuous_sin.continuousOn))
  · have hsin : 0 ≤ Real.sin t :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) ht.2
    have hw : evoluteWeight k₀ k (2 * Real.pi - t) ≤ evoluteWeight k₀ k t := by
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · rw [show 2 * Real.pi - Real.pi = Real.pi by ring]
      · exact (strictAntiOn_evoluteWeight hk (div_rad_pos hk (by linarith [ht.1]))
          (div_rad_pos hk (by linarith [ht.2])) (by linarith)).le
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right hw hsin)
  · refine ⟨3 * Real.pi / 4, ⟨by linarith, by linarith⟩, ?_⟩
    have hw := strictAntiOn_evoluteWeight hk
      (div_rad_pos (k₀ := k₀) hk (show 0 < 3 * Real.pi / 4 by positivity))
      (div_rad_pos (k₀ := k₀) hk (show 0 < 2 * Real.pi - 3 * Real.pi / 4 by linarith)) (by linarith)
    have hsin := Real.sin_pos_of_pos_of_lt_pi (show 0 < 3 * Real.pi / 4 by linarith)
      (show 3 * Real.pi / 4 < Real.pi by linarith)
    exact sub_pos.mpr (mul_lt_mul_of_pos_right hw hsin)

/-- `y_e(s_{π/2}) < y_e(s_π)` for all `k₀ ≥ 0`, `k > 0`. -/
theorem divY_one_lt_two {k₀ k : ℝ} (hk : 0 < k) :
    evolute 0 0 k₀ k (divParam k₀ k 1) 1 < evolute 0 0 k₀ k (divParam k₀ k 2) 1 := by
  have hpi := Real.pi_pos
  rw [divParam_def, divParam_def, divAngle_one, divAngle_two, ← sub_pos,
    evolute_one_sub_eq_integral hk (by linarith) (div_rad_pos hk (by positivity)),
    ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_pos (by linarith) ?_ (fun t ht ↦ ?_) ?_
  · exact ((continuousOn_evoluteWeight.mono fun _ ht ↦
      div_rad_pos hk (by linarith [ht.1])).mul Real.continuous_cos.continuousOn).neg
  · have hcos : Real.cos t ≤ 0 := by
      have h1 := cos_nonneg_of_bounds (show -(Real.pi / 2) ≤ Real.pi - t by linarith [ht.2])
        (show Real.pi - t ≤ Real.pi / 2 by linarith [ht.1])
      rw [Real.cos_pi_sub] at h1; linarith
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
      (evoluteWeight_pos hk (div_rad_pos hk (by linarith [ht.1]))).le hcos)
  · refine ⟨3 * Real.pi / 4, ⟨by linarith, by linarith⟩, ?_⟩
    have hcos : Real.cos (3 * Real.pi / 4) < 0 := by
      have h1 := Real.cos_pos_of_mem_Ioo (show Real.pi / 4 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)
        from ⟨by linarith, by linarith⟩)
      rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub] at *
      linarith
    exact neg_pos.mpr (mul_neg_of_pos_of_neg
      (evoluteWeight_pos hk (div_rad_pos hk (by positivity))) hcos)

/-- `y_e(s_π) < y_e(s_{3π/2})` for all `k₀ ≥ 0`, `k > 0`. -/
theorem divY_two_lt_three {k₀ k : ℝ} (hk : 0 < k) :
    evolute 0 0 k₀ k (divParam k₀ k 2) 1 < evolute 0 0 k₀ k (divParam k₀ k 3) 1 := by
  have hpi := Real.pi_pos
  rw [divParam_def, divParam_def, divAngle_two, divAngle_three, ← sub_pos,
    evolute_one_sub_eq_integral hk (by linarith) (div_rad_pos hk (by positivity)),
    ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_pos (by linarith) ?_ (fun t ht ↦ ?_) ?_
  · exact ((continuousOn_evoluteWeight.mono fun _ ht ↦
      div_rad_pos hk (by linarith [ht.1])).mul Real.continuous_cos.continuousOn).neg
  · have hcos : Real.cos t ≤ 0 := by
      have h1 := cos_nonneg_of_bounds (show -(Real.pi / 2) ≤ t - Real.pi by linarith [ht.1])
        (show t - Real.pi ≤ Real.pi / 2 by linarith [ht.2])
      rw [Real.cos_sub_pi] at h1; linarith
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
      (evoluteWeight_pos hk (div_rad_pos hk (by linarith [ht.1]))).le hcos)
  · refine ⟨5 * Real.pi / 4, ⟨by linarith, by linarith⟩, ?_⟩
    have hcos : Real.cos (5 * Real.pi / 4) < 0 := by
      have h1 := Real.cos_pos_of_mem_Ioo (show Real.pi / 4 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)
        from ⟨by linarith, by linarith⟩)
      rw [show 5 * Real.pi / 4 = Real.pi / 4 + Real.pi by ring, Real.cos_add_pi] at *
      linarith
    exact neg_pos.mpr (mul_neg_of_pos_of_neg
      (evoluteWeight_pos hk (div_rad_pos hk (by positivity))) hcos)

/-- `y_e(s_{2π}) < y_e(s_{3π/2})` for all `k₀ ≥ 0`, `k > 0`. -/
theorem divY_four_lt_three {k₀ k : ℝ} (hk : 0 < k) :
    evolute 0 0 k₀ k (divParam k₀ k 4) 1 < evolute 0 0 k₀ k (divParam k₀ k 3) 1 := by
  have hpi := Real.pi_pos
  rw [divParam_def, divParam_def, divAngle_three, divAngle_four, ← sub_neg,
    evolute_one_sub_eq_integral hk (by linarith) (div_rad_pos hk (by positivity)),
    neg_lt_zero]
  refine intervalIntegral.integral_pos (by linarith) ?_ (fun t ht ↦ ?_) ?_
  · exact (continuousOn_evoluteWeight.mono fun _ ht ↦
      div_rad_pos hk (by linarith [ht.1])).mul Real.continuous_cos.continuousOn
  · have hcos : 0 ≤ Real.cos t := by
      have h1 := cos_nonneg_of_bounds (show -(Real.pi / 2) ≤ 2 * Real.pi - t by linarith [ht.2])
        (show 2 * Real.pi - t ≤ Real.pi / 2 by linarith [ht.1])
      simpa [Real.cos_two_pi_sub] using h1
    exact mul_nonneg (evoluteWeight_pos hk (div_rad_pos hk (by linarith [ht.1]))).le hcos
  · refine ⟨7 * Real.pi / 4, ⟨by linarith, by linarith⟩, mul_pos
      (evoluteWeight_pos hk (div_rad_pos hk (by positivity))) ?_⟩
    have h1 := Real.cos_pos_of_mem_Ioo (show Real.pi / 4 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)
      from ⟨by linarith, by linarith⟩)
    rw [show 7 * Real.pi / 4 = 2 * Real.pi - Real.pi / 4 by ring, Real.cos_two_pi_sub]
    exact h1

/-- `y_e(s_π) < y_e(s_{2π})` for all `k₀ ≥ 0`, `k > 0`. -/
theorem divY_two_lt_four {k₀ k : ℝ} (hk : 0 < k) :
    evolute 0 0 k₀ k (divParam k₀ k 2) 1 < evolute 0 0 k₀ k (divParam k₀ k 4) 1 := by
  have hpi := Real.pi_pos
  rw [divParam_def, divParam_def, divAngle_two, divAngle_four, ← sub_pos,
    evolute_one_sub_eq_integral hk (by linarith) (div_rad_pos hk (by positivity)),
    ← intervalIntegral.integral_neg]
  have hi1 : IntervalIntegrable (fun t ↦ -(evoluteWeight k₀ k t * Real.cos t))
      volume Real.pi (3 * Real.pi / 2) :=
    (((continuousOn_evoluteWeight.mono fun _ ht ↦ by
      rw [Set.uIcc_of_le (by linarith)] at ht; exact div_rad_pos hk (by linarith [ht.1])).mul
      Real.continuous_cos.continuousOn).neg).intervalIntegrable
  have hi2 : IntervalIntegrable (fun t ↦ -(evoluteWeight k₀ k t * Real.cos t))
      volume (3 * Real.pi / 2) (2 * Real.pi) :=
    (((continuousOn_evoluteWeight.mono fun _ ht ↦ by
      rw [Set.uIcc_of_le (by linarith)] at ht; exact div_rad_pos hk (by linarith [ht.1])).mul
      Real.continuous_cos.continuousOn).neg).intervalIntegrable
  have hi_ref : IntervalIntegrable
      (fun t ↦ -(evoluteWeight k₀ k (3 * Real.pi - t) * Real.cos t))
      volume Real.pi (3 * Real.pi / 2) :=
    ((((continuousOn_evoluteWeight.comp (continuous_const.sub continuous_id).continuousOn
      fun _ ht ↦ by
        rw [Set.uIcc_of_le (by linarith)] at ht
        dsimp; exact div_rad_pos hk (by linarith [ht.2])).mono Subset.rfl).mul
      Real.continuous_cos.continuousOn).neg).intervalIntegrable
  have hcomp : (∫ t in (3 * Real.pi / 2)..(2 * Real.pi), -(evoluteWeight k₀ k t * Real.cos t)) =
      -(∫ t in Real.pi..(3 * Real.pi / 2),
        -(evoluteWeight k₀ k (3 * Real.pi - t) * Real.cos t)) := by
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun t ↦ -(evoluteWeight k₀ k t * Real.cos t)) (3 * Real.pi)
      (a := Real.pi) (b := 3 * Real.pi / 2)
    rw [show 3 * Real.pi - Real.pi = 2 * Real.pi by ring,
      show 3 * Real.pi - 3 * Real.pi / 2 = 3 * Real.pi / 2 by ring] at hsub
    rw [← hsub, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hcos : Real.cos (3 * Real.pi - t) = -Real.cos t := by
      rw [show 3 * Real.pi - t = (Real.pi - t) + 2 * Real.pi by ring, Real.cos_add_two_pi,
        Real.cos_pi_sub]
    simp [hcos]
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, hcomp, ← sub_eq_add_neg,
    ← intervalIntegral.integral_sub hi1 hi_ref]
  refine intervalIntegral.integral_pos (by linarith) ?_ (fun t ht ↦ ?_) ?_
  · refine ((((continuousOn_evoluteWeight.mono fun _ ht ↦
      div_rad_pos hk (by linarith [ht.1])).mul Real.continuous_cos.continuousOn).neg).sub
      ((((continuousOn_evoluteWeight.comp (continuous_const.sub continuous_id).continuousOn
        fun _ ht ↦ div_rad_pos hk (by simp only [Pi.sub_apply, id_eq]; linarith [ht.2])).mono
        Subset.rfl).mul Real.continuous_cos.continuousOn).neg))
  · have hcos : Real.cos t ≤ 0 := by
      have h1 := cos_nonneg_of_bounds (show -(Real.pi / 2) ≤ t - Real.pi by linarith [ht.1])
        (show t - Real.pi ≤ Real.pi / 2 by linarith [ht.2])
      rw [Real.cos_sub_pi] at h1; linarith
    have hw : evoluteWeight k₀ k (3 * Real.pi - t) ≤ evoluteWeight k₀ k t := by
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · rw [show 3 * Real.pi - 3 * Real.pi / 2 = 3 * Real.pi / 2 by ring]
      · exact (strictAntiOn_evoluteWeight hk (div_rad_pos hk (by linarith [ht.1]))
          (div_rad_pos hk (by linarith [ht.2])) (by linarith)).le
    have hmul : evoluteWeight k₀ k (3 * Real.pi - t) * (-Real.cos t) ≤
        evoluteWeight k₀ k t * (-Real.cos t) :=
      mul_le_mul_of_nonneg_right hw (by linarith)
    linarith
  · refine ⟨5 * Real.pi / 4, ⟨by linarith, by linarith⟩, ?_⟩
    have hcos : Real.cos (5 * Real.pi / 4) < 0 := by
      have h1 := Real.cos_pos_of_mem_Ioo (show Real.pi / 4 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)
        from ⟨by linarith, by linarith⟩)
      rw [show 5 * Real.pi / 4 = Real.pi / 4 + Real.pi by ring, Real.cos_add_pi] at *
      linarith
    have hw := strictAntiOn_evoluteWeight hk
      (div_rad_pos (k₀ := k₀) hk (show 0 < 5 * Real.pi / 4 by positivity))
      (div_rad_pos (k₀ := k₀) hk (show 0 < 3 * Real.pi - 5 * Real.pi / 4 by linarith)) (by linarith)
    have hmul : evoluteWeight k₀ k (3 * Real.pi - 5 * Real.pi / 4) * (-Real.cos (5 * Real.pi / 4)) <
        evoluteWeight k₀ k (5 * Real.pi / 4) * (-Real.cos (5 * Real.pi / 4)) :=
      mul_lt_mul_of_pos_right hw (by linarith)
    linarith

/-- `y_e(s_{π/2}) < y_e(s_{2π})` for all `k₀ ≥ 0`, `k > 0`. -/
theorem divY_one_lt_four {k₀ k : ℝ} (hk : 0 < k) :
    evolute 0 0 k₀ k (divParam k₀ k 1) 1 < evolute 0 0 k₀ k (divParam k₀ k 4) 1 :=
  (divY_one_lt_two hk).trans (divY_two_lt_four hk)

/-- `y_e(s_π) < y_e(0)` for all `k₀ > 0`, `k > 0`. -/
theorem divY_two_lt_zero {k₀ k : ℝ} (hk₀ : 0 < k₀) (hk : 0 < k) :
    evolute 0 0 k₀ k (divParam k₀ k 2) 1 < evolute 0 0 k₀ k (divParam k₀ k 0) 1 := by
  have hpi := Real.pi_pos
  rw [divParam_def, divParam_def, divAngle_zero, divAngle_two, ← sub_pos,
    ← neg_sub (evolute 0 0 k₀ k (sAlpha k₀ k Real.pi) 1),
    evolute_one_sub_eq_integral hk (by linarith) (div_rad_pos_of_pos_left hk₀ hk le_rfl),
    neg_neg]
  have hi1 : IntervalIntegrable (fun t ↦ evoluteWeight k₀ k t * Real.cos t)
      volume 0 (Real.pi / 2) :=
    ((continuousOn_evoluteWeight.mono fun _ ht ↦ by
      rw [Set.uIcc_of_le (by linarith)] at ht
      exact div_rad_pos_of_pos_left hk₀ hk ht.1).mul
      Real.continuous_cos.continuousOn).intervalIntegrable
  have hi2 : IntervalIntegrable (fun t ↦ evoluteWeight k₀ k t * Real.cos t)
      volume (Real.pi / 2) Real.pi :=
    ((continuousOn_evoluteWeight.mono fun _ ht ↦ by
      rw [Set.uIcc_of_le (by linarith)] at ht; exact div_rad_pos hk (by linarith [ht.1])).mul
      Real.continuous_cos.continuousOn).intervalIntegrable
  have hi_ref : IntervalIntegrable (fun t ↦ evoluteWeight k₀ k (Real.pi - t) * Real.cos t)
      volume 0 (Real.pi / 2) :=
    (((continuousOn_evoluteWeight.comp (continuous_const.sub continuous_id).continuousOn
      fun _ ht ↦ by
        rw [Set.uIcc_of_le (by linarith)] at ht
        dsimp; exact div_rad_pos hk (by linarith [ht.2])).mono Subset.rfl).mul
      Real.continuous_cos.continuousOn).intervalIntegrable
  have hcomp : (∫ t in (Real.pi / 2)..Real.pi, evoluteWeight k₀ k t * Real.cos t) =
      -(∫ t in (0 : ℝ)..(Real.pi / 2), evoluteWeight k₀ k (Real.pi - t) * Real.cos t) := by
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun t ↦ evoluteWeight k₀ k t * Real.cos t) Real.pi (a := 0) (b := Real.pi / 2)
    rw [sub_zero, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at hsub
    rw [← hsub, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp [Real.cos_pi_sub]
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, hcomp, ← sub_eq_add_neg,
    ← intervalIntegral.integral_sub hi1 hi_ref]
  refine intervalIntegral.integral_pos (by linarith) ?_ (fun t ht ↦ ?_) ?_
  · refine (((continuousOn_evoluteWeight.mono fun _ (ht : _ ∈ Set.Icc 0 (Real.pi / 2)) ↦
      div_rad_pos_of_pos_left hk₀ hk ht.1).mul Real.continuous_cos.continuousOn).sub
      (((continuousOn_evoluteWeight.comp (continuous_const.sub continuous_id).continuousOn
        fun _ (ht : _ ∈ Set.Icc 0 (Real.pi / 2)) ↦
          div_rad_pos hk (by simp only [Pi.sub_apply, id_eq]; linarith [ht.2])).mono Subset.rfl).mul
        Real.continuous_cos.continuousOn))
  · have hcos : 0 ≤ Real.cos t := cos_nonneg_of_bounds (by linarith [ht.1]) ht.2
    have hw : evoluteWeight k₀ k (Real.pi - t) ≤ evoluteWeight k₀ k t := by
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · rw [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring]
      · exact (strictAntiOn_evoluteWeight hk (div_rad_pos_of_pos_left hk₀ hk ht.1.le)
          (div_rad_pos hk (by linarith [ht.2])) (by linarith)).le
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right hw hcos)
  · refine ⟨Real.pi / 4, ⟨by linarith, by linarith⟩, ?_⟩
    have hw := strictAntiOn_evoluteWeight hk
      (div_rad_pos (k₀ := k₀) hk (show 0 < Real.pi / 4 by positivity))
      (div_rad_pos (k₀ := k₀) hk (show 0 < Real.pi - Real.pi / 4 by linarith)) (by linarith)
    have hcos := Real.cos_pos_of_mem_Ioo (show Real.pi / 4 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)
      from ⟨by linarith, by linarith⟩)
    exact sub_pos.mpr (mul_lt_mul_of_pos_right hw hcos)

end Papers.arxiv_2609_10179
