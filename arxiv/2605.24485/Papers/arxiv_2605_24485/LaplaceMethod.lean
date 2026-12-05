/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qin Li, Sixu Li, Eitan Tadmor, Emmanuel
   Trélat, "Optimal drift optimizer for non-convex optimization", arXiv:2605.24485,
   https://arxiv.org/abs/2605.24485v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_24485.BarycenterOSL
public import Papers.arxiv_2605_24485.GaussianMoments
public import Papers.arxiv_2605_24485.LowTempConcentration
public import Papers.arxiv_2605_24485.ThreeForms

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.Convex.Combination
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Calculus.Taylor.Basic
import TauCeti.Analysis.PDE.HeatKernel.Bounds

/-!
# Uniform Multidimensional Laplace Expansion

Uniform parameter-dependent multidimensional Laplace expansion `uniform_laplace_weighted` for
even polynomial weights and `C^2` parameter-dependent amplitudes under `NondegenerateAssumptions`,
supporting Section 3.3 (`Proposition \ref{laplace_prop}`, `Corollary \ref{laplace_covariance}`) of
Qin Li, Sixu Li, Eitan Tadmor, and Emmanuel Trélat, *Optimal drift optimizer for non-convex
optimization* (`arXiv:2605.24485`).

## Main declarations

Inside `namespace Papers.arxiv_2605_24485`:

* `uniform_laplace_weighted`: uniform asymptotic expansion of
  `∫ W(α_λ^{1/2}(y - x^*)) g(p, y) exp(-α_λ f(y)) dy` on compact parameter sets `K`.

## Source correspondence

Read against `LLTT_optimal_optimizer.tex` (`arXiv:2605.24485`):
* Multidimensional Laplace method with parameter-dependent amplitudes (`lines 1117–1131`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_24485

open Filter InnerProductSpace Laplacian MeasureTheory Metric Real Set Topology
open scoped Convolution ENNReal InnerProductSpace Matrix NNReal ProbabilityTheory
open scoped RealInnerProductSpace

/-! ### 2. Uniform Taylor Bounds and Multidimensional Laplace Expansion (Private Helpers) -/

section LaplaceHelpers

variable {d : ℕ}

private lemma segment_mem_ball {xStar h : EuclideanSpace ℝ (Fin d)} {ρ : ℝ} (hh : ‖h‖ < ρ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : xStar + t • h ∈ Metric.ball xStar ρ := by
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg ht.1]
  exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg h)).trans_lt (by rwa [one_mul])

/-- Second-order Taylor remainder bound for a `C^2` function `φ` on `Metric.ball xStar ρ`. -/
private lemma taylor_order_two_ball {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {xStar h : EuclideanSpace ℝ (Fin d)} {ρ M₂ : ℝ}
    (hφ : ContDiffOn ℝ 2 φ (Metric.ball xStar ρ))
    (hM₂ : ∀ y ∈ Metric.ball xStar ρ, ‖fderiv ℝ (fderiv ℝ φ) y‖ ≤ M₂) (hh : ‖h‖ < ρ) :
    |φ (xStar + h) - φ xStar - fderiv ℝ φ xStar h| ≤ (M₂ / 2) * ‖h‖ ^ 2 := by
  have htay := map_add_eq_sum_add_integral_iteratedFDeriv (f := φ) (x := xStar) (y := h) (n := 1)
    fun t ht ↦ hφ.contDiffAt (isOpen_ball.mem_nhds (segment_mem_ball hh ht))
  rw [Finset.sum_range_succ, Finset.sum_range_one, Nat.factorial_zero, Nat.factorial_one,
    Nat.cast_one, inv_one, one_smul, one_smul, iteratedFDeriv_zero_apply,
    iteratedFDeriv_one_apply, smul_eq_mul, one_mul] at htay
  have hrem_eq : φ (xStar + h) - φ xStar - fderiv ℝ φ xStar h =
      ∫ t in (0 : ℝ)..1, (1 - t) * iteratedFDeriv ℝ 2 φ (xStar + t • h) (fun _ ↦ h) := by
    rw [htay]; simp [smul_eq_mul, pow_one]; ring
  have hcont_b : ContinuousOn (fun t : ℝ ↦ (1 - t) * (M₂ * ‖h‖ ^ 2)) (uIcc 0 1) :=
    ((continuous_const.sub continuous_id).mul continuous_const).continuousOn
  have hle : ∀ t ∈ Ioc (0 : ℝ) 1,
      ‖(1 - t) * iteratedFDeriv ℝ 2 φ (xStar + t • h) (fun _ ↦ h)‖ ≤ (1 - t) * (M₂ * ‖h‖ ^ 2) :=
    fun t ht ↦ by
    have ht01 : 0 ≤ 1 - t := by linarith [ht.2]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ht01]
    refine mul_le_mul_of_nonneg_left ?_ ht01
    have hD2 : ‖iteratedFDeriv ℝ 2 φ (xStar + t • h)‖ ≤ M₂ := by
      have h1 := hM₂ _ (segment_mem_ball hh ⟨ht.1.le, ht.2⟩)
      rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := fderiv ℝ (fderiv ℝ φ)) (x := xStar + t • h),
        norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_fderiv] at h1
      exact h1
    calc |iteratedFDeriv ℝ 2 φ (xStar + t • h) (fun _ ↦ h)|
        = ‖iteratedFDeriv ℝ 2 φ (xStar + t • h) (fun _ ↦ h)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖iteratedFDeriv ℝ 2 φ (xStar + t • h)‖ * ∏ _ : Fin 2, ‖h‖ :=
          ContinuousMultilinearMap.le_opNorm _ _
      _ ≤ M₂ * ‖h‖ ^ 2 := by simpa only [Finset.prod_const, Finset.card_fin] using
          mul_le_mul_of_nonneg_right hD2 (by positivity)
  have hint_norm := intervalIntegral.norm_integral_le_of_norm_le (zero_le_one : (0 : ℝ) ≤ 1)
    (Eventually.of_forall fun t ht ↦ hle t (Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ ht))
    (hcont_b.intervalIntegrable (μ := volume))
  have h_eval : ∫ t in (0 : ℝ)..1, (1 - t) * (M₂ * ‖h‖ ^ 2) = (M₂ / 2) * ‖h‖ ^ 2 := by
    rw [intervalIntegral.integral_mul_const,
      intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x) 1,
      sub_zero, sub_self, integral_id]
    norm_num; ring
  rw [hrem_eq]; exact (Real.norm_eq_abs _ ▸ hint_norm).trans_eq h_eval

/-- Fourth-order Taylor remainder bound for a `C^4` function `f` on `Metric.ball xStar ρ`. -/
private lemma taylor_order_four_ball {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {xStar h : EuclideanSpace ℝ (Fin d)} {ρ M₄ : ℝ}
    (hf : ContDiffOn ℝ 4 f (Metric.ball xStar ρ))
    (hM₄ : ∀ y ∈ Metric.ball xStar ρ, ‖iteratedFDeriv ℝ 4 f y‖ ≤ M₄)
    (hh : ‖h‖ < ρ) :
    |f (xStar + h) - f xStar - fderiv ℝ f xStar h -
      (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 f xStar (fun _ ↦ h) -
      (1 / 6 : ℝ) * iteratedFDeriv ℝ 3 f xStar (fun _ ↦ h)| ≤ (M₄ / 24) * ‖h‖ ^ 4 := by
  have htay := map_add_eq_sum_add_integral_iteratedFDeriv (f := f) (x := xStar) (y := h) (n := 3)
    fun t ht ↦ hf.contDiffAt (isOpen_ball.mem_nhds (segment_mem_ball hh ht))
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one] at htay
  have hfact2 : ((2 : ℕ).factorial : ℝ)⁻¹ = 1 / 2 := by norm_num
  have hfact3 : ((3 : ℕ).factorial : ℝ)⁻¹ = 1 / 6 := by norm_num
  rw [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, hfact2, hfact3,
    iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply] at htay
  have hrem_eq : f (xStar + h) - f xStar - fderiv ℝ f xStar h -
      (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 f xStar (fun _ ↦ h) -
      (1 / 6 : ℝ) * iteratedFDeriv ℝ 3 f xStar (fun _ ↦ h) =
      (1 / 6 : ℝ) * ∫ t in (0 : ℝ)..1,
        (1 - t) ^ 3 * iteratedFDeriv ℝ 4 f (xStar + t • h) (fun _ ↦ h) := by
    rw [htay]; simp only [smul_eq_mul, one_mul]; ring
  have hcont_b : ContinuousOn (fun t : ℝ ↦ (1 - t) ^ 3 * (M₄ * ‖h‖ ^ 4)) (uIcc 0 1) :=
    (((continuous_const.sub continuous_id).pow 3).mul continuous_const).continuousOn
  have hle : ∀ t ∈ Ioc (0 : ℝ) 1,
      ‖(1 - t) ^ 3 * iteratedFDeriv ℝ 4 f (xStar + t • h) (fun _ ↦ h)‖ ≤
        (1 - t) ^ 3 * (M₄ * ‖h‖ ^ 4) := fun t ht ↦ by
    have ht01 : 0 ≤ (1 - t) ^ 3 := pow_nonneg (by linarith [ht.2]) 3
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ht01]
    refine mul_le_mul_of_nonneg_left ?_ ht01
    calc |iteratedFDeriv ℝ 4 f (xStar + t • h) (fun _ ↦ h)|
        = ‖iteratedFDeriv ℝ 4 f (xStar + t • h) (fun _ ↦ h)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖iteratedFDeriv ℝ 4 f (xStar + t • h)‖ * ∏ _ : Fin 4, ‖h‖ :=
          ContinuousMultilinearMap.le_opNorm _ _
      _ ≤ M₄ * ‖h‖ ^ 4 := by simpa only [Finset.prod_const, Finset.card_fin] using
          mul_le_mul_of_nonneg_right (hM₄ _ (segment_mem_ball hh ⟨ht.1.le, ht.2⟩)) (by positivity)
  have hint_norm := intervalIntegral.norm_integral_le_of_norm_le (zero_le_one : (0 : ℝ) ≤ 1)
    (Eventually.of_forall fun t ht ↦ hle t (Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ ht))
    (hcont_b.intervalIntegrable (μ := volume))
  have h_eval : ∫ t in (0 : ℝ)..1, (1 - t) ^ 3 * (M₄ * ‖h‖ ^ 4) = (M₄ / 4) * ‖h‖ ^ 4 := by
    rw [intervalIntegral.integral_mul_const,
      intervalIntegral.integral_comp_sub_left (fun s : ℝ ↦ s ^ 3) 1, sub_zero, sub_self,
      integral_pow]
    norm_num; ring
  rw [hrem_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)]
  calc (1 / 6 : ℝ) * |∫ t in (0 : ℝ)..1,
          (1 - t) ^ 3 * iteratedFDeriv ℝ 4 f (xStar + t • h) (fun _ ↦ h)|
      ≤ (1 / 6 : ℝ) * ((M₄ / 4) * ‖h‖ ^ 4) := by
        gcongr; exact (Real.norm_eq_abs _ ▸ hint_norm).trans_eq h_eval
    _ = (M₄ / 24) * ‖h‖ ^ 4 := by ring

/-- Second-order exponential remainder bound: `|exp (-w) - (1 - w)| ≤ (w^2 / 2) * exp |w|`. -/
private lemma abs_exp_neg_sub_one_sub_le (w : ℝ) :
    |Real.exp (-w) - (1 - w)| ≤ (w ^ 2 / 2) * Real.exp |w| := by
  have hcd : ∀ t ∈ uIcc (0 : ℝ) (-w), ContDiffAt ℝ 2 Real.exp t :=
    fun _ _ ↦ (Real.contDiff_exp (n := 2)).contDiffAt
  have hM : ∀ t ∈ uIoo (0 : ℝ) (-w), |iteratedDeriv 2 Real.exp t| ≤ Real.exp |w| := fun t ht ↦ by
    have h2 : iteratedDeriv 2 Real.exp t = Real.exp t := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, Real.deriv_exp, Real.deriv_exp]
    have hsub := abs_sub_left_of_mem_uIcc (uIoo_subset_uIcc_self ht)
    rw [sub_zero, sub_zero, abs_neg] at hsub
    rw [h2, abs_of_pos (Real.exp_pos t)]
    exact Real.exp_le_exp.2 ((le_abs_self t).trans hsub)
  have hrem := TauCeti.abs_sub_taylorWithinEval_le (n := 1) hcd hM
  rw [show (1 : ℕ) = 0 + 1 from rfl, taylorWithinEval_succ, taylor_within_zero_eval] at hrem
  simp only [Nat.reduceAdd, iteratedDerivWithin_univ, iteratedDeriv_one, Real.deriv_exp,
    Real.exp_zero, Nat.factorial_zero, Nat.cast_one, sub_zero, smul_eq_mul, mul_one, pow_one,
    zero_add] at hrem
  have hfact2 : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num
  rw [hfact2] at hrem
  have hlin : |Real.exp (-w) - (1 - w)| = |Real.exp (-w) - (1 + ((0 : ℕ) + 1 : ℝ)⁻¹ * -w)| := by
    simp; ring_nf
  rw [hlin]
  calc |Real.exp (-w) - (1 + ((0 : ℕ) + 1 : ℝ)⁻¹ * -w)|
      ≤ Real.exp |w| * |-w| ^ 2 / 2 := hrem
    _ = (w ^ 2 / 2) * Real.exp |w| := by rw [abs_neg, sq_abs]; ring

/-- Rescaled translation-dilation change of variables on `EuclideanSpace ℝ (Fin d)`. -/
private lemma integral_rescaled_shift {α : ℝ} (hα : 0 < α)
    (xStar : EuclideanSpace ℝ (Fin d)) (Φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ y : EuclideanSpace ℝ (Fin d), Φ y =
      α ^ (-(d : ℝ) / 2) * ∫ z : EuclideanSpace ℝ (Fin d), Φ (xStar + α ^ (-(1 / 2 : ℝ)) • z) := by
  set r : ℝ := α ^ (-(1 / 2 : ℝ))
  have hr : 0 < r := Real.rpow_pos_of_pos hα _
  have hsmul := Measure.integral_comp_smul_of_nonneg (μ := volume) (fun w ↦ Φ (xStar + w)) r
    (hR := hr.le)
  rw [finrank_euclideanSpace_fin, smul_eq_mul] at hsmul
  have hinv : ∫ x : EuclideanSpace ℝ (Fin d), Φ (xStar + x) =
      r ^ d * ∫ z : EuclideanSpace ℝ (Fin d), Φ (xStar + r • z) := by
    rw [hsmul, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero d hr.ne'), one_mul]
  rw [← integral_add_left_eq_self Φ xStar, hinv]
  congr 1; dsimp only [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul hα.le]; congr 1; ring

/-- Local Taylor expansion and coercive quadratic lower bound for `f` around `xStar`. -/
private lemma exists_local_taylor_bounds_f {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} (hf : NondegenerateAssumptions f xStar) :
    ∃ ρ > 0, ∃ c_H > 0, ∃ M₃ ≥ 0, ∃ M₄ ≥ 0,
      (∀ v : EuclideanSpace ℝ (Fin d),
        c_H * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ (hessianMatrix f xStar *ᵥ v.ofLp)) ∧
      (∀ v : EuclideanSpace ℝ (Fin d),
        |iteratedFDeriv ℝ 3 f xStar (fun _ ↦ v)| ≤ M₃ * ‖v‖ ^ 3) ∧
      (∀ h : EuclideanSpace ℝ (Fin d), ‖h‖ < ρ →
        |f (xStar + h) - f xStar - (1 / 2 : ℝ) * (h.ofLp ⬝ᵥ (hessianMatrix f xStar *ᵥ h.ofLp)) -
          (1 / 6 : ℝ) * iteratedFDeriv ℝ 3 f xStar (fun _ ↦ h)| ≤ (M₄ / 24) * ‖h‖ ^ 4) ∧
      (∀ h : EuclideanSpace ℝ (Fin d), ‖h‖ < ρ →
        ((M₃ / 6 + M₄ / 24)) * ‖h‖ ≤ c_H / 4 ∧
        (1 / 4 : ℝ) * (h.ofLp ⬝ᵥ (hessianMatrix f xStar *ᵥ h.ofLp)) ≤ f (xStar + h) - f xStar) := by
  obtain ⟨c_H, hc_H, hquad_low⟩ := exists_posDef_quadForm_lower_bound hf.posDef_hessian
  obtain ⟨u₁, hu₁, hf_cd_u⟩ := hf.contDiffAt.contDiffOn le_rfl (fun h ↦ by simp at h)
  obtain ⟨ρ₁, hρ₁, hball_u⟩ := Metric.mem_nhds_iff.1 hu₁
  have hf_cd : ContDiffOn ℝ 4 f (Metric.ball xStar ρ₁) := hf_cd_u.mono hball_u
  set ρ₂ : ℝ := ρ₁ / 2
  have hρ₂ : 0 < ρ₂ := half_pos hρ₁
  have hcont4 : ContinuousOn (fun y ↦ ‖iteratedFDeriv ℝ 4 f y‖) (Metric.closedBall xStar ρ₂) :=
    ((ContinuousOn.continuousOn_iteratedFDeriv hf_cd isOpen_ball le_rfl).mono
      (Metric.closedBall_subset_ball (half_lt_self hρ₁))).norm
  obtain ⟨B₄, hB₄⟩ := (isCompact_closedBall xStar ρ₂).exists_bound_of_continuousOn hcont4
  set M₄ : ℝ := max B₄ 0
  set D3 := iteratedFDeriv ℝ 3 f xStar
  set M₃ : ℝ := ‖D3‖
  set ρ : ℝ := min ρ₂ (min 1 (c_H / (4 * ((M₃ / 6 + M₄ / 24) + 1))))
  have hρ : 0 < ρ := by positivity
  have hf0 : fderiv ℝ f xStar = 0 :=
    IsLocalMin.fderiv_eq_zero (Filter.Eventually.of_forall hf.uniqueMin.isMin)
  have hD3_bd : ∀ v : EuclideanSpace ℝ (Fin d), |D3 (fun _ ↦ v)| ≤ M₃ * ‖v‖ ^ 3 := fun v ↦ by
    calc |D3 (fun _ ↦ v)| = ‖D3 (fun _ ↦ v)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖D3‖ * ∏ _ : Fin 3, ‖v‖ := D3.le_opNorm _
      _ = M₃ * ‖v‖ ^ 3 := by simp [M₃]
  have ht4_bd : ∀ h : EuclideanSpace ℝ (Fin d), ‖h‖ < ρ →
      |f (xStar + h) - f xStar - (1 / 2 : ℝ) * (h.ofLp ⬝ᵥ (hessianMatrix f xStar *ᵥ h.ofLp)) -
        (1 / 6 : ℝ) * D3 (fun _ ↦ h)| ≤ (M₄ / 24) * ‖h‖ ^ 4 := fun h hh ↦ by
    have ht4 := taylor_order_four_ball
      (hf_cd.mono (Metric.ball_subset_ball (le_trans (min_le_left _ _) (half_lt_self hρ₁).le)))
      (fun y hy ↦ by
        have h1 := hB₄ y (Metric.ball_subset_closedBall
          (Metric.ball_subset_ball (min_le_left _ _) hy))
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h1
        exact h1.trans (le_max_left B₄ 0)) hh
    have hd2 : iteratedFDeriv ℝ 2 f xStar (fun _ ↦ h) =
        h.ofLp ⬝ᵥ (hessianMatrix f xStar *ᵥ h.ofLp) := by
      rw [iteratedFDeriv_two_apply, quadraticForm_hessianMatrix]
    simpa [hf0, hd2] using ht4
  refine ⟨ρ, hρ, c_H, hc_H, M₃, norm_nonneg _, M₄, le_max_right _ _, hquad_low, hD3_bd, ht4_bd,
    fun h hh ↦ ?_⟩
  have hh1 : ‖h‖ ≤ 1 := hh.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hh_c : ‖h‖ ≤ c_H / (4 * ((M₃ / 6 + M₄ / 24) + 1)) :=
    hh.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hcoef : (M₃ / 6 + M₄ / 24) * ‖h‖ ≤ c_H / 4 := by
    calc (M₃ / 6 + M₄ / 24) * ‖h‖
        ≤ (M₃ / 6 + M₄ / 24) * (c_H / (4 * ((M₃ / 6 + M₄ / 24) + 1))) := by gcongr
      _ ≤ c_H / 4 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  refine ⟨hcoef, ?_⟩
  have hD3h : |(1 / 6 : ℝ) * D3 (fun _ ↦ h)| ≤ (M₃ / 6) * ‖h‖ ^ 3 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)]; linarith [hD3_bd h]
  have hpow4 : ‖h‖ ^ 4 ≤ ‖h‖ ^ 3 := by
    calc ‖h‖ ^ 4 = ‖h‖ ^ 3 * ‖h‖ := by ring
      _ ≤ ‖h‖ ^ 3 * 1 := mul_le_mul_of_nonneg_left hh1 (by positivity)
      _ = ‖h‖ ^ 3 := mul_one _
  have hpow3 : (M₃ / 6 + M₄ / 24) * ‖h‖ ^ 3 ≤ (c_H / 4) * ‖h‖ ^ 2 := by
    calc (M₃ / 6 + M₄ / 24) * ‖h‖ ^ 3 = ((M₃ / 6 + M₄ / 24) * ‖h‖) * ‖h‖ ^ 2 := by ring
      _ ≤ (c_H / 4) * ‖h‖ ^ 2 := mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
  have hrem_bd :
      |f (xStar + h) - f xStar - (1 / 2 : ℝ) * (h.ofLp ⬝ᵥ (hessianMatrix f xStar *ᵥ h.ofLp))| ≤
      (1 / 4 : ℝ) * (h.ofLp ⬝ᵥ (hessianMatrix f xStar *ᵥ h.ofLp)) := by
    have hlow_h := hquad_low h
    have h4_bd := (abs_le.1 (ht4_bd h hh)).2
    have h4_neg := (abs_le.1 (ht4_bd h hh)).1
    have h3_bd := (abs_le.1 hD3h).2
    have h3_neg := (abs_le.1 hD3h).1
    have h4_le3 : (M₄ / 24) * ‖h‖ ^ 4 ≤ (M₄ / 24) * ‖h‖ ^ 3 :=
      mul_le_mul_of_nonneg_left hpow4 (by positivity)
    refine abs_le.2 ⟨by linarith, by linarith⟩
  linarith [(abs_le.1 hrem_bd).1]

/-- Exponential-polynomial domination for the outer tail as `lam → 0⁺`. -/
private lemma eventually_tail_exp_le_mul_lam {T β δ k : ℝ}
    (hT : 0 < T) (hβ : 0 < β) (hδ : 0 < δ) :
    ∃ C > 0, ∀ᶠ lam in 𝓝[>] 0,
      (invTemp T β lam) ^ k * Real.exp (-(invTemp T β lam - 1) * δ) ≤ C * lam := by
  obtain ⟨n, hn⟩ := exists_nat_ge (k + 1)
  set m : ℕ := n + 1
  have hm_ge : k + 1 ≤ (m : ℝ) := by push_cast [m]; linarith
  set C : ℝ := Real.exp δ * ((m.factorial : ℝ) / δ ^ m) * (2 * β / T) + 1
  refine ⟨C, by positivity, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT (by positivity : 0 < T / (2 * β))] with lam ⟨hlam, hlam_le⟩
  set u : ℝ := invTemp T β lam
  have hu_pos : 0 < u := invTemp_pos hT hβ hlam
  have hu_ge1 : 1 ≤ u := by
    rw [show u = T / (2 * lam * β) from invTemp_def T β lam, le_div_iff₀ (by positivity)]
    have h1 : lam * (2 * β) ≤ T / (2 * β) * (2 * β) :=
      mul_le_mul_of_nonneg_right hlam_le (by positivity)
    rw [div_mul_cancel₀ _ (by positivity)] at h1; linarith
  have hpow_le : u ^ (k + 1) ≤ u ^ m :=
    (Real.rpow_le_rpow_of_exponent_le hu_ge1 hm_ge).trans_eq (Real.rpow_natCast u m)
  have hterm_le : (δ * u) ^ m / (m.factorial : ℝ) ≤ Real.exp (δ * u) :=
    (Finset.single_le_sum (fun i _ ↦ by positivity) (Finset.mem_range.2 (Nat.lt_succ_self m))).trans
      (Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ δ * u) (m + 1))
  have hum_exp : u ^ m * Real.exp (-δ * u) ≤ (m.factorial : ℝ) / δ ^ m := by
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have h1 : u ^ m * (δ ^ m / (m.factorial : ℝ)) ≤ Real.exp (δ * u) := by
      calc u ^ m * (δ ^ m / (m.factorial : ℝ)) = (δ * u) ^ m / (m.factorial : ℝ) := by
            rw [mul_pow]; ring
        _ ≤ Real.exp (δ * u) := hterm_le
    calc u ^ m = ((m.factorial : ℝ) / δ ^ m) * (u ^ m * (δ ^ m / (m.factorial : ℝ))) := by
          field_simp [hδ.ne']
      _ ≤ ((m.factorial : ℝ) / δ ^ m) * Real.exp (δ * u) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
  have hne : u ≠ 0 := hu_pos.ne'
  have hsplit : u ^ k * Real.exp (-(u - 1) * δ) =
      Real.exp δ * (u ^ (k + 1) * Real.exp (-δ * u)) * u⁻¹ := by
    rw [show -(u - 1) * δ = δ + -δ * u by ring, Real.exp_add,
      Real.rpow_add hu_pos, Real.rpow_one]
    field_simp [hne]
  have hu_inv : u⁻¹ = 2 * β / T * lam := by
    simp only [u, invTemp_def]; field_simp [hT.ne', hβ.ne', hlam.ne']
  rw [hsplit, hu_inv]
  calc Real.exp δ * (u ^ (k + 1) * Real.exp (-δ * u)) * (2 * β / T * lam)
      ≤ Real.exp δ * ((m.factorial : ℝ) / δ ^ m) * (2 * β / T * lam) := by
        gcongr; exact (mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le).trans hum_exp
    _ ≤ C * lam := by
        have : Real.exp δ * ((m.factorial : ℝ) / δ ^ m) * (2 * β / T) ≤ C := by simp [C]
        nlinarith

/-- Outer tail bound in the multidimensional Laplace expansion. -/
private lemma uniform_laplace_outer {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} (hf : UniqueMinAssumptions f xStar)
    {T β r : ℝ} (hT : 0 < T) (hβ : 0 < β) (hr : 0 < r) {m : ℕ}
    (B₀ : ℝ) (hB₀ : 0 ≤ B₀) :
    ∃ m_r C_tail : ℝ, 0 < m_r - f xStar ∧ 0 < C_tail ∧
      ∀ᶠ lam in 𝓝[>] 0, ∀ (W : EuclideanSpace ℝ (Fin d) → ℝ)
        (g : EuclideanSpace ℝ (Fin d) → ℝ),
        (∀ α > 0, ∀ y, |W (α ^ (1 / 2 : ℝ) • (y - xStar)) * g y| ≤ B₀ * α ^ ((m : ℝ) / 2)) →
        Continuous (fun y ↦ W ((invTemp T β lam) ^ (1 / 2 : ℝ) • (y - xStar)) * g y *
          Real.exp (-invTemp T β lam * f y)) →
        |∫ y in (Metric.closedBall xStar r)ᶜ,
            W ((invTemp T β lam) ^ (1 / 2 : ℝ) • (y - xStar)) * g y *
              Real.exp (-invTemp T β lam * f y)| ≤
          (B₀ * Real.exp (f xStar) * (∫ y, Real.exp (-f y)) * C_tail) *
            (Real.exp (-invTemp T β lam * f xStar) *
              (invTemp T β lam) ^ (-(d : ℝ) / 2) * lam) := by
  obtain ⟨m_r, hm_r, hm_bound⟩ := exists_inf_outside_ball_gt hf hr
  rw [hf.minVal_eq] at hm_r
  have hδ : 0 < m_r - f xStar := sub_pos.2 hm_r
  set I₁ : ℝ := ∫ y, Real.exp (-f y)
  have hint_I₁ : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-f y)) := by
    simpa only [neg_one_mul] using hf.basic.integrable_exp 1 zero_lt_one
  have hI₁_nn : 0 ≤ I₁ := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  obtain ⟨C_tail, hCt_pos, htail_ev⟩ :=
    eventually_tail_exp_le_mul_lam hT hβ hδ (k := (m : ℝ) / 2 + (d : ℝ) / 2)
  refine ⟨m_r, C_tail, hδ, hCt_pos, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT (by positivity : 0 < T / (2 * β)), htail_ev] with
    lam ⟨hlam, hlam_le⟩ htail W g hglob hcont
  set α : ℝ := invTemp T β lam
  have hα : 0 < α := invTemp_pos hT hβ hlam
  have hα1 : 1 ≤ α := by
    rw [show α = T / (2 * lam * β) from invTemp_def T β lam, le_div_iff₀ (by positivity)]
    have h1 : lam * (2 * β) ≤ T / (2 * β) * (2 * β) :=
      mul_le_mul_of_nonneg_right hlam_le (by positivity)
    rw [div_mul_cancel₀ _ (by positivity)] at h1; linarith
  set S : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall xStar r
  have hS_meas : MeasurableSet S := isClosed_closedBall.measurableSet
  set Φ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
    W (α ^ (1 / 2 : ℝ) • (y - xStar)) * g y * Real.exp (-α * f y)
  have hint_Φ : Integrable Φ := by
    refine ((hf.basic.integrable_exp α hα).const_mul (B₀ * α ^ ((m : ℝ) / 2))).mono'
      hcont.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (hglob α hα y) (Real.exp_pos _).le
  have hSc_sub : Sᶜ ⊆ {y : EuclideanSpace ℝ (Fin d) | r ≤ ‖y - xStar‖} := fun y hy ↦ by
    dsimp only [S] at hy
    rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_eq_norm, not_le] at hy
    exact hy.le
  set K_dom : ℝ := B₀ * α ^ ((m : ℝ) / 2) * Real.exp (-(α - 1) * m_r)
  have hdom_Sc : ∫ y in Sᶜ, |Φ y| ≤ K_dom * I₁ := by
    rw [← integral_const_mul]
    refine (setIntegral_mono_on hint_Φ.norm.integrableOn
      (hint_I₁.const_mul K_dom).integrableOn hS_meas.compl fun y hy ↦ ?_).trans
      (setIntegral_le_integral (hint_I₁.const_mul K_dom) (ae_of_all _ fun _ ↦ by positivity))
    have hfy := hm_bound y (hSc_sub hy)
    have hexp_le : Real.exp (-α * f y) ≤ Real.exp (-(α - 1) * m_r) * Real.exp (-f y) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
    dsimp only [Φ, K_dom]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |W (α ^ (1 / 2 : ℝ) • (y - xStar)) * g y| * Real.exp (-α * f y)
        ≤ (B₀ * α ^ ((m : ℝ) / 2)) * (Real.exp (-(α - 1) * m_r) * Real.exp (-f y)) :=
          mul_le_mul (hglob α hα y) hexp_le (Real.exp_pos _).le (by positivity)
      _ = (B₀ * α ^ ((m : ℝ) / 2) * Real.exp (-(α - 1) * m_r)) * Real.exp (-f y) := by ring
  set E₀ : ℝ := Real.exp (-α * f xStar) * α ^ (-(d : ℝ) / 2)
  have hE₀ : 0 < E₀ := by positivity
  have hexp_id : α ^ ((m : ℝ) / 2) * Real.exp (-(α - 1) * m_r) =
      E₀ * Real.exp (f xStar) *
        (α ^ ((m : ℝ) / 2 + (d : ℝ) / 2) * Real.exp (-(α - 1) * (m_r - f xStar))) := by
    dsimp only [E₀]
    rw [Real.rpow_add hα, neg_div, Real.rpow_neg hα.le]
    have hpow_cancel : (α ^ ((d : ℝ) / 2))⁻¹ * α ^ ((d : ℝ) / 2) = 1 :=
      inv_mul_cancel₀ (by positivity)
    have harg : -(α - 1) * m_r = -α * f xStar + (f xStar + -(α - 1) * (m_r - f xStar)) := by ring
    rw [harg, Real.exp_add, Real.exp_add]
    calc α ^ ((m : ℝ) / 2) *
            (Real.exp (-α * f xStar) *
              (Real.exp (f xStar) * Real.exp (-(α - 1) * (m_r - f xStar))))
        = ((α ^ ((d : ℝ) / 2))⁻¹ * α ^ ((d : ℝ) / 2)) *
            (α ^ ((m : ℝ) / 2) *
              (Real.exp (-α * f xStar) *
                (Real.exp (f xStar) * Real.exp (-(α - 1) * (m_r - f xStar))))) := by
          rw [hpow_cancel, one_mul]
      _ = _ := by ring
  calc |∫ y in Sᶜ, Φ y|
      ≤ ∫ y in Sᶜ, ‖Φ y‖ := (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
    _ = ∫ y in Sᶜ, |Φ y| := by simp only [Real.norm_eq_abs]
    _ ≤ K_dom * I₁ := hdom_Sc
    _ = B₀ * Real.exp (f xStar) * I₁ * E₀ *
          (α ^ ((m : ℝ) / 2 + (d : ℝ) / 2) * Real.exp (-(α - 1) * (m_r - f xStar))) := by
        dsimp only [K_dom]; rw [mul_assoc B₀, hexp_id]; ring
    _ ≤ B₀ * Real.exp (f xStar) * I₁ * E₀ * (C_tail * lam) :=
        mul_le_mul_of_nonneg_left htail (by positivity)
    _ = (B₀ * Real.exp (f xStar) * I₁ * C_tail) * (E₀ * lam) := by ring

/-- Pointwise inner-ball Taylor-Gaussian remainder bound for the rescaled Laplace integrand. -/
private lemma uniform_laplace_inner_ptwise {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {xStar z : EuclideanSpace ℝ (Fin d)} {ρ_f ρ₀ r c_H M₃ M₄ G₀ G₁ G₂ α : ℝ} {m : ℕ}
    (hr : 0 < r) (hr1 : r ≤ 1) (hr_f : r < ρ_f) (hr_0 : r < ρ₀)
    (hc_H : 0 < c_H) (hM₃ : 0 ≤ M₃) (hM₄ : 0 ≤ M₄) (hG₀ : 0 ≤ G₀) (hG₁ : 0 ≤ G₁)
    (hG₂ : 0 ≤ G₂) (hα : 0 < α) (hz : ‖z‖ ≤ r * α ^ (1 / 2 : ℝ))
    {W : EuclideanSpace ℝ (Fin d) → ℝ} (hW_le : ∀ z, |W z| ≤ ‖z‖ ^ m)
    (hquad_low : ∀ v : EuclideanSpace ℝ (Fin d),
      c_H * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ (hessianMatrix f xStar *ᵥ v.ofLp))
    (hD3_le : ∀ v : EuclideanSpace ℝ (Fin d),
      |iteratedFDeriv ℝ 3 f xStar (fun _ ↦ v)| ≤ M₃ * ‖v‖ ^ 3)
    (hf_t4 : ∀ h : EuclideanSpace ℝ (Fin d), ‖h‖ < ρ_f →
      |f (xStar + h) - f xStar - (1 / 2 : ℝ) * (h.ofLp ⬝ᵥ (hessianMatrix f xStar *ᵥ h.ofLp)) -
        (1 / 6 : ℝ) * iteratedFDeriv ℝ 3 f xStar (fun _ ↦ h)| ≤ (M₄ / 24) * ‖h‖ ^ 4)
    (hf_low : ∀ h : EuclideanSpace ℝ (Fin d), ‖h‖ < ρ_f → (M₃ / 6 + M₄ / 24) * ‖h‖ ≤ c_H / 4 ∧
      (1 / 4 : ℝ) * (h.ofLp ⬝ᵥ (hessianMatrix f xStar *ᵥ h.ofLp)) ≤ f (xStar + h) - f xStar)
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_cd : ContDiffOn ℝ 2 g (Metric.ball xStar ρ₀))
    (hg_b0 : ∀ y ∈ Metric.ball xStar ρ₀, |g y| ≤ G₀)
    (hg_b1 : ∀ y ∈ Metric.ball xStar ρ₀, ‖fderiv ℝ g y‖ ≤ G₁)
    (hg_b2 : ∀ y ∈ Metric.ball xStar ρ₀, ‖fderiv ℝ (fderiv ℝ g) y‖ ≤ G₂) :
    |W z * g (xStar + α ^ (-(1 / 2 : ℝ)) • z) *
        Real.exp (-α * (f (xStar + α ^ (-(1 / 2 : ℝ)) • z) - f xStar)) -
      (W z * g xStar * Real.exp (-(1 / 2 : ℝ) * (z.ofLp ⬝ᵥ (hessianMatrix f xStar *ᵥ z.ofLp))) +
        W z * (fderiv ℝ g xStar (α ^ (-(1 / 2 : ℝ)) • z) -
          g xStar * ((1 / 6 : ℝ) * α * iteratedFDeriv ℝ 3 f xStar
            (fun _ ↦ α ^ (-(1 / 2 : ℝ)) • z))) *
          Real.exp (-(1 / 2 : ℝ) * (z.ofLp ⬝ᵥ (hessianMatrix f xStar *ᵥ z.ofLp))))| ≤
      ((G₂ / 2) * (‖z‖ ^ (m + 2) * Real.exp (-(1 / 2 : ℝ) *
          ((1 / 2 : ℝ) * (z.ofLp ⬝ᵥ (hessianMatrix f xStar *ᵥ z.ofLp))))) +
        ((G₀ + G₁) * (M₄ / 24) + G₁ * (M₃ / 6)) *
          (‖z‖ ^ (m + 4) * Real.exp (-(1 / 2 : ℝ) *
            ((1 / 2 : ℝ) * (z.ofLp ⬝ᵥ (hessianMatrix f xStar *ᵥ z.ofLp))))) +
        ((G₀ + G₁) * (M₃ / 6 + M₄ / 24) ^ 2 / 2) *
          (‖z‖ ^ (m + 6) * Real.exp (-(1 / 2 : ℝ) *
            ((1 / 2 : ℝ) * (z.ofLp ⬝ᵥ (hessianMatrix f xStar *ᵥ z.ofLp)))))) * α⁻¹ := by
  set s : ℝ := α ^ (-(1 / 2 : ℝ))
  have hs : 0 < s := Real.rpow_pos_of_pos hα _
  have hs_sq : s ^ 2 = α⁻¹ := by
    dsimp only [s]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hα.le,
      show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
  have hα_s2 : α * s ^ 2 = 1 := by rw [hs_sq, mul_inv_cancel₀ hα.ne']
  have hα_half_s : α ^ (1 / 2 : ℝ) * s = 1 := by
    dsimp only [s]; rw [Real.rpow_neg hα.le, mul_inv_cancel₀ (by positivity)]
  set h : EuclideanSpace ℝ (Fin d) := s • z
  have hh_norm : ‖h‖ ≤ r := by
    dsimp only [h]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
    calc s * ‖z‖ ≤ s * (r * α ^ (1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hz hs.le
      _ = (α ^ (1 / 2 : ℝ) * s) * r := by ring
      _ = r := by rw [hα_half_s, one_mul]
  have hh_sq : ‖h‖ ^ 2 = α⁻¹ * ‖z‖ ^ 2 := by
    dsimp only [h]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs, mul_pow, hs_sq]
  have hα_hh_cube : α * ‖h‖ ^ 3 = s * ‖z‖ ^ 3 := by
    calc α * ‖h‖ ^ 3 = α * (‖h‖ * ‖h‖ ^ 2) := by ring
      _ = (α * α⁻¹) * (s * ‖z‖ ^ 3) := by
          rw [hh_sq]; dsimp only [h]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]; ring
      _ = s * ‖z‖ ^ 3 := by rw [mul_inv_cancel₀ hα.ne', one_mul]
  have hα_hh_four : α * ‖h‖ ^ 4 = α⁻¹ * ‖z‖ ^ 4 := by
    calc α * ‖h‖ ^ 4 = α * (‖h‖ ^ 2) ^ 2 := by ring
      _ = (α * α⁻¹) * α⁻¹ * ‖z‖ ^ 4 := by rw [hh_sq]; ring
      _ = α⁻¹ * ‖z‖ ^ 4 := by rw [mul_inv_cancel₀ hα.ne', one_mul]
  set Q : ℝ := (1 / 2 : ℝ) * (z.ofLp ⬝ᵥ (hessianMatrix f xStar *ᵥ z.ofLp))
  have hQ_h : α * ((1 / 2 : ℝ) * (h.ofLp ⬝ᵥ (hessianMatrix f xStar *ᵥ h.ofLp))) = Q := by
    dsimp only [h, Q]
    rw [WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      smul_eq_mul]
    calc α * ((1 / 2 : ℝ) * (s * (s * (z.ofLp ⬝ᵥ (hessianMatrix f xStar *ᵥ z.ofLp)))))
        = (α * s ^ 2) * Q := by dsimp only [Q]; ring
      _ = Q := by rw [hα_s2, one_mul]
  have hQ_low_z : (c_H / 2) * ‖z‖ ^ 2 ≤ Q := by
    have h1 := hquad_low h
    have h2 := mul_le_mul_of_nonneg_left h1 hα.le
    calc (c_H / 2) * ‖z‖ ^ 2 = (1 / 2 : ℝ) * (α * (c_H * ‖h‖ ^ 2)) := by
          rw [hh_sq]; field_simp [hα.ne']
      _ ≤ (1 / 2 : ℝ) * (α * (h.ofLp ⬝ᵥ (hessianMatrix f xStar *ᵥ h.ofLp))) := by gcongr
      _ = Q := by linarith [hQ_h]
  have hQ_nn : 0 ≤ Q := le_trans (by positivity) hQ_low_z
  obtain ⟨hcoef_h, hlow_h⟩ := hf_low h (lt_of_le_of_lt hh_norm hr_f)
  have hlow_z : (1 / 2 : ℝ) * Q ≤ α * (f (xStar + h) - f xStar) := by
    have := mul_le_mul_of_nonneg_left hlow_h hα.le; linarith [hQ_h]
  set D3f := iteratedFDeriv ℝ 3 f xStar
  set R_f : ℝ := f (xStar + h) - f xStar -
    (1 / 2 : ℝ) * (h.ofLp ⬝ᵥ (hessianMatrix f xStar *ᵥ h.ofLp)) - (1 / 6 : ℝ) * D3f (fun _ ↦ h)
  have hRf_le : |R_f| ≤ (M₄ / 24) * ‖h‖ ^ 4 := hf_t4 h (lt_of_le_of_lt hh_norm hr_f)
  set u : ℝ := α * ((1 / 6 : ℝ) * D3f (fun _ ↦ h) + R_f)
  have hu_eq : -α * (f (xStar + h) - f xStar) = -Q - u := by dsimp only [u, R_f]; linarith [hQ_h]
  have hu_le : |u| ≤ (M₃ / 6 + M₄ / 24) * s * ‖z‖ ^ 3 := by
    have hh_le1 : ‖h‖ ≤ 1 := hh_norm.trans hr1
    have hpow4 : ‖h‖ ^ 4 ≤ ‖h‖ ^ 3 := by
      calc ‖h‖ ^ 4 = ‖h‖ ^ 3 * ‖h‖ := by ring
        _ ≤ ‖h‖ ^ 3 * 1 := mul_le_mul_of_nonneg_left hh_le1 (by positivity)
        _ = ‖h‖ ^ 3 := mul_one _
    have h4_le3 : (M₄ / 24) * ‖h‖ ^ 4 ≤ (M₄ / 24) * ‖h‖ ^ 3 :=
      mul_le_mul_of_nonneg_left hpow4 (by positivity)
    dsimp only [u]; rw [abs_mul, abs_of_pos hα]
    have hD3_abs : |(1 / 6 : ℝ) * D3f (fun _ ↦ h)| ≤ (M₃ / 6) * ‖h‖ ^ 3 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)]
      calc (1 / 6 : ℝ) * |D3f (fun _ ↦ h)| ≤ (1 / 6 : ℝ) * (M₃ * ‖h‖ ^ 3) := by
            gcongr; exact hD3_le h
        _ = (M₃ / 6) * ‖h‖ ^ 3 := by ring
    have htri := (abs_add_le _ _).trans (add_le_add hD3_abs hRf_le)
    calc α * |(1 / 6 : ℝ) * D3f (fun _ ↦ h) + R_f|
        ≤ α * ((M₃ / 6 + M₄ / 24) * ‖h‖ ^ 3) :=
          mul_le_mul_of_nonneg_left (by linarith) hα.le
      _ = (M₃ / 6 + M₄ / 24) * (α * ‖h‖ ^ 3) := by ring
      _ = (M₃ / 6 + M₄ / 24) * s * ‖z‖ ^ 3 := by rw [hα_hh_cube]; ring
  have hu_half_Q : |u| ≤ (1 / 2 : ℝ) * Q := by
    calc |u| ≤ (M₃ / 6 + M₄ / 24) * (s * ‖z‖) * ‖z‖ ^ 2 := by
          linarith [show (M₃ / 6 + M₄ / 24) * s * ‖z‖ ^ 3 =
            (M₃ / 6 + M₄ / 24) * (s * ‖z‖) * ‖z‖ ^ 2 by ring]
      _ = ((M₃ / 6 + M₄ / 24) * ‖h‖) * ‖z‖ ^ 2 := by
          dsimp only [h]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
      _ ≤ (c_H / 4) * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_right hcoef_h (sq_nonneg _)
      _ ≤ (1 / 2 : ℝ) * Q := by linarith
  set E_h : ℝ := Real.exp (-α * (f (xStar + h) - f xStar))
  set E_q : ℝ := Real.exp (-Q)
  set L_f : ℝ := α * ((1 / 6 : ℝ) * D3f (fun _ ↦ h))
  set E_rem : ℝ := E_h - E_q * (1 - L_f)
  have hE_rem_le : |E_rem| ≤
      ((M₃ / 6 + M₄ / 24) ^ 2 / 2 * ‖z‖ ^ 6 + (M₄ / 24) * ‖z‖ ^ 4) *
        Real.exp (-(1 / 2 : ℝ) * Q) * α⁻¹ := by
    have h1 := abs_exp_neg_sub_one_sub_le u
    have hsplit_e : E_rem = E_q * (Real.exp (-u) - (1 - u)) - E_q * (α * R_f) := by
      dsimp only [E_rem, E_h, E_q, L_f]
      rw [hu_eq, show -Q - u = -Q + -u by ring, Real.exp_add]
      dsimp only [u]; ring
    have hexp_Q : E_q ≤ Real.exp (-(1 / 2 : ℝ) * Q) := Real.exp_le_exp.2 (by linarith)
    have hb1 : |E_q * (Real.exp (-u) - (1 - u))| ≤
        (M₃ / 6 + M₄ / 24) ^ 2 / 2 * ‖z‖ ^ 6 * Real.exp (-(1 / 2 : ℝ) * Q) * α⁻¹ := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have hu2 : u ^ 2 ≤ (M₃ / 6 + M₄ / 24) ^ 2 * α⁻¹ * ‖z‖ ^ 6 := by
        rw [← sq_abs]
        calc |u| ^ 2 ≤ ((M₃ / 6 + M₄ / 24) * s * ‖z‖ ^ 3) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) hu_le 2
          _ = (M₃ / 6 + M₄ / 24) ^ 2 * s ^ 2 * ‖z‖ ^ 6 := by ring
          _ = (M₃ / 6 + M₄ / 24) ^ 2 * α⁻¹ * ‖z‖ ^ 6 := by rw [hs_sq]
      calc E_q * |Real.exp (-u) - (1 - u)| ≤ E_q * ((u ^ 2 / 2) * Real.exp |u|) :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ = (u ^ 2 / 2) * Real.exp (-Q + |u|) := by dsimp only [E_q]; rw [Real.exp_add]; ring
        _ ≤ (((M₃ / 6 + M₄ / 24) ^ 2 * α⁻¹ * ‖z‖ ^ 6) / 2) * Real.exp (-(1 / 2 : ℝ) * Q) :=
            mul_le_mul (div_le_div_of_nonneg_right hu2 (by norm_num))
              (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le (by positivity)
        _ = _ := by ring
    have hb2 : |E_q * (α * R_f)| ≤ (M₄ / 24) * ‖z‖ ^ 4 * Real.exp (-(1 / 2 : ℝ) * Q) * α⁻¹ := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_mul, abs_of_pos hα]
      calc E_q * (α * |R_f|) ≤ Real.exp (-(1 / 2 : ℝ) * Q) * (α * ((M₄ / 24) * ‖h‖ ^ 4)) :=
            mul_le_mul hexp_Q (mul_le_mul_of_nonneg_left hRf_le hα.le) (by positivity)
              (Real.exp_pos _).le
        _ = (M₄ / 24) * (α * ‖h‖ ^ 4) * Real.exp (-(1 / 2 : ℝ) * Q) := by ring
        _ = _ := by rw [hα_hh_four]; ring
    rw [hsplit_e]; exact (abs_sub _ _).trans (by linarith)
  have hxStar_mem : xStar ∈ Metric.ball xStar ρ₀ := Metric.mem_ball_self (hr.trans hr_0)
  set R_g : ℝ := g (xStar + h) - g xStar - fderiv ℝ g xStar h
  have hRg_le : |R_g| ≤ (G₂ / 2) * α⁻¹ * ‖z‖ ^ 2 := by
    calc |R_g| ≤ (G₂ / 2) * ‖h‖ ^ 2 :=
          taylor_order_two_ball hg_cd hg_b2 (lt_of_le_of_lt hh_norm hr_0)
      _ = (G₂ / 2) * α⁻¹ * ‖z‖ ^ 2 := by rw [hh_sq]; ring
  have hg0_ball : |g xStar| ≤ G₀ := hg_b0 xStar hxStar_mem
  have hDg_le : |fderiv ℝ g xStar h| ≤ G₁ * s * ‖z‖ := by
    calc |fderiv ℝ g xStar h| ≤ ‖fderiv ℝ g xStar‖ * ‖h‖ := (fderiv ℝ g xStar).le_opNorm h
      _ ≤ G₁ * (s * ‖z‖) := mul_le_mul (hg_b1 xStar hxStar_mem)
          (by dsimp only [h]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]) (norm_nonneg _) hG₁
      _ = G₁ * s * ‖z‖ := by ring
  have hDg_le_G1 : |fderiv ℝ g xStar h| ≤ G₁ := by
    have hz_h1 : s * ‖z‖ ≤ 1 := by
      calc s * ‖z‖ = ‖h‖ := by dsimp only [h]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
        _ ≤ 1 := hh_norm.trans hr1
    linarith [mul_le_mul_of_nonneg_left hz_h1 hG₁]
  have hLf_le : |L_f| ≤ (M₃ / 6) * s * ‖z‖ ^ 3 := by
    dsimp only [L_f]
    rw [abs_mul, abs_of_pos hα, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)]
    calc α * ((1 / 6 : ℝ) * |D3f (fun _ ↦ h)|)
        ≤ α * ((1 / 6 : ℝ) * (M₃ * ‖h‖ ^ 3)) := by gcongr; exact hD3_le h
      _ = (M₃ / 6) * (α * ‖h‖ ^ 3) := by ring
      _ = (M₃ / 6) * s * ‖z‖ ^ 3 := by rw [hα_hh_cube]; ring
  have hdecomp : g (xStar + h) * E_h - (g xStar + fderiv ℝ g xStar h - g xStar * L_f) * E_q =
      R_g * E_h + (g xStar + fderiv ℝ g xStar h) * E_rem - fderiv ℝ g xStar h * L_f * E_q := by
    dsimp only [R_g, E_rem]; ring
  have ht1 : |R_g * E_h| ≤ (G₂ / 2) * ‖z‖ ^ 2 * Real.exp (-(1 / 2 : ℝ) * Q) * α⁻¹ := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |R_g| * E_h ≤ ((G₂ / 2) * α⁻¹ * ‖z‖ ^ 2) * Real.exp (-(1 / 2 : ℝ) * Q) :=
          mul_le_mul hRg_le (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le (by positivity)
      _ = _ := by ring
  have ht23 : |(g xStar + fderiv ℝ g xStar h) * E_rem| ≤ (G₀ + G₁) * |E_rem| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (by linarith)) (abs_nonneg _)
  have ht4 : |fderiv ℝ g xStar h * L_f * E_q| ≤
      G₁ * (M₃ / 6) * ‖z‖ ^ 4 * Real.exp (-(1 / 2 : ℝ) * Q) * α⁻¹ := by
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |fderiv ℝ g xStar h| * |L_f| * E_q
        ≤ (G₁ * s * ‖z‖) * ((M₃ / 6) * s * ‖z‖ ^ 3) * Real.exp (-(1 / 2 : ℝ) * Q) := by
          gcongr; exact Real.exp_le_exp.2 (by linarith)
      _ = G₁ * (M₃ / 6) * s ^ 2 * ‖z‖ ^ 4 * Real.exp (-(1 / 2 : ℝ) * Q) := by ring
      _ = _ := by rw [hs_sq]; ring
  have hexp_q_eq :
      Real.exp (-(1 / 2 : ℝ) * (z.ofLp ⬝ᵥ (hessianMatrix f xStar *ᵥ z.ofLp))) = E_q := by
    dsimp only [E_q, Q]; congr 1; ring
  have hψ_sub : W z * g (xStar + α ^ (-(1 / 2 : ℝ)) • z) *
        Real.exp (-α * (f (xStar + α ^ (-(1 / 2 : ℝ)) • z) - f xStar)) -
      (W z * g xStar * Real.exp (-(1 / 2 : ℝ) * (z.ofLp ⬝ᵥ (hessianMatrix f xStar *ᵥ z.ofLp))) +
        W z * (fderiv ℝ g xStar (α ^ (-(1 / 2 : ℝ)) • z) -
          g xStar * ((1 / 6 : ℝ) * α * iteratedFDeriv ℝ 3 f xStar
            (fun _ ↦ α ^ (-(1 / 2 : ℝ)) • z))) *
          Real.exp (-(1 / 2 : ℝ) * (z.ofLp ⬝ᵥ (hessianMatrix f xStar *ᵥ z.ofLp)))) =
      W z * (g (xStar + h) * E_h - (g xStar + fderiv ℝ g xStar h - g xStar * L_f) * E_q) := by
    rw [hexp_q_eq]; dsimp only [h, s, D3f, E_h, L_f]; ring
  rw [hψ_sub, abs_mul]
  have hinner : |g (xStar + h) * E_h - (g xStar + fderiv ℝ g xStar h - g xStar * L_f) * E_q| ≤
      ((G₂ / 2) * (‖z‖ ^ 2 * Real.exp (-(1 / 2 : ℝ) * Q)) +
        ((G₀ + G₁) * (M₄ / 24) + G₁ * (M₃ / 6)) * (‖z‖ ^ 4 * Real.exp (-(1 / 2 : ℝ) * Q)) +
        ((G₀ + G₁) * (M₃ / 6 + M₄ / 24) ^ 2 / 2) *
          (‖z‖ ^ 6 * Real.exp (-(1 / 2 : ℝ) * Q))) * α⁻¹ := by
    rw [hdecomp]
    have htri := (abs_sub _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add ht1 ht23)) ht4)
    have h23' := mul_le_mul_of_nonneg_left hE_rem_le (by positivity : 0 ≤ G₀ + G₁)
    linarith
  calc |W z| * |g (xStar + h) * E_h - (g xStar + fderiv ℝ g xStar h - g xStar * L_f) * E_q|
      ≤ ‖z‖ ^ m * (((G₂ / 2) * (‖z‖ ^ 2 * Real.exp (-(1 / 2 : ℝ) * Q)) +
          ((G₀ + G₁) * (M₄ / 24) + G₁ * (M₃ / 6)) * (‖z‖ ^ 4 * Real.exp (-(1 / 2 : ℝ) * Q)) +
          ((G₀ + G₁) * (M₃ / 6 + M₄ / 24) ^ 2 / 2) *
            (‖z‖ ^ 6 * Real.exp (-(1 / 2 : ℝ) * Q))) * α⁻¹) :=
        mul_le_mul (hW_le z) hinner (abs_nonneg _) (by positivity)
    _ = _ := by
        dsimp only [Q]; rw [pow_add ‖z‖ m 2, pow_add ‖z‖ m 4, pow_add ‖z‖ m 6]; ring

/-- Inner-ball integral expansion in the multidimensional Laplace method. -/
private lemma uniform_laplace_inner {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} (hf : NondegenerateAssumptions f xStar)
    {T β r ρ_f ρ₀ c_H M₃ M₄ G₀ G₁ G₂ : ℝ} {m : ℕ}
    (hT : 0 < T) (hβ : 0 < β) (hr : 0 < r) (hr1 : r ≤ 1) (hr_f : r < ρ_f) (hr_0 : r < ρ₀)
    (hc_H : 0 < c_H) (hM₃ : 0 ≤ M₃) (hM₄ : 0 ≤ M₄) (hG₀ : 0 ≤ G₀) (hG₁ : 0 ≤ G₁) (hG₂ : 0 ≤ G₂)
    (hquad_low : ∀ v : EuclideanSpace ℝ (Fin d),
      c_H * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ (hessianMatrix f xStar *ᵥ v.ofLp))
    (hD3_le : ∀ v : EuclideanSpace ℝ (Fin d),
      |iteratedFDeriv ℝ 3 f xStar (fun _ ↦ v)| ≤ M₃ * ‖v‖ ^ 3)
    (hf_t4 : ∀ h : EuclideanSpace ℝ (Fin d), ‖h‖ < ρ_f →
      |f (xStar + h) - f xStar - (1 / 2 : ℝ) * (h.ofLp ⬝ᵥ (hessianMatrix f xStar *ᵥ h.ofLp)) -
        (1 / 6 : ℝ) * iteratedFDeriv ℝ 3 f xStar (fun _ ↦ h)| ≤ (M₄ / 24) * ‖h‖ ^ 4)
    (hf_low : ∀ h : EuclideanSpace ℝ (Fin d), ‖h‖ < ρ_f → (M₃ / 6 + M₄ / 24) * ‖h‖ ≤ c_H / 4 ∧
      (1 / 4 : ℝ) * (h.ofLp ⬝ᵥ (hessianMatrix f xStar *ᵥ h.ofLp)) ≤ f (xStar + h) - f xStar)
    {W : EuclideanSpace ℝ (Fin d) → ℝ} (hW_cont : Continuous W)
    (hW_even : ∀ z, W (-z) = W z) (hW_le : ∀ z, |W z| ≤ ‖z‖ ^ m)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_cont : Continuous g)
    (hg_cd : ContDiffOn ℝ 2 g (Metric.ball xStar ρ₀))
    (hg_b0 : ∀ y ∈ Metric.ball xStar ρ₀, |g y| ≤ G₀)
    (hg_b1 : ∀ y ∈ Metric.ball xStar ρ₀, ‖fderiv ℝ g y‖ ≤ G₁)
    (hg_b2 : ∀ y ∈ Metric.ball xStar ρ₀, ‖fderiv ℝ (fderiv ℝ g) y‖ ≤ G₂)
    {B₀ : ℝ} (_hB₀ : 0 ≤ B₀)
    (hg_glob : ∀ α > 0, ∀ y, |W (α ^ (1 / 2 : ℝ) • (y - xStar)) * g y| ≤ B₀ * α ^ ((m : ℝ) / 2))
    {lam : ℝ} (hlam : 0 < lam) :
    |(∫ y in Metric.closedBall xStar r,
        W ((invTemp T β lam) ^ (1 / 2 : ℝ) • (y - xStar)) * g y *
          Real.exp (-invTemp T β lam * f y)) -
      (Real.exp (-invTemp T β lam * f xStar) * (invTemp T β lam) ^ (-(d : ℝ) / 2)) *
        ((∫ z, W z * Real.exp (-(1 / 2 : ℝ) * (z.ofLp ⬝ᵥ (hessianMatrix f xStar *ᵥ z.ofLp)))) *
          g xStar)| ≤
      ((2 * β / T) *
        (G₀ * r⁻¹ ^ 2 *
            (∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ^ (m + 2) *
              Real.exp (-((1 / 2 : ℝ) * (z.ofLp ⬝ᵥ (hessianMatrix f xStar *ᵥ z.ofLp))))) +
          (G₂ / 2) *
            (∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ^ (m + 2) *
              Real.exp (-(1 / 2 : ℝ) *
                ((1 / 2 : ℝ) * (z.ofLp ⬝ᵥ (hessianMatrix f xStar *ᵥ z.ofLp))))) +
          ((G₀ + G₁) * (M₄ / 24) + G₁ * (M₃ / 6)) *
            (∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ^ (m + 4) *
              Real.exp (-(1 / 2 : ℝ) *
                ((1 / 2 : ℝ) * (z.ofLp ⬝ᵥ (hessianMatrix f xStar *ᵥ z.ofLp))))) +
          ((G₀ + G₁) * (M₃ / 6 + M₄ / 24) ^ 2 / 2) *
            (∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ^ (m + 6) *
              Real.exp (-(1 / 2 : ℝ) *
                ((1 / 2 : ℝ) * (z.ofLp ⬝ᵥ (hessianMatrix f xStar *ᵥ z.ofLp))))))) *
        (Real.exp (-invTemp T β lam * f xStar) *
          (invTemp T β lam) ^ (-(d : ℝ) / 2) * lam) := by
  set H : Matrix (Fin d) (Fin d) ℝ := hessianMatrix f xStar
  have hH : H.PosDef := hf.posDef_hessian
  have hH_half : ((1 / 2 : ℝ) • H).PosDef := hH.smul (by norm_num : (0 : ℝ) < 1 / 2)
  set Q : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ (1 / 2 : ℝ) * (z.ofLp ⬝ᵥ (H *ᵥ z.ofLp))
  have hQ_half : ∀ z, -(1 / 2 : ℝ) * Q z =
      -(1 / 2 : ℝ) * (z.ofLp ⬝ᵥ (((1 / 2 : ℝ) • H) *ᵥ z.ofLp)) := fun z ↦ by
    dsimp only [Q]; simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hint_Jm2 : Integrable (fun z ↦ ‖z‖ ^ (m + 2) * Real.exp (-Q z)) := by
    refine (integrable_norm_pow_mul_exp_neg_half_quadForm hH (m + 2)).congr (ae_of_all _ fun z ↦ ?_)
    dsimp only [Q]; congr 2; ring
  have hint_K2 : Integrable (fun z ↦ ‖z‖ ^ (m + 2) * Real.exp (-(1 / 2 : ℝ) * Q z)) := by
    simpa only [hQ_half, neg_mul] using
      integrable_norm_pow_mul_exp_neg_half_quadForm hH_half (m + 2)
  have hint_K4 : Integrable (fun z ↦ ‖z‖ ^ (m + 4) * Real.exp (-(1 / 2 : ℝ) * Q z)) := by
    simpa only [hQ_half, neg_mul] using
      integrable_norm_pow_mul_exp_neg_half_quadForm hH_half (m + 4)
  have hint_K6 : Integrable (fun z ↦ ‖z‖ ^ (m + 6) * Real.exp (-(1 / 2 : ℝ) * Q z)) := by
    simpa only [hQ_half, neg_mul] using
      integrable_norm_pow_mul_exp_neg_half_quadForm hH_half (m + 6)
  set α : ℝ := invTemp T β lam
  have hα : 0 < α := invTemp_pos hT hβ hlam
  have hα_inv : α⁻¹ = (2 * β / T) * lam := by
    simp only [α, invTemp_def]; field_simp [hT.ne', hβ.ne', hlam.ne']
  set S : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall xStar r
  have hS_meas : MeasurableSet S := isClosed_closedBall.measurableSet
  set Φ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
    W (α ^ (1 / 2 : ℝ) • (y - xStar)) * g y * Real.exp (-α * f y)
  have hΦ_cont : Continuous Φ := by
    dsimp only [Φ]
    exact ((hW_cont.comp ((continuous_id.sub continuous_const).const_smul (α ^ (1 / 2 : ℝ)))).mul
      hg_cont).mul
      (Real.continuous_exp.comp (hf.uniqueMin.basic.contDiff.continuous.const_mul (-α)))
  have hint_Φ : Integrable Φ := by
    refine ((hf.uniqueMin.basic.integrable_exp α hα).const_mul (B₀ * α ^ ((m : ℝ) / 2))).mono'
      hΦ_cont.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (hg_glob α hα y) (Real.exp_pos _).le
  set E₀ : ℝ := Real.exp (-α * f xStar) * α ^ (-(d : ℝ) / 2)
  have hE₀ : 0 < E₀ := by positivity
  set s : ℝ := α ^ (-(1 / 2 : ℝ))
  have hs : 0 < s := Real.rpow_pos_of_pos hα _
  have hs_sq : s ^ 2 = α⁻¹ := by
    dsimp only [s]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hα.le,
      show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
  have hα_s2 : α * s ^ 2 = 1 := by rw [hs_sq, mul_inv_cancel₀ hα.ne']
  have hα_half_s : α ^ (1 / 2 : ℝ) * s = 1 := by
    dsimp only [s]; rw [Real.rpow_neg hα.le, mul_inv_cancel₀ (by positivity)]
  set B_α : Set (EuclideanSpace ℝ (Fin d)) := {z | ‖z‖ ≤ r * α ^ (1 / 2 : ℝ)}
  have hB_meas : MeasurableSet B_α := (isClosed_le continuous_norm continuous_const).measurableSet
  have hS_ind : ∀ y, S.indicator Φ y =
      B_α.indicator (fun z ↦ Φ (xStar + s • z)) (α ^ (1 / 2 : ℝ) • (y - xStar)) := fun y ↦ by
    have hmem : y ∈ S ↔ α ^ (1 / 2 : ℝ) • (y - xStar) ∈ B_α := by
      simp only [S, B_α, Metric.mem_closedBall, dist_eq_norm, Set.mem_ofPred_eq, norm_smul,
        Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hα _)]
      refine ⟨fun h ↦ by
        rw [mul_comm r]; exact mul_le_mul_of_nonneg_left h (by positivity), fun h ↦ by
        have h1 := mul_le_mul_of_nonneg_left h hs.le
        rwa [← mul_assoc, mul_comm s, hα_half_s, one_mul, mul_comm r, ← mul_assoc,
          mul_comm s, hα_half_s, one_mul] at h1⟩
    by_cases hy : y ∈ S
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (hmem.1 hy)]
      congr 1; rw [smul_smul, mul_comm s, hα_half_s, one_smul, add_sub_cancel]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (mt hmem.2 hy)]
  set Ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
    W z * g (xStar + s • z) * Real.exp (-α * (f (xStar + s • z) - f xStar))
  have hΦ_rescale : ∀ z, Φ (xStar + s • z) = Real.exp (-α * f xStar) * Ψ z := fun z ↦ by
    dsimp only [Φ, Ψ]
    rw [add_sub_cancel_left, smul_smul, hα_half_s, one_smul,
      show -α * f (xStar + s • z) = -α * f xStar + -α * (f (xStar + s • z) - f xStar) by ring,
      Real.exp_add]
    ring
  have hin_eq : ∫ y in S, Φ y = E₀ * ∫ z in B_α, Ψ z := by
    have hcomp_eq : (fun z ↦ B_α.indicator (fun w ↦ Φ (xStar + s • w))
          (α ^ (1 / 2 : ℝ) • ((xStar + s • z) - xStar))) =
        fun z ↦ Real.exp (-α * f xStar) * B_α.indicator Ψ z := funext fun z ↦ by
      rw [add_sub_cancel_left, smul_smul, hα_half_s, one_smul]
      simp_rw [hΦ_rescale]
      by_cases hz : z ∈ B_α <;> simp [hz]
    calc ∫ y in S, Φ y = ∫ y, S.indicator Φ y := (integral_indicator hS_meas).symm
      _ = ∫ y, B_α.indicator (fun z ↦ Φ (xStar + s • z)) (α ^ (1 / 2 : ℝ) • (y - xStar)) := by
          simp_rw [hS_ind]
      _ = α ^ (-(d : ℝ) / 2) * ∫ z, B_α.indicator (fun w ↦ Φ (xStar + s • w))
            (α ^ (1 / 2 : ℝ) • ((xStar + s • z) - xStar)) := integral_rescaled_shift hα xStar _
      _ = α ^ (-(d : ℝ) / 2) * ∫ z, Real.exp (-α * f xStar) * B_α.indicator Ψ z := by
          rw [hcomp_eq]
      _ = E₀ * ∫ z in B_α, Ψ z := by
          rw [integral_const_mul, integral_indicator hB_meas]
          dsimp only [E₀]; ring
  have hofLp : Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦ z.ofLp) :=
    PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ)
  have hQc : Continuous Q :=
    (hofLp.dotProduct (continuous_const.matrix_mulVec hofLp)).const_mul (1 / 2 : ℝ)
  have hint_J₀ : Integrable (fun z ↦ W z * Real.exp (-Q z)) := by
    refine ((integrable_norm_pow_mul_exp_neg_half_quadForm hH m).congr
      (ae_of_all _ fun z ↦ by dsimp only [Q])).mono'
      ((hW_cont.mul (Real.continuous_exp.comp hQc.neg)).aestronglyMeasurable)
      (ae_of_all _ fun z ↦ ?_)
    dsimp only [Q]
    have h_eq : Real.exp (-((1 / 2 : ℝ) * (z.ofLp ⬝ᵥ (H *ᵥ z.ofLp)))) =
        Real.exp (-(1 / 2 : ℝ) * (z.ofLp ⬝ᵥ (H *ᵥ z.ofLp))) := by congr 1; ring
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), ← h_eq]
    exact mul_le_mul_of_nonneg_right (hW_le z) (Real.exp_pos _).le
  have hint_Jg : Integrable (fun z ↦ W z * g xStar * Real.exp (-Q z)) := by
    simpa only [mul_assoc, mul_left_comm (g xStar)] using hint_J₀.const_mul (g xStar)
  have htail_G : |∫ z in B_αᶜ, W z * g xStar * Real.exp (-Q z)| ≤
      (G₀ * r⁻¹ ^ 2 * ∫ z, ‖z‖ ^ (m + 2) * Real.exp (-Q z)) * α⁻¹ := by
    have hg0_le : |g xStar| ≤ G₀ := hg_b0 xStar (Metric.mem_ball_self (hr.trans hr_0))
    have hdom_B : ∫ z in B_αᶜ, |W z * g xStar * Real.exp (-Q z)| ≤
        (G₀ * r⁻¹ ^ 2 * α⁻¹) * ∫ z, ‖z‖ ^ (m + 2) * Real.exp (-Q z) := by
      rw [← integral_const_mul]
      refine (setIntegral_mono_on hint_Jg.norm.integrableOn (hint_Jm2.const_mul _).integrableOn
        hB_meas.compl fun z hz ↦ ?_).trans
        (setIntegral_le_integral (hint_Jm2.const_mul _) (ae_of_all _ fun _ ↦ by positivity))
      have hz_ge : r * α ^ (1 / 2 : ℝ) ≤ ‖z‖ := by
        dsimp only [B_α] at hz
        rw [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hz; exact hz.le
      have h1_le : 1 ≤ r⁻¹ ^ 2 * α⁻¹ * ‖z‖ ^ 2 := by
        have hsq : r ^ 2 * α ≤ ‖z‖ ^ 2 := by
          calc r ^ 2 * α = (r * α ^ (1 / 2 : ℝ)) ^ 2 := by
                rw [mul_pow, ← Real.rpow_natCast (α ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hα.le]
                norm_num
            _ ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ (by positivity) hz_ge 2
        calc (1 : ℝ) = (r⁻¹ ^ 2 * α⁻¹) * (r ^ 2 * α) := by field_simp [hr.ne', hα.ne']
          _ ≤ (r⁻¹ ^ 2 * α⁻¹) * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc |W z| * |g xStar| * Real.exp (-Q z)
          ≤ (‖z‖ ^ m * G₀) * Real.exp (-Q z) :=
            mul_le_mul_of_nonneg_right (mul_le_mul (hW_le z) hg0_le (abs_nonneg _) (by positivity))
              (Real.exp_pos _).le
        _ = (‖z‖ ^ m * G₀ * Real.exp (-Q z)) * 1 := by ring
        _ ≤ (‖z‖ ^ m * G₀ * Real.exp (-Q z)) * (r⁻¹ ^ 2 * α⁻¹ * ‖z‖ ^ 2) :=
            mul_le_mul_of_nonneg_left h1_le (by positivity)
        _ = (G₀ * r⁻¹ ^ 2 * α⁻¹) * (‖z‖ ^ (m + 2) * Real.exp (-Q z)) := by rw [pow_add]; ring
    calc |∫ z in B_αᶜ, W z * g xStar * Real.exp (-Q z)|
        ≤ ∫ z in B_αᶜ, ‖W z * g xStar * Real.exp (-Q z)‖ :=
          (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
      _ = ∫ z in B_αᶜ, |W z * g xStar * Real.exp (-Q z)| := by simp only [Real.norm_eq_abs]
      _ ≤ (G₀ * r⁻¹ ^ 2 * α⁻¹) * ∫ z, ‖z‖ ^ (m + 2) * Real.exp (-Q z) := hdom_B
      _ = (G₀ * r⁻¹ ^ 2 * ∫ z, ‖z‖ ^ (m + 2) * Real.exp (-Q z)) * α⁻¹ := by ring
  set D3f := iteratedFDeriv ℝ 3 f xStar
  set OddTerm : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
    W z * (fderiv ℝ g xStar (s • z) -
      g xStar * ((1 / 6 : ℝ) * α * D3f (fun _ ↦ s • z))) * Real.exp (-Q z)
  have hodd_int : ∫ z in B_α, OddTerm z = 0 := by
    rw [← integral_indicator hB_meas]
    refine integral_eq_zero_of_odd _ fun z ↦ ?_
    have hneg_mem : -z ∈ B_α ↔ z ∈ B_α := by simp [B_α, norm_neg]
    by_cases hz : z ∈ B_α
    · rw [Set.indicator_of_mem (hneg_mem.2 hz), Set.indicator_of_mem hz]
      dsimp only [OddTerm, Q]
      have hQ_neg : ((-z).ofLp ⬝ᵥ (H *ᵥ (-z).ofLp)) = z.ofLp ⬝ᵥ (H *ᵥ z.ofLp) := by
        simp [Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct]
      have hD3_neg : D3f (fun _ ↦ -(s • z)) = -D3f (fun _ ↦ s • z) := by
        have h3 := D3f.map_smul_univ (fun _ ↦ (-1 : ℝ)) (fun _ ↦ s • z)
        simp only [neg_smul, one_smul] at h3
        rw [h3]; norm_num
      rw [hW_even z, hQ_neg, smul_neg, map_neg, hD3_neg]; ring
    · rw [Set.indicator_of_notMem (mt hneg_mem.1 hz), Set.indicator_of_notMem hz, neg_zero]
  set RemDom : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
    ((G₂ / 2) * (‖z‖ ^ (m + 2) * Real.exp (-(1 / 2 : ℝ) * Q z)) +
      ((G₀ + G₁) * (M₄ / 24) + G₁ * (M₃ / 6)) *
        (‖z‖ ^ (m + 4) * Real.exp (-(1 / 2 : ℝ) * Q z)) +
      ((G₀ + G₁) * (M₃ / 6 + M₄ / 24) ^ 2 / 2) *
        (‖z‖ ^ (m + 6) * Real.exp (-(1 / 2 : ℝ) * Q z))) * α⁻¹
  have hint_RemDom : Integrable RemDom :=
    (((hint_K2.const_mul _).add (hint_K4.const_mul _)).add (hint_K6.const_mul _)).mul_const α⁻¹
  have hpt_B : ∀ z ∈ B_α, |Ψ z - (W z * g xStar * Real.exp (-Q z) + OddTerm z)| ≤ RemDom z := by
    intro z hz
    dsimp only [Ψ, OddTerm, RemDom, Q, s, H]
    simpa only [D3f, neg_mul] using
      uniform_laplace_inner_ptwise hr hr1 hr_f hr_0 hc_H hM₃ hM₄ hG₀ hG₁ hG₂ hα hz
        hW_le hquad_low hD3_le hf_t4 hf_low hg_cd hg_b0 hg_b1 hg_b2
  have hint_Ψ : Integrable Ψ := by
    refine (hint_Φ.comp_add_left xStar |>.comp_smul hs.ne').const_mul
      (Real.exp (α * f xStar)) |>.congr (ae_of_all _ fun z ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [hΦ_rescale z, ← mul_assoc, ← Real.exp_add]; simp
  have hint_Odd : Integrable OddTerm := by
    have hD3_cont : Continuous fun z : EuclideanSpace ℝ (Fin d) ↦ D3f (fun _ ↦ s • z) :=
      D3f.cont.comp (continuous_pi fun _ ↦ continuous_id.const_smul s)
    have hcont : Continuous OddTerm := by
      dsimp only [OddTerm]
      exact (hW_cont.mul (((fderiv ℝ g xStar).continuous.comp (continuous_id.const_smul s)).sub
        ((hD3_cont.const_mul ((1 / 6 : ℝ) * α)).const_mul (g xStar)))).mul
        (Real.continuous_exp.comp hQc.neg)
    have hdom : Integrable (fun z ↦
        (G₁ * s + G₀ * ((M₃ / 6) * s)) *
          (‖z‖ ^ (m + 1) * Real.exp (-Q z) + ‖z‖ ^ (m + 3) * Real.exp (-Q z))) :=
      (((integrable_norm_pow_mul_exp_neg_half_quadForm hH (m + 1)).congr
          (ae_of_all _ fun z ↦ by dsimp only [Q]; congr 2; ring)).add
        ((integrable_norm_pow_mul_exp_neg_half_quadForm hH (m + 3)).congr
          (ae_of_all _ fun z ↦ by dsimp only [Q]; congr 2; ring))).const_mul _
    refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    dsimp only [OddTerm]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 : |fderiv ℝ g xStar (s • z)| ≤ G₁ * s * ‖z‖ := by
      calc |fderiv ℝ g xStar (s • z)| ≤ ‖fderiv ℝ g xStar‖ * ‖s • z‖ :=
            (fderiv ℝ g xStar).le_opNorm _
        _ ≤ G₁ * (s * ‖z‖) := mul_le_mul (hg_b1 xStar (Metric.mem_ball_self (hr.trans hr_0)))
            (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]) (norm_nonneg _) hG₁
        _ = G₁ * s * ‖z‖ := by ring
    have h2 : |g xStar * ((1 / 6 : ℝ) * α * D3f (fun _ ↦ s • z))| ≤
        G₀ * ((M₃ / 6) * s) * ‖z‖ ^ 3 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6), abs_of_pos hα]
      have hd3 : |D3f (fun _ ↦ s • z)| ≤ M₃ * (s * ‖z‖) ^ 3 := by
        simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos hs] using hD3_le (s • z)
      calc |g xStar| * ((1 / 6 : ℝ) * α * |D3f (fun _ ↦ s • z)|)
          ≤ G₀ * ((1 / 6 : ℝ) * α * (M₃ * (s * ‖z‖) ^ 3)) := by
            gcongr; exact hg_b0 xStar (Metric.mem_ball_self (hr.trans hr_0))
        _ = G₀ * ((M₃ / 6) * (α * s ^ 2) * s) * ‖z‖ ^ 3 := by ring
        _ = G₀ * ((M₃ / 6) * s) * ‖z‖ ^ 3 := by rw [hα_s2, mul_one]
    have htri := (abs_sub _ _).trans (add_le_add h1 h2)
    have hz1 : ‖z‖ ^ (m + 1) = ‖z‖ ^ m * ‖z‖ := by rw [pow_succ]
    have hz3 : ‖z‖ ^ (m + 3) = ‖z‖ ^ m * ‖z‖ ^ 3 := by rw [pow_add]
    calc |W z| * |fderiv ℝ g xStar (s • z) -
            g xStar * ((1 / 6 : ℝ) * α * D3f (fun _ ↦ s • z))| * Real.exp (-Q z)
        ≤ ‖z‖ ^ m * (G₁ * s * ‖z‖ + G₀ * ((M₃ / 6) * s) * ‖z‖ ^ 3) * Real.exp (-Q z) :=
          mul_le_mul_of_nonneg_right (mul_le_mul (hW_le z) htri (abs_nonneg _) (by positivity))
            (Real.exp_pos _).le
      _ = (G₁ * s * ‖z‖ ^ (m + 1) + G₀ * ((M₃ / 6) * s) * ‖z‖ ^ (m + 3)) * Real.exp (-Q z) := by
          rw [hz1, hz3]; ring
      _ ≤ (G₁ * s + G₀ * ((M₃ / 6) * s)) *
            (‖z‖ ^ (m + 1) * Real.exp (-Q z) + ‖z‖ ^ (m + 3) * Real.exp (-Q z)) := by
          have h1' : G₁ * s * ‖z‖ ^ (m + 1) ≤
              (G₁ * s + G₀ * ((M₃ / 6) * s)) * ‖z‖ ^ (m + 1) :=
            mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ G₀ * ((M₃ / 6) * s) by positivity])
              (by positivity)
          have h3' : G₀ * ((M₃ / 6) * s) * ‖z‖ ^ (m + 3) ≤
              (G₁ * s + G₀ * ((M₃ / 6) * s)) * ‖z‖ ^ (m + 3) :=
            mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ G₁ * s by positivity])
              (by positivity)
          calc (G₁ * s * ‖z‖ ^ (m + 1) + G₀ * ((M₃ / 6) * s) * ‖z‖ ^ (m + 3)) * Real.exp (-Q z)
              ≤ ((G₁ * s + G₀ * ((M₃ / 6) * s)) * ‖z‖ ^ (m + 1) +
                  (G₁ * s + G₀ * ((M₃ / 6) * s)) * ‖z‖ ^ (m + 3)) * Real.exp (-Q z) :=
                mul_le_mul_of_nonneg_right (add_le_add h1' h3') (Real.exp_pos _).le
            _ = _ := by ring
  have hB_rem_int : |∫ z in B_α, (Ψ z - (W z * g xStar * Real.exp (-Q z) + OddTerm z))| ≤
      ((G₂ / 2) * (∫ z, ‖z‖ ^ (m + 2) * Real.exp (-(1 / 2 : ℝ) * Q z)) +
        ((G₀ + G₁) * (M₄ / 24) + G₁ * (M₃ / 6)) *
          (∫ z, ‖z‖ ^ (m + 4) * Real.exp (-(1 / 2 : ℝ) * Q z)) +
        ((G₀ + G₁) * (M₃ / 6 + M₄ / 24) ^ 2 / 2) *
          (∫ z, ‖z‖ ^ (m + 6) * Real.exp (-(1 / 2 : ℝ) * Q z))) * α⁻¹ := by
    have h1 := ((Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)).trans
      ((setIntegral_mono_on (hint_Ψ.sub (hint_Jg.add hint_Odd)).norm.integrableOn
        hint_RemDom.integrableOn hB_meas hpt_B).trans
        (setIntegral_le_integral hint_RemDom (ae_of_all _ fun z ↦ by
          dsimp only [RemDom]; positivity)))
    have hrem_val : ∫ z, RemDom z =
        ((G₂ / 2) * (∫ z, ‖z‖ ^ (m + 2) * Real.exp (-(1 / 2 : ℝ) * Q z)) +
          ((G₀ + G₁) * (M₄ / 24) + G₁ * (M₃ / 6)) *
            (∫ z, ‖z‖ ^ (m + 4) * Real.exp (-(1 / 2 : ℝ) * Q z)) +
          ((G₀ + G₁) * (M₃ / 6 + M₄ / 24) ^ 2 / 2) *
            (∫ z, ‖z‖ ^ (m + 6) * Real.exp (-(1 / 2 : ℝ) * Q z))) * α⁻¹ := by
      dsimp only [RemDom]
      rw [integral_mul_const,
        integral_add (f := fun z ↦ (G₂ / 2) * (‖z‖ ^ (m + 2) * Real.exp (-(1 / 2 : ℝ) * Q z)) +
            ((G₀ + G₁) * (M₄ / 24) + G₁ * (M₃ / 6)) *
              (‖z‖ ^ (m + 4) * Real.exp (-(1 / 2 : ℝ) * Q z)))
          (g := fun z ↦ ((G₀ + G₁) * (M₃ / 6 + M₄ / 24) ^ 2 / 2) *
            (‖z‖ ^ (m + 6) * Real.exp (-(1 / 2 : ℝ) * Q z)))
          ((hint_K2.const_mul _).add (hint_K4.const_mul _)) (hint_K6.const_mul _),
        integral_add (f := fun z ↦ (G₂ / 2) * (‖z‖ ^ (m + 2) * Real.exp (-(1 / 2 : ℝ) * Q z)))
          (g := fun z ↦ ((G₀ + G₁) * (M₄ / 24) + G₁ * (M₃ / 6)) *
            (‖z‖ ^ (m + 4) * Real.exp (-(1 / 2 : ℝ) * Q z)))
          (hint_K2.const_mul _) (hint_K4.const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul]
    exact hrem_val ▸ h1
  have hB_split : (∫ z in B_α, Ψ z) - (∫ z, W z * Real.exp (-Q z)) * g xStar =
      (∫ z in B_α, (Ψ z - (W z * g xStar * Real.exp (-Q z) + OddTerm z))) +
        (∫ z in B_α, OddTerm z) -
        (∫ z in B_αᶜ, W z * g xStar * Real.exp (-Q z)) := by
    have hJ_split : (∫ z, W z * Real.exp (-Q z)) * g xStar =
        (∫ z in B_α, W z * g xStar * Real.exp (-Q z)) +
          (∫ z in B_αᶜ, W z * g xStar * Real.exp (-Q z)) := by
      calc (∫ z, W z * Real.exp (-Q z)) * g xStar
          = ∫ z, W z * g xStar * Real.exp (-Q z) := by
              rw [← integral_mul_const]
              refine integral_congr_ae (ae_of_all _ fun z ↦ ?_); dsimp only; ring
        _ = _ := (integral_add_compl hB_meas hint_Jg).symm
    have hlin : ∫ z in B_α, (Ψ z - (W z * g xStar * Real.exp (-Q z) + OddTerm z)) =
        (∫ z in B_α, Ψ z) - ((∫ z in B_α, W z * g xStar * Real.exp (-Q z)) +
          (∫ z in B_α, OddTerm z)) := by
      rw [integral_sub (f := Ψ) (g := fun z ↦ W z * g xStar * Real.exp (-Q z) + OddTerm z)
          hint_Ψ.integrableOn (hint_Jg.add hint_Odd).integrableOn,
        integral_add (f := fun z ↦ W z * g xStar * Real.exp (-Q z)) (g := OddTerm)
          hint_Jg.integrableOn hint_Odd.integrableOn]
    linarith
  rw [hin_eq, ← mul_sub, abs_mul, abs_of_pos hE₀]
  have hsub_eq : (∫ z in B_α, Ψ z) -
        (∫ z, W z * Real.exp (-(1 / 2 : ℝ) * (z.ofLp ⬝ᵥ (hessianMatrix f xStar *ᵥ z.ofLp)))) *
          g xStar =
      (∫ z in B_α, Ψ z) - (∫ z, W z * Real.exp (-Q z)) * g xStar := by
    dsimp only [Q, H]; simp only [neg_mul]
  rw [hsub_eq, hB_split, hodd_int, add_zero]
  have htri := (abs_sub _ _).trans (add_le_add hB_rem_int htail_G)
  have hsum_eq :
      (((G₂ / 2) * (∫ z, ‖z‖ ^ (m + 2) * Real.exp (-(1 / 2 : ℝ) * Q z)) +
          ((G₀ + G₁) * (M₄ / 24) + G₁ * (M₃ / 6)) *
            (∫ z, ‖z‖ ^ (m + 4) * Real.exp (-(1 / 2 : ℝ) * Q z)) +
          ((G₀ + G₁) * (M₃ / 6 + M₄ / 24) ^ 2 / 2) *
            (∫ z, ‖z‖ ^ (m + 6) * Real.exp (-(1 / 2 : ℝ) * Q z))) * α⁻¹ +
        (G₀ * r⁻¹ ^ 2 * ∫ z, ‖z‖ ^ (m + 2) * Real.exp (-Q z)) * α⁻¹) =
      ((2 * β / T) *
        (G₀ * r⁻¹ ^ 2 *
            (∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ^ (m + 2) *
              Real.exp (-((1 / 2 : ℝ) * (z.ofLp ⬝ᵥ (hessianMatrix f xStar *ᵥ z.ofLp))))) +
          (G₂ / 2) *
            (∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ^ (m + 2) *
              Real.exp (-(1 / 2 : ℝ) *
                ((1 / 2 : ℝ) * (z.ofLp ⬝ᵥ (hessianMatrix f xStar *ᵥ z.ofLp))))) +
          ((G₀ + G₁) * (M₄ / 24) + G₁ * (M₃ / 6)) *
            (∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ^ (m + 4) *
              Real.exp (-(1 / 2 : ℝ) *
                ((1 / 2 : ℝ) * (z.ofLp ⬝ᵥ (hessianMatrix f xStar *ᵥ z.ofLp))))) +
          ((G₀ + G₁) * (M₃ / 6 + M₄ / 24) ^ 2 / 2) *
            (∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ^ (m + 6) *
              Real.exp (-(1 / 2 : ℝ) *
                ((1 / 2 : ℝ) * (z.ofLp ⬝ᵥ (hessianMatrix f xStar *ᵥ z.ofLp))))))) * lam := by
    dsimp only [Q, H]; rw [hα_inv]; ring
  calc E₀ * |(∫ z in B_α, (Ψ z - (W z * g xStar * Real.exp (-Q z) + OddTerm z))) -
          (∫ z in B_αᶜ, W z * g xStar * Real.exp (-Q z))|
      ≤ E₀ * (((2 * β / T) *
          (G₀ * r⁻¹ ^ 2 *
              (∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ^ (m + 2) *
                Real.exp (-((1 / 2 : ℝ) * (z.ofLp ⬝ᵥ (hessianMatrix f xStar *ᵥ z.ofLp))))) +
            (G₂ / 2) *
              (∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ^ (m + 2) *
                Real.exp (-(1 / 2 : ℝ) *
                  ((1 / 2 : ℝ) * (z.ofLp ⬝ᵥ (hessianMatrix f xStar *ᵥ z.ofLp))))) +
            ((G₀ + G₁) * (M₄ / 24) + G₁ * (M₃ / 6)) *
              (∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ^ (m + 4) *
                Real.exp (-(1 / 2 : ℝ) *
                  ((1 / 2 : ℝ) * (z.ofLp ⬝ᵥ (hessianMatrix f xStar *ᵥ z.ofLp))))) +
            ((G₀ + G₁) * (M₃ / 6 + M₄ / 24) ^ 2 / 2) *
              (∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ^ (m + 6) *
                Real.exp (-(1 / 2 : ℝ) *
                  ((1 / 2 : ℝ) * (z.ofLp ⬝ᵥ (hessianMatrix f xStar *ᵥ z.ofLp))))))) * lam) :=
        mul_le_mul_of_nonneg_left (hsum_eq ▸ htri) hE₀.le
    _ = _ := by dsimp only [E₀]; ring

/-- Uniform parameter-dependent multidimensional Laplace expansion for even polynomial weights `W`
of degree `m` and `C^2` parameter-dependent amplitudes `g p`. -/
theorem uniform_laplace_weighted {P : Type*} [TopologicalSpace P]
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} (hf : NondegenerateAssumptions f xStar)
    {T β : ℝ} (hT : 0 < T) (hβ : 0 < β) {K : Set P} (_hK : IsCompact K)
    {W : EuclideanSpace ℝ (Fin d) → ℝ} (hW_cont : Continuous W)
    (hW_even : ∀ z, W (-z) = W z) {m : ℕ} (hW_le : ∀ z, |W z| ≤ ‖z‖ ^ m)
    {g : P → EuclideanSpace ℝ (Fin d) → ℝ} (hg_cont : ∀ p ∈ K, Continuous (g p))
    {B₀ : ℝ} (hB₀ : 0 ≤ B₀)
    (hg_glob : ∀ p ∈ K, ∀ α > 0, ∀ y,
      |W (α ^ (1 / 2 : ℝ) • (y - xStar)) * g p y| ≤ B₀ * α ^ ((m : ℝ) / 2))
    {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) {G₀ G₁ G₂ : ℝ} (hG₀ : 0 ≤ G₀) (hG₁ : 0 ≤ G₁) (hG₂ : 0 ≤ G₂)
    (hg_cd : ∀ p ∈ K, ContDiffOn ℝ 2 (g p) (Metric.ball xStar ρ₀))
    (hg_b0 : ∀ p ∈ K, ∀ y ∈ Metric.ball xStar ρ₀, |g p y| ≤ G₀)
    (hg_b1 : ∀ p ∈ K, ∀ y ∈ Metric.ball xStar ρ₀, ‖fderiv ℝ (g p) y‖ ≤ G₁)
    (hg_b2 : ∀ p ∈ K, ∀ y ∈ Metric.ball xStar ρ₀, ‖fderiv ℝ (fderiv ℝ (g p)) y‖ ≤ G₂) :
    ∃ C > 0, ∀ᶠ lam in 𝓝[>] 0, ∀ p ∈ K,
      |(∫ y, W ((invTemp T β lam) ^ (1 / 2 : ℝ) • (y - xStar)) * g p y *
          Real.exp (-invTemp T β lam * f y)) -
        Real.exp (-invTemp T β lam * f xStar) *
          (invTemp T β lam) ^ (-(d : ℝ) / 2) *
          (∫ z, W z * Real.exp (-(1 / 2 : ℝ) * (z.ofLp ⬝ᵥ (hessianMatrix f xStar *ᵥ z.ofLp)))) *
          g p xStar| ≤
        C * (Real.exp (-invTemp T β lam * f xStar) *
          (invTemp T β lam) ^ (-(d : ℝ) / 2) * lam) := by
  obtain ⟨ρ_f, hρ_f, c_H, hc_H, M₃, hM₃, M₄, hM₄, hquad_low, hD3_le, hf_t4, hf_low⟩ :=
    exists_local_taylor_bounds_f hf
  set r : ℝ := min 1 (min (ρ_f / 2) (ρ₀ / 2))
  have hr : 0 < r := by positivity
  have hr1 : r ≤ 1 := min_le_left _ _
  have hr_f : r < ρ_f :=
    lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (half_lt_self hρ_f)
  have hr_0 : r < ρ₀ :=
    lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (half_lt_self hρ₀)
  obtain ⟨_, C_tail, _, hCt_pos, hout_ev⟩ :=
    uniform_laplace_outer hf.uniqueMin hT hβ hr (m := m) B₀ hB₀
  set I₁ : ℝ := ∫ y, Real.exp (-f y)
  have hI₁_nn : 0 ≤ I₁ := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  set Q : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun z ↦ (1 / 2 : ℝ) * (z.ofLp ⬝ᵥ (hessianMatrix f xStar *ᵥ z.ofLp))
  set C_in : ℝ := (2 * β / T) *
    (G₀ * r⁻¹ ^ 2 * (∫ z, ‖z‖ ^ (m + 2) * Real.exp (-Q z)) +
      (G₂ / 2) * (∫ z, ‖z‖ ^ (m + 2) * Real.exp (-(1 / 2 : ℝ) * Q z)) +
      ((G₀ + G₁) * (M₄ / 24) + G₁ * (M₃ / 6)) *
        (∫ z, ‖z‖ ^ (m + 4) * Real.exp (-(1 / 2 : ℝ) * Q z)) +
      ((G₀ + G₁) * (M₃ / 6 + M₄ / 24) ^ 2 / 2) *
        (∫ z, ‖z‖ ^ (m + 6) * Real.exp (-(1 / 2 : ℝ) * Q z)))
  have hCin_nn : 0 ≤ C_in := by
    dsimp only [C_in]
    have h0 : 0 ≤ ∫ z, ‖z‖ ^ (m + 2) * Real.exp (-Q z) :=
      integral_nonneg fun z ↦ mul_nonneg (pow_nonneg (norm_nonneg z) _) (Real.exp_pos _).le
    have h2 : 0 ≤ ∫ z, ‖z‖ ^ (m + 2) * Real.exp (-(1 / 2 : ℝ) * Q z) :=
      integral_nonneg fun z ↦ mul_nonneg (pow_nonneg (norm_nonneg z) _) (Real.exp_pos _).le
    have h4 : 0 ≤ ∫ z, ‖z‖ ^ (m + 4) * Real.exp (-(1 / 2 : ℝ) * Q z) :=
      integral_nonneg fun z ↦ mul_nonneg (pow_nonneg (norm_nonneg z) _) (Real.exp_pos _).le
    have h6 : 0 ≤ ∫ z, ‖z‖ ^ (m + 6) * Real.exp (-(1 / 2 : ℝ) * Q z) :=
      integral_nonneg fun z ↦ mul_nonneg (pow_nonneg (norm_nonneg z) _) (Real.exp_pos _).le
    positivity
  set C_tot : ℝ := B₀ * Real.exp (f xStar) * I₁ * C_tail + C_in + 1
  refine ⟨C_tot, by positivity, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hout_ev] with lam (hlam : 0 < lam) hout p hp
  set α : ℝ := invTemp T β lam
  have hα : 0 < α := invTemp_pos hT hβ hlam
  set Φ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
    W (α ^ (1 / 2 : ℝ) • (y - xStar)) * g p y * Real.exp (-α * f y)
  have hΦ_cont : Continuous Φ := by
    dsimp only [Φ]
    exact ((hW_cont.comp ((continuous_id.sub continuous_const).const_smul (α ^ (1 / 2 : ℝ)))).mul
      (hg_cont p hp)).mul
      (Real.continuous_exp.comp (hf.uniqueMin.basic.contDiff.continuous.const_mul (-α)))
  have hint_Φ : Integrable Φ := by
    refine ((hf.uniqueMin.basic.integrable_exp α hα).const_mul (B₀ * α ^ ((m : ℝ) / 2))).mono'
      hΦ_cont.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (hg_glob p hp α hα y) (Real.exp_pos _).le
  have hout_bd := hout W (g p) (hg_glob p hp) hΦ_cont
  have hin_bd := uniform_laplace_inner hf hT hβ hr hr1 hr_f hr_0 hc_H hM₃ hM₄ hG₀ hG₁ hG₂
    hquad_low hD3_le hf_t4 hf_low hW_cont hW_even hW_le (hg_cont p hp) (hg_cd p hp)
    (hg_b0 p hp) (hg_b1 p hp) (hg_b2 p hp) hB₀ (hg_glob p hp) hlam
  set E₀ : ℝ := Real.exp (-α * f xStar) * α ^ (-(d : ℝ) / 2)
  have hE₀ : 0 < E₀ := by positivity
  have htot_split : (∫ y, Φ y) -
        Real.exp (-invTemp T β lam * f xStar) * (invTemp T β lam) ^ (-(d : ℝ) / 2) *
          (∫ z, W z * Real.exp (-(1 / 2 : ℝ) * (z.ofLp ⬝ᵥ (hessianMatrix f xStar *ᵥ z.ofLp)))) *
          g p xStar =
      ((∫ y in Metric.closedBall xStar r, Φ y) -
        E₀ * ((∫ z, W z *
          Real.exp (-(1 / 2 : ℝ) * (z.ofLp ⬝ᵥ (hessianMatrix f xStar *ᵥ z.ofLp)))) * g p xStar)) +
        (∫ y in (Metric.closedBall xStar r)ᶜ, Φ y) := by
    rw [← integral_add_compl (isClosed_closedBall (x := xStar) (ε := r)).measurableSet hint_Φ]
    dsimp only [E₀, α]; ring
  rw [htot_split]
  have htri := (abs_add_le _ _).trans (add_le_add hin_bd hout_bd)
  calc |((∫ y in Metric.closedBall xStar r, Φ y) -
          E₀ * ((∫ z, W z *
            Real.exp (-(1 / 2 : ℝ) * (z.ofLp ⬝ᵥ (hessianMatrix f xStar *ᵥ z.ofLp)))) * g p xStar)) +
        (∫ y in (Metric.closedBall xStar r)ᶜ, Φ y)|
      ≤ (B₀ * Real.exp (f xStar) * I₁ * C_tail + C_in) * (E₀ * lam) := by
        dsimp only [C_in, Q, E₀, I₁, α] at htri ⊢; linarith
    _ ≤ C_tot * (E₀ * lam) := by
        have hle_tot : B₀ * Real.exp (f xStar) * I₁ * C_tail + C_in ≤ C_tot := by
          dsimp only [C_tot]; linarith
        nlinarith [mul_pos hE₀ hlam]

end LaplaceHelpers

end Papers.arxiv_2605_24485

end
