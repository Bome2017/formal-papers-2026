/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiantian Zhou, Yutian Lei, "Distribution
   solutions of a static dispersion Schrödinger equation", arXiv:2607.05919,
   https://arxiv.org/abs/2607.05919. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_05919/README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.MeasureTheory.Integral.Dilation

/-!
# Smooth Radial Cutoff Functions for `arXiv:2607.05919`

This module constructs the smooth radial cutoff $\zeta \in C_0^\infty(\mathbb{R}^3)$ with
$\zeta \equiv 1$ on $\overline{B_1(0)}$ and $\zeta \equiv 0$ outside $B_2(0)$, together with its
rescaled family $\zeta_R(x) = \zeta(x/R)$ (`20236.tex`, §2, lines 543–590), pointwise bounds,
gradient and Laplacian scaling laws, and $L^3(\mathbb{R}^3)$ estimates.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_05919

open InnerProductSpace Laplacian MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff ENNReal Gradient RealInnerProductSpace

private def cutoffUnitBump : ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)) :=
  { rIn := 1
    rOut := 2
    rIn_pos := one_pos
    rIn_lt_rOut := one_lt_two }

/-- Smooth radial cutoff function $\zeta(x)$ on $\mathbb{R}^3$ with $\zeta = 1$ on
$\overline{B_1(0)}$ and $\zeta = 0$ outside $B_2(0)$. -/
def cutoffUnit (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  cutoffUnitBump x

/-- Rescaled smooth radial cutoff $\zeta_R(x) = \zeta(x/R)$ on $\mathbb{R}^3$. -/
def cutoffRadius (R : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  cutoffUnit (R⁻¹ • x)

theorem cutoffRadius_def (R : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    cutoffRadius R x = cutoffUnit (R⁻¹ • x) := by
  rw [cutoffRadius]

private lemma cutoffUnit_fun :
    cutoffUnit = fun x : EuclideanSpace ℝ (Fin 3) ↦ (cutoffUnitBump x : ℝ) :=
  funext fun x ↦ by rw [cutoffUnit]

private lemma cutoffRadius_fun (R : ℝ) :
    cutoffRadius R = fun x ↦ cutoffUnit (R⁻¹ • x) :=
  funext (cutoffRadius_def R)

theorem contDiff_cutoffUnit : ContDiff ℝ (⊤ : ℕ∞) cutoffUnit := by
  rw [cutoffUnit_fun]
  convert cutoffUnitBump.contDiff (n := (⊤ : ℕ∞))

theorem hasCompactSupport_cutoffUnit : HasCompactSupport cutoffUnit := by
  rw [cutoffUnit_fun]
  convert cutoffUnitBump.hasCompactSupport

theorem cutoffUnit_nonneg (x : EuclideanSpace ℝ (Fin 3)) : 0 ≤ cutoffUnit x := by
  rw [cutoffUnit]
  exact cutoffUnitBump.nonneg

theorem cutoffUnit_le_one (x : EuclideanSpace ℝ (Fin 3)) : cutoffUnit x ≤ 1 := by
  rw [cutoffUnit]
  exact cutoffUnitBump.le_one

theorem cutoffUnit_eq_one_of_norm_le {x : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ ≤ 1) :
    cutoffUnit x = 1 := by
  rw [cutoffUnit]
  exact cutoffUnitBump.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hx)

theorem cutoffUnit_eq_zero_of_le_norm {x : EuclideanSpace ℝ (Fin 3)} (hx : 2 ≤ ‖x‖) :
    cutoffUnit x = 0 := by
  rw [cutoffUnit]
  exact cutoffUnitBump.zero_of_le_dist (by simpa [cutoffUnitBump, dist_zero_right] using hx)

theorem contDiff_cutoffRadius (R : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (cutoffRadius R) := by
  rw [cutoffRadius_fun]
  exact contDiff_cutoffUnit.comp ((contDiff_const (c := R⁻¹)).smul contDiff_id)

theorem hasCompactSupport_cutoffRadius {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (cutoffRadius R) := by
  have hsub : tsupport (cutoffRadius R) ⊆ closedBall (0 : EuclideanSpace ℝ (Fin 3)) (2 * R) := by
    refine closure_minimal (fun x hx ↦ ?_) isClosed_closedBall
    rw [Function.mem_support, cutoffRadius_def] at hx
    by_contra hnot
    simp only [mem_closedBall, dist_zero_right, not_le] at hnot
    have hnorm : 2 ≤ ‖R⁻¹ • x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), ← div_eq_inv_mul, le_div_iff₀ hR]
      exact hnot.le
    exact hx (cutoffUnit_eq_zero_of_le_norm hnorm)
  exact HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2 * R))
    (subset_closure.trans hsub)

theorem cutoffRadius_nonneg (R : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : 0 ≤ cutoffRadius R x := by
  rw [cutoffRadius_def]
  exact cutoffUnit_nonneg _

theorem cutoffRadius_le_one (R : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : cutoffRadius R x ≤ 1 := by
  rw [cutoffRadius_def]
  exact cutoffUnit_le_one _

theorem cutoffRadius_eq_one_of_norm_le {R : ℝ} (hR : 0 < R) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : ‖x‖ ≤ R) : cutoffRadius R x = 1 := by
  rw [cutoffRadius_def]
  refine cutoffUnit_eq_one_of_norm_le ?_
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), ← div_eq_inv_mul, div_le_one hR]
  exact hx

theorem cutoffRadius_eq_zero_of_le_norm {R : ℝ} (hR : 0 < R) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : 2 * R ≤ ‖x‖) : cutoffRadius R x = 0 := by
  rw [cutoffRadius_def]
  refine cutoffUnit_eq_zero_of_le_norm ?_
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), ← div_eq_inv_mul, le_div_iff₀ hR]
  exact hx

theorem gradient_cutoffRadius (R : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    ∇ (cutoffRadius R) x = R⁻¹ • ∇ cutoffUnit (R⁻¹ • x) := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_gradient_left, real_inner_smul_left, inner_gradient_left]
  have hf1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ R⁻¹ • y)
      (R⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) x :=
    (hasFDerivAt_id x).const_smul R⁻¹
  have hf2 : HasFDerivAt cutoffUnit (fderiv ℝ cutoffUnit (R⁻¹ • x)) (R⁻¹ • x) :=
    (contDiff_cutoffUnit.differentiable (by simp) _).hasFDerivAt
  have hcomp : HasFDerivAt (cutoffRadius R)
      ((fderiv ℝ cutoffUnit (R⁻¹ • x)).comp
        (R⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)))) x := by
    rw [cutoffRadius_fun]
    exact hf2.comp x hf1
  rw [hcomp.fderiv]
  simp [smul_eq_mul]

theorem laplacian_cutoffRadius (R : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    Δ (cutoffRadius R) x = (R⁻¹) ^ 2 * Δ cutoffUnit (R⁻¹ • x) := by
  have h := congr_fun (TauCeti.laplacian_comp_smul_right R⁻¹ cutoffUnit) x
  rw [cutoffRadius_fun]
  simpa [smul_eq_mul] using h

theorem gradient_cutoffRadius_eq_zero_of_norm_lt {R : ℝ} (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ < R) : ∇ (cutoffRadius R) x = 0 := by
  have hball : cutoffRadius R =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
    filter_upwards [(isOpen_ball (x := (0 : EuclideanSpace ℝ (Fin 3))) (ε := R)).mem_nhds
      (mem_ball_zero_iff.mpr hx)] with y hy
    exact cutoffRadius_eq_one_of_norm_le hR (mem_ball_zero_iff.mp hy).le
  have hf : fderiv ℝ (cutoffRadius R) x = 0 := by rw [hball.fderiv_eq]; simp
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_gradient_left, hf]; simp

theorem laplacian_cutoffRadius_eq_zero_of_norm_lt {R : ℝ} (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ < R) : Δ (cutoffRadius R) x = 0 := by
  have hball : cutoffRadius R =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
    filter_upwards [(isOpen_ball (x := (0 : EuclideanSpace ℝ (Fin 3))) (ε := R)).mem_nhds
      (mem_ball_zero_iff.mpr hx)] with y hy
    exact cutoffRadius_eq_one_of_norm_le hR (mem_ball_zero_iff.mp hy).le
  rw [(laplacian_congr_nhds hball).self_of_nhds,
    laplacian_const (E := EuclideanSpace ℝ (Fin 3)) (c := (1 : ℝ)), Pi.zero_apply]

theorem gradient_cutoffRadius_eq_zero_of_two_mul_lt_norm {R : ℝ} (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : 2 * R < ‖x‖) : ∇ (cutoffRadius R) x = 0 := by
  have hset : IsOpen {y : EuclideanSpace ℝ (Fin 3) | 2 * R < ‖y‖} :=
    isOpen_lt continuous_const continuous_norm
  have hball : cutoffRadius R =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hset.mem_nhds hx] with y hy
    exact cutoffRadius_eq_zero_of_le_norm hR (le_of_lt hy)
  have hf : fderiv ℝ (cutoffRadius R) x = 0 := by rw [hball.fderiv_eq]; simp
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_gradient_left, hf]; simp

theorem laplacian_cutoffRadius_eq_zero_of_two_mul_lt_norm {R : ℝ} (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : 2 * R < ‖x‖) : Δ (cutoffRadius R) x = 0 := by
  have hset : IsOpen {y : EuclideanSpace ℝ (Fin 3) | 2 * R < ‖y‖} :=
    isOpen_lt continuous_const continuous_norm
  have hball : cutoffRadius R =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hset.mem_nhds hx] with y hy
    exact cutoffRadius_eq_zero_of_le_norm hR (le_of_lt hy)
  rw [(laplacian_congr_nhds hball).self_of_nhds,
    laplacian_const (E := EuclideanSpace ℝ (Fin 3)) (c := (0 : ℝ)), Pi.zero_apply]

theorem continuous_gradient_of_contDiff {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) : Continuous (∇ f) := by
  have hc : Continuous fun x ↦
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm (fderiv ℝ f x) :=
    (LinearIsometryEquiv.continuous _).comp (hf.continuous_fderiv (by simp))
  have heq : ∇ f = fun x ↦
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm (fderiv ℝ f x) := by
    ext x i
    have htd : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))) (∇ f x) = fderiv ℝ f x :=
      toDual_gradient (𝕜 := ℝ) (f := f)
    rw [← htd, LinearIsometryEquiv.symm_apply_apply]
  rw [heq]
  exact hc

theorem continuous_gradient_cutoffUnit : Continuous (∇ cutoffUnit) :=
  continuous_gradient_of_contDiff contDiff_cutoffUnit

theorem continuous_laplacian_cutoffUnit : Continuous (Δ cutoffUnit) :=
  (contDiff_cutoffUnit.of_le (by simp)).continuous_laplacian

theorem hasCompactSupport_gradient_cutoffUnit : HasCompactSupport (∇ cutoffUnit) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 2) fun x hx ↦ ?_
  rw [Function.mem_support] at hx
  by_contra hnot
  simp only [mem_closedBall, dist_zero_right, not_le] at hnot
  have hset : IsOpen {y : EuclideanSpace ℝ (Fin 3) | 2 < ‖y‖} :=
    isOpen_lt continuous_const continuous_norm
  have h0 : cutoffUnit =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
    Filter.mem_of_superset (hset.mem_nhds hnot) fun y hy ↦ cutoffUnit_eq_zero_of_le_norm hy.le
  have hf : fderiv ℝ cutoffUnit x = 0 := by rw [h0.fderiv_eq]; simp
  exact hx (ext_inner_right ℝ fun v ↦ by rw [inner_gradient_left, hf]; simp)

theorem exists_bound_gradient_cutoffUnit :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : EuclideanSpace ℝ (Fin 3), ‖∇ cutoffUnit x‖ ≤ C := by
  obtain ⟨C, hC⟩ := continuous_gradient_cutoffUnit.norm.bounded_above_of_compact_support
    hasCompactSupport_gradient_cutoffUnit.norm
  refine ⟨max C (0 : ℝ), le_max_right _ _, fun x ↦ ?_⟩
  have hx := hC x
  rw [Real.norm_of_nonneg (norm_nonneg _)] at hx
  exact hx.trans (le_max_left C (0 : ℝ))

theorem exists_bound_laplacian_cutoffUnit :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : EuclideanSpace ℝ (Fin 3), |Δ cutoffUnit x| ≤ C := by
  have hsupp : HasCompactSupport (Δ cutoffUnit) := hasCompactSupport_cutoffUnit.laplacian
  obtain ⟨C, hC⟩ := continuous_laplacian_cutoffUnit.norm.bounded_above_of_compact_support hsupp.norm
  refine ⟨max C (0 : ℝ), le_max_right _ _, fun x ↦ ?_⟩
  have hx := hC x
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs] at hx
  exact hx.trans (le_max_left C (0 : ℝ))

theorem memLp_three_gradient_cutoffUnit : MemLp (∇ cutoffUnit) 3 volume :=
  continuous_gradient_cutoffUnit.memLp_of_hasCompactSupport hasCompactSupport_gradient_cutoffUnit

theorem memLp_three_laplacian_cutoffUnit : MemLp (Δ cutoffUnit) 3 volume :=
  continuous_laplacian_cutoffUnit.memLp_of_hasCompactSupport hasCompactSupport_cutoffUnit.laplacian

private lemma eLpNorm_comp_inv_smul_three {F : Type*} [NormedAddCommGroup F]
    {g : EuclideanSpace ℝ (Fin 3) → F} (hg : AEStronglyMeasurable g volume) {R : ℝ}
    (hg_comp : AEStronglyMeasurable (fun x ↦ g (R⁻¹ • x)) volume) (hR : 0 < R) :
    eLpNorm (fun x ↦ g (R⁻¹ • x)) 3 (volume : Measure (EuclideanSpace ℝ (Fin 3))) =
      ENNReal.ofReal R * eLpNorm g 3 volume := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hg_comp,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hg]
  simp only [ENNReal.toReal_ofNat, one_div]
  have hlin := Measure.lintegral_comp_smul
    (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖g x‖ₑ ^ (3 : ℝ)) (inv_ne_zero hR.ne')
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin 3))))
  simp only [finrank_euclideanSpace_fin, inv_pow, abs_of_pos (pow_pos hR 3), inv_inv] at hlin
  rw [hlin, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  have hpow : (ENNReal.ofReal (R ^ 3)) ^ (3 : ℝ)⁻¹ = ENNReal.ofReal R := by
    rw [ENNReal.ofReal_rpow_of_pos (pow_pos hR 3), ← Real.rpow_natCast R 3,
      ← Real.rpow_mul hR.le, show ((3 : ℕ) : ℝ) * (3 : ℝ)⁻¹ = 1 by norm_num, Real.rpow_one]
  rw [hpow]

theorem eLpNorm_three_gradient_cutoffRadius {R : ℝ} (hR : 0 < R) :
    eLpNorm (∇ (cutoffRadius R)) 3 volume = eLpNorm (∇ cutoffUnit) 3 volume := by
  have heq : ∇ (cutoffRadius R) = R⁻¹ • (fun x ↦ ∇ cutoffUnit (R⁻¹ • x)) := by
    ext x i; simp [gradient_cutoffRadius]
  have hc_smul : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ R⁻¹ • x) :=
    continuous_id.const_smul R⁻¹
  have hm_comp : AEStronglyMeasurable (fun x ↦ ∇ cutoffUnit (R⁻¹ • x)) volume :=
    (continuous_gradient_cutoffUnit.comp hc_smul).aestronglyMeasurable
  rw [heq, eLpNorm_const_smul,
    eLpNorm_comp_inv_smul_three continuous_gradient_cutoffUnit.aestronglyMeasurable hm_comp hR,
    Real.eNorm_eq_ofReal_abs, abs_of_pos (inv_pos.mpr hR), ← mul_assoc,
    ← ENNReal.ofReal_mul (inv_pos.mpr hR).le, inv_mul_cancel₀ hR.ne', ENNReal.ofReal_one, one_mul]

theorem eLpNorm_three_laplacian_cutoffRadius {R : ℝ} (hR : 0 < R) :
    eLpNorm (Δ (cutoffRadius R)) 3 volume =
      ENNReal.ofReal R⁻¹ * eLpNorm (Δ cutoffUnit) 3 volume := by
  have heq : Δ (cutoffRadius R) = (R⁻¹ ^ 2) • (fun x ↦ Δ cutoffUnit (R⁻¹ • x)) := by
    ext x; simp [laplacian_cutoffRadius]
  have hc_smul : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ R⁻¹ • x) :=
    continuous_id.const_smul R⁻¹
  have hm_comp : AEStronglyMeasurable (fun x ↦ Δ cutoffUnit (R⁻¹ • x)) volume :=
    (continuous_laplacian_cutoffUnit.comp hc_smul).aestronglyMeasurable
  rw [heq, eLpNorm_const_smul,
    eLpNorm_comp_inv_smul_three continuous_laplacian_cutoffUnit.aestronglyMeasurable hm_comp hR,
    Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _), ← mul_assoc,
    ← ENNReal.ofReal_mul (sq_nonneg _), show R⁻¹ ^ 2 * R = R⁻¹ by field_simp [hR.ne']]

end Papers.arxiv_2607_05919

end
