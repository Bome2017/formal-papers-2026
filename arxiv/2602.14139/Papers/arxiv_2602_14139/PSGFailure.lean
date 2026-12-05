/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhihan Zhu, Yanhao Zhang, Yong Xia,
   "Subgradient Gliding Method for Nonsmooth Convex Optimization", arXiv:2602.14139,
   https://arxiv.org/abs/2602.14139. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_14139.Defs
public import Papers.arxiv_2602_14139.Examples
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# One-Step Failure of the Classical Projected Subgradient Method

Formalizes Section 2 (`\label{thm2.1}`, lines 330--455, Figure `fig13.png`)
of Zhu--Zhang--Xia (*Subgradient Gliding Method for Nonsmooth Convex Optimization*,
`arXiv:2602.14139`, `Subgradient_Gliding.tex`) under standard Lean
axioms: boundary projection (`projSubgradStep_mem_frontier_of_notMem_interior`), convex Example 1
(`thm2_1_one_step_psg_failure`, `thm2_1_tendsto_one`), and strongly convex Example 3
(`thm2_2_prob_eq`, `thm2_2_one_step_psg_failure`, `thm2_2_tendsto_one`).

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open BigOperators Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Real Topology

namespace Papers.arxiv_2602_14139

/-! ### 1. Metric projection onto boundary when the unprojected step leaves the interior -/

section MetricProjBoundary

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- If `X` is closed and convex and `y ∉ interior X`, then `Optimization.metricProj X y ∉
interior X`. -/
theorem metricProj_notMem_interior_of_notMem_interior {X : Set H} (hclosed : IsClosed X)
    (hconv : Convex ℝ X) {y : H} (hy : y ∉ interior X) :
    Optimization.metricProj X y ∉ interior X := by
  by_cases hy_mem : y ∈ X
  · simpa [Optimization.metricProj_eq_self hy_mem] using hy
  · intro hp_int; set p := Optimization.metricProj X y
    have hp_mem : p ∈ X := interior_subset hp_int
    have hnorm_pos : 0 < ‖y - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hy_mem (h ▸ hp_mem))
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp_int)
    set t : ℝ := ε / (2 * ‖y - p‖)
    have hz_ball : p + t • (y - p) ∈ Metric.ball p ε := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity : 0 ≤ t),
        show t * ‖y - p‖ = ε / 2 by dsimp [t]; field_simp]; linarith
    have hpos : 0 < ⟪y - p, (p + t • (y - p)) - p⟫_ℝ := by
      rw [add_sub_cancel_left, real_inner_smul_right, real_inner_self_eq_norm_sq]; positivity
    linarith [Optimization.inner_sub_metricProj_le_zero ⟨p, hp_mem⟩ hclosed hconv y
      (hball hz_ball)]

/-- If `X` is closed and convex and `y ∉ X`, then `Optimization.metricProj X y ∉ interior X`. -/
theorem metricProj_notMem_interior_of_notMem {X : Set H} (hclosed : IsClosed X)
    (hconv : Convex ℝ X) {y : H} (hy : y ∉ X) :
    Optimization.metricProj X y ∉ interior X :=
  metricProj_notMem_interior_of_notMem_interior hclosed hconv fun h ↦ hy (interior_subset h)

/-- If `X` is nonempty, closed, and convex and `x - α • g ∉ interior X`, then
`Optimization.projSubgradStep X α g x` lies in `X \ interior X`. -/
theorem projSubgradStep_mem_frontier_of_notMem_interior {X : Set H} (hne : X.Nonempty)
    (hclosed : IsClosed X) (hconv : Convex ℝ X) {α : ℝ} {g x : H}
    (hy : x - α • g ∉ interior X) :
    Optimization.projSubgradStep X α g x ∈ X ∧
      Optimization.projSubgradStep X α g x ∉ interior X := by
  rw [Optimization.projSubgradStep_def]; exact ⟨Optimization.metricProj_mem hne hclosed hconv _,
    metricProj_notMem_interior_of_notMem_interior hclosed hconv hy⟩

end MetricProjBoundary

/-! ### 2. Convex one-step PSG failure on Example 1 -/

private lemma real_ge_of_ofReal_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (hs : μ s ≠ ⊤) {r : ℝ} (h : ENNReal.ofReal r ≤ μ s) : r ≤ μ.real s := by
  rcases le_total r 0 with hneg | hnn
  · exact hneg.trans measureReal_nonneg
  · simpa [Measure.real_def, ENNReal.toReal_ofReal hnn] using ENNReal.toReal_mono hs h

private lemma pos_quad_of_ne_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) : 0 < a * x 0 ^ 2 + b * x 1 ^ 2 := by
  by_contra hle; push Not at hle
  have h0 := mul_nonneg ha.le (sq_nonneg (x 0)); have h1 := mul_nonneg hb.le (sq_nonneg (x 1))
  have hx0 : x 0 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp (by linarith)).resolve_left ha.ne')
  have hx1 : x 1 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp (by linarith)).resolve_left hb.ne')
  exact hx (by ext i; fin_cases i <;> simp [hx0, hx1])

section Theorem2_1

/-- Uniform probability measure on the open ellipsoid `interior (example1Set r k₁ k₂)`. -/
def uniformEllipsoidProb (r k₁ k₂ : ℝ) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (volume (interior (example1Set r k₁ k₂)))⁻¹ •
    volume.restrict (interior (example1Set r k₁ k₂))

theorem uniformEllipsoidProb_def (r k₁ k₂ : ℝ) :
    uniformEllipsoidProb r k₁ k₂ = (volume (interior (example1Set r k₁ k₂)))⁻¹ •
      volume.restrict (interior (example1Set r k₁ k₂)) := by rfl

/-- Evaluation of `uniformEllipsoidProb` on any subset `s`. -/
theorem uniformEllipsoidProb_apply (r k₁ k₂ : ℝ) (s : Set (EuclideanSpace ℝ (Fin 2))) :
    uniformEllipsoidProb r k₁ k₂ s = (volume (interior (example1Set r k₁ k₂)))⁻¹ *
      volume (s ∩ interior (example1Set r k₁ k₂)) := by
  rw [uniformEllipsoidProb_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.restrict_apply' isOpen_interior.measurableSet]

private def ellipsoidScaleCLE (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := WithLp.toLp 2 ![a * x 0, b * x 1]
  invFun y := WithLp.toLp 2 ![a⁻¹ * y 0, b⁻¹ * y 1]
  map_add' _ _ := by ext i; fin_cases i <;> simp <;> ring
  map_smul' _ _ := by ext i; fin_cases i <;> simp <;> ring
  left_inv _ := by ext i; fin_cases i <;> simp [ha, hb]
  right_inv _ := by ext i; fin_cases i <;> simp [ha, hb]
  continuous_toFun := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
    fin_cases i <;> exact continuous_const.mul (PiLp.continuous_apply 2 _ _))
  continuous_invFun := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
    fin_cases i <;> exact continuous_const.mul (PiLp.continuous_apply 2 _ _))

private lemma ellipsoidScaleCLE_apply_zero (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
    (x : EuclideanSpace ℝ (Fin 2)) : ellipsoidScaleCLE a b ha hb x 0 = a * x 0 := rfl

private lemma ellipsoidScaleCLE_apply_one (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
    (x : EuclideanSpace ℝ (Fin 2)) : ellipsoidScaleCLE a b ha hb x 1 = b * x 1 := rfl

private lemma volume_preimage_ellipsoidScaleCLE (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
    (s : Set (EuclideanSpace ℝ (Fin 2))) :
    volume (ellipsoidScaleCLE a b ha hb ⁻¹' s) = ENNReal.ofReal |(a * b)⁻¹| * volume s := by
  rw [Measure.addHaar_preimage_continuousLinearEquiv volume (ellipsoidScaleCLE a b ha hb)]
  congr 3; let E := EuclideanSpace ℝ (Fin 2)
  let bas := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hdet : LinearMap.det
      (((ellipsoidScaleCLE a b ha hb).symm : E ≃ₗ[ℝ] E) : E →ₗ[ℝ] E) = (a * b)⁻¹ := by
    rw [← LinearMap.det_toMatrix bas, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, bas, ellipsoidScaleCLE, mul_comm]
  convert hdet

private def example1ScaleCLE {r k₁ k₂ : ℝ} (hr : 0 < r) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ellipsoidScaleCLE (Real.sqrt (k₁ / r)) (Real.sqrt (k₂ / r))
    (Real.sqrt_pos.mpr (by positivity)).ne' (Real.sqrt_pos.mpr (by positivity)).ne'

private lemma example1ScaleCLE_preimage_ball {r k₁ k₂ : ℝ} (hr : 0 < r) (hk₁ : 0 < k₁)
    (hk₂ : 0 < k₂) :
    example1ScaleCLE hr hk₁ hk₂ ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 =
      interior (example1Set r k₁ k₂) := by
  ext x
  simp only [mem_preimage, Metric.mem_ball, dist_zero_right, mem_interior_example1Set_iff hk₁]
  have hsq : ‖example1ScaleCLE hr hk₁ hk₂ x‖ ^ 2 = (k₁ * x 0 ^ 2 + k₂ * x 1 ^ 2) / r := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; dsimp [example1ScaleCLE]
    rw [ellipsoidScaleCLE_apply_zero, ellipsoidScaleCLE_apply_one, mul_pow, mul_pow,
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; field_simp [hr.ne']
  rw [← pow_lt_pow_iff_left₀ (norm_nonneg _) zero_le_one two_ne_zero, hsq, one_pow, div_lt_one hr]

/-- Lebesgue volume of `interior (example1Set r k₁ k₂)` is `√(r / k₁) * √(r / k₂) * π`. -/
theorem volume_interior_example1Set {r k₁ k₂ : ℝ} (hr : 0 < r) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    volume (interior (example1Set r k₁ k₂)) =
      ENNReal.ofReal (Real.sqrt (r / k₁) * Real.sqrt (r / k₂) * Real.pi) := by
  rw [← example1ScaleCLE_preimage_ball hr hk₁ hk₂]; dsimp [example1ScaleCLE]
  rw [volume_preimage_ellipsoidScaleCLE, EuclideanSpace.volume_ball_fin_two, ENNReal.ofReal_one,
    one_pow, one_mul, ← ENNReal.ofReal_mul (abs_nonneg _),
    abs_of_pos (inv_pos.mpr (by positivity)), mul_inv, ← Real.sqrt_inv, ← Real.sqrt_inv,
    inv_div, inv_div]

/-- `uniformEllipsoidProb r k₁ k₂` is a probability measure whenever `r, k₁, k₂ > 0`. -/
theorem isProbabilityMeasure_uniformEllipsoidProb {r k₁ k₂ : ℝ} (hr : 0 < r) (hk₁ : 0 < k₁)
    (hk₂ : 0 < k₂) : IsProbabilityMeasure (uniformEllipsoidProb r k₁ k₂) := by
  rw [isProbabilityMeasure_iff, uniformEllipsoidProb_apply, univ_inter,
    volume_interior_example1Set hr hk₁ hk₂]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top

private lemma uniformEllipsoidProb_preimage_subset_ball {r k₁ k₂ : ℝ} (hr : 0 < r) (hk₁ : 0 < k₁)
    (hk₂ : 0 < k₂) {W : Set (EuclideanSpace ℝ (Fin 2))}
    (hW : W ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    uniformEllipsoidProb r k₁ k₂ (example1ScaleCLE hr hk₁ hk₂ ⁻¹' W) =
      (ENNReal.ofReal Real.pi)⁻¹ * volume W := by
  have hc0 : ENNReal.ofReal |(Real.sqrt (k₁ / r) * Real.sqrt (k₂ / r))⁻¹| ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  rw [uniformEllipsoidProb_apply, ← example1ScaleCLE_preimage_ball hr hk₁ hk₂, ← preimage_inter,
    inter_eq_left.mpr hW]; dsimp [example1ScaleCLE]
  rw [volume_preimage_ellipsoidScaleCLE, volume_preimage_ellipsoidScaleCLE,
    EuclideanSpace.volume_ball_fin_two, ENNReal.ofReal_one, one_pow, one_mul,
    ENNReal.mul_inv (Or.inl hc0) (Or.inl ENNReal.ofReal_ne_top), mul_assoc,
    mul_left_comm (ENNReal.ofReal Real.pi)⁻¹, ← mul_assoc,
    ENNReal.inv_mul_cancel hc0 ENNReal.ofReal_ne_top, one_mul]

/-- For both normalized and adaptive step-size rules, step 1 reduces to `R / ‖g 1‖`. -/
theorem example1_step1_stepsize_eq (R a : ℝ) (g : ℕ → EuclideanSpace ℝ (Fin 2)) :
    normSubgradStep R g 1 = R / ‖g 1‖ ∧ adaptiveSubgradStep R a g 1 = R / ‖g 1‖ :=
  ⟨by rw [normSubgradStep_def, Nat.cast_one, Real.sqrt_one, mul_one],
   by rw [adaptiveSubgradStep_def, adaptiveSubgradG_one, Nat.cast_one, Real.one_rpow, mul_one]⟩

/-- On `interior (example1Set r k₁ k₂) \ {0}` with `k₁, k₂ > 0`, `example1Grad r k₁ k₂ x ≠ 0`. -/
theorem example1_grad_ne_zero {r k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    {x : EuclideanSpace ℝ (Fin 2)} (hx_int : x ∈ interior (example1Set r k₁ k₂)) (hx : x ≠ 0) :
    example1Grad r k₁ k₂ x ≠ 0 := by
  have hden : 0 < Real.sqrt (r - k₁ * x 0 ^ 2 - k₂ * x 1 ^ 2) :=
    Real.sqrt_pos.mpr (by linarith [(mem_interior_example1Set_iff hk₁).mp hx_int])
  intro hg; have h0 := congrArg (· 0) hg; have h1 := congrArg (· 1) hg
  simp only [example1Grad_apply_zero, example1Grad_apply_one, PiLp.zero_apply, div_eq_zero_iff,
    mul_eq_zero] at h0 h1
  exact hx (by ext i; fin_cases i <;> simp [(h0.resolve_right hden.ne').resolve_left hk₁.ne',
    (h1.resolve_right hden.ne').resolve_left hk₂.ne'])

/-- Exact quadratic-form value at the unprojected step-1 iterate on Example 1. -/
theorem example1_step1_unproj_formula {r k₁ k₂ : ℝ} (hr : 0 < r) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    {x₁ : EuclideanSpace ℝ (Fin 2)} (hx_int : x₁ ∈ interior (example1Set r k₁ k₂))
    (hx_ne : x₁ ≠ 0) :
    let ρ := k₂ / k₁; let g₁ := example1Grad r k₁ k₂ x₁
    let y₂ := x₁ - (Real.sqrt (r / k₁) / ‖g₁‖) • g₁
    k₁ * y₂ 0 ^ 2 + k₂ * y₂ 1 ^ 2 = k₁ * x₁ 0 ^ 2 + ρ * k₁ * x₁ 1 ^ 2 +
      (r * x₁ 0 ^ 2 + r * ρ ^ 3 * x₁ 1 ^ 2) / (x₁ 0 ^ 2 + ρ ^ 2 * x₁ 1 ^ 2) -
      2 * Real.sqrt (r * k₁ * (x₁ 0 ^ 2 + ρ ^ 2 * x₁ 1 ^ 2)) := by
  intro ρ g₁ y₂
  have hk₂_eq : k₂ = ρ * k₁ := by dsimp [ρ]; field_simp [hk₁.ne']
  set D := Real.sqrt (r - k₁ * x₁ 0 ^ 2 - k₂ * x₁ 1 ^ 2)
  have hden : 0 < D :=
    Real.sqrt_pos.mpr (by linarith [(mem_interior_example1Set_iff hk₁).mp hx_int])
  have hqp : 0 < x₁ 0 ^ 2 + ρ ^ 2 * x₁ 1 ^ 2 := by
    simpa using pos_quad_of_ne_zero one_pos (sq_pos_of_pos (div_pos hk₂ hk₁)) hx_ne
  set S := Real.sqrt (x₁ 0 ^ 2 + ρ ^ 2 * x₁ 1 ^ 2)
  have hS_pos : 0 < S := Real.sqrt_pos.mpr hqp
  have hS_sq : S ^ 2 = x₁ 0 ^ 2 + ρ ^ 2 * x₁ 1 ^ 2 := Real.sq_sqrt hqp.le
  have hg0 : g₁ 0 = k₁ * x₁ 0 / D := example1Grad_apply_zero r k₁ k₂ x₁
  have hg1 : g₁ 1 = k₂ * x₁ 1 / D := example1Grad_apply_one r k₁ k₂ x₁
  have hnorm : ‖g₁‖ = k₁ * S / D := by
    rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
      hg0, hg1, hk₂_eq, show (k₁ * x₁ 0 / D) ^ 2 + (ρ * k₁ * x₁ 1 / D) ^ 2 =
        (k₁ * S / D) ^ 2 by simp only [div_pow, mul_pow, hS_sq]; ring,
      Real.sqrt_sq (by positivity)]
  have hy0 : y₂ 0 = x₁ 0 - Real.sqrt (r / k₁) * x₁ 0 / S := by
    simp [y₂, hg0, hnorm]; field_simp [hk₁.ne', hS_pos.ne', hden.ne']
  have hy1 : y₂ 1 = x₁ 1 - Real.sqrt (r / k₁) * (ρ * x₁ 1) / S := by
    simp [y₂, hg1, hk₂_eq, hnorm]; field_simp [hk₁.ne', hS_pos.ne', hden.ne']
  have hsqrt_k : Real.sqrt (r * k₁) = k₁ * Real.sqrt (r / k₁) := by
    rw [show r * k₁ = k₁ ^ 2 * (r / k₁) by field_simp [hk₁.ne'], Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq hk₁.le]
  have hk₁_r : k₁ * Real.sqrt (r / k₁) ^ 2 = r := by
    rw [Real.sq_sqrt (by positivity)]; field_simp [hk₁.ne']
  rw [hy0, hy1, hk₂_eq, Real.sqrt_mul (by positivity),
    show Real.sqrt (x₁ 0 ^ 2 + ρ ^ 2 * x₁ 1 ^ 2) = S from rfl, hsqrt_k, ← hS_sq]
  field_simp [hS_pos.ne']
  linear_combination (2 * k₁ * Real.sqrt (r / k₁) * S) * hS_sq +
    (x₁ 0 ^ 2 + ρ ^ 3 * x₁ 1 ^ 2) * hk₁_r

/-- Whenever the unprojected step `x₁ - α • g₁` leaves `interior (example1Set r k₁ k₂)`, the
projected step `Optimization.projSubgradStep (example1Set r k₁ k₂) α g₁ x₁` hits the boundary and
has an empty constrained subdifferential. -/
theorem example1_step1_proj_boundary_empty {r k₁ k₂ : ℝ} (hr : 0 < r) (hk₁ : 0 < k₁)
    (hk₂ : 0 ≤ k₂) {α : ℝ} {g₁ x₁ : EuclideanSpace ℝ (Fin 2)}
    (hy : r ≤ k₁ * (x₁ - α • g₁) 0 ^ 2 + k₂ * (x₁ - α • g₁) 1 ^ 2) :
    let x₂ := Optimization.projSubgradStep (example1Set r k₁ k₂) α g₁ x₁
    k₁ * x₂ 0 ^ 2 + k₂ * x₂ 1 ^ 2 = r ∧
      Optimization.subdiffOn (example1Set r k₁ k₂) (example1Fun r k₁ k₂) x₂ = ∅ := by
  intro x₂
  have hfront := projSubgradStep_mem_frontier_of_notMem_interior ⟨0, zero_mem_example1Set hr.le⟩
    (example1Set_isClosed r k₁ k₂) (example1Set_convex hk₁.le hk₂)
    (by rw [mem_interior_example1Set_iff hk₁]; linarith)
  have heq : k₁ * x₂ 0 ^ 2 + k₂ * x₂ 1 ^ 2 = r := le_antisymm (mem_example1Set_iff.mp hfront.1)
    (not_lt.mp (by rw [← mem_interior_example1Set_iff hk₁]; exact hfront.2))
  exact ⟨heq, example1_subdiffOn_boundary_empty hr heq⟩

/-- Elliptical sector bound: for `ε ∈ (0, π / 2)` and `k₂ > (2 / sin² ε + 1)² * k₁`, any
non-zero `x₁ ∈ interior (example1Set r k₁ k₂)` in the angular wedge `sin ε * ‖u‖ ≤ |u 1|` (in
elliptical coordinates) causes the unprojected step-1 PSG point to satisfy
`k₁ y₂₀² + k₂ y₂₁² ≥ r`. -/
theorem example1_sector_step1_unproj_ge {r k₁ k₂ ε : ℝ} (hr : 0 < r) (hk₁ : 0 < k₁)
    (hε0 : 0 < ε) (hεpi : ε < Real.pi / 2)
    (hk₂ : (2 / Real.sin ε ^ 2 + 1) ^ 2 * k₁ < k₂)
    {x₁ : EuclideanSpace ℝ (Fin 2)} (hx_int : x₁ ∈ interior (example1Set r k₁ k₂))
    (hx_ne : x₁ ≠ 0)
    (hwedge : Real.sin ε * Real.sqrt ((k₁ / r) * x₁ 0 ^ 2 + (k₂ / r) * x₁ 1 ^ 2) ≤
      Real.sqrt (k₂ / r) * |x₁ 1|) :
    let g₁ := example1Grad r k₁ k₂ x₁; let y₂ := x₁ - (Real.sqrt (r / k₁) / ‖g₁‖) • g₁
    r ≤ k₁ * y₂ 0 ^ 2 + k₂ * y₂ 1 ^ 2 := by
  intro g₁ y₂
  have hsin_pos : 0 < Real.sin ε :=
    Real.sin_pos_of_pos_of_lt_pi hε0 (by linarith [Real.pi_pos, hεpi])
  set s := Real.sin ε ^ 2; set ρ := k₂ / k₁
  have hs_pos : 0 < s := sq_pos_of_pos hsin_pos
  have hk₂_pos : 0 < k₂ := lt_trans (mul_pos (by positivity) hk₁) hk₂
  have hρ_gt : (2 / s + 1) ^ 2 < ρ := (lt_div_iff₀ hk₁).mpr hk₂
  have hρ_gt1 : 1 < ρ :=
    (one_lt_pow₀ (by linarith [show 0 < 2 / s by positivity]) two_ne_zero).trans hρ_gt
  have hform := example1_step1_unproj_formula hr hk₁ hk₂_pos hx_int hx_ne
  dsimp only at hform; rw [hform]
  set c := k₁ * x₁ 0 ^ 2 + k₂ * x₁ 1 ^ 2; set S := (k₂ * x₁ 1 ^ 2) / c
  have hc_pos : 0 < c := pos_quad_of_ne_zero hk₁ hk₂_pos hx_ne
  have hc_lt : c < r := (mem_interior_example1Set_iff hk₁).mp hx_int
  have hS_le1 : S ≤ 1 := div_le_one_of_le₀
    (by dsimp [c]; linarith [mul_nonneg hk₁.le (sq_nonneg (x₁ 0))]) hc_pos.le
  have hs_le_S : s ≤ S := by
    have hsq := pow_le_pow_left₀ (by positivity) hwedge 2
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), sq_abs,
      show s * ((k₁ / r) * x₁ 0 ^ 2 + (k₂ / r) * x₁ 1 ^ 2) = s * (c / r) by dsimp [c]; ring,
      show (k₂ / r) * x₁ 1 ^ 2 = (c / r) * S by dsimp [S]; field_simp [hc_pos.ne', hr.ne']] at hsq
    exact le_of_mul_le_mul_right (by linarith) (div_pos hc_pos hr)
  have hk₂_eq : k₂ = ρ * k₁ := by dsimp [ρ]; field_simp [hk₁.ne']
  have hden_pos : 0 < 1 + (ρ - 1) * S := by have := sub_pos.mpr hρ_gt1; positivity
  have hden_le : 1 + (ρ - 1) * S ≤ ρ := by nlinarith [sub_pos.mpr hρ_gt1, hS_le1]
  have hq1 : x₁ 0 ^ 2 + ρ ^ 2 * x₁ 1 ^ 2 = (c / k₁) * (1 + (ρ - 1) * S) := by
    dsimp [S, ρ]; field_simp [hk₁.ne', hc_pos.ne']; dsimp [c]; ring
  have hq2 : r * x₁ 0 ^ 2 + r * ρ ^ 3 * x₁ 1 ^ 2 = r * (c / k₁) * (1 + (ρ ^ 2 - 1) * S) := by
    dsimp [S, ρ]; field_simp [hk₁.ne', hc_pos.ne']; dsimp [c]; ring
  have hfrac : (r * x₁ 0 ^ 2 + r * ρ ^ 3 * x₁ 1 ^ 2) / (x₁ 0 ^ 2 + ρ ^ 2 * x₁ 1 ^ 2) =
      r + r * ρ * (ρ - 1) * S / (1 + (ρ - 1) * S) := by
    rw [hq1, hq2, mul_right_comm r (c / k₁), mul_comm (c / k₁),
      mul_div_mul_right _ _ (div_pos hc_pos hk₁).ne', div_eq_iff hden_pos.ne', add_mul,
      div_mul_cancel₀ _ hden_pos.ne']; ring
  have hrad_eq : r * k₁ * (x₁ 0 ^ 2 + ρ ^ 2 * x₁ 1 ^ 2) = r * c * (1 + (ρ - 1) * S) := by
    rw [hq1]; field_simp [hk₁.ne']
  rw [show k₁ * x₁ 0 ^ 2 + ρ * k₁ * x₁ 1 ^ 2 = c by rw [← hk₂_eq], hfrac, hrad_eq]
  have hdiv_ge : r * (ρ - 1) * s ≤ r * ρ * (ρ - 1) * S / (1 + (ρ - 1) * S) := by
    rw [le_div_iff₀ hden_pos]
    calc r * (ρ - 1) * s * (1 + (ρ - 1) * S)
        ≤ r * (ρ - 1) * s * ρ := mul_le_mul_of_nonneg_left hden_le (by positivity)
      _ = (r * ρ * (ρ - 1)) * s := by ring
      _ ≤ (r * ρ * (ρ - 1)) * S := mul_le_mul_of_nonneg_left hs_le_S
          (mul_nonneg (mul_nonneg hr.le (zero_le_one.trans hρ_gt1.le)) (by linarith))
  have hsqrt_le : Real.sqrt (r * c * (1 + (ρ - 1) * S)) ≤ r * Real.sqrt ρ := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by positivity), sq]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hc_lt.le hr.le) hden_le hden_pos.le
      (by positivity)
  have hpoly : 0 < (ρ - 1) * s - 2 * Real.sqrt ρ := by
    have hsqrt_gt : 2 / s + 1 < Real.sqrt ρ := (Real.lt_sqrt (by positivity)).mpr hρ_gt
    have hmul : 2 + s < s * Real.sqrt ρ := by
      simpa [mul_add, mul_div_cancel₀ _ hs_pos.ne'] using mul_lt_mul_of_pos_left hsqrt_gt hs_pos
    have h1 : 1 < Real.sqrt ρ := by linarith [show 0 < 2 / s by positivity]
    have h2 : Real.sqrt ρ * 2 < s * ρ - s * Real.sqrt ρ := by
      calc Real.sqrt ρ * 2 < Real.sqrt ρ * (s * Real.sqrt ρ - s) :=
            mul_lt_mul_of_pos_left (by linarith) (zero_lt_one.trans h1)
        _ = s * Real.sqrt ρ ^ 2 - s * Real.sqrt ρ := by ring
        _ = s * ρ - s * Real.sqrt ρ := by rw [Real.sq_sqrt (by positivity)]
    linarith [lt_mul_of_one_lt_right hs_pos h1]
  linarith [mul_pos hr hpoly]

/-- Symmetric angular wedge in `Metric.ball 0 1` corresponding to `|sin θ| ≥ sin ε`. -/
def unitDiskWedge (ε : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {u | u ∈ Metric.ball 0 1 ∧ u ≠ 0 ∧ Real.sin ε * ‖u‖ ≤ |u 1|}

theorem unitDiskWedge_def (ε : ℝ) :
    unitDiskWedge ε = {u | u ∈ Metric.ball 0 1 ∧ u ≠ 0 ∧ Real.sin ε * ‖u‖ ≤ |u 1|} := by rfl

@[simp, grind =]
theorem mem_unitDiskWedge_iff {ε : ℝ} {u : EuclideanSpace ℝ (Fin 2)} :
    u ∈ unitDiskWedge ε ↔ u ∈ Metric.ball 0 1 ∧ u ≠ 0 ∧ Real.sin ε * ‖u‖ ≤ |u 1| := by
  exact Iff.rfl

private lemma sin_abs_ge_of_mem_sector {ε θ : ℝ} (hε0 : 0 < ε) (hεpi : ε < Real.pi / 2)
    (hθ : θ ∈ Set.Ioo ε (Real.pi - ε) ∪ Set.Ioo (-(Real.pi - ε)) (-ε)) :
    Real.sin ε ≤ |Real.sin θ| := by
  have hI : ∀ φ ∈ Set.Ioo ε (Real.pi - ε), Real.sin ε ≤ |Real.sin φ| := fun φ hφ ↦ by
    have hεm : ε ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith [Real.pi_pos], hεpi.le⟩
    rcases le_total φ (Real.pi / 2) with hle | hge
    · exact (Real.strictMonoOn_sin.monotoneOn hεm ⟨by linarith [Real.pi_pos, hφ.1], hle⟩
        hφ.1.le).trans (le_abs_self _)
    · simpa [Real.sin_pi_sub] using (Real.strictMonoOn_sin.monotoneOn hεm
        (⟨by linarith [Real.pi_pos, hφ.2], by linarith⟩ :
          Real.pi - φ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2))
        (by linarith [hφ.2])).trans (le_abs_self _)
  rcases hθ with h | h
  · exact hI θ h
  · simpa [Real.sin_neg, abs_neg] using hI (-θ) ⟨by linarith [h.2], by linarith [h.1]⟩

/-- Lower bound `ENNReal.ofReal (π - 2 * ε) ≤ volume (unitDiskWedge ε)` for `ε ∈ (0, π / 2)`. -/
theorem volume_unitDiskWedge_ge {ε : ℝ} (hε0 : 0 < ε) (hεpi : ε < Real.pi / 2) :
    ENNReal.ofReal (Real.pi - 2 * ε) ≤ volume (unitDiskWedge ε) := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have he : MeasurePreserving e volume volume :=
    (PiLp.volume_preserving_ofLp (Fin 2)).trans (volume_preserving_finTwoArrow ℝ)
  let Wprod : Set (ℝ × ℝ) :=
    {q | q.1 ^ 2 + q.2 ^ 2 < 1 ∧ q ≠ 0 ∧ Real.sin ε * Real.sqrt (q.1 ^ 2 + q.2 ^ 2) ≤ |q.2|}
  have hpre : e ⁻¹' Wprod = unitDiskWedge ε := by
    ext u
    have hnorm : ‖u‖ = Real.sqrt (u 0 ^ 2 + u 1 ^ 2) := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    have hball : u ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ↔ u 0 ^ 2 + u 1 ^ 2 < 1 := by
      rw [Metric.mem_ball, dist_zero_right,
        ← pow_lt_pow_iff_left₀ (norm_nonneg u) zero_le_one two_ne_zero, one_pow,
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have hne : e u ≠ 0 ↔ u ≠ 0 := by
      rw [not_iff_not, Prod.ext_iff, PiLp.ext_iff, Fin.forall_fin_two]; rfl
    simp only [mem_preimage, mem_unitDiskWedge_iff, Wprod, mem_ofPred_eq, hne, hball, hnorm]
    rfl
  have hW_meas : MeasurableSet Wprod := by
    change MeasurableSet ({q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < 1} ∩ ({q : ℝ × ℝ | q ≠ 0} ∩
      {q : ℝ × ℝ | Real.sin ε * Real.sqrt (q.1 ^ 2 + q.2 ^ 2) ≤ |q.2|}))
    exact (isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2))
      continuous_const).measurableSet.inter (isOpen_ne.measurableSet.inter (isClosed_le
        (continuous_const.mul ((continuous_fst.pow 2).add (continuous_snd.pow 2)).sqrt)
        continuous_snd.abs).measurableSet)
  rw [← hpre, he.measure_preimage hW_meas.nullMeasurableSet]
  let Θ : Set ℝ := Set.Ioo ε (Real.pi - ε) ∪ Set.Ioo (-(Real.pi - ε)) (-ε)
  let Rrect : Set (ℝ × ℝ) := Set.Ioo (0 : ℝ) 1 ×ˢ Θ
  have hR_sub : Rrect ⊆ polarCoord.target := by
    rintro ⟨r₀, θ⟩ ⟨hr₀, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;>
      exact ⟨hr₀.1, by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hR_maps : ∀ p ∈ Rrect, polarCoord.symm p ∈ Wprod := by
    rintro ⟨r₀, θ⟩ ⟨hr₀, hθ⟩
    have hsum : (r₀ * Real.cos θ) ^ 2 + (r₀ * Real.sin θ) ^ 2 = r₀ ^ 2 := by
      nlinarith [Real.cos_sq_add_sin_sq θ]
    refine ⟨by dsimp [polarCoord]; rw [hsum]; nlinarith [hr₀.1, hr₀.2], fun hz ↦ ?_, ?_⟩
    · have h0 := congrArg (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2) hz
      dsimp [polarCoord] at h0; rw [hsum] at h0; simp at h0; nlinarith [hr₀.1]
    · dsimp [polarCoord]
      rw [hsum, Real.sqrt_sq hr₀.1.le, abs_mul, abs_of_pos hr₀.1, mul_comm r₀]
      exact mul_le_mul_of_nonneg_right (sin_abs_ge_of_mem_sector hε0 hεpi hθ) hr₀.1.le
  have hle_lint : ∫⁻ p in Rrect, ENNReal.ofReal p.1 ≤ volume Wprod := by
    rw [← lintegral_indicator_one hW_meas, ← lintegral_comp_polarCoord_symm (Wprod.indicator 1)]
    refine (lintegral_mono_ae ?_).trans (lintegral_mono_set hR_sub)
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod
      (measurableSet_Ioo.union measurableSet_Ioo))] with p hp
    rw [indicator_of_mem (hR_maps p hp)]; simp
  have hrect_eq : ∫⁻ p in Rrect, ENNReal.ofReal p.1 =
      (∫⁻ r₀ in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal r₀) * volume Θ := by
    rw [Measure.volume_eq_prod ℝ ℝ, setLIntegral_prod (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1)
      (ENNReal.measurable_ofReal.comp continuous_fst.measurable).aemeasurable]
    simp_rw [setLIntegral_const]; exact lintegral_mul_const (volume Θ) ENNReal.measurable_ofReal
  have hrad_int : ∫⁻ r₀ in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal r₀ = ENNReal.ofReal (1 / 2) := by
    have hi : IntegrableOn (fun r₀ : ℝ ↦ r₀) (Set.Ioo 0 1) volume :=
      (continuous_id : Continuous (fun r₀ : ℝ ↦ r₀)).integrableOn_Icc.mono_set
        (Ioo_subset_Icc_self : Set.Ioo (0 : ℝ) 1 ⊆ _)
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] (fun r₀ : ℝ ↦ r₀) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r₀ hr₀; exact hr₀.1.le
    rw [← ofReal_integral_eq_lintegral_ofReal hi hnn, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one, integral_id]; norm_num
  have hΘ_vol : volume Θ = ENNReal.ofReal (2 * (Real.pi - 2 * ε)) := by
    rw [measure_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.1, h2.2])
      measurableSet_Ioo, Real.volume_Ioo, Real.volume_Ioo,
      ← ENNReal.ofReal_add (by linarith) (by linarith)]; congr 1; ring
  rw [hrect_eq, hrad_int, hΘ_vol, ← ENNReal.ofReal_mul (by norm_num)] at hle_lint
  simpa [show (1 : ℝ) / 2 * (2 * (Real.pi - 2 * ε)) = Real.pi - 2 * ε by ring] using hle_lint

/-- Interior points `x₁ ∈ interior (example1Set r k₁ k₂)` where every subgradient `g₁` yields an
empty subdifferential after one PSG step with `R = √(r / k₁)`. -/
def psgExample1FailSet (r k₁ k₂ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x₁ ∈ interior (example1Set r k₁ k₂) |
    ∀ g₁ ∈ Optimization.subdiffOn (example1Set r k₁ k₂) (example1Fun r k₁ k₂) x₁,
      Optimization.subdiffOn (example1Set r k₁ k₂) (example1Fun r k₁ k₂)
        (Optimization.projSubgradStep (example1Set r k₁ k₂)
          (Real.sqrt (r / k₁) / ‖g₁‖) g₁ x₁) = ∅}

theorem psgExample1FailSet_def (r k₁ k₂ : ℝ) :
    psgExample1FailSet r k₁ k₂ = {x₁ ∈ interior (example1Set r k₁ k₂) |
      ∀ g₁ ∈ Optimization.subdiffOn (example1Set r k₁ k₂) (example1Fun r k₁ k₂) x₁,
        Optimization.subdiffOn (example1Set r k₁ k₂) (example1Fun r k₁ k₂)
          (Optimization.projSubgradStep (example1Set r k₁ k₂)
            (Real.sqrt (r / k₁) / ‖g₁‖) g₁ x₁) = ∅} := by rfl

/-- Characterization of `psgExample1FailSet` using `normSubgradStep (Real.sqrt (r / k₁))`. -/
theorem psgExample1FailSet_eq_normSubgradStep (r k₁ k₂ : ℝ) :
    psgExample1FailSet r k₁ k₂ =
      {x₁ ∈ interior (example1Set r k₁ k₂) |
        ∀ g : ℕ → EuclideanSpace ℝ (Fin 2),
          g 1 ∈ Optimization.subdiffOn (example1Set r k₁ k₂) (example1Fun r k₁ k₂) x₁ →
            Optimization.subdiffOn (example1Set r k₁ k₂) (example1Fun r k₁ k₂)
              (Optimization.projSubgradStep (example1Set r k₁ k₂)
                (normSubgradStep (Real.sqrt (r / k₁)) g 1) (g 1) x₁) = ∅} := by
  ext x₁; simp only [psgExample1FailSet_def, mem_ofPred_eq, (example1_step1_stepsize_eq _ 0 _).1]
  exact and_congr_right fun _ ↦ ⟨fun h g hg ↦ h (g 1) hg, fun h g₁ hg₁ ↦ h (fun _ ↦ g₁) hg₁⟩

/-- Characterization of `psgExample1FailSet` via `adaptiveSubgradStep (Real.sqrt (r / k₁)) a`. -/
theorem psgExample1FailSet_eq_adaptiveSubgradStep (r k₁ k₂ a : ℝ) :
    psgExample1FailSet r k₁ k₂ =
      {x₁ ∈ interior (example1Set r k₁ k₂) |
        ∀ g : ℕ → EuclideanSpace ℝ (Fin 2),
          g 1 ∈ Optimization.subdiffOn (example1Set r k₁ k₂) (example1Fun r k₁ k₂) x₁ →
            Optimization.subdiffOn (example1Set r k₁ k₂) (example1Fun r k₁ k₂)
              (Optimization.projSubgradStep (example1Set r k₁ k₂)
                (adaptiveSubgradStep (Real.sqrt (r / k₁)) a g 1) (g 1) x₁) = ∅} := by
  ext x₁; simp only [psgExample1FailSet_def, mem_ofPred_eq, (example1_step1_stepsize_eq _ a _).2]
  exact and_congr_right fun _ ↦ ⟨fun h g hg ↦ h (g 1) hg, fun h g₁ hg₁ ↦ h (fun _ ↦ g₁) hg₁⟩

/-- Sector probability lower bound for Theorem 2.1: for `ε ∈ (0, π / 2)` and
`k₂ > (2 / sin² ε + 1)² * k₁`, the 1-step PSG failure probability is `≥ 1 - 2 * ε / π`. -/
theorem thm2_1_sector_prob_ge {r k₁ k₂ ε : ℝ} (hr : 0 < r) (hk₁ : 0 < k₁) (hε0 : 0 < ε)
    (hεpi : ε < Real.pi / 2) (hk₂ : (2 / Real.sin ε ^ 2 + 1) ^ 2 * k₁ < k₂) :
    ENNReal.ofReal (1 - 2 * ε / Real.pi) ≤
      uniformEllipsoidProb r k₁ k₂ (psgExample1FailSet r k₁ k₂) := by
  have hk₂_pos : 0 < k₂ := lt_trans (mul_pos (by positivity) hk₁) hk₂
  let L := example1ScaleCLE hr hk₁ hk₂_pos
  have hsub_fail : L ⁻¹' unitDiskWedge ε ⊆ psgExample1FailSet r k₁ k₂ := fun x₁ hx₁ ↦ by
    have hx_int : x₁ ∈ interior (example1Set r k₁ k₂) := by
      rw [← example1ScaleCLE_preimage_ball hr hk₁ hk₂_pos]; exact hx₁.1
    have hwedge : Real.sin ε * Real.sqrt ((k₁ / r) * x₁ 0 ^ 2 + (k₂ / r) * x₁ 1 ^ 2) ≤
        Real.sqrt (k₂ / r) * |x₁ 1| := by
      simpa [L, example1ScaleCLE, ellipsoidScaleCLE_apply_zero, ellipsoidScaleCLE_apply_one,
        EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, mul_pow,
        Real.sq_sqrt (by positivity : 0 ≤ k₁ / r), Real.sq_sqrt (by positivity : 0 ≤ k₂ / r),
        abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] using hx₁.2.2
    have hy_ge := example1_sector_step1_unproj_ge hr hk₁ hε0 hεpi hk₂ hx_int
      (fun h ↦ hx₁.2.1 (by rw [h, map_zero])) hwedge
    refine ⟨hx_int, fun g₁ hg₁ ↦ ?_⟩
    rw [example1_subdiffOn_eq_singleton hk₁ hk₂_pos.le hx_int, mem_singleton_iff] at hg₁
    subst hg₁; exact (example1_step1_proj_boundary_empty hr hk₁ hk₂_pos.le hy_ge).2
  rw [show ENNReal.ofReal (1 - 2 * ε / Real.pi) =
      (ENNReal.ofReal Real.pi)⁻¹ * ENNReal.ofReal (Real.pi - 2 * ε) by
    rw [← ENNReal.ofReal_inv_of_pos Real.pi_pos,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le)]
    congr 1; field_simp [Real.pi_pos.ne']]
  refine (mul_le_mul_of_nonneg_left (volume_unitDiskWedge_ge hε0 hεpi) bot_le).trans ?_
  rw [← uniformEllipsoidProb_preimage_subset_ball hr hk₁ hk₂_pos (W := unitDiskWedge ε)
    (fun _ hu ↦ hu.1)]
  exact measure_mono hsub_fail

/-- **One-step failure of classical PSG in the convex setting**: for `r, k₁, δ > 0`, there is
`M > 1` such that for `k₂ > M * k₁`, both `normSubgradStep` and `adaptiveSubgradStep` fail w.p.
`≥ 1 - δ`. -/
theorem thm2_1_one_step_psg_failure {r k₁ δ : ℝ} (hr : 0 < r) (hk₁ : 0 < k₁) (hδ : 0 < δ) :
    ∃ M : ℝ, 1 < M ∧ ∀ {k₂ : ℝ}, M * k₁ < k₂ → ∀ a : ℝ,
      ENNReal.ofReal (1 - δ) ≤ uniformEllipsoidProb r k₁ k₂ (psgExample1FailSet r k₁ k₂) ∧
      1 - δ ≤ (uniformEllipsoidProb r k₁ k₂).real
        {x₁ ∈ interior (example1Set r k₁ k₂) |
          ∀ g : ℕ → EuclideanSpace ℝ (Fin 2),
            g 1 ∈ Optimization.subdiffOn (example1Set r k₁ k₂) (example1Fun r k₁ k₂) x₁ →
              Optimization.subdiffOn (example1Set r k₁ k₂) (example1Fun r k₁ k₂)
                (Optimization.projSubgradStep (example1Set r k₁ k₂)
                  (normSubgradStep (Real.sqrt (r / k₁)) g 1) (g 1) x₁) = ∅} ∧
      1 - δ ≤ (uniformEllipsoidProb r k₁ k₂).real
        {x₁ ∈ interior (example1Set r k₁ k₂) |
          ∀ g : ℕ → EuclideanSpace ℝ (Fin 2),
            g 1 ∈ Optimization.subdiffOn (example1Set r k₁ k₂) (example1Fun r k₁ k₂) x₁ →
              Optimization.subdiffOn (example1Set r k₁ k₂) (example1Fun r k₁ k₂)
                (Optimization.projSubgradStep (example1Set r k₁ k₂)
                  (adaptiveSubgradStep (Real.sqrt (r / k₁)) a g 1) (g 1) x₁) = ∅} := by
  set ε := min (Real.pi / 4) (Real.pi * δ / 4)
  have hε0 : 0 < ε := lt_min (by positivity) (by positivity)
  have hεpi : ε < Real.pi / 2 := (min_le_left _ _).trans_lt (by linarith [Real.pi_pos])
  have hsin_pos : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε0 (by linarith [Real.pi_pos])
  set M := (2 / Real.sin ε ^ 2 + 1) ^ 2
  have hM1 : 1 < M :=
    one_lt_pow₀ (by linarith [show 0 < 2 / Real.sin ε ^ 2 by positivity]) two_ne_zero
  refine ⟨M, hM1, fun {k₂} hk₂ a ↦ ?_⟩
  have hk₂_pos : 0 < k₂ := lt_trans (mul_pos (by linarith) hk₁) hk₂
  have : IsProbabilityMeasure (uniformEllipsoidProb r k₁ k₂) :=
    isProbabilityMeasure_uniformEllipsoidProb hr hk₁ hk₂_pos
  have h1δ_le : 1 - δ ≤ 1 - 2 * ε / Real.pi := by
    have : 2 * ε ≤ Real.pi * (δ / 2) := by linarith [min_le_right (Real.pi / 4) (Real.pi * δ / 4)]
    rw [sub_le_sub_iff_left, div_le_iff₀ Real.pi_pos]; linarith
  have henn := (ENNReal.ofReal_le_ofReal h1δ_le).trans (thm2_1_sector_prob_ge hr hk₁ hε0 hεpi hk₂)
  have hreal := real_ge_of_ofReal_le (measure_ne_top _ _) henn
  exact ⟨henn, by rwa [← psgExample1FailSet_eq_normSubgradStep],
    by rwa [← psgExample1FailSet_eq_adaptiveSubgradStep]⟩

/-- Asymptotic limit version of Theorem 2.1: as `ρ = k₂ / k₁ → ∞`, the 1-step PSG failure
probability converges to `1`. -/
theorem thm2_1_tendsto_one {r k₁ : ℝ} (hr : 0 < r) (hk₁ : 0 < k₁) :
    Tendsto (fun ρ : ℝ ↦
        (uniformEllipsoidProb r k₁ (ρ * k₁)).real (psgExample1FailSet r k₁ (ρ * k₁)))
      atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]; intro δ hδ
  obtain ⟨M, _, hM⟩ := thm2_1_one_step_psg_failure hr hk₁ (half_pos hδ)
  refine ⟨M + 1, fun ρ hρ ↦ ?_⟩
  have hρ_gt : M * k₁ < ρ * k₁ := mul_lt_mul_of_pos_right (by linarith) hk₁
  have : IsProbabilityMeasure (uniformEllipsoidProb r k₁ (ρ * k₁)) :=
    isProbabilityMeasure_uniformEllipsoidProb hr hk₁ (lt_trans (mul_pos (by linarith) hk₁) hρ_gt)
  have hreal_ge := real_ge_of_ofReal_le (measure_ne_top _ _) (hM hρ_gt 0).1
  have hreal_le :
      (uniformEllipsoidProb r k₁ (ρ * k₁)).real (psgExample1FailSet r k₁ (ρ * k₁)) ≤ 1 :=
    measureReal_le_one
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

end Theorem2_1

/-! ### 3. Strongly convex one-step PSG failure on Example 3 -/

section Theorem2_2

/-- Uniform probability measure on the open hypercube `interior (example3Set n B)`. -/
def uniformCubeProb (n : ℕ) (B : ℝ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  (volume (interior (example3Set n B)))⁻¹ • volume.restrict (interior (example3Set n B))

theorem uniformCubeProb_def (n : ℕ) (B : ℝ) :
    uniformCubeProb n B = (volume (interior (example3Set n B)))⁻¹ •
      volume.restrict (interior (example3Set n B)) := by rfl

/-- Evaluation of `uniformCubeProb` on any subset `s`. -/
theorem uniformCubeProb_apply (n : ℕ) (B : ℝ) (s : Set (EuclideanSpace ℝ (Fin n))) :
    uniformCubeProb n B s = (volume (interior (example3Set n B)))⁻¹ *
      volume (s ∩ interior (example3Set n B)) := by
  rw [uniformCubeProb_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.restrict_apply' isOpen_interior.measurableSet]

private lemma volume_euclidean_pi_Ioo (n : ℕ) (a b : ℝ) :
    volume {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Set.Ioo a b} =
      ENNReal.ofReal (b - a) ^ n := by
  have hpre : (@WithLp.ofLp 2 (Fin n → ℝ)) ⁻¹' Set.pi Set.univ (fun _ : Fin n ↦ Set.Ioo a b) =
      {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Set.Ioo a b} := by ext x; simp
  rw [← hpre, (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).nullMeasurableSet, volume_pi, Measure.pi_pi]
  simp [Real.volume_Ioo]

/-- Lebesgue volume of the open hypercube `interior (example3Set n B)` is `B ^ n`. -/
theorem volume_interior_example3Set (n : ℕ) (B : ℝ) :
    volume (interior (example3Set n B)) = ENNReal.ofReal B ^ n := by
  rw [show interior (example3Set n B) = {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Set.Ioo 0 B} by
    ext x; exact mem_interior_example3Set_iff, volume_euclidean_pi_Ioo n 0 B, sub_zero]

/-- `uniformCubeProb n B` is a probability measure whenever `B > 0`. -/
theorem isProbabilityMeasure_uniformCubeProb (n : ℕ) {B : ℝ} (hB : 0 < B) :
    IsProbabilityMeasure (uniformCubeProb n B) := by
  rw [isProbabilityMeasure_iff, uniformCubeProb_apply, univ_inter, volume_interior_example3Set]
  exact ENNReal.inv_mul_cancel (pow_ne_zero n (ENNReal.ofReal_pos.mpr hB).ne')
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)

/-- Under `uniformCubeProb n B`, the event `{x ∈ interior (example3Set n B) | ∀ i, x i < p}` has
measure `(p / B) ^ n` for `0 ≤ p ≤ B` (`B > 0`). -/
theorem uniformCubeProb_coord_lt (n : ℕ) {B p : ℝ} (hB : 0 < B) (hp0 : 0 ≤ p) (hpB : p ≤ B) :
    uniformCubeProb n B {x ∈ interior (example3Set n B) | ∀ i, x i < p} =
      ENNReal.ofReal ((p / B) ^ n) := by
  have heq : {x : EuclideanSpace ℝ (Fin n) | x ∈ interior (example3Set n B) ∧ ∀ i, x i < p} =
      {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Set.Ioo 0 p} := by
    ext x; simp only [mem_ofPred_eq, mem_interior_example3Set_iff, mem_Ioo]
    exact ⟨fun ⟨h1, h2⟩ i ↦ ⟨(h1 i).1, h2 i⟩,
      fun h ↦ ⟨fun i ↦ ⟨(h i).1, (h i).2.trans_le hpB⟩, fun i ↦ (h i).2⟩⟩
  have hsub : {x ∈ interior (example3Set n B) | ∀ i, x i < p} ⊆ interior (example3Set n B) :=
    fun _ hx ↦ hx.1
  rw [uniformCubeProb_apply, inter_eq_left.mpr hsub, heq,
    volume_euclidean_pi_Ioo n 0 p, sub_zero, volume_interior_example3Set,
    ENNReal.ofReal_pow (div_nonneg hp0 hB.le), div_eq_mul_inv, ENNReal.ofReal_mul hp0, mul_pow,
    mul_comm (ENNReal.ofReal p ^ n), ENNReal.ofReal_inv_of_pos hB, ENNReal.inv_pow]

/-- Under `uniformCubeProb n B`, the event `{x ∈ interior (example3Set n B) | ∃ i, p ≤ x i}` has
measure `1 - (p / B) ^ n` for `0 ≤ p ≤ B` (`B > 0`). -/
theorem uniformCubeProb_exists_ge (n : ℕ) {B p : ℝ} (hB : 0 < B) (hp0 : 0 ≤ p) (hpB : p ≤ B) :
    uniformCubeProb n B {x ∈ interior (example3Set n B) | ∃ i, p ≤ x i} =
      ENNReal.ofReal (1 - (p / B) ^ n) := by
  have : IsProbabilityMeasure (uniformCubeProb n B) := isProbabilityMeasure_uniformCubeProb n hB
  let E := {x : EuclideanSpace ℝ (Fin n) | x ∈ interior (example3Set n B) ∧ ∀ i, x i < p}
  have hE_meas : MeasurableSet E := by
    rw [show E = interior (example3Set n B) ∩ ⋂ i : Fin n, {x | x i < p} by ext; simp [E]]
    exact isOpen_interior.measurableSet.inter (MeasurableSet.iInter fun i ↦
      measurableSet_lt (PiLp.continuous_apply 2 _ i).measurable measurable_const)
  have hdiff : {x ∈ interior (example3Set n B) | ∃ i, p ≤ x i} =
      interior (example3Set n B) \ E := by
    ext x; simp only [mem_ofPred_eq, Set.mem_sdiff, not_and, not_forall, not_lt, E]; tauto
  have hint1 : uniformCubeProb n B (interior (example3Set n B)) = 1 := by
    rw [← measure_univ (μ := uniformCubeProb n B), uniformCubeProb_apply,
      uniformCubeProb_apply, univ_inter, inter_self]
  have hE_sub : E ⊆ interior (example3Set n B) := fun _ hx ↦ hx.1
  rw [hdiff, measure_sdiff hE_sub hE_meas.nullMeasurableSet (measure_ne_top _ _), hint1]
  dsimp only [E]
  rw [uniformCubeProb_coord_lt n hB hp0 hpB, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (pow_nonneg (div_nonneg hp0 hB.le) n)]

/-- Auxiliary 1D function `q(t) = t - (1 / μ) * (1 + log t)` for Example 3. -/
def psgCubeAux (μ t : ℝ) : ℝ := t - (1 / μ) * (1 + Real.log t)

theorem psgCubeAux_def (μ t : ℝ) : psgCubeAux μ t = t - (1 / μ) * (1 + Real.log t) := by rfl

@[simp, grind =]
theorem psgCubeAux_apply (μ t : ℝ) : psgCubeAux μ t = t - (1 / μ) * (1 + Real.log t) := by rfl

private lemma psgCubeAux_continuousOn (μ b : ℝ) :
    ContinuousOn (psgCubeAux μ) (Set.Icc (Real.exp (-1)) b) :=
  continuousOn_id.sub (continuousOn_const.mul (continuousOn_const.add
    (Real.continuousOn_log.mono fun _ ht ↦ ne_of_gt ((Real.exp_pos (-1)).trans_le ht.1))))

private lemma psgCubeAux_strictAntiOn {B μ : ℝ} (hB : 1 < B) (hμ0 : 0 < μ) (hμB : μ ≤ 1 / B) :
    StrictAntiOn (psgCubeAux μ) (Set.Icc (Real.exp (-1)) B) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (psgCubeAux_continuousOn μ B) fun t ht ↦ ?_
  rw [interior_Icc] at ht; have ht_pos : 0 < t := (Real.exp_pos (-1)).trans ht.1
  have hd : HasDerivAt (psgCubeAux μ) (1 - (1 / μ) * t⁻¹) t :=
    (hasDerivAt_id' t).fun_sub (((Real.hasDerivAt_log ht_pos.ne').const_add 1).const_mul (1 / μ))
  rw [hd.deriv, sub_neg, one_div, ← mul_inv, lt_inv_comm₀ zero_lt_one (mul_pos hμ0 ht_pos),
    inv_one]
  exact (mul_lt_mul_of_pos_left ht.2 hμ0).trans_le
    ((mul_le_mul_of_nonneg_right hμB (by linarith)).trans_eq (div_mul_cancel₀ _ (by linarith)))

/-- Unique threshold `p ∈ (exp (-1), 1) ⊆ (0, B)` where `psgCubeAux μ p = 0`. -/
theorem exists_unique_threshold_p {B μ : ℝ} (hB : 1 < B) (hμ0 : 0 < μ) (hμB : μ ≤ 1 / B) :
    ∃! p : ℝ, p ∈ Set.Ioo (Real.exp (-1)) 1 ∧ psgCubeAux μ p = 0 := by
  have hexp_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have hval_e : psgCubeAux μ (Real.exp (-1)) = Real.exp (-1) := by simp [Real.log_exp]
  have h1_neg : psgCubeAux μ 1 < 0 := by
    rw [psgCubeAux_apply, Real.log_one, add_zero, mul_one, sub_neg, one_lt_div hμ0]
    exact hμB.trans_lt (by rw [div_lt_one (by linarith)]; exact hB)
  obtain ⟨p, hp_Icc, hp_eq⟩ := intermediate_value_Icc'
    (Real.exp_lt_one_iff.mpr (by norm_num)).le (psgCubeAux_continuousOn μ 1)
    ⟨h1_neg.le, (hval_e ▸ hexp_pos).le⟩
  have hp_Ioo : p ∈ Set.Ioo (Real.exp (-1)) 1 :=
    ⟨lt_of_le_of_ne hp_Icc.1 fun h ↦ by rw [← h, hval_e] at hp_eq; exact hexp_pos.ne' hp_eq,
     lt_of_le_of_ne hp_Icc.2 fun h ↦ by rw [h] at hp_eq; linarith⟩
  have hanti := psgCubeAux_strictAntiOn hB hμ0 hμB
  refine ⟨p, ⟨hp_Ioo, hp_eq⟩, fun p' ⟨hp'_Ioo, hp'_eq⟩ ↦ hanti.injOn
    ⟨hp'_Ioo.1.le, hp'_Ioo.2.le.trans hB.le⟩ ⟨hp_Ioo.1.le, hp_Ioo.2.le.trans hB.le⟩
    (hp'_eq.trans hp_eq.symm)⟩

/-- Sign characterization `psgCubeAux μ t ≤ 0 ↔ p ≤ t` for `t ∈ (0, B)`. -/
theorem psgCubeAux_le_zero_iff {B μ p t : ℝ} (hB : 1 < B) (hμ0 : 0 < μ) (hμB : μ ≤ 1 / B)
    (hp_Ioo : p ∈ Set.Ioo (Real.exp (-1)) 1) (hp_eq : psgCubeAux μ p = 0)
    (ht : t ∈ Set.Ioo 0 B) : psgCubeAux μ t ≤ 0 ↔ p ≤ t := by
  have hanti := psgCubeAux_strictAntiOn hB hμ0 hμB
  have hp_IccB : p ∈ Set.Icc (Real.exp (-1)) B := ⟨hp_Ioo.1.le, hp_Ioo.2.le.trans hB.le⟩
  rcases le_or_gt t (Real.exp (-1)) with ht_e | ht_gt
  · have hlog : Real.log t ≤ -1 := by simpa [Real.log_exp] using Real.log_le_log ht.1 ht_e
    have hmul : (1 / μ) * (1 + Real.log t) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (one_div_nonneg.mpr hμ0.le) (by linarith)
    exact ⟨fun h ↦ absurd h (not_le.mpr (by rw [psgCubeAux_def]; linarith [ht.1])),
      fun hpt ↦ absurd (hpt.trans ht_e) (not_le.mpr hp_Ioo.1)⟩
  · have ht_IccB : t ∈ Set.Icc (Real.exp (-1)) B := ⟨ht_gt.le, ht.2.le⟩
    exact ⟨fun hle ↦ not_lt.mp fun hlt ↦ by linarith [hanti ht_IccB hp_IccB hlt],
      fun hpt ↦ by rw [← hp_eq]; exact hanti.antitoneOn hp_IccB ht_IccB hpt⟩

private lemma zero_mem_example3Set {n : ℕ} {B : ℝ} (hB : 0 ≤ B) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ example3Set n B :=
  mem_example3Set_iff.mpr fun _ ↦ by simp [hB]

/-- Coordinatewise closed-form metric projection onto the hypercube `example3Set n B`. -/
theorem metricProj_example3Set_apply {n : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (y : EuclideanSpace ℝ (Fin n)) :
    Optimization.metricProj (example3Set n B) y =
      WithLp.toLp 2 (fun i ↦ max 0 (min B (y i))) := by
  symm
  rw [Optimization.eq_metricProj_iff ⟨0, zero_mem_example3Set hB⟩ (example3Set_isClosed n B)
    (example3Set_convex n B)]
  refine ⟨mem_example3Set_iff.mpr fun i ↦ ⟨le_max_left _ _, max_le hB (min_le_left _ _)⟩,
    fun z hz ↦ ?_⟩
  rw [mem_example3Set_iff] at hz; rw [PiLp.inner_apply]; refine Finset.sum_nonpos fun i _ ↦ ?_
  simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
  change (z i - max 0 (min B (y i))) * (y i - max 0 (min B (y i))) ≤ 0
  rcases lt_or_ge (y i) 0 with hy0 | hy0
  · rw [max_eq_left ((min_le_right B (y i)).trans hy0.le), sub_zero, sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (hz i).1 hy0.le
  · rcases le_or_gt (y i) B with hyB | hyB
    · rw [min_eq_right hyB, max_eq_right hy0, sub_self, mul_zero]
    · rw [min_eq_left hyB.le, max_eq_right hB]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith [(hz i).2]) (by linarith)

/-- Coordinate projection formula onto `example3Set n B`. -/
theorem metricProj_example3Set_coord {n : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    Optimization.metricProj (example3Set n B) y i = max 0 (min B (y i)) := by
  rw [metricProj_example3Set_apply hB y]

/-- Strongly convex step size at iteration `1` equals `1 / μ`. -/
theorem psgStronglyConvexStep_one (μ : ℝ) : psgStronglyConvexStep μ 1 = 1 / μ := by
  rw [psgStronglyConvexStep_def, Nat.cast_one]; ring

private lemma example3_unproj_coord {n : ℕ} (μ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (x - psgStronglyConvexStep μ 1 • example3Grad n x) i = psgCubeAux μ (x i) := by
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, psgStronglyConvexStep_one,
    example3Grad_coord, psgCubeAux_def]

/-- On Example 3, if `x₁ ∈ interior (example3Set n B)` has `x₁ i ≥ p`, then one PSG step with
`psgStronglyConvexStep μ 1` hits `x₂ i = 0` with empty subdifferential. -/
theorem example3_step1_proj_coord_eq_zero {n : ℕ} {B μ p : ℝ} (hB : 1 < B) (hμ0 : 0 < μ)
    (hμB : μ ≤ 1 / B) (hp_Ioo : p ∈ Set.Ioo (Real.exp (-1)) 1) (hp_eq : psgCubeAux μ p = 0)
    {x₁ : EuclideanSpace ℝ (Fin n)} (hx₁ : x₁ ∈ interior (example3Set n B))
    {i : Fin n} (hxi : p ≤ x₁ i) :
    let x₂ := Optimization.projSubgradStep (example3Set n B) (psgStronglyConvexStep μ 1)
      (example3Grad n x₁) x₁
    x₂ i = 0 ∧ Optimization.subdiffOn (example3Set n B) (example3Fun n) x₂ = ∅ := by
  intro x₂
  have hle0 : psgCubeAux μ (x₁ i) ≤ 0 := (psgCubeAux_le_zero_iff hB hμ0 hμB hp_Ioo hp_eq
    (mem_interior_example3Set_iff.mp hx₁ i)).mpr hxi
  have hx₂_eq : x₂ i = 0 := by
    dsimp [x₂]; rw [Optimization.projSubgradStep_def, metricProj_example3Set_coord
      (by linarith), example3_unproj_coord]; exact max_eq_left ((min_le_right _ _).trans hle0)
  exact ⟨hx₂_eq, example3_subdiffOn_boundary_empty (by linarith) (Optimization.projSubgradStep_mem
    ⟨0, zero_mem_example3Set (by linarith)⟩ (example3Set_isClosed n B) (example3Set_convex n B)
    _ _ _) ⟨i, hx₂_eq⟩⟩

/-- Interior points `x₁ ∈ interior (example3Set n B)` for which every subgradient `g 1` yields
an empty subdifferential after one PSG step with `psgStronglyConvexStep μ 1`. -/
def psgExample3FailSet (n : ℕ) (B μ : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x₁ ∈ interior (example3Set n B) |
    ∀ g : ℕ → EuclideanSpace ℝ (Fin n),
      g 1 ∈ Optimization.subdiffOn (example3Set n B) (example3Fun n) x₁ →
        Optimization.subdiffOn (example3Set n B) (example3Fun n)
          (Optimization.projSubgradStep (example3Set n B) (psgStronglyConvexStep μ 1)
            (g 1) x₁) = ∅}

theorem psgExample3FailSet_def (n : ℕ) (B μ : ℝ) :
    psgExample3FailSet n B μ = {x₁ ∈ interior (example3Set n B) |
      ∀ g : ℕ → EuclideanSpace ℝ (Fin n),
        g 1 ∈ Optimization.subdiffOn (example3Set n B) (example3Fun n) x₁ →
          Optimization.subdiffOn (example3Set n B) (example3Fun n)
            (Optimization.projSubgradStep (example3Set n B) (psgStronglyConvexStep μ 1)
              (g 1) x₁) = ∅} := by rfl

private lemma mem_subdiffOn_example3Fun_of_ne_zero {n : ℕ} {B : ℝ} (hB : 0 < B)
    {x : EuclideanSpace ℝ (Fin n)} (hx_mem : x ∈ example3Set n B) (hx_nz : ∀ i, x i ≠ 0) :
    example3Grad n x ∈ Optimization.subdiffOn (example3Set n B) (example3Fun n) x := by
  refine (Optimization.mem_subdiffOn_iff hx_mem).mpr fun y hy ↦ ?_
  have hslope : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (example3Fun n (x + t • (y - x)) - example3Fun n x) / t
      ≤ example3Fun n y - example3Fun n x := fun t ht ↦ by
    have hc := (example3Fun_convexOn hB).2 hx_mem hy (sub_nonneg.mpr ht.2.le) ht.1.le
      (sub_add_cancel 1 t)
    rw [show x + t • (y - x) = (1 - t) • x + t • y by module]
    simp only [smul_eq_mul] at hc; rw [div_le_iff₀ ht.1]; linarith
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
  have hcomp : HasDerivAt (fun t : ℝ ↦ example3Fun n (x + t • (y - x)))
      ⟪example3Grad n x, y - x⟫_ℝ 0 := by
    simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
      (by simpa using (example3_hasGradientAt_of_ne_zero hx_nz).hasFDerivAt :
        HasFDerivAt (example3Fun n) (InnerProductSpace.toDual ℝ _ (example3Grad n x))
          (x + (0 : ℝ) • (y - x))).comp_hasDerivAt 0 hline
  have htend : Tendsto (fun t : ℝ ↦ (example3Fun n (x + t • (y - x)) - example3Fun n x) / t)
      (𝓝[>] 0) (𝓝 ⟪example3Grad n x, y - x⟫_ℝ) := by
    simpa [slope, sub_zero, vsub_eq_sub, smul_eq_mul, div_eq_inv_mul] using
      hcomp.tendsto_slope_zero_right
  linarith [le_of_tendsto htend (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) hslope)]

/-- Exact probability formula for Theorem 2.2 parameterized by the unique threshold `p`. -/
theorem thm2_2_prob_eq_of_threshold (n : ℕ) {B μ p : ℝ} (hB : 1 < B) (hμ0 : 0 < μ)
    (hμB : μ ≤ 1 / B) (hp_Ioo : p ∈ Set.Ioo (Real.exp (-1)) 1) (hp_eq : psgCubeAux μ p = 0) :
    uniformCubeProb n B (psgExample3FailSet n B μ) = ENNReal.ofReal (1 - (p / B) ^ n) := by
  have hset_eq : psgExample3FailSet n B μ =
      {x₁ ∈ interior (example3Set n B) | ∃ i, p ≤ x₁ i} := by
    ext x₁; simp only [psgExample3FailSet_def, mem_ofPred_eq]
    refine and_congr_right fun hx₁ ↦ ?_
    have hsing := example3_subdiffOn_eq_singleton (by linarith) hx₁
    refine ⟨fun hfail ↦ Classical.byContradiction fun hlt ↦ ?_, fun ⟨_, hpi⟩ g hg ↦ ?_⟩
    · push Not at hlt
      set x₂ := Optimization.projSubgradStep (example3Set n B) (psgStronglyConvexStep μ 1)
        (example3Grad n x₁) x₁
      have hx₂_nz : ∀ i : Fin n, x₂ i ≠ 0 := fun i ↦ by
        have hpos_q : 0 < psgCubeAux μ (x₁ i) := lt_of_not_ge ((psgCubeAux_le_zero_iff hB hμ0 hμB
          hp_Ioo hp_eq (mem_interior_example3Set_iff.mp hx₁ i)).not.mpr (not_le.mpr (hlt i)))
        dsimp [x₂]; rw [Optimization.projSubgradStep_def, metricProj_example3Set_coord
          (by linarith), example3_unproj_coord]
        exact (lt_max_of_lt_right (lt_min (by linarith) hpos_q)).ne'
      have hne : (Optimization.subdiffOn (example3Set n B) (example3Fun n) x₂).Nonempty :=
        ⟨example3Grad n x₂, mem_subdiffOn_example3Fun_of_ne_zero (by linarith)
          (Optimization.projSubgradStep_mem ⟨0, zero_mem_example3Set (by linarith)⟩
            (example3Set_isClosed n B) (example3Set_convex n B) _ _ _) hx₂_nz⟩
      rw [hfail (fun _ ↦ example3Grad n x₁) (by rw [hsing]; exact mem_singleton _)] at hne
      exact Set.not_nonempty_empty hne
    · rw [hsing, mem_singleton_iff] at hg; rw [hg]
      exact (example3_step1_proj_coord_eq_zero hB hμ0 hμB hp_Ioo hp_eq hx₁ hpi).2
  rw [hset_eq, uniformCubeProb_exists_ge n (by linarith)
    ((Real.exp_pos (-1)).le.trans hp_Ioo.1.le) (hp_Ioo.2.le.trans hB.le)]

/-- Exact probability `1 - (p / B) ^ n` for Theorem 2.2 (`B > 1`, `0 < μ ≤ 1 / B`). -/
theorem thm2_2_prob_eq (n : ℕ) {B μ : ℝ} (hB : 1 < B) (hμ0 : 0 < μ) (hμB : μ ≤ 1 / B) :
    ∃ p ∈ Set.Ioo (Real.exp (-1)) 1,
      psgCubeAux μ p = 0 ∧
      uniformCubeProb n B (psgExample3FailSet n B μ) = ENNReal.ofReal (1 - (p / B) ^ n) := by
  obtain ⟨p, ⟨hp_Ioo, hp_eq⟩, _⟩ := exists_unique_threshold_p hB hμ0 hμB
  exact ⟨p, hp_Ioo, hp_eq, thm2_2_prob_eq_of_threshold n hB hμ0 hμB hp_Ioo hp_eq⟩

/-- **One-step failure of classical PSG in the strongly convex setting**: for `B > 1`,
`0 < μ ≤ 1/B`, and `δ > 0`, for all large `n` the 1-step failure probability is `≥ 1 - δ`. -/
theorem thm2_2_one_step_psg_failure {B μ δ : ℝ} (hB : 1 < B) (hμ0 : 0 < μ) (hμB : μ ≤ 1 / B)
    (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N,
      ENNReal.ofReal (1 - δ) ≤ uniformCubeProb n B (psgExample3FailSet n B μ) ∧
      1 - δ ≤ (uniformCubeProb n B).real (psgExample3FailSet n B μ) := by
  obtain ⟨p, ⟨hp_Ioo, hp_eq⟩, _⟩ := exists_unique_threshold_p hB hμ0 hμB
  have hr_nn : 0 ≤ p / B := div_nonneg ((Real.exp_pos (-1)).le.trans hp_Ioo.1.le) (by linarith)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn
    ((div_lt_one (by linarith)).mpr (hp_Ioo.2.trans hB)))) δ hδ
  refine ⟨N, fun n hn ↦ ?_⟩
  have hdist := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hr_nn n)] at hdist
  have henn : ENNReal.ofReal (1 - δ) ≤ uniformCubeProb n B (psgExample3FailSet n B μ) :=
    (thm2_2_prob_eq_of_threshold n hB hμ0 hμB hp_Ioo hp_eq).symm ▸
      ENNReal.ofReal_le_ofReal (by linarith)
  have : IsProbabilityMeasure (uniformCubeProb n B) :=
    isProbabilityMeasure_uniformCubeProb n (by linarith)
  exact ⟨henn, real_ge_of_ofReal_le (measure_ne_top _ _) henn⟩

/-- Asymptotic limit for Theorem 2.2: 1-step PSG failure probability → `1` as `n → ∞`. -/
theorem thm2_2_tendsto_one {B μ : ℝ} (hB : 1 < B) (hμ0 : 0 < μ) (hμB : μ ≤ 1 / B) :
    Tendsto (fun n : ℕ ↦ (uniformCubeProb n B).real (psgExample3FailSet n B μ)) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]; intro δ hδ
  obtain ⟨N, hN⟩ := thm2_2_one_step_psg_failure hB hμ0 hμB (half_pos hδ)
  refine ⟨N, fun n hn ↦ ?_⟩
  have : IsProbabilityMeasure (uniformCubeProb n B) :=
    isProbabilityMeasure_uniformCubeProb n (by linarith)
  have hge := (hN n hn).2
  have hle : (uniformCubeProb n B).real (psgExample3FailSet n B μ) ≤ 1 := measureReal_le_one
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

end Theorem2_2

end Papers.arxiv_2602_14139
