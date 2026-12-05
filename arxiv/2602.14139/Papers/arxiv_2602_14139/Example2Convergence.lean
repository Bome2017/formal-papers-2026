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
public import Papers.arxiv_2602_14139.Deterministic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Convergence of the Subgradient Gliding Method on Non-Lipschitz Example 2

Formalizes Section 7 ("Discussions on SGM's Convergence in Non-Lipschitz Convex Example 2",
Claim at line 1579, and `\label{convergence_analysis}` of
`Subgradient_Gliding.tex`, Figures `fig17.png` and `fig19.png`)
under standard Lean axioms:

- `IsInfERealSubgradGlidingTraj`: infinite-horizon trajectory using the extended-real
  subdifferential `Optimization.erealSubdifferential` of the domain-restricted indicator extension.
- `example2GradNormGrad` and Lemma 7.1: `example2_subgrad_angle_eq`,
  `example2_neg_subgrad_descent`, `example2_neg_subgrad_normGrad_angle`, `example2_geometry`.
- Single-step cone invariance (`example2_sgm_step_cone_invariance`) and the Claim of Section 7
  (`example2_sgm_grad_norm_bounded_of_far`).
- Theorem 7.1: `example2_sgm_convergence`, plus the explicit
  non-vacuity witness `example2_sgm_nonvacuous_witness`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open BigOperators Filter Set
open scoped InnerProductSpace Real Topology

namespace Papers.arxiv_2602_14139

/-! ### 1. Extended-real infinite-horizon trajectory and `example2Set` projection -/

section ERealTraj

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- 1-based infinite-horizon subgradient gliding trajectory `(x, y, z, g)` using the
extended-real subdifferential `Optimization.erealSubdifferential` of the domain-restricted
function `w ↦ if w ∈ X then F w else ⊤`. -/
def IsInfERealSubgradGlidingTraj (X : Set H) (F : H → EReal) (α β : ℕ → ℝ)
    (x y z g : ℕ → H) : Prop :=
  x 1 ∈ X ∧
    (∀ s, 1 ≤ s → g s ∈ Optimization.erealSubdifferential
      (fun w ↦ @ite EReal (w ∈ X) (Classical.propDecidable _) (F w) ⊤) (x s)) ∧
    (∀ s, 1 ≤ s → y (s + 1) = x s - α s • g s) ∧
    (∀ s, 1 ≤ s → z (s + 1) = Optimization.metricProj X (y (s + 1))) ∧
    (∀ s, 1 ≤ s → x (s + 1) = (1 - β s) • x s + β s • z (s + 1))

/-- Definitional unfolding of `IsInfERealSubgradGlidingTraj`. -/
theorem isInfERealSubgradGlidingTraj_def (X : Set H) (F : H → EReal) (α β : ℕ → ℝ)
    (x y z g : ℕ → H) :
    IsInfERealSubgradGlidingTraj X F α β x y z g =
      (x 1 ∈ X ∧
        (∀ s, 1 ≤ s → g s ∈ Optimization.erealSubdifferential
          (fun w ↦ @ite EReal (w ∈ X) (Classical.propDecidable _) (F w) ⊤) (x s)) ∧
        (∀ s, 1 ≤ s → y (s + 1) = x s - α s • g s) ∧
        (∀ s, 1 ≤ s → z (s + 1) = Optimization.metricProj X (y (s + 1))) ∧
        (∀ s, 1 ≤ s → x (s + 1) = (1 - β s) • x s + β s • z (s + 1))) := by rfl

@[simp, grind =]
theorem isInfERealSubgradGlidingTraj_iff {X : Set H} {F : H → EReal} {α β : ℕ → ℝ}
    {x y z g : ℕ → H} :
    IsInfERealSubgradGlidingTraj X F α β x y z g ↔
      x 1 ∈ X ∧
        (∀ s, 1 ≤ s → g s ∈ Optimization.erealSubdifferential
          (fun w ↦ @ite EReal (w ∈ X) (Classical.propDecidable _) (F w) ⊤) (x s)) ∧
        (∀ s, 1 ≤ s → y (s + 1) = x s - α s • g s) ∧
        (∀ s, 1 ≤ s → z (s + 1) = Optimization.metricProj X (y (s + 1))) ∧
        (∀ s, 1 ≤ s → x (s + 1) = (1 - β s) • x s + β s • z (s + 1)) := by
  exact Iff.rfl

/-- One-step update identity along `IsInfERealSubgradGlidingTraj`. -/
theorem IsInfERealSubgradGlidingTraj.step_eq {X : Set H} {F : H → EReal} {α β : ℕ → ℝ}
    {x y z g : ℕ → H} (htraj : IsInfERealSubgradGlidingTraj X F α β x y z g)
    {s : ℕ} (hs : 1 ≤ s) :
    x (s + 1) = subgradGlidingStep X (α s) (β s) (g s) (x s) := by
  rw [subgradGlidingStep_def, htraj.2.2.2.2 s hs, htraj.2.2.2.1 s hs, htraj.2.2.1 s hs]

/-- Every iterate `x s` (`1 ≤ s`) of an extended-real trajectory starting in `interior X` with
`0 ≤ β s < 1` remains in `interior X`. -/
theorem IsInfERealSubgradGlidingTraj.mem_interior {X : Set H} {F : H → EReal} {α β : ℕ → ℝ}
    {x y z g : ℕ → H} (hclosed : IsClosed X) (hconv : Convex ℝ X)
    (htraj : IsInfERealSubgradGlidingTraj X F α β x y z g) (hx1 : x 1 ∈ interior X)
    (hβ0 : ∀ s, 1 ≤ s → 0 ≤ β s) (hβ1 : ∀ s, 1 ≤ s → β s < 1) {s : ℕ} (hs : 1 ≤ s) :
    x s ∈ interior X := by
  induction s, hs using Nat.le_induction with
  | base => exact hx1
  | succ m hm ih =>
    rw [htraj.step_eq hm]
    exact subgradGlidingStep_mem_interior hclosed hconv (hβ0 m hm) (hβ1 m hm) ih

end ERealTraj

/-- Closed-form coordinatewise metric projection onto `example2Set = [0, 1] × [-1, 1]`. -/
theorem metricProj_example2Set_apply (y : EuclideanSpace ℝ (Fin 2)) :
    Optimization.metricProj example2Set y =
      WithLp.toLp 2 ![max 0 (min 1 (y 0)), max (-1) (min 1 (y 1))] := by
  symm
  rw [Optimization.eq_metricProj_iff ⟨0, zero_mem_example2Set⟩ example2Set_isClosed
    example2Set_convex]
  refine ⟨mem_example2Set_iff.mpr ⟨⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩,
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩, fun z hz ↦ ?_⟩
  rw [mem_example2Set_iff] at hz
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
  change (z 0 - max 0 (min 1 (y 0))) * (y 0 - max 0 (min 1 (y 0))) +
      (z 1 - max (-1) (min 1 (y 1))) * (y 1 - max (-1) (min 1 (y 1))) ≤ 0
  have hterm : ∀ (a b t u : ℝ), a ≤ b → u ∈ Set.Icc a b →
      (u - max a (min b t)) * (t - max a (min b t)) ≤ 0 := fun a b t u hab hu ↦ by
    rcases lt_or_ge t a with hlt | hge
    · rw [max_eq_left ((min_le_right b t).trans hlt.le)]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu.1) (sub_nonpos.mpr hlt.le)
    · rcases le_or_gt t b with hle | hgt
      · rw [min_eq_right hle, max_eq_right hge, sub_self, mul_zero]
      · rw [min_eq_left hgt.le, max_eq_right hab]
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu.2) (sub_nonneg.mpr hgt.le)
  exact add_nonpos (hterm 0 1 (y 0) (z 0) zero_le_one hz.1)
    (hterm (-1) 1 (y 1) (z 1) (by norm_num) hz.2)

/-- Coordinate 0 of the metric projection onto `example2Set`. -/
theorem metricProj_example2Set_coord_zero (y : EuclideanSpace ℝ (Fin 2)) :
    Optimization.metricProj example2Set y 0 = max 0 (min 1 (y 0)) := by
  rw [metricProj_example2Set_apply]; rfl

/-- Coordinate 1 of the metric projection onto `example2Set`. -/
theorem metricProj_example2Set_coord_one (y : EuclideanSpace ℝ (Fin 2)) :
    Optimization.metricProj example2Set y 1 = max (-1) (min 1 (y 1)) := by
  rw [metricProj_example2Set_apply]; rfl

/-! ### 2. Lemma 7.1: subgradient angle and descent geometry -/

section Geometry

/-- Gradient vector `(-2 * x₁² / x₀³, 2 * x₁ / x₀²)` of `z ↦ ‖example2Grad z‖` for `x₀ > 0`. -/
def example2GradNormGrad (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-(2 * x 1 ^ 2 / x 0 ^ 3), 2 * x 1 / x 0 ^ 2]

theorem example2GradNormGrad_def :
    example2GradNormGrad = fun x ↦ WithLp.toLp 2 ![-(2 * x 1 ^ 2 / x 0 ^ 3), 2 * x 1 / x 0 ^ 2] :=
  by rfl

@[simp, grind =]
theorem example2GradNormGrad_apply (x : EuclideanSpace ℝ (Fin 2)) :
    example2GradNormGrad x = WithLp.toLp 2 ![-(2 * x 1 ^ 2 / x 0 ^ 3), 2 * x 1 / x 0 ^ 2] := by
  rfl

theorem example2GradNormGrad_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    example2GradNormGrad x 0 = -(2 * x 1 ^ 2 / x 0 ^ 3) := by rfl

theorem example2GradNormGrad_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    example2GradNormGrad x 1 = 2 * x 1 / x 0 ^ 2 := by rfl

/-- For `0 < x 0`, `z ↦ ‖example2Grad z‖` has gradient `example2GradNormGrad x` at `x`. -/
theorem example2GradNorm_hasGradientAt {x : EuclideanSpace ℝ (Fin 2)} (hx0 : 0 < x 0) :
    HasGradientAt (fun z ↦ ‖example2Grad z‖) (example2GradNormGrad x) x := by
  set p₀ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0
  set p₁ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hp₀ : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) p₀ x := p₀.hasFDerivAt
  have hp₁ : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) p₁ x := p₁.hasFDerivAt
  have hsq₁ : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1 ^ 2) ((2 * x 1) • p₁) x := by
    simpa [pow_one] using hp₁.pow 2
  have hinv : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 0 ^ 2)⁻¹)
      ((-(2 * x 0) / (x 0 ^ 2) ^ 2) • p₀) x := by
    have hsq₀ : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 ^ 2) ((2 * x 0) • p₀) x := by
      simpa [pow_one] using hp₀.pow 2
    refine ((hasDerivAt_inv (pow_ne_zero 2 hx0.ne')).comp_hasFDerivAt x hsq₀).congr_fderiv ?_
    ext v; simp only [smul_apply, smul_eq_mul]; ring
  have hrat : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ 1 + z 1 ^ 2 / z 0 ^ 2)
      ((x 1 ^ 2) • ((-(2 * x 0) / (x 0 ^ 2) ^ 2) • p₀) + (x 0 ^ 2)⁻¹ • ((2 * x 1) • p₁)) x := by
    simpa only [div_eq_mul_inv, smul_eq_mul] using (hsq₁.fun_mul hinv).const_add 1
  have heq : (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖example2Grad z‖) =ᶠ[𝓝 x]
      fun z : EuclideanSpace ℝ (Fin 2) ↦ 1 + z 1 ^ 2 / z 0 ^ 2 := by
    filter_upwards [(isOpen_lt continuous_const p₀.continuous).mem_nhds hx0] with z hz
    rw [example2Grad_norm hz.ne', div_pow]
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hrat.congr_of_eventuallyEq heq).congr_fderiv ?_
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two,
    example2GradNormGrad_apply_zero, example2GradNormGrad_apply_one, RCLike.inner_apply,
    conj_trivial, add_apply, smul_apply, PiLp.proj_apply, smul_eq_mul, p₀, p₁]
  field_simp [hx0.ne']

/-- Exact Euclidean norm of `example2GradNormGrad x` for `0 < x 0`. -/
theorem example2GradNormGrad_norm {x : EuclideanSpace ℝ (Fin 2)} (hx0 : 0 < x 0) :
    ‖example2GradNormGrad x‖ = 2 * |x 1| * ‖x‖ / x 0 ^ 3 := by
  have hnx : ‖x‖ = Real.sqrt (x 0 ^ 2 + x 1 ^ 2) := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  have hsq_id : (-(2 * x 1 ^ 2 / x 0 ^ 3)) ^ 2 + (2 * x 1 / x 0 ^ 2) ^ 2 =
      (2 * |x 1| / x 0 ^ 3) ^ 2 * (x 0 ^ 2 + x 1 ^ 2) := by
    rw [div_pow (2 * |x 1|), mul_pow, sq_abs (x 1)]
    field_simp [hx0.ne']; ring
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [example2GradNormGrad_apply_zero, example2GradNormGrad_apply_one, Real.norm_eq_abs,
    sq_abs]
  rw [hsq_id, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), hnx]
  ring

/-- Lemma 7.1 (first identity): for `0 < x 0`,
`angle x e₁ = angle (-example2Grad x) (-x)`. -/
theorem example2_subgrad_angle_eq {x : EuclideanSpace ℝ (Fin 2)} (hx0 : 0 < x 0) :
    let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    InnerProductGeometry.angle x e₁ =
      InnerProductGeometry.angle (-example2Grad x) (-x) := by
  intro e₁
  have hx_norm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr fun h ↦ hx0.ne' (by rw [h]; simp)
  have he₁_norm : ‖e₁‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [e₁]
  have hg_norm : ‖example2Grad x‖ = 1 + (x 1 / x 0) ^ 2 := example2Grad_norm hx0.ne'
  have hg_pos : 0 < ‖example2Grad x‖ := by rw [hg_norm]; positivity
  have hinner_xe : ⟪x, e₁⟫_ℝ / (‖x‖ * ‖e₁‖) = x 0 / ‖x‖ := by
    rw [he₁_norm, mul_one, PiLp.inner_apply, Fin.sum_univ_two]
    simp [e₁]
  have hinner_gx : ⟪example2Grad x, x⟫_ℝ = x 0 * ‖example2Grad x‖ := by
    rw [hg_norm, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [example2Grad_apply_zero, example2Grad_apply_one, RCLike.inner_apply, conj_trivial]
    field_simp [hx0.ne']; ring
  rw [InnerProductGeometry.angle_neg_neg, InnerProductGeometry.angle, InnerProductGeometry.angle,
    hinner_xe, hinner_gx, mul_comm (‖example2Grad x‖) ‖x‖, mul_div_mul_right _ _ hg_pos.ne']

/-- Lemma 7.1 (descent direction): when `0 < x 0` and `x 1 ≠ 0`, `-g` has
strictly negative inner product with `example2GradNormGrad x` (so `π / 2 < angle (-g) (∇‖g‖)`). -/
theorem example2_neg_subgrad_descent {x : EuclideanSpace ℝ (Fin 2)} (hx0 : 0 < x 0)
    (hx1 : x 1 ≠ 0) :
    ⟪-example2Grad x, example2GradNormGrad x⟫_ℝ < 0 ∧
      Real.pi / 2 < InnerProductGeometry.angle (-example2Grad x) (example2GradNormGrad x) := by
  have hinner : ⟪example2Grad x, example2GradNormGrad x⟫_ℝ =
      2 * x 1 ^ 2 / x 0 ^ 3 * (1 + (x 1 / x 0) ^ 2) := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [example2Grad_apply_zero, example2Grad_apply_one, example2GradNormGrad_apply_zero,
      example2GradNormGrad_apply_one, RCLike.inner_apply, conj_trivial]
    field_simp [hx0.ne']; ring
  have hpos : 0 < ⟪example2Grad x, example2GradNormGrad x⟫_ℝ := by
    rw [hinner]; exact mul_pos (div_pos (mul_pos zero_lt_two (sq_pos_of_ne_zero hx1))
      (pow_pos hx0 3)) (by positivity)
  have hneg : ⟪-example2Grad x, example2GradNormGrad x⟫_ℝ < 0 := by
    rw [inner_neg_left]; linarith
  exact ⟨hneg, InnerProductGeometry.inner_neg_iff_pi_div_two_lt_angle.mp hneg⟩

/-- Lemma 7.1 (angle identity): when `0 < x 0` and `x 1 ≠ 0`,
`angle (-example2Grad x) (example2GradNormGrad x) = π / 2 + angle x e₁`. -/
theorem example2_neg_subgrad_normGrad_angle {x : EuclideanSpace ℝ (Fin 2)} (hx0 : 0 < x 0)
    (hx1 : x 1 ≠ 0) :
    let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    InnerProductGeometry.angle (-example2Grad x) (example2GradNormGrad x) =
      Real.pi / 2 + InnerProductGeometry.angle x e₁ := by
  intro e₁
  have hx_norm_sq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hx_norm_pos : 0 < ‖x‖ := norm_pos_iff.mpr fun h ↦ hx0.ne' (by rw [h]; simp)
  have he₁_norm : ‖e₁‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [e₁]
  have hcos_xe : ⟪x, e₁⟫_ℝ / (‖x‖ * ‖e₁‖) = x 0 / ‖x‖ := by
    rw [he₁_norm, mul_one, PiLp.inner_apply, Fin.sum_univ_two]; simp [e₁]
  have hangle_nonneg : 0 ≤ InnerProductGeometry.angle x e₁ := InnerProductGeometry.angle_nonneg _ _
  have hangle_le : InnerProductGeometry.angle x e₁ ≤ Real.pi / 2 := by
    by_contra hlt; push Not at hlt
    exact absurd (InnerProductGeometry.inner_nonpos_iff_pi_div_two_le_angle.mpr hlt.le)
      (not_le.mpr (by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [e₁, hx0]))
  have hsin_xe : Real.sin (InnerProductGeometry.angle x e₁) = |x 1| / ‖x‖ := by
    rw [InnerProductGeometry.angle, hcos_xe, Real.sin_arccos,
      show 1 - (x 0 / ‖x‖) ^ 2 = (|x 1| / ‖x‖) ^ 2 by
        rw [div_pow, div_pow, sq_abs]
        field_simp [hx_norm_pos.ne']
        linarith [hx_norm_sq],
      Real.sqrt_sq (by positivity)]
  have hcos_sum : Real.cos (Real.pi / 2 + InnerProductGeometry.angle x e₁) = -(|x 1| / ‖x‖) := by
    rw [Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two, hsin_xe]; ring
  have hg_norm : ‖example2Grad x‖ = 1 + (x 1 / x 0) ^ 2 := example2Grad_norm hx0.ne'
  have hg_pos : 0 < ‖example2Grad x‖ := by rw [hg_norm]; positivity
  have hn_norm : ‖example2GradNormGrad x‖ = 2 * |x 1| * ‖x‖ / x 0 ^ 3 :=
    example2GradNormGrad_norm hx0
  have hinner_gn : ⟪-example2Grad x, example2GradNormGrad x⟫_ℝ =
      -(2 * x 1 ^ 2 / x 0 ^ 3 * ‖example2Grad x‖) := by
    rw [inner_neg_left, hg_norm, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [example2Grad_apply_zero, example2Grad_apply_one, example2GradNormGrad_apply_zero,
      example2GradNormGrad_apply_one, RCLike.inner_apply, conj_trivial]
    field_simp [hx0.ne']; ring
  have hratio : ⟪-example2Grad x, example2GradNormGrad x⟫_ℝ /
      (‖-example2Grad x‖ * ‖example2GradNormGrad x‖) = -(|x 1| / ‖x‖) := by
    rw [norm_neg, hinner_gn, hn_norm]
    have hsq_abs : x 1 ^ 2 = |x 1| * |x 1| := by rw [← sq_abs (x 1), sq]
    rw [hsq_abs]
    field_simp [hg_pos.ne', (abs_pos.mpr hx1).ne', hx0.ne', hx_norm_pos.ne']
  rw [InnerProductGeometry.angle, hratio, ← hcos_sum,
    Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith)]

/-- Combined statement of Lemma 7.1. -/
theorem example2_geometry {x : EuclideanSpace ℝ (Fin 2)} (hx0 : 0 < x 0) :
    let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    HasGradientAt (fun z ↦ ‖example2Grad z‖) (example2GradNormGrad x) x ∧
      InnerProductGeometry.angle x e₁ = InnerProductGeometry.angle (-example2Grad x) (-x) ∧
      (x 1 ≠ 0 →
        ⟪-example2Grad x, example2GradNormGrad x⟫_ℝ < 0 ∧
        InnerProductGeometry.angle (-example2Grad x) (example2GradNormGrad x) =
          Real.pi / 2 + InnerProductGeometry.angle x e₁) :=
  ⟨example2GradNorm_hasGradientAt hx0, example2_subgrad_angle_eq hx0, fun hx1 ↦
    ⟨(example2_neg_subgrad_descent hx0 hx1).1, example2_neg_subgrad_normGrad_angle hx0 hx1⟩⟩

end Geometry

/-! ### 3. Single-step cone invariance and Claim (bounded subgradient norms) -/

section ConeAndClaim

private lemma cone_invariance_lower_small_t {x y z : EuclideanSpace ℝ (Fin 2)} {α t : ℝ}
    (hx_int : x ∈ interior example2Set) (hx0_pos : 0 < x 0) (hx0_lt1 : x 0 < 1)
    (ht_pos : 0 < t) (hx1_eq : x 1 = t * x 0) (hα : 0 < α)
    (hstep : α * ‖example2Grad x‖ ≤ (2 / 3 : ℝ) * ‖x‖) (h3t_pos : 0 < 3 - t ^ 2)
    (hy0 : y 0 = x 0 - α * (1 - t ^ 2)) (hy1 : y 1 = t * x 0 - 2 * α * t)
    (hz0 : z 0 = max 0 (min 1 (y 0))) (hz1_eq : z 1 = max (-1) (y 1))
    (hz_eq : z = Optimization.metricProj example2Set y)
    (hy_eq : y = x - α • example2Grad x) : -(t * z 0) ≤ z 1 := by
  let g := example2Grad x
  let lamE : ℝ := 2 * x 0 / (3 - t ^ 2)
  have hlamE_pos : 0 < lamE := div_pos (mul_pos zero_lt_two hx0_pos) h3t_pos
  let E₀ : ℝ := x 0 * (1 + t ^ 2) / (3 - t ^ 2)
  let E₁ : ℝ := -(t * E₀)
  let E : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![E₀, E₁]
  have hE₀_pos : 0 < E₀ := div_pos (mul_pos hx0_pos (by positivity)) h3t_pos
  have hE_eq : E = x - lamE • g := by
    ext i; fin_cases i
    · change E₀ = x 0 - lamE * example2Grad x 0
      rw [example2Grad_apply_zero, hx1_eq, mul_div_cancel_right₀ _ hx0_pos.ne']
      dsimp [E₀, lamE]; field_simp [h3t_pos.ne']; ring
    · change E₁ = x 1 - lamE * example2Grad x 1
      rw [example2Grad_apply_one, hx1_eq]
      dsimp [E₁, E₀, lamE]; field_simp [hx0_pos.ne', h3t_pos.ne']; ring
  by_cases hE_mem : E ∈ example2Set
  · have hnorm_g : ‖g‖ = 1 + t ^ 2 := by
      rw [show g = example2Grad x from rfl, example2Grad_norm hx0_pos.ne', hx1_eq,
        mul_div_cancel_right₀ _ hx0_pos.ne']
    have hx_norm : ‖x‖ = x 0 * Real.sqrt (1 + t ^ 2) := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [hx1_eq, Real.norm_eq_abs, sq_abs]
      rw [show x 0 ^ 2 + (t * x 0) ^ 2 = x 0 ^ 2 * (1 + t ^ 2) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hx0_pos.le]
    have hlam_bound : (2 / 3 : ℝ) * ‖x‖ < lamE * ‖g‖ := by
      have hsq : ((2 / 3 : ℝ) * ‖x‖) ^ 2 < (lamE * ‖g‖) ^ 2 := by
        rw [hx_norm, hnorm_g, show lamE = 2 * x 0 / (3 - t ^ 2) from rfl,
          mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
        have hdiff : (2 * x 0 / (3 - t ^ 2)) ^ 2 * (1 + t ^ 2) ^ 2 -
            (2 / 3 * x 0) ^ 2 * (1 + t ^ 2) =
            4 / 9 * x 0 ^ 2 * (1 + t ^ 2) * t ^ 2 * (15 - t ^ 2) / (3 - t ^ 2) ^ 2 := by
          field_simp [h3t_pos.ne']; ring
        have h15 : 0 < 15 - t ^ 2 := by linarith only [h3t_pos]
        have hpos : 0 < 4 / 9 * x 0 ^ 2 * (1 + t ^ 2) * t ^ 2 * (15 - t ^ 2) /
            (3 - t ^ 2) ^ 2 := by positivity
        linarith only [hdiff, hpos]
      by_contra hle; push Not at hle
      have h1 : (lamE * ‖g‖) ^ 2 ≤ ((2 / 3 : ℝ) * ‖x‖) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hlamE_pos.le (norm_nonneg g)) hle 2
      linarith only [hsq, h1]
    have hα_lt : α < lamE := by
      have hg_pos : 0 < ‖g‖ := by rw [hnorm_g]; positivity
      exact lt_of_mul_lt_mul_right (hstep.trans_lt hlam_bound) hg_pos.le
    have hy_combo : y = (1 - α / lamE) • x + (α / lamE) • E := by
      rw [hy_eq, hE_eq, smul_sub, smul_smul, div_mul_cancel₀ _ hlamE_pos.ne']; module
    have hy_mem : y ∈ example2Set := by
      rw [hy_combo]
      exact example2Set_convex (interior_subset hx_int) hE_mem
        (sub_nonneg.mpr (div_le_one_of_le₀ hα_lt.le hlamE_pos.le))
        (div_nonneg hα.le hlamE_pos.le) (sub_add_cancel 1 _)
    have hz_eq_y : z = y := by rw [hz_eq]; exact Optimization.metricProj_eq_self hy_mem
    have hy_cone : -(t * y 0) ≤ y 1 := by
      rw [hy0, hy1]
      have h1 : α * (3 - t ^ 2) ≤ 2 * x 0 := (le_div_iff₀ h3t_pos).mp hα_lt.le
      nlinarith only [mul_le_mul_of_nonneg_right h1 ht_pos.le]
    rw [hz_eq_y]; exact hy_cone
  · have ht_gt1 : 1 < t := by
      by_contra hle; push Not at hle
      have hfrac : (1 + t ^ 2) / (3 - t ^ 2) ≤ 1 := by
        rw [div_le_one h3t_pos]; nlinarith only [hle, ht_pos]
      have hE₀_lt1 : E₀ < 1 := by
        have hE₀_eq : E₀ = x 0 * ((1 + t ^ 2) / (3 - t ^ 2)) := by dsimp [E₀]; ring
        rw [hE₀_eq]; nlinarith only [hfrac, hx0_pos, hx0_lt1]
      have hE₁_ge : -1 ≤ E₁ := by
        dsimp [E₁]; nlinarith only [hle, hE₀_pos, hE₀_lt1]
      have hE₁_le : E₁ ≤ 1 := by
        dsimp [E₁]; nlinarith only [ht_pos, hE₀_pos]
      exact hE_mem (mem_example2Set_iff.mpr ⟨⟨hE₀_pos.le, hE₀_lt1.le⟩, ⟨hE₁_ge, hE₁_le⟩⟩)
    have hE₁_lt : E₁ < -1 := by
      rcases le_or_gt E₀ 1 with hle | hgt
      · by_contra hge; push Not at hge
        have hE₁_le1 : E₁ ≤ 1 := by dsimp [E₁]; nlinarith only [ht_pos, hE₀_pos]
        exact hE_mem (mem_example2Set_iff.mpr ⟨⟨hE₀_pos.le, hle⟩, ⟨hge, hE₁_le1⟩⟩)
      · dsimp [E₁]; nlinarith only [ht_gt1, hgt]
    have h1_lt_tE₀ : 1 < t * E₀ := by dsimp [E₁] at hE₁_lt; linarith only [hE₁_lt]
    have hy0_pos : 0 < y 0 := by
      have h1t2 : 1 - t ^ 2 < 0 := by nlinarith only [ht_gt1]
      have hα_neg : α * (1 - t ^ 2) < 0 := mul_neg_of_pos_of_neg hα h1t2
      linarith only [hy0, hx0_pos, hα_neg]
    rcases le_or_gt α lamE with hα_le | hlam_lt
    · rcases le_or_gt 1 (y 0) with hy0_ge1 | hy0_lt1
      · have hz0_eq : z 0 = 1 := by rw [hz0, min_eq_left hy0_ge1, max_eq_right zero_le_one]
        have hz1_ge : -1 ≤ z 1 := by rw [hz1_eq]; exact le_max_left _ _
        rw [hz0_eq, mul_one]; linarith only [ht_gt1, hz1_ge]
      · have hz0_eq : z 0 = y 0 := by rw [hz0, min_eq_right hy0_lt1.le, max_eq_right hy0_pos.le]
        have h1 : α * (3 - t ^ 2) ≤ 2 * x 0 := (le_div_iff₀ h3t_pos).mp hα_le
        have hy_cone : -(t * y 0) ≤ y 1 := by
          rw [hy0, hy1]
          nlinarith only [mul_le_mul_of_nonneg_right h1 ht_pos.le]
        rw [hz0_eq, hz1_eq]; exact hy_cone.trans (le_max_right _ _)
    · have hE₀_eq : E₀ = x 0 - lamE * (1 - t ^ 2) := by
        dsimp [E₀, lamE]; field_simp [h3t_pos.ne']; ring
      have hE₀_lt_y0 : E₀ < y 0 := by
        have h1t2 : 0 < t ^ 2 - 1 := by nlinarith only [ht_gt1]
        have hpos : 0 < (α - lamE) * (t ^ 2 - 1) := mul_pos (sub_pos.mpr hlam_lt) h1t2
        linarith only [hy0, hE₀_eq, hpos]
      have hz1_ge : -1 ≤ z 1 := by rw [hz1_eq]; exact le_max_left _ _
      rcases le_or_gt 1 (y 0) with hy0_ge1 | hy0_lt1
      · have hz0_eq : z 0 = 1 := by rw [hz0, min_eq_left hy0_ge1, max_eq_right zero_le_one]
        rw [hz0_eq, mul_one]; linarith only [ht_gt1, hz1_ge]
      · have hz0_eq : z 0 = y 0 := by rw [hz0, min_eq_right hy0_lt1.le, max_eq_right hy0_pos.le]
        have h1_lt_ty0 : 1 < t * y 0 := by nlinarith only [h1_lt_tE₀, hE₀_lt_y0, ht_pos]
        rw [hz0_eq]; linarith only [h1_lt_ty0, hz1_ge]

private lemma cone_invariance_pos_y1 {x : EuclideanSpace ℝ (Fin 2)} {α : ℝ}
    (hx_int : x ∈ interior example2Set) (hx1_pos : 0 < x 1) (hα : 0 < α)
    (hstep : α * ‖example2Grad x‖ ≤ (2 / 3 : ℝ) * ‖x‖) :
    let z := Optimization.metricProj example2Set (x - α • example2Grad x)
    z ∈ example2Set ∧ |z 1| ≤ (x 1 / x 0) * z 0 := by
  intro z
  have hx := mem_interior_example2Set_iff.mp hx_int
  have hx0_pos : 0 < x 0 := hx.1.1
  have hx0_lt1 : x 0 < 1 := hx.1.2
  have hx1_lt1 : x 1 < 1 := hx.2.2
  let t : ℝ := x 1 / x 0
  have ht_pos : 0 < t := div_pos hx1_pos hx0_pos
  have hx1_eq : x 1 = t * x 0 := (div_mul_cancel₀ (x 1) hx0_pos.ne').symm
  let y : EuclideanSpace ℝ (Fin 2) := x - α • example2Grad x
  have hy_eq : y = x - α • example2Grad x := rfl
  have hy0 : y 0 = x 0 - α * (1 - t ^ 2) := by
    change (x - α • example2Grad x) 0 = x 0 - α * (1 - t ^ 2)
    rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, example2Grad_apply_zero]
  have hy1 : y 1 = t * x 0 - 2 * α * t := by
    change (x - α • example2Grad x) 1 = t * x 0 - 2 * α * t
    rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, example2Grad_apply_one, hx1_eq]
    field_simp [hx0_pos.ne']
  have hz0 : z 0 = max 0 (min 1 (y 0)) := metricProj_example2Set_coord_zero y
  have hy1_lt1 : y 1 < 1 := by
    have h2αt : 0 < 2 * α * t := by positivity
    linarith only [hy1, hx1_eq, hx1_lt1, h2αt]
  have hz1_eq : z 1 = max (-1) (y 1) := by
    rw [show z = Optimization.metricProj example2Set y from rfl, metricProj_example2Set_coord_one,
      min_eq_right hy1_lt1.le]
  have hz_mem : z ∈ example2Set :=
    Optimization.metricProj_mem ⟨0, zero_mem_example2Set⟩ example2Set_isClosed example2Set_convex y
  have hupper : z 1 ≤ t * z 0 := by
    rcases le_or_gt (y 1) (-1) with hy1_le | hy1_gt
    · have hz1_m1 : z 1 = -1 := by rw [hz1_eq, max_eq_left hy1_le]
      have hz0_nn : 0 ≤ z 0 := by rw [hz0]; exact le_max_left _ _
      rw [hz1_m1]; nlinarith only [ht_pos, hz0_nn]
    · have hz1_y1 : z 1 = y 1 := by rw [hz1_eq, max_eq_right hy1_gt.le]
      have hx2α_le1 : x 0 - 2 * α ≤ 1 := by linarith only [hx0_lt1, hα]
      have hx2α_ley0 : x 0 - 2 * α ≤ y 0 := by
        rw [hy0]
        have hpos : 0 ≤ α * (1 + t ^ 2) := by positivity
        linarith only [hpos]
      have hx2α_lez0 : x 0 - 2 * α ≤ z 0 := by
        rw [hz0]; exact (le_min hx2α_le1 hx2α_ley0).trans (le_max_right _ _)
      rw [hz1_y1, hy1]
      nlinarith only [mul_le_mul_of_nonneg_right hx2α_lez0 ht_pos.le]
  have hlower : -(t * z 0) ≤ z 1 := by
    rcases lt_or_ge (t ^ 2) 3 with h3t | h3t
    · exact cone_invariance_lower_small_t hx_int hx0_pos hx0_lt1 ht_pos hx1_eq hα hstep
        (by linarith only [h3t]) hy0 hy1 hz0 hz1_eq rfl hy_eq
    · have ht_gt1 : 1 < t := by
        by_contra hle; push Not at hle
        nlinarith only [ht_pos, hle, h3t]
      have hy0_pos : 0 < y 0 := by
        have h1t2 : 1 - t ^ 2 < 0 := by linarith only [h3t]
        have hneg : α * (1 - t ^ 2) < 0 := mul_neg_of_pos_of_neg hα h1t2
        linarith only [hy0, hx0_pos, hneg]
      have hz1_ge : -1 ≤ z 1 := by rw [hz1_eq]; exact le_max_left _ _
      rcases le_or_gt 1 (y 0) with hy0_ge1 | hy0_lt1
      · have hz0_eq : z 0 = 1 := by rw [hz0, min_eq_left hy0_ge1, max_eq_right zero_le_one]
        rw [hz0_eq, mul_one]; linarith only [ht_gt1, hz1_ge]
      · have hz0_eq : z 0 = y 0 := by rw [hz0, min_eq_right hy0_lt1.le, max_eq_right hy0_pos.le]
        have hy_cone : -(t * y 0) ≤ y 1 := by
          have hnonneg : 0 ≤ t * (2 * x 0 + α * (t ^ 2 - 3)) := by
            have h1 : 0 ≤ α * (t ^ 2 - 3) := mul_nonneg hα.le (by linarith only [h3t])
            have h2 : 0 ≤ 2 * x 0 + α * (t ^ 2 - 3) := by linarith only [hx0_pos, h1]
            exact mul_nonneg ht_pos.le h2
          rw [hy0, hy1]
          linarith only [hnonneg]
        rw [hz0_eq, hz1_eq]; exact hy_cone.trans (le_max_right _ _)
  exact ⟨hz_mem, abs_le.mpr ⟨hlower, hupper⟩⟩

/-- Single-step cone invariance for SGM on Example 2 (`Section 7, Claim`): if
`x ∈ interior example2Set`, `0 < α`, `0 ≤ β < 1`, and `α * ‖example2Grad x‖ ≤ (2 / 3) * ‖x‖`,
then `x' = subgradGlidingStep example2Set α β (example2Grad x) x` remains in
`interior example2Set`, satisfies `|x' 1| / x' 0 ≤ |x 1| / x 0`, and satisfies
`‖example2Grad x'‖ ≤ ‖example2Grad x‖`. -/
theorem example2_sgm_step_cone_invariance {x : EuclideanSpace ℝ (Fin 2)} {α β : ℝ}
    (hx_int : x ∈ interior example2Set) (hα : 0 < α) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hstep : α * ‖example2Grad x‖ ≤ (2 / 3 : ℝ) * ‖x‖) :
    let x' := subgradGlidingStep example2Set α β (example2Grad x) x
    x' ∈ interior example2Set ∧ |x' 1| / x' 0 ≤ |x 1| / x 0 ∧
      ‖example2Grad x'‖ ≤ ‖example2Grad x‖ := by
  intro x'
  let z := Optimization.metricProj example2Set (x - α • example2Grad x)
  have hx'_int : x' ∈ interior example2Set :=
    subgradGlidingStep_mem_interior example2Set_isClosed example2Set_convex hβ0 hβ1 hx_int
  have hx := mem_interior_example2Set_iff.mp hx_int
  have hx0_pos : 0 < x 0 := hx.1.1
  have hx'0_pos : 0 < x' 0 := (mem_interior_example2Set_iff.mp hx'_int).1.1
  have hz_cone : |z 1| ≤ (|x 1| / x 0) * z 0 := by
    rcases lt_trichotomy (x 1) 0 with hx1_neg | hx1_zero | hx1_pos
    · let σ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
        fun u ↦ WithLp.toLp 2 ![u 0, -u 1]
      have hσx_int : σ x ∈ interior example2Set := by
        rw [mem_interior_example2Set_iff]
        refine ⟨⟨hx.1.1, hx.1.2⟩, ⟨?_, ?_⟩⟩
        · change -1 < -x 1; linarith only [hx.2.2]
        · change -x 1 < 1; linarith only [hx.2.1]
      have hσx1_pos : 0 < (σ x) 1 := by change 0 < -x 1; linarith only [hx1_neg]
      have hσ_grad : example2Grad (σ x) = σ (example2Grad x) := by
        ext i; fin_cases i
        · change example2Grad (σ x) 0 = example2Grad x 0
          rw [example2Grad_apply_zero, example2Grad_apply_zero]
          change 1 - (-x 1 / x 0) ^ 2 = 1 - (x 1 / x 0) ^ 2
          rw [neg_div, neg_sq]
        · change example2Grad (σ x) 1 = -(example2Grad x 1)
          rw [example2Grad_apply_one, example2Grad_apply_one]
          change 2 * (-x 1) / x 0 = -(2 * x 1 / x 0)
          ring
      have hσ_grad_norm : ‖example2Grad (σ x)‖ = ‖example2Grad x‖ := by
        rw [example2Grad_norm (by change x 0 ≠ 0; exact hx0_pos.ne'),
          example2Grad_norm hx0_pos.ne']
        change 1 + (-x 1 / x 0) ^ 2 = 1 + (x 1 / x 0) ^ 2
        rw [neg_div, neg_sq]
      have hσ_norm : ‖σ x‖ = ‖x‖ := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp [σ, Real.norm_eq_abs, sq_abs]
      have hσ_step : α * ‖example2Grad (σ x)‖ ≤ (2 / 3 : ℝ) * ‖σ x‖ := by
        rwa [hσ_grad_norm, hσ_norm]
      have hσy : σ x - α • example2Grad (σ x) = σ (x - α • example2Grad x) := by
        rw [hσ_grad]; ext i; fin_cases i
        · change (σ x - α • σ (example2Grad x)) 0 = (x - α • example2Grad x) 0
          simp [σ]
        · change (σ x - α • σ (example2Grad x)) 1 = -((x - α • example2Grad x) 1)
          simp [σ]; ring
      have hσ_proj : ∀ u : EuclideanSpace ℝ (Fin 2),
          Optimization.metricProj example2Set (σ u) = σ (Optimization.metricProj example2Set u) :=
        fun u ↦ by
          ext i; fin_cases i
          · change Optimization.metricProj example2Set (σ u) 0 =
              Optimization.metricProj example2Set u 0
            rw [metricProj_example2Set_coord_zero, metricProj_example2Set_coord_zero]; rfl
          · change Optimization.metricProj example2Set (σ u) 1 =
              -(Optimization.metricProj example2Set u 1)
            rw [metricProj_example2Set_coord_one, metricProj_example2Set_coord_one]
            change max (-1) (min 1 (-u 1)) = -max (-1) (min 1 (u 1))
            simp only [max_def, min_def]
            split_ifs <;> linarith
      have hpos := (cone_invariance_pos_y1 hσx_int hσx1_pos hα hσ_step).2
      rw [hσy, hσ_proj] at hpos
      change |-(z 1)| ≤ (-x 1 / x 0) * z 0 at hpos
      rwa [abs_neg, ← abs_of_neg hx1_neg] at hpos
    · have hz1_eq : z 1 = 0 := by
        rw [show z = Optimization.metricProj example2Set (x - α • example2Grad x) from rfl,
          metricProj_example2Set_coord_one, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          example2Grad_apply_one, hx1_zero]
        norm_num
      have hz0_nn : 0 ≤ z 0 := by
        rw [show z = Optimization.metricProj example2Set (x - α • example2Grad x) from rfl,
          metricProj_example2Set_coord_zero]
        exact le_max_left _ _
      rw [hz1_eq, abs_zero, hx1_zero, abs_zero, zero_div, zero_mul]
    · have hpos := (cone_invariance_pos_y1 hx_int hx1_pos hα hstep).2
      dsimp [z]; rwa [abs_of_pos hx1_pos]
  have hx'_coord0 : x' 0 = (1 - β) * x 0 + β * z 0 := by
    change (subgradGlidingStep example2Set α β (example2Grad x) x) 0 = _
    rw [subgradGlidingStep_def, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul,
      smul_eq_mul]
  have hx'_coord1 : x' 1 = (1 - β) * x 1 + β * z 1 := by
    change (subgradGlidingStep example2Set α β (example2Grad x) x) 1 = _
    rw [subgradGlidingStep_def, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul,
      smul_eq_mul]
  have habs_x'1 : |x' 1| ≤ (|x 1| / x 0) * x' 0 := calc
    |x' 1| = |(1 - β) * x 1 + β * z 1| := by rw [hx'_coord1]
    _ ≤ |(1 - β) * x 1| + |β * z 1| := abs_add_le _ _
    _ = (1 - β) * |x 1| + β * |z 1| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hβ1.le), abs_of_nonneg hβ0]
    _ ≤ (1 - β) * ((|x 1| / x 0) * x 0) + β * ((|x 1| / x 0) * z 0) := by
        rw [div_mul_cancel₀ _ hx0_pos.ne']
        exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hz_cone hβ0)
    _ = (|x 1| / x 0) * x' 0 := by rw [hx'_coord0]; ring
  have hratio_le : |x' 1| / x' 0 ≤ |x 1| / x 0 := (div_le_iff₀ hx'0_pos).mpr habs_x'1
  refine ⟨hx'_int, hratio_le, ?_⟩
  rw [example2Grad_norm hx'0_pos.ne', example2Grad_norm hx0_pos.ne']
  have hsq : (x' 1 / x' 0) ^ 2 ≤ (x 1 / x 0) ^ 2 := by
    have hsq_abs : (|x' 1| / x' 0) ^ 2 ≤ (|x 1| / x 0) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hratio_le 2
    simpa only [div_pow, sq_abs] using hsq_abs
  linarith only [hsq]

private lemma example2_radius_ge_sqrt_two {R : ℝ} (hX : ∀ u ∈ example2Set, ‖u - 0‖ ≤ R) :
    Real.sqrt 2 ≤ R := by
  have h11 : WithLp.toLp 2 ![1, 1] ∈ example2Set := by simp [mem_example2Set_iff]
  have hnorm := hX _ h11
  simp only [sub_zero, EuclideanSpace.norm_eq, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Real.norm_eq_abs, abs_one, one_pow] at hnorm
  norm_num at hnorm
  exact hnorm

private lemma example2_traj_interior_and_grad {R a c : ℝ} {β : ℕ → ℝ}
    {x y z g : ℕ → EuclideanSpace ℝ (Fin 2)} (hC2p : ∀ t, ConditionC2Plus t c β)
    (hx1 : x 1 ∈ interior example2Set)
    (htraj : IsInfERealSubgradGlidingTraj example2Set example2FunEReal
      (adaptiveSubgradStep R a g) β x y z g) :
    0 < c ∧ (∀ s, 1 ≤ s → x s ∈ interior example2Set) ∧
      (∀ s, 1 ≤ s → g s = example2Grad (x s)) := by
  have hc_pos : 0 < c := (conditionC2Plus_iff.mp (hC2p 1)).1
  have hx_int : ∀ s, 1 ≤ s → x s ∈ interior example2Set := fun s hs ↦
    htraj.mem_interior example2Set_isClosed example2Set_convex hx1
      (fun k hk ↦
        (hc_pos.trans_le ((conditionC2Plus_iff.mp (hC2p k)).2 k
          (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩)).1).le)
      (fun k hk ↦ ((conditionC2Plus_iff.mp (hC2p k)).2 k (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩)).2) hs
  have hg_eq : ∀ s, 1 ≤ s → g s = example2Grad (x s) := fun s hs ↦ by
    have hmem := htraj.2.1 s hs
    rwa [example2_erealSubdifferential_onSet_eq_singleton (hx_int s hs),
      Set.mem_singleton_iff] at hmem
  exact ⟨hc_pos, hx_int, hg_eq⟩

/-- **Claim of Section 7** (`Subgradient_Gliding.tex`, line 1579): if an infinite SGM trajectory
on Example 2 starts at `x 1 ∈ interior example2Set` with adaptive step size
`adaptiveSubgradStep R a g` and gliding step sizes satisfying `(C2+)`, and all iterates from index
`S₀ ≥ 1` stay at distance `> ε` from the origin, then the subgradient norms `‖g s‖` remain bounded
for all `s ≥ 1`. -/
theorem example2_sgm_grad_norm_bounded_of_far {R a c ε : ℝ} {S₀ : ℕ} {β : ℕ → ℝ}
    {x y z g : ℕ → EuclideanSpace ℝ (Fin 2)} (hX : ∀ u ∈ example2Set, ‖u - 0‖ ≤ R)
    (hC2p : ∀ t, ConditionC2Plus t c β) (hx1 : x 1 ∈ interior example2Set)
    (htraj : IsInfERealSubgradGlidingTraj example2Set example2FunEReal
      (adaptiveSubgradStep R a g) β x y z g)
    (hε : 0 < ε) (hS₀ : 1 ≤ S₀) (hfar : ∀ s, S₀ ≤ s → ε < ‖x s‖) :
    ∃ S ≥ S₀, ∃ M > 0, ∀ s, 1 ≤ s → ‖g s‖ ≤ M := by
  have hR_pos : 0 < R := (Real.sqrt_pos.mpr zero_lt_two).trans_le (example2_radius_ge_sqrt_two hX)
  obtain ⟨hc_pos, hx_int, hg_eq⟩ := example2_traj_interior_and_grad hC2p hx1 htraj
  have hg1_pos : 0 < ‖g 1‖ := by
    have hx10 := (mem_interior_example2Set_iff.mp (hx_int 1 le_rfl)).1.1
    rw [hg_eq 1 le_rfl, example2Grad_norm hx10.ne']; positivity
  have hGs_pos : ∀ s, 1 ≤ s → 0 < adaptiveSubgradG a g s := fun s hs ↦
    hg1_pos.trans_le
      ((adaptiveSubgradG_one a g).symm.trans_le (adaptiveSubgradG_mono a g le_rfl hs))
  have hα_pos : ∀ s, 1 ≤ s → 0 < adaptiveSubgradStep R a g s := fun s hs ↦ by
    rw [adaptiveSubgradStep_def]
    exact div_pos hR_pos (mul_pos (hGs_pos s hs) (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hs) _))
  let S : ℕ := max S₀ (Nat.floor (9 * R ^ 2 / (4 * ε ^ 2)) + 1)
  have hSS₀ : S₀ ≤ S := le_max_left _ _
  have hS1 : 1 ≤ S := hS₀.trans hSS₀
  have hS_gt : 9 * R ^ 2 / (4 * ε ^ 2) < (S : ℝ) :=
    (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast le_max_right S₀ _)
  have hstep_dec : ∀ s, S ≤ s → ‖g (s + 1)‖ ≤ ‖g s‖ := fun s hs ↦ by
    have hs1 : 1 ≤ s := hS1.trans hs
    have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs1
    have hs_gt : 9 * R ^ 2 / (4 * ε ^ 2) < (s : ℝ) :=
      hS_gt.trans_le (by exact_mod_cast hs)
    have hmul_lt : 9 * R ^ 2 < (s : ℝ) * (4 * ε ^ 2) := (div_lt_iff₀ (by positivity)).mp hs_gt
    have hR_le_ε : R / Real.sqrt s ≤ (2 / 3 : ℝ) * ε := by
      have hsq : (R / Real.sqrt s) ^ 2 < ((2 / 3 : ℝ) * ε) ^ 2 := by
        rw [div_pow, Real.sq_sqrt hs_pos.le, div_lt_iff₀ hs_pos]
        nlinarith only [hmul_lt]
      by_contra hlt; push Not at hlt
      have h1 : ((2 / 3 : ℝ) * ε) ^ 2 ≤ (R / Real.sqrt s) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hlt.le 2
      linarith only [hsq, h1]
    have hstep_le : adaptiveSubgradStep R a g s * ‖example2Grad (x s)‖ ≤ (2 / 3 : ℝ) * ‖x s‖ := by
      rw [← hg_eq s hs1]
      refine (adaptiveSubgradStep_mul_norm_le hR_pos.le g hs1 (hGs_pos s hs1)).trans ?_
      exact hR_le_ε.trans (mul_le_mul_of_nonneg_left (hfar s (hSS₀.trans hs)).le (by positivity))
    have hβs := (conditionC2Plus_iff.mp (hC2p s)).2 s (Finset.mem_Icc.mpr ⟨hs1, le_rfl⟩)
    have hinv := example2_sgm_step_cone_invariance (hx_int s hs1) (hα_pos s hs1)
      (hc_pos.trans_le hβs.1).le hβs.2 hstep_le
    rw [hg_eq (s + 1) (by omega), htraj.step_eq hs1, hg_eq s hs1]
    exact hinv.2.2
  have htail : ∀ s, S ≤ s → ‖g s‖ ≤ ‖g S‖ := fun s hs ↦ by
    induction s, hs using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih => exact (hstep_dec m hm).trans ih
  let M : ℝ := (Finset.Icc 1 S).sup' (Finset.nonempty_Icc.mpr hS1) (fun j ↦ ‖g j‖)
  have hM_pos : 0 < M := hg1_pos.trans_le
    (Finset.le_sup' (s := Finset.Icc 1 S) (fun j ↦ ‖g j‖) (Finset.mem_Icc.mpr ⟨le_rfl, hS1⟩))
  refine ⟨S, hSS₀, M, hM_pos, fun s hs ↦ ?_⟩
  rcases le_or_gt s S with hle | hgt
  · exact Finset.le_sup' (s := Finset.Icc 1 S) (fun j ↦ ‖g j‖) (Finset.mem_Icc.mpr ⟨hs, hle⟩)
  · exact (htail s hgt.le).trans (Finset.le_sup' (s := Finset.Icc 1 S) (fun j ↦ ‖g j‖)
      (Finset.mem_Icc.mpr ⟨hS1, le_rfl⟩))

end ConeAndClaim

/-! ### 4. Theorem 7.1: convergence on Example 2 -/

section Theorem71

private lemma example2_liminf_zero_of_grad_norm_bounded {R a c M : ℝ} {β : ℕ → ℝ}
    {x y z g : ℕ → EuclideanSpace ℝ (Fin 2)} (hX : ∀ u ∈ example2Set, ‖u - 0‖ ≤ R)
    (ha : a ∈ Set.Icc 0 1) (hC2p : ∀ t, ConditionC2Plus t c β) (hx1 : x 1 ∈ interior example2Set)
    (htraj : IsInfERealSubgradGlidingTraj example2Set example2FunEReal
      (adaptiveSubgradStep R a g) β x y z g)
    (hM_pos : 0 < M) (hM : ∀ s, 1 ≤ s → ‖g s‖ ≤ M) :
    Filter.liminf (fun s ↦ ‖x s - 0‖) Filter.atTop = 0 := by
  have hR_pos : 0 < R := (Real.sqrt_pos.mpr zero_lt_two).trans_le (example2_radius_ge_sqrt_two hX)
  obtain ⟨hc_pos, hx_int, hg_eq⟩ := example2_traj_interior_and_grad hC2p hx1 htraj
  have hg1_pos : 0 < ‖g 1‖ := by
    have hx10 := (mem_interior_example2Set_iff.mp (hx_int 1 le_rfl)).1.1
    rw [hg_eq 1 le_rfl, example2Grad_norm hx10.ne']; positivity
  have hfreq : ∀ δ : ℝ, 0 < δ → ∀ N : ℕ, ∃ s ≥ N, ‖x s - 0‖ ≤ δ := fun δ hδ N0 ↦ by
    let N : ℕ := max N0 1
    have hN1 : 1 ≤ N := le_max_right _ _
    let K : ℝ := 3 * R * M / c
    let T0 : ℕ := Nat.ceil (K ^ 2 / δ ^ 4) + 1
    let t : ℕ := 2 * N + T0
    have hNt : N ≤ t := by omega
    have ht1 : 1 ≤ t := hN1.trans hNt
    have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht1
    let F_t : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦
      if u = 0 ∨ 0 < u 0 then example2Fun u
      else (Finset.Icc 1 t).sup' (Finset.nonempty_Icc.mpr ht1)
        (fun s ↦ example2Fun (x s) + ‖g s‖ * (2 * Real.sqrt 2))
    have hFt_0 : F_t 0 = 0 := by simp [F_t]
    have hFt_xs : ∀ s ∈ Finset.Icc 1 t, F_t (x s) = example2Fun (x s) := fun s hs ↦ by
      have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
      have hxs0 : 0 < (x s) 0 := (mem_interior_example2Set_iff.mp (hx_int s hs1)).1.1
      simp [F_t, hxs0]
    have htraj_fin :
        IsSubgradGlidingTraj example2Set F_t t (adaptiveSubgradStep R a g) β x y z g := by
      rw [isSubgradGlidingTraj_iff]
      refine ⟨interior_subset hx1, fun s hs ↦ ?_,
        fun s hs ↦ htraj.2.2.1 s (Finset.mem_Icc.mp hs).1,
        fun s hs ↦ htraj.2.2.2.1 s (Finset.mem_Icc.mp hs).1,
        fun s hs ↦ htraj.2.2.2.2 s (Finset.mem_Icc.mp hs).1⟩
      have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
      have hxs_int : x s ∈ interior example2Set := hx_int s hs1
      have hxs_mem : x s ∈ example2Set := interior_subset hxs_int
      have hxs0 : 0 < (x s) 0 := (mem_interior_example2Set_iff.mp hxs_int).1.1
      rw [Optimization.mem_subdiffOn_iff hxs_mem, hFt_xs s hs]
      intro u hu
      by_cases hdom : u = 0 ∨ 0 < u 0
      · rw [show F_t u = example2Fun u by simp [F_t, hdom]]
        have hereal := (Optimization.mem_erealSubdifferential_iff.mp (htraj.2.1 s hs1)).2.2 u
        simp only [hxs_mem, ↓reduceIte, hu] at hereal
        rw [example2FunEReal_of_pos hxs0] at hereal
        have hu_er : example2FunEReal u = (example2Fun u : EReal) := by
          rcases hdom with rfl | hu0
          · simp
          · simp [example2FunEReal_of_pos hu0, example2Fun_of_pos hu0]
        rw [hu_er, ← EReal.coe_add, EReal.coe_le_coe_iff] at hereal
        rw [example2Fun_of_pos hxs0]
        exact hereal
      · rw [show F_t u = (Finset.Icc 1 t).sup' (Finset.nonempty_Icc.mpr ht1)
            (fun j ↦ example2Fun (x j) + ‖g j‖ * (2 * Real.sqrt 2)) by simp [F_t, hdom]]
        have hnorm_u : ‖u‖ ≤ Real.sqrt 2 := by
          simpa [Metric.mem_closedBall, dist_zero_right] using example2Set_subset_closedBall hu
        have hnorm_x : ‖x s‖ ≤ Real.sqrt 2 := by
          simpa [Metric.mem_closedBall, dist_zero_right] using example2Set_subset_closedBall hxs_mem
        have hdiff_le : ‖u - x s‖ ≤ 2 * Real.sqrt 2 :=
          (norm_sub_le u (x s)).trans (by linarith)
        have hcs : ⟪g s, u - x s⟫_ℝ ≤ ‖g s‖ * (2 * Real.sqrt 2) :=
          (real_inner_le_norm (g s) (u - x s)).trans
            (mul_le_mul_of_nonneg_left hdiff_le (norm_nonneg _))
        exact (add_le_add (le_refl _) hcs).trans
          (Finset.le_sup' (fun j ↦ example2Fun (x j) + ‖g j‖ * (2 * Real.sqrt 2)) hs)
    have hbest := (cor_joint_design_case4_tail_best hN1 hNt hR_pos ha zero_mem_example2Set hX
      example2Set_isClosed example2Set_convex hx1 (hC2p t) hg1_pos htraj_fin).2
    obtain ⟨s, hs_mem, hs_eq⟩ := Finset.exists_mem_eq_inf' (Finset.nonempty_Icc.mpr hNt)
      (fun j ↦ F_t (x j))
    rw [hs_eq, hFt_xs s (Finset.mem_Icc.mpr ⟨hN1.trans (Finset.mem_Icc.mp hs_mem).1,
      (Finset.mem_Icc.mp hs_mem).2⟩), hFt_0, sub_zero] at hbest
    have hM_sup : (Finset.Icc 1 t).sup' (Finset.nonempty_Icc.mpr ht1) (fun j ↦ ‖g j‖) ≤ M :=
      Finset.sup'_le _ _ fun j hj ↦ hM j (Finset.mem_Icc.mp hj).1
    have htN_ge : (t : ℝ) / 2 ≤ (t : ℝ) - (N : ℝ) + 1 := by
      have : (2 : ℝ) * (N : ℝ) ≤ (t : ℝ) := by exact_mod_cast (by omega : 2 * N ≤ t)
      linarith
    have ht_gt : K ^ 2 / δ ^ 4 < (t : ℝ) := by
      have hceil : K ^ 2 / δ ^ 4 ≤ Nat.ceil (K ^ 2 / δ ^ 4) := Nat.le_ceil _
      have hlt : (Nat.ceil (K ^ 2 / δ ^ 4) : ℝ) < (t : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil (K ^ 2 / δ ^ 4) < t)
      exact hceil.trans_lt hlt
    have hrhs_lt : (3 * R * Real.sqrt t *
        (Finset.Icc 1 t).sup' (Finset.nonempty_Icc.mpr ht1) (fun j ↦ ‖g j‖)) /
        (2 * c * ((t : ℝ) - (N : ℝ) + 1)) < δ ^ 2 := by
      have hnum_le : 3 * R * Real.sqrt t *
          (Finset.Icc 1 t).sup' (Finset.nonempty_Icc.mpr ht1) (fun j ↦ ‖g j‖) ≤
          3 * R * M * Real.sqrt t := by
        nlinarith only [hM_sup, mul_nonneg (by positivity : 0 ≤ 3 * R) (Real.sqrt_nonneg t)]
      have hden_ge : c * (t : ℝ) ≤ 2 * c * ((t : ℝ) - (N : ℝ) + 1) := by
        nlinarith only [htN_ge, hc_pos]
      have hdiv1 : (3 * R * Real.sqrt t *
          (Finset.Icc 1 t).sup' (Finset.nonempty_Icc.mpr ht1) (fun j ↦ ‖g j‖)) /
          (2 * c * ((t : ℝ) - (N : ℝ) + 1)) ≤ K / Real.sqrt t := by
        refine (div_le_div₀ (by positivity) hnum_le (mul_pos hc_pos ht_pos) hden_ge).trans_eq ?_
        dsimp [K]
        field_simp [hc_pos.ne', (Real.sqrt_pos.mpr ht_pos).ne', ht_pos.ne']
        rw [Real.sq_sqrt ht_pos.le]
      have hdiv2 : K / Real.sqrt t < δ ^ 2 := by
        have hK_nn : 0 ≤ K := by dsimp [K]; positivity
        have hsq : (K / Real.sqrt t) ^ 2 < (δ ^ 2) ^ 2 := by
          rw [div_pow, Real.sq_sqrt ht_pos.le, div_lt_iff₀ ht_pos]
          have h1 := (div_lt_iff₀ (pow_pos hδ 4)).mp ht_gt
          nlinarith only [h1]
        by_contra hle; push Not at hle
        have h1 : (δ ^ 2) ^ 2 ≤ (K / Real.sqrt t) ^ 2 := pow_le_pow_left₀ (sq_nonneg δ) hle 2
        linarith only [hsq, h1]
      exact hdiv1.trans_lt hdiv2
    have hfx_lt : example2Fun (x s) < δ ^ 2 := hbest.trans_lt hrhs_lt
    have hs1 : 1 ≤ s := hN1.trans (Finset.mem_Icc.mp hs_mem).1
    have hxs_int := mem_interior_example2Set_iff.mp (hx_int s hs1)
    have hnorm_sq : ‖x s - 0‖ ^ 2 ≤ example2Fun (x s) := by
      rw [sub_zero, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
        example2Fun_of_pos hxs_int.1.1, le_div_iff₀ hxs_int.1.1]
      nlinarith only [hxs_int.1.1, hxs_int.1.2, sq_nonneg (x s 0), sq_nonneg (x s 1)]
    have hnorm_lt : ‖x s - 0‖ ≤ δ := by
      by_contra hlt; push Not at hlt
      have h1 : δ ^ 2 < ‖x s - 0‖ ^ 2 := pow_lt_pow_left₀ hlt hδ.le two_ne_zero
      linarith only [hnorm_sq, hfx_lt, h1]
    exact ⟨s, (le_max_left N0 1).trans (Finset.mem_Icc.mp hs_mem).1, hnorm_lt⟩
  have hbdd_ge : Filter.atTop.IsBoundedUnder (· ≥ ·) (fun s ↦ ‖x s - 0‖) :=
    Filter.isBoundedUnder_of ⟨0, fun s ↦ norm_nonneg (x s - 0)⟩
  have hbdd_le : Filter.atTop.IsBoundedUnder (· ≤ ·) (fun s ↦ ‖x s - 0‖) :=
    ⟨R, eventually_atTop.mpr ⟨1, fun s hs ↦ hX (x s) (interior_subset (hx_int s hs))⟩⟩
  have hle0 : Filter.liminf (fun s ↦ ‖x s - 0‖) Filter.atTop ≤ 0 := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    rw [zero_add]
    exact Filter.liminf_le_of_frequently_le (Filter.frequently_atTop.mpr (hfreq δ hδ)) hbdd_ge
  have hge0 : 0 ≤ Filter.liminf (fun s ↦ ‖x s - 0‖) Filter.atTop :=
    Filter.le_liminf_of_le hbdd_le.isCoboundedUnder_ge
      (Eventually.of_forall fun s ↦ norm_nonneg (x s - 0))
  exact le_antisymm hle0 hge0

/-- **Theorem 7.1**: on Example 2 with
`example2Set ⊆ closedBall 0 R`, adaptive step sizes `adaptiveSubgradStep R a g` (`a ∈ [0, 1]`),
and gliding step sizes satisfying `(C2+)` for all `t`, if `x 1 ∈ interior example2Set`, then every
iterate remains in `interior example2Set` and
`Filter.liminf (fun s ↦ ‖x s - 0‖) Filter.atTop = 0`. -/
theorem example2_sgm_convergence {R a c : ℝ} {β : ℕ → ℝ}
    {x y z g : ℕ → EuclideanSpace ℝ (Fin 2)} (hX : ∀ u ∈ example2Set, ‖u - 0‖ ≤ R)
    (ha : a ∈ Set.Icc 0 1) (hC2p : ∀ t, ConditionC2Plus t c β) (hx1 : x 1 ∈ interior example2Set)
    (htraj : IsInfERealSubgradGlidingTraj example2Set example2FunEReal
      (adaptiveSubgradStep R a g) β x y z g) :
    (∀ s, 1 ≤ s → x s ∈ interior example2Set) ∧
      Filter.liminf (fun s ↦ ‖x s - 0‖) Filter.atTop = 0 := by
  obtain ⟨_, hx_int, hg_eq⟩ := example2_traj_interior_and_grad hC2p hx1 htraj
  refine ⟨hx_int, ?_⟩
  by_cases haxis : ∃ s₀, 1 ≤ s₀ ∧ x s₀ 1 = 0
  · obtain ⟨s₀, hs₀, hxs₀1⟩ := haxis
    have hstay : ∀ k, s₀ ≤ k → x k 1 = 0 := fun k hk ↦ by
      induction k, hk using Nat.le_induction with
      | base => exact hxs₀1
      | succ m hm ih =>
        have hm1 : 1 ≤ m := hs₀.trans hm
        have hg_m1 : g m 1 = 0 := by
          rw [hg_eq m hm1, example2Grad_apply_one, ih, mul_zero, zero_div]
        have hz_m1 : z (m + 1) 1 = 0 := by
          rw [htraj.2.2.2.1 m hm1, htraj.2.2.1 m hm1, metricProj_example2Set_coord_one]
          simp [ih, hg_m1]
        rw [htraj.2.2.2.2 m hm1]; simp [ih, hz_m1]
    have hgnorm_tail : ∀ k, s₀ ≤ k → ‖g k‖ = 1 := fun k hk ↦ by
      have hk1 : 1 ≤ k := hs₀.trans hk
      have hk0 : 0 < x k 0 := (mem_interior_example2Set_iff.mp (hx_int k hk1)).1.1
      rw [hg_eq k hk1, example2Grad_norm hk0.ne', hstay k hk, zero_div, zero_pow two_ne_zero,
        add_zero]
    let M : ℝ := max 1 ((Finset.Icc 1 s₀).sup' (Finset.nonempty_Icc.mpr hs₀) (fun j ↦ ‖g j‖))
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hM : ∀ k, 1 ≤ k → ‖g k‖ ≤ M := fun k hk ↦ by
      rcases le_or_gt k s₀ with hle | hgt
      · exact (Finset.le_sup' (s := Finset.Icc 1 s₀) (fun j ↦ ‖g j‖)
          (Finset.mem_Icc.mpr ⟨hk, hle⟩)).trans (le_max_right _ _)
      · rw [hgnorm_tail k hgt.le]; exact le_max_left _ _
    exact example2_liminf_zero_of_grad_norm_bounded hX ha hC2p hx1 htraj hM_pos hM
  · clear haxis
    by_contra hlim_ne0
    have hbdd_ge : Filter.atTop.IsBoundedUnder (· ≥ ·) (fun s ↦ ‖x s - 0‖) :=
      Filter.isBoundedUnder_of ⟨0, fun s ↦ norm_nonneg (x s - 0)⟩
    have hbdd_le : Filter.atTop.IsBoundedUnder (· ≤ ·) (fun s ↦ ‖x s - 0‖) :=
      ⟨R, eventually_atTop.mpr ⟨1, fun s hs ↦ hX (x s) (interior_subset (hx_int s hs))⟩⟩
    have hlim_pos : 0 < Filter.liminf (fun s ↦ ‖x s - 0‖) Filter.atTop :=
      lt_of_le_of_ne (Filter.le_liminf_of_le hbdd_le.isCoboundedUnder_ge
        (Eventually.of_forall fun s ↦ norm_nonneg (x s - 0))) (Ne.symm hlim_ne0)
    set ε : ℝ := Filter.liminf (fun s ↦ ‖x s - 0‖) Filter.atTop / 2
    have hε : 0 < ε := half_pos hlim_pos
    have hev : ∀ᶠ s in Filter.atTop, ε < ‖x s - 0‖ :=
      Filter.eventually_lt_of_lt_liminf (half_lt_self hlim_pos) hbdd_ge
    obtain ⟨S₀_raw, hS₀_raw⟩ := Filter.eventually_atTop.mp hev
    let S₀ : ℕ := max S₀_raw 1
    have hfar : ∀ s, S₀ ≤ s → ε < ‖x s‖ := fun s hs ↦ by
      simpa [sub_zero] using hS₀_raw s ((le_max_left _ _).trans hs)
    obtain ⟨_, _, M, hM_pos, hM⟩ := example2_sgm_grad_norm_bounded_of_far hX hC2p hx1 htraj
      hε (le_max_right _ _) hfar
    exact hlim_ne0 (example2_liminf_zero_of_grad_norm_bounded hX ha hC2p hx1 htraj hM_pos hM)

end Theorem71

/-! ### 5. Non-vacuity witness for Theorem 7.1 on Example 2 -/

section NonVacuity

private def example2TrajPair (a : ℝ) (β : ℕ → ℝ) :
    ℕ → EuclideanSpace ℝ (Fin 2) × ℝ
  | 0 => (WithLp.toLp 2 ![1 / 2, 1 / 4], ‖example2Grad (WithLp.toLp 2 ![1 / 2, 1 / 4])‖)
  | 1 => (WithLp.toLp 2 ![1 / 2, 1 / 4], ‖example2Grad (WithLp.toLp 2 ![1 / 2, 1 / 4])‖)
  | s + 2 =>
    let p := example2TrajPair a β (s + 1)
    let gs := example2Grad p.1
    let αs := Real.sqrt 2 / (p.2 * ((s + 1 : ℕ) : ℝ) ^ (a / 2))
    let xnext := subgradGlidingStep example2Set αs (β (s + 1)) gs p.1
    let gnext := example2Grad xnext
    let Gnext := max p.2 (‖gnext‖ * ((s + 2 : ℕ) : ℝ) ^ ((1 - a) / 2))
    (xnext, Gnext)

private lemma example2TrajPair_snd_eq (a : ℝ) (β : ℕ → ℝ) {s : ℕ} (hs : 1 ≤ s) :
    (example2TrajPair a β s).2 =
      adaptiveSubgradG a (fun j ↦ example2Grad (example2TrajPair a β j).1) s := by
  induction s, hs using Nat.le_induction with
  | base => simp [example2TrajPair]
  | succ m hm ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    have ih' : (example2TrajPair a β (k + 1)).2 =
        adaptiveSubgradG a (fun j ↦ example2Grad (example2TrajPair a β j).1) (k + 1) := ih
    have hcast : ((k + 2 : ℕ) : ℝ) = (k : ℝ) + 2 := by push_cast; ring
    rw [show k + 1 + 1 = k + 2 from rfl, adaptiveSubgradG_add_two, ← ih', ← hcast]
    rfl

/-- Non-vacuity witness for Theorem 7.1: on `example2Set` with
`R = √2`, `a ∈ [0, 1]`, `β ≡ 1/2`, and initial point `(1/2, 1/4) ∈ interior example2Set`, all
hypotheses of `example2_sgm_convergence` hold jointly on an explicit extended-real trajectory. -/
theorem example2_sgm_nonvacuous_witness {a : ℝ} (ha : a ∈ Set.Icc 0 1) :
    let β : ℕ → ℝ := fun _ ↦ 1 / 2
    ∃ x y z g : ℕ → EuclideanSpace ℝ (Fin 2),
      (∀ u ∈ example2Set, ‖u - 0‖ ≤ Real.sqrt 2) ∧ (∀ t, ConditionC2Plus t (1 / 2) β) ∧
        x 1 ∈ interior example2Set ∧ x 1 1 ≠ 0 ∧
        IsInfERealSubgradGlidingTraj example2Set example2FunEReal
          (adaptiveSubgradStep (Real.sqrt 2) a g) β x y z g ∧
        (∀ s, 1 ≤ s → x s ∈ interior example2Set) ∧
        Filter.liminf (fun s ↦ ‖x s - 0‖) Filter.atTop = 0 := by
  intro β
  let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun s ↦ (example2TrajPair a β s).1
  let g : ℕ → EuclideanSpace ℝ (Fin 2) := fun s ↦ example2Grad (x s)
  let α : ℕ → ℝ := adaptiveSubgradStep (Real.sqrt 2) a g
  let y : ℕ → EuclideanSpace ℝ (Fin 2) := fun s ↦ x (s - 1) - α (s - 1) • g (s - 1)
  let z : ℕ → EuclideanSpace ℝ (Fin 2) := fun s ↦ Optimization.metricProj example2Set (y s)
  have hX : ∀ u ∈ example2Set, ‖u - 0‖ ≤ Real.sqrt 2 := fun u hu ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right, sub_zero] using example2Set_subset_closedBall hu
  have hC2p : ∀ t, ConditionC2Plus t (1 / 2) β := fun t ↦
    conditionC2Plus_iff.mpr ⟨by norm_num, fun _ _ ↦ ⟨le_rfl, by norm_num⟩⟩
  have hx1_int : x 1 ∈ interior example2Set := by
    rw [mem_interior_example2Set_iff]; simp [x, example2TrajPair]; norm_num
  have hx1_1 : x 1 1 ≠ 0 := by simp [x, example2TrajPair]
  have hx_succ : ∀ s, 1 ≤ s → x (s + 1) = subgradGlidingStep example2Set (α s) (β s) (g s) (x s) :=
    fun s hs ↦ by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hs
      have hG := example2TrajPair_snd_eq a β (by omega : 1 ≤ k + 1)
      have hα_eq : α (k + 1) =
          Real.sqrt 2 / ((example2TrajPair a β (k + 1)).2 * ((k + 1 : ℕ) : ℝ) ^ (a / 2)) := by
        simp only [α, adaptiveSubgradStep_def, g, x, hG]
      change (example2TrajPair a β (k + 2)).1 =
        subgradGlidingStep example2Set (α (k + 1)) (β (k + 1)) (g (k + 1)) (x (k + 1))
      rw [example2TrajPair]; dsimp only; rw [← hα_eq]
  have hx_int : ∀ s, 1 ≤ s → x s ∈ interior example2Set := fun s hs ↦ by
    induction s, hs using Nat.le_induction with
    | base => exact hx1_int
    | succ m hm ih =>
      rw [hx_succ m hm]
      exact subgradGlidingStep_mem_interior example2Set_isClosed example2Set_convex
        (by norm_num) (by norm_num) ih
  have htraj : IsInfERealSubgradGlidingTraj example2Set example2FunEReal α β x y z g := by
    rw [isInfERealSubgradGlidingTraj_iff]
    refine ⟨interior_subset hx1_int, fun s hs ↦ ?_,
      fun s _ ↦ show y (s + 1) = x s - α s • g s from rfl,
      fun s _ ↦ show z (s + 1) = Optimization.metricProj example2Set (y (s + 1)) from rfl,
      fun s hs ↦ ?_⟩
    · rw [example2_erealSubdifferential_onSet_eq_singleton (hx_int s hs), Set.mem_singleton_iff]
    · have h := hx_succ s hs
      have hy_eq : x s - α s • g s = y (s + 1) := rfl
      have hz_eq : Optimization.metricProj example2Set (y (s + 1)) = z (s + 1) := rfl
      rwa [subgradGlidingStep_def, hy_eq, hz_eq] at h
  have hconv := example2_sgm_convergence hX ha hC2p hx1_int htraj
  exact ⟨x, y, z, g, hX, hC2p, hx1_int, hx1_1, htraj, hconv.1, hconv.2⟩

end NonVacuity

end Papers.arxiv_2602_14139

