module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grigoriy Yakovlev, "Mathematical
   Billiards", arXiv:2608.07603, https://arxiv.org/abs/2608.07603. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_07603/README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.ODE.ExistUnique
public import Papers.arxiv_2608_07603.CausticCurve

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.ODE.Regularity

/-!
# Caustic Foliation: Tangent-Intersection Map, Jacobian Non-Vanishing, and Local ODE

This module formalizes the local and global differential-geometric foliation and ODE uniqueness
arguments for billiard tables with closed strictly convex smooth caustics from Grigoriy Yakovlev,
*"Mathematical Billiards"* (`arXiv:2608.07603`, Section 2, `main.tex` lines 212–255):

1. **Tangent-intersection map**: defines `tangentDomain`, `tangentRadius₁`, `tangentRadius₂`, and
   `tangentIntersect` on a `ClosedConvexSmoothCurve`, verifies the tangent equations, proves
   strict exteriority `tangentIntersect_notMem_region`, and establishes the four non-collinearity
   and curvature determinant conditions `tangentIntersect_noncollinear_and_curvature_conds`.
2. **Jacobian non-vanishing and local inverse**: computes the partial derivatives of
   `tangentIntersect`, proves `jacobian_tangentIntersect_lt_zero`, and constructs the smooth local
   inverse `exists_localInverse_tangentIntersect`.
3. **Global exterior tangency**: proves `existsUnique_tangentIntersect_Ico`,
   `surjOn_tangentIntersect`, and `isTangentToCurve_exterior_iff` for every `P ∉ γ.region`.
4. **Local billiard ODE smoothness and uniqueness**: proves `ode_solution_unique_of_contDiffOn` and
   `local_billiard_ode_smooth_and_unique`.

## Main declarations

- `Papers.arxiv_2608_07603.ClosedConvexSmoothCurve.tangentDomain`,
  `Papers.arxiv_2608_07603.ClosedConvexSmoothCurve.tangentRadius₁`,
  `Papers.arxiv_2608_07603.ClosedConvexSmoothCurve.tangentRadius₂`,
  `Papers.arxiv_2608_07603.ClosedConvexSmoothCurve.tangentIntersect`,
  `Papers.arxiv_2608_07603.ClosedConvexSmoothCurve.tangentIntersect_tangent_eqs`,
  `ClosedConvexSmoothCurve.tangentIntersect_noncollinear_and_curvature_conds`,
  `Papers.arxiv_2608_07603.ClosedConvexSmoothCurve.hasFDerivAt_tangentIntersect`,
  `Papers.arxiv_2608_07603.ClosedConvexSmoothCurve.jacobian_tangentIntersect_lt_zero`,
  `Papers.arxiv_2608_07603.ClosedConvexSmoothCurve.exists_localInverse_tangentIntersect`,
  `Papers.arxiv_2608_07603.ClosedConvexSmoothCurve.existsUnique_tangentIntersect_Ico`,
  `Papers.arxiv_2608_07603.ClosedConvexSmoothCurve.surjOn_tangentIntersect`,
  `Papers.arxiv_2608_07603.ClosedConvexSmoothCurve.isTangentToCurve_exterior_iff`.
- `Papers.arxiv_2608_07603.ode_solution_unique_of_contDiffOn`,
  `Papers.arxiv_2608_07603.local_billiard_ode_smooth_and_unique`.

## Source correspondence

Formalizes `main.tex`, lines 212–255 (proof of Lemma 2).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2608_07603

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff RealInnerProductSpace

private def linearEquivOfPlanarDetNeZero {v₁ v₂ : ℝ × ℝ}
    (hdet : Dynamics.planarDet v₁ v₂ ≠ 0) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  let hd : v₁.1 * v₂.2 - v₁.2 * v₂.1 ≠ 0 := by simpa [Dynamics.planarDet_apply] using hdet
  have hd2 : v₁.1 * v₂.2 - v₂.1 * v₁.2 ≠ 0 := fun h ↦ hd (by linear_combination h)
  have hd3 : v₂.2 * v₁.1 - v₂.1 * v₁.2 ≠ 0 := fun h ↦ hd (by linear_combination h)
  let leq : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun p ↦ p.1 • v₁ + p.2 • v₂
      map_add' := fun p q ↦ by ext <;> simp <;> ring
      map_smul' := fun c p ↦ by ext <;> simp <;> ring
      invFun := fun w ↦
        (Dynamics.planarDet w v₂ / (v₁.1 * v₂.2 - v₁.2 * v₂.1),
         Dynamics.planarDet v₁ w / (v₁.1 * v₂.2 - v₁.2 * v₂.1))
      left_inv := fun p ↦ by
        ext <;> simp only [Dynamics.planarDet_apply, Prod.fst_add, Prod.snd_add,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> field_simp [hd, hd2, hd3] <;> ring
      right_inv := fun w ↦ by
        ext <;> simp only [Dynamics.planarDet_apply, Prod.fst_add, Prod.snd_add,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> field_simp [hd, hd2, hd3] <;> ring }
  leq.toContinuousLinearEquiv

/-! ### Tangent-Intersection Map, Jacobian Non-Vanishing, and Local ODE -/

section TangentIntersectionAndODE

namespace ClosedConvexSmoothCurve

/-- Open parameter domain `Ω = {(t₁, t₂) | 0 < θ(t₂) - θ(t₁) < π}` for exterior tangent
intersections. -/
def tangentDomain (γ : ClosedConvexSmoothCurve) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 < γ.turningAngle p.2 - γ.turningAngle p.1 ∧
    γ.turningAngle p.2 - γ.turningAngle p.1 < Real.pi}

lemma mem_tangentDomain_iff {γ : ClosedConvexSmoothCurve} {p : ℝ × ℝ} :
    p ∈ γ.tangentDomain ↔
      0 < γ.turningAngle p.2 - γ.turningAngle p.1 ∧
        γ.turningAngle p.2 - γ.turningAngle p.1 < Real.pi := Iff.rfl

lemma isOpen_tangentDomain (γ : ClosedConvexSmoothCurve) : IsOpen γ.tangentDomain := by
  have hc : Continuous (fun p : ℝ × ℝ ↦ γ.turningAngle p.2 - γ.turningAngle p.1) :=
    (γ.contDiff_turningAngle.continuous.comp continuous_snd).sub
      (γ.contDiff_turningAngle.continuous.comp continuous_fst)
  exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)

lemma mem_Ioo_of_mem_tangentDomain {γ : ClosedConvexSmoothCurve}
    (hpos : γ.IsPositivelyOriented) {t₁ t₂ : ℝ} (h : (t₁, t₂) ∈ γ.tangentDomain) :
    t₂ ∈ Set.Ioo t₁ (t₁ + γ.period) := by
  have hmono := γ.strictMono_turningAngle hpos
  have h2 : γ.turningAngle t₂ < γ.turningAngle (t₁ + γ.period) := by
    rw [γ.turningAngle_add_period hpos]; linarith [h.2, Real.pi_pos]
  exact ⟨hmono.lt_iff_lt.mp (by linarith [h.1]), hmono.lt_iff_lt.mp h2⟩

/-- First tangent-segment distance `r₁(t₁, t₂)` from `γ(t₁)` to `tangentIntersect γ t₁ t₂`. -/
def tangentRadius₁ (γ : ClosedConvexSmoothCurve) (t₁ t₂ : ℝ) : ℝ :=
  Dynamics.planarDet (γ.unitTangent t₂) (γ.curve t₁ - γ.curve t₂) /
    Real.sin (γ.turningAngle t₂ - γ.turningAngle t₁)

/-- Second tangent-segment distance `r₂(t₁, t₂)` from `tangentIntersect γ t₁ t₂` to `γ(t₂)`. -/
def tangentRadius₂ (γ : ClosedConvexSmoothCurve) (t₁ t₂ : ℝ) : ℝ :=
  Dynamics.planarDet (γ.unitTangent t₁) (γ.curve t₂ - γ.curve t₁) /
    Real.sin (γ.turningAngle t₂ - γ.turningAngle t₁)

/-- Intersection point `γ(t₁) + r₁(t₁, t₂) u(t₁)` of the tangent lines at `t₁` and `t₂`. -/
def tangentIntersect (γ : ClosedConvexSmoothCurve) (t₁ t₂ : ℝ) : ℝ × ℝ :=
  γ.curve t₁ + γ.tangentRadius₁ t₁ t₂ • γ.unitTangent t₁

lemma tangentRadius₁_def (γ : ClosedConvexSmoothCurve) (t₁ t₂ : ℝ) :
    γ.tangentRadius₁ t₁ t₂ =
      Dynamics.planarDet (γ.unitTangent t₂) (γ.curve t₁ - γ.curve t₂) /
        Real.sin (γ.turningAngle t₂ - γ.turningAngle t₁) := rfl

lemma tangentRadius₂_def (γ : ClosedConvexSmoothCurve) (t₁ t₂ : ℝ) :
    γ.tangentRadius₂ t₁ t₂ =
      Dynamics.planarDet (γ.unitTangent t₁) (γ.curve t₂ - γ.curve t₁) /
        Real.sin (γ.turningAngle t₂ - γ.turningAngle t₁) := rfl

lemma tangentIntersect_def (γ : ClosedConvexSmoothCurve) (t₁ t₂ : ℝ) :
    γ.tangentIntersect t₁ t₂ = γ.curve t₁ + γ.tangentRadius₁ t₁ t₂ • γ.unitTangent t₁ := rfl

lemma tangentRadius₁_pos {γ : ClosedConvexSmoothCurve} (hpos : γ.IsPositivelyOriented)
    {t₁ t₂ : ℝ} (h : (t₁, t₂) ∈ γ.tangentDomain) :
    0 < γ.tangentRadius₁ t₁ t₂ := by
  have hsin := Real.sin_pos_of_pos_of_lt_pi h.1 h.2
  have ht2 := γ.mem_Ioo_of_mem_tangentDomain hpos h
  have hdet_deriv := γ.planarDet_deriv_sub_pos hpos t₂ ⟨ht2.2, by linarith [ht2.1]⟩
  rw [γ.periodic t₁, γ.deriv_eq_planarNorm_smul_unitTangent t₂, planarDet_smul_left] at hdet_deriv
  exact div_pos (pos_of_mul_pos_right hdet_deriv
    (Dynamics.planarNorm_pos_of_ne_zero (γ.regular t₂)).le) hsin

lemma tangentRadius₂_pos {γ : ClosedConvexSmoothCurve} (hpos : γ.IsPositivelyOriented)
    {t₁ t₂ : ℝ} (h : (t₁, t₂) ∈ γ.tangentDomain) :
    0 < γ.tangentRadius₂ t₁ t₂ := by
  have hsin := Real.sin_pos_of_pos_of_lt_pi h.1 h.2
  have ht2 := γ.mem_Ioo_of_mem_tangentDomain hpos h
  have hdet_deriv := γ.planarDet_deriv_sub_pos hpos t₁ ht2
  rw [γ.deriv_eq_planarNorm_smul_unitTangent t₁, planarDet_smul_left] at hdet_deriv
  exact div_pos (pos_of_mul_pos_right hdet_deriv
    (Dynamics.planarNorm_pos_of_ne_zero (γ.regular t₁)).le) hsin

lemma tangentIntersect_eq_sub {γ : ClosedConvexSmoothCurve} {t₁ t₂ : ℝ}
    (hsin : Real.sin (γ.turningAngle t₂ - γ.turningAngle t₁) ≠ 0) :
    γ.tangentIntersect t₁ t₂ = γ.curve t₂ - γ.tangentRadius₂ t₁ t₂ • γ.unitTangent t₂ := by
  let w := γ.tangentIntersect t₁ t₂ - (γ.curve t₂ - γ.tangentRadius₂ t₁ t₂ • γ.unitTangent t₂)
  have h12 := γ.planarDet_unitTangent t₁ t₂
  have h21 : Dynamics.planarDet (γ.unitTangent t₂) (γ.unitTangent t₁) =
      -Real.sin (γ.turningAngle t₂ - γ.turningAngle t₁) := by rw [Dynamics.planarDet_swap, h12]
  have hw1 : Dynamics.planarDet (γ.unitTangent t₁) w = 0 := by
    dsimp only [w]
    rw [planarDet_sub_right, tangentIntersect_def, planarDet_add_right, planarDet_smul_right,
      Dynamics.planarDet_self, mul_zero, add_zero, planarDet_sub_right, planarDet_smul_right,
      tangentRadius₂_def, h12, div_mul_cancel₀ _ hsin]
    simp only [Dynamics.planarDet_apply, Prod.fst_sub, Prod.snd_sub]; ring
  have hw2 : Dynamics.planarDet (γ.unitTangent t₂) w = 0 := by
    dsimp only [w]
    rw [planarDet_sub_right, tangentIntersect_def, planarDet_add_right, planarDet_smul_right, h21,
      planarDet_sub_right, planarDet_smul_right, Dynamics.planarDet_self, mul_zero, sub_zero,
      mul_neg, tangentRadius₁_def, div_mul_cancel₀ _ hsin]
    simp only [Dynamics.planarDet_apply, Prod.fst_sub, Prod.snd_sub]; ring
  simp only [Dynamics.planarDet_apply] at hw1 hw2 h12
  rw [← h12] at hsin
  exact sub_eq_zero.mp (Prod.ext
    ((mul_eq_zero.mp (show ((γ.unitTangent t₁).1 * (γ.unitTangent t₂).2 -
        (γ.unitTangent t₁).2 * (γ.unitTangent t₂).1) * w.1 = 0 by
      linear_combination (γ.unitTangent t₂).1 * hw1 - (γ.unitTangent t₁).1 * hw2)).resolve_left
      hsin)
    ((mul_eq_zero.mp (show ((γ.unitTangent t₁).1 * (γ.unitTangent t₂).2 -
        (γ.unitTangent t₁).2 * (γ.unitTangent t₂).1) * w.2 = 0 by
      linear_combination (γ.unitTangent t₂).2 * hw1 - (γ.unitTangent t₁).2 * hw2)).resolve_left
      hsin))

lemma tangentIntersect_notMem_region {γ : ClosedConvexSmoothCurve} (hpos : γ.IsPositivelyOriented)
    {t₁ t₂ : ℝ} (h : (t₁, t₂) ∈ γ.tangentDomain) :
    γ.tangentIntersect t₁ t₂ ∉ γ.region := by
  intro hmem
  have hdet0 : Dynamics.planarDet (deriv γ.curve t₁)
      (γ.tangentIntersect t₁ t₂ - γ.curve t₁) = 0 := by
    rw [tangentIntersect_def, add_sub_cancel_left, γ.deriv_eq_planarNorm_smul_unitTangent t₁,
      planarDet_smul_left, planarDet_smul_right, Dynamics.planarDet_self, mul_zero, mul_zero]
  have heq := (γ.planarDet_deriv_sub_region_eq_zero_iff hpos t₁ hmem).mp hdet0
  rw [tangentIntersect_def, add_eq_left, smul_eq_zero] at heq
  rcases heq with hr | hu
  · exact (γ.tangentRadius₁_pos hpos h).ne' hr
  · exact γ.unitTangent_ne_zero t₁ hu

lemma tangentIntersect_tangent_eqs {γ : ClosedConvexSmoothCurve}
    {t₁ t₂ : ℝ} (h : (t₁, t₂) ∈ γ.tangentDomain) :
    let P := γ.tangentIntersect t₁ t₂
    (P.1 - (γ.curve t₁).1) * (deriv γ.curve t₁).2 -
        (P.2 - (γ.curve t₁).2) * (deriv γ.curve t₁).1 = 0 ∧
      (P.1 - (γ.curve t₂).1) * (deriv γ.curve t₂).2 -
        (P.2 - (γ.curve t₂).2) * (deriv γ.curve t₂).1 = 0 ∧
      IsTangentToCurve γ.curve Set.univ P (γ.unitTangent t₁) ∧
      IsTangentToCurve γ.curve Set.univ P (γ.unitTangent t₂) := by
  have hsin : Real.sin (γ.turningAngle t₂ - γ.turningAngle t₁) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi h.1 h.2).ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · change Dynamics.planarDet (γ.tangentIntersect t₁ t₂ - γ.curve t₁) (deriv γ.curve t₁) = 0
    rw [tangentIntersect_def, add_sub_cancel_left, γ.deriv_eq_planarNorm_smul_unitTangent t₁,
      planarDet_smul_left, planarDet_smul_right, Dynamics.planarDet_self, mul_zero, mul_zero]
  · change Dynamics.planarDet (γ.tangentIntersect t₁ t₂ - γ.curve t₂) (deriv γ.curve t₂) = 0
    rw [γ.tangentIntersect_eq_sub hsin, sub_sub_cancel_left,
      γ.deriv_eq_planarNorm_smul_unitTangent t₂, ← neg_smul, planarDet_smul_left,
      planarDet_smul_right, Dynamics.planarDet_self, mul_zero, mul_zero]
  · refine ⟨γ.unitTangent_ne_zero t₁, t₁, Set.mem_univ t₁,
      γ.contDiff.differentiable (by simp) t₁, γ.regular t₁,
      ⟨-γ.tangentRadius₁ t₁ t₂, by rw [tangentIntersect_def, neg_smul, add_neg_cancel_right]⟩,
      by rw [γ.deriv_eq_planarNorm_smul_unitTangent t₁, planarDet_smul_left,
        Dynamics.planarDet_self, mul_zero]⟩
  · refine ⟨γ.unitTangent_ne_zero t₂, t₂, Set.mem_univ t₂,
      γ.contDiff.differentiable (by simp) t₂, γ.regular t₂,
      ⟨γ.tangentRadius₂ t₁ t₂, by rw [γ.tangentIntersect_eq_sub hsin, sub_add_cancel]⟩,
      by rw [γ.deriv_eq_planarNorm_smul_unitTangent t₂, planarDet_smul_left,
        Dynamics.planarDet_self, mul_zero]⟩

private lemma contDiffOn_tangentRadius_aux (γ : ClosedConvexSmoothCurve)
    {u d : ℝ × ℝ → ℝ × ℝ} (hu : ContDiff ℝ ∞ u) (hd : ContDiff ℝ ∞ d) :
    ContDiffOn ℝ ∞
      (fun p : ℝ × ℝ ↦ Dynamics.planarDet (u p) (d p) /
        Real.sin (γ.turningAngle p.2 - γ.turningAngle p.1)) γ.tangentDomain :=
  (((contDiff_fst.comp hu).mul (contDiff_snd.comp hd)).sub
    ((contDiff_snd.comp hu).mul (contDiff_fst.comp hd))).contDiffOn.div
    ((Real.contDiff_sin.of_le le_top).comp
      ((γ.contDiff_turningAngle.comp contDiff_snd).sub
        (γ.contDiff_turningAngle.comp contDiff_fst))).contDiffOn
    fun _ hp ↦ (Real.sin_pos_of_pos_of_lt_pi hp.1 hp.2).ne'

private lemma contDiffOn_tangentRadius₁ (γ : ClosedConvexSmoothCurve) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ γ.tangentRadius₁ p.1 p.2) γ.tangentDomain :=
  γ.contDiffOn_tangentRadius_aux (γ.contDiff_unitTangent.comp contDiff_snd)
    ((γ.contDiff.comp contDiff_fst).sub (γ.contDiff.comp contDiff_snd))

private lemma contDiffOn_tangentRadius₂ (γ : ClosedConvexSmoothCurve) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ γ.tangentRadius₂ p.1 p.2) γ.tangentDomain :=
  γ.contDiffOn_tangentRadius_aux (γ.contDiff_unitTangent.comp contDiff_fst)
    ((γ.contDiff.comp contDiff_snd).sub (γ.contDiff.comp contDiff_fst))

lemma contDiffOn_tangentIntersect (γ : ClosedConvexSmoothCurve) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ γ.tangentIntersect p.1 p.2) γ.tangentDomain :=
  (γ.contDiff.comp contDiff_fst).contDiffOn.add
    (γ.contDiffOn_tangentRadius₁.smul (γ.contDiff_unitTangent.comp contDiff_fst).contDiffOn)

lemma tangentIntersect_noncollinear_and_curvature_conds {γ : ClosedConvexSmoothCurve}
    (hpos : γ.IsPositivelyOriented) {t₁ t₂ : ℝ} (h : (t₁, t₂) ∈ γ.tangentDomain) :
    (deriv γ.curve t₁).1 * ((γ.curve t₁).2 - (γ.curve t₂).2) ≠
        (deriv γ.curve t₁).2 * ((γ.curve t₁).1 - (γ.curve t₂).1) ∧
      (deriv γ.curve t₂).1 * ((γ.curve t₁).2 - (γ.curve t₂).2) ≠
        (deriv γ.curve t₂).2 * ((γ.curve t₁).1 - (γ.curve t₂).1) ∧
      (deriv γ.curve t₁).1 * (deriv (deriv γ.curve) t₁).2 ≠
        (deriv (deriv γ.curve) t₁).1 * (deriv γ.curve t₁).2 ∧
      (deriv γ.curve t₂).1 * (deriv (deriv γ.curve) t₂).2 ≠
        (deriv (deriv γ.curve) t₂).1 * (deriv γ.curve t₂).2 := by
  have ht2 := γ.mem_Ioo_of_mem_tangentDomain hpos h
  have hd1 := γ.planarDet_deriv_sub_pos hpos t₁ ht2
  have hd2 := γ.planarDet_deriv_sub_pos hpos t₂ ⟨ht2.2, by linarith [ht2.1]⟩
  rw [γ.periodic t₁] at hd2
  refine ⟨fun heq ↦ hd1.ne' (by simp [Dynamics.planarDet_apply]; linarith),
    fun heq ↦ hd2.ne' (by simp [Dynamics.planarDet_apply]; linarith),
    fun heq ↦ γ.curvature_ne_zero t₁ (by simp only [Dynamics.planarDet_apply]; linarith),
    fun heq ↦ γ.curvature_ne_zero t₂ (by simp only [Dynamics.planarDet_apply]; linarith)⟩

private lemma tangentIntersect_partial_derivs {γ : ClosedConvexSmoothCurve}
    {t₁ t₂ : ℝ} (h : (t₁, t₂) ∈ γ.tangentDomain) :
    let sinΔ := Real.sin (γ.turningAngle t₂ - γ.turningAngle t₁)
    let v₁ := (γ.tangentRadius₁ t₁ t₂ * deriv γ.turningAngle t₁ / sinΔ) • γ.unitTangent t₂
    let v₂ := (γ.tangentRadius₂ t₁ t₂ * deriv γ.turningAngle t₂ / sinΔ) • γ.unitTangent t₁
    HasDerivAt (fun s ↦ γ.tangentIntersect s t₂) v₁ t₁ ∧
      HasDerivAt (fun s ↦ γ.tangentIntersect t₁ s) v₂ t₂ := by
  intro sinΔ v₁ v₂
  have hsin_pos : 0 < sinΔ := Real.sin_pos_of_pos_of_lt_pi h.1 h.2
  have hr1_diff : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ γ.tangentRadius₁ p.1 p.2) (t₁, t₂) :=
    (γ.contDiffOn_tangentRadius₁.contDiffAt (γ.isOpen_tangentDomain.mem_nhds h)).differentiableAt
      (by simp)
  have hr2_diff : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ γ.tangentRadius₂ p.1 p.2) (t₁, t₂) :=
    (γ.contDiffOn_tangentRadius₂.contDiffAt (γ.isOpen_tangentDomain.mem_nhds h)).differentiableAt
      (by simp)
  have h12 : Dynamics.planarDet (γ.unitTangent t₁) (γ.unitTangent t₂) = sinΔ :=
    γ.planarDet_unitTangent t₁ t₂
  have h21 : Dynamics.planarDet (γ.unitTangent t₂) (γ.unitTangent t₁) = -sinΔ := by
    rw [Dynamics.planarDet_swap, h12]
  constructor
  · have hlin : HasDerivAt (fun s : ℝ ↦ (s, t₂)) (1, (0 : ℝ)) t₁ :=
      hasDerivAt_prodMk (hasDerivAt_id' t₁) (hasDerivAt_const t₁ t₂)
    have hr1 : HasDerivAt (fun s : ℝ ↦ γ.tangentRadius₁ s t₂)
        (fderiv ℝ (fun p : ℝ × ℝ ↦ γ.tangentRadius₁ p.1 p.2) (t₁, t₂) (1, 0)) t₁ :=
      by simpa only [Function.comp_def] using hr1_diff.hasFDerivAt.comp_hasDerivAt t₁ hlin
    have hr2 : HasDerivAt (fun s : ℝ ↦ γ.tangentRadius₂ s t₂)
        (fderiv ℝ (fun p : ℝ × ℝ ↦ γ.tangentRadius₂ p.1 p.2) (t₁, t₂) (1, 0)) t₁ :=
      by simpa only [Function.comp_def] using hr2_diff.hasFDerivAt.comp_hasDerivAt t₁ hlin
    have hd_sub : HasDerivAt (fun s ↦ γ.curve t₂ - γ.tangentRadius₂ s t₂ • γ.unitTangent t₂)
        ((-(fderiv ℝ (fun p : ℝ × ℝ ↦ γ.tangentRadius₂ p.1 p.2) (t₁, t₂) (1, 0))) •
          γ.unitTangent t₂) t₁ := by
      simpa only [neg_smul] using (hr2.smul_const (γ.unitTangent t₂)).const_sub (γ.curve t₂)
    have hev : (fun s ↦ γ.curve t₂ - γ.tangentRadius₂ s t₂ • γ.unitTangent t₂) =ᶠ[𝓝 t₁]
        (fun s ↦ γ.tangentIntersect s t₂) := by
      filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
        (γ.isOpen_tangentDomain.mem_nhds h)] with s hs
      exact (γ.tangentIntersect_eq_sub (Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2).ne').symm
    have hd_lhs := hd_sub.congr_of_eventuallyEq hev.symm
    have hd_rhs := (γ.contDiff.differentiable (by simp) t₁).hasDerivAt.add
      (hr1.smul (γ.contDiff_unitTangent.differentiable (by simp) t₁).hasDerivAt)
    have hdet := congrArg (Dynamics.planarDet (γ.unitTangent t₁)) (hd_lhs.unique hd_rhs)
    rw [planarDet_smul_right, h12, planarDet_add_right, planarDet_add_right,
      γ.deriv_eq_planarNorm_smul_unitTangent t₁, planarDet_smul_right, planarDet_smul_right,
      planarDet_smul_right, Dynamics.planarDet_self, γ.planarDet_unitTangent_deriv_unitTangent t₁,
      mul_zero, mul_zero, add_zero, zero_add] at hdet
    refine hd_lhs.congr_deriv ?_
    dsimp only [v₁]
    rw [← eq_div_of_mul_eq hsin_pos.ne' hdet]
  · have hlin : HasDerivAt (fun s : ℝ ↦ (t₁, s)) ((0 : ℝ), 1) t₂ :=
      hasDerivAt_prodMk (hasDerivAt_const t₂ t₁) (hasDerivAt_id' t₂)
    have hr1 : HasDerivAt (fun s : ℝ ↦ γ.tangentRadius₁ t₁ s)
        (fderiv ℝ (fun p : ℝ × ℝ ↦ γ.tangentRadius₁ p.1 p.2) (t₁, t₂) (0, 1)) t₂ :=
      by simpa only [Function.comp_def] using hr1_diff.hasFDerivAt.comp_hasDerivAt t₂ hlin
    have hr2 : HasDerivAt (fun s : ℝ ↦ γ.tangentRadius₂ t₁ s)
        (fderiv ℝ (fun p : ℝ × ℝ ↦ γ.tangentRadius₂ p.1 p.2) (t₁, t₂) (0, 1)) t₂ :=
      by simpa only [Function.comp_def] using hr2_diff.hasFDerivAt.comp_hasDerivAt t₂ hlin
    have hd_sub := (hr1.smul_const (γ.unitTangent t₁)).const_add (γ.curve t₁)
    have hev : (fun s ↦ γ.curve s - γ.tangentRadius₂ t₁ s • γ.unitTangent s) =ᶠ[𝓝 t₂]
        (fun s ↦ γ.tangentIntersect t₁ s) := by
      filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
        (γ.isOpen_tangentDomain.mem_nhds h)] with s hs
      exact (γ.tangentIntersect_eq_sub (Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2).ne').symm
    have hd_rhs := ((γ.contDiff.differentiable (by simp) t₂).hasDerivAt.sub
      (hr2.smul (γ.contDiff_unitTangent.differentiable (by simp) t₂).hasDerivAt)
      ).congr_of_eventuallyEq hev.symm
    have hdet := congrArg (Dynamics.planarDet (γ.unitTangent t₂)) (hd_sub.unique hd_rhs)
    rw [planarDet_smul_right, h21, planarDet_sub_right, planarDet_add_right,
      γ.deriv_eq_planarNorm_smul_unitTangent t₂, planarDet_smul_right, planarDet_smul_right,
      planarDet_smul_right, Dynamics.planarDet_self, γ.planarDet_unitTangent_deriv_unitTangent t₂,
      mul_zero, mul_zero, add_zero, zero_sub] at hdet
    have hdet' : fderiv ℝ (fun p : ℝ × ℝ ↦ γ.tangentRadius₁ p.1 p.2) (t₁, t₂) (0, 1) * sinΔ =
        γ.tangentRadius₂ t₁ t₂ * deriv γ.turningAngle t₂ := by
      have : -(fderiv ℝ (fun p : ℝ × ℝ ↦ γ.tangentRadius₁ p.1 p.2) (t₁, t₂) (0, 1) * sinΔ) =
          -(γ.tangentRadius₂ t₁ t₂ * deriv γ.turningAngle t₂) := by simpa using hdet
      linarith
    refine hd_sub.congr_deriv ?_
    dsimp only [v₂]
    rw [← eq_div_of_mul_eq hsin_pos.ne' hdet']

theorem hasFDerivAt_tangentIntersect {γ : ClosedConvexSmoothCurve} (hpos : γ.IsPositivelyOriented)
    {t₁ t₂ : ℝ} (h : (t₁, t₂) ∈ γ.tangentDomain) :
    let sinΔ := Real.sin (γ.turningAngle t₂ - γ.turningAngle t₁)
    let v₁ := (γ.tangentRadius₁ t₁ t₂ * deriv γ.turningAngle t₁ / sinΔ) • γ.unitTangent t₂
    let v₂ := (γ.tangentRadius₂ t₁ t₂ * deriv γ.turningAngle t₂ / sinΔ) • γ.unitTangent t₁
    ∃ L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ), L (1, 0) = v₁ ∧ L (0, 1) = v₂ ∧
      HasFDerivAt (fun p : ℝ × ℝ ↦ γ.tangentIntersect p.1 p.2)
        (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (t₁, t₂) := by
  intro sinΔ v₁ v₂
  have h1 := γ.tangentRadius₁_pos hpos h
  have h2 := γ.tangentRadius₂_pos hpos h
  have h3 := γ.deriv_turningAngle_pos hpos t₁
  have h4 := γ.deriv_turningAngle_pos hpos t₂
  have hs : 0 < sinΔ := Real.sin_pos_of_pos_of_lt_pi h.1 h.2
  have hdet : Dynamics.planarDet v₁ v₂ ≠ 0 := by
    dsimp only [v₁, v₂]
    rw [planarDet_smul_left, planarDet_smul_right, Dynamics.planarDet_swap (γ.unitTangent t₂),
      γ.planarDet_unitTangent]
    let c1 : ℝ := γ.tangentRadius₁ t₁ t₂ * deriv γ.turningAngle t₁ / sinΔ
    let c2 : ℝ := γ.tangentRadius₂ t₁ t₂ * deriv γ.turningAngle t₂ / sinΔ
    have hc1 : 0 < c1 := by dsimp [c1]; positivity
    have hc2 : 0 < c2 := by dsimp [c2]; positivity
    exact (mul_neg_of_pos_of_neg hc1 (mul_neg_of_pos_of_neg hc2 (neg_neg_of_pos hs))).ne
  let L := linearEquivOfPlanarDetNeZero hdet
  have hF_fd := ((γ.contDiffOn_tangentIntersect.contDiffAt
    (γ.isOpen_tangentDomain.mem_nhds h)).differentiableAt (by simp)).hasFDerivAt
  obtain ⟨hd1, hd2⟩ := γ.tangentIntersect_partial_derivs h
  have hlin1 : HasDerivAt (fun s : ℝ ↦ (s, t₂)) (1, (0 : ℝ)) t₁ :=
    hasDerivAt_prodMk (hasDerivAt_id' t₁) (hasDerivAt_const t₁ t₂)
  have hlin2 : HasDerivAt (fun s : ℝ ↦ (t₁, s)) ((0 : ℝ), 1) t₂ :=
    hasDerivAt_prodMk (hasDerivAt_const t₂ t₁) (hasDerivAt_id' t₂)
  have hcomp1 : HasDerivAt (fun s ↦ γ.tangentIntersect s t₂)
      (fderiv ℝ (fun p : ℝ × ℝ ↦ γ.tangentIntersect p.1 p.2) (t₁, t₂) (1, 0)) t₁ := by
    simpa only [Function.comp_def] using hF_fd.comp_hasDerivAt t₁ hlin1
  have hcomp2 : HasDerivAt (fun s ↦ γ.tangentIntersect t₁ s)
      (fderiv ℝ (fun p : ℝ × ℝ ↦ γ.tangentIntersect p.1 p.2) (t₁, t₂) (0, 1)) t₂ := by
    simpa only [Function.comp_def] using hF_fd.comp_hasDerivAt t₂ hlin2
  have hL1 : fderiv ℝ (fun p : ℝ × ℝ ↦ γ.tangentIntersect p.1 p.2) (t₁, t₂) (1, 0) = v₁ :=
    hcomp1.unique hd1
  have hL2 : fderiv ℝ (fun p : ℝ × ℝ ↦ γ.tangentIntersect p.1 p.2) (t₁, t₂) (0, 1) = v₂ :=
    hcomp2.unique hd2
  refine ⟨L, by simp [L, linearEquivOfPlanarDetNeZero], by simp [L, linearEquivOfPlanarDetNeZero],
    hF_fd.congr_fderiv ?_⟩
  refine ContinuousLinearMap.ext fun p ↦ ?_
  have hp : p = p.1 • (1, (0 : ℝ)) + p.2 • ((0 : ℝ), 1) := by ext <;> simp
  conv_lhs => rw [hp, map_add, map_smul, map_smul, hL1, hL2]
  conv_rhs => rw [hp, map_add, map_smul, map_smul]
  simp [L, linearEquivOfPlanarDetNeZero]

theorem jacobian_tangentIntersect_lt_zero {γ : ClosedConvexSmoothCurve}
    (hpos : γ.IsPositivelyOriented) {t₁ t₂ : ℝ} (h : (t₁, t₂) ∈ γ.tangentDomain) :
    let F : ℝ × ℝ → ℝ × ℝ := fun p ↦ γ.tangentIntersect p.1 p.2
    let J := Dynamics.planarDet (fderiv ℝ F (t₁, t₂) (1, 0)) (fderiv ℝ F (t₁, t₂) (0, 1))
    J = -(γ.tangentRadius₁ t₁ t₂ * γ.tangentRadius₂ t₁ t₂ *
      deriv γ.turningAngle t₁ * deriv γ.turningAngle t₂) /
      Real.sin (γ.turningAngle t₂ - γ.turningAngle t₁) ∧ J < 0 := by
  intro F J
  obtain ⟨L, hL1, hL2, hF_fd⟩ := γ.hasFDerivAt_tangentIntersect hpos h
  have hr1 := γ.tangentRadius₁_pos hpos h
  have hr2 := γ.tangentRadius₂_pos hpos h
  have hθ1 := γ.deriv_turningAngle_pos hpos t₁
  have hθ2 := γ.deriv_turningAngle_pos hpos t₂
  have hsin : 0 < Real.sin (γ.turningAngle t₂ - γ.turningAngle t₁) :=
    Real.sin_pos_of_pos_of_lt_pi h.1 h.2
  have hJ : J = -(γ.tangentRadius₁ t₁ t₂ * γ.tangentRadius₂ t₁ t₂ *
      deriv γ.turningAngle t₁ * deriv γ.turningAngle t₂) /
      Real.sin (γ.turningAngle t₂ - γ.turningAngle t₁) := by
    dsimp only [J]
    rw [hF_fd.fderiv, ContinuousLinearEquiv.coe_coe, hL1, hL2, planarDet_smul_left,
      planarDet_smul_right, Dynamics.planarDet_swap (γ.unitTangent t₂), γ.planarDet_unitTangent]
    field_simp [hsin.ne']
  exact ⟨hJ, hJ ▸ div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) hsin⟩

theorem exists_localInverse_tangentIntersect {γ : ClosedConvexSmoothCurve}
    (hpos : γ.IsPositivelyOriented) {t₁ t₂ : ℝ} (h : (t₁, t₂) ∈ γ.tangentDomain) :
    ∃ (U : Set (ℝ × ℝ)) (inv : (ℝ × ℝ) → (ℝ × ℝ)),
      IsOpen U ∧ γ.tangentIntersect t₁ t₂ ∈ U ∧ ContDiffOn ℝ ∞ inv U ∧
      inv (γ.tangentIntersect t₁ t₂) = (t₁, t₂) ∧
      (∀ P ∈ U, inv P ∈ γ.tangentDomain ∧ γ.tangentIntersect (inv P).1 (inv P).2 = P) := by
  let F : ℝ × ℝ → ℝ × ℝ := fun p ↦ γ.tangentIntersect p.1 p.2
  have hF_cd := γ.contDiffOn_tangentIntersect.contDiffAt (γ.isOpen_tangentDomain.mem_nhds h)
  obtain ⟨L, -, -, hF_fd⟩ := γ.hasFDerivAt_tangentIntersect hpos h
  let Φ := hF_cd.toOpenPartialHomeomorph F hF_fd (by simp)
  let U : Set (ℝ × ℝ) := Φ.target ∩ Φ.symm ⁻¹' γ.tangentDomain
  have hU_open : IsOpen U := Φ.isOpen_inter_preimage_symm γ.isOpen_tangentDomain
  have hinv_self : Φ.symm (F (t₁, t₂)) = (t₁, t₂) :=
    hF_cd.localInverse_apply_image hF_fd (by simp)
  have hFU : F (t₁, t₂) ∈ U := by
    refine ⟨hF_cd.image_mem_toOpenPartialHomeomorph_target hF_fd (by simp), ?_⟩
    change Φ.symm (F (t₁, t₂)) ∈ γ.tangentDomain
    rw [hinv_self]; exact h
  have hinv_cd : ContDiffOn ℝ ∞ Φ.symm U := fun P hP ↦ by
    have hq_dom : Φ.symm P ∈ γ.tangentDomain := hP.2
    obtain ⟨Lq, -, -, hFq_fd⟩ := γ.hasFDerivAt_tangentIntersect hpos hq_dom
    have hFq_cd : ContDiffAt ℝ ∞ F (Φ.symm P) :=
      γ.contDiffOn_tangentIntersect.contDiffAt (γ.isOpen_tangentDomain.mem_nhds hq_dom)
    exact (Φ.contDiffAt_symm hP.1 hFq_fd hFq_cd).contDiffWithinAt
  exact ⟨U, Φ.symm, hU_open, hFU, hinv_cd, hinv_self, fun P hP ↦ ⟨hP.2, Φ.right_inv hP.1⟩⟩

/-! #### Global unique exterior tangency -/

private lemma hasDerivAt_tangentNormalEval (γ : ClosedConvexSmoothCurve) (P : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ Dynamics.planarDet (γ.unitTangent s) (P - γ.curve s))
      (-deriv γ.turningAngle t * Dynamics.planarDot (γ.unitTangent t) (P - γ.curve t)) t := by
  have hu := γ.hasDerivAt_unitTangent t
  have hsub : HasDerivAt (fun s ↦ P - γ.curve s) (-deriv γ.curve t) t :=
    (γ.contDiff.differentiable (by simp) t).hasDerivAt.const_sub P
  let fstL := ContinuousLinearMap.fst ℝ ℝ ℝ
  let sndL := ContinuousLinearMap.snd ℝ ℝ ℝ
  have h1 : HasDerivAt (fun s ↦ (γ.unitTangent s).1 * (P - γ.curve s).2)
      ((deriv γ.turningAngle t • (-(γ.unitTangent t).2, (γ.unitTangent t).1)).1 *
          (P - γ.curve t).2 +
        (γ.unitTangent t).1 * (-deriv γ.curve t).2) t :=
    (fstL.hasFDerivAt.comp_hasDerivAt t hu).mul (sndL.hasFDerivAt.comp_hasDerivAt t hsub)
  have h2 : HasDerivAt (fun s ↦ (γ.unitTangent s).2 * (P - γ.curve s).1)
      ((deriv γ.turningAngle t • (-(γ.unitTangent t).2, (γ.unitTangent t).1)).2 *
          (P - γ.curve t).1 +
        (γ.unitTangent t).2 * (-deriv γ.curve t).1) t :=
    (sndL.hasFDerivAt.comp_hasDerivAt t hu).mul (fstL.hasFDerivAt.comp_hasDerivAt t hsub)
  refine (h1.sub h2).congr_deriv ?_
  have hcross : (γ.unitTangent t).1 * (deriv γ.curve t).2 -
      (γ.unitTangent t).2 * (deriv γ.curve t).1 = 0 := by
    change Dynamics.planarDet (γ.unitTangent t) (deriv γ.curve t) = 0
    rw [γ.deriv_eq_planarNorm_smul_unitTangent t, planarDet_smul_right, Dynamics.planarDet_self,
      mul_zero]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_neg, Prod.snd_neg,
    Dynamics.planarDot_apply, Prod.fst_sub, Prod.snd_sub] at hcross ⊢
  linear_combination -hcross

private lemma unitTangent_decomp {γ : ClosedConvexSmoothCurve} {t : ℝ} {w : ℝ × ℝ}
    (hdet : Dynamics.planarDet (γ.unitTangent t) w = 0) :
    w = Dynamics.planarDot (γ.unitTangent t) w • γ.unitTangent t := by
  have hsq : (γ.unitTangent t).1 ^ 2 + (γ.unitTangent t).2 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) (γ.planarNorm_unitTangent t)
    rwa [Dynamics.sq_planarNorm, one_pow] at h
  simp only [Dynamics.planarDet_apply] at hdet
  ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Dynamics.planarDot_apply]
  · linear_combination -w.1 * hsq - (γ.unitTangent t).2 * hdet
  · linear_combination -w.2 * hsq + (γ.unitTangent t).1 * hdet

private lemma unitTangent_perp_decomp {γ : ClosedConvexSmoothCurve} {t : ℝ} {w : ℝ × ℝ}
    (hdot : Dynamics.planarDot (γ.unitTangent t) w = 0) :
    w = Dynamics.planarDet (γ.unitTangent t) w •
      (-(γ.unitTangent t).2, (γ.unitTangent t).1) := by
  have hsq : (γ.unitTangent t).1 ^ 2 + (γ.unitTangent t).2 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) (γ.planarNorm_unitTangent t)
    rwa [Dynamics.sq_planarNorm, one_pow] at h
  simp only [Dynamics.planarDot_apply] at hdot
  ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Dynamics.planarDet_apply]
  · linear_combination -w.1 * hsq + (γ.unitTangent t).1 * hdot
  · linear_combination -w.2 * hsq + (γ.unitTangent t).2 * hdot

private lemma exists_unitTangent_eq (γ : ClosedConvexSmoothCurve) (hpos : γ.IsPositivelyOriented)
    {e : ℝ × ℝ} (he : Dynamics.planarNorm e = 1) : ∃ t : ℝ, γ.unitTangent t = e := by
  let z₀ : ℂ := complexOfProd (γ.unitTangent 0)
  let z : ℂ := complexOfProd e
  have hz₀ : ‖z₀‖ = 1 := by simpa [z₀, norm_complexOfProd] using γ.planarNorm_unitTangent 0
  have hz : ‖z‖ = 1 := by simpa [z, norm_complexOfProd] using he
  have hz₀_ne : z₀ ≠ 0 := by intro h0; rw [h0, norm_zero] at hz₀; norm_num at hz₀
  let α : ℝ := Complex.arg (z / z₀)
  have hα_Icc : α ∈ Set.Icc (γ.turningAngle (-γ.period)) (γ.turningAngle γ.period) := by
    have h1 := γ.turningAngle_add_int_mul_period hpos (-1) 0
    have h2 := γ.turningAngle_add_period hpos 0
    simp only [turningAngle_zero, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
      zero_add] at h1 h2
    rw [h1, h2]
    have hneg_pi : -Real.pi < α := Complex.neg_pi_lt_arg (z / z₀)
    have hle_pi : α ≤ Real.pi := Complex.arg_le_pi (z / z₀)
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc (by linarith [γ.period_pos])
    γ.contDiff_turningAngle.continuous.continuousOn hα_Icc
  refine ⟨t, complexOfProd_injective ?_⟩
  have hexp_arg : Complex.exp (Complex.I * (α : ℂ)) = z / z₀ := by
    have hnorm : ‖z / z₀‖ = 1 := by rw [norm_div, hz, hz₀, div_one]
    have harg := Complex.norm_mul_exp_arg_mul_I (z / z₀)
    rw [hnorm, Complex.ofReal_one, one_mul] at harg
    change Complex.exp ((α : ℂ) * Complex.I) = z / z₀ at harg
    rw [mul_comm]; exact harg
  have huc := γ.unitTangent_complex_exp 0 t
  rw [γ.turningAngle_zero, sub_zero, ht, hexp_arg, div_mul_cancel₀ _ hz₀_ne] at huc
  exact huc

private lemma exists_tangentDet_pos_neg (γ : ClosedConvexSmoothCurve)
    (hpos : γ.IsPositivelyOriented) {P : ℝ × ℝ} (hP : P ∉ γ.region) :
    ∃ t₀ t₁ : ℝ, t₀ < t₁ ∧ t₁ < t₀ + γ.period ∧
      Dynamics.planarDet (γ.unitTangent t₀) (P - γ.curve t₀) < 0 ∧
      0 < Dynamics.planarDet (γ.unitTangent t₁) (P - γ.curve t₁) := by
  obtain ⟨O, hO⟩ := γ.interior_nonempty
  have hPO : P ≠ O := fun h ↦ hP (h ▸ interior_subset hO)
  let w : ℝ × ℝ := P - O
  have hw0 : w ≠ 0 := sub_ne_zero.mpr hPO
  have hw_pos : 0 < Dynamics.planarNorm w := Dynamics.planarNorm_pos_of_ne_zero hw0
  let e : ℝ × ℝ := (1 / Dynamics.planarNorm w) • (w.2, -w.1)
  have he_norm : Dynamics.planarNorm e = 1 := by
    rw [Dynamics.planarNorm_smul, abs_of_pos (one_div_pos.mpr hw_pos), one_div,
      show Dynamics.planarNorm (w.2, -w.1) = Dynamics.planarNorm w by
        simp only [Dynamics.planarNorm_apply, neg_sq]; congr 1; ring,
      inv_mul_cancel₀ hw_pos.ne']
  obtain ⟨t₁', ht₁'⟩ := γ.exists_unitTangent_eq hpos he_norm
  have hdet_pos : 0 < Dynamics.planarDet (γ.unitTangent t₁') (P - γ.curve t₁') := by
    have hsplit : P - γ.curve t₁' = w + (O - γ.curve t₁') := by dsimp [w]; abel
    have h1 : Dynamics.planarDet (γ.unitTangent t₁') w = Dynamics.planarNorm w := by
      have hdet_w : Dynamics.planarDet (w.2, -w.1) w = Dynamics.planarNorm w ^ 2 := by
        rw [Dynamics.sq_planarNorm, Dynamics.planarDet_apply]; ring
      rw [ht₁', planarDet_smul_left, one_div, hdet_w, sq, ← mul_assoc,
        inv_mul_cancel₀ hw_pos.ne', one_mul]
    rw [hsplit, planarDet_add_right, h1]
    exact add_pos hw_pos (γ.planarDet_unitTangent_sub_interior_pos hpos t₁' hO)
  obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := γ.isCompact_region.exists_isMinOn
    (f := fun p : ℝ × ℝ ↦ Dynamics.planarNormSq (P - p))
    ⟨γ.curve 0, γ.mem_region 0⟩
    (((continuous_const.sub continuous_fst).pow 2 |>.add
      ((continuous_const.sub continuous_snd).pow 2)).continuousOn)
  have hx₀P : P - x₀ ≠ 0 := sub_ne_zero.mpr fun h ↦ hP (h ▸ hx₀_mem)
  have hx₀_not_int : x₀ ∉ interior γ.region := by
    intro hx₀_int
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀_int
    have hPn : 0 < ‖P - x₀‖ := norm_pos_iff.mpr hx₀P
    let δ : ℝ := min (1 / 2) (r / (2 * ‖P - x₀‖))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδ_le : δ ≤ 1 / 2 := min_le_left _ _
    let y : ℝ × ℝ := x₀ + δ • (P - x₀)
    have hy_mem : y ∈ γ.region := interior_subset (hball (by
      rw [Metric.mem_ball, dist_eq_norm, show y - x₀ = δ • (P - x₀) by dsimp [y]; abel,
        norm_smul, Real.norm_eq_abs, abs_of_pos hδ_pos]
      calc δ * ‖P - x₀‖ ≤ (r / (2 * ‖P - x₀‖)) * ‖P - x₀‖ :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hPn.le
        _ = r / 2 := by field_simp [hPn.ne']
        _ < r := half_lt_self hr))
    have hy_min : Dynamics.planarNormSq (P - x₀) ≤ Dynamics.planarNormSq (P - y) :=
      hx₀_min hy_mem
    have hPy : P - y = (1 - δ) • (P - x₀) := by
      dsimp [y]; ext <;> simp <;> ring
    have hPy_sq : Dynamics.planarNormSq (P - y) =
        (1 - δ) ^ 2 * Dynamics.planarNormSq (P - x₀) := by
      rw [hPy]; simp only [Dynamics.planarNormSq_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    have hsq_pos : 0 < Dynamics.planarNormSq (P - x₀) :=
      lt_of_le_of_ne (Dynamics.planarNormSq_nonneg _)
        (Ne.symm (Dynamics.planarNormSq_eq_zero_iff.not.mpr hx₀P))
    rw [hPy_sq] at hy_min
    have h2d : 0 < δ * (2 - δ) * Dynamics.planarNormSq (P - x₀) := by
      have : 0 < 2 - δ := by linarith
      positivity
    linarith
  have hx₀_range : x₀ ∈ Set.range γ.curve := by
    rw [γ.range_eq_frontier, frontier, γ.isCompact_region.isClosed.closure_eq]
    exact ⟨hx₀_mem, hx₀_not_int⟩
  obtain ⟨t₀, ht₀_eq⟩ := hx₀_range
  have hmin_t : IsLocalMin (fun t ↦ Dynamics.planarNormSq (P - γ.curve t)) t₀ :=
    Filter.Eventually.of_forall fun t ↦ by
      dsimp only; rw [ht₀_eq]; exact hx₀_min (γ.mem_region t)
  have hder_sq : HasDerivAt (fun t ↦ Dynamics.planarNormSq (P - γ.curve t))
      (-2 * Dynamics.planarDot (P - γ.curve t₀) (deriv γ.curve t₀)) t₀ := by
    have h1 := (γ.contDiff.differentiable (by simp) t₀).hasDerivAt.const_sub P
    have hc1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t₀ h1
    have hc2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t₀ h1
    have hc1p : HasDerivAt (fun t ↦ (P - γ.curve t).1 ^ 2)
        ((-deriv γ.curve t₀).1 * (P - γ.curve t₀).1 +
          (P - γ.curve t₀).1 * (-deriv γ.curve t₀).1) t₀ :=
      (hc1.mul hc1).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ sq _)
    have hc2p : HasDerivAt (fun t ↦ (P - γ.curve t).2 ^ 2)
        ((-deriv γ.curve t₀).2 * (P - γ.curve t₀).2 +
          (P - γ.curve t₀).2 * (-deriv γ.curve t₀).2) t₀ :=
      (hc2.mul hc2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ sq _)
    refine (hc1p.add hc2p).congr_deriv ?_
    simp only [Dynamics.planarDot_apply, Prod.fst_neg, Prod.snd_neg, Prod.fst_sub, Prod.snd_sub]
    ring
  have hdot_tan : Dynamics.planarDot (γ.unitTangent t₀) (P - γ.curve t₀) = 0 := by
    have hd0 := hder_sq.deriv ▸ hmin_t.deriv_eq_zero
    have hdot_d : Dynamics.planarDot (P - γ.curve t₀) (deriv γ.curve t₀) = 0 := by linarith
    rw [γ.deriv_eq_planarNorm_smul_unitTangent t₀, planarDot_smul_right, mul_eq_zero] at hdot_d
    rw [Dynamics.planarDot_comm]
    exact hdot_d.resolve_left (Dynamics.planarNorm_pos_of_ne_zero (γ.regular t₀)).ne'
  have hdot_O : Dynamics.planarDot (P - x₀) (O - x₀) ≤ 0 := by
    by_contra hgt; push Not at hgt
    let d := Dynamics.planarDot (P - x₀) (O - x₀)
    let N := Dynamics.planarNormSq (O - x₀) + 1
    have hN : 0 < N := by positivity [Dynamics.planarNormSq_nonneg (O - x₀)]
    let lam : ℝ := min 1 (d / N)
    have hlam_pos : 0 < lam := lt_min one_pos (div_pos hgt hN)
    have hlam_le : lam ≤ 1 := min_le_left _ _
    let q : ℝ × ℝ := (1 - lam) • x₀ + lam • O
    have hq_mem : q ∈ γ.region :=
      γ.convex_region hx₀_mem (interior_subset hO) (by linarith) hlam_pos.le (by ring)
    have hPq : P - q = (P - x₀) - lam • (O - x₀) := by
      dsimp [q]; ext <;> simp <;> ring
    have hPq_sq : Dynamics.planarNormSq (P - q) =
        Dynamics.planarNormSq (P - x₀) - 2 * lam * d +
          lam ^ 2 * Dynamics.planarNormSq (O - x₀) := by
      rw [hPq]; simp only [Dynamics.planarNormSq_apply, Dynamics.planarDot_apply, Prod.fst_sub,
        Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, d]; ring
    have hmin_q : Dynamics.planarNormSq (P - x₀) ≤ Dynamics.planarNormSq (P - q) :=
      hx₀_min hq_mem
    rw [hPq_sq] at hmin_q
    have hlam_d : lam * N ≤ d := (le_div_iff₀ hN).mp (min_le_right _ _)
    have hsq_le : lam ^ 2 * Dynamics.planarNormSq (O - x₀) < lam * d := by
      have : lam * Dynamics.planarNormSq (O - x₀) < lam * N :=
        mul_lt_mul_of_pos_left (by linarith [show (0 : ℝ) < 1 by norm_num]) hlam_pos
      nlinarith
    nlinarith
  have hdet_neg : Dynamics.planarDet (γ.unitTangent t₀) (P - γ.curve t₀) < 0 := by
    have hdecomp := unitTangent_perp_decomp hdot_tan
    have hne : Dynamics.planarDet (γ.unitTangent t₀) (P - γ.curve t₀) ≠ 0 := fun h0 ↦ by
      rw [h0, zero_smul, ht₀_eq] at hdecomp; exact hx₀P hdecomp
    have hdot_calc : Dynamics.planarDot (P - x₀) (O - x₀) =
        Dynamics.planarDet (γ.unitTangent t₀) (P - γ.curve t₀) *
          Dynamics.planarDet (γ.unitTangent t₀) (O - γ.curve t₀) := by
      rw [← ht₀_eq]; conv_lhs => rw [hdecomp]
      simp only [Dynamics.planarDot_apply, Dynamics.planarDet_apply, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul]; ring
    rw [hdot_calc] at hdot_O
    have hdetO := γ.planarDet_unitTangent_sub_interior_pos hpos t₀ hO
    exact lt_of_le_of_ne (nonpos_of_mul_nonpos_left hdot_O hdetO) hne
  obtain ⟨t₁, ht₁_Ico, ht₁_eq, k, hk⟩ := γ.exists_mem_Ico_curve_eq t₀ t₁'
  have hu₁ : γ.unitTangent t₁ = γ.unitTangent t₁' := by
    rw [hk]; exact (γ.periodic_unitTangent.int_mul k t₁).symm
  have hdet₁_pos : 0 < Dynamics.planarDet (γ.unitTangent t₁) (P - γ.curve t₁) := by
    rw [hu₁, ← ht₁_eq]; exact hdet_pos
  have ht₁_ne : t₁ ≠ t₀ := fun h ↦ by rw [h] at hdet₁_pos; linarith
  exact ⟨t₀, t₁, lt_of_le_of_ne ht₁_Ico.1 (Ne.symm ht₁_ne), ht₁_Ico.2, hdet_neg, hdet₁_pos⟩

private lemma planarNormSq_unitTangent (γ : ClosedConvexSmoothCurve) (t : ℝ) :
    Dynamics.planarNormSq (γ.unitTangent t) = 1 := by
  rw [Dynamics.planarNormSq_apply, ← Dynamics.sq_planarNorm, γ.planarNorm_unitTangent, one_pow]

private lemma exterior_tangent_roots_pair {γ : ClosedConvexSmoothCurve}
    (hpos : γ.IsPositivelyOriented) {P : ℝ × ℝ} {t s : ℝ}
    (hs : s ∈ Set.Ioo t (t + γ.period))
    (ht0 : Dynamics.planarDet (γ.unitTangent t) (P - γ.curve t) = 0)
    (hs0 : Dynamics.planarDet (γ.unitTangent s) (P - γ.curve s) = 0) :
    0 < Dynamics.planarDot (γ.unitTangent t) (P - γ.curve t) *
        Real.sin (γ.turningAngle s - γ.turningAngle t) ∧
      0 < -Dynamics.planarDot (γ.unitTangent s) (P - γ.curve s) *
        Real.sin (γ.turningAngle s - γ.turningAngle t) := by
  have hwt := unitTangent_decomp ht0
  have hws := unitTangent_decomp hs0
  have hd1 := γ.planarDet_unitTangent_sub_pos hpos t hs
  have hd2 := γ.planarDet_unitTangent_sub_pos hpos s ⟨hs.2, by linarith [hs.1]⟩
  rw [γ.periodic t] at hd2
  have hdiff1 : γ.curve s - γ.curve t = (P - γ.curve t) - (P - γ.curve s) := by abel
  have hdiff2 : γ.curve t - γ.curve s = (P - γ.curve s) - (P - γ.curve t) := by abel
  rw [hdiff1, planarDet_sub_right, ht0, zero_sub] at hd1
  conv_rhs at hd1 => rw [hws]
  rw [planarDet_smul_right, γ.planarDet_unitTangent] at hd1
  rw [hdiff2, planarDet_sub_right, hs0, zero_sub] at hd2
  conv_rhs at hd2 => rw [hwt]
  rw [planarDet_smul_right, Dynamics.planarDet_swap, γ.planarDet_unitTangent] at hd2
  refine ⟨by linarith, by linarith⟩

private lemma exists_exterior_tangency_pair {γ : ClosedConvexSmoothCurve}
    (hpos : γ.IsPositivelyOriented) {P : ℝ × ℝ} (hP : P ∉ γ.region) :
    ∃ t₁ t₂ : ℝ, (t₁, t₂) ∈ γ.tangentDomain ∧ γ.tangentIntersect t₁ t₂ = P := by
  obtain ⟨t₀, tplus, ht₀p, hpt₀, hneg, hpos_t⟩ := γ.exists_tangentDet_pos_neg hpos hP
  let φ : ℝ → ℝ := fun t ↦ Dynamics.planarDet (γ.unitTangent t) (P - γ.curve t)
  have hφ_der : ∀ t, HasDerivAt φ
      (-deriv γ.turningAngle t * Dynamics.planarDot (γ.unitTangent t) (P - γ.curve t)) t :=
    fun t ↦ γ.hasDerivAt_tangentNormalEval P t
  have hφ_cont : Continuous φ := continuous_iff_continuousAt.mpr fun t ↦ (hφ_der t).continuousAt
  have hψ_ne : ∀ t, φ t = 0 → Dynamics.planarDot (γ.unitTangent t) (P - γ.curve t) ≠ 0 :=
    fun t ht0 hψ0 ↦ hP (by
      have hdecomp := unitTangent_decomp ht0
      rw [hψ0, zero_smul, sub_eq_zero] at hdecomp
      exact hdecomp ▸ γ.mem_region t)
  let S₂ : Set ℝ := {t ∈ Set.Icc t₀ tplus | 0 ≤ φ t}
  have hS₂_ne : S₂.Nonempty := ⟨tplus, ⟨ht₀p.le, le_rfl⟩, hpos_t.le⟩
  have hS₂_closed : IsClosed S₂ := isClosed_Icc.inter (isClosed_le continuous_const hφ_cont)
  let t₂ : ℝ := sInf S₂
  have ht₂_mem : t₂ ∈ S₂ := hS₂_closed.csInf_mem hS₂_ne ⟨t₀, fun _ h ↦ h.1.1⟩
  have ht₂_gt : t₀ < t₂ := lt_of_le_of_ne ht₂_mem.1.1 fun h ↦ by
    have hge := ht₂_mem.2; rw [← h] at hge; exact hneg.not_ge hge
  have ht₂_before : ∀ s ∈ Set.Ico t₀ t₂, φ s < 0 := fun s hs ↦
    lt_of_not_ge fun hge ↦ (not_le_of_gt hs.2)
      (csInf_le ⟨t₀, fun _ h ↦ h.1.1⟩ ⟨⟨hs.1, hs.2.le.trans ht₂_mem.1.2⟩, hge⟩)
  have ht₂_zero : φ t₂ = 0 := by
    refine le_antisymm ?_ ht₂_mem.2
    by_contra hgt; push Not at hgt
    obtain ⟨δ, hδ, hδ_ball⟩ := Metric.mem_nhds_iff.mp
      ((hφ_cont.continuousAt (x := t₂)).eventually (lt_mem_nhds hgt))
    let x := max t₀ (t₂ - δ / 2)
    have hx_ge : t₀ ≤ x := le_max_left _ _
    have hx_lt : x < t₂ := max_lt ht₂_gt (by linarith)
    have hx_ball : x ∈ Metric.ball t₂ δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hx_lt)]
      linarith [le_max_right t₀ (t₂ - δ / 2)]
    exact (ht₂_before x ⟨hx_ge, hx_lt⟩).not_ge (hδ_ball hx_ball).le
  have ht₂_dot : Dynamics.planarDot (γ.unitTangent t₂) (P - γ.curve t₂) < 0 := by
    refine lt_of_le_of_ne ?_ (hψ_ne t₂ ht₂_zero)
    by_contra hgt; push Not at hgt
    have hder_neg : -deriv γ.turningAngle t₂ *
        Dynamics.planarDot (γ.unitTangent t₂) (P - γ.curve t₂) < 0 :=
      mul_neg_of_neg_of_pos (neg_neg_of_pos (γ.deriv_turningAngle_pos hpos t₂)) hgt
    have hslope := (hasDerivAt_iff_tendsto_slope.mp (hφ_der t₂)).mono_left
      (nhdsWithin_mono t₂ (show Set.Iio t₂ ⊆ {t₂}ᶜ from fun _ hx ↦ ne_of_lt hx))
    obtain ⟨x, hx_lt, hx_Ico⟩ :=
      ((hslope.eventually (gt_mem_nhds hder_neg)).and (Ico_mem_nhdsLT ht₂_gt)).exists
    have hx_neg := ht₂_before x hx_Ico
    have hslope_pos : 0 < slope φ t₂ x := by
      rw [slope_def_field, ht₂_zero, sub_zero]
      exact div_pos_of_neg_of_neg hx_neg (sub_neg.mpr hx_Ico.2)
    linarith
  let S₁ : Set ℝ := {t ∈ Set.Icc tplus (t₀ + γ.period) | φ t ≤ 0}
  have hφ_per : φ (t₀ + γ.period) = φ t₀ := by
    simp only [φ, γ.periodic_unitTangent t₀, γ.periodic t₀]
  have hS₁_ne : S₁.Nonempty := ⟨t₀ + γ.period, ⟨hpt₀.le, le_rfl⟩, hφ_per ▸ hneg.le⟩
  have hS₁_closed : IsClosed S₁ := isClosed_Icc.inter (isClosed_le hφ_cont continuous_const)
  let t₁ : ℝ := sInf S₁
  have ht₁_mem : t₁ ∈ S₁ := hS₁_closed.csInf_mem hS₁_ne ⟨tplus, fun _ h ↦ h.1.1⟩
  have ht₁_gt : tplus < t₁ := lt_of_le_of_ne ht₁_mem.1.1 fun h ↦ by
    have hle := ht₁_mem.2; rw [← h] at hle; exact hpos_t.not_ge hle
  have ht₁_before : ∀ s ∈ Set.Ico tplus t₁, 0 < φ s := fun s hs ↦
    lt_of_not_ge fun hle ↦ (not_le_of_gt hs.2)
      (csInf_le ⟨tplus, fun _ h ↦ h.1.1⟩ ⟨⟨hs.1, hs.2.le.trans ht₁_mem.1.2⟩, hle⟩)
  have ht₁_zero : φ t₁ = 0 := by
    refine le_antisymm ht₁_mem.2 ?_
    by_contra hlt; push Not at hlt
    obtain ⟨δ, hδ, hδ_ball⟩ := Metric.mem_nhds_iff.mp
      ((hφ_cont.continuousAt (x := t₁)).eventually (gt_mem_nhds hlt))
    let x := max tplus (t₁ - δ / 2)
    have hx_ge : tplus ≤ x := le_max_left _ _
    have hx_lt : x < t₁ := max_lt ht₁_gt (by linarith)
    have hx_ball : x ∈ Metric.ball t₁ δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hx_lt)]
      linarith [le_max_right tplus (t₁ - δ / 2)]
    have hlt_x : φ x < 0 := hδ_ball hx_ball
    have hpos_x : 0 < φ x := ht₁_before x ⟨hx_ge, hx_lt⟩
    linarith
  have ht₁_dot : 0 < Dynamics.planarDot (γ.unitTangent t₁) (P - γ.curve t₁) := by
    refine lt_of_le_of_ne ?_ (hψ_ne t₁ ht₁_zero).symm
    by_contra hlt; push Not at hlt
    have hder_pos : 0 < -deriv γ.turningAngle t₁ *
        Dynamics.planarDot (γ.unitTangent t₁) (P - γ.curve t₁) :=
      mul_pos_of_neg_of_neg (neg_neg_of_pos (γ.deriv_turningAngle_pos hpos t₁)) hlt
    have hslope := (hasDerivAt_iff_tendsto_slope.mp (hφ_der t₁)).mono_left
      (nhdsWithin_mono t₁ (show Set.Iio t₁ ⊆ {t₁}ᶜ from fun _ hx ↦ ne_of_lt hx))
    obtain ⟨x, hx_lt, hx_Ico⟩ :=
      ((hslope.eventually (lt_mem_nhds hder_pos)).and (Ico_mem_nhdsLT ht₁_gt)).exists
    have hx_pos := ht₁_before x hx_Ico
    have hslope_neg : slope φ t₁ x < 0 := by
      rw [slope_def_field, ht₁_zero, sub_zero]
      exact div_neg_of_pos_of_neg hx_pos (sub_neg.mpr hx_Ico.2)
    linarith
  let t₂' : ℝ := t₂ + γ.period
  have ht₂'_Ioo : t₂' ∈ Set.Ioo t₁ (t₁ + γ.period) :=
    ⟨by linarith [ht₁_mem.1.2, ht₂_gt], by linarith [ht₂_mem.1.2, ht₁_gt]⟩
  have ht₂'_zero : φ t₂' = 0 := by
    dsimp only [φ, t₂']; rw [γ.periodic_unitTangent, γ.periodic]; exact ht₂_zero
  have ht₂'_dot : Dynamics.planarDot (γ.unitTangent t₂') (P - γ.curve t₂') < 0 := by
    dsimp only [t₂']; rw [γ.periodic_unitTangent, γ.periodic]; exact ht₂_dot
  obtain ⟨hsin1, _⟩ := γ.exterior_tangent_roots_pair hpos ht₂'_Ioo ht₁_zero ht₂'_zero
  have hsin_pos : 0 < Real.sin (γ.turningAngle t₂' - γ.turningAngle t₁) :=
    pos_of_mul_pos_right hsin1 ht₁_dot.le
  have hθ_pos : 0 < γ.turningAngle t₂' - γ.turningAngle t₁ :=
    sub_pos.mpr (γ.strictMono_turningAngle hpos ht₂'_Ioo.1)
  have hθ_lt_2pi : γ.turningAngle t₂' - γ.turningAngle t₁ < 2 * Real.pi := by
    have h : γ.turningAngle t₂' < γ.turningAngle t₁ + 2 * Real.pi := by
      simpa only [γ.turningAngle_add_period hpos t₁] using
        γ.strictMono_turningAngle hpos ht₂'_Ioo.2
    linarith
  have hθ_lt_pi : γ.turningAngle t₂' - γ.turningAngle t₁ < Real.pi := by
    by_contra hge; push Not at hge
    have hsin_nonpos : Real.sin (γ.turningAngle t₂' - γ.turningAngle t₁) ≤ 0 := by
      have heq : Real.sin (γ.turningAngle t₂' - γ.turningAngle t₁) =
          -Real.sin (γ.turningAngle t₂' - γ.turningAngle t₁ - Real.pi) := by
        rw [Real.sin_sub_pi, neg_neg]
      rw [heq, neg_nonpos]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    linarith
  have hdom : (t₁, t₂') ∈ γ.tangentDomain := ⟨hθ_pos, hθ_lt_pi⟩
  have hc₁_eq : Dynamics.planarDot (γ.unitTangent t₁) (P - γ.curve t₁) =
      γ.tangentRadius₁ t₁ t₂' := by
    have hdet2 : Dynamics.planarDet (γ.unitTangent t₂') (P - γ.curve t₂') = 0 := ht₂'_zero
    have hP1 : P = γ.curve t₁ +
        Dynamics.planarDot (γ.unitTangent t₁) (P - γ.curve t₁) • γ.unitTangent t₁ :=
      (add_sub_cancel (γ.curve t₁) P).symm.trans
        (congrArg (γ.curve t₁ + ·) (unitTangent_decomp ht₁_zero))
    conv_lhs at hdet2 => rw [hP1]
    rw [show γ.curve t₁ +
        Dynamics.planarDot (γ.unitTangent t₁) (P - γ.curve t₁) • γ.unitTangent t₁ -
          γ.curve t₂' =
        (γ.curve t₁ - γ.curve t₂') +
          Dynamics.planarDot (γ.unitTangent t₁) (P - γ.curve t₁) • γ.unitTangent t₁ by abel,
      planarDet_add_right, planarDet_smul_right,
      Dynamics.planarDet_swap (γ.unitTangent t₂') (γ.unitTangent t₁),
      γ.planarDet_unitTangent t₁ t₂'] at hdet2
    rw [tangentRadius₁_def, eq_div_iff hsin_pos.ne']; linarith
  have hP_eq : γ.tangentIntersect t₁ t₂' = P := by
    rw [tangentIntersect_def, ← hc₁_eq, ← unitTangent_decomp ht₁_zero]; abel
  exact ⟨t₁, t₂', hdom, hP_eq⟩

/-- Uniqueness modulo `γ.period` of the parameter pair `(t₁, t₂) ∈ γ.tangentDomain` mapping to
a point `P ∉ γ.region`. -/
theorem tangentIntersect_pair_unique {γ : ClosedConvexSmoothCurve}
    (hpos : γ.IsPositivelyOriented) {t₁ t₂ s₁ s₂ : ℝ}
    (ht : (t₁, t₂) ∈ γ.tangentDomain) (hs : (s₁, s₂) ∈ γ.tangentDomain)
    (heq : γ.tangentIntersect s₁ s₂ = γ.tangentIntersect t₁ t₂) :
    ∃ k : ℤ, s₁ = t₁ + k * γ.period ∧ s₂ = t₂ + k * γ.period := by
  let P := γ.tangentIntersect t₁ t₂
  have h_fwd_det : ∀ a b, (a, b) ∈ γ.tangentDomain → γ.tangentIntersect a b = P →
      Dynamics.planarDet (γ.unitTangent a) (P - γ.curve a) = 0 ∧
      0 < Dynamics.planarDot (γ.unitTangent a) (P - γ.curve a) := fun a b hab hPeq ↦ by
    have hsub : P - γ.curve a = γ.tangentRadius₁ a b • γ.unitTangent a := by
      rw [← hPeq, tangentIntersect_def, add_sub_cancel_left]
    refine ⟨?_, ?_⟩
    · rw [hsub, planarDet_smul_right, Dynamics.planarDet_self, mul_zero]
    · rw [hsub, planarDot_smul_right, Dynamics.planarDot_self, γ.planarNormSq_unitTangent,
        mul_one]
      exact γ.tangentRadius₁_pos hpos hab
  have h_bwd_det : ∀ a b, (a, b) ∈ γ.tangentDomain → γ.tangentIntersect a b = P →
      Dynamics.planarDet (γ.unitTangent b) (P - γ.curve b) = 0 ∧
      Dynamics.planarDot (γ.unitTangent b) (P - γ.curve b) < 0 := fun a b hab hPeq ↦ by
    have hsin := (Real.sin_pos_of_pos_of_lt_pi hab.1 hab.2).ne'
    have hsub : P - γ.curve b = -γ.tangentRadius₂ a b • γ.unitTangent b := by
      rw [← hPeq, γ.tangentIntersect_eq_sub hsin, neg_smul, sub_sub_cancel_left]
    refine ⟨?_, ?_⟩
    · rw [hsub, planarDet_smul_right, Dynamics.planarDet_self, mul_zero]
    · rw [hsub, planarDot_smul_right, Dynamics.planarDot_self, γ.planarNormSq_unitTangent,
        mul_one, neg_lt_zero]
      exact γ.tangentRadius₂_pos hpos hab
  obtain ⟨ht1_det, ht1_dot⟩ := h_fwd_det t₁ t₂ ht rfl
  obtain ⟨hs1_det, hs1_dot⟩ := h_fwd_det s₁ s₂ hs heq
  obtain ⟨ht2_det, ht2_dot⟩ := h_bwd_det t₁ t₂ ht rfl
  obtain ⟨hs2_det, hs2_dot⟩ := h_bwd_det s₁ s₂ hs heq
  obtain ⟨r₁, hr₁_Ico, hr₁_eq, k, hk₁⟩ := γ.exists_mem_Ico_curve_eq t₁ s₁
  have hr₁_det : Dynamics.planarDet (γ.unitTangent r₁) (P - γ.curve r₁) = 0 := by
    rw [hk₁, γ.periodic_unitTangent.int_mul k r₁, γ.periodic.int_mul k r₁] at hs1_det
    exact hs1_det
  have hr₁_dot : 0 < Dynamics.planarDot (γ.unitTangent r₁) (P - γ.curve r₁) := by
    rw [hk₁, γ.periodic_unitTangent.int_mul k r₁, γ.periodic.int_mul k r₁] at hs1_dot
    exact hs1_dot
  have hr₁_eq_t₁ : r₁ = t₁ := by
    by_contra hne
    obtain ⟨h1, h2⟩ := γ.exterior_tangent_roots_pair hpos
      ⟨lt_of_le_of_ne hr₁_Ico.1 (Ne.symm hne), hr₁_Ico.2⟩ ht1_det hr₁_det
    nlinarith [mul_neg_of_pos_of_neg ht1_dot (neg_lt_zero.mpr hr₁_dot),
      show (0 : ℝ) < (Dynamics.planarDot (γ.unitTangent t₁) (P - γ.curve t₁) *
          Real.sin (γ.turningAngle r₁ - γ.turningAngle t₁)) *
        (-Dynamics.planarDot (γ.unitTangent r₁) (P - γ.curve r₁) *
          Real.sin (γ.turningAngle r₁ - γ.turningAngle t₁)) from mul_pos h1 h2,
      sq_nonneg (Real.sin (γ.turningAngle r₁ - γ.turningAngle t₁))]
  have hs₁_eq : s₁ = t₁ + k * γ.period := by rw [hk₁, hr₁_eq_t₁]
  let r₂ := t₂ + k * γ.period
  have hs₂_Ioo : s₂ ∈ Set.Ioo s₁ (s₁ + γ.period) := γ.mem_Ioo_of_mem_tangentDomain hpos hs
  have hr₂_Ioo : r₂ ∈ Set.Ioo s₁ (s₁ + γ.period) := by
    have ht₂_Ioo := γ.mem_Ioo_of_mem_tangentDomain hpos ht
    refine ⟨?_, ?_⟩ <;> dsimp only [r₂] <;> rw [hs₁_eq] <;> linarith [ht₂_Ioo.1, ht₂_Ioo.2]
  have hr₂_det : Dynamics.planarDet (γ.unitTangent r₂) (P - γ.curve r₂) = 0 := by
    dsimp only [r₂]; rw [γ.periodic_unitTangent.int_mul k t₂, γ.periodic.int_mul k t₂]
    exact ht2_det
  have hr₂_dot : Dynamics.planarDot (γ.unitTangent r₂) (P - γ.curve r₂) < 0 := by
    dsimp only [r₂]; rw [γ.periodic_unitTangent.int_mul k t₂, γ.periodic.int_mul k t₂]
    exact ht2_dot
  have hs₂_eq : s₂ = r₂ := by
    rcases lt_trichotomy s₂ r₂ with hlt | heq2 | hgt
    · have hIoo : r₂ ∈ Set.Ioo s₂ (s₂ + γ.period) := ⟨hlt, by linarith [hs₂_Ioo.1, hr₂_Ioo.2]⟩
      obtain ⟨h1, h2⟩ := γ.exterior_tangent_roots_pair hpos hIoo hs2_det hr₂_det
      nlinarith [mul_pos (neg_pos.mpr hs2_dot) (neg_pos.mpr hr₂_dot),
        show (0 : ℝ) < (Dynamics.planarDot (γ.unitTangent s₂) (P - γ.curve s₂) *
            Real.sin (γ.turningAngle r₂ - γ.turningAngle s₂)) *
          (-Dynamics.planarDot (γ.unitTangent r₂) (P - γ.curve r₂) *
            Real.sin (γ.turningAngle r₂ - γ.turningAngle s₂)) from mul_pos h1 h2,
        sq_nonneg (Real.sin (γ.turningAngle r₂ - γ.turningAngle s₂))]
    · exact heq2
    · have hIoo : s₂ ∈ Set.Ioo r₂ (r₂ + γ.period) := ⟨hgt, by linarith [hr₂_Ioo.1, hs₂_Ioo.2]⟩
      obtain ⟨h1, h2⟩ := γ.exterior_tangent_roots_pair hpos hIoo hr₂_det hs2_det
      nlinarith [mul_pos (neg_pos.mpr hr₂_dot) (neg_pos.mpr hs2_dot),
        show (0 : ℝ) < (Dynamics.planarDot (γ.unitTangent r₂) (P - γ.curve r₂) *
            Real.sin (γ.turningAngle s₂ - γ.turningAngle r₂)) *
          (-Dynamics.planarDot (γ.unitTangent s₂) (P - γ.curve s₂) *
            Real.sin (γ.turningAngle s₂ - γ.turningAngle r₂)) from mul_pos h1 h2,
        sq_nonneg (Real.sin (γ.turningAngle s₂ - γ.turningAngle r₂))]
  exact ⟨k, hs₁_eq, hs₂_eq⟩

/-- **Global unique exterior tangency**: for every `t₀ : ℝ` and every exterior point `P ∉ γ.region`,
there is a unique pair `p = (t₁, t₂) ∈ γ.tangentDomain` with `t₁ ∈ [t₀, t₀ + γ.period)` and
`γ.tangentIntersect t₁ t₂ = P`. -/
theorem existsUnique_tangentIntersect_Ico {γ : ClosedConvexSmoothCurve}
    (hpos : γ.IsPositivelyOriented) (t₀ : ℝ) {P : ℝ × ℝ} (hP : P ∉ γ.region) :
    ∃! p : ℝ × ℝ, p.1 ∈ Set.Ico t₀ (t₀ + γ.period) ∧ p ∈ γ.tangentDomain ∧
      γ.tangentIntersect p.1 p.2 = P := by
  obtain ⟨t₁', t₂', hdom', hP'⟩ := γ.exists_exterior_tangency_pair hpos hP
  obtain ⟨t₁, ht₁_Ico, -, k, hk⟩ := γ.exists_mem_Ico_curve_eq t₀ t₁'
  let t₂ := t₂' - (k : ℝ) * γ.period
  have hθ_eq : γ.turningAngle t₂ - γ.turningAngle t₁ =
      γ.turningAngle t₂' - γ.turningAngle t₁' := by
    have h1 := γ.turningAngle_add_int_mul_period hpos (-k) t₂'
    have h2 := γ.turningAngle_add_int_mul_period hpos k t₁
    rw [show t₂ = t₂' + ((-k : ℤ) : ℝ) * γ.period by dsimp [t₂]; push_cast; ring,
      show t₁' = t₁ + (k : ℝ) * γ.period from hk, h1, h2]
    push_cast; ring
  have hdom : (t₁, t₂) ∈ γ.tangentDomain := by
    rw [mem_tangentDomain_iff, hθ_eq]; exact hdom'
  have hP_eq : γ.tangentIntersect t₁ t₂ = P := by
    have hrad : γ.tangentRadius₁ t₁ t₂ = γ.tangentRadius₁ t₁' t₂' := by
      simp only [tangentRadius₁_def, hθ_eq]
      rw [show t₁' = t₁ + k * γ.period from hk, γ.periodic.int_mul k t₁,
        show t₂' = t₂ + k * γ.period by dsimp [t₂]; ring,
        γ.periodic_unitTangent.int_mul k t₂, γ.periodic.int_mul k t₂]
    rw [← hP', tangentIntersect_def, tangentIntersect_def, hrad,
      show t₁' = t₁ + k * γ.period from hk, γ.periodic.int_mul k t₁,
      γ.periodic_unitTangent.int_mul k t₁]
  refine ⟨(t₁, t₂), ⟨ht₁_Ico, hdom, hP_eq⟩, ?_⟩
  rintro ⟨s₁, s₂⟩ ⟨hs₁_Ico, hs_dom, hs_P⟩
  obtain ⟨m, hm1, hm2⟩ := γ.tangentIntersect_pair_unique hpos hdom hs_dom (hs_P.trans hP_eq.symm)
  have hm0 : m = 0 := by
    have h1 : (-1 : ℤ) < m := Int.cast_lt.mp (by
      simpa using (show (-1 : ℝ) < m by nlinarith [γ.period_pos, ht₁_Ico.2, hs₁_Ico.1, hm1]))
    have h2 : m < (1 : ℤ) := Int.cast_lt.mp (by
      simpa using (show (m : ℝ) < 1 by nlinarith [γ.period_pos, ht₁_Ico.1, hs₁_Ico.2, hm1]))
    omega
  rw [hm0, Int.cast_zero, zero_mul, add_zero] at hm1 hm2
  exact Prod.ext hm1 hm2

/-- Global surjectivity of `tangentIntersect` from `γ.tangentDomain` onto `(γ.region)ᶜ`. -/
theorem surjOn_tangentIntersect (γ : ClosedConvexSmoothCurve) (hpos : γ.IsPositivelyOriented) :
    Set.SurjOn (fun p : ℝ × ℝ ↦ γ.tangentIntersect p.1 p.2) γ.tangentDomain (γ.region)ᶜ :=
  fun P hP ↦ by
    obtain ⟨t₁, t₂, hdom, hP_eq⟩ := γ.exists_exterior_tangency_pair hpos hP
    exact ⟨(t₁, t₂), hdom, hP_eq⟩

/-- At `P = γ.tangentIntersect t₁ t₂`, a nonzero direction `v` lies on a tangent line to `γ`
if and only if `v` is parallel to `γ.unitTangent t₁` or `γ.unitTangent t₂`. -/
theorem isTangentToCurve_exterior_iff {γ : ClosedConvexSmoothCurve}
    (hpos : γ.IsPositivelyOriented) {t₁ t₂ : ℝ} (ht : (t₁, t₂) ∈ γ.tangentDomain) (v : ℝ × ℝ) :
    IsTangentToCurve γ.curve Set.univ (γ.tangentIntersect t₁ t₂) v ↔
      v ≠ 0 ∧ (Dynamics.planarDet (γ.unitTangent t₁) v = 0 ∨
        Dynamics.planarDet (γ.unitTangent t₂) v = 0) := by
  let P := γ.tangentIntersect t₁ t₂
  have hP : P ∉ γ.region := γ.tangentIntersect_notMem_region hpos ht
  have hsin := (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2).ne'
  constructor
  · rintro ⟨hv, t, _, _, _, ⟨c, hc⟩, hdet⟩
    refine ⟨hv, ?_⟩
    have hdet_u : Dynamics.planarDet (γ.unitTangent t) v = 0 := by
      rw [γ.deriv_eq_planarNorm_smul_unitTangent t, planarDet_smul_left, mul_eq_zero] at hdet
      exact hdet.resolve_left (Dynamics.planarNorm_pos_of_ne_zero (γ.regular t)).ne'
    have hPt : P - γ.curve t = (-c) • v := by rw [hc]; ext <;> simp <;> ring
    have hφt : Dynamics.planarDet (γ.unitTangent t) (P - γ.curve t) = 0 := by
      rw [hPt, planarDet_smul_right, hdet_u, mul_zero]
    have hψt : Dynamics.planarDot (γ.unitTangent t) (P - γ.curve t) ≠ 0 := fun hψ0 ↦ by
      have hdecomp := unitTangent_decomp hφt
      rw [hψ0, zero_smul, sub_eq_zero] at hdecomp
      exact hP (hdecomp ▸ γ.mem_region t)
    have ht1_det : Dynamics.planarDet (γ.unitTangent t₁) (P - γ.curve t₁) = 0 := by
      rw [show P - γ.curve t₁ = γ.tangentRadius₁ t₁ t₂ • γ.unitTangent t₁ by
          simp [P, tangentIntersect_def], planarDet_smul_right, Dynamics.planarDet_self, mul_zero]
    have ht1_dot : 0 < Dynamics.planarDot (γ.unitTangent t₁) (P - γ.curve t₁) := by
      rw [show P - γ.curve t₁ = γ.tangentRadius₁ t₁ t₂ • γ.unitTangent t₁ by
          simp [P, tangentIntersect_def], planarDot_smul_right, Dynamics.planarDot_self,
        γ.planarNormSq_unitTangent, mul_one]
      exact γ.tangentRadius₁_pos hpos ht
    have ht2_det : Dynamics.planarDet (γ.unitTangent t₂) (P - γ.curve t₂) = 0 := by
      rw [show P - γ.curve t₂ = -γ.tangentRadius₂ t₁ t₂ • γ.unitTangent t₂ by
          dsimp [P]; rw [γ.tangentIntersect_eq_sub hsin, neg_smul, sub_sub_cancel_left],
        planarDet_smul_right, Dynamics.planarDet_self, mul_zero]
    have ht2_dot : Dynamics.planarDot (γ.unitTangent t₂) (P - γ.curve t₂) < 0 := by
      rw [show P - γ.curve t₂ = -γ.tangentRadius₂ t₁ t₂ • γ.unitTangent t₂ by
          dsimp [P]; rw [γ.tangentIntersect_eq_sub hsin, neg_smul, sub_sub_cancel_left],
        planarDot_smul_right, Dynamics.planarDot_self, γ.planarNormSq_unitTangent,
        mul_one, neg_lt_zero]
      exact γ.tangentRadius₂_pos hpos ht
    obtain ⟨r, hr_Ico, _, k, hk⟩ := γ.exists_mem_Ico_curve_eq t₁ t
    have hφr : Dynamics.planarDet (γ.unitTangent r) (P - γ.curve r) = 0 := by
      rw [hk, γ.periodic_unitTangent.int_mul k r, γ.periodic.int_mul k r] at hφt; exact hφt
    have hψr : Dynamics.planarDot (γ.unitTangent r) (P - γ.curve r) ≠ 0 := by
      rw [hk, γ.periodic_unitTangent.int_mul k r, γ.periodic.int_mul k r] at hψt; exact hψt
    have hu_r : γ.unitTangent r = γ.unitTangent t := by
      rw [hk]; exact (γ.periodic_unitTangent.int_mul k r).symm
    rcases lt_or_gt_of_ne hψr with hψr_neg | hψr_pos
    · right
      have hr_ne_t1 : r ≠ t₁ := fun h ↦ by rw [h] at hψr_neg; linarith
      have hr_Ioo : r ∈ Set.Ioo t₁ (t₁ + γ.period) :=
        ⟨lt_of_le_of_ne hr_Ico.1 hr_ne_t1.symm, hr_Ico.2⟩
      have ht2_Ioo : t₂ ∈ Set.Ioo t₁ (t₁ + γ.period) := γ.mem_Ioo_of_mem_tangentDomain hpos ht
      have hr_eq : r = t₂ := by
        rcases lt_trichotomy r t₂ with hlt | heq | hgt
        · have hIoo : t₂ ∈ Set.Ioo r (r + γ.period) := ⟨hlt, by linarith [hr_Ioo.1, ht2_Ioo.2]⟩
          obtain ⟨h1, h2⟩ := γ.exterior_tangent_roots_pair hpos hIoo hφr ht2_det
          nlinarith [mul_pos (neg_pos.mpr hψr_neg) (neg_pos.mpr ht2_dot),
            show (0 : ℝ) < (Dynamics.planarDot (γ.unitTangent r) (P - γ.curve r) *
                Real.sin (γ.turningAngle t₂ - γ.turningAngle r)) *
              (-Dynamics.planarDot (γ.unitTangent t₂) (P - γ.curve t₂) *
                Real.sin (γ.turningAngle t₂ - γ.turningAngle r)) from mul_pos h1 h2,
            sq_nonneg (Real.sin (γ.turningAngle t₂ - γ.turningAngle r))]
        · exact heq
        · have hIoo : r ∈ Set.Ioo t₂ (t₂ + γ.period) := ⟨hgt, by linarith [ht2_Ioo.1, hr_Ioo.2]⟩
          obtain ⟨h1, h2⟩ := γ.exterior_tangent_roots_pair hpos hIoo ht2_det hφr
          nlinarith [mul_pos (neg_pos.mpr ht2_dot) (neg_pos.mpr hψr_neg),
            show (0 : ℝ) < (Dynamics.planarDot (γ.unitTangent t₂) (P - γ.curve t₂) *
                Real.sin (γ.turningAngle r - γ.turningAngle t₂)) *
              (-Dynamics.planarDot (γ.unitTangent r) (P - γ.curve r) *
                Real.sin (γ.turningAngle r - γ.turningAngle t₂)) from mul_pos h1 h2,
            sq_nonneg (Real.sin (γ.turningAngle r - γ.turningAngle t₂))]
      rw [← hr_eq, hu_r]; exact hdet_u
    · left
      have hr_eq : r = t₁ := by
        by_contra hne
        obtain ⟨h1, h2⟩ := γ.exterior_tangent_roots_pair hpos
          ⟨lt_of_le_of_ne hr_Ico.1 (Ne.symm hne), hr_Ico.2⟩ ht1_det hφr
        nlinarith [mul_neg_of_pos_of_neg ht1_dot (neg_lt_zero.mpr hψr_pos),
          show (0 : ℝ) < (Dynamics.planarDot (γ.unitTangent t₁) (P - γ.curve t₁) *
              Real.sin (γ.turningAngle r - γ.turningAngle t₁)) *
            (-Dynamics.planarDot (γ.unitTangent r) (P - γ.curve r) *
              Real.sin (γ.turningAngle r - γ.turningAngle t₁)) from mul_pos h1 h2,
          sq_nonneg (Real.sin (γ.turningAngle r - γ.turningAngle t₁))]
      rw [← hr_eq, hu_r]; exact hdet_u
  · rintro ⟨hv, h1 | h2⟩
    · have htan := (γ.tangentIntersect_tangent_eqs ht).2.2.1
      have hdecomp := unitTangent_decomp h1
      have hc0 : Dynamics.planarDot (γ.unitTangent t₁) v ≠ 0 := fun h0 ↦
        hv (by rw [hdecomp, h0, zero_smul])
      rcases htan with ⟨_, t, ht_univ, hdiff, hreg, ⟨d, hd⟩, hdet⟩
      refine ⟨hv, t, ht_univ, hdiff, hreg, ⟨d / Dynamics.planarDot (γ.unitTangent t₁) v, ?_⟩, ?_⟩
      · have hmul : (d / Dynamics.planarDot (γ.unitTangent t₁) v) • v = d • γ.unitTangent t₁ := by
          nth_rw 2 [hdecomp]; rw [smul_smul, div_mul_cancel₀ _ hc0]
        rw [hd, hmul]
      · conv_lhs => rw [hdecomp]
        rw [planarDet_smul_right, hdet, mul_zero]
    · have htan := (γ.tangentIntersect_tangent_eqs ht).2.2.2
      have hdecomp := unitTangent_decomp h2
      have hc0 : Dynamics.planarDot (γ.unitTangent t₂) v ≠ 0 := fun h0 ↦
        hv (by rw [hdecomp, h0, zero_smul])
      rcases htan with ⟨_, t, ht_univ, hdiff, hreg, ⟨d, hd⟩, hdet⟩
      refine ⟨hv, t, ht_univ, hdiff, hreg, ⟨d / Dynamics.planarDot (γ.unitTangent t₂) v, ?_⟩, ?_⟩
      · have hmul : (d / Dynamics.planarDot (γ.unitTangent t₂) v) • v = d • γ.unitTangent t₂ := by
          nth_rw 2 [hdecomp]; rw [smul_smul, div_mul_cancel₀ _ hc0]
        rw [hd, hmul]
      · conv_lhs => rw [hdecomp]
        rw [planarDet_smul_right, hdet, mul_zero]

end ClosedConvexSmoothCurve

/-! #### Local ODE smoothness and uniqueness -/

/-- Uniqueness on an open interval `Set.Ioo a b` for `C¹` solutions of `y' = v (x, y)` where `v`
is `C^∞` on an open set `W ⊆ ℝ × ℝ`. -/
theorem ode_solution_unique_of_contDiffOn {W : Set (ℝ × ℝ)} (hW : IsOpen W)
    {v : ℝ × ℝ → ℝ} (hv : ContDiffOn ℝ ∞ v W) {a b x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ioo a b)
    {f₁ f₂ : ℝ → ℝ}
    (hf₁ : ∀ x ∈ Set.Ioo a b, (x, f₁ x) ∈ W ∧ HasDerivAt f₁ (v (x, f₁ x)) x)
    (hf₂ : ∀ x ∈ Set.Ioo a b, (x, f₂ x) ∈ W ∧ HasDerivAt f₂ (v (x, f₂ x)) x)
    (heq : f₁ x₀ = f₂ x₀) :
    Set.EqOn f₁ f₂ (Set.Ioo a b) := by
  let E : Set ℝ := {x ∈ Set.Ioo a b | f₁ x = f₂ x}
  have hE_closed : IsClosed (Subtype.val ⁻¹' E : Set (Set.Ioo a b)) := by
    have heq_sub : (Subtype.val ⁻¹' E : Set (Set.Ioo a b)) =
        {x : Set.Ioo a b | f₁ x.1 = f₂ x.1} := by
      ext x; exact ⟨fun h ↦ h.2, fun h ↦ ⟨x.2, h⟩⟩
    rw [heq_sub]
    exact isClosed_eq
      (continuousOn_iff_continuous_domRestrict.mp fun x hx ↦
        (hf₁ x hx).2.continuousAt.continuousWithinAt)
      (continuousOn_iff_continuous_domRestrict.mp fun x hx ↦
        (hf₂ x hx).2.continuousAt.continuousWithinAt)
  have hE_open : IsOpen (Subtype.val ⁻¹' E : Set (Set.Ioo a b)) := by
    rw [isOpen_iff_mem_nhds]
    rintro ⟨t, ht⟩ htE
    have hft : f₁ t = f₂ t := htE.2
    obtain ⟨K, U, hU_nhds, hv_lip⟩ :=
      ((hv.contDiffAt (hW.mem_nhds (hf₁ t ht).1)).of_le (by simp)).exists_lipschitzOnWith
    rw [nhds_prod_eq] at hU_nhds
    obtain ⟨P, hP, Q, hQ, hPQ⟩ := Filter.mem_prod_iff.mp hU_nhds
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp
      (Filter.inter_mem (Filter.inter_mem (isOpen_Ioo.mem_nhds ht) hP)
        (Filter.inter_mem ((hf₁ t ht).2.continuousAt.preimage_mem_nhds hQ)
          ((hf₂ t ht).2.continuousAt.preimage_mem_nhds (hft ▸ hQ))))
    have hball_eq : Metric.ball t δ = Set.Ioo (t - δ) (t + δ) := Real.ball_eq_Ioo t δ
    have hlip : ∀ s ∈ Set.Ioo (t - δ) (t + δ), LipschitzOnWith K (fun y ↦ v (s, y)) Q :=
      fun s hs y hy z hz ↦ by
        have hsP : s ∈ P := (hδ_sub (by rwa [hball_eq])).1.2
        have h1 := hv_lip (hPQ (Set.mk_mem_prod hsP hy)) (hPQ (Set.mk_mem_prod hsP hz))
        simpa only [Prod.edist_eq, edist_self,
          max_eq_right (by positivity : (0 : ENNReal) ≤ edist y z)] using h1
    have hEq_Ioo : Set.EqOn f₁ f₂ (Set.Ioo (t - δ) (t + δ)) := ODE_solution_unique_of_mem_Ioo
      hlip ⟨by linarith, by linarith⟩
      (fun s hs ↦ ⟨(hf₁ s (hδ_sub (by rwa [hball_eq])).1.1).2,
        (hδ_sub (by rwa [hball_eq])).2.1⟩)
      (fun s hs ↦ ⟨(hf₂ s (hδ_sub (by rwa [hball_eq])).1.1).2,
        (hδ_sub (by rwa [hball_eq])).2.2⟩) hft
    exact Filter.mem_of_superset
      ((isOpen_Ioo.preimage continuous_subtype_val).mem_nhds ⟨by linarith, by linarith⟩)
      fun ⟨s, hs⟩ hs_ioo ↦ ⟨hs, hEq_Ioo hs_ioo⟩
  have : ConnectedSpace (Set.Ioo a b) :=
    isConnected_iff_connectedSpace.mp ⟨⟨x₀, hx₀⟩, isPreconnected_Ioo⟩
  have hE_univ := IsClopen.eq_univ ⟨hE_closed, hE_open⟩ ⟨⟨x₀, hx₀⟩, hx₀, heq⟩
  intro x hx
  have hmem : (⟨x, hx⟩ : Set.Ioo a b) ∈ (Subtype.val ⁻¹' E : Set (Set.Ioo a b)) :=
    hE_univ ▸ Set.mem_univ _
  exact hmem.2

/-- **Local billiard ODE smoothness and uniqueness**: for any `C^∞` direction field
`h : ℝ × ℝ → ℝ × ℝ` on an open set `W ⊆ ℝ × ℝ` with `(h p).2 ≠ 0` everywhere on `W`:
1. Every `C¹` graph `y = f(x)` on `(a, b)` satisfying `(x, f x) ∈ W` and
   `HasDerivAt f (-(h (x, f x)).1 / (h (x, f x)).2) x` is `C^∞` smooth on `(a, b)`.
2. Any two such solutions agreeing at `x₀ ∈ (a, b)` coincide on all of `(a, b)`. -/
theorem local_billiard_ode_smooth_and_unique {W : Set (ℝ × ℝ)} (hW : IsOpen W)
    {h : ℝ × ℝ → ℝ × ℝ} (hh : ContDiffOn ℝ ∞ h W) (hh₂ : ∀ p ∈ W, (h p).2 ≠ 0)
    {a b : ℝ} {f₁ f₂ : ℝ → ℝ}
    (hf₁ : ∀ x ∈ Set.Ioo a b,
      (x, f₁ x) ∈ W ∧ HasDerivAt f₁ (-(h (x, f₁ x)).1 / (h (x, f₁ x)).2) x)
    (hf₂ : ∀ x ∈ Set.Ioo a b,
      (x, f₂ x) ∈ W ∧ HasDerivAt f₂ (-(h (x, f₂ x)).1 / (h (x, f₂ x)).2) x) :
    ContDiffOn ℝ ∞ f₁ (Set.Ioo a b) ∧ ContDiffOn ℝ ∞ f₂ (Set.Ioo a b) ∧
      (∀ x₀ ∈ Set.Ioo a b, f₁ x₀ = f₂ x₀ → Set.EqOn f₁ f₂ (Set.Ioo a b)) := by
  let v : ℝ × ℝ → ℝ := fun p ↦ -(h p).1 / (h p).2
  have hv : ContDiffOn ℝ ∞ v W :=
    ((contDiff_fst.comp_contDiffOn hh).neg).div (contDiff_snd.comp_contDiffOn hh) hh₂
  have hV : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ ((1 : ℝ), v p)) W :=
    (contDiffOn_const (c := (1 : ℝ))).prodMk (hv.of_le (by simp))
  have hsmooth : ∀ f : ℝ → ℝ,
      (∀ x ∈ Set.Ioo a b, (x, f x) ∈ W ∧ HasDerivAt f (v (x, f x)) x) →
      ContDiffOn ℝ ∞ f (Set.Ioo a b) := fun f hf ↦ by
    have hg_cd : ContDiffOn ℝ (↑(⊤ + 1 : ℕ∞)) (fun x ↦ (x, f x)) (Set.Ioo a b) :=
      TauCeti.contDiffOn_succ_of_hasDerivWithinAt_comp (n := (⊤ : ℕ∞)) (uniqueDiffOn_Ioo a b) hV
        (fun x hx ↦ (hf x hx).1) fun x hx ↦
          (hasDerivAt_prodMk (hasDerivAt_id' x) (hf x hx).2).hasDerivWithinAt
    exact contDiff_snd.comp_contDiffOn (by simpa using hg_cd)
  exact ⟨hsmooth f₁ hf₁, hsmooth f₂ hf₂, fun x₀ hx₀ heq ↦
    ode_solution_unique_of_contDiffOn hW hv hx₀ hf₁ hf₂ heq⟩

end TangentIntersectionAndODE

end Papers.arxiv_2608_07603
