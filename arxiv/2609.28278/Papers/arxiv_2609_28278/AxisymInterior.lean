module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Wu, "The Naito--Okuda--Ouyang Biconcave
   Red Blood Cell Profile as a Finite-Energy Unbranched Weak Immersion with Point-Force
   Residues", arXiv:2609.28278, https://arxiv.org/abs/2609.28278. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_28278.PlaneDivergence
public import Papers.arxiv_2609_28278.ProfileAsymptotics

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Axisymmetric Geometry and Exact Punctured Interior Solution

Formalization of Sections 2.2 and 2.3 (`\label{sec:axisym}`, `\label{sec:interior}`) of Hao Wu,
*The Naito--Okuda--Ouyang Biconcave Red Blood Cell Profile as a Finite-Energy Unbranched Weak
Immersion with Point-Force Residues* (`JCP_rev10b-3-2-2.tex`,
`arXiv:2609.28278`).

## Main declarations

- **Axisymmetric immersion (`\eqref{eq:param}`--`\eqref{eq:qODE}`)**: `axisymImmersion`,
  `axisymMeridionalCurvature`, `axisymParallelCurvature`, `immersionMetric_axisymImmersion`,
  `immersionMetric_inv_axisymImmersion`, `areaDensity_axisymImmersion`,
  `unitNormal_axisymImmersion`, `shapeMatrix_axisymImmersion`, `axisym_twoMeanCurvature_eq_q`,
  `axisym_gaussCurvature_eq_q`, `axisym_secondFundNormSq_eq_q`,
  `axisym_immersionLaplaceBeltrami_radial`, `axisym_immersionLaplaceBeltrami_radial_q`,
  `axisym_eulerLagrangeCH_eq_qODE`.
- **Exact NOO punctured interior (`\eqref{eq:principalexact}`--`\eqref{eq:punctured}`) and `C²`
  axis umbilicity obstruction**: `noo_shapeMatrix_axisym`, `noo_principalCurvatures`,
  `noo_twoMeanCurvature`, `noo_gaussCurvature`, `noo_principalCurvatures_sub`,
  `noo_laplaceBeltrami_twoMeanCurvature`, `noo_nonlinFactor`, `noo_nonlinExact`,
  `noo_eulerLagrangeCH_axisym_eq_zero`,
  `tendsto_axisym_principalCurvatures_sub_zero_of_contDiffAt`,
  `noo_not_contDiffAt_two_height`, `noo_not_contDiffAt_two_cartesianHeight`.

## Source correspondence

- Section 2.2 (`\label{sec:axisym}`, lines 165–214): `\eqref{eq:param}`, `\eqref{eq:metric}`,
  `\eqref{eq:curvaturesaxis}`, `\eqref{eq:lapradial}`, `\eqref{eq:qgeometry}`, `\eqref{eq:qODE}`.
- Section 2.3 (`\label{sec:interior}`, lines 215–264): `\eqref{eq:principalexact}`--
  `\eqref{eq:punctured}` and `C²` axis umbilicity obstruction (line 238).
-/

public section

namespace Papers.arxiv_2609_28278

open Filter MeasureTheory Set
open scoped Matrix Topology

/-! ### Axisymmetric immersion definition and basic derivatives -/

/-- Axisymmetric surface of revolution parametrization
`X(ρ, φ) = (ρ cos φ, ρ sin φ, z(ρ))` (`\eqref{eq:param}`, line 168). -/
noncomputable def axisymImmersion (z : ℝ → ℝ) (u : Plane2) : Space3 :=
  space3Vec (u 0 * Real.cos (u 1)) (u 0 * Real.sin (u 1)) (z (u 0))

/-- Defining equation for `axisymImmersion`. -/
theorem axisymImmersion_def (z : ℝ → ℝ) (u : Plane2) :
    axisymImmersion z u =
      space3Vec (u 0 * Real.cos (u 1)) (u 0 * Real.sin (u 1)) (z (u 0)) := by
  rfl

@[simp]
theorem axisymImmersion_apply_zero (z : ℝ → ℝ) (u : Plane2) :
    axisymImmersion z u 0 = u 0 * Real.cos (u 1) := by
  rw [axisymImmersion_def, space3Vec_apply_zero]

@[simp]
theorem axisymImmersion_apply_one (z : ℝ → ℝ) (u : Plane2) :
    axisymImmersion z u 1 = u 0 * Real.sin (u 1) := by
  rw [axisymImmersion_def, space3Vec_apply_one]

@[simp]
theorem axisymImmersion_apply_two (z : ℝ → ℝ) (u : Plane2) :
    axisymImmersion z u 2 = z (u 0) := by
  rw [axisymImmersion_def, space3Vec_apply_two]

/-- Meridional principal curvature `c₁ = cos ψ * ψ'` (`\eqref{eq:curvaturesaxis}`). -/
noncomputable def axisymMeridionalCurvature (ψ : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  Real.cos (ψ ρ) * deriv ψ ρ

/-- Defining equation for `axisymMeridionalCurvature`. -/
theorem axisymMeridionalCurvature_def (ψ : ℝ → ℝ) (ρ : ℝ) :
    axisymMeridionalCurvature ψ ρ = Real.cos (ψ ρ) * deriv ψ ρ := by
  rfl

/-- Parallel principal curvature `c₂ = sin ψ / ρ` (`\eqref{eq:curvaturesaxis}`). -/
noncomputable def axisymParallelCurvature (ψ : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  Real.sin (ψ ρ) / ρ

/-- Defining equation for `axisymParallelCurvature`. -/
theorem axisymParallelCurvature_def (ψ : ℝ → ℝ) (ρ : ℝ) :
    axisymParallelCurvature ψ ρ = Real.sin (ψ ρ) / ρ := by
  rfl

private noncomputable def axisymProj (c : Fin 2) : Plane2 →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) c).comp
    (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap

private lemma axisymProj_apply (c : Fin 2) (u : Plane2) : axisymProj c u = u c := by rfl

private lemma space3_inner_eq_axis (u v : Space3) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [RCLike.inner_apply, mul_comm]

private lemma hasFDerivAt_space3Vec {a b c : Plane2 → ℝ} {a' b' c' : Plane2 →L[ℝ] ℝ}
    {u : Plane2} (ha : HasFDerivAt a a' u) (hb : HasFDerivAt b b' u)
    (hc : HasFDerivAt c c' u) :
    HasFDerivAt (fun y ↦ space3Vec (a y) (b y) (c y))
      ((a'.smulRight (space3Vec 1 0 0) + b'.smulRight (space3Vec 0 1 0)) +
        c'.smulRight (space3Vec 0 0 1)) u := by
  have hfun : (fun y ↦ space3Vec (a y) (b y) (c y)) =
      ((fun y ↦ a y • space3Vec 1 0 0) + fun y ↦ b y • space3Vec 0 1 0) +
        fun y ↦ c y • space3Vec 0 0 1 := by
    ext y i; fin_cases i <;> simp
  rw [hfun]
  exact ((ha.smul_const (space3Vec 1 0 0)).add (hb.smul_const (space3Vec 0 1 0))).add
    (hc.smul_const (space3Vec 0 0 1))

private lemma fderiv_space3Vec_basis {a b c : Plane2 → ℝ} {a' b' c' : Plane2 →L[ℝ] ℝ}
    {u : Plane2} (ha : HasFDerivAt a a' u) (hb : HasFDerivAt b b' u)
    (hc : HasFDerivAt c c' u) (k : Fin 2) :
    fderiv ℝ (fun y ↦ space3Vec (a y) (b y) (c y)) u (planeBasisVec k) =
      space3Vec (a' (planeBasisVec k)) (b' (planeBasisVec k)) (c' (planeBasisVec k)) := by
  rw [(hasFDerivAt_space3Vec ha hb hc).fderiv]
  ext idx
  fin_cases idx <;> simp

private lemma hasFDerivAt_axisymImmersion {z : ℝ → ℝ} {z' : ℝ} {u : Plane2}
    (hz : HasDerivAt z z' (u 0)) :
    HasFDerivAt (axisymImmersion z)
      ((axisymProj 0).smulRight (space3Vec (Real.cos (u 1)) (Real.sin (u 1)) z') +
        (axisymProj 1).smulRight
          (space3Vec (-u 0 * Real.sin (u 1)) (u 0 * Real.cos (u 1)) 0)) u := by
  have hcoord : ∀ c : Fin 2, HasFDerivAt (fun v : Plane2 ↦ v c) (axisymProj c) u := fun c ↦
    (axisymProj c).hasFDerivAt
  have h0 : HasFDerivAt (fun v : Plane2 ↦ v 0 * Real.cos (v 1))
      (Real.cos (u 1) • axisymProj 0 + (-u 0 * Real.sin (u 1)) • axisymProj 1) u := by
    have ha := hcoord 0
    have hb := (Real.hasDerivAt_cos (u 1)).comp_hasFDerivAt u (hcoord 1)
    exact (ha.mul hb).congr_fderiv (by ext v; simp [axisymProj_apply]; ring)
  have h1 : HasFDerivAt (fun v : Plane2 ↦ v 0 * Real.sin (v 1))
      (Real.sin (u 1) • axisymProj 0 + (u 0 * Real.cos (u 1)) • axisymProj 1) u := by
    have ha := hcoord 0
    have hb := (Real.hasDerivAt_sin (u 1)).comp_hasFDerivAt u (hcoord 1)
    exact (ha.mul hb).congr_fderiv (by ext v; simp [axisymProj_apply]; ring)
  have h2 : HasFDerivAt (fun v : Plane2 ↦ z (v 0)) (z' • axisymProj 0) u :=
    hz.comp_hasFDerivAt u (hcoord 0)
  have hfun : axisymImmersion z =
      fun v ↦ space3Vec (v 0 * Real.cos (v 1)) (v 0 * Real.sin (v 1)) (z (v 0)) :=
    funext (axisymImmersion_def z)
  rw [hfun]
  exact (hasFDerivAt_space3Vec h0 h1 h2).congr_fderiv (by
    ext v i; fin_cases i <;> simp [axisymProj_apply] <;> ring)

private lemma axisymImmersion_partial_zero {z : ℝ → ℝ} {z' : ℝ} {u : Plane2}
    (hz : HasDerivAt z z' (u 0)) :
    fderiv ℝ (axisymImmersion z) u (planeBasisVec 0) =
      space3Vec (Real.cos (u 1)) (Real.sin (u 1)) z' := by
  have happ := congrArg (fun L : Plane2 →L[ℝ] Space3 ↦ L (planeBasisVec 0))
    (hasFDerivAt_axisymImmersion hz).fderiv
  simpa [axisymProj_apply] using happ

private lemma axisymImmersion_partial_one {z : ℝ → ℝ} {z' : ℝ} {u : Plane2}
    (hz : HasDerivAt z z' (u 0)) :
    fderiv ℝ (axisymImmersion z) u (planeBasisVec 1) =
      space3Vec (-u 0 * Real.sin (u 1)) (u 0 * Real.cos (u 1)) 0 := by
  have happ := congrArg (fun L : Plane2 →L[ℝ] Space3 ↦ L (planeBasisVec 1))
    (hasFDerivAt_axisymImmersion hz).fderiv
  simpa [axisymProj_apply] using happ

/-! ### Metric, area element, unit normal, and curvatures -/

/-- Induced first fundamental form `g = diag(1 + z'(ρ)², ρ²)` of `axisymImmersion z`
(`\eqref{eq:metric}`). -/
theorem immersionMetric_axisymImmersion {z : ℝ → ℝ} {z' : ℝ} {u : Plane2}
    (hz : HasDerivAt z z' (u 0)) :
    immersionMetric (axisymImmersion z) u = Matrix.diagonal ![1 + z' ^ 2, u 0 ^ 2] := by
  have hfin : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
  ext i j
  rw [immersionMetric_apply]
  rcases hfin i with rfl | rfl <;> rcases hfin j with rfl | rfl
  · rw [axisymImmersion_partial_zero hz, space3_inner_eq_axis]
    simp only [space3Vec_apply_zero, space3Vec_apply_one, space3Vec_apply_two,
      Matrix.diagonal_apply_eq, Matrix.cons_val_zero]
    linear_combination Real.sin_sq_add_cos_sq (u 1)
  · rw [axisymImmersion_partial_zero hz, axisymImmersion_partial_one hz, space3_inner_eq_axis]
    simp only [space3Vec_apply_zero, space3Vec_apply_one, space3Vec_apply_two,
      Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1)]
    ring
  · rw [axisymImmersion_partial_one hz, axisymImmersion_partial_zero hz, space3_inner_eq_axis]
    simp only [space3Vec_apply_zero, space3Vec_apply_one, space3Vec_apply_two,
      Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0)]
    ring
  · rw [axisymImmersion_partial_one hz, space3_inner_eq_axis]
    simp only [space3Vec_apply_zero, space3Vec_apply_one, space3Vec_apply_two,
      Matrix.diagonal_apply_eq, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linear_combination u 0 ^ 2 * Real.sin_sq_add_cos_sq (u 1)

/-- Inverse metric `g⁻¹ = diag(cos² ψ(ρ), ρ⁻²)` of `axisymImmersion z` when
`z'(ρ) = tan ψ(ρ)`, `ρ ≠ 0`, and `cos ψ(ρ) ≠ 0`. -/
theorem immersionMetric_inv_axisymImmersion {z ψ : ℝ → ℝ} {u : Plane2}
    (hu₀ : u 0 ≠ 0) (hz : HasDerivAt z (Real.tan (ψ (u 0))) (u 0))
    (hcos : Real.cos (ψ (u 0)) ≠ 0) :
    (immersionMetric (axisymImmersion z) u)⁻¹ =
      Matrix.diagonal ![Real.cos (ψ (u 0)) ^ 2, (u 0 ^ 2)⁻¹] := by
  have hfin : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
  rw [immersionMetric_axisymImmersion hz]
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  rcases hfin i with rfl | rfl <;> rcases hfin j with rfl | rfl <;>
    simp only [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
      Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0), Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
  · rw [Real.tan_eq_sin_div_cos]
    have h1 := Real.sin_sq_add_cos_sq (ψ (u 0))
    field_simp [hcos]
    linarith
  · exact mul_inv_cancel₀ (pow_ne_zero 2 hu₀)

/-- Induced area density `dA = (ρ / cos ψ) dρ dφ` when `z'(ρ) = tan ψ(ρ)`, `ρ > 0`, and
`cos ψ(ρ) > 0` (`\eqref{eq:metric}`). -/
theorem areaDensity_axisymImmersion {z ψ : ℝ → ℝ} {u : Plane2}
    (hu₀ : 0 < u 0) (hz : HasDerivAt z (Real.tan (ψ (u 0))) (u 0))
    (hcos : 0 < Real.cos (ψ (u 0))) :
    areaDensity (axisymImmersion z) u = u 0 / Real.cos (ψ (u 0)) := by
  rw [areaDensity_eq_sqrt_det, immersionMetric_axisymImmersion hz, Matrix.det_diagonal,
    Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hsec : 1 + Real.tan (ψ (u 0)) ^ 2 = (Real.cos (ψ (u 0)))⁻¹ ^ 2 := by
    rw [Real.tan_eq_sin_div_cos]
    have h1 := Real.sin_sq_add_cos_sq (ψ (u 0))
    field_simp [hcos.ne']
    linarith
  rw [hsec, show (Real.cos (ψ (u 0)))⁻¹ ^ 2 * u 0 ^ 2 = (u 0 / Real.cos (ψ (u 0))) ^ 2 by ring,
    Real.sqrt_sq (div_nonneg hu₀.le hcos.le)]

/-- Oriented unit normal `n = (-sin ψ cos φ, -sin ψ sin φ, cos ψ)` for `axisymImmersion z`
(line 177). -/
theorem unitNormal_axisymImmersion {z ψ : ℝ → ℝ} {u : Plane2}
    (hu₀ : 0 < u 0) (hz : HasDerivAt z (Real.tan (ψ (u 0))) (u 0))
    (hcos : 0 < Real.cos (ψ (u 0))) :
    unitNormal (axisymImmersion z) u =
      space3Vec (-Real.sin (ψ (u 0)) * Real.cos (u 1))
        (-Real.sin (ψ (u 0)) * Real.sin (u 1)) (Real.cos (ψ (u 0))) := by
  rw [unitNormal_def, areaDensity_axisymImmersion hu₀ hz hcos,
    axisymImmersion_partial_zero hz, axisymImmersion_partial_one hz]
  have h1 : Real.sin (u 1) ^ 2 + Real.cos (u 1) ^ 2 = 1 := Real.sin_sq_add_cos_sq (u 1)
  ext i
  rcases (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i with rfl | rfl | rfl <;>
    simp only [space3Cross_apply_zero, space3Cross_apply_one, space3Cross_apply_two,
      space3Vec_apply_zero, space3Vec_apply_one, space3Vec_apply_two,
      PiLp.smul_apply, smul_eq_mul, Real.tan_eq_sin_div_cos] <;>
    field_simp [hu₀.ne', hcos.ne']
  · ring
  · ring
  · rw [show Real.sin (u 1) ^ 2 = 1 - Real.cos (u 1) ^ 2 by linarith [h1]]
    ring

/-- Second fundamental form and Weingarten shape operator of `axisymImmersion z`
in `(ρ, φ)` coordinates (`\eqref{eq:curvaturesaxis}`): `g⁻¹ h = diag(cos ψ * ψ', sin ψ / ρ)`. -/
theorem shapeMatrix_axisymImmersion {z ψ : ℝ → ℝ} {ψ' : ℝ} {u : Plane2}
    (hu₀ : 0 < u 0) (hz2 : ContDiffAt ℝ 2 z (u 0))
    (hz_ev : ∀ᶠ t in 𝓝 (u 0), HasDerivAt z (Real.tan (ψ t)) t)
    (hψ : HasDerivAt ψ ψ' (u 0)) (hcos : 0 < Real.cos (ψ (u 0))) :
    shapeMatrix (axisymImmersion z) u =
      Matrix.diagonal ![Real.cos (ψ (u 0)) * ψ', Real.sin (ψ (u 0)) / u 0] := by
  have hz := hz_ev.self_of_nhds
  have htan_deriv : HasDerivAt (fun t ↦ Real.tan (ψ t)) (ψ' / Real.cos (ψ (u 0)) ^ 2) (u 0) :=
    ((Real.hasDerivAt_tan hcos.ne').comp (u 0) hψ).congr_deriv (by
      rw [one_div, mul_comm, div_eq_mul_inv])
  have hz'_ev : deriv z =ᶠ[𝓝 (u 0)] fun t ↦ Real.tan (ψ t) :=
    hz_ev.mono fun _ ht ↦ ht.deriv
  have hz'' : HasDerivAt (deriv z) (ψ' / Real.cos (ψ (u 0)) ^ 2) (u 0) :=
    htan_deriv.congr_of_eventuallyEq hz'_ev
  have hX_ev : ∀ᶠ y in 𝓝 u, ContDiffAt ℝ 1 z (y 0) := by
    have hcont : ContinuousAt (fun y : Plane2 ↦ y 0) u := (axisymProj 0).continuous.continuousAt
    exact hcont.eventually ((hz2.of_le (by norm_num)).eventually (by norm_num))
  have h_p0 : (fun y ↦ fderiv ℝ (axisymImmersion z) y (planeBasisVec 0)) =ᶠ[𝓝 u]
      fun y ↦ space3Vec (Real.cos (y 1)) (Real.sin (y 1)) (deriv z (y 0)) := by
    filter_upwards [hX_ev] with y hy
    exact axisymImmersion_partial_zero (hy.differentiableAt one_ne_zero).hasDerivAt
  have h_p1 : (fun y ↦ fderiv ℝ (axisymImmersion z) y (planeBasisVec 1)) =ᶠ[𝓝 u]
      fun y ↦ space3Vec (-y 0 * Real.sin (y 1)) (y 0 * Real.cos (y 1)) 0 := by
    filter_upwards [hX_ev] with y hy
    exact axisymImmersion_partial_one (hy.differentiableAt one_ne_zero).hasDerivAt
  have hcoord : ∀ c : Fin 2, HasFDerivAt (fun v : Plane2 ↦ v c) (axisymProj c) u := fun c ↦
    (axisymProj c).hasFDerivAt
  have ha0 := (Real.hasDerivAt_cos (u 1)).comp_hasFDerivAt u (hcoord 1)
  have hb0 := (Real.hasDerivAt_sin (u 1)).comp_hasFDerivAt u (hcoord 1)
  have hc0 := hz''.comp_hasFDerivAt u (hcoord 0)
  dsimp only [Function.comp_def] at ha0 hb0 hc0
  have ha1 : HasFDerivAt (fun y : Plane2 ↦ -y 0 * Real.sin (y 1))
      ((-Real.sin (u 1)) • axisymProj 0 + (-u 0 * Real.cos (u 1)) • axisymProj 1) u := by
    have hneg : HasFDerivAt (fun y : Plane2 ↦ -y 0) (-axisymProj 0) u := (hcoord 0).neg
    have hs := (Real.hasDerivAt_sin (u 1)).comp_hasFDerivAt u (hcoord 1)
    exact (hneg.mul hs).congr_fderiv (by ext v; simp [axisymProj_apply]; ring)
  have hb1 : HasFDerivAt (fun y : Plane2 ↦ y 0 * Real.cos (y 1))
      (Real.cos (u 1) • axisymProj 0 + (-u 0 * Real.sin (u 1)) • axisymProj 1) u := by
    have hc := (Real.hasDerivAt_cos (u 1)).comp_hasFDerivAt u (hcoord 1)
    exact ((hcoord 0).mul hc).congr_fderiv (by ext v; simp [axisymProj_apply]; ring)
  have hc1 : HasFDerivAt (fun _ : Plane2 ↦ (0 : ℝ)) 0 u := hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) u
  have hfin : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
  have h2nd : secondFundMatrix (axisymImmersion z) u =
      Matrix.diagonal ![ψ' / Real.cos (ψ (u 0)), u 0 * Real.sin (ψ (u 0))] := by
    ext i j
    rw [secondFundMatrix_apply, unitNormal_axisymImmersion hu₀ hz hcos]
    rcases hfin i with rfl | rfl <;> rcases hfin j with rfl | rfl
    · rw [h_p0.fderiv_eq, fderiv_space3Vec_basis ha0 hb0 hc0 0]
      simp [axisymProj_apply, space3_inner_eq_axis]
      field_simp [hcos.ne']
    · rw [h_p1.fderiv_eq, fderiv_space3Vec_basis ha1 hb1 hc1 0]
      simp [axisymProj_apply, space3_inner_eq_axis]
      ring
    · rw [h_p0.fderiv_eq, fderiv_space3Vec_basis ha0 hb0 hc0 1]
      simp [axisymProj_apply, space3_inner_eq_axis]
      ring
    · rw [h_p1.fderiv_eq, fderiv_space3Vec_basis ha1 hb1 hc1 1]
      simp [axisymProj_apply, space3_inner_eq_axis]
      linear_combination u 0 * Real.sin (ψ (u 0)) * Real.sin_sq_add_cos_sq (u 1)
  have hg_inv := immersionMetric_inv_axisymImmersion hu₀.ne' hz hcos.ne'
  rw [shapeMatrix_def, hg_inv, h2nd, Matrix.diagonal_mul_diagonal]
  ext i j
  rcases hfin i with rfl | rfl <;> rcases hfin j with rfl | rfl <;> simp
  · field_simp [hcos.ne']
  · field_simp [hu₀.ne']

private lemma shapeMatrix_axisymImmersion_eq_q {z ψ q : ℝ → ℝ} {u : Plane2}
    (hu₀ : 0 < u 0) (hz2 : ContDiffAt ℝ 2 z (u 0))
    (hz_ev : ∀ᶠ t in 𝓝 (u 0), HasDerivAt z (Real.tan (ψ t)) t)
    (hψ : DifferentiableAt ℝ ψ (u 0)) (hcos : 0 < Real.cos (ψ (u 0)))
    (hq_eq : q =ᶠ[𝓝 (u 0)] fun t ↦ Real.sin (ψ t)) :
    shapeMatrix (axisymImmersion z) u = Matrix.diagonal ![deriv q (u 0), q (u 0) / u 0] := by
  have hshape := shapeMatrix_axisymImmersion hu₀ hz2 hz_ev hψ.hasDerivAt hcos
  have hq_deriv : HasDerivAt q (Real.cos (ψ (u 0)) * deriv ψ (u 0)) (u 0) := by
    have hsin_d := (Real.hasDerivAt_sin (ψ (u 0))).comp (u 0) hψ.hasDerivAt
    dsimp only [Function.comp_def] at hsin_d
    exact hsin_d.congr_of_eventuallyEq hq_eq
  rw [hshape, hq_deriv.deriv, hq_eq.self_of_nhds]

/-- Twice mean curvature `2H = q' + q / ρ` for `q = sin ∘ ψ` (`\eqref{eq:qgeometry}`). -/
theorem axisym_twoMeanCurvature_eq_q {z ψ q : ℝ → ℝ} {u : Plane2}
    (hu₀ : 0 < u 0) (hz2 : ContDiffAt ℝ 2 z (u 0))
    (hz_ev : ∀ᶠ t in 𝓝 (u 0), HasDerivAt z (Real.tan (ψ t)) t)
    (hψ : DifferentiableAt ℝ ψ (u 0)) (hcos : 0 < Real.cos (ψ (u 0)))
    (hq_eq : q =ᶠ[𝓝 (u 0)] fun t ↦ Real.sin (ψ t)) :
    twoMeanCurvature (axisymImmersion z) u = deriv q (u 0) + q (u 0) / u 0 := by
  rw [twoMeanCurvature_def, shapeMatrix_axisymImmersion_eq_q hu₀ hz2 hz_ev hψ hcos hq_eq,
    Matrix.trace_diagonal, Fin.sum_univ_two]
  simp

/-- Gaussian curvature `K = q q' / ρ` for `q = sin ∘ ψ` (`\eqref{eq:qgeometry}`). -/
theorem axisym_gaussCurvature_eq_q {z ψ q : ℝ → ℝ} {u : Plane2}
    (hu₀ : 0 < u 0) (hz2 : ContDiffAt ℝ 2 z (u 0))
    (hz_ev : ∀ᶠ t in 𝓝 (u 0), HasDerivAt z (Real.tan (ψ t)) t)
    (hψ : DifferentiableAt ℝ ψ (u 0)) (hcos : 0 < Real.cos (ψ (u 0)))
    (hq_eq : q =ᶠ[𝓝 (u 0)] fun t ↦ Real.sin (ψ t)) :
    gaussCurvature (axisymImmersion z) u = q (u 0) * deriv q (u 0) / u 0 := by
  rw [gaussCurvature_def, shapeMatrix_axisymImmersion_eq_q hu₀ hz2 hz_ev hψ hcos hq_eq,
    Matrix.det_diagonal, Fin.prod_univ_two]
  simp [mul_div_assoc', mul_comm]

/-- Squared norm of the second fundamental form `|A|² = (q')² + (q / ρ)²` for `q = sin ∘ ψ`. -/
theorem axisym_secondFundNormSq_eq_q {z ψ q : ℝ → ℝ} {u : Plane2}
    (hu₀ : 0 < u 0) (hz2 : ContDiffAt ℝ 2 z (u 0))
    (hz_ev : ∀ᶠ t in 𝓝 (u 0), HasDerivAt z (Real.tan (ψ t)) t)
    (hψ : DifferentiableAt ℝ ψ (u 0)) (hcos : 0 < Real.cos (ψ (u 0)))
    (hq_eq : q =ᶠ[𝓝 (u 0)] fun t ↦ Real.sin (ψ t)) :
    secondFundNormSq (axisymImmersion z) u = deriv q (u 0) ^ 2 + (q (u 0) / u 0) ^ 2 := by
  rw [secondFundNormSq_def, shapeMatrix_axisymImmersion_eq_q hu₀ hz2 hz_ev hψ hcos hq_eq,
    Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Fin.sum_univ_two]
  simp [sq]

private lemma fderiv_radial_apply_basis (f : ℝ → ℝ) {u : Plane2}
    (hf : DifferentiableAt ℝ f (u 0)) :
    fderiv ℝ (fun y : Plane2 ↦ f (y 0)) u (planeBasisVec 0) = deriv f (u 0) ∧
      fderiv ℝ (fun y : Plane2 ↦ f (y 0)) u (planeBasisVec 1) = 0 := by
  have hd : HasFDerivAt (fun y : Plane2 ↦ f (y 0)) (deriv f (u 0) • axisymProj 0) u :=
    hf.hasDerivAt.comp_hasFDerivAt u (axisymProj 0).hasFDerivAt
  rw [hd.fderiv]
  simp [axisymProj_apply]

/-- Radial Laplace--Beltrami identity `\eqref{eq:lapradial}`:
`Δ_g (f ∘ proj₀) = (cos ψ / ρ) (ρ cos ψ f')'`. -/
theorem axisym_immersionLaplaceBeltrami_radial {z ψ f : ℝ → ℝ} {u : Plane2}
    (hu₀ : 0 < u 0) (hz_ev : ∀ᶠ t in 𝓝 (u 0), HasDerivAt z (Real.tan (ψ t)) t)
    (hψ_cont : ContinuousAt ψ (u 0)) (hcos : 0 < Real.cos (ψ (u 0)))
    (hf_ev : ∀ᶠ t in 𝓝 (u 0), DifferentiableAt ℝ f t) :
    immersionLaplaceBeltrami (axisymImmersion z) (fun y ↦ f (y 0)) u =
      (Real.cos (ψ (u 0)) / u 0) * deriv (fun ρ ↦ ρ * Real.cos (ψ ρ) * deriv f ρ) (u 0) := by
  have hcont0 : ContinuousAt (fun y : Plane2 ↦ y 0) u := (axisymProj 0).continuous.continuousAt
  have hy_pos : ∀ᶠ y in 𝓝 u, 0 < y 0 := hcont0.eventually (Ioi_mem_nhds hu₀)
  have hy_z : ∀ᶠ y in 𝓝 u, HasDerivAt z (Real.tan (ψ (y 0))) (y 0) := hcont0.eventually hz_ev
  have hy_cos : ∀ᶠ y in 𝓝 u, 0 < Real.cos (ψ (y 0)) :=
    hcont0.eventually
      ((Real.continuous_cos.continuousAt.comp hψ_cont).eventually (Ioi_mem_nhds hcos))
  have hy_f : ∀ᶠ y in 𝓝 u, DifferentiableAt ℝ f (y 0) := hcont0.eventually hf_ev
  have hflux0 : (fun y : Plane2 ↦ areaDensity (axisymImmersion z) y *
      ∑ j : Fin 2, (immersionMetric (axisymImmersion z) y)⁻¹ 0 j *
        fderiv ℝ (fun w ↦ f (w 0)) y (planeBasisVec j)) =ᶠ[𝓝 u]
      fun y ↦ y 0 * Real.cos (ψ (y 0)) * deriv f (y 0) := by
    filter_upwards [hy_pos, hy_z, hy_cos, hy_f] with y hy0 hyz hycos hyf
    have hρ := areaDensity_axisymImmersion hy0 hyz hycos
    have hg := immersionMetric_inv_axisymImmersion hy0.ne' hyz hycos.ne'
    obtain ⟨hf0, hf1⟩ := fderiv_radial_apply_basis f hyf
    rw [hρ, hg, Fin.sum_univ_two]
    simp only [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
      Matrix.cons_val_zero, zero_mul, add_zero, hf0]
    field_simp [hycos.ne']
  have hflux1 : (fun y : Plane2 ↦ areaDensity (axisymImmersion z) y *
      ∑ j : Fin 2, (immersionMetric (axisymImmersion z) y)⁻¹ 1 j *
        fderiv ℝ (fun w ↦ f (w 0)) y (planeBasisVec j)) =ᶠ[𝓝 u] fun _ ↦ 0 := by
    filter_upwards [hy_pos, hy_z, hy_cos, hy_f] with y hy0 hyz hycos hyf
    have hg := immersionMetric_inv_axisymImmersion hy0.ne' hyz hycos.ne'
    obtain ⟨_, hf1⟩ := fderiv_radial_apply_basis f hyf
    rw [hg, Fin.sum_univ_two]
    simp [hf1]
  have hd0 : fderiv ℝ (fun y : Plane2 ↦ y 0 * Real.cos (ψ (y 0)) * deriv f (y 0)) u
      (planeBasisVec 0) = deriv (fun ρ ↦ ρ * Real.cos (ψ ρ) * deriv f ρ) (u 0) := by
    by_cases hdiff : DifferentiableAt ℝ (fun ρ ↦ ρ * Real.cos (ψ ρ) * deriv f ρ) (u 0)
    · exact (fderiv_radial_apply_basis (fun ρ ↦ ρ * Real.cos (ψ ρ) * deriv f ρ) hdiff).1
    · have hnd_plane : ¬ DifferentiableAt ℝ
          (fun y : Plane2 ↦ (fun ρ ↦ ρ * Real.cos (ψ ρ) * deriv f ρ) (y 0)) u := by
        intro hd
        let line : ℝ → Plane2 := fun t ↦ u + (t - u 0) • planeBasisVec 0
        have hline_diff : DifferentiableAt ℝ line (u 0) :=
          (differentiableAt_const u).add
            ((differentiableAt_id.sub_const (u 0)).smul_const (planeBasisVec 0))
        have hline0 : line (u 0) = u := by simp [line]
        rw [← hline0] at hd
        have hcomp : DifferentiableAt ℝ
            (fun t : ℝ ↦ (fun y : Plane2 ↦ y 0 * Real.cos (ψ (y 0)) * deriv f (y 0)) (line t))
            (u 0) :=
          hd.comp (u 0) hline_diff
        apply hdiff
        refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
        simp [line, planeBasisVec_apply]
      rw [fderiv_zero_of_not_differentiableAt hnd_plane, deriv_zero_of_not_differentiableAt hdiff]
      simp
  rw [immersionLaplaceBeltrami_def, Fin.sum_univ_two, hflux0.fderiv_eq, hflux1.fderiv_eq, hd0,
    areaDensity_axisymImmersion hu₀ hz_ev.self_of_nhds hcos]
  simp [inv_div]

/-- Radial Laplace--Beltrami in `q = sin ∘ ψ` coordinates (`\eqref{eq:qgeometry}`):
`Δ_g f = (1 - q²) f'' + ((1 - q²) / ρ - q q') f'`. -/
theorem axisym_immersionLaplaceBeltrami_radial_q {z ψ q f : ℝ → ℝ} {f'' : ℝ} {u : Plane2}
    (hu₀ : 0 < u 0) (hz_ev : ∀ᶠ t in 𝓝 (u 0), HasDerivAt z (Real.tan (ψ t)) t)
    (hψ : DifferentiableAt ℝ ψ (u 0)) (hcos : 0 < Real.cos (ψ (u 0)))
    (hq_eq : q =ᶠ[𝓝 (u 0)] fun t ↦ Real.sin (ψ t))
    (hf_ev : ∀ᶠ t in 𝓝 (u 0), DifferentiableAt ℝ f t)
    (hf'' : HasDerivAt (deriv f) f'' (u 0)) :
    immersionLaplaceBeltrami (axisymImmersion z) (fun y ↦ f (y 0)) u =
      (1 - q (u 0) ^ 2) * f'' +
        ((1 - q (u 0) ^ 2) / u 0 - q (u 0) * deriv q (u 0)) * deriv f (u 0) := by
  rw [axisym_immersionLaplaceBeltrami_radial hu₀ hz_ev hψ.continuousAt hcos hf_ev]
  have hcos_d : HasDerivAt (fun ρ ↦ Real.cos (ψ ρ)) (-Real.sin (ψ (u 0)) * deriv ψ (u 0)) (u 0) :=
    (Real.hasDerivAt_cos (ψ (u 0))).comp (u 0) hψ.hasDerivAt
  have hprod : HasDerivAt (fun ρ ↦ ρ * Real.cos (ψ ρ) * deriv f ρ)
      ((1 * Real.cos (ψ (u 0)) + u 0 * (-Real.sin (ψ (u 0)) * deriv ψ (u 0))) * deriv f (u 0) +
        u 0 * Real.cos (ψ (u 0)) * f'') (u 0) :=
    ((hasDerivAt_id (u 0)).mul hcos_d).mul hf''
  have hq_d : HasDerivAt q (Real.cos (ψ (u 0)) * deriv ψ (u 0)) (u 0) := by
    have hsin_d : HasDerivAt (fun t ↦ Real.sin (ψ t)) (Real.cos (ψ (u 0)) * deriv ψ (u 0))
        (u 0) :=
      (Real.hasDerivAt_sin (ψ (u 0))).comp (u 0) hψ.hasDerivAt
    exact hsin_d.congr_of_eventuallyEq hq_eq
  rw [hprod.deriv, hq_d.deriv, hq_eq.self_of_nhds]
  have hsc : Real.cos (ψ (u 0)) ^ 2 = 1 - Real.sin (ψ (u 0)) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (ψ (u 0))]
  field_simp [hu₀.ne']
  rw [← hsc]
  ring

/-- Third-order Canham--Helfrich axisymmetric shape equation in `q = sin ∘ ψ`
(`\eqref{eq:qODE}`). -/
theorem axisym_eulerLagrangeCH_eq_qODE {c₀ : ℝ} {z ψ q : ℝ → ℝ} {q''' : ℝ} {u : Plane2}
    (hu₀ : 0 < u 0)
    (hz2_ev : ∀ᶠ t in 𝓝 (u 0), ContDiffAt ℝ 2 z t)
    (hz_ev : ∀ᶠ t in 𝓝 (u 0), HasDerivAt z (Real.tan (ψ t)) t)
    (hψ_ev : ∀ᶠ t in 𝓝 (u 0), DifferentiableAt ℝ ψ t)
    (hcos : 0 < Real.cos (ψ (u 0)))
    (hq_eq : q =ᶠ[𝓝 (u 0)] fun t ↦ Real.sin (ψ t))
    (hq2_ev : ∀ᶠ t in 𝓝 (u 0), DifferentiableAt ℝ (deriv q) t)
    (hq''' : HasDerivAt (deriv (deriv q)) q''' (u 0)) :
    eulerLagrangeCH c₀ (axisymImmersion z) u =
      (1 - q (u 0) ^ 2) *
        (q''' + deriv (deriv q) (u 0) / u 0 - 2 * deriv q (u 0) / u 0 ^ 2 +
          2 * q (u 0) / u 0 ^ 3) +
      ((1 - q (u 0) ^ 2) / u 0 - q (u 0) * deriv q (u 0)) *
        (deriv (deriv q) (u 0) + deriv q (u 0) / u 0 - q (u 0) / u 0 ^ 2) +
      (deriv q (u 0) + q (u 0) / u 0 - c₀) *
        ((deriv q (u 0) + q (u 0) / u 0) ^ 2 / 2 - 2 * q (u 0) * deriv q (u 0) / u 0 +
          c₀ / 2 * (deriv q (u 0) + q (u 0) / u 0)) := by
  let twoH_rad : ℝ → ℝ := fun ρ ↦ deriv q ρ + q ρ / ρ
  let twoH_rad' : ℝ → ℝ := fun ρ ↦ deriv (deriv q) ρ + (deriv q ρ / ρ - q ρ / ρ ^ 2)
  have hcont0 : ContinuousAt (fun y : Plane2 ↦ y 0) u := (axisymProj 0).continuous.continuousAt
  have hψ := hψ_ev.self_of_nhds
  have hcos_ev : ∀ᶠ t in 𝓝 (u 0), 0 < Real.cos (ψ t) :=
    (Real.continuous_cos.continuousAt.comp hψ.continuousAt).eventually (Ioi_mem_nhds hcos)
  have ht_pos : ∀ᶠ t in 𝓝 (u 0), 0 < t := Ioi_mem_nhds hu₀
  have hq_diff_ev : ∀ᶠ t in 𝓝 (u 0), DifferentiableAt ℝ q t := by
    filter_upwards [hψ_ev, hq_eq.eventuallyEq_nhds] with t hψt hqt
    have hsin_d : HasDerivAt (fun s ↦ Real.sin (ψ s)) (Real.cos (ψ t) * deriv ψ t) t :=
      (Real.hasDerivAt_sin (ψ t)).comp t hψt.hasDerivAt
    exact (hsin_d.congr_of_eventuallyEq hqt).differentiableAt
  have hz_ev_nhds : ∀ᶠ t in 𝓝 (u 0), ∀ᶠ s in 𝓝 t, HasDerivAt z (Real.tan (ψ s)) s :=
    Eventually.eventually_nhds hz_ev
  have htwoH_ev : twoMeanCurvature (axisymImmersion z) =ᶠ[𝓝 u] fun y ↦ twoH_rad (y 0) := by
    filter_upwards [hcont0.eventually ht_pos, hcont0.eventually hz2_ev,
      hcont0.eventually hz_ev_nhds, hcont0.eventually hψ_ev,
      hcont0.eventually hcos_ev, hcont0.eventually hq_eq.eventuallyEq_nhds] with y
      hy0 hyz2 hyz hyψ hycos hyq
    exact axisym_twoMeanCurvature_eq_q hy0 hyz2 hyz hyψ hycos hyq
  have hlap_congr :
      immersionLaplaceBeltrami (axisymImmersion z) (twoMeanCurvature (axisymImmersion z)) u =
        immersionLaplaceBeltrami (axisymImmersion z) (fun y ↦ twoH_rad (y 0)) u := by
    have hfd_ev : ∀ᶠ y in 𝓝 u,
        fderiv ℝ (twoMeanCurvature (axisymImmersion z)) y =
          fderiv ℝ (fun w ↦ twoH_rad (w 0)) y :=
      htwoH_ev.eventuallyEq_nhds.mono fun _ hy ↦ hy.fderiv_eq
    have hflux_ev : ∀ i : Fin 2,
        (fun y ↦ areaDensity (axisymImmersion z) y *
          ∑ j : Fin 2, (immersionMetric (axisymImmersion z) y)⁻¹ i j *
            fderiv ℝ (twoMeanCurvature (axisymImmersion z)) y (planeBasisVec j)) =ᶠ[𝓝 u]
          fun y ↦ areaDensity (axisymImmersion z) y *
            ∑ j : Fin 2, (immersionMetric (axisymImmersion z) y)⁻¹ i j *
              fderiv ℝ (fun w ↦ twoH_rad (w 0)) y (planeBasisVec j) := by
      intro i
      filter_upwards [hfd_ev] with y hy
      simp [hy]
    rw [immersionLaplaceBeltrami_def, immersionLaplaceBeltrami_def]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact congrArg (fun L : Plane2 →L[ℝ] ℝ ↦ L (planeBasisVec i)) (hflux_ev i).fderiv_eq
  have htwoH_hasDeriv_ev : ∀ᶠ t in 𝓝 (u 0), HasDerivAt twoH_rad (twoH_rad' t) t := by
    filter_upwards [ht_pos, hq_diff_ev, hq2_ev] with t ht0 hqt hq2t
    have hdiv : HasDerivAt (fun ρ ↦ q ρ / ρ) (deriv q t / t - q t / t ^ 2) t :=
      (hqt.hasDerivAt.fun_div (hasDerivAt_id' t) ht0.ne').congr_deriv (by
        field_simp [ht0.ne'])
    exact hq2t.hasDerivAt.add hdiv
  have hf_ev : ∀ᶠ t in 𝓝 (u 0), DifferentiableAt ℝ twoH_rad t :=
    htwoH_hasDeriv_ev.mono fun _ ht ↦ ht.differentiableAt
  have hderiv_twoH_ev : deriv twoH_rad =ᶠ[𝓝 (u 0)] twoH_rad' :=
    htwoH_hasDeriv_ev.mono fun _ ht ↦ ht.deriv
  have hq2 := hq2_ev.self_of_nhds
  have hq1 := hq_diff_ev.self_of_nhds
  have h_twoH_deriv2 : HasDerivAt (deriv twoH_rad)
      (q''' + deriv (deriv q) (u 0) / u 0 - 2 * deriv q (u 0) / u 0 ^ 2 +
        2 * q (u 0) / u 0 ^ 3) (u 0) := by
    have hd1 : HasDerivAt (fun ρ ↦ deriv q ρ / ρ)
        (deriv (deriv q) (u 0) / u 0 - deriv q (u 0) / u 0 ^ 2) (u 0) :=
      (hq2.hasDerivAt.fun_div (hasDerivAt_id' (u 0)) hu₀.ne').congr_deriv (by
        field_simp [hu₀.ne'])
    have hd2 : HasDerivAt (fun ρ ↦ q ρ / ρ ^ 2)
        (deriv q (u 0) / u 0 ^ 2 - 2 * q (u 0) / u 0 ^ 3) (u 0) := by
      have hsq : HasDerivAt (fun ρ : ℝ ↦ ρ ^ 2) (2 * u 0) (u 0) := by
        simpa using (hasDerivAt_id' (u 0)).fun_pow 2
      exact (hq1.hasDerivAt.fun_div hsq (pow_ne_zero 2 hu₀.ne')).congr_deriv (by
        field_simp [hu₀.ne'])
    have hsum : HasDerivAt twoH_rad'
        (q''' + deriv (deriv q) (u 0) / u 0 - 2 * deriv q (u 0) / u 0 ^ 2 +
          2 * q (u 0) / u 0 ^ 3) (u 0) :=
      (hq'''.add (hd1.sub hd2)).congr_deriv (by ring)
    exact hsum.congr_of_eventuallyEq hderiv_twoH_ev
  have hlap_eq := axisym_immersionLaplaceBeltrami_radial_q hu₀ hz_ev hψ hcos hq_eq hf_ev
    h_twoH_deriv2
  have h2H := axisym_twoMeanCurvature_eq_q hu₀ hz2_ev.self_of_nhds hz_ev hψ hcos hq_eq
  have hK := axisym_gaussCurvature_eq_q hu₀ hz2_ev.self_of_nhds hz_ev hψ hcos hq_eq
  have hderiv_val : deriv twoH_rad (u 0) = twoH_rad' (u 0) := hderiv_twoH_ev.self_of_nhds
  rw [eulerLagrangeCH_def, meanCurvature_def, hlap_congr, hlap_eq, h2H, hK, hderiv_val]
  dsimp only [twoH_rad']
  ring

/-! ### Exact punctured interior calculation for the NOO profile (`\label{sec:interior}`) -/

/-- Meridional inclination angle `ψ(ρ) = arcsin(q(ρ))` of the NOO profile. -/
noncomputable def nooPsi (c₀ ρB ρ : ℝ) : ℝ :=
  Real.arcsin (nooQ c₀ ρB ρ)

/-- Defining equation for `nooPsi`. -/
theorem nooPsi_def (c₀ ρB ρ : ℝ) : nooPsi c₀ ρB ρ = Real.arcsin (nooQ c₀ ρB ρ) := by
  rfl

@[simp]
theorem sin_nooPsi {c₀ ρB ρ : ℝ} (hq : |nooQ c₀ ρB ρ| ≤ 1) :
    Real.sin (nooPsi c₀ ρB ρ) = nooQ c₀ ρB ρ := by
  rw [nooPsi_def]
  exact Real.sin_arcsin (abs_le.mp hq).1 (abs_le.mp hq).2

@[simp]
theorem cos_nooPsi {c₀ ρB ρ : ℝ} :
    Real.cos (nooPsi c₀ ρB ρ) = nooCosPsi c₀ ρB ρ := by
  rw [nooPsi_def, Real.cos_arcsin, nooCosPsi_def]

@[simp]
theorem tan_nooPsi {c₀ ρB ρ : ℝ} (hq : |nooQ c₀ ρB ρ| ≤ 1) :
    Real.tan (nooPsi c₀ ρB ρ) = nooZPrime c₀ ρB ρ := by
  rw [Real.tan_eq_sin_div_cos, sin_nooPsi hq, cos_nooPsi, nooZPrime_eq_div_nooCosPsi]

private lemma hasDerivAt_nooPsi {c₀ ρB ρ : ℝ} (hρB : 0 < ρB) (hρ : 0 < ρ)
    (hq : |nooQ c₀ ρB ρ| < 1) :
    HasDerivAt (nooPsi c₀ ρB) ((c₀ * (nooLog ρB ρ + 1)) / nooCosPsi c₀ ρB ρ) ρ := by
  have hne_neg : nooQ c₀ ρB ρ ≠ -1 := fun h ↦ by linarith [abs_lt.mp hq]
  have hne_pos : nooQ c₀ ρB ρ ≠ 1 := fun h ↦ by linarith [abs_lt.mp hq]
  have hcomp := (Real.hasDerivAt_arcsin hne_neg hne_pos).comp ρ (hasDerivAt_nooQ c₀ hρB hρ)
  have hfun : nooPsi c₀ ρB = Real.arcsin ∘ nooQ c₀ ρB := funext (nooPsi_def c₀ ρB)
  rw [hfun]
  convert hcomp using 1
  rw [nooCosPsi_def]
  ring

private lemma contDiffAt_two_nooHeight {c₀ ρB z₀ R ρ : ℝ} (hρB : 0 < ρB)
    (hq : ∀ t ∈ Ioo 0 R, |nooQ c₀ ρB t| < 1) (hρ : ρ ∈ Ioo 0 R) :
    ContDiffAt ℝ 2 (nooHeight c₀ ρB z₀) ρ := by
  rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by norm_num,
    contDiffAt_succ_iff_hasFDerivAt]
  let f' : ℝ → ℝ →L[ℝ] ℝ := fun t ↦
    ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (nooZPrime c₀ ρB t)
  refine ⟨f', ⟨Ioo 0 R, isOpen_Ioo.mem_nhds hρ, fun t ht ↦ ?_⟩, ?_⟩
  · refine (hasDerivAt_nooHeight (z₀ := z₀) hρB hq ht).hasFDerivAt.congr_fderiv ?_
    ext
    simp [f']
  · have hzp : ContDiffAt ℝ 1 (nooZPrime c₀ ρB) ρ :=
      ((contDiffOn_nooZPrime hρB hq 2).contDiffAt (isOpen_Ioo.mem_nhds hρ)).of_le (by norm_num)
    exact ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ
      (ContinuousLinearMap.id ℝ ℝ)).contDiff.contDiffAt.comp ρ hzp)

private lemma noo_nhds_hypotheses {c₀ ρB z₀ R ρ : ℝ} (hρB : 0 < ρB)
    (hq : ∀ t ∈ Ioo 0 R, |nooQ c₀ ρB t| < 1) (hρ : ρ ∈ Ioo 0 R) :
    (∀ᶠ t in 𝓝 ρ, ContDiffAt ℝ 2 (nooHeight c₀ ρB z₀) t) ∧
      (∀ᶠ t in 𝓝 ρ, HasDerivAt (nooHeight c₀ ρB z₀) (Real.tan (nooPsi c₀ ρB t)) t) ∧
      (∀ᶠ t in 𝓝 ρ, DifferentiableAt ℝ (nooPsi c₀ ρB) t) ∧
      (∀ᶠ t in 𝓝 ρ, nooQ c₀ ρB t = Real.sin (nooPsi c₀ ρB t)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · filter_upwards [isOpen_Ioo.mem_nhds hρ] with t ht
    exact contDiffAt_two_nooHeight hρB hq ht
  · filter_upwards [isOpen_Ioo.mem_nhds hρ] with t ht
    rw [tan_nooPsi (hq t ht).le]
    exact hasDerivAt_nooHeight hρB hq ht
  · filter_upwards [isOpen_Ioo.mem_nhds hρ] with t ht
    exact (hasDerivAt_nooPsi hρB ht.1 (hq t ht)).differentiableAt
  · filter_upwards [isOpen_Ioo.mem_nhds hρ] with t ht
    exact (sin_nooPsi (hq t ht).le).symm

/-- Exact shape matrix `diag(c₀(L + 1), c₀ L)` of the NOO axisymmetric immersion on `(0, R)`
(`\eqref{eq:principalexact}`). -/
theorem noo_shapeMatrix_axisym {c₀ ρB z₀ R : ℝ} (hρB : 0 < ρB)
    (hq : ∀ ρ ∈ Ioo 0 R, |nooQ c₀ ρB ρ| < 1) {u : Plane2} (hu : u 0 ∈ Ioo 0 R) :
    shapeMatrix (axisymImmersion (nooHeight c₀ ρB z₀)) u =
      Matrix.diagonal ![c₀ * (nooLog ρB (u 0) + 1), c₀ * nooLog ρB (u 0)] := by
  obtain ⟨hz2, hz_ev, _, _⟩ := noo_nhds_hypotheses (z₀ := z₀) hρB hq hu
  have hcos : 0 < Real.cos (nooPsi c₀ ρB (u 0)) := by
    rw [cos_nooPsi]
    exact nooCosPsi_pos_of_abs_lt_one (hq (u 0) hu)
  have hψ := hasDerivAt_nooPsi hρB hu.1 (hq (u 0) hu)
  rw [shapeMatrix_axisymImmersion hu.1 hz2.self_of_nhds hz_ev hψ hcos, cos_nooPsi,
    sin_nooPsi (hq (u 0) hu).le]
  have hcos_ne : nooCosPsi c₀ ρB (u 0) ≠ 0 := (nooCosPsi_pos_of_abs_lt_one (hq (u 0) hu)).ne'
  have hq_div : nooQ c₀ ρB (u 0) / u 0 = c₀ * nooLog ρB (u 0) := by
    rw [nooQ_def]
    field_simp [hu.1.ne']
  rw [mul_div_cancel₀ _ hcos_ne, hq_div]

/-- Exact meridional and parallel principal curvatures `c₁ = c₀(L + 1)`, `c₂ = c₀ L`
(`\eqref{eq:principalexact}`). -/
theorem noo_principalCurvatures {c₀ ρB R ρ : ℝ} (hρB : 0 < ρB)
    (hq : ∀ t ∈ Ioo 0 R, |nooQ c₀ ρB t| < 1) (hρ : ρ ∈ Ioo 0 R) :
    axisymMeridionalCurvature (nooPsi c₀ ρB) ρ = c₀ * (nooLog ρB ρ + 1) ∧
      axisymParallelCurvature (nooPsi c₀ ρB) ρ = c₀ * nooLog ρB ρ := by
  have hψ := hasDerivAt_nooPsi hρB hρ.1 (hq ρ hρ)
  have hcos_ne : nooCosPsi c₀ ρB ρ ≠ 0 := (nooCosPsi_pos_of_abs_lt_one (hq ρ hρ)).ne'
  constructor
  · rw [axisymMeridionalCurvature_def, cos_nooPsi, hψ.deriv, mul_div_cancel₀ _ hcos_ne]
  · rw [axisymParallelCurvature_def, sin_nooPsi (hq ρ hρ).le, nooQ_def]
    field_simp [hρ.1.ne']

/-- Constant principal-curvature difference `c₁ - c₂ = c₀` (`\eqref{eq:HKexact}`, line 236). -/
theorem noo_principalCurvatures_sub {c₀ ρB R ρ : ℝ} (hρB : 0 < ρB)
    (hq : ∀ t ∈ Ioo 0 R, |nooQ c₀ ρB t| < 1) (hρ : ρ ∈ Ioo 0 R) :
    axisymMeridionalCurvature (nooPsi c₀ ρB) ρ - axisymParallelCurvature (nooPsi c₀ ρB) ρ =
      c₀ := by
  obtain ⟨hc1, hc2⟩ := noo_principalCurvatures hρB hq hρ
  rw [hc1, hc2]
  ring

/-- Exact twice mean curvature `2H = c₀ (2 L + 1)` on `(0, R)` (`\eqref{eq:HKexact}`). -/
theorem noo_twoMeanCurvature {c₀ ρB z₀ R : ℝ} (hρB : 0 < ρB)
    (hq : ∀ ρ ∈ Ioo 0 R, |nooQ c₀ ρB ρ| < 1) {u : Plane2} (hu : u 0 ∈ Ioo 0 R) :
    twoMeanCurvature (axisymImmersion (nooHeight c₀ ρB z₀)) u =
      c₀ * (2 * nooLog ρB (u 0) + 1) := by
  rw [twoMeanCurvature_def, noo_shapeMatrix_axisym hρB hq hu, Matrix.trace_diagonal,
    Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Exact Gaussian curvature `K = c₀² L (L + 1)` on `(0, R)` (`\eqref{eq:HKexact}`). -/
theorem noo_gaussCurvature {c₀ ρB z₀ R : ℝ} (hρB : 0 < ρB)
    (hq : ∀ ρ ∈ Ioo 0 R, |nooQ c₀ ρB ρ| < 1) {u : Plane2} (hu : u 0 ∈ Ioo 0 R) :
    gaussCurvature (axisymImmersion (nooHeight c₀ ρB z₀)) u =
      c₀ ^ 2 * nooLog ρB (u 0) * (nooLog ρB (u 0) + 1) := by
  rw [gaussCurvature_def, noo_shapeMatrix_axisym hρB hq hu, Matrix.det_diagonal,
    Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Exact Laplace--Beltrami identity `Δ_g(2H) = -2 c₀ K = -2 c₀³ L (L + 1)` (`\eqref{eq:lapH}`). -/
theorem noo_laplaceBeltrami_twoMeanCurvature {c₀ ρB z₀ R : ℝ} (hρB : 0 < ρB)
    (hq : ∀ ρ ∈ Ioo 0 R, |nooQ c₀ ρB ρ| < 1) {u : Plane2} (hu : u 0 ∈ Ioo 0 R) :
    immersionLaplaceBeltrami (axisymImmersion (nooHeight c₀ ρB z₀))
        (twoMeanCurvature (axisymImmersion (nooHeight c₀ ρB z₀))) u =
      -2 * c₀ * gaussCurvature (axisymImmersion (nooHeight c₀ ρB z₀)) u := by
  obtain ⟨hz2, hz_ev, hψ_ev, hq_eq⟩ := noo_nhds_hypotheses (z₀ := z₀) hρB hq hu
  have hcos : 0 < Real.cos (nooPsi c₀ ρB (u 0)) := by
    rw [cos_nooPsi]
    exact nooCosPsi_pos_of_abs_lt_one (hq (u 0) hu)
  have hq2_ev : ∀ᶠ t in 𝓝 (u 0), DifferentiableAt ℝ (deriv (nooQ c₀ ρB)) t := by
    filter_upwards [Ioi_mem_nhds hu.1] with t ht
    exact (hasDerivAt_nooQ_deriv c₀ hρB ht).differentiableAt
  have hq''' := hasDerivAt_nooQ_second_deriv c₀ hρB hu.1
  have hqODE := axisym_eulerLagrangeCH_eq_qODE (c₀ := c₀) hu.1 hz2 hz_ev hψ_ev hcos hq_eq
    hq2_ev hq'''
  have h2H := noo_twoMeanCurvature (z₀ := z₀) hρB hq hu
  have hK := noo_gaussCurvature (z₀ := z₀) hρB hq hu
  have hq0 : nooQ c₀ ρB (u 0) = c₀ * u 0 * nooLog ρB (u 0) := nooQ_def c₀ ρB (u 0)
  have hq1 : deriv (nooQ c₀ ρB) (u 0) = c₀ * (nooLog ρB (u 0) + 1) :=
    deriv_nooQ c₀ hρB hu.1
  have hq2 : deriv (deriv (nooQ c₀ ρB)) (u 0) = c₀ / u 0 :=
    deriv_deriv_nooQ c₀ hρB hu.1
  have hnonlin :
      (twoMeanCurvature (axisymImmersion (nooHeight c₀ ρB z₀)) u - c₀) *
        (2 * meanCurvature (axisymImmersion (nooHeight c₀ ρB z₀)) u ^ 2 -
          2 * gaussCurvature (axisymImmersion (nooHeight c₀ ρB z₀)) u +
          c₀ * meanCurvature (axisymImmersion (nooHeight c₀ ρB z₀)) u) =
        2 * c₀ * gaussCurvature (axisymImmersion (nooHeight c₀ ρB z₀)) u := by
    rw [meanCurvature_def, h2H, hK]
    ring
  rw [eulerLagrangeCH_def, hnonlin] at hqODE
  have hrhs :
      (1 - nooQ c₀ ρB (u 0) ^ 2) *
          (-c₀ / u 0 ^ 2 + deriv (deriv (nooQ c₀ ρB)) (u 0) / u 0 -
            2 * deriv (nooQ c₀ ρB) (u 0) / u 0 ^ 2 + 2 * nooQ c₀ ρB (u 0) / u 0 ^ 3) +
        ((1 - nooQ c₀ ρB (u 0) ^ 2) / u 0 - nooQ c₀ ρB (u 0) * deriv (nooQ c₀ ρB) (u 0)) *
          (deriv (deriv (nooQ c₀ ρB)) (u 0) + deriv (nooQ c₀ ρB) (u 0) / u 0 -
            nooQ c₀ ρB (u 0) / u 0 ^ 2) +
        (deriv (nooQ c₀ ρB) (u 0) + nooQ c₀ ρB (u 0) / u 0 - c₀) *
          ((deriv (nooQ c₀ ρB) (u 0) + nooQ c₀ ρB (u 0) / u 0) ^ 2 / 2 -
            2 * nooQ c₀ ρB (u 0) * deriv (nooQ c₀ ρB) (u 0) / u 0 +
            c₀ / 2 * (deriv (nooQ c₀ ρB) (u 0) + nooQ c₀ ρB (u 0) / u 0)) = 0 := by
    rw [hq0, hq1, hq2]
    field_simp [hu.1.ne']
    ring
  linarith [hqODE, hrhs]

/-- Nonlinear factor `2H² - 2K + c₀ H = c₀² (L + 1)` (`\eqref{eq:nonlinfactor}`). -/
theorem noo_nonlinFactor {c₀ ρB z₀ R : ℝ} (hρB : 0 < ρB)
    (hq : ∀ ρ ∈ Ioo 0 R, |nooQ c₀ ρB ρ| < 1) {u : Plane2} (hu : u 0 ∈ Ioo 0 R) :
    2 * meanCurvature (axisymImmersion (nooHeight c₀ ρB z₀)) u ^ 2 -
        2 * gaussCurvature (axisymImmersion (nooHeight c₀ ρB z₀)) u +
        c₀ * meanCurvature (axisymImmersion (nooHeight c₀ ρB z₀)) u =
      c₀ ^ 2 * (nooLog ρB (u 0) + 1) := by
  rw [meanCurvature_def, noo_twoMeanCurvature hρB hq hu, noo_gaussCurvature hρB hq hu]
  ring

/-- Exact nonlinear term `(2H - c₀)(2H² - 2K + c₀ H) = 2 c₀ K` (`\eqref{eq:nonlinexact}`). -/
theorem noo_nonlinExact {c₀ ρB z₀ R : ℝ} (hρB : 0 < ρB)
    (hq : ∀ ρ ∈ Ioo 0 R, |nooQ c₀ ρB ρ| < 1) {u : Plane2} (hu : u 0 ∈ Ioo 0 R) :
    (twoMeanCurvature (axisymImmersion (nooHeight c₀ ρB z₀)) u - c₀) *
        (2 * meanCurvature (axisymImmersion (nooHeight c₀ ρB z₀)) u ^ 2 -
          2 * gaussCurvature (axisymImmersion (nooHeight c₀ ρB z₀)) u +
          c₀ * meanCurvature (axisymImmersion (nooHeight c₀ ρB z₀)) u) =
      2 * c₀ * gaussCurvature (axisymImmersion (nooHeight c₀ ρB z₀)) u := by
  rw [noo_nonlinFactor hρB hq hu, noo_twoMeanCurvature hρB hq hu, noo_gaussCurvature hρB hq hu]
  ring

/-- Classical punctured Euler--Lagrange equation `E_CH = 0` (`\eqref{eq:punctured}`) for the
NOO axisymmetric immersion on `(0, R)`. -/
theorem noo_eulerLagrangeCH_axisym_eq_zero {c₀ ρB z₀ R : ℝ} (hρB : 0 < ρB)
    (hq : ∀ ρ ∈ Ioo 0 R, |nooQ c₀ ρB ρ| < 1) {u : Plane2} (hu : u 0 ∈ Ioo 0 R) :
    eulerLagrangeCH c₀ (axisymImmersion (nooHeight c₀ ρB z₀)) u = 0 := by
  rw [eulerLagrangeCH_def, noo_laplaceBeltrami_twoMeanCurvature hρB hq hu,
    noo_nonlinExact hρB hq hu]
  ring

/-! ### Smooth `C²` axis umbilicity obstruction (line 238) -/

private lemma eventually_nhds_of_eventually_nhdsGT {P : ℝ → Prop}
    (h : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), P ρ) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ᶠ t in 𝓝 ρ, P t := by
  have h1 : ∀ᶠ ρ in 𝓝 (0 : ℝ), ∀ᶠ t in 𝓝 ρ, t ∈ Ioi (0 : ℝ) → P t :=
    (eventually_nhdsWithin_iff.mp h).eventually_nhds
  rw [eventually_nhdsWithin_iff]
  filter_upwards [h1] with ρ hρ hρ0
  filter_upwards [hρ, isOpen_Ioi.mem_nhds hρ0] with t ht ht0
  exact ht ht0

private lemma contDiffAt_two_deriv_continuousAt {g : ℝ → ℝ} (hg2 : ContDiffAt ℝ 2 g 0) :
    ContDiffAt ℝ 1 (deriv g) 0 ∧ ContinuousAt (deriv (deriv g)) 0 := by
  have hg_cd1 : ContDiffAt ℝ 1 (deriv g) 0 := by
    have hsucc : ContDiffAt ℝ ((1 : ℕ) + 1) g 0 := hg2
    rw [contDiffAt_succ_iff_hasFDerivAt] at hsucc
    rcases hsucc with ⟨f', ⟨U, hU, hf'⟩, hf'1⟩
    have heq : deriv g =ᶠ[𝓝 0] fun t ↦ f' t 1 := by
      filter_upwards [hU] with t ht
      exact (hf' t ht).hasDerivAt.deriv
    exact (hf'1.clm_apply (contDiffAt_const (c := (1 : ℝ)))).congr_of_eventuallyEq heq
  have hg''_cont : ContinuousAt (deriv (deriv g)) 0 := by
    have hfd0 : ContDiffAt ℝ 0 (fderiv ℝ (deriv g)) 0 := hg_cd1.fderiv_right (by norm_num)
    have h1 : ContinuousAt (fun _ : ℝ ↦ (1 : ℝ)) 0 := continuousAt_const
    refine (hfd0.continuousAt.clm_apply h1).congr (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [fderiv_eq_smul_deriv, smul_eq_mul, one_mul]
  exact ⟨hg_cd1, hg''_cont⟩

/-- Any `C²` axisymmetric profile with horizontal tangent at the axis `z'(0) = 0` is
asymptotically umbilic: `c₁(ρ) - c₂(ρ) → 0` as `ρ → 0⁺` (line 238). -/
theorem tendsto_axisym_principalCurvatures_sub_zero_of_contDiffAt {z ψ : ℝ → ℝ}
    (hz2 : ContDiffAt ℝ 2 z 0) (hz'0 : deriv z 0 = 0)
    (hz_ev : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), HasDerivAt z (Real.tan (ψ ρ)) ρ)
    (hψ_ev : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), DifferentiableAt ℝ ψ ρ)
    (hcos_ev : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), 0 < Real.cos (ψ ρ)) :
    Tendsto (fun ρ ↦ axisymMeridionalCurvature ψ ρ - axisymParallelCurvature ψ ρ)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨hz_cd1, hz''_cont⟩ := contDiffAt_two_deriv_continuousAt hz2
  have hz'_cont : ContinuousAt (deriv z) 0 := hz_cd1.continuousAt
  have hz'_diff : DifferentiableAt ℝ (deriv z) 0 := hz_cd1.differentiableAt one_ne_zero
  have hcos_eq_aux : ∀ {ρ : ℝ}, HasDerivAt z (Real.tan (ψ ρ)) ρ → 0 < Real.cos (ψ ρ) →
      Real.cos (ψ ρ) = (Real.sqrt (1 + deriv z ρ ^ 2))⁻¹ := by
    intro ρ hzp hcos
    have hsec : 1 + deriv z ρ ^ 2 = (Real.cos (ψ ρ))⁻¹ ^ 2 := by
      rw [hzp.deriv, Real.tan_eq_sin_div_cos]
      have h1 := Real.sin_sq_add_cos_sq (ψ ρ)
      field_simp [hcos.ne']
      linarith
    rw [hsec, Real.sqrt_sq (inv_nonneg.mpr hcos.le), inv_inv]
  have hc2_lim : Tendsto (fun ρ ↦ axisymParallelCurvature ψ ρ) (𝓝[>] 0)
      (𝓝 (deriv (deriv z) 0)) := by
    have hslope : Tendsto (slope (deriv z) 0) (𝓝[>] 0) (𝓝 (deriv (deriv z) 0)) :=
      (hasDerivAt_iff_tendsto_slope.mp hz'_diff.hasDerivAt).mono_left
        (nhdsWithin_mono 0 fun _ h ↦ ne_of_gt h)
    have hquo : Tendsto (fun ρ ↦ deriv z ρ / ρ) (𝓝[>] 0) (𝓝 (deriv (deriv z) 0)) := by
      refine hslope.congr (fun ρ ↦ ?_)
      simp [slope_def_field, hz'0]
    have hdenom : Tendsto (fun ρ ↦ Real.sqrt (1 + deriv z ρ ^ 2)) (𝓝[>] 0) (𝓝 1) := by
      have h1 : Tendsto (fun ρ ↦ 1 + deriv z ρ ^ 2) (𝓝[>] 0) (𝓝 1) := by
        have ht : Tendsto (deriv z) (𝓝[>] 0) (𝓝 (deriv z 0)) :=
          hz'_cont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
        simpa [hz'0] using tendsto_const_nhds.add (ht.pow 2)
      simpa using h1.sqrt
    have hfull : Tendsto (fun ρ ↦ (deriv z ρ / ρ) / Real.sqrt (1 + deriv z ρ ^ 2))
        (𝓝[>] 0) (𝓝 (deriv (deriv z) 0 / 1)) := hquo.div hdenom one_ne_zero
    rw [div_one] at hfull
    refine hfull.congr' ?_
    filter_upwards [hz_ev, hcos_ev] with ρ hzp hcos
    have hsin_eq : Real.sin (ψ ρ) = Real.tan (ψ ρ) * Real.cos (ψ ρ) := by
      rw [Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ hcos.ne']
    rw [axisymParallelCurvature_def, hsin_eq, ← hzp.deriv, hcos_eq_aux hzp hcos]
    ring
  have hc1_lim : Tendsto (fun ρ ↦ axisymMeridionalCurvature ψ ρ) (𝓝[>] 0)
      (𝓝 (deriv (deriv z) 0)) := by
    have hcos_lim : Tendsto (fun ρ ↦ (Real.sqrt (1 + deriv z ρ ^ 2))⁻¹) (𝓝[>] 0) (𝓝 1) := by
      have h1 : Tendsto (fun ρ ↦ 1 + deriv z ρ ^ 2) (𝓝[>] 0) (𝓝 1) := by
        have ht : Tendsto (deriv z) (𝓝[>] 0) (𝓝 (deriv z 0)) :=
          hz'_cont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
        simpa [hz'0] using tendsto_const_nhds.add (ht.pow 2)
      simpa using h1.sqrt.inv₀ (by norm_num : Real.sqrt 1 ≠ 0)
    have hfull : Tendsto (fun ρ ↦ ((Real.sqrt (1 + deriv z ρ ^ 2))⁻¹) ^ 3 * deriv (deriv z) ρ)
        (𝓝[>] 0) (𝓝 (1 ^ 3 * deriv (deriv z) 0)) :=
      (hcos_lim.pow 3).mul (hz''_cont.tendsto.mono_left nhdsWithin_le_nhds)
    rw [one_pow, one_mul] at hfull
    refine hfull.congr' ?_
    have hev_nhds := eventually_nhds_of_eventually_nhdsGT (hz_ev.mono fun _ h ↦ h.deriv)
    filter_upwards [hz_ev, hev_nhds, hψ_ev, hcos_ev] with ρ hzp htan_ev hψp hcos
    have htan_d : HasDerivAt (fun t ↦ Real.tan (ψ t)) (deriv ψ ρ / Real.cos (ψ ρ) ^ 2) ρ := by
      have hcomp := (Real.hasDerivAt_tan hcos.ne').comp ρ hψp.hasDerivAt
      exact hcomp.congr_deriv (by ring)
    have hz''_val : deriv (deriv z) ρ = deriv ψ ρ / Real.cos (ψ ρ) ^ 2 :=
      (htan_d.congr_of_eventuallyEq htan_ev).deriv
    rw [axisymMeridionalCurvature_def, hz''_val, ← hcos_eq_aux hzp hcos]
    field_simp [hcos.ne']
  simpa using hc1_lim.sub hc2_lim

private lemma tendsto_abs_secondDeriv_nooHeight_atTop {c₀ ρB z₀ : ℝ}
    (hc₀ : c₀ ≠ 0) (hρB : 0 < ρB) {f : ℝ → ℝ}
    (hf_eq : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), f ρ = deriv (deriv (nooHeight c₀ ρB z₀)) ρ) :
    Tendsto (fun ρ ↦ |f ρ|) (𝓝[>] 0) atTop := by
  obtain ⟨R, hR0, hR⟩ := exists_nooRadius c₀ hρB (qmax := 1 / 2) ⟨by norm_num, by norm_num⟩
  have hq : ∀ ρ ∈ Ioo 0 R, |nooQ c₀ ρB ρ| < 1 := fun ρ hρ ↦
    lt_of_le_of_lt (hR ρ ⟨hρ.1, hρ.2.le⟩) (by norm_num)
  have hcos_tend : Tendsto (fun ρ ↦ nooCosPsi c₀ ρB ρ) (𝓝[>] 0) (𝓝 1) := by
    have hc := (continuous_nooCosPsi c₀ hρB).continuousAt.tendsto (x := (0 : ℝ))
    simpa [nooCosPsi_zero] using hc.mono_left nhdsWithin_le_nhds
  have h_eq : ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      f ρ = c₀ * (nooLog ρB ρ + 1) / nooCosPsi c₀ ρB ρ ^ 3 := by
    filter_upwards [hf_eq, Ioo_mem_nhdsGT hR0] with ρ hfeq hρ
    have hev_z : deriv (nooHeight c₀ ρB z₀) =ᶠ[𝓝 ρ] nooZPrime c₀ ρB := by
      filter_upwards [isOpen_Ioo.mem_nhds hρ] with t ht
      exact (hasDerivAt_nooHeight (z₀ := z₀) hρB hq ht).deriv
    have hψ := hasDerivAt_nooPsi hρB hρ.1 (hq ρ hρ)
    have htan_d : HasDerivAt (nooZPrime c₀ ρB)
        ((c₀ * (nooLog ρB ρ + 1) / nooCosPsi c₀ ρB ρ) / nooCosPsi c₀ ρB ρ ^ 2) ρ := by
      have htan_eq : nooZPrime c₀ ρB =ᶠ[𝓝 ρ] fun t ↦ Real.tan (nooPsi c₀ ρB t) := by
        filter_upwards [isOpen_Ioo.mem_nhds hρ] with t ht
        exact (tan_nooPsi (hq t ht).le).symm
      have hne : Real.cos (nooPsi c₀ ρB ρ) ≠ 0 := by
        rw [cos_nooPsi]
        exact (nooCosPsi_pos_of_abs_lt_one (hq ρ hρ)).ne'
      have hd : HasDerivAt (fun t ↦ Real.tan (nooPsi c₀ ρB t))
          ((c₀ * (nooLog ρB ρ + 1) / nooCosPsi c₀ ρB ρ) / nooCosPsi c₀ ρB ρ ^ 2) ρ := by
        have hc := (Real.hasDerivAt_tan hne).comp ρ hψ
        rw [cos_nooPsi] at hc
        exact hc.congr_deriv (by ring)
      exact hd.congr_of_eventuallyEq htan_eq
    rw [hfeq, (htan_d.congr_of_eventuallyEq hev_z).deriv]
    ring
  have h_log_tend : Tendsto (fun ρ ↦ nooLog ρB ρ) (𝓝[>] 0) atBot := by
    have hfun : nooLog ρB = fun ρ ↦ Real.log (ρ / ρB) := funext (nooLog_def ρB)
    rw [hfun]
    refine Real.tendsto_log_nhdsGT_zero.comp ?_
    refine tendsto_inf.mpr ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun ρ : ℝ ↦ ρ / ρB) 0 := continuousAt_id.div_const ρB
      have ht : Tendsto (fun ρ : ℝ ↦ ρ / ρB) (𝓝 0) (𝓝 0) := by simpa using hc.tendsto
      exact ht.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0))
    · exact tendsto_principal.mpr (eventually_nhdsWithin_of_forall fun ρ hρ ↦ div_pos hρ hρB)
  have h_abs_tend :
      Tendsto (fun ρ ↦ |c₀ * (nooLog ρB ρ + 1) / nooCosPsi c₀ ρB ρ ^ 3|) (𝓝[>] 0) atTop := by
    have h1 : Tendsto (fun ρ ↦ |c₀ * (nooLog ρB ρ + 1)|) (𝓝[>] 0) atTop := by
      have habs : Tendsto (fun ρ ↦ |nooLog ρB ρ + 1|) (𝓝[>] 0) atTop :=
        tendsto_abs_atBot_atTop.comp (h_log_tend.atBot_add tendsto_const_nhds)
      simpa [abs_mul] using (tendsto_const_nhds (x := |c₀|)).pos_mul_atTop (abs_pos.mpr hc₀) habs
    have h2 : Tendsto (fun ρ ↦ (|nooCosPsi c₀ ρB ρ ^ 3|)⁻¹) (𝓝[>] 0) (𝓝 1) := by
      have hpow : Tendsto (fun ρ ↦ |nooCosPsi c₀ ρB ρ ^ 3|) (𝓝[>] 0) (𝓝 (1 : ℝ)) := by
        simpa using (hcos_tend.pow 3).abs
      simpa using hpow.inv₀ one_ne_zero
    have hmul := h1.atTop_mul_pos zero_lt_one h2
    refine hmul.congr (fun ρ ↦ ?_)
    rw [abs_div, div_eq_mul_inv]
  exact h_abs_tend.congr' (h_eq.mono fun _ h ↦ congrArg abs h.symm)

/-- When `c₀ ≠ 0`, `nooHeight c₀ ρB z₀` fails to be `C²` at the symmetry axis `ρ = 0`. -/
theorem noo_not_contDiffAt_two_height {c₀ ρB z₀ : ℝ} (hc₀ : c₀ ≠ 0) (hρB : 0 < ρB) :
    ¬ ContDiffAt ℝ 2 (nooHeight c₀ ρB z₀) 0 := by
  intro hz2
  have hz''_cont := (contDiffAt_two_deriv_continuousAt hz2).2
  have h_bdd : Tendsto (fun ρ ↦ |deriv (deriv (nooHeight c₀ ρB z₀)) ρ|) (𝓝[>] 0)
      (𝓝 |deriv (deriv (nooHeight c₀ ρB z₀)) 0|) :=
    (hz''_cont.abs.tendsto).mono_left nhdsWithin_le_nhds
  have h_top := tendsto_abs_secondDeriv_nooHeight_atTop hc₀ hρB
    (f := deriv (deriv (nooHeight c₀ ρB z₀))) (Eventually.of_forall fun _ ↦ rfl)
  exact not_tendsto_nhds_of_tendsto_atTop h_top _ h_bdd

/-- When `c₀ ≠ 0`, `nooCartesianHeight c₀ ρB z₀` fails to be `C²` at the origin `0 : Plane2`. -/
theorem noo_not_contDiffAt_two_cartesianHeight {c₀ ρB z₀ : ℝ} (hc₀ : c₀ ≠ 0) (hρB : 0 < ρB) :
    ¬ ContDiffAt ℝ 2 (nooCartesianHeight c₀ ρB z₀) (0 : Plane2) := by
  intro hc2
  let g : ℝ → ℝ := fun t ↦ nooCartesianHeight c₀ ρB z₀ (t • planeBasisVec 0)
  have hline_cd : ContDiffAt ℝ 2 (fun t : ℝ ↦ t • planeBasisVec 0) 0 :=
    ContDiffAt.smul (contDiffAt_id (𝕜 := ℝ)) contDiffAt_const
  have hc2' : ContDiffAt ℝ 2 (nooCartesianHeight c₀ ρB z₀) ((0 : ℝ) • planeBasisVec 0) := by
    simpa using hc2
  have hg2 : ContDiffAt ℝ 2 g 0 := hc2'.comp 0 hline_cd
  have hg''_cont := (contDiffAt_two_deriv_continuousAt hg2).2
  have h_bdd : Tendsto (fun ρ ↦ |deriv (deriv g) ρ|) (𝓝[>] 0) (𝓝 |deriv (deriv g) 0|) :=
    (hg''_cont.abs.tendsto).mono_left nhdsWithin_le_nhds
  have hnorm : ‖planeBasisVec 0‖ = 1 := by
    simp [planeBasisVec_def]
  have hev_eq : g =ᶠ[𝓝[>] (0 : ℝ)] nooHeight c₀ ρB z₀ := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [show g t = nooCartesianHeight c₀ ρB z₀ (t • planeBasisVec 0) from rfl,
      nooCartesianHeight_def, norm_smul, Real.norm_of_nonneg ht.le, hnorm, mul_one]
  have hev_nhds := eventually_nhds_of_eventually_nhdsGT hev_eq
  have hev_deriv : ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      deriv (deriv g) ρ = deriv (deriv (nooHeight c₀ ρB z₀)) ρ := by
    filter_upwards [eventually_nhds_of_eventually_nhdsGT hev_nhds] with ρ hρ
    exact EventuallyEq.deriv_eq (hρ.mono fun _ ht ↦ EventuallyEq.deriv_eq ht)
  exact not_tendsto_nhds_of_tendsto_atTop
    (tendsto_abs_secondDeriv_nooHeight_atTop hc₀ hρB hev_deriv) _ h_bdd

end Papers.arxiv_2609_28278
