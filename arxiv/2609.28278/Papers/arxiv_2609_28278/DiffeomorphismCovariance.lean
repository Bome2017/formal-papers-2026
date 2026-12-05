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

public import Papers.arxiv_2609_28278.AxisymInterior

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Diffeomorphism Covariance and Axisymmetric-to-Cartesian Transfer

Orientation-preserving parameter-domain diffeomorphism covariance for all first- and second-order
surface invariants (`g`, `dA`, `n`, `h`, `g⁻¹ h`, `2H`, `K`, `|A|²`, `Δ_g`, and `E_CH`), together
with the local polar coordinate identification connecting `axisymImmersion (nooHeight c₀ ρB z₀)` and
the Cartesian graph `nooGraphImmersion c₀ ρB z₀` on punctured disks.

## Main declarations

- **Jacobian and general orientation-preserving covariance**: `jacobianMatrix`,
  `pullback_immersionMetric_eq`, `pullback_areaDensity_eq`, `pullback_unitNormal_eq`,
  `pullback_secondFundMatrix_eq`, `pullback_shapeMatrix_eq`, `pullback_twoMeanCurvature_eq`,
  `pullback_gaussCurvature_eq`, `pullback_secondFundNormSq_eq`,
  `pullback_immersionLaplaceBeltrami_eq`, `pullback_eulerLagrangeCH_eq`.
- **Polar diffeomorphism and NOO Cartesian graph transfer**: `polarToPlane`,
  `contDiffOn_nooCartesianHeight`, `contDiffOn_nooGraphImmersion`,
  `hasFDerivAt_nooCartesianHeight_zero`, `nooGraphImmersion_areaDensity_zero`,
  `nooGraphImmersion_unitNormal_zero`, `nooGraphImmersion_areaDensity_eq`,
  `nooGraphImmersion_unitNormal_eq`, `nooGraphImmersion_twoMeanCurvature_eq`,
  `nooGraphImmersion_gaussCurvature_eq`, `nooGraphImmersion_secondFundNormSq_eq`,
  `nooGraphImmersion_laplaceBeltrami_twoMeanCurvature`,
  `nooGraphImmersion_eulerLagrangeCH_eq_zero`.

## Source correspondence

- Sections 2.2–2.3 and 3.1 (`\label{sec:axisym}`, `\label{sec:interior}`,
  `\label{sec:regularity}`): coordinate invariance of `2H`, `K`, `|A|²`, `Δ_g`, and `E_CH`
  between `(ρ, φ)` coordinates `\eqref{eq:param}` and Cartesian graph `\eqref{eq:graph}`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_28278

open Filter MeasureTheory Set
open scoped Matrix Topology

/-! ### Coordinate Jacobian and diffeomorphism covariance -/

/-- Jacobian matrix `(J_{i j}) = ∂_j Φ_i(u)` of a map `Φ : Plane2 → Plane2`. -/
noncomputable def jacobianMatrix (Φ : Plane2 → Plane2) (u : Plane2) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ Φ u (planeBasisVec j) i

/-- Defining equation for `jacobianMatrix`. -/
theorem jacobianMatrix_def (Φ : Plane2 → Plane2) (u : Plane2) :
    jacobianMatrix Φ u = Matrix.of fun i j ↦ fderiv ℝ Φ u (planeBasisVec j) i := by
  rfl

@[simp]
theorem jacobianMatrix_apply (Φ : Plane2 → Plane2) (u : Plane2) (i j : Fin 2) :
    jacobianMatrix Φ u i j = fderiv ℝ Φ u (planeBasisVec j) i := by
  rfl

private noncomputable def planeProjCov (c : Fin 2) : Plane2 →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) c).comp
    (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap

private lemma planeProjCov_apply (c : Fin 2) (u : Plane2) : planeProjCov c u = u c := by rfl

private lemma plane2_eq_sum_basis (w : Plane2) :
    w = w 0 • planeBasisVec 0 + w 1 • planeBasisVec 1 := by
  ext i
  fin_cases i <;> simp [planeBasisVec_apply]

private lemma clm_apply_plane2 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : Plane2 →L[ℝ] F) (w : Plane2) :
    L w = ∑ i : Fin 2, w i • L (planeBasisVec i) := by
  conv_lhs => rw [plane2_eq_sum_basis w]
  rw [map_add, map_smul, map_smul, Fin.sum_univ_two]

private lemma space3Cross_linear_left (a b : ℝ) (u v w : Space3) :
    space3Cross (a • u + b • v) w = a • space3Cross u w + b • space3Cross v w := by
  ext i
  fin_cases i <;> simp [space3Cross_def, space3Vec_def] <;> ring

private lemma space3Cross_linear_right (a b : ℝ) (u v w : Space3) :
    space3Cross u (a • v + b • w) = a • space3Cross u v + b • space3Cross u w := by
  ext i
  fin_cases i <;> simp [space3Cross_def, space3Vec_def] <;> ring

private lemma space3Cross_self_cov (u : Space3) : space3Cross u u = 0 := by
  ext i
  fin_cases i <;> simp [space3Cross_def, space3Vec_def] <;> ring

private lemma space3Cross_swap_cov (u v : Space3) : space3Cross v u = -space3Cross u v := by
  ext i
  fin_cases i <;> simp [space3Cross_def, space3Vec_def] <;> ring

private lemma space3Cross_bilin (J : Matrix (Fin 2) (Fin 2) ℝ) (v₀ v₁ : Space3) :
    space3Cross (∑ i : Fin 2, J i 0 • (if i = 0 then v₀ else v₁))
        (∑ j : Fin 2, J j 1 • (if j = 0 then v₀ else v₁)) =
      J.det • space3Cross v₀ v₁ := by
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  change space3Cross (J 0 0 • v₀ + J 1 0 • v₁) (J 0 1 • v₀ + J 1 1 • v₁) =
    J.det • space3Cross v₀ v₁
  rw [space3Cross_linear_left, space3Cross_linear_right, space3Cross_linear_right,
    space3Cross_self_cov, space3Cross_self_cov, space3Cross_swap_cov v₀ v₁,
    Matrix.det_fin_two]
  simp only [smul_zero, zero_add, add_zero, smul_neg, smul_smul]
  ext i
  fin_cases i <;> simp <;> ring

private lemma fderiv_comp_basis {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {X : Plane2 → F} {Φ : Plane2 → Plane2} {u : Plane2}
    (hX : DifferentiableAt ℝ X (Φ u)) (hΦ : DifferentiableAt ℝ Φ u) (a : Fin 2) :
    fderiv ℝ (X ∘ Φ) u (planeBasisVec a) =
      ∑ i : Fin 2, jacobianMatrix Φ u i a • fderiv ℝ X (Φ u) (planeBasisVec i) := by
  rw [fderiv_comp u hX hΦ, ContinuousLinearMap.comp_apply,
    clm_apply_plane2 (fderiv ℝ X (Φ u))]
  rfl

/-- Pullback identity for the induced metric: `g_{X ∘ Φ} = Jᵀ g_X J`. -/
theorem pullback_immersionMetric_eq {X : Plane2 → Space3} {Φ : Plane2 → Plane2} {u : Plane2}
    (hX : DifferentiableAt ℝ X (Φ u)) (hΦ : DifferentiableAt ℝ Φ u) :
    immersionMetric (X ∘ Φ) u =
      (jacobianMatrix Φ u)ᵀ * immersionMetric X (Φ u) * jacobianMatrix Φ u := by
  ext a b
  rw [immersionMetric_apply, fderiv_comp_basis hX hΦ a, fderiv_comp_basis hX hΦ b]
  simp only [inner_sum, sum_inner, real_inner_smul_left, real_inner_smul_right,
    Matrix.mul_apply, Matrix.transpose_apply, immersionMetric_apply]
  simp only [Fin.sum_univ_two]
  ring

private lemma pullback_cross_eq {X : Plane2 → Space3} {Φ : Plane2 → Plane2} {u : Plane2}
    (hX : DifferentiableAt ℝ X (Φ u)) (hΦ : DifferentiableAt ℝ Φ u) :
    space3Cross (fderiv ℝ (X ∘ Φ) u (planeBasisVec 0))
        (fderiv ℝ (X ∘ Φ) u (planeBasisVec 1)) =
      (jacobianMatrix Φ u).det •
        space3Cross (fderiv ℝ X (Φ u) (planeBasisVec 0))
          (fderiv ℝ X (Φ u) (planeBasisVec 1)) := by
  rw [fderiv_comp_basis hX hΦ 0, fderiv_comp_basis hX hΦ 1]
  have hfun : ∀ c : Fin 2,
      (∑ i : Fin 2, jacobianMatrix Φ u i c • fderiv ℝ X (Φ u) (planeBasisVec i)) =
        ∑ i : Fin 2, jacobianMatrix Φ u i c •
          (if i = 0 then fderiv ℝ X (Φ u) (planeBasisVec 0)
            else fderiv ℝ X (Φ u) (planeBasisVec 1)) := fun c ↦ by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    fin_cases i <;> rfl
  rw [hfun 0, hfun 1]
  exact space3Cross_bilin (jacobianMatrix Φ u)
    (fderiv ℝ X (Φ u) (planeBasisVec 0)) (fderiv ℝ X (Φ u) (planeBasisVec 1))

/-- Pullback identity for area density under an orientation-preserving map (`det J > 0`):
`dA_{X ∘ Φ} = (det J) dA_X`. -/
theorem pullback_areaDensity_eq {X : Plane2 → Space3} {Φ : Plane2 → Plane2} {u : Plane2}
    (hX : DifferentiableAt ℝ X (Φ u)) (hΦ : DifferentiableAt ℝ Φ u)
    (hdet : 0 < (jacobianMatrix Φ u).det) :
    areaDensity (X ∘ Φ) u = (jacobianMatrix Φ u).det * areaDensity X (Φ u) := by
  rw [areaDensity_def, areaDensity_def, pullback_cross_eq hX hΦ, norm_smul,
    Real.norm_of_nonneg hdet.le]

/-- Invariance of the oriented unit normal under an orientation-preserving map (`det J > 0`):
`n_{X ∘ Φ}(u) = n_X(Φ u)`. -/
theorem pullback_unitNormal_eq {X : Plane2 → Space3} {Φ : Plane2 → Plane2} {u : Plane2}
    (hX : DifferentiableAt ℝ X (Φ u)) (hΦ : DifferentiableAt ℝ Φ u)
    (hdet : 0 < (jacobianMatrix Φ u).det) :
    unitNormal (X ∘ Φ) u = unitNormal X (Φ u) := by
  rw [unitNormal_def, unitNormal_def, pullback_areaDensity_eq hX hΦ hdet,
    pullback_cross_eq hX hΦ, mul_inv, mul_comm _ (areaDensity X (Φ u))⁻¹, smul_smul,
    mul_assoc _ _ (jacobianMatrix Φ u).det, inv_mul_cancel₀ hdet.ne', mul_one]

/-- Pullback identity for the second fundamental form under an orientation-preserving `C²` map:
`h_{X ∘ Φ} = Jᵀ h_X J`. -/
theorem pullback_secondFundMatrix_eq {X : Plane2 → Space3} {Φ : Plane2 → Plane2} {u : Plane2}
    (hX : ContDiffAt ℝ 2 X (Φ u)) (hΦ : ContDiffAt ℝ 2 Φ u)
    (hx : areaDensity X (Φ u) ≠ 0) (hdet : 0 < (jacobianMatrix Φ u).det) :
    secondFundMatrix (X ∘ Φ) u =
      (jacobianMatrix Φ u)ᵀ * secondFundMatrix X (Φ u) * jacobianMatrix Φ u := by
  have hX_ev : ∀ᶠ z in 𝓝 (Φ u), DifferentiableAt ℝ X z :=
    ((hX.of_le (m := 1) (by norm_num)).eventually (by norm_num)).mono fun _ h ↦
      h.differentiableAt one_ne_zero
  have hΦ_ev : ∀ᶠ y in 𝓝 u, DifferentiableAt ℝ Φ y :=
    ((hΦ.of_le (m := 1) (by norm_num)).eventually (by norm_num)).mono fun _ h ↦
      h.differentiableAt one_ne_zero
  have hΦ_cont : ContinuousAt Φ u := hΦ.continuousAt
  have hev_p : ∀ b : Fin 2, (fun y ↦ fderiv ℝ (X ∘ Φ) y (planeBasisVec b)) =ᶠ[𝓝 u]
      fun y ↦ ∑ j : Fin 2, jacobianMatrix Φ y j b • fderiv ℝ X (Φ y) (planeBasisVec j) := by
    intro b
    filter_upwards [hΦ_cont.eventually hX_ev, hΦ_ev] with y hyX hyΦ
    exact fderiv_comp_basis hyX hyΦ b
  have hJ_cd : ∀ j b : Fin 2, ContDiffAt ℝ 1 (fun y ↦ jacobianMatrix Φ y j b) u := by
    intro j b
    have hfd : ContDiffAt ℝ 1 (fderiv ℝ Φ) u := hΦ.fderiv_right (m := 1) (by norm_num)
    exact (planeProjCov j).contDiff.contDiffAt.comp u (hfd.clm_apply contDiffAt_const)
  have hdX_cd : ∀ j : Fin 2,
      ContDiffAt ℝ 1 (fun z ↦ fderiv ℝ X z (planeBasisVec j)) (Φ u) := by
    intro j
    have hfd : ContDiffAt ℝ 1 (fderiv ℝ X) (Φ u) := hX.fderiv_right (m := 1) (by norm_num)
    exact hfd.clm_apply contDiffAt_const
  have hn_eq : unitNormal (X ∘ Φ) u = unitNormal X (Φ u) :=
    pullback_unitNormal_eq hX_ev.self_of_nhds hΦ_ev.self_of_nhds hdet
  have hn_perp : ∀ j : Fin 2,
      inner ℝ (unitNormal X (Φ u)) (fderiv ℝ X (Φ u) (planeBasisVec j)) = 0 := fun j ↦
    unitNormal_inner_partial_eq_zero X (Φ u) j
  have _hx := hx
  ext a b
  rw [secondFundMatrix_apply, hn_eq, (hev_p b).fderiv_eq]
  have hterm_diff : ∀ j : Fin 2,
      HasFDerivAt (fun y ↦ jacobianMatrix Φ y j b • fderiv ℝ X (Φ y) (planeBasisVec j))
        ((fderiv ℝ (fun y ↦ jacobianMatrix Φ y j b) u).smulRight
            (fderiv ℝ X (Φ u) (planeBasisVec j)) +
          jacobianMatrix Φ u j b •
            ((fderiv ℝ (fun z ↦ fderiv ℝ X z (planeBasisVec j)) (Φ u)).comp (fderiv ℝ Φ u)))
        u := by
    intro j
    have h1 := ((hJ_cd j b).differentiableAt one_ne_zero).hasFDerivAt
    have h2 : HasFDerivAt (fun y ↦ fderiv ℝ X (Φ y) (planeBasisVec j))
        ((fderiv ℝ (fun z ↦ fderiv ℝ X z (planeBasisVec j)) (Φ u)).comp (fderiv ℝ Φ u)) u :=
      (((hdX_cd j).differentiableAt one_ne_zero).hasFDerivAt).comp u
        (hΦ_ev.self_of_nhds.hasFDerivAt)
    exact (h1.smul h2).congr_fderiv (add_comm _ _)
  have hsum_fderiv :
      fderiv ℝ (fun y ↦ ∑ j : Fin 2, jacobianMatrix Φ y j b • fderiv ℝ X (Φ y) (planeBasisVec j))
        u =
      ∑ j : Fin 2,
        ((fderiv ℝ (fun y ↦ jacobianMatrix Φ y j b) u).smulRight
            (fderiv ℝ X (Φ u) (planeBasisVec j)) +
          jacobianMatrix Φ u j b •
            ((fderiv ℝ (fun z ↦ fderiv ℝ X z (planeBasisVec j)) (Φ u)).comp (fderiv ℝ Φ u))) :=
    (HasFDerivAt.fun_sum fun j _ ↦ hterm_diff j).fderiv
  rw [hsum_fderiv, sum_apply]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    ContinuousLinearMap.comp_apply, inner_sum, inner_add_right, real_inner_smul_right, hn_perp,
    mul_zero, zero_add]
  have hchain : ∀ j : Fin 2,
      fderiv ℝ (fun z ↦ fderiv ℝ X z (planeBasisVec j)) (Φ u) (fderiv ℝ Φ u (planeBasisVec a)) =
        ∑ i : Fin 2, jacobianMatrix Φ u i a •
          fderiv ℝ (fun z ↦ fderiv ℝ X z (planeBasisVec j)) (Φ u) (planeBasisVec i) := fun j ↦
    clm_apply_plane2 _ _
  simp_rw [hchain, inner_sum, real_inner_smul_right, Matrix.mul_apply, Matrix.transpose_apply,
    secondFundMatrix_apply, Fin.sum_univ_two]
  ring

private lemma inv_pullback_metric {J g : Matrix (Fin 2) (Fin 2) ℝ}
    (hJ : J.det ≠ 0) (hg : g.det ≠ 0) :
    (Jᵀ * g * J)⁻¹ = J⁻¹ * g⁻¹ * (Jᵀ)⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  calc
    (Jᵀ * g * J) * (J⁻¹ * g⁻¹ * (Jᵀ)⁻¹)
        = Jᵀ * g * (J * J⁻¹) * g⁻¹ * (Jᵀ)⁻¹ := by simp only [Matrix.mul_assoc]
    _ = Jᵀ * (g * g⁻¹) * (Jᵀ)⁻¹ := by
        rw [Matrix.mul_nonsing_inv _ (Ne.isUnit hJ), Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    _ = Jᵀ * (Jᵀ)⁻¹ := by
        rw [Matrix.mul_nonsing_inv _ (Ne.isUnit hg), Matrix.mul_one]
    _ = 1 := Matrix.mul_nonsing_inv _ (by rw [Matrix.det_transpose]; exact Ne.isUnit hJ)

/-- Pullback conjugation law for the shape operator: `S_{X ∘ Φ} = J⁻¹ S_X J`. -/
theorem pullback_shapeMatrix_eq {X : Plane2 → Space3} {Φ : Plane2 → Plane2} {u : Plane2}
    (hX : ContDiffAt ℝ 2 X (Φ u)) (hΦ : ContDiffAt ℝ 2 Φ u)
    (hx : areaDensity X (Φ u) ≠ 0) (hdet : 0 < (jacobianMatrix Φ u).det) :
    shapeMatrix (X ∘ Φ) u =
      (jacobianMatrix Φ u)⁻¹ * shapeMatrix X (Φ u) * jacobianMatrix Φ u := by
  have hX1 := (hX.of_le (by norm_num)).differentiableAt one_ne_zero
  have hΦ1 := (hΦ.of_le (by norm_num)).differentiableAt one_ne_zero
  have hgdet : (immersionMetric X (Φ u)).det ≠ 0 :=
    ((det_immersionMetric_pos_iff X (Φ u)).mpr hx).ne'
  let J := jacobianMatrix Φ u
  let g := immersionMetric X (Φ u)
  let h := secondFundMatrix X (Φ u)
  rw [shapeMatrix_def, shapeMatrix_def, pullback_immersionMetric_eq hX1 hΦ1,
    pullback_secondFundMatrix_eq hX hΦ hx hdet, inv_pullback_metric hdet.ne' hgdet]
  have hJT : (Jᵀ)⁻¹ * Jᵀ = 1 :=
    Matrix.nonsing_inv_mul Jᵀ (by rw [Matrix.det_transpose]; exact Ne.isUnit hdet.ne')
  calc
    (J⁻¹ * g⁻¹ * (Jᵀ)⁻¹) * (Jᵀ * h * J)
        = J⁻¹ * g⁻¹ * ((Jᵀ)⁻¹ * Jᵀ) * h * J := by simp only [Matrix.mul_assoc]
    _ = J⁻¹ * (g⁻¹ * h) * J := by rw [hJT, Matrix.mul_one]; simp only [Matrix.mul_assoc]

/-- Coordinate invariance of twice mean curvature `2H`. -/
theorem pullback_twoMeanCurvature_eq {X : Plane2 → Space3} {Φ : Plane2 → Plane2} {u : Plane2}
    (hX : ContDiffAt ℝ 2 X (Φ u)) (hΦ : ContDiffAt ℝ 2 Φ u)
    (hx : areaDensity X (Φ u) ≠ 0) (hdet : 0 < (jacobianMatrix Φ u).det) :
    twoMeanCurvature (X ∘ Φ) u = twoMeanCurvature X (Φ u) := by
  rw [twoMeanCurvature_def, twoMeanCurvature_def, pullback_shapeMatrix_eq hX hΦ hx hdet,
    Matrix.trace_mul_cycle, Matrix.mul_nonsing_inv _ (Ne.isUnit hdet.ne'), Matrix.one_mul]

/-- Coordinate invariance of Gaussian curvature `K`. -/
theorem pullback_gaussCurvature_eq {X : Plane2 → Space3} {Φ : Plane2 → Plane2} {u : Plane2}
    (hX : ContDiffAt ℝ 2 X (Φ u)) (hΦ : ContDiffAt ℝ 2 Φ u)
    (hx : areaDensity X (Φ u) ≠ 0) (hdet : 0 < (jacobianMatrix Φ u).det) :
    gaussCurvature (X ∘ Φ) u = gaussCurvature X (Φ u) := by
  rw [gaussCurvature_def, gaussCurvature_def, pullback_shapeMatrix_eq hX hΦ hx hdet,
    Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
  field_simp [hdet.ne']

/-- Coordinate invariance of `|A|²`. -/
theorem pullback_secondFundNormSq_eq {X : Plane2 → Space3} {Φ : Plane2 → Plane2} {u : Plane2}
    (hX : ContDiffAt ℝ 2 X (Φ u)) (hΦ : ContDiffAt ℝ 2 Φ u)
    (hx : areaDensity X (Φ u) ≠ 0) (hdet : 0 < (jacobianMatrix Φ u).det) :
    secondFundNormSq (X ∘ Φ) u = secondFundNormSq X (Φ u) := by
  rw [secondFundNormSq_def, secondFundNormSq_def, pullback_shapeMatrix_eq hX hΦ hx hdet]
  let J := jacobianMatrix Φ u
  let S := shapeMatrix X (Φ u)
  have hJJ : J * J⁻¹ = 1 := Matrix.mul_nonsing_inv J (Ne.isUnit hdet.ne')
  have hsq : (J⁻¹ * S * J) * (J⁻¹ * S * J) = J⁻¹ * (S * S) * J := by
    calc
      (J⁻¹ * S * J) * (J⁻¹ * S * J) = J⁻¹ * S * (J * J⁻¹) * S * J := by
        simp only [Matrix.mul_assoc]
      _ = J⁻¹ * (S * S) * J := by rw [hJJ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [hsq, Matrix.trace_mul_cycle, hJJ, Matrix.one_mul]

private lemma piola_identity_2d {Φ : Plane2 → Plane2} {u : Plane2}
    (hΦ : ContDiffAt ℝ 2 Φ u) (i : Fin 2) :
    ∑ a : Fin 2, fderiv ℝ (fun y ↦ Matrix.adjugate (jacobianMatrix Φ y) a i) u
      (planeBasisVec a) = 0 := by
  have hsym : ∀ r : Fin 2,
      fderiv ℝ (fun y ↦ jacobianMatrix Φ y r 1) u (planeBasisVec 0) =
        fderiv ℝ (fun y ↦ jacobianMatrix Φ y r 0) u (planeBasisVec 1) := by
    intro r
    let Φr : Plane2 → ℝ := fun y ↦ Φ y r
    have hΦr : ContDiffAt ℝ 2 Φr u := (planeProjCov r).contDiff.contDiffAt.comp u hΦ
    have hev : ∀ k : Fin 2, (fun y ↦ jacobianMatrix Φ y r k) =ᶠ[𝓝 u]
        fun y ↦ fderiv ℝ Φr y (planeBasisVec k) := by
      intro k
      have hΦ1 : ContDiffAt ℝ 1 Φ u := hΦ.of_le (by norm_num)
      filter_upwards [hΦ1.eventually (by norm_num)] with y hy
      have hd := hy.differentiableAt one_ne_zero
      have hcomp : fderiv ℝ Φr y = (planeProjCov r).comp (fderiv ℝ Φ y) :=
        ((planeProjCov r).hasFDerivAt.comp y hd.hasFDerivAt).fderiv
      rw [jacobianMatrix_apply, hcomp, ContinuousLinearMap.comp_apply, planeProjCov_apply]
    rw [(hev 1).fderiv_eq, (hev 0).fderiv_eq]
    have hd : DifferentiableAt ℝ (fderiv ℝ Φr) u :=
      (hΦr.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have h1 : fderiv ℝ (fun y ↦ fderiv ℝ Φr y (planeBasisVec 1)) u =
        (ContinuousLinearMap.apply ℝ ℝ (planeBasisVec 1)).comp (fderiv ℝ (fderiv ℝ Φr) u) :=
      ((ContinuousLinearMap.apply ℝ ℝ (planeBasisVec 1)).hasFDerivAt.comp u hd.hasFDerivAt).fderiv
    have h0 : fderiv ℝ (fun y ↦ fderiv ℝ Φr y (planeBasisVec 0)) u =
        (ContinuousLinearMap.apply ℝ ℝ (planeBasisVec 0)).comp (fderiv ℝ (fderiv ℝ Φr) u) :=
      ((ContinuousLinearMap.apply ℝ ℝ (planeBasisVec 0)).hasFDerivAt.comp u hd.hasFDerivAt).fderiv
    rw [h1, h0]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
    exact (hΦr.isSymmSndFDerivAt (by norm_num)).eq (planeBasisVec 0) (planeBasisVec 1)
  rw [Fin.sum_univ_two]
  rcases (by decide : ∀ k : Fin 2, k = 0 ∨ k = 1) i with rfl | rfl
  · have h0 : (fun y ↦ Matrix.adjugate (jacobianMatrix Φ y) 0 0) =
        fun y ↦ jacobianMatrix Φ y 1 1 := funext fun y ↦ by simp [Matrix.adjugate_fin_two]
    have h1 : (fun y ↦ Matrix.adjugate (jacobianMatrix Φ y) 1 0) =
        -(fun y ↦ jacobianMatrix Φ y 1 0) := funext fun y ↦ by simp [Matrix.adjugate_fin_two]
    rw [h0, h1, fderiv_neg, neg_apply, hsym 1]
    ring
  · have h0 : (fun y ↦ Matrix.adjugate (jacobianMatrix Φ y) 0 1) =
        -(fun y ↦ jacobianMatrix Φ y 0 1) := funext fun y ↦ by simp [Matrix.adjugate_fin_two]
    have h1 : (fun y ↦ Matrix.adjugate (jacobianMatrix Φ y) 1 1) =
        fun y ↦ jacobianMatrix Φ y 0 0 := funext fun y ↦ by simp [Matrix.adjugate_fin_two]
    rw [h0, h1, fderiv_neg, neg_apply, hsym 0]
    ring

private lemma adjugate_eq_det_smul_inv {J : Matrix (Fin 2) (Fin 2) ℝ} (hJ : J.det ≠ 0) :
    Matrix.adjugate J = J.det • J⁻¹ := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv, smul_smul, mul_inv_cancel₀ hJ, one_smul]

private lemma immersionLaplaceBeltrami_congr_eventuallyEq {X : Plane2 → Space3}
    {f₁ f₂ : Plane2 → ℝ} {u : Plane2} (heq : f₁ =ᶠ[𝓝 u] f₂) :
    immersionLaplaceBeltrami X f₁ u = immersionLaplaceBeltrami X f₂ u := by
  have hfd : ∀ᶠ y in 𝓝 u, fderiv ℝ f₁ y = fderiv ℝ f₂ y :=
    heq.eventuallyEq_nhds.mono fun _ h ↦ h.fderiv_eq
  rw [immersionLaplaceBeltrami_def, immersionLaplaceBeltrami_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hflux :
      (fun y ↦ areaDensity X y *
        ∑ j : Fin 2, (immersionMetric X y)⁻¹ i j * fderiv ℝ f₁ y (planeBasisVec j)) =ᶠ[𝓝 u]
      fun y ↦ areaDensity X y *
        ∑ j : Fin 2, (immersionMetric X y)⁻¹ i j * fderiv ℝ f₂ y (planeBasisVec j) := by
    filter_upwards [hfd] with y hy
    simp [hy]
  exact congrArg (fun L : Plane2 →L[ℝ] ℝ ↦ L (planeBasisVec i)) hflux.fderiv_eq

private lemma continuousAt_areaDensity_of_contDiffAt {X : Plane2 → Space3} {x : Plane2}
    (hX : ContDiffAt ℝ 2 X x) :
    ContinuousAt (areaDensity X) x := by
  have h0 : ContinuousAt (fderiv ℝ X) x :=
    (hX.fderiv_right (m := 1) (by norm_num)).continuousAt
  rw [show areaDensity X = fun z ↦ ‖space3Cross (fderiv ℝ X z (planeBasisVec 0))
    (fderiv ℝ X z (planeBasisVec 1))‖ from funext (areaDensity_def X)]
  have hc : ∀ k : Fin 2, ContinuousAt (fun z ↦ fderiv ℝ X z (planeBasisVec k)) x := fun k ↦
    h0.clm_apply continuousAt_const
  have hproj : ∀ (g : Plane2 → Space3), ContinuousAt g x → ∀ c : Fin 3,
      ContinuousAt (fun z ↦ g z c) x := fun g hg c ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) c).comp
      (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap).continuous.continuousAt.comp hg
  let u0 := fun z ↦ fderiv ℝ X z (planeBasisVec 0)
  let u1 := fun z ↦ fderiv ℝ X z (planeBasisVec 1)
  have hc0 := hproj u0 (hc 0)
  have hc1 := hproj u1 (hc 1)
  change ContinuousAt (fun z ↦ ‖space3Cross (u0 z) (u1 z)‖) x
  have hfn : ∀ z, space3Cross (u0 z) (u1 z) =
      ((u0 z 1 * u1 z 2 - u0 z 2 * u1 z 1) • space3Vec 1 0 0 +
        (u0 z 2 * u1 z 0 - u0 z 0 * u1 z 2) • space3Vec 0 1 0) +
        (u0 z 0 * u1 z 1 - u0 z 1 * u1 z 0) • space3Vec 0 0 1 := by
    intro z; ext i; fin_cases i <;> simp [space3Cross_def]
  simp_rw [hfn]
  exact (((((hc0 1).mul (hc1 2)).sub ((hc0 2).mul (hc1 1))).smul continuousAt_const |>.add
    ((((hc0 2).mul (hc1 0)).sub ((hc0 0).mul (hc1 2))).smul continuousAt_const)).add
    ((((hc0 0).mul (hc1 1)).sub ((hc0 1).mul (hc1 0))).smul continuousAt_const)).norm

/-- Coordinate invariance of the Laplace--Beltrami operator:
`Δ_{g_{X ∘ Φ}}(f ∘ Φ)(u) = Δ_{g_X} f(Φ u)`. -/
theorem pullback_immersionLaplaceBeltrami_eq {X : Plane2 → Space3} {Φ : Plane2 → Plane2}
    {f : Plane2 → ℝ} {u : Plane2}
    (hX : ContDiffAt ℝ 2 X (Φ u)) (hΦ : ContDiffAt ℝ 2 Φ u)
    (hx : areaDensity X (Φ u) ≠ 0) (hdet : 0 < (jacobianMatrix Φ u).det)
    (hf : ContDiffAt ℝ 2 f (Φ u)) :
    immersionLaplaceBeltrami (X ∘ Φ) (f ∘ Φ) u = immersionLaplaceBeltrami X f (Φ u) := by
  obtain ⟨U₁, hU₁, hXU₁⟩ := hX.contDiffOn (m := 2) le_rfl (by norm_num)
  obtain ⟨U₂, hU₂, hfU₂⟩ := hf.contDiffOn (m := 2) le_rfl (by norm_num)
  have hρ_ne_nhds : ∀ᶠ z in 𝓝 (Φ u), areaDensity X z ≠ 0 :=
    (continuousAt_areaDensity_of_contDiffAt hX).eventually_ne hx
  obtain ⟨U, hU_sub, hU_open, hΦu⟩ :=
    mem_nhds_iff.mp (Filter.inter_mem hU₁ (Filter.inter_mem hU₂ hρ_ne_nhds))
  have hXU : ContDiffOn ℝ 2 X U := hXU₁.mono (hU_sub.trans inter_subset_left)
  have hfU : ContDiffOn ℝ 2 f U :=
    hfU₂.mono (hU_sub.trans (inter_subset_right.trans inter_subset_left))
  have hρU : ∀ z ∈ U, areaDensity X z ≠ 0 := fun z hz ↦ (hU_sub hz).2.2
  have hX_sumU : ContDiffOn ℝ ((1 : WithTop ℕ∞) + 1) X U := by convert hXU; norm_num
  let F : Fin 2 → Plane2 → ℝ := fun i z ↦
    areaDensity X z * ∑ j : Fin 2, (immersionMetric X z)⁻¹ i j * fderiv ℝ f z (planeBasisVec j)
  have hF_cd : ∀ i : Fin 2, ContDiffAt ℝ 1 (F i) (Φ u) := fun i ↦ by
    have hρ_cd := (contDiffOn_areaDensity hU_open hX_sumU hρU).contDiffAt (hU_open.mem_nhds hΦu)
    have hginv := fun j ↦
      (contDiffOn_inv_immersionMetric hU_open hXU hρU i j).contDiffAt (hU_open.mem_nhds hΦu)
    have hdf : ∀ j : Fin 2,
        ContDiffAt ℝ 1 (fun z ↦ fderiv ℝ f z (planeBasisVec j)) (Φ u) := fun j ↦
      (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
    exact hρ_cd.mul (ContDiffAt.sum fun j _ ↦ (hginv j).mul (hdf j))
  have hJ_cd : ∀ a i : Fin 2,
      ContDiffAt ℝ 1 (fun y ↦ Matrix.adjugate (jacobianMatrix Φ y) a i) u := by
    intro a i
    have hJ : ∀ r c : Fin 2, ContDiffAt ℝ 1 (fun y ↦ jacobianMatrix Φ y r c) u := fun r c ↦ by
      have hfd : ContDiffAt ℝ 1 (fderiv ℝ Φ) u := hΦ.fderiv_right (m := 1) (by norm_num)
      exact (planeProjCov r).contDiff.contDiffAt.comp u (hfd.clm_apply contDiffAt_const)
    fin_cases a <;> fin_cases i
    · simpa [Matrix.adjugate_fin_two] using hJ 1 1
    · simpa [Matrix.adjugate_fin_two] using (hJ 0 1).neg
    · simpa [Matrix.adjugate_fin_two] using (hJ 1 0).neg
    · simpa [Matrix.adjugate_fin_two] using hJ 0 0
  have hΦ_diff_ev : ∀ᶠ y in 𝓝 u, DifferentiableAt ℝ Φ y :=
    ((hΦ.of_le (m := 1) (by norm_num)).eventually (by norm_num)).mono fun _ h ↦
      h.differentiableAt one_ne_zero
  have hX_diff_ev : ∀ᶠ y in 𝓝 u, DifferentiableAt ℝ X (Φ y) := by
    filter_upwards [hΦ.continuousAt.eventually (hU_open.mem_nhds hΦu)] with y hy
    exact (hXU.contDiffAt (hU_open.mem_nhds hy)).differentiableAt (by norm_num)
  have hf_diff_ev : ∀ᶠ y in 𝓝 u, DifferentiableAt ℝ f (Φ y) := by
    filter_upwards [hΦ.continuousAt.eventually (hU_open.mem_nhds hΦu)] with y hy
    exact (hfU.contDiffAt (hU_open.mem_nhds hy)).differentiableAt (by norm_num)
  have hdet_pos_ev : ∀ᶠ y in 𝓝 u, 0 < (jacobianMatrix Φ y).det := by
    have hJc : ContinuousAt (fun y ↦ (jacobianMatrix Φ y).det) u := by
      have h0 : ∀ r c : Fin 2, ContinuousAt (fun y ↦ jacobianMatrix Φ y r c) u := fun r c ↦ by
        have hfd : ContDiffAt ℝ 1 (fderiv ℝ Φ) u := hΦ.fderiv_right (m := 1) (by norm_num)
        exact ((planeProjCov r).continuous.continuousAt).comp
          (hfd.continuousAt.clm_apply continuousAt_const)
      rw [show (fun y ↦ (jacobianMatrix Φ y).det) = fun y ↦
          jacobianMatrix Φ y 0 0 * jacobianMatrix Φ y 1 1 -
            jacobianMatrix Φ y 0 1 * jacobianMatrix Φ y 1 0 from
        funext fun y ↦ Matrix.det_fin_two _]
      exact ((h0 0 0).mul (h0 1 1)).sub ((h0 0 1).mul (h0 1 0))
    exact hJc.eventually (Ioi_mem_nhds hdet)
  have hρΦ_ne_ev : ∀ᶠ y in 𝓝 u, areaDensity X (Φ y) ≠ 0 :=
    hΦ.continuousAt.eventually hρ_ne_nhds
  let Gtilde : Fin 2 → Plane2 → ℝ := fun a y ↦
    areaDensity (X ∘ Φ) y *
      ∑ b : Fin 2, (immersionMetric (X ∘ Φ) y)⁻¹ a b * fderiv ℝ (f ∘ Φ) y (planeBasisVec b)
  have hGtilde_eq : ∀ a : Fin 2, Gtilde a =ᶠ[𝓝 u]
      fun y ↦ ∑ i : Fin 2, Matrix.adjugate (jacobianMatrix Φ y) a i * F i (Φ y) := by
    intro a
    filter_upwards [hΦ_diff_ev, hX_diff_ev, hf_diff_ev, hdet_pos_ev, hρΦ_ne_ev] with
      y hyΦ hyX hyf hydet hyρ
    dsimp only [Gtilde, F]
    have hgdet : (immersionMetric X (Φ y)).det ≠ 0 :=
      ((det_immersionMetric_pos_iff X (Φ y)).mpr hyρ).ne'
    have hginv : (immersionMetric (X ∘ Φ) y)⁻¹ =
        (jacobianMatrix Φ y)⁻¹ * (immersionMetric X (Φ y))⁻¹ * ((jacobianMatrix Φ y)ᵀ)⁻¹ := by
      rw [pullback_immersionMetric_eq hyX hyΦ, inv_pullback_metric hydet.ne' hgdet]
    have hfp : ∀ b : Fin 2, fderiv ℝ (f ∘ Φ) y (planeBasisVec b) =
        ∑ j : Fin 2, (jacobianMatrix Φ y)ᵀ b j * fderiv ℝ f (Φ y) (planeBasisVec j) := by
      intro b
      simpa [Matrix.transpose_apply] using fderiv_comp_basis hyf hyΦ b
    have hsum_step :
        (∑ b : Fin 2, (immersionMetric (X ∘ Φ) y)⁻¹ a b * fderiv ℝ (f ∘ Φ) y (planeBasisVec b)) =
          ∑ i : Fin 2, (jacobianMatrix Φ y)⁻¹ a i *
            ∑ j : Fin 2, (immersionMetric X (Φ y))⁻¹ i j * fderiv ℝ f (Φ y) (planeBasisVec j) := by
      let J := jacobianMatrix Φ y
      let gi := (immersionMetric X (Φ y))⁻¹
      let df := fun j : Fin 2 ↦ fderiv ℝ f (Φ y) (planeBasisVec j)
      have hinvJT : (Jᵀ)⁻¹ * Jᵀ = 1 :=
        Matrix.nonsing_inv_mul Jᵀ (by rw [Matrix.det_transpose]; exact Ne.isUnit hydet.ne')
      have hvec : ∀ (M : Matrix (Fin 2) (Fin 2) ℝ),
          (∑ b : Fin 2, M a b * ∑ j : Fin 2, Jᵀ b j * df j) =
            ∑ j : Fin 2, (M * Jᵀ) a j * df j := by
        intro M
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Matrix.mul_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ ↦ by ring
      have hM : (J⁻¹ * gi * (Jᵀ)⁻¹) * Jᵀ = J⁻¹ * gi := by
        calc
          (J⁻¹ * gi * (Jᵀ)⁻¹) * Jᵀ = J⁻¹ * gi * ((Jᵀ)⁻¹ * Jᵀ) := by
            simp only [Matrix.mul_assoc]
          _ = J⁻¹ * gi := by rw [hinvJT, Matrix.mul_one]
      rw [hginv]
      simp_rw [hfp]
      rw [hvec (J⁻¹ * gi * (Jᵀ)⁻¹), hM]
      simp_rw [Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [pullback_areaDensity_eq hyX hyΦ hydet, hsum_step, mul_assoc, Finset.mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [adjugate_eq_det_smul_inv hydet.ne', Matrix.smul_apply, smul_eq_mul]
    ring
  have hderiv_Gtilde : ∀ a : Fin 2,
      fderiv ℝ (Gtilde a) u (planeBasisVec a) =
        ∑ i : Fin 2,
          (fderiv ℝ (fun y ↦ Matrix.adjugate (jacobianMatrix Φ y) a i) u (planeBasisVec a) *
              F i (Φ u) +
            Matrix.adjugate (jacobianMatrix Φ u) a i *
              ∑ k : Fin 2, jacobianMatrix Φ u k a * fderiv ℝ (F i) (Φ u) (planeBasisVec k)) := by
    intro a
    rw [(hGtilde_eq a).fderiv_eq]
    have hcomp : ∀ i : Fin 2, HasFDerivAt (fun y ↦ F i (Φ y))
        ((fderiv ℝ (F i) (Φ u)).comp (fderiv ℝ Φ u)) u := fun i ↦
      (((hF_cd i).differentiableAt one_ne_zero).hasFDerivAt).comp u
        ((hΦ.differentiableAt (by norm_num)).hasFDerivAt)
    have hfd_sum := (HasFDerivAt.fun_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin 2))) ↦
      (((hJ_cd a i).differentiableAt one_ne_zero).hasFDerivAt).fun_mul (hcomp i)).fderiv
    rw [hfd_sum, sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
    have hchain : fderiv ℝ (F i) (Φ u) (fderiv ℝ Φ u (planeBasisVec a)) =
        ∑ k : Fin 2, jacobianMatrix Φ u k a * fderiv ℝ (F i) (Φ u) (planeBasisVec k) := by
      simpa [smul_eq_mul] using
        clm_apply_plane2 (fderiv ℝ (F i) (Φ u)) (fderiv ℝ Φ u (planeBasisVec a))
    rw [hchain]
    ring
  have hsum_Gtilde :
      ∑ a : Fin 2, fderiv ℝ (Gtilde a) u (planeBasisVec a) =
        (jacobianMatrix Φ u).det * ∑ i : Fin 2, fderiv ℝ (F i) (Φ u) (planeBasisVec i) := by
    simp_rw [hderiv_Gtilde, Finset.sum_add_distrib]
    have hpiola :
        (∑ a : Fin 2, ∑ i : Fin 2,
          fderiv ℝ (fun y ↦ Matrix.adjugate (jacobianMatrix Φ y) a i) u (planeBasisVec a) *
            F i (Φ u)) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [← Finset.sum_mul, piola_identity_2d hΦ i, zero_mul]
    rw [hpiola, zero_add]
    have hmain :
        (∑ a : Fin 2, ∑ i : Fin 2, Matrix.adjugate (jacobianMatrix Φ u) a i *
            ∑ k : Fin 2, jacobianMatrix Φ u k a * fderiv ℝ (F i) (Φ u) (planeBasisVec k)) =
          ∑ i : Fin 2, ∑ k : Fin 2,
            (jacobianMatrix Φ u * Matrix.adjugate (jacobianMatrix Φ u)) k i *
              fderiv ℝ (F i) (Φ u) (planeBasisVec k) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ by ring
    rw [hmain, Matrix.mul_adjugate]
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    simp [Fin.sum_univ_two]
    ring
  have hX_diff : DifferentiableAt ℝ X (Φ u) := (hX.of_le (by norm_num)).differentiableAt one_ne_zero
  have hΦ_diff : DifferentiableAt ℝ Φ u := (hΦ.of_le (by norm_num)).differentiableAt one_ne_zero
  rw [immersionLaplaceBeltrami_def, immersionLaplaceBeltrami_def]
  change (areaDensity (X ∘ Φ) u)⁻¹ * ∑ a : Fin 2, fderiv ℝ (Gtilde a) u (planeBasisVec a) =
    (areaDensity X (Φ u))⁻¹ * ∑ i : Fin 2, fderiv ℝ (F i) (Φ u) (planeBasisVec i)
  rw [hsum_Gtilde, pullback_areaDensity_eq hX_diff hΦ_diff hdet]
  field_simp [hdet.ne', hx]

/-- Coordinate invariance of the Canham--Helfrich Euler--Lagrange operator `E_CH`
for `C⁴` immersions and orientation-preserving `C⁴` coordinate maps. -/
theorem pullback_eulerLagrangeCH_eq {c₀ : ℝ} {X : Plane2 → Space3} {Φ : Plane2 → Plane2}
    {u : Plane2} (hX : ContDiffAt ℝ 4 X (Φ u)) (hΦ : ContDiffAt ℝ 4 Φ u)
    (hx : areaDensity X (Φ u) ≠ 0) (hdet : 0 < (jacobianMatrix Φ u).det) :
    eulerLagrangeCH c₀ (X ∘ Φ) u = eulerLagrangeCH c₀ X (Φ u) := by
  obtain ⟨U₁, hU₁, hXU₁⟩ := hX.contDiffOn (m := 4) le_rfl (by norm_num)
  have hX2_at : ContDiffAt ℝ 2 X (Φ u) := hX.of_le (by norm_num)
  have hΦ2_at : ContDiffAt ℝ 2 Φ u := hΦ.of_le (by norm_num)
  have hρ_ne_nhds : ∀ᶠ z in 𝓝 (Φ u), areaDensity X z ≠ 0 :=
    (continuousAt_areaDensity_of_contDiffAt hX2_at).eventually_ne hx
  obtain ⟨U, hU_sub, hU_open, hΦu⟩ := mem_nhds_iff.mp (Filter.inter_mem hU₁ hρ_ne_nhds)
  have hXU : ContDiffOn ℝ 4 X U := hXU₁.mono (hU_sub.trans inter_subset_left)
  have hρU : ∀ z ∈ U, areaDensity X z ≠ 0 := fun z hz ↦ (hU_sub hz).2
  have h2H_cd : ContDiffAt ℝ 2 (twoMeanCurvature X) (Φ u) :=
    (contDiffOn_twoMeanCurvature hU_open hXU hρU).contDiffAt (hU_open.mem_nhds hΦu)
  have hX_ev : ∀ᶠ y in 𝓝 u, ContDiffAt ℝ 2 X (Φ y) := by
    filter_upwards [hΦ.continuousAt.eventually (hU_open.mem_nhds hΦu)] with y hy
    exact (hXU.of_le (by norm_num)).contDiffAt (hU_open.mem_nhds hy)
  have hΦ_ev : ∀ᶠ y in 𝓝 u, ContDiffAt ℝ 2 Φ y :=
    (hΦ2_at.of_le (m := 2) (by norm_num)).eventually (by norm_num)
  have hρ_ev : ∀ᶠ y in 𝓝 u, areaDensity X (Φ y) ≠ 0 :=
    hΦ.continuousAt.eventually hρ_ne_nhds
  have hdet_ev : ∀ᶠ y in 𝓝 u, 0 < (jacobianMatrix Φ y).det := by
    have hJc : ContinuousAt (fun y ↦ (jacobianMatrix Φ y).det) u := by
      have h0 : ∀ r c : Fin 2, ContinuousAt (fun y ↦ jacobianMatrix Φ y r c) u := fun r c ↦
        ((planeProjCov r).continuous.continuousAt).comp
          ((hΦ.fderiv_right (m := 1) (by norm_num)).continuousAt.clm_apply continuousAt_const)
      rw [show (fun y ↦ (jacobianMatrix Φ y).det) = fun y ↦
          jacobianMatrix Φ y 0 0 * jacobianMatrix Φ y 1 1 -
            jacobianMatrix Φ y 0 1 * jacobianMatrix Φ y 1 0 from
        funext fun y ↦ Matrix.det_fin_two _]
      exact ((h0 0 0).mul (h0 1 1)).sub ((h0 0 1).mul (h0 1 0))
    exact hJc.eventually (Ioi_mem_nhds hdet)
  have h2H_ev : twoMeanCurvature (X ∘ Φ) =ᶠ[𝓝 u] fun y ↦ twoMeanCurvature X (Φ y) := by
    filter_upwards [hX_ev, hΦ_ev, hρ_ev, hdet_ev] with y hyX hyΦ hyρ hydet
    exact pullback_twoMeanCurvature_eq hyX hyΦ hyρ hydet
  have hlap := pullback_immersionLaplaceBeltrami_eq hX2_at hΦ2_at hx hdet h2H_cd
  have hlap_eq :
      immersionLaplaceBeltrami (X ∘ Φ) (twoMeanCurvature (X ∘ Φ)) u =
        immersionLaplaceBeltrami X (twoMeanCurvature X) (Φ u) := by
    rw [immersionLaplaceBeltrami_congr_eventuallyEq h2H_ev]
    exact hlap
  have h2Hu := pullback_twoMeanCurvature_eq hX2_at hΦ2_at hx hdet
  have hKu := pullback_gaussCurvature_eq hX2_at hΦ2_at hx hdet
  rw [eulerLagrangeCH_def, eulerLagrangeCH_def, meanCurvature_def, meanCurvature_def,
    hlap_eq, h2Hu, hKu]

/-! ### Polar coordinate diffeomorphism and NOO Cartesian graph transfer -/

/-- Polar-to-Cartesian coordinate map `(ρ, φ) ↦ (ρ cos φ, ρ sin φ)` on `Plane2`. -/
noncomputable def polarToPlane (u : Plane2) : Plane2 :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![u 0 * Real.cos (u 1), u 0 * Real.sin (u 1)]

/-- Defining equation for `polarToPlane`. -/
theorem polarToPlane_def (u : Plane2) :
    polarToPlane u =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ![u 0 * Real.cos (u 1), u 0 * Real.sin (u 1)] := by
  rfl

@[simp]
theorem polarToPlane_apply_zero (u : Plane2) :
    polarToPlane u 0 = u 0 * Real.cos (u 1) := by rfl

@[simp]
theorem polarToPlane_apply_one (u : Plane2) :
    polarToPlane u 1 = u 0 * Real.sin (u 1) := by rfl

theorem polarToPlane_norm {u : Plane2} (hu : 0 ≤ u 0) : ‖polarToPlane u‖ = u 0 := by
  have hsq : ‖polarToPlane u‖ ^ 2 = u 0 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, polarToPlane_apply_zero, polarToPlane_apply_one, Real.norm_eq_abs,
      sq_abs]
    linear_combination u 0 ^ 2 * Real.sin_sq_add_cos_sq (u 1)
  nlinarith [norm_nonneg (polarToPlane u)]

theorem contDiff_polarToPlane (n : WithTop ℕ∞) : ContDiff ℝ n polarToPlane := by
  have hfun : polarToPlane =
      fun u ↦ (u 0 * Real.cos (u 1)) • planeBasisVec 0 +
        (u 0 * Real.sin (u 1)) • planeBasisVec 1 := by
    ext u i
    fin_cases i <;> simp [polarToPlane_apply_zero, polarToPlane_apply_one, planeBasisVec_apply]
  rw [hfun]
  have h0 : ContDiff ℝ n (fun u : Plane2 ↦ u 0) := (planeProjCov 0).contDiff
  have h1 : ContDiff ℝ n (fun u : Plane2 ↦ u 1) := (planeProjCov 1).contDiff
  exact ((h0.mul (Real.contDiff_cos.comp h1)).smul contDiff_const).add
    ((h0.mul (Real.contDiff_sin.comp h1)).smul contDiff_const)

private lemma hasFDerivAt_polarToPlane (u : Plane2) :
    HasFDerivAt polarToPlane
      ((Real.cos (u 1) • planeProjCov 0 + (-u 0 * Real.sin (u 1)) • planeProjCov 1).smulRight
          (planeBasisVec 0) +
        (Real.sin (u 1) • planeProjCov 0 + (u 0 * Real.cos (u 1)) • planeProjCov 1).smulRight
          (planeBasisVec 1)) u := by
  have h0 := (planeProjCov 0).hasFDerivAt (x := u)
  have h1 := (planeProjCov 1).hasFDerivAt (x := u)
  have ha : HasFDerivAt (fun v : Plane2 ↦ v 0 * Real.cos (v 1))
      (Real.cos (u 1) • planeProjCov 0 + (-u 0 * Real.sin (u 1)) • planeProjCov 1) u := by
    have hc := (Real.hasDerivAt_cos (u 1)).comp_hasFDerivAt u h1
    exact (h0.mul hc).congr_fderiv (by ext v; simp [planeProjCov_apply]; ring)
  have hb : HasFDerivAt (fun v : Plane2 ↦ v 0 * Real.sin (v 1))
      (Real.sin (u 1) • planeProjCov 0 + (u 0 * Real.cos (u 1)) • planeProjCov 1) u := by
    have hs := (Real.hasDerivAt_sin (u 1)).comp_hasFDerivAt u h1
    exact (h0.mul hs).congr_fderiv (by ext v; simp [planeProjCov_apply]; ring)
  have hfun : polarToPlane =
      fun v ↦ (v 0 * Real.cos (v 1)) • planeBasisVec 0 +
        (v 0 * Real.sin (v 1)) • planeBasisVec 1 := by
    ext v i
    fin_cases i <;> simp [polarToPlane_apply_zero, polarToPlane_apply_one, planeBasisVec_apply]
  rw [hfun]
  exact (ha.smul_const (planeBasisVec 0)).add (hb.smul_const (planeBasisVec 1))

theorem det_jacobianMatrix_polarToPlane (u : Plane2) :
    (jacobianMatrix polarToPlane u).det = u 0 := by
  rw [Matrix.det_fin_two]
  have hf := (hasFDerivAt_polarToPlane u).fderiv
  simp only [jacobianMatrix_apply, hf, add_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply, planeProjCov_apply,
    planeBasisVec_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  norm_num
  linear_combination u 0 * Real.sin_sq_add_cos_sq (u 1)

theorem exists_polar_preimage {x : Plane2} (hx : x ≠ 0) :
    ∃ u : Plane2, polarToPlane u = x ∧ u 0 = ‖x‖ := by
  let z : ℂ := ⟨x 0, x 1⟩
  have hz : z ≠ 0 := by
    intro h0
    apply hx
    ext i
    fin_cases i
    · exact congrArg Complex.re h0
    · exact congrArg Complex.im h0
  have hznorm : ‖z‖ = ‖x‖ := by
    have h1 : ‖z‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg z), Complex.normSq_apply,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [z, Real.norm_eq_abs, sq]
    nlinarith [norm_nonneg z, norm_nonneg x]
  let u : Plane2 := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![‖x‖, z.arg]
  have hu0 : u 0 = ‖x‖ := rfl
  have hu1 : u 1 = z.arg := rfl
  refine ⟨u, ?_, hu0⟩
  ext i
  rcases (by decide : ∀ k : Fin 2, k = 0 ∨ k = 1) i with rfl | rfl
  · rw [polarToPlane_apply_zero, hu0, hu1, Complex.cos_arg hz, hznorm]
    exact mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hx)
  · rw [polarToPlane_apply_one, hu0, hu1, Complex.sin_arg, hznorm]
    exact mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hx)

theorem contDiffAt_nat_nooHeight {c₀ ρB z₀ R r : ℝ} (hρB : 0 < ρB)
    (hq : ∀ t ∈ Ioo 0 R, |nooQ c₀ ρB t| < 1) (hr : r ∈ Ioo 0 R) (n : ℕ) :
    ContDiffAt ℝ n (nooHeight c₀ ρB z₀) r := by
  cases n with
  | zero =>
      refine contDiffAt_zero.mpr ⟨Ioo 0 R, isOpen_Ioo.mem_nhds hr, fun t ht ↦ ?_⟩
      exact (hasDerivAt_nooHeight (z₀ := z₀) hρB hq ht).continuousAt.continuousWithinAt
  | succ m =>
      rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = (m : ℕ) + 1 by norm_cast,
        contDiffAt_succ_iff_hasFDerivAt]
      let f' : ℝ → ℝ →L[ℝ] ℝ := fun t ↦
        ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (nooZPrime c₀ ρB t)
      refine ⟨f', ⟨Ioo 0 R, isOpen_Ioo.mem_nhds hr, fun t ht ↦ ?_⟩, ?_⟩
      · refine (hasDerivAt_nooHeight (z₀ := z₀) hρB hq ht).hasFDerivAt.congr_fderiv ?_
        ext; simp [f']
      · have hzp : ContDiffAt ℝ m (nooZPrime c₀ ρB) r :=
          (contDiffOn_nooZPrime hρB hq m).contDiffAt (isOpen_Ioo.mem_nhds hr)
        exact ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ
          (ContinuousLinearMap.id ℝ ℝ)).contDiff.contDiffAt.comp r hzp)

theorem contDiffOn_nooCartesianHeight {c₀ ρB z₀ R : ℝ} (hρB : 0 < ρB)
    (hq : ∀ t ∈ Ioo 0 R, |nooQ c₀ ρB t| < 1) (n : ℕ) :
    ContDiffOn ℝ n (nooCartesianHeight c₀ ρB z₀) {x : Plane2 | 0 < ‖x‖ ∧ ‖x‖ < R} := by
  intro x hx
  have hnorm_cd : ContDiffAt ℝ n (fun y : Plane2 ↦ ‖y‖) x := by
    have hinner : ContDiffAt ℝ n (fun y : Plane2 ↦ inner ℝ y y) x :=
      contDiffAt_id.inner ℝ contDiffAt_id
    have hne : inner ℝ x x ≠ 0 := inner_self_ne_zero.mpr (norm_pos_iff.mp hx.1)
    have hfun : (fun y : Plane2 ↦ ‖y‖) = fun y ↦ Real.sqrt (inner ℝ y y) := by
      ext y
      rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg y)]
    rw [hfun]
    exact hinner.sqrt hne
  have hfun : nooCartesianHeight c₀ ρB z₀ = (nooHeight c₀ ρB z₀) ∘ (fun y : Plane2 ↦ ‖y‖) :=
    funext (nooCartesianHeight_def c₀ ρB z₀)
  rw [hfun]
  exact ((contDiffAt_nat_nooHeight hρB hq hx n).comp x hnorm_cd).contDiffWithinAt

theorem contDiffOn_nooGraphImmersion {c₀ ρB z₀ R : ℝ} (hρB : 0 < ρB)
    (hq : ∀ t ∈ Ioo 0 R, |nooQ c₀ ρB t| < 1) (n : ℕ) :
    ContDiffOn ℝ n (nooGraphImmersion c₀ ρB z₀) {x : Plane2 | 0 < ‖x‖ ∧ ‖x‖ < R} := by
  have hfun : nooGraphImmersion c₀ ρB z₀ = fun x ↦
      x 0 • space3Vec 1 0 0 + x 1 • space3Vec 0 1 0 +
        nooCartesianHeight c₀ ρB z₀ x • space3Vec 0 0 1 := by
    ext x i
    fin_cases i <;> simp [nooGraphImmersion_def]
  rw [hfun]
  exact ((((planeProjCov 0).contDiff.contDiffOn).smul contDiffOn_const).add
    (((planeProjCov 1).contDiff.contDiffOn).smul contDiffOn_const)).add
    ((contDiffOn_nooCartesianHeight hρB hq n).smul contDiffOn_const)

/-- Differentiability of `nooCartesianHeight` at the origin with `Df(0) = 0`. -/
theorem hasFDerivAt_nooCartesianHeight_zero (c₀ : ℝ) {ρB : ℝ} (hρB : 0 < ρB) (z₀ : ℝ) :
    HasFDerivAt (nooCartesianHeight c₀ ρB z₀) (0 : Plane2 →L[ℝ] ℝ) (0 : Plane2) := by
  rw [hasFDerivAt_iff_tendsto, Metric.tendsto_nhds]
  intro ε hε
  have hslope : Tendsto (fun r ↦ |slope (nooHeight c₀ ρB z₀) 0 r|) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_nooHeight_zero c₀ hρB z₀)).abs
  have hU : ∀ᶠ r in 𝓝 (0 : ℝ), r ≠ 0 → dist |slope (nooHeight c₀ ρB z₀) 0 r| 0 < ε :=
    eventually_nhdsWithin_iff.mp (Metric.tendsto_nhds.mp hslope ε hε)
  have hnorm0 : Tendsto (fun x : Plane2 ↦ ‖x‖) (𝓝 0) (𝓝 0) := by
    simpa using continuous_norm.continuousAt (x := (0 : Plane2)) |>.tendsto
  filter_upwards [hnorm0.eventually hU] with x hx
  by_cases h0 : x = 0
  · subst h0; simpa using hε
  · have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr h0
    have hd := hx hnx
    rw [dist_zero_right, Real.norm_of_nonneg (abs_nonneg _), slope_def_field, sub_zero,
      nooHeight_zero, abs_div, abs_norm, div_eq_mul_inv, mul_comm] at hd
    simpa [nooCartesianHeight_def, Real.norm_eq_abs, dist_zero_right] using hd

/-- Differential of `nooGraphImmersion` at `0 : Plane2`:
`∂_x X(0) = (1, 0, 0)` and `∂_y X(0) = (0, 1, 0)` (`\eqref{eq:rank}`, line 395). -/
theorem fderiv_nooGraphImmersion_zero (c₀ : ℝ) {ρB : ℝ} (hρB : 0 < ρB) (z₀ : ℝ) :
    fderiv ℝ (nooGraphImmersion c₀ ρB z₀) 0 (planeBasisVec 0) = space3Vec 1 0 0 ∧
      fderiv ℝ (nooGraphImmersion c₀ ρB z₀) 0 (planeBasisVec 1) = space3Vec 0 1 0 := by
  have h0 : HasFDerivAt (fun x : Plane2 ↦ x 0) (planeProjCov 0) 0 := (planeProjCov 0).hasFDerivAt
  have h1 : HasFDerivAt (fun x : Plane2 ↦ x 1) (planeProjCov 1) 0 := (planeProjCov 1).hasFDerivAt
  have h2 := hasFDerivAt_nooCartesianHeight_zero c₀ hρB z₀
  have hfun : nooGraphImmersion c₀ ρB z₀ = fun x ↦
      x 0 • space3Vec 1 0 0 + x 1 • space3Vec 0 1 0 +
        nooCartesianHeight c₀ ρB z₀ x • space3Vec 0 0 1 := by
    ext x i
    fin_cases i <;> simp [nooGraphImmersion_def]
  have hfd : HasFDerivAt (nooGraphImmersion c₀ ρB z₀)
      ((planeProjCov 0).smulRight (space3Vec 1 0 0) +
        (planeProjCov 1).smulRight (space3Vec 0 1 0)) 0 := by
    rw [hfun]
    have hsm := ((h0.smul_const (space3Vec 1 0 0)).add
      (h1.smul_const (space3Vec 0 1 0))).add (h2.smul_const (space3Vec 0 0 1))
    convert hsm using 1
    simp
  rw [hfd.fderiv]
  constructor
  · simp [planeProjCov_apply, planeBasisVec_apply]
  · simp [planeProjCov_apply, planeBasisVec_apply]

theorem nooGraphImmersion_areaDensity_zero (c₀ : ℝ) {ρB : ℝ} (hρB : 0 < ρB) (z₀ : ℝ) :
    areaDensity (nooGraphImmersion c₀ ρB z₀) 0 = 1 := by
  obtain ⟨h0, h1⟩ := fderiv_nooGraphImmersion_zero c₀ hρB z₀
  rw [areaDensity_def, h0, h1]
  have hcr : space3Cross (space3Vec 1 0 0) (space3Vec 0 1 0) = space3Vec 0 0 1 := by
    ext i; fin_cases i <;> simp [space3Cross_def]
  rw [hcr, EuclideanSpace.norm_eq]
  simp [Real.norm_eq_abs, Fin.sum_univ_three]

theorem nooGraphImmersion_unitNormal_zero (c₀ : ℝ) {ρB : ℝ} (hρB : 0 < ρB) (z₀ : ℝ) :
    unitNormal (nooGraphImmersion c₀ ρB z₀) 0 = space3Vec 0 0 1 := by
  obtain ⟨h0, h1⟩ := fderiv_nooGraphImmersion_zero c₀ hρB z₀
  rw [unitNormal_def, nooGraphImmersion_areaDensity_zero c₀ hρB z₀, h0, h1]
  have hcr : space3Cross (space3Vec 1 0 0) (space3Vec 0 1 0) = space3Vec 0 0 1 := by
    ext i; fin_cases i <;> simp [space3Cross_def]
  rw [hcr, inv_one, one_smul]

theorem nooGraphImmersion_comp_polarToPlane {c₀ ρB z₀ : ℝ} {u : Plane2} (hu : 0 < u 0) :
    nooGraphImmersion c₀ ρB z₀ (polarToPlane u) = axisymImmersion (nooHeight c₀ ρB z₀) u := by
  ext i
  fin_cases i
  · simp [nooGraphImmersion_apply_zero, axisymImmersion_apply_zero]
  · simp [nooGraphImmersion_apply_one, axisymImmersion_apply_one]
  · simp [nooGraphImmersion_apply_two, axisymImmersion_apply_two, nooCartesianHeight_def,
      polarToPlane_norm hu.le]

private lemma pullback_axisym_near_polar {c₀ ρB z₀ : ℝ} {u : Plane2} (hu : 0 < u 0) :
    (nooGraphImmersion c₀ ρB z₀ ∘ polarToPlane) =ᶠ[𝓝 u] axisymImmersion (nooHeight c₀ ρB z₀) := by
  have hcont0 : ContinuousAt (fun y : Plane2 ↦ y 0) u := (planeProjCov 0).continuous.continuousAt
  filter_upwards [hcont0.eventually (Ioi_mem_nhds hu)] with y hy
  exact nooGraphImmersion_comp_polarToPlane hy

private lemma areaDensity_congr_eventuallyEq {X₁ X₂ : Plane2 → Space3} {u : Plane2}
    (heq : X₁ =ᶠ[𝓝 u] X₂) : areaDensity X₁ u = areaDensity X₂ u := by
  simp only [areaDensity_def, heq.fderiv_eq]

private lemma unitNormal_congr_eventuallyEq {X₁ X₂ : Plane2 → Space3} {u : Plane2}
    (heq : X₁ =ᶠ[𝓝 u] X₂) : unitNormal X₁ u = unitNormal X₂ u := by
  simp only [unitNormal_def, areaDensity_congr_eventuallyEq heq, heq.fderiv_eq]

private lemma shapeMatrix_congr_eventuallyEq {X₁ X₂ : Plane2 → Space3} {u : Plane2}
    (heq : X₁ =ᶠ[𝓝 u] X₂) : shapeMatrix X₁ u = shapeMatrix X₂ u := by
  have hfd : ∀ᶠ y in 𝓝 u, fderiv ℝ X₁ y = fderiv ℝ X₂ y :=
    heq.eventuallyEq_nhds.mono fun _ h ↦ h.fderiv_eq
  have h2nd : secondFundMatrix X₁ u = secondFundMatrix X₂ u := by
    ext i j
    rw [secondFundMatrix_apply, secondFundMatrix_apply, unitNormal_congr_eventuallyEq heq]
    have hp : (fun y ↦ fderiv ℝ X₁ y (planeBasisVec j)) =ᶠ[𝓝 u]
        fun y ↦ fderiv ℝ X₂ y (planeBasisVec j) := hfd.mono fun _ h ↦ by simp [h]
    rw [hp.fderiv_eq]
  have hm : immersionMetric X₁ u = immersionMetric X₂ u := by
    ext i j; simp only [immersionMetric_apply, heq.fderiv_eq]
  rw [shapeMatrix_def, shapeMatrix_def, hm, h2nd]

private lemma twoMeanCurvature_congr_eventuallyEq {X₁ X₂ : Plane2 → Space3} {u : Plane2}
    (heq : X₁ =ᶠ[𝓝 u] X₂) : twoMeanCurvature X₁ u = twoMeanCurvature X₂ u := by
  simp only [twoMeanCurvature_def, shapeMatrix_congr_eventuallyEq heq]

private lemma gaussCurvature_congr_eventuallyEq {X₁ X₂ : Plane2 → Space3} {u : Plane2}
    (heq : X₁ =ᶠ[𝓝 u] X₂) : gaussCurvature X₁ u = gaussCurvature X₂ u := by
  simp only [gaussCurvature_def, shapeMatrix_congr_eventuallyEq heq]

private lemma secondFundNormSq_congr_eventuallyEq {X₁ X₂ : Plane2 → Space3} {u : Plane2}
    (heq : X₁ =ᶠ[𝓝 u] X₂) : secondFundNormSq X₁ u = secondFundNormSq X₂ u := by
  simp only [secondFundNormSq_def, shapeMatrix_congr_eventuallyEq heq]

private lemma eulerLagrangeCH_congr_eventuallyEq {c₀ : ℝ} {X₁ X₂ : Plane2 → Space3} {u : Plane2}
    (heq : X₁ =ᶠ[𝓝 u] X₂) : eulerLagrangeCH c₀ X₁ u = eulerLagrangeCH c₀ X₂ u := by
  have h2H_ev : twoMeanCurvature X₁ =ᶠ[𝓝 u] twoMeanCurvature X₂ :=
    heq.eventuallyEq_nhds.mono fun _ hy ↦ twoMeanCurvature_congr_eventuallyEq hy
  have hfd_X : ∀ᶠ y in 𝓝 u, fderiv ℝ X₁ y = fderiv ℝ X₂ y :=
    heq.eventuallyEq_nhds.mono fun _ h ↦ h.fderiv_eq
  have hρ_ev : areaDensity X₁ =ᶠ[𝓝 u] areaDensity X₂ :=
    heq.eventuallyEq_nhds.mono fun _ h ↦ areaDensity_congr_eventuallyEq h
  have hm_ev : immersionMetric X₁ =ᶠ[𝓝 u] immersionMetric X₂ :=
    hfd_X.mono fun y h ↦ by ext i j; simp only [immersionMetric_apply, h]
  have hfd_2H : ∀ᶠ y in 𝓝 u, fderiv ℝ (twoMeanCurvature X₁) y = fderiv ℝ (twoMeanCurvature X₂) y :=
    h2H_ev.eventuallyEq_nhds.mono fun _ h ↦ h.fderiv_eq
  have hlap : immersionLaplaceBeltrami X₁ (twoMeanCurvature X₁) u =
      immersionLaplaceBeltrami X₂ (twoMeanCurvature X₂) u := by
    rw [immersionLaplaceBeltrami_def, immersionLaplaceBeltrami_def, hρ_ev.self_of_nhds]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hflux :
        (fun y ↦ areaDensity X₁ y *
          ∑ j : Fin 2, (immersionMetric X₁ y)⁻¹ i j *
            fderiv ℝ (twoMeanCurvature X₁) y (planeBasisVec j)) =ᶠ[𝓝 u]
        fun y ↦ areaDensity X₂ y *
          ∑ j : Fin 2, (immersionMetric X₂ y)⁻¹ i j *
            fderiv ℝ (twoMeanCurvature X₂) y (planeBasisVec j) := by
      filter_upwards [hρ_ev, hm_ev, hfd_2H] with y hyρ hym hyfd
      simp [hyρ, hym, hyfd]
    exact congrArg (fun L : Plane2 →L[ℝ] ℝ ↦ L (planeBasisVec i)) hflux.fderiv_eq
  rw [eulerLagrangeCH_def, eulerLagrangeCH_def, meanCurvature_def, meanCurvature_def, hlap,
    twoMeanCurvature_congr_eventuallyEq heq, gaussCurvature_congr_eventuallyEq heq]

private lemma nooGraphImmersion_contDiffAt_punctured {c₀ ρB z₀ R : ℝ} (hρB : 0 < ρB)
    (hq : ∀ t ∈ Ioo 0 R, |nooQ c₀ ρB t| < 1) {x : Plane2} (hx : 0 < ‖x‖ ∧ ‖x‖ < R) :
    ContDiffAt ℝ 4 (nooGraphImmersion c₀ ρB z₀) x := by
  have hopen : IsOpen {y : Plane2 | 0 < ‖y‖ ∧ ‖y‖ < R} :=
    isOpen_lt continuous_const continuous_norm |>.inter (isOpen_lt continuous_norm continuous_const)
  exact (contDiffOn_nooGraphImmersion hρB hq 4).contDiffAt (hopen.mem_nhds hx)

theorem nooGraphImmersion_areaDensity_eq {c₀ ρB z₀ R : ℝ} (hρB : 0 < ρB)
    (hq : ∀ t ∈ Ioo 0 R, |nooQ c₀ ρB t| < 1) {x : Plane2} (hx : 0 < ‖x‖ ∧ ‖x‖ < R) :
    areaDensity (nooGraphImmersion c₀ ρB z₀) x = 1 / nooCosPsi c₀ ρB ‖x‖ := by
  obtain ⟨u, hux, hu0⟩ := exists_polar_preimage (norm_pos_iff.mp hx.1)
  have hu : u 0 ∈ Ioo 0 R := by rwa [hu0]
  have hX_diff : DifferentiableAt ℝ (nooGraphImmersion c₀ ρB z₀) (polarToPlane u) := by
    rw [hux]
    exact ((nooGraphImmersion_contDiffAt_punctured hρB hq hx).of_le
      (by norm_num)).differentiableAt one_ne_zero
  have hΦ_diff : DifferentiableAt ℝ polarToPlane u :=
    ((contDiff_polarToPlane 2).contDiffAt.of_le (by norm_num)).differentiableAt one_ne_zero
  have hdet : 0 < (jacobianMatrix polarToPlane u).det := by
    rw [det_jacobianMatrix_polarToPlane, hu0]; exact hx.1
  have hpb := pullback_areaDensity_eq hX_diff hΦ_diff hdet
  rw [areaDensity_congr_eventuallyEq (pullback_axisym_near_polar hu.1)] at hpb
  have hcos : 0 < Real.cos (nooPsi c₀ ρB (u 0)) := by
    rw [cos_nooPsi]; exact nooCosPsi_pos_of_abs_lt_one (hq (u 0) hu)
  have hz : HasDerivAt (nooHeight c₀ ρB z₀) (Real.tan (nooPsi c₀ ρB (u 0))) (u 0) := by
    rw [tan_nooPsi (hq (u 0) hu).le]; exact hasDerivAt_nooHeight hρB hq hu
  rw [areaDensity_axisymImmersion hu.1 hz hcos, cos_nooPsi, det_jacobianMatrix_polarToPlane,
    hux] at hpb
  have hcos_ne : nooCosPsi c₀ ρB (u 0) ≠ 0 := (nooCosPsi_pos_of_abs_lt_one (hq (u 0) hu)).ne'
  rw [hu0] at hpb hcos_ne
  field_simp [hu0, hcos_ne, hx.1.ne'] at hpb ⊢
  linarith

theorem nooGraphImmersion_areaDensity_ne_zero {c₀ ρB z₀ R : ℝ} (hρB : 0 < ρB)
    (hq : ∀ t ∈ Ioo 0 R, |nooQ c₀ ρB t| < 1) {x : Plane2} (hx : ‖x‖ < R) :
    areaDensity (nooGraphImmersion c₀ ρB z₀) x ≠ 0 := by
  by_cases h0 : x = 0
  · subst h0; rw [nooGraphImmersion_areaDensity_zero c₀ hρB z₀]; exact one_ne_zero
  · have hx' : 0 < ‖x‖ ∧ ‖x‖ < R := ⟨norm_pos_iff.mpr h0, hx⟩
    rw [nooGraphImmersion_areaDensity_eq hρB hq hx']
    exact div_ne_zero one_ne_zero (nooCosPsi_pos_of_abs_lt_one (hq ‖x‖ hx')).ne'

theorem nooGraphImmersion_unitNormal_eq {c₀ ρB z₀ R : ℝ} (hρB : 0 < ρB)
    (hq : ∀ t ∈ Ioo 0 R, |nooQ c₀ ρB t| < 1) {x : Plane2} (hx : 0 < ‖x‖ ∧ ‖x‖ < R) :
    unitNormal (nooGraphImmersion c₀ ρB z₀) x =
      space3Vec (-c₀ * nooLog ρB ‖x‖ * x 0) (-c₀ * nooLog ρB ‖x‖ * x 1)
        (nooCosPsi c₀ ρB ‖x‖) := by
  obtain ⟨u, hux, hu0⟩ := exists_polar_preimage (norm_pos_iff.mp hx.1)
  have hu : u 0 ∈ Ioo 0 R := by rwa [hu0]
  have hX_diff : DifferentiableAt ℝ (nooGraphImmersion c₀ ρB z₀) (polarToPlane u) :=
    ((nooGraphImmersion_contDiffAt_punctured hρB hq (by rwa [hux])).of_le
      (by norm_num)).differentiableAt one_ne_zero
  have hΦ_diff : DifferentiableAt ℝ polarToPlane u :=
    ((contDiff_polarToPlane 2).contDiffAt.of_le (by norm_num)).differentiableAt one_ne_zero
  have hdet : 0 < (jacobianMatrix polarToPlane u).det := by
    rw [det_jacobianMatrix_polarToPlane, hu0]; exact hx.1
  have hpb := pullback_unitNormal_eq hX_diff hΦ_diff hdet
  rw [hux] at hpb
  rw [← hpb, unitNormal_congr_eventuallyEq (pullback_axisym_near_polar hu.1)]
  have hcos : 0 < Real.cos (nooPsi c₀ ρB (u 0)) := by
    rw [cos_nooPsi]; exact nooCosPsi_pos_of_abs_lt_one (hq (u 0) hu)
  have hz : HasDerivAt (nooHeight c₀ ρB z₀) (Real.tan (nooPsi c₀ ρB (u 0))) (u 0) := by
    rw [tan_nooPsi (hq (u 0) hu).le]; exact hasDerivAt_nooHeight hρB hq hu
  rw [unitNormal_axisymImmersion hu.1 hz hcos, sin_nooPsi (hq (u 0) hu).le, cos_nooPsi,
    nooQ_def, hu0]
  have hx0 : x 0 = u 0 * Real.cos (u 1) := by
    simpa [polarToPlane_apply_zero] using congrArg (fun v : Plane2 ↦ v 0) hux.symm
  have hx1 : x 1 = u 0 * Real.sin (u 1) := by
    simpa [polarToPlane_apply_one] using congrArg (fun v : Plane2 ↦ v 1) hux.symm
  rw [hu0] at hx0 hx1
  rw [hx0, hx1]
  ext i
  fin_cases i <;> simp <;> ring

private lemma noo_polar_chart_witness {c₀ ρB z₀ R : ℝ} (hρB : 0 < ρB)
    (hq : ∀ t ∈ Ioo 0 R, |nooQ c₀ ρB t| < 1) {x : Plane2} (hx : 0 < ‖x‖ ∧ ‖x‖ < R) :
    ∃ u : Plane2, polarToPlane u = x ∧ u 0 = ‖x‖ ∧ u 0 ∈ Ioo 0 R ∧
      ContDiffAt ℝ 4 (nooGraphImmersion c₀ ρB z₀) (polarToPlane u) ∧
      ContDiffAt ℝ 4 polarToPlane u ∧
      areaDensity (nooGraphImmersion c₀ ρB z₀) (polarToPlane u) ≠ 0 ∧
      0 < (jacobianMatrix polarToPlane u).det := by
  obtain ⟨u, hux, hu0⟩ := exists_polar_preimage (norm_pos_iff.mp hx.1)
  have hu : u 0 ∈ Ioo 0 R := by rwa [hu0]
  have hX4 : ContDiffAt ℝ 4 (nooGraphImmersion c₀ ρB z₀) (polarToPlane u) :=
    nooGraphImmersion_contDiffAt_punctured hρB hq (by rwa [hux])
  have hΦ4 : ContDiffAt ℝ 4 polarToPlane u := (contDiff_polarToPlane 4).contDiffAt
  have hρne : areaDensity (nooGraphImmersion c₀ ρB z₀) (polarToPlane u) ≠ 0 := by
    rw [hux]; exact nooGraphImmersion_areaDensity_ne_zero hρB hq hx.2
  have hdet : 0 < (jacobianMatrix polarToPlane u).det := by
    rw [det_jacobianMatrix_polarToPlane, hu0]; exact hx.1
  exact ⟨u, hux, hu0, hu, hX4, hΦ4, hρne, hdet⟩

theorem nooGraphImmersion_twoMeanCurvature_eq {c₀ ρB z₀ R : ℝ} (hρB : 0 < ρB)
    (hq : ∀ t ∈ Ioo 0 R, |nooQ c₀ ρB t| < 1) {x : Plane2} (hx : 0 < ‖x‖ ∧ ‖x‖ < R) :
    twoMeanCurvature (nooGraphImmersion c₀ ρB z₀) x = c₀ * (2 * nooLog ρB ‖x‖ + 1) := by
  obtain ⟨u, hux, hu0, hu, hX4, hΦ4, hρne, hdet⟩ := noo_polar_chart_witness hρB hq hx
  have hpb := pullback_twoMeanCurvature_eq (hX4.of_le (by norm_num)) (hΦ4.of_le (by norm_num))
    hρne hdet
  rw [hux] at hpb
  rw [← hpb, twoMeanCurvature_congr_eventuallyEq (pullback_axisym_near_polar hu.1),
    noo_twoMeanCurvature hρB hq hu, hu0]

theorem nooGraphImmersion_gaussCurvature_eq {c₀ ρB z₀ R : ℝ} (hρB : 0 < ρB)
    (hq : ∀ t ∈ Ioo 0 R, |nooQ c₀ ρB t| < 1) {x : Plane2} (hx : 0 < ‖x‖ ∧ ‖x‖ < R) :
    gaussCurvature (nooGraphImmersion c₀ ρB z₀) x =
      c₀ ^ 2 * nooLog ρB ‖x‖ * (nooLog ρB ‖x‖ + 1) := by
  obtain ⟨u, hux, hu0, hu, hX4, hΦ4, hρne, hdet⟩ := noo_polar_chart_witness hρB hq hx
  have hpb := pullback_gaussCurvature_eq (hX4.of_le (by norm_num)) (hΦ4.of_le (by norm_num))
    hρne hdet
  rw [hux] at hpb
  rw [← hpb, gaussCurvature_congr_eventuallyEq (pullback_axisym_near_polar hu.1),
    noo_gaussCurvature hρB hq hu, hu0]

theorem nooGraphImmersion_secondFundNormSq_eq {c₀ ρB z₀ R : ℝ} (hρB : 0 < ρB)
    (hq : ∀ t ∈ Ioo 0 R, |nooQ c₀ ρB t| < 1) {x : Plane2} (hx : 0 < ‖x‖ ∧ ‖x‖ < R) :
    secondFundNormSq (nooGraphImmersion c₀ ρB z₀) x =
      c₀ ^ 2 * ((nooLog ρB ‖x‖ + 1) ^ 2 + nooLog ρB ‖x‖ ^ 2) := by
  obtain ⟨u, hux, hu0, hu, hX4, hΦ4, hρne, hdet⟩ := noo_polar_chart_witness hρB hq hx
  have hpb := pullback_secondFundNormSq_eq (hX4.of_le (by norm_num)) (hΦ4.of_le (by norm_num))
    hρne hdet
  rw [hux] at hpb
  rw [← hpb, secondFundNormSq_congr_eventuallyEq (pullback_axisym_near_polar hu.1),
    secondFundNormSq_def, noo_shapeMatrix_axisym hρB hq hu, Matrix.diagonal_mul_diagonal,
    Matrix.trace_diagonal, Fin.sum_univ_two, hu0]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

theorem nooGraphImmersion_laplaceBeltrami_twoMeanCurvature {c₀ ρB z₀ R : ℝ} (hρB : 0 < ρB)
    (hq : ∀ t ∈ Ioo 0 R, |nooQ c₀ ρB t| < 1) {x : Plane2} (hx : 0 < ‖x‖ ∧ ‖x‖ < R) :
    immersionLaplaceBeltrami (nooGraphImmersion c₀ ρB z₀)
        (twoMeanCurvature (nooGraphImmersion c₀ ρB z₀)) x =
      -2 * c₀ * gaussCurvature (nooGraphImmersion c₀ ρB z₀) x := by
  have h2H := nooGraphImmersion_twoMeanCurvature_eq (z₀ := z₀) hρB hq hx
  have hK := nooGraphImmersion_gaussCurvature_eq (z₀ := z₀) hρB hq hx
  obtain ⟨u, hux, _, hu, hX4, hΦ4, hρne, hdet⟩ := noo_polar_chart_witness hρB hq hx
  have hECH := pullback_eulerLagrangeCH_eq (c₀ := c₀) hX4 hΦ4 hρne hdet
  rw [hux] at hECH
  rw [eulerLagrangeCH_congr_eventuallyEq (pullback_axisym_near_polar hu.1),
    noo_eulerLagrangeCH_axisym_eq_zero hρB hq hu] at hECH
  rw [eulerLagrangeCH_def, meanCurvature_def, h2H, hK] at hECH
  rw [hK]
  linarith

theorem nooGraphImmersion_eulerLagrangeCH_eq_zero {c₀ ρB z₀ R : ℝ} (hρB : 0 < ρB)
    (hq : ∀ t ∈ Ioo 0 R, |nooQ c₀ ρB t| < 1) {x : Plane2} (hx : 0 < ‖x‖ ∧ ‖x‖ < R) :
    eulerLagrangeCH c₀ (nooGraphImmersion c₀ ρB z₀) x = 0 := by
  rw [eulerLagrangeCH_def, meanCurvature_def,
    nooGraphImmersion_laplaceBeltrami_twoMeanCurvature hρB hq hx,
    nooGraphImmersion_twoMeanCurvature_eq hρB hq hx,
    nooGraphImmersion_gaussCurvature_eq hρB hq hx]
  ring

end Papers.arxiv_2609_28278

