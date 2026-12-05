module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Zolman, Sajeda Mokbel, Samuel E.
   Otto, Steven L. Brunton, "Uncovering Extreme Event Mechanisms for Prediction and Control with
   Sensitivity-Balanced Projections", arXiv:2606.05618 (v1), https://arxiv.org/abs/2606.05618v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Papers.arxiv_2606_05618.Defs

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Coordinate Equivariance, LTI Gramians, Balanced Realization, and Randomized Gradients

This module formalizes the linear coordinate-transformation equivariance of CoBRAS, continuous-time
controllability and observability Gramians (infinite-horizon and finite-horizon), Moore's balanced
realization theorem for positive-definite Gramian pairs, and the unbiasedness of randomized
gradient covariance estimation from `arXiv:2606.05618v1` (Sections 1.2–1.3), all proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_05618.balancedInnerProduct_transform`, `cobrasPhi_transform`,
  `cobrasPsi_transform`, `cobrasProject_transform`, `cobrasReconstruct_transform`,
  `stateCovariance_transform`, `gradientCovariance_transform`, `fderiv_comp_linearMap`,
  `fderiv_comp_linearMap_apply`, `gradient_comp_linearMap`: coordinate-change invariance of the
  balanced inner-product matrix, covariance congruence laws matching Gramians, and contravariant
  Riesz gradient transformation under linear state reparameterization.
- `Papers.arxiv_2606_05618.ltiExp`, `controllabilityGramian`, `observabilityGramian`,
  `controllabilityGramianHorizon`, `observabilityGramianHorizon`: matrix exponential propagator and
  infinite- and finite-horizon LTI controllability and observability Gramians, together with
  symmetry, positive semidefiniteness, similarity transformation laws, and closed-form evaluation
  on Hurwitz scalar-damped systems `A = -c • 1` (`0 < c`).
- `Papers.arxiv_2606_05618.exists_balanced_transformation`: Moore's balanced realization theorem
  establishing an invertible coordinate transformation `T` and positive Hankel singular values `σ`
  simultaneously diagonalizing any pair of positive-definite Gramians `(W_c, W_o)`.
- `Papers.arxiv_2606_05618.fderiv_dotProduct_qoi_apply`, `fderiv_dotProduct_qoi`,
  `randomized_gradient_outer_expectation`, `randomized_gradientCovariance_unbiased`,
  `randomized_gradientCovariance_sub_expectation_zero`: adjoint Jacobian action for scalarized
  output maps `y ↦ ξ ⬝ᵥ Q y` and unbiasedness of empirical gradient covariance built from isotropic
  random probes.
- `Papers.arxiv_2606_05618.lti_balanced_realization_witness_fin_two`,
  `Papers.arxiv_2606_05618.randomized_gradient_witness_fin_two`: concrete `Fin 2` non-vacuity
  witnesses for infinite-horizon LTI Gramian balancing (`W_c ≠ W_o`) and probability-space
  randomized gradient covariance estimation.

## Source correspondence

- `arXiv:2606.05618v1`, Section 1.2 (`main.tex:269-288`, Eqs. (3a)–(3b)): `ltiExp`,
  `controllabilityGramian`, `observabilityGramian`, `controllabilityGramianHorizon`,
  `observabilityGramianHorizon`, `controllabilityGramian_transform`,
  `observabilityGramian_transform`, `exists_balanced_transformation`.
- `arXiv:2606.05618v1`, Section 1.3 (`main.tex:311-323`, Eq. (4)):
  `balancedInnerProduct_transform`, `cobrasPhi_transform`, `cobrasPsi_transform`,
  `cobrasProject_transform`, `cobrasReconstruct_transform`, `stateCovariance_transform`,
  `gradientCovariance_transform`, `fderiv_comp_linearMap`, `gradient_comp_linearMap`,
  `fderiv_dotProduct_qoi`, `randomized_gradient_outer_expectation`,
  `randomized_gradientCovariance_unbiased`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ENNReal

namespace Papers.arxiv_2606_05618

/-! ### 1. Coordinate Transformation Equivariance and Contravariant Gradients -/

section CoordinateTransform

/-- Coordinate invariance of `balancedInnerProduct` under invertible state transformation `x = T z`,
mapping state snapshots as `X ↦ T⁻¹ * X` and gradient snapshots contravariantly as `Y ↦ Tᵀ * Y`. -/
theorem balancedInnerProduct_transform {m n_g n_x : ℕ}
    (T : Matrix (Fin m) (Fin m) ℝ) (hT : IsUnit T.det)
    (Y : Matrix (Fin m) (Fin n_g) ℝ) (X : Matrix (Fin m) (Fin n_x) ℝ) :
    balancedInnerProduct (Tᵀ * Y) (T⁻¹ * X) = balancedInnerProduct Y X := by
  rw [balancedInnerProduct_def, balancedInnerProduct_def, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc T,
    Matrix.mul_nonsing_inv T hT, Matrix.one_mul]

/-- Equivariance of the CoBRAS trial mode matrix `cobrasPhi` under `X ↦ T⁻¹ * X`. -/
theorem cobrasPhi_transform {m n_x r : ℕ}
    (T : Matrix (Fin m) (Fin m) ℝ) (X : Matrix (Fin m) (Fin n_x) ℝ)
    (V_r : Matrix (Fin n_x) (Fin r) ℝ) (σ : Fin r → ℝ) :
    cobrasPhi (T⁻¹ * X) V_r σ = T⁻¹ * cobrasPhi X V_r σ := by
  simp only [cobrasPhi_def, Matrix.mul_assoc]

/-- Contravariant equivariance of the CoBRAS test mode matrix `cobrasPsi` under `Y ↦ Tᵀ * Y`. -/
theorem cobrasPsi_transform {m n_g r : ℕ}
    (T : Matrix (Fin m) (Fin m) ℝ) (Y : Matrix (Fin m) (Fin n_g) ℝ)
    (U_r : Matrix (Fin n_g) (Fin r) ℝ) (σ : Fin r → ℝ) :
    cobrasPsi (Tᵀ * Y) U_r σ = Tᵀ * cobrasPsi Y U_r σ := by
  simp only [cobrasPsi_def, Matrix.mul_assoc]

/-- Coordinate invariance of the reduced CoBRAS coordinates `cobrasProject` under invertible
change of state coordinates `x ↦ T⁻¹ *ᵥ x` and `Y ↦ Tᵀ * Y`. -/
theorem cobrasProject_transform {m n_g r : ℕ}
    (T : Matrix (Fin m) (Fin m) ℝ) (hT : IsUnit T.det)
    (Y : Matrix (Fin m) (Fin n_g) ℝ) (U_r : Matrix (Fin n_g) (Fin r) ℝ)
    (σ : Fin r → ℝ) (x : Fin m → ℝ) :
    cobrasProject (cobrasPsi (Tᵀ * Y) U_r σ) (T⁻¹ *ᵥ x) =
      cobrasProject (cobrasPsi Y U_r σ) x := by
  rw [cobrasPsi_transform, cobrasProject_def, cobrasProject_def, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.mulVec_mulVec, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv T hT, Matrix.mul_one]

/-- Equivariance of CoBRAS state reconstruction `cobrasReconstruct` under `X ↦ T⁻¹ * X`. -/
theorem cobrasReconstruct_transform {m n_x r : ℕ}
    (T : Matrix (Fin m) (Fin m) ℝ) (X : Matrix (Fin m) (Fin n_x) ℝ)
    (V_r : Matrix (Fin n_x) (Fin r) ℝ) (σ : Fin r → ℝ) (z : Fin r → ℝ) :
    cobrasReconstruct (cobrasPhi (T⁻¹ * X) V_r σ) z =
      T⁻¹ *ᵥ cobrasReconstruct (cobrasPhi X V_r σ) z := by
  rw [cobrasPhi_transform, cobrasReconstruct_def, cobrasReconstruct_def, Matrix.mulVec_mulVec]

/-- Congruence transformation of `stateCovariance` under `X ↦ T⁻¹ * X`, matching the
controllability Gramian transformation law. -/
theorem stateCovariance_transform {m n_x : ℕ}
    (T : Matrix (Fin m) (Fin m) ℝ) (X : Matrix (Fin m) (Fin n_x) ℝ) :
    stateCovariance (T⁻¹ * X) = T⁻¹ * stateCovariance X * (T⁻¹)ᵀ := by
  simp only [stateCovariance_def, Matrix.transpose_mul, Matrix.mul_assoc]

/-- Congruence transformation of `gradientCovariance` under `Y ↦ Tᵀ * Y`, matching the
observability Gramian transformation law. -/
theorem gradientCovariance_transform {m n_g : ℕ}
    (T : Matrix (Fin m) (Fin m) ℝ) (Y : Matrix (Fin m) (Fin n_g) ℝ) :
    gradientCovariance (Tᵀ * Y) = Tᵀ * gradientCovariance Y * T := by
  simp only [gradientCovariance_def, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mul_assoc]

/-- Chain rule for precomposing a differentiable map `f : (Fin m → ℝ) → E` with the linear
coordinate map `y ↦ T *ᵥ y`. -/
theorem fderiv_comp_linearMap {m k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (Fin m → ℝ) → E} (T : Matrix (Fin m) (Fin k) ℝ) {x : Fin k → ℝ}
    (hf : DifferentiableAt ℝ f (T *ᵥ x)) :
    fderiv ℝ (fun y ↦ f (T *ᵥ y)) x =
      (fderiv ℝ f (T *ᵥ x)).comp (Matrix.mulVecLin T).toContinuousLinearMap := by
  let L : (Fin k → ℝ) →L[ℝ] (Fin m → ℝ) := (Matrix.mulVecLin T).toContinuousLinearMap
  have hL : HasFDerivAt (fun y ↦ T *ᵥ y) L x := L.hasFDerivAt
  exact (hf.hasFDerivAt.comp x hL).fderiv

/-- Pointwise directional evaluation of `fderiv_comp_linearMap`. -/
theorem fderiv_comp_linearMap_apply {m k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (Fin m → ℝ) → E} (T : Matrix (Fin m) (Fin k) ℝ) {x : Fin k → ℝ}
    (hf : DifferentiableAt ℝ f (T *ᵥ x)) (v : Fin k → ℝ) :
    fderiv ℝ (fun y ↦ f (T *ᵥ y)) x v = fderiv ℝ f (T *ᵥ x) (T *ᵥ v) := by
  rw [fderiv_comp_linearMap T hf]
  rfl

/-- Contravariant transformation of the Euclidean Riesz gradient under linear state coordinates
`y ↦ T *ᵥ y`: if `g` represents `fderiv ℝ f (T *ᵥ x)` via `dotProduct g`, then `Tᵀ *ᵥ g`
represents `fderiv ℝ (fun y ↦ f (T *ᵥ y)) x`. -/
theorem gradient_comp_linearMap {m k : ℕ} {f : (Fin m → ℝ) → ℝ}
    (T : Matrix (Fin m) (Fin k) ℝ) {x : Fin k → ℝ} {g : Fin m → ℝ}
    (hf : DifferentiableAt ℝ f (T *ᵥ x))
    (hg : ∀ w : Fin m → ℝ, fderiv ℝ f (T *ᵥ x) w = dotProduct g w) (v : Fin k → ℝ) :
    fderiv ℝ (fun y ↦ f (T *ᵥ y)) x v = dotProduct (Tᵀ *ᵥ g) v := by
  rw [fderiv_comp_linearMap_apply T hf v, hg (T *ᵥ v), Matrix.mulVec_transpose,
    Matrix.dotProduct_mulVec]

end CoordinateTransform

/-! ### 2. Continuous-Time LTI Controllability and Observability Gramians -/

section LTIGramians

/-- Continuous-time LTI state-transition propagator `exp (t • A)` on `Matrix (Fin m) (Fin m) ℝ`. -/
noncomputable def ltiExp {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  NormedSpace.exp (t • A)

/-- Definitional expansion of `ltiExp`. -/
theorem ltiExp_def {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) :
    ltiExp A t = NormedSpace.exp (t • A) := rfl

@[simp, grind =]
theorem ltiExp_zero {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    ltiExp A 0 = 1 := by
  rw [ltiExp_def, zero_smul, NormedSpace.exp_zero]

/-- Transposing the matrix exponential propagator commutes with transposing the generator `A`. -/
theorem ltiExp_transpose {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) :
    (ltiExp A t)ᵀ = ltiExp Aᵀ t := by
  rw [ltiExp_def, ltiExp_def, ← Matrix.exp_transpose, Matrix.transpose_smul]

/-- Similarity conjugation of `ltiExp` by an invertible matrix `M` (`IsUnit M.det`). -/
theorem ltiExp_conj {m : ℕ} (M A : Matrix (Fin m) (Fin m) ℝ) (hM : IsUnit M.det) (t : ℝ) :
    ltiExp (M⁻¹ * A * M) t = M⁻¹ * ltiExp A t * M := by
  have hU : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr hM
  rw [ltiExp_def, ltiExp_def, ← Matrix.smul_mul, ← Matrix.mul_smul]
  exact Matrix.exp_conj' M (t • A) hU

/-- Continuity of `t ↦ ltiExp A t`. -/
theorem continuous_ltiExp {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    Continuous (ltiExp A) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_exp_smul_const A t).continuousAt

/-- Infinite-horizon continuous-time controllability Gramian
`∫ t in Set.Ioi 0, ltiExp A t * (B * Bᵀ) * (ltiExp A t)ᵀ`. -/
noncomputable def controllabilityGramian {m p : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin m) (Fin p) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), ltiExp A t * (B * Bᵀ) * (ltiExp A t)ᵀ

/-- Definitional expansion of `controllabilityGramian`. -/
theorem controllabilityGramian_def {m p : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin m) (Fin p) ℝ) :
    controllabilityGramian A B =
      ∫ t in Set.Ioi (0 : ℝ), ltiExp A t * (B * Bᵀ) * (ltiExp A t)ᵀ := rfl

/-- Infinite-horizon continuous-time observability Gramian
`∫ t in Set.Ioi 0, (ltiExp A t)ᵀ * (Cᵀ * C) * ltiExp A t`. -/
noncomputable def observabilityGramian {m q : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin q) (Fin m) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), (ltiExp A t)ᵀ * (Cᵀ * C) * ltiExp A t

/-- Definitional expansion of `observabilityGramian`. -/
theorem observabilityGramian_def {m q : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin q) (Fin m) ℝ) :
    observabilityGramian A C =
      ∫ t in Set.Ioi (0 : ℝ), (ltiExp A t)ᵀ * (Cᵀ * C) * ltiExp A t := rfl

/-- Exact duality identifying `observabilityGramian A C` with `controllabilityGramian Aᵀ Cᵀ`. -/
theorem observabilityGramian_eq_controllabilityGramian_transpose {m q : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin q) (Fin m) ℝ) :
    observabilityGramian A C = controllabilityGramian Aᵀ Cᵀ := by
  rw [observabilityGramian_def, controllabilityGramian_def]
  congr 1
  funext t
  simp only [← ltiExp_transpose, Matrix.transpose_transpose]

private noncomputable def matrixEntryCLM {m : ℕ} (i j : Fin m) :
    Matrix (Fin m) (Fin m) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private noncomputable def matrixQuadCLM {m : ℕ} (v : Fin m → ℝ) :
    Matrix (Fin m) (Fin m) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ v ⬝ᵥ (M *ᵥ v)
      map_add' := fun M₁ M₂ ↦ by rw [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun c M ↦ by
        simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, RingHom.id_apply] }

private noncomputable def matrixSandwichCLM {m : ℕ} (P Q : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin m) (Fin m) ℝ →L[ℝ] Matrix (Fin m) (Fin m) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun S ↦ P * S * Q
      map_add' := fun S₁ S₂ ↦ by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c S ↦ by
        simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }

/-- Entrywise Bochner integral formula for `controllabilityGramian` under `IntegrableOn`. -/
theorem controllabilityGramian_apply {m p : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin m) (Fin p) ℝ)
    (hint : MeasureTheory.IntegrableOn
      (fun t : ℝ ↦ ltiExp A t * (B * Bᵀ) * (ltiExp A t)ᵀ)
      (Set.Ioi (0 : ℝ)) MeasureTheory.volume)
    (i j : Fin m) :
    controllabilityGramian A B i j =
      ∫ t in Set.Ioi (0 : ℝ), (ltiExp A t * (B * Bᵀ) * (ltiExp A t)ᵀ) i j := by
  rw [controllabilityGramian_def]
  exact ((matrixEntryCLM i j).integral_comp_comm hint).symm

/-- Entrywise Bochner integral formula for `observabilityGramian` under `IntegrableOn`. -/
theorem observabilityGramian_apply {m q : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin q) (Fin m) ℝ)
    (hint : MeasureTheory.IntegrableOn
      (fun t : ℝ ↦ (ltiExp A t)ᵀ * (Cᵀ * C) * ltiExp A t)
      (Set.Ioi (0 : ℝ)) MeasureTheory.volume)
    (i j : Fin m) :
    observabilityGramian A C i j =
      ∫ t in Set.Ioi (0 : ℝ), ((ltiExp A t)ᵀ * (Cᵀ * C) * ltiExp A t) i j := by
  rw [observabilityGramian_def]
  exact ((matrixEntryCLM i j).integral_comp_comm hint).symm

/-- Symmetry of the infinite-horizon controllability Gramian. -/
theorem controllabilityGramian_isSymm {m p : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin m) (Fin p) ℝ) :
    (controllabilityGramian A B).IsSymm := by
  let trCLE : Matrix (Fin m) (Fin m) ℝ ≃L[ℝ] Matrix (Fin m) (Fin m) ℝ :=
    (Matrix.transposeLinearEquiv (Fin m) (Fin m) ℝ ℝ).toContinuousLinearEquiv
  rw [Matrix.IsSymm, controllabilityGramian_def]
  change trCLE (∫ t in Set.Ioi (0 : ℝ), ltiExp A t * (B * Bᵀ) * (ltiExp A t)ᵀ) = _
  rw [← trCLE.integral_comp_comm]
  congr 1
  funext t
  change (ltiExp A t * (B * Bᵀ) * (ltiExp A t)ᵀ)ᵀ = _
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

/-- Symmetry of the infinite-horizon observability Gramian. -/
theorem observabilityGramian_isSymm {m q : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin q) (Fin m) ℝ) :
    (observabilityGramian A C).IsSymm := by
  rw [observabilityGramian_eq_controllabilityGramian_transpose]
  exact controllabilityGramian_isSymm Aᵀ Cᵀ

private lemma controllability_integrand_quad_nonneg {m p : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin m) (Fin p) ℝ) (t : ℝ) (v : Fin m → ℝ) :
    0 ≤ v ⬝ᵥ ((ltiExp A t * (B * Bᵀ) * (ltiExp A t)ᵀ) *ᵥ v) := by
  have hfac : ltiExp A t * (B * Bᵀ) * (ltiExp A t)ᵀ = stateCovariance (ltiExp A t * B) := by
    simp only [stateCovariance_def, Matrix.transpose_mul, Matrix.mul_assoc]
  rw [hfac]
  simpa only [star_trivial] using
    (Matrix.posSemidef_iff_dotProduct_mulVec.mp (stateCovariance_posSemidef (ltiExp A t * B))).2 v

/-- Positive semidefiniteness of `controllabilityGramian A B` under Bochner integrability on
`Set.Ioi 0`. -/
theorem controllabilityGramian_posSemidef {m p : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin m) (Fin p) ℝ)
    (hint : MeasureTheory.IntegrableOn
      (fun t : ℝ ↦ ltiExp A t * (B * Bᵀ) * (ltiExp A t)ᵀ)
      (Set.Ioi (0 : ℝ)) MeasureTheory.volume) :
    (controllabilityGramian A B).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (controllabilityGramian_isSymm A B), fun v ↦ ?_⟩
  rw [star_trivial, controllabilityGramian_def]
  change 0 ≤ matrixQuadCLM v (∫ t in Set.Ioi (0 : ℝ), ltiExp A t * (B * Bᵀ) * (ltiExp A t)ᵀ)
  rw [← (matrixQuadCLM v).integral_comp_comm hint]
  exact MeasureTheory.integral_nonneg fun t ↦ controllability_integrand_quad_nonneg A B t v

/-- Positive semidefiniteness of `observabilityGramian A C` under Bochner integrability on
`Set.Ioi 0`. -/
theorem observabilityGramian_posSemidef {m q : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin q) (Fin m) ℝ)
    (hint : MeasureTheory.IntegrableOn
      (fun t : ℝ ↦ (ltiExp A t)ᵀ * (Cᵀ * C) * ltiExp A t)
      (Set.Ioi (0 : ℝ)) MeasureTheory.volume) :
    (observabilityGramian A C).PosSemidef := by
  rw [observabilityGramian_eq_controllabilityGramian_transpose]
  refine controllabilityGramian_posSemidef Aᵀ Cᵀ ?_
  simpa only [← ltiExp_transpose, Matrix.transpose_transpose] using hint

private lemma controllability_integrand_conj {m p : ℕ}
    (M A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin m) (Fin p) ℝ)
    (hM : IsUnit M.det) (t : ℝ) :
    ltiExp (M⁻¹ * A * M) t * ((M⁻¹ * B) * (M⁻¹ * B)ᵀ) * (ltiExp (M⁻¹ * A * M) t)ᵀ =
      M⁻¹ * (ltiExp A t * (B * Bᵀ) * (ltiExp A t)ᵀ) * (M⁻¹)ᵀ := by
  have hMM : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hM
  have hMMt : (M⁻¹)ᵀ * Mᵀ = 1 := by
    rw [← Matrix.transpose_mul, hMM, Matrix.transpose_one]
  rw [ltiExp_conj M A hM t]
  calc (M⁻¹ * ltiExp A t * M) * ((M⁻¹ * B) * (M⁻¹ * B)ᵀ) * (M⁻¹ * ltiExp A t * M)ᵀ
      = M⁻¹ * ltiExp A t * (M * M⁻¹) * B * Bᵀ * ((M⁻¹)ᵀ * Mᵀ) * (ltiExp A t)ᵀ * (M⁻¹)ᵀ := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = M⁻¹ * (ltiExp A t * (B * Bᵀ) * (ltiExp A t)ᵀ) * (M⁻¹)ᵀ := by
          rw [hMM, hMMt, Matrix.mul_one, Matrix.mul_one]
          simp only [Matrix.mul_assoc]

private lemma observability_integrand_conj {m q : ℕ}
    (M A : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin q) (Fin m) ℝ)
    (hM : IsUnit M.det) (t : ℝ) :
    (ltiExp (M⁻¹ * A * M) t)ᵀ * ((C * M)ᵀ * (C * M)) * ltiExp (M⁻¹ * A * M) t =
      Mᵀ * ((ltiExp A t)ᵀ * (Cᵀ * C) * ltiExp A t) * M := by
  have hMM : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hM
  have hMMt : (M⁻¹)ᵀ * Mᵀ = 1 := by
    rw [← Matrix.transpose_mul, hMM, Matrix.transpose_one]
  rw [ltiExp_conj M A hM t]
  calc (M⁻¹ * ltiExp A t * M)ᵀ * ((C * M)ᵀ * (C * M)) * (M⁻¹ * ltiExp A t * M)
      = Mᵀ * (ltiExp A t)ᵀ * ((M⁻¹)ᵀ * Mᵀ) * Cᵀ * C * (M * M⁻¹) * ltiExp A t * M := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = Mᵀ * ((ltiExp A t)ᵀ * (Cᵀ * C) * ltiExp A t) * M := by
          rw [hMMt, hMM, Matrix.mul_one, Matrix.mul_one]
          simp only [Matrix.mul_assoc]

/-- Similarity transformation of `controllabilityGramian` under state coordinate change `x = M z`
(`A ↦ M⁻¹ * A * M`, `B ↦ M⁻¹ * B`). -/
theorem controllabilityGramian_transform {m p : ℕ}
    (M A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin m) (Fin p) ℝ)
    (hM : IsUnit M.det)
    (hint : MeasureTheory.IntegrableOn
      (fun t : ℝ ↦ ltiExp A t * (B * Bᵀ) * (ltiExp A t)ᵀ)
      (Set.Ioi (0 : ℝ)) MeasureTheory.volume) :
    controllabilityGramian (M⁻¹ * A * M) (M⁻¹ * B) =
      M⁻¹ * controllabilityGramian A B * (M⁻¹)ᵀ := by
  rw [controllabilityGramian_def, controllabilityGramian_def]
  simp_rw [controllability_integrand_conj M A B hM]
  exact (matrixSandwichCLM M⁻¹ (M⁻¹)ᵀ).integral_comp_comm hint

/-- Similarity transformation of `observabilityGramian` under state coordinate change `x = M z`
(`A ↦ M⁻¹ * A * M`, `C ↦ C * M`). -/
theorem observabilityGramian_transform {m q : ℕ}
    (M A : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin q) (Fin m) ℝ)
    (hM : IsUnit M.det)
    (hint : MeasureTheory.IntegrableOn
      (fun t : ℝ ↦ (ltiExp A t)ᵀ * (Cᵀ * C) * ltiExp A t)
      (Set.Ioi (0 : ℝ)) MeasureTheory.volume) :
    observabilityGramian (M⁻¹ * A * M) (C * M) =
      Mᵀ * observabilityGramian A C * M := by
  rw [observabilityGramian_def, observabilityGramian_def]
  simp_rw [observability_integrand_conj M A C hM]
  exact (matrixSandwichCLM Mᵀ M).integral_comp_comm hint

/-- Matrix exponential propagator for the Hurwitz scalar-damped generator `-(c : ℝ) • 1`. -/
theorem ltiExp_neg_smul_one {m : ℕ} (c t : ℝ) :
    ltiExp (-(c : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ)) t = Real.exp (-c * t) • 1 := by
  have hdiag : t • (-(c : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ)) =
      Matrix.diagonal (fun _ : Fin m ↦ -c * t) := by
    ext i j
    by_cases hij : i = j <;> simp [hij, mul_comm]
  rw [ltiExp_def, hdiag, Matrix.exp_diagonal, Pi.exp_def, ← Real.exp_eq_exp_ℝ]
  ext i j
  by_cases hij : i = j <;> simp [hij]

private lemma controllability_integrand_neg_smul_one {m p : ℕ}
    (c : ℝ) (B : Matrix (Fin m) (Fin p) ℝ) (t : ℝ) :
    ltiExp (-(c : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ)) t * (B * Bᵀ) *
        (ltiExp (-(c : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ)) t)ᵀ =
      Real.exp ((-2 * c) * t) • (B * Bᵀ) := by
  rw [ltiExp_neg_smul_one, Matrix.transpose_smul, Matrix.transpose_one,
    Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, ← Real.exp_add]
  congr 2
  ring

/-- Bochner integrability of the controllability Gramian integrand on `Set.Ioi 0` for
`A = -(c : ℝ) • 1` with `0 < c`. -/
theorem integrableOn_controllability_neg_smul_one {m p : ℕ}
    {c : ℝ} (hc : 0 < c) (B : Matrix (Fin m) (Fin p) ℝ) :
    MeasureTheory.IntegrableOn
      (fun t : ℝ ↦ ltiExp (-(c : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ)) t * (B * Bᵀ) *
        (ltiExp (-(c : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ)) t)ᵀ)
      (Set.Ioi (0 : ℝ)) MeasureTheory.volume := by
  simp_rw [controllability_integrand_neg_smul_one]
  exact (integrableOn_exp_mul_Ioi (by linarith : -2 * c < 0) 0).smul_const (B * Bᵀ)

/-- Bochner integrability of the observability Gramian integrand on `Set.Ioi 0` for
`A = -(c : ℝ) • 1` with `0 < c`. -/
theorem integrableOn_observability_neg_smul_one {m q : ℕ}
    {c : ℝ} (hc : 0 < c) (C : Matrix (Fin q) (Fin m) ℝ) :
    MeasureTheory.IntegrableOn
      (fun t : ℝ ↦ (ltiExp (-(c : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ)) t)ᵀ * (Cᵀ * C) *
        ltiExp (-(c : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ)) t)
      (Set.Ioi (0 : ℝ)) MeasureTheory.volume := by
  have htr : (-(c : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ))ᵀ = -(c : ℝ) • 1 := by
    rw [Matrix.transpose_smul, Matrix.transpose_one]
  have hfun :
      (fun t : ℝ ↦ (ltiExp (-(c : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ)) t)ᵀ * (Cᵀ * C) *
          ltiExp (-(c : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ)) t) =
        fun t : ℝ ↦ ltiExp (-(c : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ)) t * (Cᵀ * (Cᵀ)ᵀ) *
          (ltiExp (-(c : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ)) t)ᵀ := by
    funext t
    rw [ltiExp_transpose, htr, Matrix.transpose_transpose]
  rw [hfun]
  exact integrableOn_controllability_neg_smul_one hc Cᵀ

/-- Exact closed-form evaluation `controllabilityGramian (-(c : ℝ) • 1) B = (2 * c)⁻¹ • (B * Bᵀ)`
for `0 < c`. -/
theorem controllabilityGramian_neg_smul_one {m p : ℕ}
    {c : ℝ} (hc : 0 < c) (B : Matrix (Fin m) (Fin p) ℝ) :
    controllabilityGramian (-(c : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ)) B =
      (2 * c)⁻¹ • (B * Bᵀ) := by
  rw [controllabilityGramian_def]
  simp_rw [controllability_integrand_neg_smul_one]
  rw [integral_smul_const, integral_exp_mul_Ioi (by linarith : -2 * c < 0) 0]
  congr 1
  rw [mul_zero, Real.exp_zero]
  have hc2 : 2 * c ≠ 0 := by positivity
  field_simp [hc2]

/-- Exact closed-form evaluation `observabilityGramian (-(c : ℝ) • 1) C = (2 * c)⁻¹ • (Cᵀ * C)`
for `0 < c`. -/
theorem observabilityGramian_neg_smul_one {m q : ℕ}
    {c : ℝ} (hc : 0 < c) (C : Matrix (Fin q) (Fin m) ℝ) :
    observabilityGramian (-(c : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ)) C =
      (2 * c)⁻¹ • (Cᵀ * C) := by
  have htr : (-(c : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ))ᵀ = -(c : ℝ) • 1 := by
    rw [Matrix.transpose_smul, Matrix.transpose_one]
  rw [observabilityGramian_eq_controllabilityGramian_transpose, htr,
    controllabilityGramian_neg_smul_one hc Cᵀ, Matrix.transpose_transpose]

/-- Finite-horizon continuous-time controllability Gramian over `[0, T]`. -/
noncomputable def controllabilityGramianHorizon {m p : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin m) (Fin p) ℝ) (T : ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  ∫ t in (0 : ℝ)..T, ltiExp A t * (B * Bᵀ) * (ltiExp A t)ᵀ

/-- Definitional expansion of `controllabilityGramianHorizon`. -/
theorem controllabilityGramianHorizon_def {m p : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin m) (Fin p) ℝ) (T : ℝ) :
    controllabilityGramianHorizon A B T =
      ∫ t in (0 : ℝ)..T, ltiExp A t * (B * Bᵀ) * (ltiExp A t)ᵀ := rfl

private lemma continuous_controllability_integrand {m p : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin m) (Fin p) ℝ) :
    Continuous (fun t : ℝ ↦ ltiExp A t * (B * Bᵀ) * (ltiExp A t)ᵀ) := by
  have htr : Continuous (fun t : ℝ ↦ (ltiExp A t)ᵀ) := by
    simpa only [ltiExp_transpose] using continuous_ltiExp Aᵀ
  exact ((continuous_ltiExp A).mul continuous_const).mul htr

@[simp, grind =]
theorem controllabilityGramianHorizon_apply {m p : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin m) (Fin p) ℝ) (T : ℝ) (i j : Fin m) :
    controllabilityGramianHorizon A B T i j =
      ∫ t in (0 : ℝ)..T, (ltiExp A t * (B * Bᵀ) * (ltiExp A t)ᵀ) i j := by
  have hint :=
    (continuous_controllability_integrand A B).intervalIntegrable (μ := MeasureTheory.volume) 0 T
  rw [controllabilityGramianHorizon_def]
  exact ((matrixEntryCLM i j).intervalIntegral_comp_comm hint).symm

/-- Finite-horizon continuous-time observability Gramian over `[0, T]`. -/
noncomputable def observabilityGramianHorizon {m q : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin q) (Fin m) ℝ) (T : ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  ∫ t in (0 : ℝ)..T, (ltiExp A t)ᵀ * (Cᵀ * C) * ltiExp A t

/-- Definitional expansion of `observabilityGramianHorizon`. -/
theorem observabilityGramianHorizon_def {m q : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin q) (Fin m) ℝ) (T : ℝ) :
    observabilityGramianHorizon A C T =
      ∫ t in (0 : ℝ)..T, (ltiExp A t)ᵀ * (Cᵀ * C) * ltiExp A t := rfl

/-- Duality identifying `observabilityGramianHorizon A C T` with
`controllabilityGramianHorizon Aᵀ Cᵀ T`. -/
theorem observabilityGramianHorizon_eq_controllabilityGramianHorizon_transpose {m q : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin q) (Fin m) ℝ) (T : ℝ) :
    observabilityGramianHorizon A C T = controllabilityGramianHorizon Aᵀ Cᵀ T := by
  rw [observabilityGramianHorizon_def, controllabilityGramianHorizon_def]
  congr 1
  funext t
  simp only [← ltiExp_transpose, Matrix.transpose_transpose]

@[simp, grind =]
theorem observabilityGramianHorizon_apply {m q : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin q) (Fin m) ℝ) (T : ℝ) (i j : Fin m) :
    observabilityGramianHorizon A C T i j =
      ∫ t in (0 : ℝ)..T, ((ltiExp A t)ᵀ * (Cᵀ * C) * ltiExp A t) i j := by
  rw [observabilityGramianHorizon_eq_controllabilityGramianHorizon_transpose,
    controllabilityGramianHorizon_apply]
  congr 1
  funext t
  simp only [← ltiExp_transpose, Matrix.transpose_transpose]

/-- Symmetry of the finite-horizon controllability Gramian. -/
theorem controllabilityGramianHorizon_isSymm {m p : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin m) (Fin p) ℝ) (T : ℝ) :
    (controllabilityGramianHorizon A B T).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, controllabilityGramianHorizon_apply,
    controllabilityGramianHorizon_apply]
  congr 1
  funext t
  have hsym : (ltiExp A t * (B * Bᵀ) * (ltiExp A t)ᵀ)ᵀ =
      ltiExp A t * (B * Bᵀ) * (ltiExp A t)ᵀ := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  exact congrFun (congrFun hsym i) j

/-- Symmetry of the finite-horizon observability Gramian. -/
theorem observabilityGramianHorizon_isSymm {m q : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin q) (Fin m) ℝ) (T : ℝ) :
    (observabilityGramianHorizon A C T).IsSymm := by
  rw [observabilityGramianHorizon_eq_controllabilityGramianHorizon_transpose]
  exact controllabilityGramianHorizon_isSymm Aᵀ Cᵀ T

/-- Positive semidefiniteness of `controllabilityGramianHorizon A B T` for `0 ≤ T`. -/
theorem controllabilityGramianHorizon_posSemidef {m p : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin m) (Fin p) ℝ) {T : ℝ} (hT : 0 ≤ T) :
    (controllabilityGramianHorizon A B T).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (controllabilityGramianHorizon_isSymm A B T),
    fun v ↦ ?_⟩
  rw [star_trivial, controllabilityGramianHorizon_def]
  have hint :=
    (continuous_controllability_integrand A B).intervalIntegrable (μ := MeasureTheory.volume) 0 T
  change 0 ≤ matrixQuadCLM v (∫ t in (0 : ℝ)..T, ltiExp A t * (B * Bᵀ) * (ltiExp A t)ᵀ)
  rw [← (matrixQuadCLM v).intervalIntegral_comp_comm hint]
  exact intervalIntegral.integral_nonneg hT fun t _ ↦
    controllability_integrand_quad_nonneg A B t v

/-- Positive semidefiniteness of `observabilityGramianHorizon A C T` for `0 ≤ T`. -/
theorem observabilityGramianHorizon_posSemidef {m q : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin q) (Fin m) ℝ) {T : ℝ} (hT : 0 ≤ T) :
    (observabilityGramianHorizon A C T).PosSemidef := by
  rw [observabilityGramianHorizon_eq_controllabilityGramianHorizon_transpose]
  exact controllabilityGramianHorizon_posSemidef Aᵀ Cᵀ hT

/-- Similarity transformation of `controllabilityGramianHorizon` under `A ↦ M⁻¹ * A * M` and
`B ↦ M⁻¹ * B` (`IsUnit M.det`). -/
theorem controllabilityGramianHorizon_transform {m p : ℕ}
    (M A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin m) (Fin p) ℝ)
    (hM : IsUnit M.det) (T : ℝ) :
    controllabilityGramianHorizon (M⁻¹ * A * M) (M⁻¹ * B) T =
      M⁻¹ * controllabilityGramianHorizon A B T * (M⁻¹)ᵀ := by
  have hint :=
    (continuous_controllability_integrand A B).intervalIntegrable (μ := MeasureTheory.volume) 0 T
  rw [controllabilityGramianHorizon_def, controllabilityGramianHorizon_def]
  simp_rw [controllability_integrand_conj M A B hM]
  exact (matrixSandwichCLM M⁻¹ (M⁻¹)ᵀ).intervalIntegral_comp_comm hint

/-- Similarity transformation of `observabilityGramianHorizon` under `A ↦ M⁻¹ * A * M` and
`C ↦ C * M` (`IsUnit M.det`). -/
theorem observabilityGramianHorizon_transform {m q : ℕ}
    (M A : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin q) (Fin m) ℝ)
    (hM : IsUnit M.det) (T : ℝ) :
    observabilityGramianHorizon (M⁻¹ * A * M) (C * M) T =
      Mᵀ * observabilityGramianHorizon A C T * M := by
  have hcont : Continuous (fun t : ℝ ↦ (ltiExp A t)ᵀ * (Cᵀ * C) * ltiExp A t) := by
    simpa only [← ltiExp_transpose, Matrix.transpose_transpose] using
      continuous_controllability_integrand Aᵀ Cᵀ
  have hint := hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 T
  rw [observabilityGramianHorizon_def, observabilityGramianHorizon_def]
  simp_rw [observability_integrand_conj M A C hM]
  exact (matrixSandwichCLM Mᵀ M).intervalIntegral_comp_comm hint

end LTIGramians

/-! ### 3. Moore's Balanced Realization Theorem -/

section BalancedRealization

/-- **Moore's balanced realization theorem**: for any pair of symmetric positive-definite matrices
`W_c` and `W_o` on `ℝ^m`, there exist an invertible balancing transformation `T` (`IsUnit T.det`)
and strictly positive Hankel singular values `σ : Fin m → ℝ` simultaneously diagonalizing `W_c` and
`W_o` via `T⁻¹ * W_c * (T⁻¹)ᵀ = Matrix.diagonal σ` and `Tᵀ * W_o * T = Matrix.diagonal σ`. -/
theorem exists_balanced_transformation {m : ℕ}
    (W_c W_o : Matrix (Fin m) (Fin m) ℝ) (hWc : W_c.PosDef) (hWo : W_o.PosDef) :
    ∃ (T : Matrix (Fin m) (Fin m) ℝ) (σ : Fin m → ℝ),
      IsUnit T.det ∧ (∀ i, 0 < σ i) ∧
      T⁻¹ * W_c * (T⁻¹)ᵀ = Matrix.diagonal σ ∧
      Tᵀ * W_o * T = Matrix.diagonal σ := by
  have hHc : W_c.IsHermitian := hWc.isHermitian
  set Uc : Matrix (Fin m) (Fin m) ℝ := (hHc.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)
  set dc : Fin m → ℝ := hHc.eigenvalues
  have hdc_pos : ∀ i, 0 < dc i := fun i ↦ hWc.eigenvalues_pos i
  have hUc_left : Ucᵀ * Uc = 1 := by
    simpa [Uc, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hHc.eigenvectorUnitary
  have hWc_spec : W_c = Uc * Matrix.diagonal dc * Ucᵀ := by
    simpa [Uc, dc, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hHc.spectral_theorem
  set Lc : Matrix (Fin m) (Fin m) ℝ := Uc * Matrix.diagonal (fun i ↦ Real.sqrt (dc i))
  set Lc_inv : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal (fun i ↦ (Real.sqrt (dc i))⁻¹) * Ucᵀ
  have hLc_left : Lc_inv * Lc = 1 := by
    calc Lc_inv * Lc
        = Matrix.diagonal (fun i ↦ (Real.sqrt (dc i))⁻¹) * (Ucᵀ * Uc) *
            Matrix.diagonal (fun i ↦ Real.sqrt (dc i)) := by
          simp only [Lc, Lc_inv, Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i ↦ (Real.sqrt (dc i))⁻¹) *
            Matrix.diagonal (fun i ↦ Real.sqrt (dc i)) := by rw [hUc_left, Matrix.mul_one]
      _ = 1 := by
          rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
          congr 1; funext i
          exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (hdc_pos i)).ne'
  have hLc_Wc : Lc * Lcᵀ = W_c := by
    calc Lc * Lcᵀ
        = Uc * (Matrix.diagonal (fun i ↦ Real.sqrt (dc i)) *
            Matrix.diagonal (fun i ↦ Real.sqrt (dc i))) * Ucᵀ := by
          simp only [Lc, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
      _ = Uc * Matrix.diagonal dc * Ucᵀ := by
          congr 2
          rw [Matrix.diagonal_mul_diagonal]
          congr 1; funext i
          exact Real.mul_self_sqrt (hdc_pos i).le
      _ = W_c := hWc_spec.symm
  have hLc_white : Lc_inv * W_c * Lc_invᵀ = 1 := by
    calc Lc_inv * W_c * Lc_invᵀ
        = (Lc_inv * Lc) * (Lc_inv * Lc)ᵀ := by
            rw [← hLc_Wc]
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hLc_left, Matrix.transpose_one, Matrix.mul_one]
  set M : Matrix (Fin m) (Fin m) ℝ := Lcᵀ * W_o * Lc
  have hM_pos : M.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v hv ↦ ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      have hWo_sym : W_oᵀ = W_o := by
        simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
          hWo.isHermitian
      simp only [M, Matrix.transpose_mul, Matrix.transpose_transpose, hWo_sym, Matrix.mul_assoc]
    · have hLv_ne : Lc *ᵥ v ≠ 0 := by
        intro hzero
        have hv0 : v = 0 := by
          calc v = (1 : Matrix (Fin m) (Fin m) ℝ) *ᵥ v := (Matrix.one_mulVec v).symm
            _ = (Lc_inv * Lc) *ᵥ v := by rw [hLc_left]
            _ = Lc_inv *ᵥ (Lc *ᵥ v) := (Matrix.mulVec_mulVec v Lc_inv Lc).symm
            _ = 0 := by rw [hzero, Matrix.mulVec_zero]
        exact hv hv0
      have hquad : star v ⬝ᵥ (M *ᵥ v) = star (Lc *ᵥ v) ⬝ᵥ (W_o *ᵥ (Lc *ᵥ v)) := by
        simp only [M, star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          Matrix.vecMul_transpose]
      rw [hquad]
      exact (Matrix.posDef_iff_dotProduct_mulVec.mp hWo).2 hLv_ne
  have hHM : M.IsHermitian := hM_pos.isHermitian
  set Uo : Matrix (Fin m) (Fin m) ℝ := (hHM.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)
  set μ : Fin m → ℝ := hHM.eigenvalues
  have hμ_pos : ∀ i, 0 < μ i := fun i ↦ hM_pos.eigenvalues_pos i
  have hUo_left : Uoᵀ * Uo = 1 := by
    simpa [Uo, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hHM.eigenvectorUnitary
  have hM_diag : Uoᵀ * M * Uo = Matrix.diagonal μ := by
    simpa [Uo, μ, Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose] using
      hHM.conjStarAlgAut_star_eigenvectorUnitary
  set σ : Fin m → ℝ := fun i ↦ Real.sqrt (μ i)
  have hσ_pos : ∀ i, 0 < σ i := fun i ↦ Real.sqrt_pos.mpr (hμ_pos i)
  set D_pos : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal (fun i ↦ Real.sqrt (σ i))
  set D_neg : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal (fun i ↦ (Real.sqrt (σ i))⁻¹)
  set T : Matrix (Fin m) (Fin m) ℝ := Lc * Uo * D_neg
  set T_inv : Matrix (Fin m) (Fin m) ℝ := D_pos * Uoᵀ * Lc_inv
  have hD_mul : D_pos * D_neg = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext i
    exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (hσ_pos i)).ne'
  have hT_left : T_inv * T = 1 := by
    calc T_inv * T
        = D_pos * Uoᵀ * (Lc_inv * Lc) * Uo * D_neg := by
            simp only [T, T_inv, Matrix.mul_assoc]
      _ = D_pos * (Uoᵀ * Uo) * D_neg := by
            rw [hLc_left, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = D_pos * D_neg := by rw [hUo_left, Matrix.mul_one]
      _ = 1 := hD_mul
  have hT_det : IsUnit T.det := Matrix.isUnit_det_of_left_inverse hT_left
  have hT_inv_eq : T⁻¹ = T_inv := Matrix.inv_eq_left_inv hT_left
  refine ⟨T, σ, hT_det, hσ_pos, ?_, ?_⟩
  · rw [hT_inv_eq]
    calc T_inv * W_c * T_invᵀ
        = D_pos * Uoᵀ * (Lc_inv * W_c * Lc_invᵀ) * Uo * D_pos := by
            simp only [T_inv, D_pos, Matrix.transpose_mul, Matrix.transpose_transpose,
              Matrix.diagonal_transpose, Matrix.mul_assoc]
      _ = D_pos * (Uoᵀ * Uo) * D_pos := by
            rw [hLc_white, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = D_pos * D_pos := by rw [hUo_left, Matrix.mul_one]
      _ = Matrix.diagonal σ := by
            simp only [D_pos, Matrix.diagonal_mul_diagonal]
            congr 1; funext i
            exact Real.mul_self_sqrt (hσ_pos i).le
  · calc Tᵀ * W_o * T
        = D_neg * (Uoᵀ * (Lcᵀ * W_o * Lc) * Uo) * D_neg := by
            simp only [T, D_neg, Matrix.transpose_mul, Matrix.diagonal_transpose,
              Matrix.mul_assoc]
      _ = D_neg * Matrix.diagonal μ * D_neg := by rw [hM_diag]
      _ = Matrix.diagonal σ := by
            simp only [D_neg, Matrix.diagonal_mul_diagonal]
            congr 1; funext i
            have hs_ne : Real.sqrt (σ i) ≠ 0 := (Real.sqrt_pos.mpr (hσ_pos i)).ne'
            have hμ_eq : μ i = σ i * σ i := (Real.mul_self_sqrt (hμ_pos i).le).symm
            have h1 : (Real.sqrt (σ i))⁻¹ * σ i * (Real.sqrt (σ i))⁻¹ = 1 := by
              have hsq : σ i = Real.sqrt (σ i) * Real.sqrt (σ i) :=
                (Real.mul_self_sqrt (hσ_pos i).le).symm
              calc (Real.sqrt (σ i))⁻¹ * σ i * (Real.sqrt (σ i))⁻¹
                  = (Real.sqrt (σ i))⁻¹ * (Real.sqrt (σ i) * Real.sqrt (σ i)) *
                      (Real.sqrt (σ i))⁻¹ :=
                      congrArg (fun x ↦ (Real.sqrt (σ i))⁻¹ * x * (Real.sqrt (σ i))⁻¹) hsq
                _ = 1 := by field_simp [hs_ne]
            calc (Real.sqrt (σ i))⁻¹ * μ i * (Real.sqrt (σ i))⁻¹
                = ((Real.sqrt (σ i))⁻¹ * σ i * (Real.sqrt (σ i))⁻¹) * σ i := by
                    rw [hμ_eq]; ring
              _ = σ i := by rw [h1, one_mul]

end BalancedRealization

/-! ### 4. Randomized Gradient Sampling and Empirical Covariance Unbiasedness -/

section RandomizedGradients

/-- Adjoint Jacobian identity for scalarized output maps `y ↦ dotProduct ξ (Q y)`: if `Q` is
differentiable at `x` with Jacobian `J` (`∀ v, fderiv ℝ Q x v = J *ᵥ v`), then the directional
derivative along `v` equals `dotProduct (Jᵀ *ᵥ ξ) v`. -/
theorem fderiv_dotProduct_qoi_apply {m n : ℕ}
    {Q : (Fin m → ℝ) → (Fin n → ℝ)} {x : Fin m → ℝ}
    (J : Matrix (Fin n) (Fin m) ℝ) (ξ : Fin n → ℝ)
    (hQ : DifferentiableAt ℝ Q x)
    (hJ : ∀ v : Fin m → ℝ, fderiv ℝ Q x v = J *ᵥ v) (v : Fin m → ℝ) :
    fderiv ℝ (fun y ↦ dotProduct ξ (Q y)) x v = dotProduct (Jᵀ *ᵥ ξ) v := by
  let Lξ : (Fin n → ℝ) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun w ↦ dotProduct ξ w
        map_add' := fun w₁ w₂ ↦ dotProduct_add ξ w₁ w₂
        map_smul' := fun c w ↦ by simp only [dotProduct_smul, smul_eq_mul, RingHom.id_apply] }
  have hcomp : HasFDerivAt (fun y ↦ dotProduct ξ (Q y)) (Lξ.comp (fderiv ℝ Q x)) x :=
    Lξ.hasFDerivAt.comp x hQ.hasFDerivAt
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, hJ v]
  change dotProduct ξ (J *ᵥ v) = dotProduct (Jᵀ *ᵥ ξ) v
  rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]

/-- Coordinate form of `fderiv_dotProduct_qoi_apply`: evaluating the Fréchet derivative of
`y ↦ dotProduct ξ (Q y)` along the `b`-th standard basis vector yields `(Jᵀ *ᵥ ξ) b`. -/
theorem fderiv_dotProduct_qoi {m n : ℕ}
    {Q : (Fin m → ℝ) → (Fin n → ℝ)} {x : Fin m → ℝ}
    (J : Matrix (Fin n) (Fin m) ℝ) (ξ : Fin n → ℝ)
    (hQ : DifferentiableAt ℝ Q x)
    (hJ : ∀ v : Fin m → ℝ, fderiv ℝ Q x v = J *ᵥ v) (b : Fin m) :
    fderiv ℝ (fun y ↦ dotProduct ξ (Q y)) x (Pi.single b 1) = (Jᵀ *ᵥ ξ) b := by
  rw [fderiv_dotProduct_qoi_apply J ξ hQ hJ (Pi.single b 1), dotProduct_single_one]

private lemma integrable_randomized_gradient_outer {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) {m n : ℕ}
    (J : Matrix (Fin n) (Fin m) ℝ) {ξ : Ω → Fin n → ℝ}
    (hint : ∀ a b : Fin n, MeasureTheory.Integrable (fun ω ↦ ξ ω a * ξ ω b) μ)
    (i j : Fin m) :
    MeasureTheory.Integrable (fun ω ↦ (Jᵀ *ᵥ ξ ω) i * (Jᵀ *ᵥ ξ ω) j) μ := by
  have hexpand : (fun ω ↦ (Jᵀ *ᵥ ξ ω) i * (Jᵀ *ᵥ ξ ω) j) =
      fun ω ↦ ∑ a : Fin n, ∑ b : Fin n, (J a i * J b j) * (ξ ω a * ξ ω b) := by
    funext ω
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hexpand]
  exact MeasureTheory.integrable_finsetSum Finset.univ fun a _ ↦
    MeasureTheory.integrable_finsetSum Finset.univ fun b _ ↦
      (hint a b).const_mul (J a i * J b j)

/-- **Single-sample randomized gradient covariance identity**: if `ξ : Ω → Fin n → ℝ` has
orthonormal second moments `∫ ω, ξ ω a * ξ ω b ∂μ = if a = b then 1 else 0`, then the outer product
of `g ω = Jᵀ *ᵥ ξ ω` has expectation `Jᵀ * J`. -/
theorem randomized_gradient_outer_expectation {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) {m n : ℕ}
    (J : Matrix (Fin n) (Fin m) ℝ) {ξ : Ω → Fin n → ℝ}
    (hint : ∀ a b : Fin n, MeasureTheory.Integrable (fun ω ↦ ξ ω a * ξ ω b) μ)
    (hiso : ∀ a b : Fin n, (∫ ω, ξ ω a * ξ ω b ∂μ) = if a = b then 1 else 0)
    (i j : Fin m) :
    (∫ ω, (Jᵀ *ᵥ ξ ω) i * (Jᵀ *ᵥ ξ ω) j ∂μ) = (Jᵀ * J) i j := by
  have hexpand : (fun ω ↦ (Jᵀ *ᵥ ξ ω) i * (Jᵀ *ᵥ ξ ω) j) =
      fun ω ↦ ∑ a : Fin n, ∑ b : Fin n, (J a i * J b j) * (ξ ω a * ξ ω b) := by
    funext ω
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hexpand, MeasureTheory.integral_finsetSum Finset.univ fun a _ ↦
    MeasureTheory.integrable_finsetSum Finset.univ fun b _ ↦
      (hint a b).const_mul (J a i * J b j)]
  calc ∑ a : Fin n, ∫ ω, ∑ b : Fin n, (J a i * J b j) * (ξ ω a * ξ ω b) ∂μ
      = ∑ a : Fin n, ∑ b : Fin n, (J a i * J b j) * (∫ ω, ξ ω a * ξ ω b ∂μ) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [MeasureTheory.integral_finsetSum Finset.univ fun b _ ↦
            (hint a b).const_mul (J a i * J b j)]
          exact Finset.sum_congr rfl fun b _ ↦ MeasureTheory.integral_const_mul _ _
    _ = ∑ a : Fin n, J a i * J a j := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          simp [hiso]
    _ = (Jᵀ * J) i j := by
          rw [Matrix.mul_apply]
          exact Finset.sum_congr rfl fun a _ ↦ by rw [Matrix.transpose_apply]

private lemma gradientCovariance_normalized_expand {Ω : Type*} {m n n_g : ℕ}
    (J : Matrix (Fin n) (Fin m) ℝ) (ξ : Fin n_g → Ω → Fin n → ℝ) (i j : Fin m) :
    (fun ω ↦ gradientCovariance
        (normalizedSnapshots (Matrix.of fun r k ↦ (Jᵀ *ᵥ ξ k ω) r)) i j) =
      fun ω ↦ (n_g : ℝ)⁻¹ * ∑ k : Fin n_g, (Jᵀ *ᵥ ξ k ω) i * (Jᵀ *ᵥ ξ k ω) j := by
  funext ω
  rw [gradientCovariance_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [normalizedSnapshots_apply, Matrix.of_apply]
  have hsq : (Real.sqrt n_g)⁻¹ * (Real.sqrt n_g)⁻¹ = (n_g : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg n_g)]
  calc (Real.sqrt n_g)⁻¹ * (Jᵀ *ᵥ ξ k ω) i * ((Real.sqrt n_g)⁻¹ * (Jᵀ *ᵥ ξ k ω) j)
      = ((Real.sqrt n_g)⁻¹ * (Real.sqrt n_g)⁻¹) * ((Jᵀ *ᵥ ξ k ω) i * (Jᵀ *ᵥ ξ k ω) j) := by ring
    _ = (n_g : ℝ)⁻¹ * ((Jᵀ *ᵥ ξ k ω) i * (Jᵀ *ᵥ ξ k ω) j) := by rw [hsq]

/-- **Unbiasedness of empirical randomized gradient covariance**: for `0 < n_g` isotropic random
probes `ξ : Fin n_g → Ω → Fin n → ℝ`, the normalized empirical gradient covariance
`gradientCovariance (normalizedSnapshots Y)` has entrywise expectation `(Jᵀ * J) i j`. -/
theorem randomized_gradientCovariance_unbiased {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) {m n n_g : ℕ}
    (hn : 0 < n_g) (J : Matrix (Fin n) (Fin m) ℝ) {ξ : Fin n_g → Ω → Fin n → ℝ}
    (hint : ∀ (k : Fin n_g) (a b : Fin n),
      MeasureTheory.Integrable (fun ω ↦ ξ k ω a * ξ k ω b) μ)
    (hiso : ∀ (k : Fin n_g) (a b : Fin n),
      (∫ ω, ξ k ω a * ξ k ω b ∂μ) = if a = b then 1 else 0)
    (i j : Fin m) :
    (∫ ω, gradientCovariance
        (normalizedSnapshots (Matrix.of fun r k ↦ (Jᵀ *ᵥ ξ k ω) r)) i j ∂μ) =
      (Jᵀ * J) i j := by
  rw [gradientCovariance_normalized_expand J ξ i j, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_finsetSum Finset.univ fun k _ ↦
      integrable_randomized_gradient_outer μ J (hint k) i j]
  simp_rw [randomized_gradient_outer_expectation μ J (hint _) (hiso _) i j]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hn.ne') ((Jᵀ * J) i j)

/-- On a probability space `(Ω, μ)`, the entrywise estimation error between the empirical
randomized gradient covariance and `Jᵀ * J` has expectation zero. -/
theorem randomized_gradientCovariance_sub_expectation_zero {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ] {m n n_g : ℕ}
    (hn : 0 < n_g) (J : Matrix (Fin n) (Fin m) ℝ) {ξ : Fin n_g → Ω → Fin n → ℝ}
    (hint : ∀ (k : Fin n_g) (a b : Fin n),
      MeasureTheory.Integrable (fun ω ↦ ξ k ω a * ξ k ω b) μ)
    (hiso : ∀ (k : Fin n_g) (a b : Fin n),
      (∫ ω, ξ k ω a * ξ k ω b ∂μ) = if a = b then 1 else 0)
    (i j : Fin m) :
    (∫ ω, (gradientCovariance
        (normalizedSnapshots (Matrix.of fun r k ↦ (Jᵀ *ᵥ ξ k ω) r)) i j -
          (Jᵀ * J) i j) ∂μ) = 0 := by
  have hint_cov :
      MeasureTheory.Integrable
        (fun ω ↦ gradientCovariance
          (normalizedSnapshots (Matrix.of fun r k ↦ (Jᵀ *ᵥ ξ k ω) r)) i j) μ := by
    rw [gradientCovariance_normalized_expand J ξ i j]
    exact (MeasureTheory.integrable_finsetSum Finset.univ fun k _ ↦
      integrable_randomized_gradient_outer μ J (hint k) i j).const_mul (n_g : ℝ)⁻¹
  rw [MeasureTheory.integral_sub hint_cov (MeasureTheory.integrable_const _),
    randomized_gradientCovariance_unbiased μ hn J hint hiso i j,
    MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul, sub_self]

end RandomizedGradients

/-! ### 5. Non-Degenerate Intended-Domain Witnesses -/

section Witnesses

/-- Concrete `Fin 2` stable LTI system (`A = -(1 : ℝ) • 1`, `B = Matrix.diagonal ![2, 1]`,
`C = Matrix.diagonal ![1, 3]`) whose infinite-horizon controllability and observability Gramians
are Bochner integrable on `(0, ∞)`, strictly positive definite, and distinct (`W_c ≠ W_o`),
admitting an explicit balanced realization `(T, σ)` via `exists_balanced_transformation`. -/
theorem lti_balanced_realization_witness_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := -(1 : ℝ) • 1
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 3]
    let W_c := controllabilityGramian A B
    let W_o := observabilityGramian A C
    MeasureTheory.IntegrableOn
      (fun t : ℝ ↦ ltiExp A t * (B * Bᵀ) * (ltiExp A t)ᵀ)
      (Set.Ioi (0 : ℝ)) MeasureTheory.volume ∧
    MeasureTheory.IntegrableOn
      (fun t : ℝ ↦ (ltiExp A t)ᵀ * (Cᵀ * C) * ltiExp A t)
      (Set.Ioi (0 : ℝ)) MeasureTheory.volume ∧
    W_c.PosDef ∧ W_o.PosDef ∧ W_c ≠ W_o ∧
    ∃ (T : Matrix (Fin 2) (Fin 2) ℝ) (σ : Fin 2 → ℝ),
      IsUnit T.det ∧ (∀ i, 0 < σ i) ∧
      T⁻¹ * W_c * (T⁻¹)ᵀ = Matrix.diagonal σ ∧
      Tᵀ * W_o * T = Matrix.diagonal σ := by
  intro A B C W_c W_o
  have hc : (0 : ℝ) < 1 := zero_lt_one
  have hint_c := integrableOn_controllability_neg_smul_one hc B
  have hint_o := integrableOn_observability_neg_smul_one hc C
  have hWc_eq : W_c = Matrix.diagonal ![2, (1 / 2 : ℝ)] := by
    change controllabilityGramian (-(1 : ℝ) • 1) B = _
    rw [controllabilityGramian_neg_smul_one hc B]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B]
  have hWo_eq : W_o = Matrix.diagonal ![(1 / 2 : ℝ), (9 / 2 : ℝ)] := by
    change observabilityGramian (-(1 : ℝ) • 1) C = _
    rw [observabilityGramian_neg_smul_one hc C]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [C]; norm_num
  have hWc_pos : W_c.PosDef := by
    rw [hWc_eq, Matrix.posDef_diagonal_iff]
    intro i; fin_cases i <;> norm_num
  have hWo_pos : W_o.PosDef := by
    rw [hWo_eq, Matrix.posDef_diagonal_iff]
    intro i; fin_cases i <;> norm_num
  have hne : W_c ≠ W_o := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    rw [hWc_eq, hWo_eq] at h00
    norm_num at h00
  exact ⟨hint_c, hint_o, hWc_pos, hWo_pos, hne,
    exists_balanced_transformation W_c W_o hWc_pos hWo_pos⟩

/-- Concrete `Fin 2` probability-space witness instantiating
`randomized_gradientCovariance_unbiased` and `randomized_gradientCovariance_sub_expectation_zero`
on the two-point uniform probability measure with Rademacher probe vectors. -/
theorem randomized_gradient_witness_fin_two :
    ∃ (μ : MeasureTheory.Measure (Fin 2)) (_ : MeasureTheory.IsProbabilityMeasure μ)
      (ξ : Fin 1 → Fin 2 → Fin 2 → ℝ),
      let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![0, 3]]
      (∀ (k : Fin 1) (a b : Fin 2),
        MeasureTheory.Integrable (fun ω ↦ ξ k ω a * ξ k ω b) μ) ∧
      (∀ (k : Fin 1) (a b : Fin 2),
        (∫ ω, ξ k ω a * ξ k ω b ∂μ) = if a = b then 1 else 0) ∧
      ∀ i j : Fin 2,
        (∫ ω, gradientCovariance
            (normalizedSnapshots (Matrix.of fun r k ↦ (Jᵀ *ᵥ ξ k ω) r)) i j ∂μ) =
          (Jᵀ * J) i j ∧
        (∫ ω, (gradientCovariance
            (normalizedSnapshots (Matrix.of fun r k ↦ (Jᵀ *ᵥ ξ k ω) r)) i j -
              (Jᵀ * J) i j) ∂μ) = 0 := by
  let μ : MeasureTheory.Measure (Fin 2) :=
    (2⁻¹ : ℝ≥0∞) • (MeasureTheory.Measure.dirac 0 + MeasureTheory.Measure.dirac 1)
  have hprob : MeasureTheory.IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, smul_apply, add_apply,
      MeasureTheory.Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
      smul_eq_mul]
    rw [show (1 : ℝ≥0∞) + 1 = 2 by norm_num]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  let ξ : Fin 1 → Fin 2 → Fin 2 → ℝ :=
    fun _ ω ↦ if ω = 0 then ![1, 1] else ![1, -1]
  have hint : ∀ (k : Fin 1) (a b : Fin 2),
      MeasureTheory.Integrable (fun ω ↦ ξ k ω a * ξ k ω b) μ :=
    fun _ _ _ ↦ MeasureTheory.Integrable.of_finite
  have hiso : ∀ (k : Fin 1) (a b : Fin 2),
      (∫ ω, ξ k ω a * ξ k ω b ∂μ) = if a = b then 1 else 0 := by
    intro k a b
    have hsum : ∀ f : Fin 2 → ℝ, (∫ ω, f ω ∂μ) = (2 : ℝ)⁻¹ * (f 0 + f 1) := fun f ↦ by
      simp only [μ]
      rw [MeasureTheory.integral_smul_measure,
        MeasureTheory.integral_add_measure MeasureTheory.Integrable.of_finite
          MeasureTheory.Integrable.of_finite,
        MeasureTheory.integral_dirac, MeasureTheory.integral_dirac, ENNReal.toReal_inv,
        ENNReal.toReal_ofNat, smul_eq_mul]
    rw [hsum]
    fin_cases a <;> fin_cases b <;> simp [ξ] <;> norm_num
  refine ⟨μ, hprob, ξ, hint, hiso, fun i j ↦ ⟨?_, ?_⟩⟩
  · exact randomized_gradientCovariance_unbiased μ Nat.one_pos _ hint hiso i j
  · exact randomized_gradientCovariance_sub_expectation_zero μ Nat.one_pos _ hint hiso i j

end Witnesses

end Papers.arxiv_2606_05618
