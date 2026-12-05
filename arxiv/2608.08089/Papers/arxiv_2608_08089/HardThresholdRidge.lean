module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Srijan Chattopadhyay, Sifan Liu, and Snigdha Panigrahi, "On the optimality of antithetic
randomization for cross-validation", arXiv:2608.08089 (2026-08-08),
https://arxiv.org/abs/2608.08089. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5;
see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2608_08089.Defs

import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2608_08089.GaussianHalfSpace
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Hard-Thresholded Ridge Estimator and Closed-Form Control Variate

This module formalizes the hard-thresholded ridge regression estimator, its piecewise-smooth
representation and regularity verification, the closed-form conditional expectation identity for its
thresholded randomization indicators, the specialized control variate, and a concrete
non-degenerate witness.

## Main declarations

- **Ridge matrix and estimators**: `posDef_transpose_mul_add_smul_one`, `ridgeMatrix`,
  `ridgeMatrix_def`, `ridgeMatrix_apply`, `ridgeBeta`, `ridgeBeta_def`, `ridgeBeta_apply`,
  `measurable_ridgeBeta`, `hardThresholdBeta`, `hardThresholdBeta_def`,
  `hardThresholdBeta_apply`, `measurable_hardThresholdBeta`, `hardThresholdRidgeEstimator`,
  `hardThresholdRidgeEstimator_def`, `hardThresholdRidgeEstimator_apply`,
  `measurable_hardThresholdRidgeEstimator`.
- **Piecewise-smooth representation and regularity**: `ridgeRow`, `ridgeRow_def`,
  `ridgeRow_apply`, `designCol`, `designCol_def`, `designCol_apply`, `activeRidgeSet`,
  `activeRidgeSet_def`, `mem_activeRidgeSet_iff`, `mem_activeRidgeSet_iff_norm_pos`,
  `ridgeJumpAmp`, `ridgeJumpAmp_def`, `ridgeJumpAmp_apply`, `measurable_ridgeJumpAmp`,
  `ridgeThreshPlus`, `ridgeThreshPlus_def`, `ridgeThreshPlus_apply`, `measurable_ridgeThreshPlus`,
  `ridgeThreshMinus`, `ridgeThreshMinus_def`, `ridgeThreshMinus_apply`,
  `measurable_ridgeThreshMinus`, `hardThresholdRidgeEstimator_eq_sum`,
  `boolEquivFinTwo`, `activeRidgeThresholdEquiv`, `hardThresholdRidgeAmp`,
  `hardThresholdRidgeAmp_def`, `hardThresholdRidgeAmp_apply`, `measurable_hardThresholdRidgeAmp`,
  `hardThresholdRidgeDeriv`, `hardThresholdRidgeDeriv_def`, `hardThresholdRidgeDeriv_apply`,
  `measurable_hardThresholdRidgeDeriv`, `hardThresholdRidgeThresh`, `hardThresholdRidgeThresh_def`,
  `hardThresholdRidgeThresh_apply`, `measurable_hardThresholdRidgeThresh`,
  `hardThresholdRidgeEstimator_eq_piecewiseSmoothEstimator`, `isPiecewiseSmooth_hardThresholdRidge`.
- **Conditional moments and control variate**: `ridgeCondMomentPlus`, `ridgeCondMomentPlus_def`,
  `ridgeCondMomentPlus_apply`, `measurable_ridgeCondMomentPlus`, `ridgeCondMomentMinus`,
  `ridgeCondMomentMinus_def`, `ridgeCondMomentMinus_apply`, `measurable_ridgeCondMomentMinus`,
  `ridgeCondMoment`, `ridgeCondMoment_def`, `ridgeCondMoment_apply`,
  `measurable_ridgeCondMoment`, `condExp_indicator_ridgeThreshPlus_ae_eq`,
  `condExp_indicator_ridgeThreshMinus_ae_eq`, `condExp_indicator_hardThreshold_ae_eq`,
  `hardThresholdControlVariate`, `hardThresholdControlVariate_def`,
  `hardThresholdControlVariate_apply`, `adjustedHardThresholdEstimator`,
  `adjustedHardThresholdEstimator_def`, `adjustedHardThresholdEstimator_apply`,
  `hardThresholdControlVariate_ae_eq_cvControlVariate`,
  `adjustedHardThresholdEstimator_ae_eq_adjustedCvEstimator`, `hardThresholdControlVariate_eq`,
  `condExp_hardThresholdControlVariate_ae_eq_zero`.
- **Non-degenerate concrete witness**: `isPiecewiseSmooth_hardThresholdRidge_witness`,
  `hardThresholdRidge_witness_nondegen`.

## Source correspondence

- `main.tex` (`arXiv:2608.08089`), Section 5.2 (lines 584–601)
  and Appendix B (, lines 1979–2312):
  - Ridge estimator and hard-thresholded ridge estimator (lines 585–598): `ridgeMatrix`,
    `ridgeBeta`, `hardThresholdBeta`, `hardThresholdRidgeEstimator`;
  - Piecewise-smooth representation (`\eqref{eq:hard-thresholded-ridge-piecewise}`, lines
    2002–2052): `hardThresholdRidgeEstimator_eq_sum`,
    `hardThresholdRidgeEstimator_eq_piecewiseSmoothEstimator`,
    `isPiecewiseSmooth_hardThresholdRidge`;
  - Conditional moments (`\eqref{eq:hard-threshold-q-identity}`, lines 2112–2213):
    `ridgeCondMomentPlus`, `ridgeCondMomentMinus`, `ridgeCondMoment`,
    `condExp_indicator_ridgeThreshPlus_ae_eq`, `condExp_indicator_ridgeThreshMinus_ae_eq`,
    `condExp_indicator_hardThreshold_ae_eq`;
  - Specialized control variate (`\eqref{eq:hard-thresholded-ridge-control-variate}`, lines
    2216–2311): `hardThresholdControlVariate`, `adjustedHardThresholdEstimator`,
    `hardThresholdControlVariate_ae_eq_cvControlVariate`, `hardThresholdControlVariate_eq`,
    `condExp_hardThresholdControlVariate_ae_eq_zero`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped MeasureTheory ProbabilityTheory ENNReal NNReal InnerProductSpace Matrix

namespace Papers.arxiv_2608_08089

/-! ### 1. Ridge Matrix and Hard-Thresholded Ridge Estimators -/

section RidgeDefinitions

variable {n p : ℕ}

/-- For `0 < lam`, the ridge Gram matrix `Xᵀ * X + lam • 1` is positive definite. -/
theorem posDef_transpose_mul_add_smul_one (X : Matrix (Fin n) (Fin p) ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    (Xᵀ * X + lam • (1 : Matrix (Fin p) (Fin p) ℝ)).PosDef := by
  have hpsd : (Xᵀ * X).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self X
  exact Matrix.PosDef.posSemidef_add hpsd (Matrix.PosDef.one.smul hlam)

/-- Ridge coefficient matrix `C_lam = (Xᵀ * X + lam • 1)⁻¹ * Xᵀ`. -/
def ridgeMatrix (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) : Matrix (Fin p) (Fin n) ℝ :=
  (Xᵀ * X + lam • (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹ * Xᵀ

/-- Unfolding lemma for `ridgeMatrix`. -/
theorem ridgeMatrix_def (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) :
    ridgeMatrix X lam = (Xᵀ * X + lam • (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹ * Xᵀ :=
  rfl

/-- Entrywise evaluation of `ridgeMatrix`. -/
theorem ridgeMatrix_apply (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) (j : Fin p) (i : Fin n) :
    ridgeMatrix X lam j i =
      ((Xᵀ * X + lam • (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹ * Xᵀ) j i :=
  rfl

/-- Ridge regression coefficient estimator `β_hat^ridge_lam(y) = C_lam y`. -/
def ridgeBeta (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin p) :=
  (ridgeMatrix X lam).toEuclideanLin y

/-- Unfolding lemma for `ridgeBeta`. -/
theorem ridgeBeta_def (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) :
    ridgeBeta X lam = fun y ↦ (ridgeMatrix X lam).toEuclideanLin y :=
  rfl

/-- Pointwise evaluation of `ridgeBeta`. -/
theorem ridgeBeta_apply (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    ridgeBeta X lam y = (ridgeMatrix X lam).toEuclideanLin y :=
  rfl

/-- Measurability of `ridgeBeta`. -/
@[fun_prop]
theorem measurable_ridgeBeta (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) :
    Measurable (ridgeBeta X lam) :=
  (ridgeMatrix X lam).toEuclideanLin.continuous_of_finiteDimensional.measurable

/-- Coordinatewise hard-thresholded ridge coefficient estimator. -/
def hardThresholdBeta (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) (τ : Fin p → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 fun j ↦ if τ j < |ridgeBeta X lam y j| then ridgeBeta X lam y j else 0

/-- Unfolding lemma for `hardThresholdBeta`. -/
theorem hardThresholdBeta_def (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) (τ : Fin p → ℝ) :
    hardThresholdBeta X lam τ =
      fun y ↦ WithLp.toLp 2 fun j ↦
        if τ j < |ridgeBeta X lam y j| then ridgeBeta X lam y j else 0 :=
  rfl

/-- Coordinatewise evaluation of `hardThresholdBeta`. -/
@[simp, grind =]
theorem hardThresholdBeta_apply (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) (τ : Fin p → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (j : Fin p) :
    hardThresholdBeta X lam τ y j =
      if τ j < |ridgeBeta X lam y j| then ridgeBeta X lam y j else 0 :=
  rfl

/-- Measurability of `hardThresholdBeta`. -/
@[fun_prop]
theorem measurable_hardThresholdBeta (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) (τ : Fin p → ℝ) :
    Measurable (hardThresholdBeta X lam τ) := by
  refine (WithLp.measurable_toLp 2 (Fin p → ℝ)).comp (measurable_pi_iff.mpr fun j ↦ ?_)
  have hcoord : Measurable (fun y : EuclideanSpace ℝ (Fin n) ↦ ridgeBeta X lam y j) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp (measurable_ridgeBeta X lam)
  exact hcoord.ite (measurableSet_lt measurable_const (continuous_abs.measurable.comp hcoord))
    measurable_const

/-- Hard-thresholded ridge prediction estimator `g^HT_{lam, τ}(y) = X β_hat^HT_{lam, τ}(y)`. -/
def hardThresholdRidgeEstimator (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) (τ : Fin p → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  X.toEuclideanLin (hardThresholdBeta X lam τ y)

/-- Unfolding lemma for `hardThresholdRidgeEstimator`. -/
theorem hardThresholdRidgeEstimator_def (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ)
    (τ : Fin p → ℝ) :
    hardThresholdRidgeEstimator X lam τ =
      fun y ↦ X.toEuclideanLin (hardThresholdBeta X lam τ y) :=
  rfl

/-- Pointwise evaluation of `hardThresholdRidgeEstimator`. -/
@[simp, grind =]
theorem hardThresholdRidgeEstimator_apply (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ)
    (τ : Fin p → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    hardThresholdRidgeEstimator X lam τ y = X.toEuclideanLin (hardThresholdBeta X lam τ y) :=
  rfl

/-- Measurability of `hardThresholdRidgeEstimator`. -/
@[fun_prop]
theorem measurable_hardThresholdRidgeEstimator (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ)
    (τ : Fin p → ℝ) :
    Measurable (hardThresholdRidgeEstimator X lam τ) :=
  X.toEuclideanLin.continuous_of_finiteDimensional.measurable.comp
    (measurable_hardThresholdBeta X lam τ)

end RidgeDefinitions

/-! ### 2. Piecewise-Smooth Representation and Regularity -/

section PiecewiseSmooth

variable {n p : ℕ}

/-- The `j`-th row `c_j` of the ridge matrix `ridgeMatrix X lam` in `EuclideanSpace ℝ (Fin n)`. -/
def ridgeRow (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) (j : Fin p) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ ridgeMatrix X lam j i

/-- Unfolding lemma for `ridgeRow`. -/
theorem ridgeRow_def (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) (j : Fin p) :
    ridgeRow X lam j = WithLp.toLp 2 fun i ↦ ridgeMatrix X lam j i :=
  rfl

/-- Coordinatewise evaluation of `ridgeRow`. -/
@[simp, grind =]
theorem ridgeRow_apply (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) (j : Fin p) (i : Fin n) :
    ridgeRow X lam j i = ridgeMatrix X lam j i :=
  rfl

/-- The `j`-th column `x_j = X e_j` of `X` in `EuclideanSpace ℝ (Fin n)`. -/
def designCol (X : Matrix (Fin n) (Fin p) ℝ) (j : Fin p) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ X i j

/-- Unfolding lemma for `designCol`. -/
theorem designCol_def (X : Matrix (Fin n) (Fin p) ℝ) (j : Fin p) :
    designCol X j = WithLp.toLp 2 fun i ↦ X i j :=
  rfl

/-- Coordinatewise evaluation of `designCol`. -/
@[simp, grind =]
theorem designCol_apply (X : Matrix (Fin n) (Fin p) ℝ) (j : Fin p) (i : Fin n) :
    designCol X j i = X i j :=
  rfl

/-- Active coordinate set `J_lam = {j | c_j ≠ 0}` of nonzero ridge rows. -/
def activeRidgeSet (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) : Finset (Fin p) :=
  Finset.univ.filter fun j ↦ ridgeRow X lam j ≠ 0

/-- Unfolding lemma for `activeRidgeSet`. -/
theorem activeRidgeSet_def (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) :
    activeRidgeSet X lam = Finset.univ.filter fun j ↦ ridgeRow X lam j ≠ 0 :=
  rfl

/-- Membership characterization for `activeRidgeSet`. -/
@[simp, grind =]
theorem mem_activeRidgeSet_iff (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) (j : Fin p) :
    j ∈ activeRidgeSet X lam ↔ ridgeRow X lam j ≠ 0 := by
  simp [activeRidgeSet_def]

/-- Membership in `activeRidgeSet` in terms of `0 < ‖ridgeRow X lam j‖`. -/
theorem mem_activeRidgeSet_iff_norm_pos (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) (j : Fin p) :
    j ∈ activeRidgeSet X lam ↔ 0 < ‖ridgeRow X lam j‖ := by
  rw [mem_activeRidgeSet_iff, norm_pos_iff]

/-- Jump amplitude `a_j(y) = ⟪c_j, y⟫ x_j` for coordinate `j`. -/
def ridgeJumpAmp (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) (j : Fin p)
    (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  ⟪ridgeRow X lam j, y⟫_ℝ • designCol X j

/-- Unfolding lemma for `ridgeJumpAmp`. -/
theorem ridgeJumpAmp_def (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) (j : Fin p) :
    ridgeJumpAmp X lam j = fun y ↦ ⟪ridgeRow X lam j, y⟫_ℝ • designCol X j :=
  rfl

/-- Pointwise evaluation of `ridgeJumpAmp`. -/
@[simp, grind =]
theorem ridgeJumpAmp_apply (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) (j : Fin p)
    (y : EuclideanSpace ℝ (Fin n)) :
    ridgeJumpAmp X lam j y = ⟪ridgeRow X lam j, y⟫_ℝ • designCol X j :=
  rfl

/-- Measurability of `ridgeJumpAmp`. -/
@[fun_prop]
theorem measurable_ridgeJumpAmp (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) (j : Fin p) :
    Measurable (ridgeJumpAmp X lam j) :=
  ((innerSL ℝ (ridgeRow X lam j)).continuous.measurable).smul_const (designCol X j)

/-- Upper threshold score `h_{j,+}(y) = ⟪c_j, y⟫ - τ_j`. -/
def ridgeThreshPlus (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) (τ : Fin p → ℝ) (j : Fin p)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪ridgeRow X lam j, y⟫_ℝ - τ j

/-- Unfolding lemma for `ridgeThreshPlus`. -/
theorem ridgeThreshPlus_def (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) (τ : Fin p → ℝ)
    (j : Fin p) :
    ridgeThreshPlus X lam τ j = fun y ↦ ⟪ridgeRow X lam j, y⟫_ℝ - τ j :=
  rfl

/-- Pointwise evaluation of `ridgeThreshPlus`. -/
@[simp, grind =]
theorem ridgeThreshPlus_apply (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) (τ : Fin p → ℝ)
    (j : Fin p) (y : EuclideanSpace ℝ (Fin n)) :
    ridgeThreshPlus X lam τ j y = ⟪ridgeRow X lam j, y⟫_ℝ - τ j :=
  rfl

/-- Measurability of `ridgeThreshPlus`. -/
@[fun_prop]
theorem measurable_ridgeThreshPlus (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) (τ : Fin p → ℝ)
    (j : Fin p) :
    Measurable (ridgeThreshPlus X lam τ j) :=
  (innerSL ℝ (ridgeRow X lam j)).continuous.measurable.sub_const (τ j)

/-- Lower threshold score `h_{j,-}(y) = -⟪c_j, y⟫ - τ_j`. -/
def ridgeThreshMinus (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) (τ : Fin p → ℝ) (j : Fin p)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -⟪ridgeRow X lam j, y⟫_ℝ - τ j

/-- Unfolding lemma for `ridgeThreshMinus`. -/
theorem ridgeThreshMinus_def (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) (τ : Fin p → ℝ)
    (j : Fin p) :
    ridgeThreshMinus X lam τ j = fun y ↦ -⟪ridgeRow X lam j, y⟫_ℝ - τ j :=
  rfl

/-- Pointwise evaluation of `ridgeThreshMinus`. -/
@[simp, grind =]
theorem ridgeThreshMinus_apply (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) (τ : Fin p → ℝ)
    (j : Fin p) (y : EuclideanSpace ℝ (Fin n)) :
    ridgeThreshMinus X lam τ j y = -⟪ridgeRow X lam j, y⟫_ℝ - τ j :=
  rfl

/-- Measurability of `ridgeThreshMinus`. -/
@[fun_prop]
theorem measurable_ridgeThreshMinus (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) (τ : Fin p → ℝ)
    (j : Fin p) :
    Measurable (ridgeThreshMinus X lam τ j) :=
  (innerSL ℝ (ridgeRow X lam j)).continuous.measurable.neg.sub_const (τ j)

private lemma ridgeBeta_coord_eq_inner (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (j : Fin p) :
    ridgeBeta X lam y j = ⟪ridgeRow X lam j, y⟫_ℝ := by
  rw [ridgeBeta_apply, Matrix.toLpLin_apply, PiLp.inner_apply]
  simp [Matrix.mulVec, dotProduct, ridgeRow_apply, mul_comm]

private lemma toEuclideanLin_eq_sum_smul_designCol (X : Matrix (Fin n) (Fin p) ℝ)
    (v : EuclideanSpace ℝ (Fin p)) :
    X.toEuclideanLin v = ∑ j : Fin p, v j • designCol X j := by
  ext i
  rw [Matrix.toLpLin_apply]
  change (X *ᵥ v.ofLp) i = (∑ j : Fin p, v j • designCol X j) i
  simp [Matrix.mulVec, dotProduct, mul_comm]

/-- Active-set piecewise representation of `hardThresholdRidgeEstimator` when `0 ≤ τ j` for all
`j`. -/
theorem hardThresholdRidgeEstimator_eq_sum (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ)
    {τ : Fin p → ℝ} (hτ : ∀ j : Fin p, 0 ≤ τ j) (y : EuclideanSpace ℝ (Fin n)) :
    hardThresholdRidgeEstimator X lam τ y =
      ∑ j ∈ activeRidgeSet X lam,
        ((if 0 < ridgeThreshPlus X lam τ j y then (1 : ℝ) else 0) +
          (if 0 < ridgeThreshMinus X lam τ j y then 1 else 0)) •
          ridgeJumpAmp X lam j y := by
  rw [hardThresholdRidgeEstimator_apply, toEuclideanLin_eq_sum_smul_designCol]
  have hterm (j : Fin p) :
      hardThresholdBeta X lam τ y j • designCol X j =
        ((if 0 < ridgeThreshPlus X lam τ j y then (1 : ℝ) else 0) +
          (if 0 < ridgeThreshMinus X lam τ j y then 1 else 0)) •
          ridgeJumpAmp X lam j y := by
    rw [hardThresholdBeta_apply, ridgeBeta_coord_eq_inner, ridgeJumpAmp_apply,
      ridgeThreshPlus_apply, ridgeThreshMinus_apply]
    set z : ℝ := ⟪ridgeRow X lam j, y⟫_ℝ
    by_cases hp : 0 < z - τ j <;> by_cases hm : 0 < -z - τ j
    · exfalso
      linarith [hτ j]
    · have habs : τ j < |z| := by
        rw [lt_abs]
        left
        linarith
      simp [hp, hm, habs]
    · have habs : τ j < |z| := by
        rw [lt_abs]
        right
        linarith
      simp [hp, hm, habs]
    · have habs : ¬ τ j < |z| := by
        rw [not_lt, abs_le]
        constructor <;> linarith
      simp [hp, hm, habs]
  simp_rw [hterm]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj_not ↦ ?_
  have hc0 : ridgeRow X lam j = 0 := by
    by_contra hne
    exact hj_not ((mem_activeRidgeSet_iff X lam j).mpr hne)
  simp [ridgeJumpAmp_apply, hc0]

/-- Canonical equivalence between `Bool` and `Fin 2` (`true ↦ 0`, `false ↦ 1`). -/
def boolEquivFinTwo : Bool ≃ Fin 2 where
  toFun b := if b then 0 else 1
  invFun i := i = 0
  left_inv b := by cases b <;> decide
  right_inv i := by fin_cases i <;> decide

/-- Indexing equivalence between `Fin (2 * (activeRidgeSet X lam).card)` and
`{j // j ∈ activeRidgeSet X lam} × Bool`. -/
def activeRidgeThresholdEquiv (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) :
    Fin (2 * (activeRidgeSet X lam).card) ≃
      { j : Fin p // j ∈ activeRidgeSet X lam } × Bool :=
  (finProdFinEquiv.symm.trans (Equiv.prodCongr
    boolEquivFinTwo.symm ((activeRidgeSet X lam).orderIsoOfFin rfl).toEquiv)).trans
    (Equiv.prodComm Bool { j : Fin p // j ∈ activeRidgeSet X lam })

/-- Jump amplitude family `a_l` for the piecewise-smooth representation of
`hardThresholdRidgeEstimator`. -/
def hardThresholdRidgeAmp (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) :
    Fin (2 * (activeRidgeSet X lam).card) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
  fun l ↦ ridgeJumpAmp X lam (activeRidgeThresholdEquiv X lam l).1.1

/-- Unfolding lemma for `hardThresholdRidgeAmp`. -/
theorem hardThresholdRidgeAmp_def (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ)
    (l : Fin (2 * (activeRidgeSet X lam).card)) :
    hardThresholdRidgeAmp X lam l =
      ridgeJumpAmp X lam (activeRidgeThresholdEquiv X lam l).1.1 :=
  rfl

/-- Pointwise evaluation of `hardThresholdRidgeAmp`. -/
@[simp, grind =]
theorem hardThresholdRidgeAmp_apply (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ)
    (l : Fin (2 * (activeRidgeSet X lam).card)) (y : EuclideanSpace ℝ (Fin n)) :
    hardThresholdRidgeAmp X lam l y =
      ridgeJumpAmp X lam (activeRidgeThresholdEquiv X lam l).1.1 y :=
  rfl

/-- Measurability of `hardThresholdRidgeAmp`. -/
@[fun_prop]
theorem measurable_hardThresholdRidgeAmp (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ)
    (l : Fin (2 * (activeRidgeSet X lam).card)) :
    Measurable (hardThresholdRidgeAmp X lam l) :=
  measurable_ridgeJumpAmp X lam (activeRidgeThresholdEquiv X lam l).1.1

/-- Jacobian matrix family `Da_l` for `hardThresholdRidgeAmp`. -/
def hardThresholdRidgeDeriv (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) :
    Fin (2 * (activeRidgeSet X lam).card) →
      EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ :=
  fun l _ ↦
    let j := (activeRidgeThresholdEquiv X lam l).1.1
    Matrix.of fun i r ↦ designCol X j i * ridgeRow X lam j r

/-- Unfolding lemma for `hardThresholdRidgeDeriv`. -/
theorem hardThresholdRidgeDeriv_def (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ)
    (l : Fin (2 * (activeRidgeSet X lam).card)) :
    hardThresholdRidgeDeriv X lam l = fun _ ↦
      Matrix.of fun i r ↦
        designCol X (activeRidgeThresholdEquiv X lam l).1.1 i *
          ridgeRow X lam (activeRidgeThresholdEquiv X lam l).1.1 r :=
  rfl

/-- Pointwise evaluation of `hardThresholdRidgeDeriv`. -/
@[simp, grind =]
theorem hardThresholdRidgeDeriv_apply (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ)
    (l : Fin (2 * (activeRidgeSet X lam).card)) (y : EuclideanSpace ℝ (Fin n)) :
    hardThresholdRidgeDeriv X lam l y =
      Matrix.of fun i r ↦
        designCol X (activeRidgeThresholdEquiv X lam l).1.1 i *
          ridgeRow X lam (activeRidgeThresholdEquiv X lam l).1.1 r :=
  rfl

/-- Measurability of `hardThresholdRidgeDeriv`. -/
@[fun_prop]
theorem measurable_hardThresholdRidgeDeriv (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ)
    (l : Fin (2 * (activeRidgeSet X lam).card)) :
    Measurable (hardThresholdRidgeDeriv X lam l) :=
  measurable_const

/-- Threshold score family `h_l` (`ridgeThreshPlus` for `true`, `ridgeThreshMinus` for `false`)
for `hardThresholdRidgeEstimator`. -/
def hardThresholdRidgeThresh (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) (τ : Fin p → ℝ) :
    Fin (2 * (activeRidgeSet X lam).card) → EuclideanSpace ℝ (Fin n) → ℝ :=
  fun l ↦
    let jb := activeRidgeThresholdEquiv X lam l
    if jb.2 then ridgeThreshPlus X lam τ jb.1.1 else ridgeThreshMinus X lam τ jb.1.1

/-- Unfolding lemma for `hardThresholdRidgeThresh`. -/
theorem hardThresholdRidgeThresh_def (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) (τ : Fin p → ℝ)
    (l : Fin (2 * (activeRidgeSet X lam).card)) :
    hardThresholdRidgeThresh X lam τ l = fun y ↦
      if (activeRidgeThresholdEquiv X lam l).2
      then ridgeThreshPlus X lam τ (activeRidgeThresholdEquiv X lam l).1.1 y
      else ridgeThreshMinus X lam τ (activeRidgeThresholdEquiv X lam l).1.1 y := by
  ext y
  dsimp only [hardThresholdRidgeThresh]
  split_ifs <;> rfl

/-- Pointwise evaluation of `hardThresholdRidgeThresh`. -/
@[simp, grind =]
theorem hardThresholdRidgeThresh_apply (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) (τ : Fin p → ℝ)
    (l : Fin (2 * (activeRidgeSet X lam).card)) (y : EuclideanSpace ℝ (Fin n)) :
    hardThresholdRidgeThresh X lam τ l y =
      if (activeRidgeThresholdEquiv X lam l).2
      then ridgeThreshPlus X lam τ (activeRidgeThresholdEquiv X lam l).1.1 y
      else ridgeThreshMinus X lam τ (activeRidgeThresholdEquiv X lam l).1.1 y := by
  dsimp only [hardThresholdRidgeThresh]
  split_ifs <;> rfl

/-- Measurability of `hardThresholdRidgeThresh`. -/
@[fun_prop]
theorem measurable_hardThresholdRidgeThresh (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ)
    (τ : Fin p → ℝ) (l : Fin (2 * (activeRidgeSet X lam).card)) :
    Measurable (hardThresholdRidgeThresh X lam τ l) := by
  dsimp only [hardThresholdRidgeThresh]
  split_ifs <;> fun_prop

/-- Packaging `hardThresholdRidgeEstimator` as `piecewiseSmoothEstimator 0 aHT hHT`. -/
theorem hardThresholdRidgeEstimator_eq_piecewiseSmoothEstimator
    (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) {τ : Fin p → ℝ} (hτ : ∀ j : Fin p, 0 ≤ τ j)
    (y : EuclideanSpace ℝ (Fin n)) :
    hardThresholdRidgeEstimator X lam τ y =
      piecewiseSmoothEstimator 0 (hardThresholdRidgeAmp X lam)
        (hardThresholdRidgeThresh X lam τ) y := by
  rw [hardThresholdRidgeEstimator_eq_sum X lam hτ y, piecewiseSmoothEstimator_apply, Pi.zero_apply,
    zero_add]
  symm
  have hre :
      ∑ l : Fin (2 * (activeRidgeSet X lam).card),
          (if 0 < hardThresholdRidgeThresh X lam τ l y
          then hardThresholdRidgeAmp X lam l y else 0) =
        ∑ jb : { j : Fin p // j ∈ activeRidgeSet X lam } × Bool,
          (if 0 < (if jb.2 then ridgeThreshPlus X lam τ jb.1.1 y
              else ridgeThreshMinus X lam τ jb.1.1 y)
            then ridgeJumpAmp X lam jb.1.1 y else 0) := by
    have hcomp :
        (fun l : Fin (2 * (activeRidgeSet X lam).card) ↦
          if 0 < hardThresholdRidgeThresh X lam τ l y
          then hardThresholdRidgeAmp X lam l y else 0) =
        fun l ↦
          let jb := activeRidgeThresholdEquiv X lam l
          if 0 < (if jb.2 then ridgeThreshPlus X lam τ jb.1.1 y
              else ridgeThreshMinus X lam τ jb.1.1 y)
            then ridgeJumpAmp X lam jb.1.1 y else 0 := by
      ext l i
      dsimp only [hardThresholdRidgeThresh, hardThresholdRidgeAmp]
      split_ifs <;> rfl
    rw [hcomp]
    exact Equiv.sum_comp (activeRidgeThresholdEquiv X lam)
      (fun jb : { j : Fin p // j ∈ activeRidgeSet X lam } × Bool ↦
        if 0 < (if jb.2 then ridgeThreshPlus X lam τ jb.1.1 y
            else ridgeThreshMinus X lam τ jb.1.1 y)
          then ridgeJumpAmp X lam jb.1.1 y else 0)
  rw [hre, Fintype.sum_prod_type]
  have hbool (j : { j : Fin p // j ∈ activeRidgeSet X lam }) :
      (∑ b : Bool,
          (if 0 < (if b then ridgeThreshPlus X lam τ j.1 y
              else ridgeThreshMinus X lam τ j.1 y)
            then ridgeJumpAmp X lam j.1 y else 0)) =
        ((if 0 < ridgeThreshPlus X lam τ j.1 y then (1 : ℝ) else 0) +
          (if 0 < ridgeThreshMinus X lam τ j.1 y then 1 else 0)) •
          ridgeJumpAmp X lam j.1 y := by
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, add_smul]
    congr 1 <;> split_ifs <;> simp
  simp_rw [hbool]
  exact Finset.sum_coe_sort (activeRidgeSet X lam) (fun j ↦
    ((if 0 < ridgeThreshPlus X lam τ j y then (1 : ℝ) else 0) +
      (if 0 < ridgeThreshMinus X lam τ j y then 1 else 0)) •
      ridgeJumpAmp X lam j y)

private lemma isWeaklyDiffWithMoments_zero {n : ℕ}
    (μ : EuclideanSpace ℝ (Fin n)) (σ : ℝ) :
    IsWeaklyDiffWithMoments μ σ 0 (fun _ ↦ 0) := by
  refine
    { measurable_val := measurable_const
      measurable_deriv := measurable_const
      line_integral_ae := Eventually.of_forall fun p i ↦ ?_
      exists_inflated_moments := ⟨1, one_pos, ?_, ?_⟩ }
  · simp [Matrix.zero_apply, intervalIntegrable_const]
  · simp
  · simp [Matrix.zero_apply]

private lemma isWeaklyDiffWithMoments_ridgeJumpAmp
    (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) (j : Fin p)
    (μ : EuclideanSpace ℝ (Fin n)) (σ : ℝ) :
    IsWeaklyDiffWithMoments μ σ (ridgeJumpAmp X lam j)
      (fun _ ↦ Matrix.of fun i r ↦ designCol X j i * ridgeRow X lam j r) := by
  refine
    { measurable_val := measurable_ridgeJumpAmp X lam j
      measurable_deriv := measurable_const
      line_integral_ae := Eventually.of_forall fun q i ↦ ?_
      exists_inflated_moments := ⟨1, one_pos, ?_, ?_⟩ }
  · have hsum :
        (fun _ : ℝ ↦ ∑ r : Fin n, q.2 r * (designCol X j i * ridgeRow X lam j r)) =
          fun _ ↦ designCol X j i * ⟪ridgeRow X lam j, q.2⟫_ℝ := by
      ext t
      rw [PiLp.inner_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [RCLike.inner_apply, conj_trivial]
      ring
    simp only [Matrix.of_apply]
    rw [hsum]
    refine ⟨intervalIntegrable_const, ?_⟩
    rw [intervalIntegral.integral_const, sub_zero, one_smul]
    simp only [ridgeJumpAmp_apply, PiLp.smul_apply, smul_eq_mul, inner_add_right]
    ring
  · let ν : Measure (EuclideanSpace ℝ (Fin n)) :=
      multivariateGaussian μ (((1 + (1 : ℝ)) * σ ^ 2) • 1)
    let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      (innerSL ℝ (ridgeRow X lam j)).smulRight (designCol X j)
    have hL : ridgeJumpAmp X lam j = L := by
      ext y i
      simp [L, ContinuousLinearMap.smulRight_apply, ridgeJumpAmp_apply]
    have h4 : MemLp L 4 ν := by
      have hid : MemLp id 4 ν := IsGaussian.memLp_id ν 4 (by simp)
      simpa [Function.comp_def] using hid.continuousLinearMap_comp L
    rw [hL]
    exact h4.integrable_norm_pow (by norm_num)
  · exact integrable_const _

private lemma inner_sub_hasLaw_gaussianReal
    (μ c : EuclideanSpace ℝ (Fin n)) (σ b : ℝ) :
    (multivariateGaussian μ (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))).map
        (fun y ↦ ⟪c, y⟫_ℝ - b) =
      gaussianReal (⟪c, μ⟫_ℝ - b)
        (NNReal.mk ((σ * ‖c‖) ^ 2) (sq_nonneg _)) := by
  let ν : Measure (EuclideanSpace ℝ (Fin n)) :=
    multivariateGaussian μ (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))
  have hS : (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg σ)
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) := innerSL ℝ c
  have hmapL : ν.map L =
      gaussianReal ⟪c, μ⟫_ℝ (NNReal.mk ((σ * ‖c‖) ^ 2) (sq_nonneg _)) := by
    rw [IsGaussian.map_eq_gaussianReal L, L.integral_comp_id_comm IsGaussian.integrable_id,
      integral_id_multivariateGaussian]
    congr 1
    apply NNReal.coe_injective
    rw [Real.coe_toNNReal _ (variance_nonneg _ _), NNReal.coe_mk]
    change Var[fun u : EuclideanSpace ℝ (Fin n) ↦ ⟪c, u⟫_ℝ; ν] = (σ * ‖c‖) ^ 2
    rw [← covariance_self (X := fun u : EuclideanSpace ℝ (Fin n) ↦ ⟪c, u⟫_ℝ) (by fun_prop),
      ← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
      covarianceBilin_multivariateGaussian hS]
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    have hdot : c.ofLp ⬝ᵥ c.ofLp = ‖c‖ ^ 2 := by
      simpa [dotProduct, sq] using (EuclideanSpace.real_norm_sq_eq c).symm
    rw [hdot]
    ring
  have hcomp : (fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪c, y⟫_ℝ - b) =
      (fun t : ℝ ↦ (-b) + t) ∘ L := by
    ext y
    simp [L, sub_eq_add_neg, add_comm]
  rw [hcomp, ← Measure.map_map (by fun_prop) L.continuous.measurable, hmapL,
    gaussianReal_map_const_add, ← sub_eq_add_neg]

/-- The hard-thresholded ridge estimator satisfies `IsPiecewiseSmooth` for any `μ` whenever
`0 < σ`. -/
theorem isPiecewiseSmooth_hardThresholdRidge (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ)
    (τ : Fin p → ℝ) (μ : EuclideanSpace ℝ (Fin n)) {σ : ℝ} (hσ : 0 < σ) :
    IsPiecewiseSmooth μ σ 0 (fun _ ↦ 0) (hardThresholdRidgeAmp X lam)
      (hardThresholdRidgeDeriv X lam) (hardThresholdRidgeThresh X lam τ) := by
  refine
    { components :=
        { f₀_weakDiff := isWeaklyDiffWithMoments_zero μ σ
          a_weakDiff := fun l ↦
            isWeaklyDiffWithMoments_ridgeJumpAmp X lam (activeRidgeThresholdEquiv X lam l).1.1 μ σ
          h_measurable := measurable_hardThresholdRidgeThresh X lam τ }
      threshold_lipschitz := fun l ↦ ?_
      local_boundary_density := fun l ↦ ?_ }
  · let jb := activeRidgeThresholdEquiv X lam l
    let c : EuclideanSpace ℝ (Fin n) := ridgeRow X lam jb.1.1
    refine ⟨‖c‖₊, ?_⟩
    rw [lipschitzWith_iff_dist_le_mul]
    intro y₁ y₂
    dsimp only [hardThresholdRidgeThresh, jb]
    split_ifs with hb
    · rw [ridgeThreshPlus_apply, ridgeThreshPlus_apply, Real.dist_eq,
        show (⟪c, y₁⟫_ℝ - τ jb.1.1) - (⟪c, y₂⟫_ℝ - τ jb.1.1) = ⟪c, y₁ - y₂⟫_ℝ by
          rw [inner_sub_right]; ring]
      exact (abs_real_inner_le_norm c (y₁ - y₂)).trans_eq (by rw [dist_eq_norm]; rfl)
    · rw [ridgeThreshMinus_apply, ridgeThreshMinus_apply, Real.dist_eq,
        show (-⟪c, y₁⟫_ℝ - τ jb.1.1) - (-⟪c, y₂⟫_ℝ - τ jb.1.1) = -⟪c, y₁ - y₂⟫_ℝ by
          rw [inner_sub_right]; ring,
        abs_neg]
      exact (abs_real_inner_le_norm c (y₁ - y₂)).trans_eq (by rw [dist_eq_norm]; rfl)
  · let jb := activeRidgeThresholdEquiv X lam l
    let j := jb.1.1
    have hj_mem : j ∈ activeRidgeSet X lam := jb.1.2
    have hc_ne : ridgeRow X lam j ≠ 0 := (mem_activeRidgeSet_iff X lam j).mp hj_mem
    have hc_pos : 0 < ‖ridgeRow X lam j‖ := norm_pos_iff.mpr hc_ne
    let c : EuclideanSpace ℝ (Fin n) := if jb.2 then ridgeRow X lam j else -ridgeRow X lam j
    have hc_norm : ‖c‖ = ‖ridgeRow X lam j‖ := by
      dsimp only [c]
      split_ifs <;> simp
    have hlaw_h : (multivariateGaussian μ (σ ^ 2 • 1)).map (hardThresholdRidgeThresh X lam τ l) =
        gaussianReal (⟪c, μ⟫_ℝ - τ j)
          (NNReal.mk ((σ * ‖c‖) ^ 2) (sq_nonneg _)) := by
      have hh_eq : hardThresholdRidgeThresh X lam τ l = fun y ↦ ⟪c, y⟫_ℝ - τ j := by
        ext y
        dsimp only [hardThresholdRidgeThresh]
        dsimp only [c, jb, j]
        split_ifs <;> simp [ridgeThreshPlus_apply, ridgeThreshMinus_apply, inner_neg_left]
      rw [hh_eq]
      exact inner_sub_hasLaw_gaussianReal μ c σ (τ j)
    let mMean : ℝ := ⟪c, μ⟫_ℝ - τ j
    let vVar : ℝ≥0 := NNReal.mk ((σ * ‖c‖) ^ 2) (sq_nonneg _)
    have hv_ne : vVar ≠ 0 := by
      rw [ne_eq, ← NNReal.coe_inj, NNReal.coe_mk, NNReal.coe_zero]
      exact pow_ne_zero 2 (mul_pos hσ (hc_norm.symm ▸ hc_pos)).ne'
    let pDens : ℝ → ℝ := gaussianPDFReal mMean vVar
    let mCond : ℝ → ℝ := fun s ↦ ‖designCol X j‖ ^ 2 * (s + τ j) ^ 2
    refine ⟨1, one_pos, pDens, mCond, measurable_gaussianPDFReal mMean vVar,
      by fun_prop, fun s ↦ gaussianPDFReal_nonneg mMean vVar s, ?_, ?_, ?_⟩
    · rw [hlaw_h, gaussianReal_of_var_ne_zero mMean hv_ne,
        restrict_withDensity measurableSet_Ioo]
      refine withDensity_congr_ae (.of_forall fun s ↦ ?_)
      simp [pDens, gaussianPDF_def]
    · let ν : Measure (EuclideanSpace ℝ (Fin n)) := multivariateGaussian μ (σ ^ 2 • 1)
      have ha_eq : (fun y ↦ ‖hardThresholdRidgeAmp X lam l y‖ ^ 2) =
          fun y ↦ mCond (hardThresholdRidgeThresh X lam τ l y) := by
        ext y
        dsimp only [hardThresholdRidgeAmp, mCond]
        dsimp only [j, jb]
        rw [ridgeJumpAmp_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        have hsign : (hardThresholdRidgeThresh X lam τ l y +
            τ (activeRidgeThresholdEquiv X lam l).1.1) ^ 2 =
            ⟪ridgeRow X lam (activeRidgeThresholdEquiv X lam l).1.1, y⟫_ℝ ^ 2 := by
          dsimp only [hardThresholdRidgeThresh]
          split_ifs <;> simp [ridgeThreshPlus_apply, ridgeThreshMinus_apply]
        rw [hsign, mul_comm]
      have hm_meas : Measurable (hardThresholdRidgeThresh X lam τ l) :=
        measurable_hardThresholdRidgeThresh X lam τ l
      have hm_sm : StronglyMeasurable[MeasurableSpace.comap (hardThresholdRidgeThresh X lam τ l)
          inferInstance] (fun y ↦ mCond (hardThresholdRidgeThresh X lam τ l y)) :=
        ((by fun_prop : Measurable mCond).comp
          (comap_measurable (hardThresholdRidgeThresh X lam τ l))).stronglyMeasurable
      have ha_int : Integrable (fun y ↦ ‖hardThresholdRidgeAmp X lam l y‖ ^ 2) ν := by
        let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
          (innerSL ℝ (ridgeRow X lam j)).smulRight (designCol X j)
        have hL : hardThresholdRidgeAmp X lam l = L := by
          ext y i
          change ridgeJumpAmp X lam j y i = _
          simp [L, ContinuousLinearMap.smulRight_apply, ridgeJumpAmp_apply]
        have h2 : MemLp L 2 ν := by
          have hid : MemLp id 2 ν := IsGaussian.memLp_two_id
          simpa [Function.comp_def] using hid.continuousLinearMap_comp L
        rw [hL]
        exact h2.integrable_norm_pow (by norm_num)
      rw [condExpGiven_def, ha_eq]
      rw [condExp_of_stronglyMeasurable hm_meas.comap_le hm_sm (by rwa [← ha_eq])]
    · have hcont : Continuous (fun s : ℝ ↦ pDens s * mCond s) := by
        have hp_cont : Continuous pDens := by
          dsimp only [pDens]
          rw [gaussianPDFReal_def]
          fun_prop
        exact hp_cont.mul (by fun_prop)
      obtain ⟨s₀, _, hs₀⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (by norm_num :
        (-1 : ℝ) ≤ 1)) hcont.continuousOn
      refine ⟨pDens s₀ * mCond s₀, ?_⟩
      exact ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ hs₀ hs

end PiecewiseSmooth

/-! ### 3. Conditional Moments and Specialized Control Variate -/

section ControlVariate

variable {n p : ℕ}

/-- Upper half-space conditional expectation `q_{j,+,α}(y)`. -/
def ridgeCondMomentPlus (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) (τ : Fin p → ℝ)
    (σ α : ℝ) (j : Fin p) (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  ((σ / ‖ridgeRow X lam j‖) *
    gaussianPDFReal 0 1
      ((τ j - ⟪ridgeRow X lam j, y⟫_ℝ) / (σ * √α * ‖ridgeRow X lam j‖))) •
    ridgeRow X lam j

/-- Unfolding lemma for `ridgeCondMomentPlus`. -/
theorem ridgeCondMomentPlus_def (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) (τ : Fin p → ℝ)
    (σ α : ℝ) (j : Fin p) :
    ridgeCondMomentPlus X lam τ σ α j = fun y ↦
      ((σ / ‖ridgeRow X lam j‖) *
        gaussianPDFReal 0 1
          ((τ j - ⟪ridgeRow X lam j, y⟫_ℝ) / (σ * √α * ‖ridgeRow X lam j‖))) •
        ridgeRow X lam j :=
  rfl

/-- Pointwise evaluation of `ridgeCondMomentPlus`. -/
@[simp, grind =]
theorem ridgeCondMomentPlus_apply (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) (τ : Fin p → ℝ)
    (σ α : ℝ) (j : Fin p) (y : EuclideanSpace ℝ (Fin n)) :
    ridgeCondMomentPlus X lam τ σ α j y =
      ((σ / ‖ridgeRow X lam j‖) *
        gaussianPDFReal 0 1
          ((τ j - ⟪ridgeRow X lam j, y⟫_ℝ) / (σ * √α * ‖ridgeRow X lam j‖))) •
        ridgeRow X lam j :=
  rfl

/-- Measurability of `ridgeCondMomentPlus`. -/
@[fun_prop]
theorem measurable_ridgeCondMomentPlus (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) (τ : Fin p → ℝ)
    (σ α : ℝ) (j : Fin p) :
    Measurable (ridgeCondMomentPlus X lam τ σ α j) := by
  have harg : Measurable (fun y : EuclideanSpace ℝ (Fin n) ↦
      (τ j - ⟪ridgeRow X lam j, y⟫_ℝ) / (σ * √α * ‖ridgeRow X lam j‖)) :=
    (measurable_const.sub (innerSL ℝ (ridgeRow X lam j)).continuous.measurable).div_const _
  exact (measurable_const.mul ((measurable_gaussianPDFReal 0 1).comp harg)).smul_const _

/-- Lower half-space conditional expectation `q_{j,-,α}(y)`. -/
def ridgeCondMomentMinus (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) (τ : Fin p → ℝ)
    (σ α : ℝ) (j : Fin p) (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  -((σ / ‖ridgeRow X lam j‖) *
    gaussianPDFReal 0 1
      ((τ j + ⟪ridgeRow X lam j, y⟫_ℝ) / (σ * √α * ‖ridgeRow X lam j‖))) •
    ridgeRow X lam j

/-- Unfolding lemma for `ridgeCondMomentMinus`. -/
theorem ridgeCondMomentMinus_def (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) (τ : Fin p → ℝ)
    (σ α : ℝ) (j : Fin p) :
    ridgeCondMomentMinus X lam τ σ α j = fun y ↦
      -((σ / ‖ridgeRow X lam j‖) *
        gaussianPDFReal 0 1
          ((τ j + ⟪ridgeRow X lam j, y⟫_ℝ) / (σ * √α * ‖ridgeRow X lam j‖))) •
        ridgeRow X lam j :=
  rfl

/-- Pointwise evaluation of `ridgeCondMomentMinus`. -/
@[simp, grind =]
theorem ridgeCondMomentMinus_apply (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) (τ : Fin p → ℝ)
    (σ α : ℝ) (j : Fin p) (y : EuclideanSpace ℝ (Fin n)) :
    ridgeCondMomentMinus X lam τ σ α j y =
      -((σ / ‖ridgeRow X lam j‖) *
        gaussianPDFReal 0 1
          ((τ j + ⟪ridgeRow X lam j, y⟫_ℝ) / (σ * √α * ‖ridgeRow X lam j‖))) •
        ridgeRow X lam j :=
  rfl

/-- Measurability of `ridgeCondMomentMinus`. -/
@[fun_prop]
theorem measurable_ridgeCondMomentMinus (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ)
    (τ : Fin p → ℝ) (σ α : ℝ) (j : Fin p) :
    Measurable (ridgeCondMomentMinus X lam τ σ α j) := by
  have harg : Measurable (fun y : EuclideanSpace ℝ (Fin n) ↦
      (τ j + ⟪ridgeRow X lam j, y⟫_ℝ) / (σ * √α * ‖ridgeRow X lam j‖)) :=
    (measurable_const.add (innerSL ℝ (ridgeRow X lam j)).continuous.measurable).div_const _
  have hc : Measurable (fun y : EuclideanSpace ℝ (Fin n) ↦
      -((σ / ‖ridgeRow X lam j‖) *
        gaussianPDFReal 0 1
          ((τ j + ⟪ridgeRow X lam j, y⟫_ℝ) / (σ * √α * ‖ridgeRow X lam j‖)))) :=
    (measurable_const.mul ((measurable_gaussianPDFReal 0 1).comp harg)).neg
  simpa only [ridgeCondMomentMinus_def, neg_smul] using hc.smul_const (ridgeRow X lam j)

/-- Combined conditional expectation `q_{j,α}(y) = q_{j,+,α}(y) + q_{j,-,α}(y)`. -/
def ridgeCondMoment (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) (τ : Fin p → ℝ)
    (σ α : ℝ) (j : Fin p) (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  ridgeCondMomentPlus X lam τ σ α j y + ridgeCondMomentMinus X lam τ σ α j y

/-- Unfolding lemma for `ridgeCondMoment`. -/
theorem ridgeCondMoment_def (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) (τ : Fin p → ℝ)
    (σ α : ℝ) (j : Fin p) :
    ridgeCondMoment X lam τ σ α j = fun y ↦
      ridgeCondMomentPlus X lam τ σ α j y + ridgeCondMomentMinus X lam τ σ α j y :=
  rfl

/-- Pointwise evaluation of `ridgeCondMoment`. -/
@[simp, grind =]
theorem ridgeCondMoment_apply (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) (τ : Fin p → ℝ)
    (σ α : ℝ) (j : Fin p) (y : EuclideanSpace ℝ (Fin n)) :
    ridgeCondMoment X lam τ σ α j y =
      ridgeCondMomentPlus X lam τ σ α j y + ridgeCondMomentMinus X lam τ σ α j y :=
  rfl

/-- Measurability of `ridgeCondMoment`. -/
@[fun_prop]
theorem measurable_ridgeCondMoment (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) (τ : Fin p → ℝ)
    (σ α : ℝ) (j : Fin p) :
    Measurable (ridgeCondMoment X lam τ σ α j) :=
  (measurable_ridgeCondMomentPlus X lam τ σ α j).add
    (measurable_ridgeCondMomentMinus X lam τ σ α j)

private lemma condExp_indep_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y ωk : Ω → EuclideanSpace ℝ (Fin n)} {σ : ℝ}
    (hY : Measurable Y)
    (hωk : HasLaw ωk (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))) P)
    (hIndep : IndepFun ωk Y P)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hf_meas : Measurable (Function.uncurry f))
    (hf_bound : ∀ y w, ‖f y w‖ ≤ ‖w‖)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hg_meas : Measurable g)
    (hg_eq : ∀ y,
      ∫ w, f y w ∂(multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))) = g y)
    (hg_bound : ∃ C : ℝ, ∀ y, ‖g y‖ ≤ C) :
    P[fun x ↦ f (Y x) (ωk x) | MeasurableSpace.comap Y inferInstance] =ᵐ[P]
      fun x ↦ g (Y x) := by
  have hP : IsProbabilityMeasure P := hωk.isProbabilityMeasure
  let γ : Measure (EuclideanSpace ℝ (Fin n)) := multivariateGaussian 0 (σ ^ 2 • 1)
  have hf_int : Integrable (fun x ↦ f (Y x) (ωk x)) P := by
    refine hωk.hasGaussianLaw.integrable.norm.mono' ?_
      (ae_of_all _ fun x ↦ hf_bound (Y x) (ωk x))
    exact (hf_meas.comp (hY.prodMk hωk.aemeasurable.measurable_mk)).aestronglyMeasurable.congr
      (by filter_upwards [hωk.aemeasurable.ae_eq_mk] with x hx; simp [hx])
  have hg_int : Integrable (fun x ↦ g (Y x)) P := by
    obtain ⟨C, hC⟩ := hg_bound
    exact Integrable.of_bound ((hg_meas.comp hY).aestronglyMeasurable) C
      (ae_of_all _ fun x ↦ hC (Y x))
  have hgm : AEStronglyMeasurable[MeasurableSpace.comap Y inferInstance] (fun x ↦ g (Y x)) P :=
    (hg_meas.comp (comap_measurable Y)).stronglyMeasurable.aestronglyMeasurable
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hY.comap_le hf_int
    (fun s _ _ ↦ hg_int.integrableOn) ?_ hgm
  rintro s ⟨t, ht, rfl⟩ _
  have hprod_eq : P.map (fun x ↦ (Y x, ωk x)) = (P.map Y).prod γ := by
    dsimp only [γ]
    rw [← hωk.map_eq]
    exact (indepFun_iff_map_prod_eq_prod_map_map hY.aemeasurable hωk.aemeasurable).mp hIndep.symm
  have hf_map_int : Integrable (Function.uncurry f) (((P.map Y).restrict t).prod γ) := by
    have h1 : Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ ‖z.2‖)
        (((P.map Y).restrict t).prod γ) :=
      (IsGaussian.integrable_id (μ := γ)).norm.comp_snd (μ := (P.map Y).restrict t)
    refine h1.mono' hf_meas.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    have hle : ‖Function.uncurry f z‖ ≤ ‖z.2‖ := hf_bound z.1 z.2
    simpa only [Real.norm_of_nonneg (norm_nonneg z.2)] using hle
  have hL : ∫ x in Y ⁻¹' t, g (Y x) ∂P = ∫ y in t, g y ∂(P.map Y) :=
    (setIntegral_map ht hg_meas.aestronglyMeasurable hY.aemeasurable).symm
  have hR : ∫ x in Y ⁻¹' t, f (Y x) (ωk x) ∂P = ∫ y in t, g y ∂(P.map Y) := by
    have hpre : (fun x ↦ (Y x, ωk x)) ⁻¹' (t ×ˢ Set.univ) = Y ⁻¹' t := by
      ext x
      simp
    change ∫ x in Y ⁻¹' t, Function.uncurry f (Y x, ωk x) ∂P = _
    rw [← hpre, ← setIntegral_map (ht.prod MeasurableSet.univ)
        hf_meas.aestronglyMeasurable (hY.aemeasurable.prodMk hωk.aemeasurable),
      hprod_eq, ← Measure.prod_restrict t Set.univ, Measure.restrict_univ,
      integral_prod _ hf_map_int]
    exact setIntegral_congr_fun ht fun y _ ↦ hg_eq y
  rw [hL, hR]

private lemma gaussianPDFReal_zero_one_le (u : ℝ) : gaussianPDFReal 0 1 u ≤ 1 := by
  rw [TauCeti.Probability.gaussianPDFReal_zero_one]
  have h1 : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := by
    refine inv_le_one_of_one_le₀ (Real.le_sqrt_of_sq_le ?_)
    nlinarith [Real.two_le_pi]
  have h2 : Real.exp (-(u ^ 2 / 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    linarith [sq_nonneg u]
  calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(u ^ 2 / 2))
      ≤ (Real.sqrt (2 * Real.pi))⁻¹ * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ 1 * 1 := mul_le_mul_of_nonneg_right h1 zero_le_one
    _ = 1 := one_mul 1

private lemma condExp_indicator_ridgeThresh_sign_ae_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y ωk : Ω → EuclideanSpace ℝ (Fin n)} {X : Matrix (Fin n) (Fin p) ℝ}
    {lam : ℝ} {τ : Fin p → ℝ} {σ α : ℝ} {j : Fin p} (s : ℝ) (hs : s = 1 ∨ s = -1)
    (hα : 0 < α) (hσ : 0 < σ) (hj : j ∈ activeRidgeSet X lam) (hY : Measurable Y)
    (hωk : HasLaw ωk (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))) P)
    (hIndep : IndepFun ωk Y P) :
    P[fun x ↦ if 0 < s * ⟪ridgeRow X lam j, Y x + √α • ωk x⟫_ℝ - τ j then ωk x else 0 |
        MeasurableSpace.comap Y inferInstance] =ᵐ[P]
      fun x ↦
        (s * (σ / ‖ridgeRow X lam j‖) *
          gaussianPDFReal 0 1
            ((τ j - s * ⟪ridgeRow X lam j, Y x⟫_ℝ) / (σ * √α * ‖ridgeRow X lam j‖))) •
          ridgeRow X lam j := by
  let c : EuclideanSpace ℝ (Fin n) := ridgeRow X lam j
  have hc_ne : c ≠ 0 := (mem_activeRidgeSet_iff X lam j).mp hj
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc_ne
  let sc : EuclideanSpace ℝ (Fin n) := s • c
  have hsc_ne : sc ≠ 0 := by
    rcases hs with rfl | rfl <;> simp [sc, hc_ne]
  have hsc_norm : ‖sc‖ = ‖c‖ := by
    rcases hs with rfl | rfl <;> simp [sc]
  let f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun y w ↦ if 0 < s * ⟪c, y + √α • w⟫_ℝ - τ j then w else 0
  have hf_meas : Measurable (Function.uncurry f) := by
    refine measurable_snd.ite ?_ measurable_const
    exact measurableSet_lt measurable_const
      ((measurable_const.mul ((innerSL ℝ c).continuous.measurable.comp
        (measurable_fst.add (measurable_snd.const_smul (√α))))).sub_const _)
  have hf_bound (y w : EuclideanSpace ℝ (Fin n)) : ‖f y w‖ ≤ ‖w‖ := by
    dsimp only [f]
    split_ifs <;> simp
  let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y ↦
    (s * (σ / ‖c‖) *
      gaussianPDFReal 0 1 ((τ j - s * ⟪c, y⟫_ℝ) / (σ * √α * ‖c‖))) • c
  have hg_meas : Measurable g := by
    have harg : Measurable (fun y : EuclideanSpace ℝ (Fin n) ↦
        (τ j - s * ⟪c, y⟫_ℝ) / (σ * √α * ‖c‖)) :=
      (measurable_const.sub (measurable_const.mul
        (innerSL ℝ c).continuous.measurable)).div_const _
    exact (measurable_const.mul ((measurable_gaussianPDFReal 0 1).comp harg)).smul_const c
  have hg_eq (y : EuclideanSpace ℝ (Fin n)) :
      ∫ w, f y w ∂(multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))) = g y := by
    have hsqrt : 0 < √α := Real.sqrt_pos.mpr hα
    have hcond (w : EuclideanSpace ℝ (Fin n)) :
        0 < s * ⟪c, y + √α • w⟫_ℝ - τ j ↔ (τ j - s * ⟪c, y⟫_ℝ) / √α < ⟪sc, w⟫_ℝ := by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_left, div_lt_iff₀' hsqrt]
      constructor <;> intro h <;> linarith
    have hf_eq :
        (fun w ↦ f y w) = fun w ↦ if (τ j - s * ⟪c, y⟫_ℝ) / √α < ⟪sc, w⟫_ℝ then w else 0 := by
      ext w
      dsimp only [f]
      rw [if_congr (hcond w) rfl rfl]
    have hid_law : HasLaw (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
        (multivariateGaussian 0 (σ ^ 2 • 1)) (multivariateGaussian 0 (σ ^ 2 • 1)) :=
      ⟨aemeasurable_id, Measure.map_id⟩
    have hint_gt := integral_indicator_gt_gaussian hid_law hσ hsc_ne ((τ j - s * ⟪c, y⟫_ℝ) / √α)
    simp only [id_eq] at hint_gt
    rw [hf_eq, hint_gt, hsc_norm]
    dsimp only [g, sc]
    rw [smul_smul]
    congr 1
    rw [show (τ j - s * ⟪c, y⟫_ℝ) / √α / (σ * ‖c‖) =
        (τ j - s * ⟪c, y⟫_ℝ) / (σ * √α * ‖c‖) by ring]
    ring
  refine condExp_indep_eq hY hωk hIndep f hf_meas hf_bound g hg_meas hg_eq ⟨σ, fun y ↦ ?_⟩
  dsimp only [g]
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul]
  have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  rw [hs_abs, one_mul, abs_of_nonneg (div_nonneg hσ.le (norm_nonneg _)),
    abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
  calc
    (σ / ‖c‖) * gaussianPDFReal 0 1 ((τ j - s * ⟪c, y⟫_ℝ) / (σ * √α * ‖c‖)) * ‖c‖
        = σ * gaussianPDFReal 0 1 ((τ j - s * ⟪c, y⟫_ℝ) / (σ * √α * ‖c‖)) := by
          field_simp [hc_pos.ne']
    _ ≤ σ * 1 := mul_le_mul_of_nonneg_left (gaussianPDFReal_zero_one_le _) hσ.le
    _ = σ := mul_one σ

/-- Conditional first-moment identity for the upper ridge threshold indicator:
`P[ωk 1{h_{j,+}(Y + √α ωk) > 0} | Y] =ᵐ[P] q_{j,+,α}(Y)`. -/
theorem condExp_indicator_ridgeThreshPlus_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y ωk : Ω → EuclideanSpace ℝ (Fin n)} {X : Matrix (Fin n) (Fin p) ℝ} {lam : ℝ}
    {τ : Fin p → ℝ} {σ α : ℝ} {j : Fin p} (hα : 0 < α) (hσ : 0 < σ)
    (hj : j ∈ activeRidgeSet X lam) (hY : Measurable Y)
    (hωk : HasLaw ωk (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))) P)
    (hIndep : IndepFun ωk Y P) :
    P[fun x ↦ if 0 < ridgeThreshPlus X lam τ j (Y x + √α • ωk x) then ωk x else 0 |
        MeasurableSpace.comap Y inferInstance] =ᵐ[P]
      fun x ↦ ridgeCondMomentPlus X lam τ σ α j (Y x) := by
  have h := condExp_indicator_ridgeThresh_sign_ae_eq (X := X) (lam := lam) (τ := τ) (j := j)
    1 (Or.inl rfl) hα hσ hj hY hωk hIndep
  simpa [ridgeThreshPlus_apply, ridgeCondMomentPlus_apply] using h

/-- Conditional first-moment identity for the lower ridge threshold indicator:
`P[ωk 1{h_{j,-}(Y + √α ωk) > 0} | Y] =ᵐ[P] q_{j,-,α}(Y)`. -/
theorem condExp_indicator_ridgeThreshMinus_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y ωk : Ω → EuclideanSpace ℝ (Fin n)} {X : Matrix (Fin n) (Fin p) ℝ} {lam : ℝ}
    {τ : Fin p → ℝ} {σ α : ℝ} {j : Fin p} (hα : 0 < α) (hσ : 0 < σ)
    (hj : j ∈ activeRidgeSet X lam) (hY : Measurable Y)
    (hωk : HasLaw ωk (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))) P)
    (hIndep : IndepFun ωk Y P) :
    P[fun x ↦ if 0 < ridgeThreshMinus X lam τ j (Y x + √α • ωk x) then ωk x else 0 |
        MeasurableSpace.comap Y inferInstance] =ᵐ[P]
      fun x ↦ ridgeCondMomentMinus X lam τ σ α j (Y x) := by
  have h := condExp_indicator_ridgeThresh_sign_ae_eq (X := X) (lam := lam) (τ := τ) (j := j)
    (-1) (Or.inr rfl) hα hσ hj hY hωk hIndep
  simpa [ridgeThreshMinus_apply, ridgeCondMomentMinus_apply, add_comm] using h

private lemma indicator_abs_gt_eq_add {z τ : ℝ} (hτ : 0 ≤ τ)
    (w : EuclideanSpace ℝ (Fin n)) :
    (if τ < |z| then w else 0) =
      (if 0 < z - τ then w else 0) + (if 0 < -z - τ then w else 0) := by
  by_cases hp : 0 < z - τ <;> by_cases hm : 0 < -z - τ
  · exfalso
    linarith
  · have habs : τ < |z| := by
      rw [lt_abs]
      left
      linarith
    simp [hp, hm, habs]
  · have habs : τ < |z| := by
      rw [lt_abs]
      right
      linarith
    simp [hp, hm, habs]
  · have habs : ¬ τ < |z| := by
      rw [not_lt, abs_le]
      constructor <;> linarith
    simp [hp, hm, habs]

private lemma aesm_indicator_score {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y ωk : Ω → EuclideanSpace ℝ (Fin n)} {σ : ℝ}
    (hY : Measurable Y)
    (hωk : HasLaw ωk (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))) P)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : Measurable h) (α : ℝ) :
    AEStronglyMeasurable
      (fun x ↦ if 0 < h (Y x + √α • ωk x) then ωk x else 0) P := by
  let s : Set Ω := {x | 0 < h (Y x + √α • hωk.aemeasurable.mk ωk x)}
  have hs : MeasurableSet s :=
    measurableSet_lt measurable_const
      (hh.comp (hY.add (hωk.aemeasurable.measurable_mk.const_smul (√α))))
  refine (hωk.hasGaussianLaw.integrable.aestronglyMeasurable.indicator hs).congr ?_
  filter_upwards [hωk.aemeasurable.ae_eq_mk] with x hx
  dsimp only [s]
  rw [Set.indicator_apply]
  simp only [Set.mem_ofPred_eq, ← hx]

/-- Closed-form conditional expectation for the hard-thresholded ridge indicator:
`P[ωk 1{|⟪c_j, Y + √α ωk⟫| > τ_j} | Y] =ᵐ[P] q_{j,α}(Y)` when `0 ≤ τ j`. -/
theorem condExp_indicator_hardThreshold_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y ωk : Ω → EuclideanSpace ℝ (Fin n)} {X : Matrix (Fin n) (Fin p) ℝ} {lam : ℝ}
    {τ : Fin p → ℝ} {σ α : ℝ} {j : Fin p} (hα : 0 < α) (hσ : 0 < σ) (hτ : 0 ≤ τ j)
    (hj : j ∈ activeRidgeSet X lam) (hY : Measurable Y)
    (hωk : HasLaw ωk (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))) P)
    (hIndep : IndepFun ωk Y P) :
    P[fun x ↦ if τ j < |⟪ridgeRow X lam j, Y x + √α • ωk x⟫_ℝ| then ωk x else 0 |
        MeasurableSpace.comap Y inferInstance] =ᵐ[P]
      fun x ↦ ridgeCondMoment X lam τ σ α j (Y x) := by
  let fPlus : Ω → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ if 0 < ridgeThreshPlus X lam τ j (Y x + √α • ωk x) then ωk x else 0
  let fMinus : Ω → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ if 0 < ridgeThreshMinus X lam τ j (Y x + √α • ωk x) then ωk x else 0
  have hf_eq :
      (fun x ↦ if τ j < |⟪ridgeRow X lam j, Y x + √α • ωk x⟫_ℝ| then ωk x else 0) =
        fPlus + fMinus := by
    ext x i
    simpa [fPlus, fMinus, ridgeThreshPlus_apply, ridgeThreshMinus_apply] using
      congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i)
        (indicator_abs_gt_eq_add hτ (ωk x))
  have hp_int : Integrable fPlus P :=
    hωk.hasGaussianLaw.integrable.mono
      (aesm_indicator_score hY hωk (measurable_ridgeThreshPlus X lam τ j) α)
      (ae_of_all _ fun x ↦ by dsimp only [fPlus]; split_ifs <;> simp)
  have hm_int : Integrable fMinus P :=
    hωk.hasGaussianLaw.integrable.mono
      (aesm_indicator_score hY hωk (measurable_ridgeThreshMinus X lam τ j) α)
      (ae_of_all _ fun x ↦ by dsimp only [fMinus]; split_ifs <;> simp)
  rw [hf_eq]
  filter_upwards [condExp_add hp_int hm_int (MeasurableSpace.comap Y inferInstance),
    condExp_indicator_ridgeThreshPlus_ae_eq hα hσ hj hY hωk hIndep,
    condExp_indicator_ridgeThreshMinus_ae_eq hα hσ hj hY hωk hIndep] with x hadd hp hm
  simp only [Pi.add_apply] at hadd
  rw [hadd, hp, hm, ridgeCondMoment_apply]

/-- Specialized control variate `V^HT_α` for the hard-thresholded ridge estimator. -/
def hardThresholdControlVariate {Ω : Type*} {K : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) (τ : Fin p → ℝ)
    (Y : Ω → EuclideanSpace ℝ (Fin n)) (ω : Fin K → Ω → EuclideanSpace ℝ (Fin n))
    (σ α : ℝ) : Ω → ℝ :=
  fun x ↦ (2 / ((K : ℝ) * √α)) * ∑ k : Fin K, ∑ j ∈ activeRidgeSet X lam,
    ⟪ridgeJumpAmp X lam j (Y x),
      ridgeCondMoment X lam τ σ α j (Y x) -
        (if τ j < |⟪ridgeRow X lam j, Y x + √α • ω k x⟫_ℝ| then ω k x else 0)⟫_ℝ

/-- Unfolding lemma for `hardThresholdControlVariate`. -/
theorem hardThresholdControlVariate_def {Ω : Type*} {K : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) (τ : Fin p → ℝ)
    (Y : Ω → EuclideanSpace ℝ (Fin n)) (ω : Fin K → Ω → EuclideanSpace ℝ (Fin n))
    (σ α : ℝ) :
    hardThresholdControlVariate X lam τ Y ω σ α =
      fun x ↦ (2 / ((K : ℝ) * √α)) * ∑ k : Fin K, ∑ j ∈ activeRidgeSet X lam,
        ⟪ridgeJumpAmp X lam j (Y x),
          ridgeCondMoment X lam τ σ α j (Y x) -
            (if τ j < |⟪ridgeRow X lam j, Y x + √α • ω k x⟫_ℝ| then ω k x else 0)⟫_ℝ :=
  rfl

/-- Pointwise evaluation of `hardThresholdControlVariate`. -/
@[simp, grind =]
theorem hardThresholdControlVariate_apply {Ω : Type*} {K : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) (τ : Fin p → ℝ)
    (Y : Ω → EuclideanSpace ℝ (Fin n)) (ω : Fin K → Ω → EuclideanSpace ℝ (Fin n))
    (σ α : ℝ) (x : Ω) :
    hardThresholdControlVariate X lam τ Y ω σ α x =
      (2 / ((K : ℝ) * √α)) * ∑ k : Fin K, ∑ j ∈ activeRidgeSet X lam,
        ⟪ridgeJumpAmp X lam j (Y x),
          ridgeCondMoment X lam τ σ α j (Y x) -
            (if τ j < |⟪ridgeRow X lam j, Y x + √α • ω k x⟫_ℝ| then ω k x else 0)⟫_ℝ :=
  rfl

/-- Control-variate-adjusted hard-thresholded ridge cross-validation estimator
`CV^HT_α + V^HT_α`. -/
def adjustedHardThresholdEstimator {Ω : Type*} {K : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) (τ : Fin p → ℝ)
    (Y : Ω → EuclideanSpace ℝ (Fin n)) (ω : Fin K → Ω → EuclideanSpace ℝ (Fin n))
    (σ α : ℝ) : Ω → ℝ :=
  fun x ↦ cvEstimator Y ω (hardThresholdRidgeEstimator X lam τ) α x +
    hardThresholdControlVariate X lam τ Y ω σ α x

/-- Unfolding lemma for `adjustedHardThresholdEstimator`. -/
theorem adjustedHardThresholdEstimator_def {Ω : Type*} {K : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) (τ : Fin p → ℝ)
    (Y : Ω → EuclideanSpace ℝ (Fin n)) (ω : Fin K → Ω → EuclideanSpace ℝ (Fin n))
    (σ α : ℝ) :
    adjustedHardThresholdEstimator X lam τ Y ω σ α =
      fun x ↦ cvEstimator Y ω (hardThresholdRidgeEstimator X lam τ) α x +
        hardThresholdControlVariate X lam τ Y ω σ α x :=
  rfl

/-- Pointwise evaluation of `adjustedHardThresholdEstimator`. -/
@[simp, grind =]
theorem adjustedHardThresholdEstimator_apply {Ω : Type*} {K : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) (τ : Fin p → ℝ)
    (Y : Ω → EuclideanSpace ℝ (Fin n)) (ω : Fin K → Ω → EuclideanSpace ℝ (Fin n))
    (σ α : ℝ) (x : Ω) :
    adjustedHardThresholdEstimator X lam τ Y ω σ α x =
      cvEstimator Y ω (hardThresholdRidgeEstimator X lam τ) α x +
        hardThresholdControlVariate X lam τ Y ω σ α x :=
  rfl

/-- Almost-sure identification of `hardThresholdControlVariate` with the general piecewise-smooth
control variate `cvControlVariate`. -/
theorem hardThresholdControlVariate_ae_eq_cvControlVariate {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {K : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) {τ : Fin p → ℝ}
    (hτ : ∀ j : Fin p, 0 ≤ τ j) (Y : Ω → EuclideanSpace ℝ (Fin n))
    (ω : Fin K → Ω → EuclideanSpace ℝ (Fin n)) {σ α : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hY : Measurable Y)
    (hω : ∀ k : Fin K, HasLaw (ω k) (multivariateGaussian 0 (σ ^ 2 • 1)) P)
    (hIndep : ∀ k : Fin K, IndepFun (ω k) Y P) :
    hardThresholdControlVariate X lam τ Y ω σ α =ᵐ[P]
      cvControlVariate P Y ω (hardThresholdRidgeAmp X lam)
        (hardThresholdRidgeThresh X lam τ) α := by
  have hae_k : ∀ᵐ x ∂P, ∀ k : Fin K, ∀ jb : { j : Fin p // j ∈ activeRidgeSet X lam } × Bool,
      cvControlVariateTerm P Y (ω k)
        (if jb.2 then ridgeThreshPlus X lam τ jb.1.1 else ridgeThreshMinus X lam τ jb.1.1) α x =
        (if jb.2 then ridgeCondMomentPlus X lam τ σ α jb.1.1 (Y x)
          else ridgeCondMomentMinus X lam τ σ α jb.1.1 (Y x)) -
        (if 0 < (if jb.2 then ridgeThreshPlus X lam τ jb.1.1 (Y x + √α • ω k x)
            else ridgeThreshMinus X lam τ jb.1.1 (Y x + √α • ω k x)) then ω k x else 0) := by
    rw [ae_all_iff]
    intro k
    rw [ae_all_iff]
    rintro ⟨⟨j, hj⟩, b⟩
    cases b
    · filter_upwards [condExp_indicator_ridgeThreshMinus_ae_eq (τ := τ) hα hσ hj hY (hω k)
        (hIndep k)] with x hx
      rw [cvControlVariateTerm_apply]
      simp only [Bool.false_eq_true, ↓reduceIte] at hx ⊢
      rw [hx]
    · filter_upwards [condExp_indicator_ridgeThreshPlus_ae_eq (τ := τ) hα hσ hj hY (hω k)
        (hIndep k)] with x hx
      rw [cvControlVariateTerm_apply]
      simp only [↓reduceIte] at hx ⊢
      rw [hx]
  filter_upwards [hae_k] with x hx
  rw [hardThresholdControlVariate_apply, cvControlVariate_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hre :
      (∑ l : Fin (2 * (activeRidgeSet X lam).card),
          ⟪hardThresholdRidgeAmp X lam l (Y x),
            cvControlVariateTerm P Y (ω k) (hardThresholdRidgeThresh X lam τ l) α x⟫_ℝ) =
        ∑ jb : { j : Fin p // j ∈ activeRidgeSet X lam } × Bool,
          ⟪ridgeJumpAmp X lam jb.1.1 (Y x),
            cvControlVariateTerm P Y (ω k)
              (if jb.2 then ridgeThreshPlus X lam τ jb.1.1 else ridgeThreshMinus X lam τ jb.1.1)
              α x⟫_ℝ := by
    refine Equiv.sum_comp (activeRidgeThresholdEquiv X lam)
      (fun jb : { j : Fin p // j ∈ activeRidgeSet X lam } × Bool ↦
        ⟪ridgeJumpAmp X lam jb.1.1 (Y x),
          cvControlVariateTerm P Y (ω k)
            (if jb.2 then ridgeThreshPlus X lam τ jb.1.1 else ridgeThreshMinus X lam τ jb.1.1)
            α x⟫_ℝ)
  rw [hre, Fintype.sum_prod_type]
  have hterm (j : { j : Fin p // j ∈ activeRidgeSet X lam }) :
      (∑ b : Bool,
          ⟪ridgeJumpAmp X lam j.1 (Y x),
            cvControlVariateTerm P Y (ω k)
              (if b then ridgeThreshPlus X lam τ j.1 else ridgeThreshMinus X lam τ j.1)
              α x⟫_ℝ) =
        ⟪ridgeJumpAmp X lam j.1 (Y x),
          ridgeCondMoment X lam τ σ α j.1 (Y x) -
            (if τ j.1 < |⟪ridgeRow X lam j.1, Y x + √α • ω k x⟫_ℝ| then ω k x else 0)⟫_ℝ := by
    rw [Fintype.sum_bool, hx k (j, true), hx k (j, false), ← inner_add_right]
    congr 1
    simp only [↓reduceIte, Bool.false_eq_true, ridgeCondMoment_apply]
    have hadd := indicator_abs_gt_eq_add (hτ j.1) (ω k x)
      (z := ⟪ridgeRow X lam j.1, Y x + √α • ω k x⟫_ℝ)
    simp only [ridgeThreshPlus_apply, ridgeThreshMinus_apply] at hadd ⊢
    rw [hadd]
    abel_nf
  simp_rw [hterm]
  symm
  exact Finset.sum_coe_sort (activeRidgeSet X lam) (fun j ↦
    ⟪ridgeJumpAmp X lam j (Y x),
      ridgeCondMoment X lam τ σ α j (Y x) -
        (if τ j < |⟪ridgeRow X lam j, Y x + √α • ω k x⟫_ℝ| then ω k x else 0)⟫_ℝ)

/-- Almost-sure identification of `adjustedHardThresholdEstimator` with `adjustedCvEstimator`. -/
theorem adjustedHardThresholdEstimator_ae_eq_adjustedCvEstimator {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {K : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) {τ : Fin p → ℝ}
    (hτ : ∀ j : Fin p, 0 ≤ τ j) (Y : Ω → EuclideanSpace ℝ (Fin n))
    (ω : Fin K → Ω → EuclideanSpace ℝ (Fin n)) {σ α : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hY : Measurable Y)
    (hω : ∀ k : Fin K, HasLaw (ω k) (multivariateGaussian 0 (σ ^ 2 • 1)) P)
    (hIndep : ∀ k : Fin K, IndepFun (ω k) Y P) :
    adjustedHardThresholdEstimator X lam τ Y ω σ α =ᵐ[P]
      adjustedCvEstimator P Y ω 0 (hardThresholdRidgeAmp X lam)
        (hardThresholdRidgeThresh X lam τ) α := by
  have hest :
      hardThresholdRidgeEstimator X lam τ =
        piecewiseSmoothEstimator 0 (hardThresholdRidgeAmp X lam)
          (hardThresholdRidgeThresh X lam τ) := by
    ext y i
    exact congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i)
      (hardThresholdRidgeEstimator_eq_piecewiseSmoothEstimator X lam hτ y)
  filter_upwards [hardThresholdControlVariate_ae_eq_cvControlVariate X lam hτ Y ω hα hσ hY hω
      hIndep] with x hx
  rw [adjustedHardThresholdEstimator_apply, adjustedCvEstimator_apply, hest, hx]

/-- Closed-form computational expansion of `hardThresholdControlVariate`. -/
theorem hardThresholdControlVariate_eq {Ω : Type*} {K : ℕ} (hK : 0 < K)
    (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) (τ : Fin p → ℝ)
    (Y : Ω → EuclideanSpace ℝ (Fin n)) (ω : Fin K → Ω → EuclideanSpace ℝ (Fin n))
    (σ α : ℝ) (x : Ω) :
    hardThresholdControlVariate X lam τ Y ω σ α x =
      (2 / √α) * ∑ j ∈ activeRidgeSet X lam,
        (σ * ⟪ridgeRow X lam j, Y x⟫_ℝ * ⟪designCol X j, ridgeRow X lam j⟫_ℝ /
          ‖ridgeRow X lam j‖) *
          (gaussianPDFReal 0 1
              ((τ j - ⟪ridgeRow X lam j, Y x⟫_ℝ) / (σ * √α * ‖ridgeRow X lam j‖)) -
            gaussianPDFReal 0 1
              ((τ j + ⟪ridgeRow X lam j, Y x⟫_ℝ) / (σ * √α * ‖ridgeRow X lam j‖))) -
      (2 / ((K : ℝ) * √α)) * ∑ k : Fin K, ∑ j ∈ activeRidgeSet X lam,
        ⟪ridgeRow X lam j, Y x⟫_ℝ * ⟪designCol X j, ω k x⟫_ℝ *
          (if τ j < |⟪ridgeRow X lam j, Y x + √α • ω k x⟫_ℝ| then 1 else 0) := by
  rw [hardThresholdControlVariate_apply]
  have hterm (k : Fin K) (j : Fin p) :
      ⟪ridgeJumpAmp X lam j (Y x),
          ridgeCondMoment X lam τ σ α j (Y x) -
            (if τ j < |⟪ridgeRow X lam j, Y x + √α • ω k x⟫_ℝ| then ω k x else 0)⟫_ℝ =
        (σ * ⟪ridgeRow X lam j, Y x⟫_ℝ * ⟪designCol X j, ridgeRow X lam j⟫_ℝ /
          ‖ridgeRow X lam j‖) *
          (gaussianPDFReal 0 1
              ((τ j - ⟪ridgeRow X lam j, Y x⟫_ℝ) / (σ * √α * ‖ridgeRow X lam j‖)) -
            gaussianPDFReal 0 1
              ((τ j + ⟪ridgeRow X lam j, Y x⟫_ℝ) / (σ * √α * ‖ridgeRow X lam j‖))) -
        ⟪ridgeRow X lam j, Y x⟫_ℝ * ⟪designCol X j, ω k x⟫_ℝ *
          (if τ j < |⟪ridgeRow X lam j, Y x + √α • ω k x⟫_ℝ| then 1 else 0) := by
    rw [inner_sub_right, ridgeCondMoment_apply, inner_add_right, ridgeJumpAmp_apply,
      ridgeCondMomentPlus_apply, ridgeCondMomentMinus_apply, neg_smul, inner_neg_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right]
    have htail :
        ⟪⟪ridgeRow X lam j, Y x⟫_ℝ • designCol X j,
            (if τ j < |⟪ridgeRow X lam j, Y x + √α • ω k x⟫_ℝ| then ω k x else 0)⟫_ℝ =
          ⟪ridgeRow X lam j, Y x⟫_ℝ * ⟪designCol X j, ω k x⟫_ℝ *
            (if τ j < |⟪ridgeRow X lam j, Y x + √α • ω k x⟫_ℝ| then 1 else 0) := by
      split_ifs <;> simp [real_inner_smul_left]
    rw [htail]
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_sub]
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  congr 1
  field_simp [hK0]

/-- The specialized hard-thresholded ridge control variate has `P`-a.e. zero conditional
expectation given `Y`. -/
theorem condExp_hardThresholdControlVariate_ae_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {K : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) {τ : Fin p → ℝ}
    (hτ : ∀ j : Fin p, 0 ≤ τ j) {Y : Ω → EuclideanSpace ℝ (Fin n)}
    {ω : Fin K → Ω → EuclideanSpace ℝ (Fin n)} {σ α : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hY : Measurable Y) (hY_lp : MemLp Y 2 P)
    (hω : ∀ k : Fin K, HasLaw (ω k) (multivariateGaussian 0 (σ ^ 2 • 1)) P)
    (hIndep : ∀ k : Fin K, IndepFun (ω k) Y P) :
    P[hardThresholdControlVariate X lam τ Y ω σ α | MeasurableSpace.comap Y inferInstance] =ᵐ[P]
      0 := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · have hzero : hardThresholdControlVariate X lam τ Y ω σ α = 0 := by
      ext x
      simp [hardThresholdControlVariate_apply]
    rw [hzero, condExp_zero]
  · have hP : IsProbabilityMeasure P := (hω ⟨0, hK⟩).isProbabilityMeasure
    have ha_lp (l : Fin (2 * (activeRidgeSet X lam).card)) :
        MemLp (fun x ↦ hardThresholdRidgeAmp X lam l (Y x)) 2 P := by
      let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
        (innerSL ℝ (ridgeRow X lam (activeRidgeThresholdEquiv X lam l).1.1)).smulRight
          (designCol X (activeRidgeThresholdEquiv X lam l).1.1)
      have hL : (fun x ↦ hardThresholdRidgeAmp X lam l (Y x)) = L ∘ Y := by
        ext x i
        simp [L, hardThresholdRidgeAmp, ContinuousLinearMap.smulRight_apply, ridgeJumpAmp_apply]
      rw [hL]
      exact hY_lp.continuousLinearMap_comp L
    refine (condExp_congr_ae
      (hardThresholdControlVariate_ae_eq_cvControlVariate X lam hτ Y ω hα hσ hY hω
        hIndep)).trans ?_
    exact condExp_cvControlVariate_ae_eq_zero hY (fun k ↦ (hω k).hasGaussianLaw.memLp_two)
      (measurable_hardThresholdRidgeAmp X lam) ha_lp
      (measurable_hardThresholdRidgeThresh X lam τ) α

end ControlVariate

/-! ### 4. Non-Degenerate Concrete Witness (`n = 2`, `p = 2`) -/

section Witness

/-- Verification of `IsPiecewiseSmooth` on the concrete `n = 2`, `p = 2` identity-design ridge
estimator (`X = 1`, `lam = 1`, `τ = 1`, `μ = 0`, `σ = 1`). -/
theorem isPiecewiseSmooth_hardThresholdRidge_witness :
    IsPiecewiseSmooth (0 : EuclideanSpace ℝ (Fin 2)) 1 0 (fun _ ↦ 0)
      (hardThresholdRidgeAmp (1 : Matrix (Fin 2) (Fin 2) ℝ) 1)
      (hardThresholdRidgeDeriv (1 : Matrix (Fin 2) (Fin 2) ℝ) 1)
      (hardThresholdRidgeThresh (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 (fun _ ↦ 1)) :=
  isPiecewiseSmooth_hardThresholdRidge (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 (fun _ ↦ 1) 0 one_pos

private lemma witness_ridgeMatrix_one_one :
    ridgeMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 = (2 : ℝ)⁻¹ • 1 := by
  rw [ridgeMatrix_def, Matrix.transpose_one, Matrix.mul_one, one_smul, Matrix.mul_one]
  have hsum : (1 : Matrix (Fin 2) (Fin 2) ℝ) + 1 = (2 : ℝ) • 1 := by
    rw [two_smul]
  rw [hsum]
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul]
  norm_num

private lemma witness_ridgeBeta_one_one (y : EuclideanSpace ℝ (Fin 2)) :
    ridgeBeta (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 y = (2 : ℝ)⁻¹ • y := by
  ext i
  rw [ridgeBeta_apply, witness_ridgeMatrix_one_one, Matrix.toLpLin_apply]
  simp [Matrix.smul_mulVec]

/-- Non-degeneracy of the concrete `n = 2`, `p = 2` hard-thresholded ridge estimator on
`witnessMeasure`: `0 < 𝔼[‖g^HT_{1,1}(Y) - Y‖²]`. -/
theorem hardThresholdRidge_witness_nondegen :
    0 < ∫ p,
      ‖hardThresholdRidgeEstimator (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 (fun _ ↦ 1)
        (witnessY p) - witnessY p‖ ^ 2 ∂witnessMeasure := by
  let γ : Measure (EuclideanSpace ℝ (Fin 2)) := multivariateGaussian 0 1
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦
    ‖hardThresholdRidgeEstimator (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 (fun _ ↦ 1) y - y‖ ^ 2
  have hY_law : HasLaw witnessY γ witnessMeasure :=
    (measurePreserving_fst : MeasurePreserving witnessY witnessMeasure γ).hasLaw
  have hf_meas : Measurable f :=
    ((measurable_hardThresholdRidgeEstimator (1 : Matrix (Fin 2) (Fin 2) ℝ) 1
      (fun _ ↦ 1)).sub measurable_id).norm.pow_const 2
  have hf_int_γ : Integrable f γ := by
    have hbound (y : EuclideanSpace ℝ (Fin 2)) : ‖f y‖ ≤ (2 * ‖y‖) ^ 2 := by
      have hsub : ‖hardThresholdRidgeEstimator (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 (fun _ ↦ 1) y -
          y‖ ≤ ‖y‖ + ‖y‖ := by
        refine (norm_sub_le _ _).trans ?_
        gcongr
        have hht : ‖hardThresholdRidgeEstimator (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 (fun _ ↦ 1) y‖ =
            ‖hardThresholdBeta (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 (fun _ ↦ 1) y‖ := by
          rw [hardThresholdRidgeEstimator_apply, Matrix.toLpLin_one]
          rfl
        rw [hht, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [hardThresholdBeta_apply, witness_ridgeBeta_one_one]
        split_ifs
        · simp only [PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs]
          nlinarith [sq_nonneg (y i)]
        · simp [sq_nonneg]
      dsimp only [f]
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hsq_le : ‖hardThresholdRidgeEstimator (1 : Matrix (Fin 2) (Fin 2) ℝ) 1
          (fun _ ↦ 1) y - y‖ ^ 2 ≤ (‖y‖ + ‖y‖) ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (hardThresholdRidgeEstimator
          (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 (fun _ ↦ 1) y - y), norm_nonneg y]) hsub
      nlinarith [norm_nonneg y, hsq_le]
    have hsq : Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦ (2 * ‖y‖) ^ 2) γ :=
      (IsGaussian.memLp_two_id.norm.const_mul 2).integrable_sq
    exact hsq.mono' hf_meas.aestronglyMeasurable (ae_of_all _ hbound)
  have hf_eq : ∫ p, f (witnessY p) ∂witnessMeasure = ∫ y, f y ∂γ :=
    hY_law.integral_comp hf_meas.aestronglyMeasurable
  change 0 < ∫ p, f (witnessY p) ∂witnessMeasure
  rw [hf_eq, integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun y ↦ sq_nonneg _) hf_int_γ]
  let y₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ : Fin 2 ↦ (1 : ℝ)
  let U : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball y₀ (1 / 2)
  have hU_sub : U ⊆ Function.support f := by
    intro y hy
    have h0 : |y 0 - 1| < 1 / 2 := by
      simpa [dist_eq_norm, y₀] using
        (PiLp.norm_apply_le (y - y₀) 0).trans_lt (Metric.mem_ball.mp hy)
    have hy0_pos : 1 / 2 < y 0 := (abs_lt.mp h0).1 |> fun h ↦ by linarith
    have hy0_lt : y 0 < 3 / 2 := (abs_lt.mp h0).2 |> fun h ↦ by linarith
    have hbeta0 : hardThresholdBeta (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 (fun _ ↦ 1) y 0 = 0 := by
      rw [hardThresholdBeta_apply, witness_ridgeBeta_one_one, PiLp.smul_apply, smul_eq_mul]
      exact ite_eq_right (not_lt.mpr (abs_le.mpr ⟨by linarith, by linarith⟩))
    have hdiff0 : (hardThresholdRidgeEstimator (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 (fun _ ↦ 1) y -
        y) 0 = -y 0 := by
      rw [PiLp.sub_apply, hardThresholdRidgeEstimator_apply, Matrix.toLpLin_one,
        LinearMap.id_apply, hbeta0, zero_sub]
    dsimp only [f]
    refine pow_ne_zero 2 (norm_ne_zero_iff.mpr fun hzero ↦ ?_)
    have hcoord0 : (hardThresholdRidgeEstimator (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 (fun _ ↦ 1) y -
        y) 0 = 0 := by
      rw [hzero, PiLp.zero_apply]
    linarith
  refine lt_of_lt_of_le ?_ (measure_mono hU_sub)
  dsimp only [γ, U]
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity Matrix.PosDef.one,
    withDensity_apply _ measurableSet_ball,
    setLIntegral_pos_iff (TauCeti.Probability.measurable_multivariateGaussianPDF 0 1)]
  have hsupp : Function.support
      (TauCeti.Probability.multivariateGaussianPDF (0 : EuclideanSpace ℝ (Fin 2)) 1) =
        Set.univ := by
    ext x
    simp [(TauCeti.Probability.multivariateGaussianPDF_pos Matrix.PosDef.one.det_pos 0 x).ne']
  rw [hsupp, Set.univ_inter]
  exact Metric.measure_ball_pos volume y₀ (by norm_num)

end Witness

end Papers.arxiv_2608_08089
