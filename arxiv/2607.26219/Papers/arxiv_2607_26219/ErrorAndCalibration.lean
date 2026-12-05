module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lawrence Fulton, Christopher Fulton, Arvind
   Sharma, Aleksandar Tomic, "Retrospective Orthogonal Design: Response-Surface Reconstruction
   from Observational Data", arXiv:2607.26219 (v1), https://arxiv.org/abs/2607.26219v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.GoodnessOfFit.VarianceAccountedFor
public import PaperLib.Statistics.LinearModel.GeneralizedLeastSquares
public import PaperLib.Statistics.LinearModel.MultipleOLS
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2607_26219.Defs
public import Papers.arxiv_2607_26219.FreudenthalInterpolation
public import Papers.arxiv_2607_26219.OrthogonalityAndInvariance
public import Papers.arxiv_2607_26219.ScaleAndCompletion
public import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Lattice Error Representation, Pure-Error Unbiasedness, and Response-Free Calibration

Formalizes conditional lattice error representation (Proposition 1 `\label{prop-cell-error}`,
GLS equivalence, expectation and `cov` propagation), pure-error invariance and unbiasedness
(Proposition 2 `\label{prop-pure-error}`), the five-stage linear ROD raw-recovery operator
(Section 2 Step 8 `\label{sec-meth}`), and response-free basis calibration (Proposition 3
`\label{prop-calibration}`) for `arXiv:2607.26219v1` under standard Lean axioms.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2607_26219

/-! ### Conditional Lattice Error Representation, GLS Bridge, and Covariance Propagation -/

section LatticeError
variable {G J : Type*} [Fintype G]

section ExplicitLatticeOps
variable (X : Matrix G J ℝ) (W : Matrix G G ℝ) (c : ℝ)

/-- ROD orthogonal lattice contrast estimator
$\widehat{\boldsymbol{\beta}} = c^{-1} \mathbf{X}^\top \mathbf{W} \widetilde{\mathbf{y}}$. -/
noncomputable def rodLatticeEstimator (yTilde : G → ℝ) : J → ℝ :=
  c⁻¹ • (X.transpose * W).mulVec yTilde
theorem rodLatticeEstimator_def (yTilde : G → ℝ) :
    rodLatticeEstimator X W c yTilde = c⁻¹ • (X.transpose * W).mulVec yTilde := by rfl
@[simp, grind =]
theorem rodLatticeEstimator_apply (yTilde : G → ℝ) (j : J) :
    rodLatticeEstimator X W c yTilde j = c⁻¹ * ((X.transpose * W).mulVec yTilde j) := by rfl
@[simp]
theorem rodLatticeEstimator_zero : rodLatticeEstimator X W c 0 = 0 := by
  simp [rodLatticeEstimator_def]
theorem rodLatticeEstimator_add (y₁ y₂ : G → ℝ) :
    rodLatticeEstimator X W c (y₁ + y₂) =
      rodLatticeEstimator X W c y₁ + rodLatticeEstimator X W c y₂ := by
  simp only [rodLatticeEstimator_def, Matrix.mulVec_add, smul_add]
theorem rodLatticeEstimator_sub (y₁ y₂ : G → ℝ) :
    rodLatticeEstimator X W c (y₁ - y₂) =
      rodLatticeEstimator X W c y₁ - rodLatticeEstimator X W c y₂ := by
  simp only [rodLatticeEstimator_def, Matrix.mulVec_sub, smul_sub]
theorem rodLatticeEstimator_smul (a : ℝ) (yTilde : G → ℝ) :
    rodLatticeEstimator X W c (a • yTilde) = a • rodLatticeEstimator X W c yTilde := by
  rw [rodLatticeEstimator_def, rodLatticeEstimator_def, Matrix.mulVec_smul, smul_comm]
theorem rodLatticeEstimator_error_eq (μTilde εTilde : G → ℝ) :
    rodLatticeEstimator X W c (μTilde + εTilde) - rodLatticeEstimator X W c μTilde =
      c⁻¹ • (X.transpose * W).mulVec εTilde := by
  rw [rodLatticeEstimator_add, add_sub_cancel_left, rodLatticeEstimator_def]

/-- Linear error operator $\mathbf{A} = c^{-1} \mathbf{X}^\top \mathbf{W}$. -/
noncomputable def rodErrorOperator : Matrix J G ℝ := c⁻¹ • (X.transpose * W)
theorem rodErrorOperator_def : rodErrorOperator X W c = c⁻¹ • (X.transpose * W) := by rfl
@[simp]
theorem rodErrorOperator_mulVec (εTilde : G → ℝ) :
    (rodErrorOperator X W c).mulVec εTilde = rodLatticeEstimator X W c εTilde := by
  rw [rodErrorOperator_def, rodLatticeEstimator_def, Matrix.smul_mulVec]

/-- Induced contrast-error covariance matrix of `rodErrorOperator X W c`. -/
noncomputable def rodErrorCovariance (SigmaEps : Matrix G G ℝ) : Matrix J J ℝ :=
  (c⁻¹ • (X.transpose * W)) * SigmaEps * (c⁻¹ • (X.transpose * W)).transpose
theorem rodErrorCovariance_def (SigmaEps : Matrix G G ℝ) :
    rodErrorCovariance X W c SigmaEps =
      (c⁻¹ • (X.transpose * W)) * SigmaEps * (c⁻¹ • (X.transpose * W)).transpose := by rfl
theorem rodErrorCovariance_eq (SigmaEps : Matrix G G ℝ) :
    rodErrorCovariance X W c SigmaEps =
      (c⁻¹ * c⁻¹) • (X.transpose * (W * SigmaEps * W.transpose) * X) := by
  rw [rodErrorCovariance_def, Matrix.transpose_smul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1; simp only [Matrix.mul_assoc]
end ExplicitLatticeOps

/-- On an admissible orthogonal lattice, `rodLatticeEstimator` recovers `β` from `X *ᵥ β`. -/
theorem rodLatticeEstimator_mulVec [Fintype J] [DecidableEq J] {X : Matrix G J ℝ}
    {W : Matrix G G ℝ} {c : ℝ} (h : IsAdmissibleOrthogonalLattice X W c) (β : J → ℝ) :
    rodLatticeEstimator X W c (X.mulVec β) = β := by
  rw [rodLatticeEstimator_def, Matrix.mulVec_mulVec, h.gram_eq, Matrix.smul_mulVec,
    Matrix.one_mulVec, inv_smul_smul₀ h.ne_zero]
/-- On an admissible orthogonal lattice, `rodLatticeEstimator` solves the normal equations. -/
theorem rodLatticeEstimator_normalEquation [Fintype J] [DecidableEq J] {X : Matrix G J ℝ}
    {W : Matrix G G ℝ} {c : ℝ} (h : IsAdmissibleOrthogonalLattice X W c) (yTilde : G → ℝ) :
    (X.transpose * W * X).mulVec (rodLatticeEstimator X W c yTilde) =
      (X.transpose * W).mulVec yTilde := by
  rw [rodLatticeEstimator_def, h.gram_eq, Matrix.mulVec_smul, Matrix.smul_mulVec,
    Matrix.one_mulVec, inv_smul_smul₀ h.ne_zero]
theorem eq_rodLatticeEstimator_of_normalEquation [Fintype J] [DecidableEq J] {X : Matrix G J ℝ}
    {W : Matrix G G ℝ} {c : ℝ} (h : IsAdmissibleOrthogonalLattice X W c) {yTilde : G → ℝ}
    {β : J → ℝ} (hβ : (X.transpose * W * X).mulVec β = (X.transpose * W).mulVec yTilde) :
    β = rodLatticeEstimator X W c yTilde := by
  rw [rodLatticeEstimator_def, ← hβ, h.gram_eq, Matrix.smul_mulVec, Matrix.one_mulVec,
    inv_smul_smul₀ h.ne_zero]
theorem normalEquation_iff_eq_rodLatticeEstimator [Fintype J] [DecidableEq J] {X : Matrix G J ℝ}
    {W : Matrix G G ℝ} {c : ℝ} (h : IsAdmissibleOrthogonalLattice X W c) (yTilde : G → ℝ)
    (β : J → ℝ) : (X.transpose * W * X).mulVec β = (X.transpose * W).mulVec yTilde ↔
      β = rodLatticeEstimator X W c yTilde :=
  ⟨eq_rodLatticeEstimator_of_normalEquation h,
    fun hEq ↦ hEq ▸ rodLatticeEstimator_normalEquation h _⟩
/-- Conditional lattice error representation and normal-equation error identity. -/
theorem conditional_lattice_error_representation [Fintype J] [DecidableEq J] {X : Matrix G J ℝ}
    {W : Matrix G G ℝ} {c : ℝ} (h : IsAdmissibleOrthogonalLattice X W c)
    {yTilde μTilde εTilde : G → ℝ} {βHat βStar : J → ℝ} (hy : yTilde = μTilde + εTilde)
    (hβHat : βHat = rodLatticeEstimator X W c yTilde)
    (hβStar : βStar = rodLatticeEstimator X W c μTilde) :
    βHat - βStar = c⁻¹ • (X.transpose * W).mulVec εTilde ∧
      βHat - βStar = rodLatticeEstimator X W c εTilde ∧
      (X.transpose * W * X).mulVec (βHat - βStar) = (X.transpose * W).mulVec εTilde := by
  subst hy hβHat hβStar
  have hSub : rodLatticeEstimator X W c (μTilde + εTilde) - rodLatticeEstimator X W c μTilde =
      rodLatticeEstimator X W c εTilde := by rw [rodLatticeEstimator_add, add_sub_cancel_left]
  exact ⟨by rw [hSub, rodLatticeEstimator_def], hSub,
    by rw [hSub, rodLatticeEstimator_normalEquation h]⟩
theorem rodErrorCovariance_of_mul_eq_smul [DecidableEq J] {X : Matrix G J ℝ} {W : Matrix G G ℝ}
    {c : ℝ} (h : IsAdmissibleOrthogonalLattice X W c) (hW : W.transpose = W)
    {SigmaEps : Matrix G G ℝ} {σSq : ℝ} (hSigma : W * SigmaEps * W = σSq • W) :
    rodErrorCovariance X W c SigmaEps = (σSq / c) • (1 : Matrix J J ℝ) := by
  rw [rodErrorCovariance_eq, hW, hSigma, Matrix.mul_smul, Matrix.smul_mul, h.gram_eq,
    smul_smul, smul_smul, show c⁻¹ * c⁻¹ * σSq * c = σSq / c by field_simp [h.ne_zero]]
theorem rodErrorCovariance_inv_weight [DecidableEq G] [DecidableEq J] {X : Matrix G J ℝ}
    {W : Matrix G G ℝ} {c : ℝ} (h : IsAdmissibleOrthogonalLattice X W c)
    (hW_symm : W.transpose = W) (hW_unit : IsUnit W.det) (σSq : ℝ) :
    rodErrorCovariance X W c (σSq • W⁻¹) = (σSq / c) • (1 : Matrix J J ℝ) := by
  apply rodErrorCovariance_of_mul_eq_smul h hW_symm
  rw [Matrix.mul_smul, Matrix.mul_nonsing_inv W hW_unit, Matrix.smul_mul, Matrix.one_mul]
theorem rodErrorCovariance_balanced_spherical [DecidableEq G] [DecidableEq J] {X : Matrix G J ℝ}
    {W : Matrix G G ℝ} {c nStar : ℝ} (h : IsAdmissibleOrthogonalLattice X W c)
    (hW : W = nStar • (1 : Matrix G G ℝ)) (σSq : ℝ) :
    rodErrorCovariance X W c (σSq • (1 : Matrix G G ℝ)) =
      (nStar * σSq / c) • (1 : Matrix J J ℝ) := by
  have hW_symm : W.transpose = W := by rw [hW, Matrix.transpose_smul, Matrix.transpose_one]
  apply rodErrorCovariance_of_mul_eq_smul h hW_symm; rw [hW]; simp [smul_smul, mul_comm]
private theorem inv_smul_inv_eq [DecidableEq G] {W : Matrix G G ℝ} (hW : IsUnit W.det)
    {σSq : ℝ} (hσ : σSq ≠ 0) : (σSq • W⁻¹)⁻¹ = σSq⁻¹ • W := Matrix.inv_eq_right_inv <| by
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hσ, one_smul,
    Matrix.nonsing_inv_mul W hW]
theorem glsGramMatrix_smul_inv_weight [DecidableEq G] [DecidableEq J] {X : Matrix G J ℝ}
    {W : Matrix G G ℝ} {c : ℝ} (h : IsAdmissibleOrthogonalLattice X W c) (hW : IsUnit W.det)
    {σSq : ℝ} (hσ : σSq ≠ 0) :
    ProbabilityTheory.glsGramMatrix (σSq • W⁻¹) X = (σSq⁻¹ * c) • (1 : Matrix J J ℝ) := by
  rw [ProbabilityTheory.glsGramMatrix_def, inv_smul_inv_eq hW hσ, Matrix.mul_smul,
    Matrix.smul_mul, h.gram_eq, smul_smul]
theorem glsDispersionMatrix_smul_inv_weight [DecidableEq G] [Fintype J] [DecidableEq J]
    {X : Matrix G J ℝ} {W : Matrix G G ℝ} {c : ℝ} (h : IsAdmissibleOrthogonalLattice X W c)
    (hW : IsUnit W.det) {σSq : ℝ} (hσ : σSq ≠ 0) :
    ProbabilityTheory.glsDispersionMatrix (σSq • W⁻¹) X = (σSq / c) • (1 : Matrix J J ℝ) := by
  rw [ProbabilityTheory.glsDispersionMatrix_def, glsGramMatrix_smul_inv_weight h hW hσ]
  exact Matrix.inv_eq_left_inv <| by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      show (σSq / c) * (σSq⁻¹ * c) = 1 by field_simp [hσ, h.ne_zero], one_smul]
theorem rodLatticeEstimator_eq_glsEstimator_smul [DecidableEq G] [Fintype J] [DecidableEq J]
    {X : Matrix G J ℝ} {W : Matrix G G ℝ} {c : ℝ} (h : IsAdmissibleOrthogonalLattice X W c)
    (hW : IsUnit W.det) {σSq : ℝ} (hσ : σSq ≠ 0) (yTilde : G → ℝ) :
    rodLatticeEstimator X W c yTilde = ProbabilityTheory.glsEstimator (σSq • W⁻¹) X yTilde := by
  rw [ProbabilityTheory.glsEstimator_def, glsDispersionMatrix_smul_inv_weight h hW hσ,
    inv_smul_inv_eq hW hσ, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    Matrix.mulVec_smul, smul_smul, show (σSq / c) * σSq⁻¹ = c⁻¹ by field_simp [hσ],
    Matrix.mulVec_mulVec, rodLatticeEstimator_def]
/-- GLS Gram matrix identity `glsGramMatrix W⁻¹ X = c • 1` on an orthogonal lattice. -/
theorem glsGramMatrix_inv_weight [DecidableEq G] [DecidableEq J] {X : Matrix G J ℝ}
    {W : Matrix G G ℝ} {c : ℝ} (h : IsAdmissibleOrthogonalLattice X W c) (hW : IsUnit W.det) :
    ProbabilityTheory.glsGramMatrix W⁻¹ X = c • (1 : Matrix J J ℝ) := by
  simpa only [one_smul, inv_one, one_mul] using glsGramMatrix_smul_inv_weight h hW one_ne_zero
/-- GLS dispersion identity `glsDispersionMatrix W⁻¹ X = c⁻¹ • 1` on an orthogonal lattice. -/
theorem glsDispersionMatrix_inv_weight [DecidableEq G] [Fintype J] [DecidableEq J]
    {X : Matrix G J ℝ} {W : Matrix G G ℝ} {c : ℝ} (h : IsAdmissibleOrthogonalLattice X W c)
    (hW : IsUnit W.det) :
    ProbabilityTheory.glsDispersionMatrix W⁻¹ X = c⁻¹ • (1 : Matrix J J ℝ) := by
  simpa only [one_smul, one_div] using glsDispersionMatrix_smul_inv_weight h hW one_ne_zero
/-- Equivalence between `rodLatticeEstimator` and `ProbabilityTheory.glsEstimator`. -/
theorem rodLatticeEstimator_eq_glsEstimator [DecidableEq G] [Fintype J] [DecidableEq J]
    {X : Matrix G J ℝ} {W : Matrix G G ℝ} {c : ℝ} (h : IsAdmissibleOrthogonalLattice X W c)
    (hW : IsUnit W.det) (yTilde : G → ℝ) :
    rodLatticeEstimator X W c yTilde = ProbabilityTheory.glsEstimator W⁻¹ X yTilde := by
  simpa only [one_smul] using rodLatticeEstimator_eq_glsEstimator_smul h hW one_ne_zero yTilde

section LatticeMoments
variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

private lemma rodLatticeEstimator_sum (X : Matrix G J ℝ) (W : Matrix G G ℝ) (c : ℝ)
    (yTilde : G → ℝ) (j : J) :
    rodLatticeEstimator X W c yTilde j = ∑ g : G, rodErrorOperator X W c j g * yTilde g := by
  rw [← rodErrorOperator_mulVec]; simp [Matrix.mulVec, dotProduct]

/-- Measure-theoretic unbiasedness around an arbitrary deterministic mean `μTilde`. -/
theorem integral_rodLatticeEstimator (X : Matrix G J ℝ) (W : Matrix G G ℝ) (c : ℝ)
    (μTilde : G → ℝ) (yTilde εTilde : Ω → G → ℝ)
    (hy : ∀ ω g, yTilde ω g = μTilde g + εTilde ω g)
    (hε_int : ∀ g, Integrable (fun ω ↦ εTilde ω g) P) (hε_mean : ∀ g, ∫ ω, εTilde ω g ∂P = 0) :
    ∀ j : J, ∫ ω, rodLatticeEstimator X W c (yTilde ω) j ∂P =
      rodLatticeEstimator X W c μTilde j := by
  intro j; simp_rw [rodLatticeEstimator_sum X W c _ j]
  have hy_int (g) : Integrable (fun ω ↦ yTilde ω g) P := by
    simp_rw [hy]; exact (integrable_const _).add (hε_int g)
  have hy_mean (g) : ∫ ω, yTilde ω g ∂P = μTilde g := by
    simp_rw [hy]; rw [integral_add (integrable_const _) (hε_int g), integral_const, probReal_univ,
      one_smul, hε_mean g, add_zero]
  rw [integral_finsetSum _ fun g _ ↦ (hy_int g).const_mul _]
  simp_rw [integral_const_mul, hy_mean]

/-- Specialization of `integral_rodLatticeEstimator` when `μTilde = X.mulVec βStar`. -/
theorem integral_rodLatticeEstimator_eq_beta [Fintype J] [DecidableEq J] {X : Matrix G J ℝ}
    {W : Matrix G G ℝ} {c : ℝ} (h : IsAdmissibleOrthogonalLattice X W c) (βStar : J → ℝ)
    (yTilde εTilde : Ω → G → ℝ) (hy : ∀ ω g, yTilde ω g = (X.mulVec βStar) g + εTilde ω g)
    (hε_int : ∀ g, Integrable (fun ω ↦ εTilde ω g) P) (hε_mean : ∀ g, ∫ ω, εTilde ω g ∂P = 0) :
    ∀ j : J, ∫ ω, rodLatticeEstimator X W c (yTilde ω) j ∂P = βStar j := fun j ↦ by
  rw [integral_rodLatticeEstimator P X W c (X.mulVec βStar) yTilde εTilde hy hε_int hε_mean j,
    rodLatticeEstimator_mulVec h βStar]

/-- Measure-theoretic covariance propagation for `rodLatticeEstimator` under `SigmaEps`. -/
theorem cov_rodLatticeEstimator (X : Matrix G J ℝ) (W : Matrix G G ℝ) (c : ℝ)
    (μTilde : G → ℝ) (yTilde εTilde : Ω → G → ℝ) (SigmaEps : Matrix G G ℝ)
    (hy : ∀ ω g, yTilde ω g = μTilde g + εTilde ω g)
    (hε_mem : ∀ g, MemLp (fun ω ↦ εTilde ω g) 2 P)
    (hε_cov : ∀ g₁ g₂, cov[fun ω ↦ εTilde ω g₁, fun ω ↦ εTilde ω g₂; P] = SigmaEps g₁ g₂) :
    ∀ j₁ j₂ : J, cov[fun ω ↦ rodLatticeEstimator X W c (yTilde ω) j₁,
      fun ω ↦ rodLatticeEstimator X W c (yTilde ω) j₂; P] =
        rodErrorCovariance X W c SigmaEps j₁ j₂ := by
  intro j₁ j₂; let A := rodErrorOperator X W c
  have hy_eq (g) : (fun ω ↦ yTilde ω g) = fun ω ↦ εTilde ω g + μTilde g :=
    funext fun ω ↦ by rw [hy ω g, add_comm]
  have hy_mem (g) : MemLp (fun ω ↦ yTilde ω g) 2 P :=
    (hy_eq g).symm ▸ (hε_mem g).add (memLp_const _)
  have hy_cov (g₁ g₂) : cov[fun ω ↦ yTilde ω g₁, fun ω ↦ yTilde ω g₂; P] = SigmaEps g₁ g₂ := by
    rw [hy_eq g₁, hy_eq g₂,
      covariance_add_const_left ((hε_mem g₁).integrable one_le_two) _,
      covariance_add_const_right ((hε_mem g₂).integrable one_le_two) _, hε_cov]
  simp_rw [rodLatticeEstimator_sum X W c]
  rw [covariance_fun_sum_fun_sum
    (fun g ↦ (hy_mem g).const_mul (A j₁ g)) (fun g' ↦ (hy_mem g').const_mul (A j₂ g'))]
  simp_rw [covariance_const_mul_left, covariance_const_mul_right, hy_cov]
  rw [Finset.sum_comm]; dsimp only [A]; rw [rodErrorCovariance_def, rodErrorOperator_def]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
theorem cov_rodLatticeEstimator_of_mul_eq_smul [DecidableEq J] {X : Matrix G J ℝ}
    {W : Matrix G G ℝ} {c : ℝ} (h : IsAdmissibleOrthogonalLattice X W c) (hW : W.transpose = W)
    (μTilde : G → ℝ) (yTilde εTilde : Ω → G → ℝ) (SigmaEps : Matrix G G ℝ) (σSq : ℝ)
    (hSigma : W * SigmaEps * W = σSq • W) (hy : ∀ ω g, yTilde ω g = μTilde g + εTilde ω g)
    (hε_mem : ∀ g, MemLp (fun ω ↦ εTilde ω g) 2 P)
    (hε_cov : ∀ g₁ g₂, cov[fun ω ↦ εTilde ω g₁, fun ω ↦ εTilde ω g₂; P] = SigmaEps g₁ g₂) :
    ∀ j₁ j₂ : J, cov[fun ω ↦ rodLatticeEstimator X W c (yTilde ω) j₁,
      fun ω ↦ rodLatticeEstimator X W c (yTilde ω) j₂; P] =
        ((σSq / c) • (1 : Matrix J J ℝ)) j₁ j₂ := fun j₁ j₂ ↦ by
  rw [cov_rodLatticeEstimator P X W c μTilde yTilde εTilde SigmaEps hy hε_mem hε_cov j₁ j₂,
    rodErrorCovariance_of_mul_eq_smul h hW hSigma]
theorem cov_rodLatticeEstimator_balanced_spherical [DecidableEq G] [DecidableEq J]
    {X : Matrix G J ℝ} {W : Matrix G G ℝ} {c nStar : ℝ}
    (h : IsAdmissibleOrthogonalLattice X W c) (hW : W = nStar • (1 : Matrix G G ℝ))
    (μTilde : G → ℝ) (yTilde εTilde : Ω → G → ℝ) (σSq : ℝ)
    (hy : ∀ ω g, yTilde ω g = μTilde g + εTilde ω g)
    (hε_mem : ∀ g, MemLp (fun ω ↦ εTilde ω g) 2 P)
    (hε_cov : ∀ g₁ g₂,
      cov[fun ω ↦ εTilde ω g₁, fun ω ↦ εTilde ω g₂; P] = (σSq • (1 : Matrix G G ℝ)) g₁ g₂) :
    ∀ j₁ j₂ : J, cov[fun ω ↦ rodLatticeEstimator X W c (yTilde ω) j₁,
      fun ω ↦ rodLatticeEstimator X W c (yTilde ω) j₂; P] =
        ((nStar * σSq / c) • (1 : Matrix J J ℝ)) j₁ j₂ := fun j₁ j₂ ↦ by
  rw [cov_rodLatticeEstimator P X W c μTilde yTilde εTilde (σSq • (1 : Matrix G G ℝ))
      hy hε_mem hε_cov j₁ j₂, rodErrorCovariance_balanced_spherical h hW σSq]

/-- Bridge connecting `cov_rodLatticeEstimator` to `ProbabilityTheory.cov_glsEstimator`. -/
theorem cov_rodLatticeEstimator_eq_cov_glsEstimator [DecidableEq G] [Fintype J] [DecidableEq J]
    {X : Matrix G J ℝ} {W : Matrix G G ℝ} {c : ℝ} (h : IsAdmissibleOrthogonalLattice X W c)
    (hW : W.PosDef) {σSq : ℝ} (hσ : 0 < σSq) (βStar : J → ℝ) (yTilde εTilde : Ω → G → ℝ)
    (hy : ∀ ω g, yTilde ω g = (X *ᵥ βStar) g + εTilde ω g)
    (hε_mem : ∀ g, MemLp (fun ω ↦ εTilde ω g) 2 P)
    (hε_cov : ∀ g₁ g₂, cov[fun ω ↦ εTilde ω g₁, fun ω ↦ εTilde ω g₂; P] = (σSq • W⁻¹) g₁ g₂) :
    ∀ j₁ j₂ : J, cov[fun ω ↦ rodLatticeEstimator X W c (yTilde ω) j₁,
        fun ω ↦ rodLatticeEstimator X W c (yTilde ω) j₂; P] =
      ProbabilityTheory.glsDispersionMatrix (σSq • W⁻¹) X j₁ j₂ ∧
      ProbabilityTheory.glsDispersionMatrix (σSq • W⁻¹) X j₁ j₂ =
        ((σSq / c) • (1 : Matrix J J ℝ)) j₁ j₂ ∧
      ((σSq / c) • (1 : Matrix J J ℝ)) j₁ j₂ = rodErrorCovariance X W c (σSq • W⁻¹) j₁ j₂ := by
  have hW_unit : IsUnit W.det := hW.det_pos.ne'.isUnit
  have hgls := ProbabilityTheory.cov_glsEstimator (σSq • W⁻¹) X βStar yTilde εTilde hy hε_mem
    hε_cov (hW.inv.smul hσ) ((isRankAdmissible_iff_injective hW).mp h.isRankAdmissible)
  intro j₁ j₂
  refine ⟨?_, by rw [glsDispersionMatrix_smul_inv_weight h hW_unit hσ.ne'],
    by rw [rodErrorCovariance_inv_weight h hW.isHermitian.isSymm.eq hW_unit σSq]⟩
  simpa only [fun ω ↦ rodLatticeEstimator_eq_glsEstimator_smul h hW_unit hσ.ne' (yTilde ω)]
    using hgls j₁ j₂
end LatticeMoments
end LatticeError

/-! ### Pure-Error Invariance and Unbiasedness -/

section PureError
variable {C : Type*}

section PureErrorAlgebra
variable (n : C → ℕ) (y : (c : C) → Fin (n c) → ℝ)

/-- Sample mean $\bar{y}_c = n_c^{-1} \sum_{i=1}^{n_c} y_{ic}$ of observations in cell $c$. -/
noncomputable def cellSampleMean (c : C) : ℝ := (∑ i : Fin (n c), y c i) / (n c : ℝ)
theorem cellSampleMean_def (c : C) :
    cellSampleMean n y c = (∑ i : Fin (n c), y c i) / (n c : ℝ) := by rfl
@[simp, grind =]
theorem cellSampleMean_apply (c : C) :
    cellSampleMean n y c = (∑ i : Fin (n c), y c i) / (n c : ℝ) := by rfl
theorem mul_cellSampleMean {c : C} (hc : 0 < n c) :
    (n c : ℝ) * cellSampleMean n y c = ∑ i : Fin (n c), y c i := by
  rw [cellSampleMean_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hc.ne')]
theorem sum_sub_cellSampleMean (c : C) :
    ∑ i : Fin (n c), (y c i - cellSampleMean n y c) = 0 := by
  by_cases hc : n c = 0
  · exact Finset.sum_eq_zero fun i _ ↦ False.elim (Nat.not_lt_zero i.1 (hc ▸ i.2))
  · rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_cellSampleMean n y (Nat.pos_of_ne_zero hc), sub_self]

/-- Within-cell sum of squared deviations $\sum_{i=1}^{n_c} (y_{ic} - \bar{y}_c)^2$. -/
noncomputable def cellWithinSS (c : C) : ℝ := ∑ i : Fin (n c), (y c i - cellSampleMean n y c) ^ 2
theorem cellWithinSS_def (c : C) :
    cellWithinSS n y c = ∑ i : Fin (n c), (y c i - cellSampleMean n y c) ^ 2 := by rfl
theorem cellWithinSS_nonneg (c : C) : 0 ≤ cellWithinSS n y c :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
theorem cellWithinSS_of_eq_zero {c : C} (hc : n c = 0) : cellWithinSS n y c = 0 :=
  Finset.sum_eq_zero fun i _ ↦ False.elim (Nat.not_lt_zero i.1 (hc ▸ i.2))
theorem cellWithinSS_of_eq_one {c : C} (hc : n c = 1) : cellWithinSS n y c = 0 := by
  rw [cellWithinSS_def]; refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hsum : (∑ j : Fin (n c), y c j) = y c i := by
    rw [Finset.sum_congr rfl fun j _ ↦ congrArg (y c) (Fin.ext (by omega)), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, hc, one_smul]
  rw [cellSampleMean_def, hsum, hc, Nat.cast_one, div_one, sub_self, sq, mul_zero]
theorem cellWithinSS_of_le_one {c : C} (hc : n c ≤ 1) : cellWithinSS n y c = 0 ∧ n c - 1 = 0 :=
  ⟨(Nat.le_one_iff_eq_zero_or_eq_one.mp hc).elim (cellWithinSS_of_eq_zero n y)
    (cellWithinSS_of_eq_one n y), Nat.sub_eq_zero_of_le hc⟩
/-- Orthogonal decomposition of squared deviations around a center $a \in \mathbb{R}$. -/
theorem sum_sq_sub_eq_cellWithinSS_add (c : C) (a : ℝ) :
    (∑ i : Fin (n c), (y c i - a) ^ 2) =
      cellWithinSS n y c + (n c : ℝ) * (cellSampleMean n y c - a) ^ 2 := by
  have hpoint (i : Fin (n c)) : (y c i - a) ^ 2 = (y c i - cellSampleMean n y c) ^ 2 +
      2 * (cellSampleMean n y c - a) * (y c i - cellSampleMean n y c) +
      (cellSampleMean n y c - a) ^ 2 := by ring
  simp_rw [hpoint, Finset.sum_add_distrib, ← Finset.mul_sum, sum_sub_cellSampleMean, mul_zero,
    add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [cellWithinSS_def]
theorem cellWithinSS_eq_sum_sq_sub (c : C) :
    cellWithinSS n y c =
      (∑ i : Fin (n c), (y c i) ^ 2) - (n c : ℝ) * (cellSampleMean n y c) ^ 2 := by
  have h := sum_sq_sub_eq_cellWithinSS_add n y c 0; simp only [sub_zero] at h; linarith
theorem cellWithinSS_eq_sum_sq_sub_inv_mul_sum_mul {c : C} (hc : 0 < n c) :
    cellWithinSS n y c = (∑ i : Fin (n c), (y c i) ^ 2) -
      (n c : ℝ)⁻¹ * (∑ i : Fin (n c), ∑ j : Fin (n c), y c i * y c j) := by
  rw [cellWithinSS_eq_sum_sq_sub, cellSampleMean_def]; congr 1
  have hsq : (∑ i : Fin (n c), y c i) ^ 2 = ∑ i : Fin (n c), ∑ j : Fin (n c), y c i * y c j := by
    rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  rw [div_pow, hsq]; field_simp [Nat.cast_ne_zero.mpr hc.ne']
end PureErrorAlgebra

section CellShift
variable (n : C → ℕ) (μ : C → ℝ) (ε : (c : C) → Fin (n c) → ℝ)
theorem cellSampleMean_add_cellMean {c : C} (hc : 0 < n c) :
    cellSampleMean n (fun c' i ↦ μ c' + ε c' i) c = μ c + cellSampleMean n ε c := by
  rw [cellSampleMean_def, cellSampleMean_def, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, add_div,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hc.ne')]
theorem sub_cellSampleMean_add_cellMean (c : C) (i : Fin (n c)) :
    (μ c + ε c i) - cellSampleMean n (fun c' j ↦ μ c' + ε c' j) c =
      ε c i - cellSampleMean n ε c := by
  rw [cellSampleMean_add_cellMean n μ ε (Nat.zero_lt_of_lt i.2)]; ring
@[simp]
theorem cellWithinSS_add_cellMean (c : C) :
    cellWithinSS n (fun c' i ↦ μ c' + ε c' i) c = cellWithinSS n ε c := by
  rw [cellWithinSS_def, cellWithinSS_def]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [sub_cellSampleMean_add_cellMean]
end CellShift

variable {Ω : Type*} [MeasurableSpace Ω]
theorem integrable_cellWithinSS (P : Measure Ω) (n : C → ℕ) (μ : C → ℝ)
    (ε : (c : C) → Fin (n c) → Ω → ℝ) (c : C)
    (hInt : ∀ i j : Fin (n c), Integrable (fun ω ↦ ε c i ω * ε c j ω) P) :
    Integrable (fun ω ↦ cellWithinSS n (fun c' i ↦ μ c' + ε c' i ω) c) P := by
  simp_rw [cellWithinSS_add_cellMean]
  by_cases hc : n c = 0
  · simp_rw [cellWithinSS_of_eq_zero n _ hc]; exact integrable_zero _ _ _
  · simp_rw [cellWithinSS_eq_sum_sq_sub_inv_mul_sum_mul n _ (Nat.pos_of_ne_zero hc)]
    exact Integrable.sub (integrable_finsetSum _ fun i _ ↦ by simpa only [sq] using hInt i i)
      ((integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hInt i j).const_mul _)

/-- Expected within-cell sum of squares for a nonempty cell ($n_c > 0$). -/
theorem cellWithinSS_expectation (P : Measure Ω) (n : C → ℕ) (μ : C → ℝ)
    (ε : (c : C) → Fin (n c) → Ω → ℝ) {c : C} (hc : 0 < n c) (σSq : ℝ)
    (hInt : ∀ i j : Fin (n c), Integrable (fun ω ↦ ε c i ω * ε c j ω) P)
    (hVar : ∀ i : Fin (n c), (∫ ω, (ε c i ω) ^ 2 ∂P) = σSq)
    (hCov : ∀ i j : Fin (n c), i ≠ j → (∫ ω, ε c i ω * ε c j ω ∂P) = 0) :
    (∫ ω, cellWithinSS n (fun c' i ↦ μ c' + ε c' i ω) c ∂P) = ((n c - 1 : ℕ) : ℝ) * σSq := by
  simp_rw [cellWithinSS_add_cellMean, cellWithinSS_eq_sum_sq_sub_inv_mul_sum_mul n _ hc]
  rw [integral_sub (integrable_finsetSum _ fun i _ ↦ by simpa only [sq] using hInt i i)
      ((integrable_finsetSum _ fun i _ ↦
        integrable_finsetSum _ fun j _ ↦ hInt i j).const_mul _),
    integral_const_mul, integral_finsetSum _ (fun i _ ↦ by simpa only [sq] using hInt i i),
    integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hInt i j)]
  have hInner (i : Fin (n c)) : (∫ ω, (∑ j : Fin (n c), ε c i ω * ε c j ω) ∂P) = σSq := by
    rw [integral_finsetSum _ (fun j _ ↦ hInt i j), Finset.sum_eq_single i
      (fun j _ hji ↦ hCov i j (Ne.symm hji)) (fun hi ↦ False.elim (hi (Finset.mem_univ i)))]
    simpa only [sq] using hVar i
  simp_rw [hVar, hInner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hc.ne'), Nat.cast_sub hc, Nat.cast_one]; ring

variable [Fintype C]

section PureErrorAgg
variable (n : C → ℕ)

/-- Subset of replicated cells $\{c \in C : n_c > 1\}$. -/
def replicatedCells : Finset C := Finset.univ.filter (fun c ↦ 1 < n c)
theorem replicatedCells_def : replicatedCells n = Finset.univ.filter (fun c ↦ 1 < n c) := by rfl
@[simp, grind =]
theorem mem_replicatedCells {n : C → ℕ} {c : C} : c ∈ replicatedCells n ↔ 1 < n c := by
  simp [replicatedCells_def]

/-- Pure-error degrees of freedom $\nu_E = \sum_{c : n_c > 1} (n_c - 1)$. -/
def pureErrorDF : ℕ := ∑ c ∈ replicatedCells n, (n c - 1)
theorem pureErrorDF_def : pureErrorDF n = ∑ c ∈ replicatedCells n, (n c - 1) := by rfl
theorem pureErrorDF_eq_sum_univ : pureErrorDF n = ∑ c : C, (n c - 1) :=
  (pureErrorDF_def n).symm ▸ Finset.sum_subset (Finset.subset_univ _) fun _ _ hc ↦
    Nat.sub_eq_zero_of_le (not_lt.mp (mem_replicatedCells.not.mp hc))
theorem pureErrorDF_pos_iff : 0 < pureErrorDF n ↔ (replicatedCells n).Nonempty := by
  rw [pureErrorDF_def, Finset.sum_pos_iff_of_nonneg fun _ _ ↦ Nat.zero_le _]
  exact ⟨fun ⟨c, hc, _⟩ ↦ ⟨c, hc⟩,
    fun ⟨c, hc⟩ ↦ ⟨c, hc, Nat.sub_pos_of_lt (mem_replicatedCells.mp hc)⟩⟩

variable (y : (c : C) → Fin (n c) → ℝ)

/-- Pure-error sum of squares
$SS_E = \sum_{c : n_c > 1} \sum_{i=1}^{n_c} (y_{ic} - \bar{y}_c)^2$. -/
noncomputable def pureErrorSS : ℝ := ∑ c ∈ replicatedCells n, cellWithinSS n y c
theorem pureErrorSS_def : pureErrorSS n y = ∑ c ∈ replicatedCells n, cellWithinSS n y c := by rfl
theorem pureErrorSS_nonneg : 0 ≤ pureErrorSS n y :=
  Finset.sum_nonneg fun c _ ↦ cellWithinSS_nonneg n y c
theorem pureErrorSS_eq_sum_univ : pureErrorSS n y = ∑ c : C, cellWithinSS n y c :=
  (pureErrorSS_def n y).symm ▸ Finset.sum_subset (Finset.subset_univ _) fun _ _ hc ↦
    (cellWithinSS_of_le_one n y (not_lt.mp (mem_replicatedCells.not.mp hc))).1

/-- Pure-error mean square $MS_E = SS_E / \nu_E$. -/
noncomputable def pureErrorMS : ℝ := pureErrorSS n y / (pureErrorDF n : ℝ)
theorem pureErrorMS_def : pureErrorMS n y = pureErrorSS n y / (pureErrorDF n : ℝ) := by rfl
theorem pureErrorMS_nonneg : 0 ≤ pureErrorMS n y :=
  div_nonneg (pureErrorSS_nonneg n y) (Nat.cast_nonneg _)

/-- Total observation-level residual sum of squares around fitted cell means `μHat`. -/
noncomputable def totalCellModelResidualSS (μHat : C → ℝ) : ℝ :=
  ∑ c : C, ∑ i : Fin (n c), (y c i - μHat c) ^ 2
theorem totalCellModelResidualSS_def (μHat : C → ℝ) :
    totalCellModelResidualSS n y μHat = ∑ c : C, ∑ i : Fin (n c), (y c i - μHat c) ^ 2 := by rfl
/-- Exact ANOVA decomposition separating pure-error SS from between-cell lack of fit. -/
theorem totalCellModelResidualSS_eq_pureErrorSS_add_lackOfFit (μHat : C → ℝ) :
    totalCellModelResidualSS n y μHat =
      pureErrorSS n y + ∑ c : C, (n c : ℝ) * (cellSampleMean n y c - μHat c) ^ 2 := by
  rw [totalCellModelResidualSS_def, pureErrorSS_eq_sum_univ, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ ↦ sum_sq_sub_eq_cellWithinSS_add n y c (μHat c)
end PureErrorAgg

/-- Extracting pure-error MS from the ANOVA decomposition yields `pureErrorMS n y`, invariant
across contrast specifications when `0 < pureErrorDF n`. -/
theorem pureErrorMS_specification_invariant {J₁ J₂ : Type*} [Fintype J₁] [Fintype J₂]
    (n : C → ℕ) (hDF : 0 < pureErrorDF n) (y : (c : C) → Fin (n c) → ℝ)
    (X₁ : Matrix C J₁ ℝ) (β₁ : J₁ → ℝ) (X₂ : Matrix C J₂ ℝ) (β₂ : J₂ → ℝ) :
    (totalCellModelResidualSS n y (X₁.mulVec β₁) -
        ∑ c : C, (n c : ℝ) * (cellSampleMean n y c - (X₁.mulVec β₁) c) ^ 2) /
      (pureErrorDF n : ℝ) = pureErrorMS n y ∧
    (totalCellModelResidualSS n y (X₂.mulVec β₂) -
        ∑ c : C, (n c : ℝ) * (cellSampleMean n y c - (X₂.mulVec β₂) c) ^ 2) /
      (pureErrorDF n : ℝ) = pureErrorMS n y := by
  have hDF_ne : (pureErrorDF n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hDF.ne'
  rw [totalCellModelResidualSS_eq_pureErrorSS_add_lackOfFit n y (X₁.mulVec β₁),
    totalCellModelResidualSS_eq_pureErrorSS_add_lackOfFit n y (X₂.mulVec β₂),
    add_sub_cancel_right, add_sub_cancel_right, pureErrorMS_def]
  exact ⟨(div_eq_iff hDF_ne).mpr (div_mul_cancel₀ _ hDF_ne).symm,
    (div_eq_iff hDF_ne).mpr (div_mul_cancel₀ _ hDF_ne).symm⟩

/-- ROD specialization of `pureErrorMS_specification_invariant` across contrast sets `J₁, J₂`. -/
theorem pureErrorMS_rod_specification_invariant {k L : ℕ} (B : OrthonormalContrastBasis1D L)
    (nStar β₀ : ℝ) (n : LatticeCell k L → ℕ) (hDF : 0 < pureErrorDF n)
    (y : (g : LatticeCell k L) → Fin (n g) → ℝ) (yCell : LatticeCell k L → ℝ)
    (J₁ J₂ : Finset (NonInterceptContrast k L)) :
    (totalCellModelResidualSS n y (fun g ↦ β₀ + rodFittedVector B nStar J₁ yCell g) -
        ∑ g : LatticeCell k L, (n g : ℝ) * (cellSampleMean n y g -
          (β₀ + rodFittedVector B nStar J₁ yCell g)) ^ 2) /
      (pureErrorDF n : ℝ) = pureErrorMS n y ∧
    (totalCellModelResidualSS n y (fun g ↦ β₀ + rodFittedVector B nStar J₂ yCell g) -
        ∑ g : LatticeCell k L, (n g : ℝ) * (cellSampleMean n y g -
          (β₀ + rodFittedVector B nStar J₂ yCell g)) ^ 2) /
      (pureErrorDF n : ℝ) = pureErrorMS n y := by
  have hμ (J : Finset (NonInterceptContrast k L)) :
      (augContrastMatrix B J).mulVec
          (Sum.elim (fun _ ↦ β₀) (rodBlockEstimator B nStar J yCell)) =
        fun g ↦ β₀ + rodFittedVector B nStar J yCell g := by
    ext g; rw [augContrastMatrix_mulVec, rodFittedVector_def]
  simpa only [hμ J₁, hμ J₂] using pureErrorMS_specification_invariant n hDF y
    (augContrastMatrix B J₁) (Sum.elim (fun _ ↦ β₀) (rodBlockEstimator B nStar J₁ yCell))
    (augContrastMatrix B J₂) (Sum.elim (fun _ ↦ β₀) (rodBlockEstimator B nStar J₂ yCell))

@[simp]
theorem pureErrorSS_add_cellMean (n : C → ℕ) (μ : C → ℝ) (ε : (c : C) → Fin (n c) → ℝ) :
    pureErrorSS n (fun c i ↦ μ c + ε c i) = pureErrorSS n ε := by simp [pureErrorSS_def]
@[simp]
theorem pureErrorMS_add_cellMean (n : C → ℕ) (μ : C → ℝ) (ε : (c : C) → Fin (n c) → ℝ) :
    pureErrorMS n (fun c i ↦ μ c + ε c i) = pureErrorMS n ε := by
  rw [pureErrorMS_def, pureErrorSS_add_cellMean, pureErrorMS_def]

/-- Expected value of pure-error sum of squares: $\mathbb{E}[SS_E] = \nu_E \sigma^2$. -/
@[nolint unusedArguments]
theorem pureErrorSS_expectation (P : Measure Ω) [IsProbabilityMeasure P] (n : C → ℕ)
    (μ : C → ℝ) (ε : (c : C) → Fin (n c) → Ω → ℝ) (σSq : ℝ)
    (hInt : ∀ c ∈ replicatedCells n, ∀ i j : Fin (n c), Integrable (fun ω ↦ ε c i ω * ε c j ω) P)
    (hVar : ∀ c ∈ replicatedCells n, ∀ i : Fin (n c), (∫ ω, (ε c i ω) ^ 2 ∂P) = σSq)
    (hCov : ∀ c ∈ replicatedCells n, ∀ i j : Fin (n c),
      i ≠ j → (∫ ω, ε c i ω * ε c j ω ∂P) = 0) :
    (∫ ω, pureErrorSS n (fun c i ↦ μ c + ε c i ω) ∂P) = (pureErrorDF n : ℝ) * σSq := by
  simp_rw [pureErrorSS_def]
  rw [integral_finsetSum _ (fun c hc ↦ integrable_cellWithinSS P n μ ε c (hInt c hc)),
    Finset.sum_congr rfl fun c hc ↦ cellWithinSS_expectation P n μ ε
      (Nat.zero_lt_of_lt (mem_replicatedCells.mp hc)) σSq (hInt c hc) (hVar c hc) (hCov c hc),
    ← Finset.sum_mul, ← Nat.cast_sum, ← pureErrorDF_def]

/-- Pure-error mean square unbiasedness under uncorrelated errors of second moment $\sigma^2$. -/
theorem pureErrorMS_unbiased (P : Measure Ω) [IsProbabilityMeasure P] (n : C → ℕ)
    (μ : C → ℝ) (ε : (c : C) → Fin (n c) → Ω → ℝ) (σSq : ℝ) (hDF : 0 < pureErrorDF n)
    (hInt : ∀ c ∈ replicatedCells n, ∀ i j : Fin (n c), Integrable (fun ω ↦ ε c i ω * ε c j ω) P)
    (hVar : ∀ c ∈ replicatedCells n, ∀ i : Fin (n c), (∫ ω, (ε c i ω) ^ 2 ∂P) = σSq)
    (hCov : ∀ c ∈ replicatedCells n, ∀ i j : Fin (n c),
      i ≠ j → (∫ ω, ε c i ω * ε c j ω ∂P) = 0) :
    (∫ ω, pureErrorMS n (fun c i ↦ μ c + ε c i ω) ∂P) = σSq := by
  simp_rw [pureErrorMS_def]
  rw [integral_div, pureErrorSS_expectation P n μ ε σSq hInt hVar hCov,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hDF.ne')]
theorem integral_mul_eq_zero_of_indepFun_mean_zero (P : Measure Ω) {X Y : Ω → ℝ}
    (hIndep : IndepFun X Y P) (hX_meas : AEStronglyMeasurable X P)
    (hY_meas : AEStronglyMeasurable Y P) (hX_mean : (∫ ω, X ω ∂P) = 0) :
    (∫ ω, X ω * Y ω ∂P) = 0 := by
  change (∫ ω, (X * Y) ω ∂P) = 0
  rw [hIndep.integral_mul_eq_mul_integral hX_meas hY_meas, hX_mean, zero_mul]

/-- Pure-error mean square unbiasedness under pairwise independent mean-zero errors. -/
theorem pureErrorMS_unbiased_of_indepFun (P : Measure Ω) [IsProbabilityMeasure P] (n : C → ℕ)
    (μ : C → ℝ) (ε : (c : C) → Fin (n c) → Ω → ℝ) (σSq : ℝ) (hDF : 0 < pureErrorDF n)
    (hMeas : ∀ c ∈ replicatedCells n, ∀ i : Fin (n c), AEStronglyMeasurable (ε c i) P)
    (hIntSq : ∀ c ∈ replicatedCells n, ∀ i j : Fin (n c),
      Integrable (fun ω ↦ ε c i ω * ε c j ω) P)
    (hMean : ∀ c ∈ replicatedCells n, ∀ i : Fin (n c), (∫ ω, ε c i ω ∂P) = 0)
    (hVar : ∀ c ∈ replicatedCells n, ∀ i : Fin (n c), (∫ ω, (ε c i ω) ^ 2 ∂P) = σSq)
    (hIndep : ∀ c ∈ replicatedCells n, ∀ i j : Fin (n c), i ≠ j → IndepFun (ε c i) (ε c j) P) :
    (∫ ω, pureErrorMS n (fun c i ↦ μ c + ε c i ω) ∂P) = σSq :=
  pureErrorMS_unbiased P n μ ε σSq hDF hIntSq hVar fun c hc i j hij ↦
    integral_mul_eq_zero_of_indepFun_mean_zero P (hIndep c hc i j hij)
      (hMeas c hc i) (hMeas c hc j) (hMean c hc i)

/-- Pure-error MS unbiasedness via `ProbabilityTheory.variance` and `cov`. -/
theorem pureErrorMS_unbiased_of_variance (P : Measure Ω) [IsProbabilityMeasure P] (n : C → ℕ)
    (μ : C → ℝ) (ε : (c : C) → Fin (n c) → Ω → ℝ) (σSq : ℝ) (hDF : 0 < pureErrorDF n)
    (hMem : ∀ c ∈ replicatedCells n, ∀ i : Fin (n c), MemLp (ε c i) 2 P)
    (hMean : ∀ c ∈ replicatedCells n, ∀ i : Fin (n c), (∫ ω, ε c i ω ∂P) = 0)
    (hVar : ∀ c ∈ replicatedCells n, ∀ i : Fin (n c), variance (ε c i) P = σSq)
    (hCov : ∀ c ∈ replicatedCells n, ∀ i j : Fin (n c), i ≠ j → cov[ε c i, ε c j; P] = 0) :
    (∫ ω, pureErrorMS n (fun c i ↦ μ c + ε c i ω) ∂P) = σSq := by
  refine pureErrorMS_unbiased P n μ ε σSq hDF
    (fun c hc i j ↦ (hMem c hc i).integrable_mul (hMem c hc j))
    (fun c hc i ↦ by rw [← variance_of_integral_eq_zero (hMem c hc i).aemeasurable
      (hMean c hc i), hVar c hc i]) fun c hc i j hij ↦ ?_
  have hsub := covariance_eq_sub (hMem c hc i) (hMem c hc j)
  rw [hCov c hc i j hij, hMean c hc i, zero_mul, sub_zero] at hsub; exact hsub.symm
end PureError

/-! ### Real Five-Stage Linear ROD Pipeline and Calibration Stability -/

section RodPipeline

/-- Set of occupied lattice cells induced by observation-to-cell map `cell`. -/
def occupiedCells {m k L : ℕ} (cell : Fin m → LatticeCell k L) : Finset (LatticeCell k L) :=
  Finset.univ.image cell
theorem occupiedCells_def {m k L : ℕ} (cell : Fin m → LatticeCell k L) :
    occupiedCells cell = Finset.univ.image cell := by rfl
@[simp, grind =]
theorem mem_occupiedCells {m k L : ℕ} (cell : Fin m → LatticeCell k L) (g : LatticeCell k L) :
    g ∈ occupiedCells cell ↔ ∃ i : Fin m, cell i = g := by simp [occupiedCells_def]

/-- Linear cell-mean averaging matrix mapping `y : Fin m → ℝ` to weighted cell means. -/
noncomputable def cellMeanMatrix {m k L : ℕ} (cell : Fin m → LatticeCell k L) (s : Fin m → ℝ) :
    Matrix (LatticeCell k L) (Fin m) ℝ := Matrix.of fun g i ↦
  if cell i = g then s i / (∑ j : Fin m, if cell j = g then s j else 0) else 0
theorem cellMeanMatrix_def {m k L : ℕ} (cell : Fin m → LatticeCell k L) (s : Fin m → ℝ) :
    cellMeanMatrix cell s = Matrix.of fun g i ↦
      if cell i = g then s i / (∑ j : Fin m, if cell j = g then s j else 0) else 0 := by rfl
@[simp, grind =]
theorem cellMeanMatrix_apply {m k L : ℕ} (cell : Fin m → LatticeCell k L) (s : Fin m → ℝ)
    (g : LatticeCell k L) (i : Fin m) : cellMeanMatrix cell s g i =
      if cell i = g then s i / (∑ j : Fin m, if cell j = g then s j else 0) else 0 := by rfl
theorem cellMeanMatrix_mulVec {m k L : ℕ} (cell : Fin m → LatticeCell k L) (s y : Fin m → ℝ)
    (g : LatticeCell k L) : (cellMeanMatrix cell s).mulVec y g =
      weightedCellMean (Finset.univ.filter fun i ↦ cell i = g) s y := by
  rw [weightedCellMean_def, Matrix.mulVec, dotProduct]
  simp only [cellMeanMatrix_apply, ite_mul, zero_mul, ← Finset.sum_filter, div_mul_eq_mul_div,
    ← Finset.sum_div]

/-- Linear cell-level ROD reconstruction matrix mapping completed cell means `yTilde` to
$\bar{\widetilde{y}}\mathbf{1} + \mathbf{X}_J \widehat{\boldsymbol{\beta}}_J$. -/
noncomputable def reconCellMatrix {k L : ℕ} (B : OrthonormalContrastBasis1D L) (nStar : ℝ)
    (J : Finset (NonInterceptContrast k L)) : Matrix (LatticeCell k L) (LatticeCell k L) ℝ :=
  Matrix.of (fun _ _ ↦ (Fintype.card (LatticeCell k L) : ℝ)⁻¹) + (rodGramScalar k L nStar)⁻¹ •
    (retainedBlockMatrix B J * (retainedBlockMatrix B J).transpose * rodWeightMatrix k L nStar)
theorem reconCellMatrix_def {k L : ℕ} (B : OrthonormalContrastBasis1D L) (nStar : ℝ)
    (J : Finset (NonInterceptContrast k L)) :
    reconCellMatrix B nStar J = Matrix.of (fun _ _ ↦ (Fintype.card (LatticeCell k L) : ℝ)⁻¹) +
      (rodGramScalar k L nStar)⁻¹ • (retainedBlockMatrix B J *
        (retainedBlockMatrix B J).transpose * rodWeightMatrix k L nStar) := by rfl
theorem reconCellMatrix_mulVec {k L : ℕ} (B : OrthonormalContrastBasis1D L) (nStar : ℝ)
    (J : Finset (NonInterceptContrast k L)) (yTilde : LatticeCell k L → ℝ) :
    (reconCellMatrix B nStar J).mulVec yTilde =
      (fun _ ↦ Statistics.sampleMean yTilde) + rodFittedVector B nStar J yTilde := by
  rw [reconCellMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mul_assoc,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_smul, ← rodBlockEstimator_def, ← rodFittedVector_def]
  congr 1; ext g
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Statistics.sampleMean_def,
    div_eq_inv_mul, Finset.mul_sum]

/-- Linear OLS projection matrix onto basis $\boldsymbol{\Phi}$. -/
noncomputable def rawProjectionMatrix {m p : ℕ} (Φ : Matrix (Fin m) (Fin p) ℝ) :
    Matrix (Fin p) (Fin m) ℝ := (ProbabilityTheory.gramMatrix Φ)⁻¹ * Φ.transpose
theorem rawProjectionMatrix_def {m p : ℕ} (Φ : Matrix (Fin m) (Fin p) ℝ) :
    rawProjectionMatrix Φ = (ProbabilityTheory.gramMatrix Φ)⁻¹ * Φ.transpose := by rfl
theorem rawProjectionMatrix_mulVec {m p : ℕ} (Φ : Matrix (Fin m) (Fin p) ℝ) (y : Fin m → ℝ) :
    (rawProjectionMatrix Φ).mulVec y = ProbabilityTheory.multipleOlsEstimate Φ y := by
  rw [rawProjectionMatrix_def, ← Matrix.mulVec_mulVec, ProbabilityTheory.multipleOlsEstimate_def]

/-- Five-stage linear ROD raw-recovery operator $\mathcal{R}_{\mathrm{ROD}}$. -/
noncomputable def rodRawRecoveryMatrix {m p : ℕ} (a : ℝ) (k L : ℕ) (hL : 2 ≤ L)
    (cell : Fin m → LatticeCell k L) (s : Fin m → ℝ)
    (K_comp : Matrix (LatticeCell k L) (LatticeCell k L) ℝ) (B : OrthonormalContrastBasis1D L)
    (nStar : ℝ) (J : Finset (NonInterceptContrast k L)) (zProj : Fin m → Fin k → ℝ)
    (Φ : Matrix (Fin m) (Fin p) ℝ) : Matrix (Fin p) (Fin m) ℝ :=
  rawProjectionMatrix Φ * (rodCubeEvalMatrix a k L hL zProj * reconCellMatrix B nStar J *
    K_comp * cellMeanMatrix cell s)
theorem rodRawRecoveryMatrix_def {m p : ℕ} (a : ℝ) (k L : ℕ) (hL : 2 ≤ L)
    (cell : Fin m → LatticeCell k L) (s : Fin m → ℝ)
    (K_comp : Matrix (LatticeCell k L) (LatticeCell k L) ℝ) (B : OrthonormalContrastBasis1D L)
    (nStar : ℝ) (J : Finset (NonInterceptContrast k L)) (zProj : Fin m → Fin k → ℝ)
    (Φ : Matrix (Fin m) (Fin p) ℝ) :
    rodRawRecoveryMatrix a k L hL cell s K_comp B nStar J zProj Φ =
      rawProjectionMatrix Φ * (rodCubeEvalMatrix a k L hL zProj * reconCellMatrix B nStar J *
        K_comp * cellMeanMatrix cell s) := by rfl

/-- Exact sequential equivalence showing `rodRawRecoveryMatrix` composes the five ROD stages. -/
theorem rodRawRecoveryMatrix_mulVec {m p : ℕ} (a : ℝ) (k L : ℕ) (hL : 2 ≤ L)
    (cell : Fin m → LatticeCell k L) (s : Fin m → ℝ)
    (K_comp : Matrix (LatticeCell k L) (LatticeCell k L) ℝ) (B : OrthonormalContrastBasis1D L)
    (nStar : ℝ) (J : Finset (NonInterceptContrast k L)) (zProj : Fin m → Fin k → ℝ)
    (Φ : Matrix (Fin m) (Fin p) ℝ) (y : Fin m → ℝ) :
    let yObs := fun g ↦ weightedCellMean (Finset.univ.filter fun i ↦ cell i = g) s y
    let yTilde := K_comp.mulVec yObs
    let yHat := (fun _ ↦ Statistics.sampleMean yTilde) + rodFittedVector B nStar J yTilde
    let yPred := fun i ↦ rodCubeInterp a k L hL yHat (zProj i)
    (rodRawRecoveryMatrix a k L hL cell s K_comp B nStar J zProj Φ).mulVec y =
      ProbabilityTheory.multipleOlsEstimate Φ yPred := by
  intro yObs yTilde yHat yPred
  rw [rodRawRecoveryMatrix_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    show (cellMeanMatrix cell s).mulVec y = yObs from funext (cellMeanMatrix_mulVec cell s y),
    show (reconCellMatrix B nStar J).mulVec (K_comp.mulVec yObs) = yHat from
      reconCellMatrix_mulVec B nStar J yTilde,
    show (rodCubeEvalMatrix a k L hL zProj).mulVec yHat = yPred from
      funext (rodCubeEvalMatrix_mulVec a k L hL zProj yHat), rawProjectionMatrix_mulVec]

/-- Specialization of `rodRawRecoveryMatrix_mulVec` to inverse-distance weighting. -/
theorem rodRawRecoveryMatrix_idw_mulVec {m p : ℕ} (a q : ℝ) (k L : ℕ) (hL : 2 ≤ L)
    (cell : Fin m → LatticeCell k L) (s : Fin m → ℝ) (B : OrthonormalContrastBasis1D L)
    (nStar : ℝ) (J : Finset (NonInterceptContrast k L)) (zProj : Fin m → Fin k → ℝ)
    (Φ : Matrix (Fin m) (Fin p) ℝ) (y : Fin m → ℝ) :
    let yObs := fun g ↦ weightedCellMean (Finset.univ.filter fun i ↦ cell i = g) s y
    let yTilde := idwCompletion k L q (occupiedCells cell) yObs
    let yHat := (fun _ ↦ Statistics.sampleMean yTilde) + rodFittedVector B nStar J yTilde
    let yPred := fun i ↦ rodCubeInterp a k L hL yHat (zProj i)
    (rodRawRecoveryMatrix a k L hL cell s (idwCompletionMatrix k L q (occupiedCells cell))
        B nStar J zProj Φ).mulVec y = ProbabilityTheory.multipleOlsEstimate Φ yPred := by
  simpa only [idwCompletion_eq_mulVec] using rodRawRecoveryMatrix_mulVec a k L hL cell s
    (idwCompletionMatrix k L q (occupiedCells cell)) B nStar J zProj Φ y

/-- Specialization of `rodRawRecoveryMatrix_mulVec` to global main-effects WLS completion
preserving occupied-cell means via `completeLattice`. -/
theorem rodRawRecoveryMatrix_globalWls_mulVec {m p : ℕ} (a : ℝ) (k L : ℕ) (hL : 2 ≤ L)
    (cell : Fin m → LatticeCell k L) (s : Fin m → ℝ) (B_comp B : OrthonormalContrastBasis1D L)
    (wS : LatticeCell k L → ℝ) (nStar : ℝ) (J : Finset (NonInterceptContrast k L))
    (zProj : Fin m → Fin k → ℝ) (Φ : Matrix (Fin m) (Fin p) ℝ) (y : Fin m → ℝ) :
    let yObs := fun g ↦ weightedCellMean (Finset.univ.filter fun i ↦ cell i = g) s y
    let yTilde := globalMainEffectsWlsCompletion k L B_comp (occupiedCells cell) wS yObs
    let yHat := (fun _ ↦ Statistics.sampleMean yTilde) + rodFittedVector B nStar J yTilde
    let yPred := fun i ↦ rodCubeInterp a k L hL yHat (zProj i)
    (rodRawRecoveryMatrix a k L hL cell s
        (globalWlsCompletionMatrix k L B_comp (occupiedCells cell) wS)
        B nStar J zProj Φ).mulVec y = ProbabilityTheory.multipleOlsEstimate Φ yPred := by
  simpa only [globalMainEffectsWlsCompletion_eq_mulVec] using
    rodRawRecoveryMatrix_mulVec a k L hL cell s
      (globalWlsCompletionMatrix k L B_comp (occupiedCells cell) wS) B nStar J zProj Φ y

/-- Specialization of `rodRawRecoveryMatrix_mulVec` to 2D columnwise linear completion. -/
theorem rodRawRecoveryMatrix_columnwiseLinear_mulVec {m p L : ℕ} (a : ℝ) (hL : 2 ≤ L)
    (cell : Fin m → LatticeCell 2 L) (s : Fin m → ℝ) (B : OrthonormalContrastBasis1D L)
    (nStar : ℝ) (J : Finset (NonInterceptContrast 2 L)) (zProj : Fin m → Fin 2 → ℝ)
    (Φ : Matrix (Fin m) (Fin p) ℝ) (y : Fin m → ℝ) :
    let yObs := fun g ↦ weightedCellMean (Finset.univ.filter fun i ↦ cell i = g) s y
    let yTilde := columnwiseLinearCompletion L (occupiedCells cell) yObs
    let yHat := (fun _ ↦ Statistics.sampleMean yTilde) + rodFittedVector B nStar J yTilde
    let yPred := fun i ↦ rodCubeInterp a 2 L hL yHat (zProj i)
    (rodRawRecoveryMatrix a 2 L hL cell s
        (columnwiseLinearCompletionMatrix L (occupiedCells cell))
        B nStar J zProj Φ).mulVec y = ProbabilityTheory.multipleOlsEstimate Φ yPred := by
  simpa only [columnwiseLinearCompletion_eq_mulVec] using
    rodRawRecoveryMatrix_mulVec a 2 L hL cell s
      (columnwiseLinearCompletionMatrix L (occupiedCells cell)) B nStar J zProj Φ y
end RodPipeline

section Calibration
variable {m p : ℕ}

/-- Continuous-linear-operator representation of `M : Matrix (Fin p) (Fin q) ℝ`. -/
noncomputable def matrixEuclideanCLM {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) :
    EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
  (Matrix.toEuclideanLin M).toContinuousLinearMap
theorem matrixEuclideanCLM_def {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) :
    matrixEuclideanCLM M = (Matrix.toEuclideanLin M).toContinuousLinearMap := by rfl
theorem matrixEuclideanCLM_apply {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ)
    (x : EuclideanSpace ℝ (Fin q)) : matrixEuclideanCLM M x =
      (WithLp.equiv 2 (Fin p → ℝ)).symm (M.mulVec (WithLp.equiv 2 (Fin q → ℝ) x)) := by rfl
theorem matrixEuclideanCLM_symm_apply {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) (v : Fin q → ℝ) :
    matrixEuclideanCLM M ((WithLp.equiv 2 (Fin q → ℝ)).symm v) =
      (WithLp.equiv 2 (Fin p → ℝ)).symm (M.mulVec v) := by rfl
theorem matrixEuclideanCLM_one (p : ℕ) (x : EuclideanSpace ℝ (Fin p)) :
    matrixEuclideanCLM (1 : Matrix (Fin p) (Fin p) ℝ) x = x := by
  simp [matrixEuclideanCLM_apply]
theorem matrixEuclideanCLM_mul {p q r : ℕ} (A : Matrix (Fin p) (Fin q) ℝ)
    (B : Matrix (Fin q) (Fin r) ℝ) (x : EuclideanSpace ℝ (Fin r)) :
    matrixEuclideanCLM (A * B) x = matrixEuclideanCLM A (matrixEuclideanCLM B x) := by
  simp only [matrixEuclideanCLM_apply, Equiv.apply_symm_apply, Matrix.mulVec_mulVec]
theorem matrixEuclideanCLM_comp {p q r : ℕ} (A : Matrix (Fin p) (Fin q) ℝ)
    (B : Matrix (Fin q) (Fin r) ℝ) :
    (matrixEuclideanCLM A).comp (matrixEuclideanCLM B) = matrixEuclideanCLM (A * B) :=
  ContinuousLinearMap.ext fun x ↦ (matrixEuclideanCLM_mul A B x).symm
theorem matrixEuclideanCLM_eq_toEuclideanCLM (M : Matrix (Fin p) (Fin p) ℝ) :
    matrixEuclideanCLM M = Matrix.toEuclideanCLM (𝕜 := ℝ) M := by
  ext x i; rfl

/-- Operator-theoretic formulation of exact recovery and calibration stability. -/
theorem calibratedOperator_recovery_and_stability {E F : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (R_op : E →L[ℝ] F) (Φ_op : F →L[ℝ] E) (C_op : F ≃L[ℝ] F)
    (hC : (C_op : F →L[ℝ] F) = R_op.comp Φ_op) (β : F) (ε : E) :
    C_op.symm (R_op (Φ_op β)) = β ∧
      C_op.symm (R_op (Φ_op β + ε)) - β = C_op.symm (R_op ε) ∧
      ‖C_op.symm (R_op (Φ_op β + ε)) - β‖ ≤ ‖(C_op.symm : F →L[ℝ] F)‖ * ‖R_op ε‖ := by
  have hExact : C_op.symm (R_op (Φ_op β)) = β := by
    rw [show R_op (Φ_op β) = C_op β from DFunLike.congr_fun hC.symm β,
      ContinuousLinearEquiv.symm_apply_apply]
  have hErr : C_op.symm (R_op (Φ_op β + ε)) - β = C_op.symm (R_op ε) := by
    rw [map_add, map_add, hExact, add_sub_cancel_left]
  exact ⟨hExact, hErr, hErr ▸ ContinuousLinearMap.le_opNorm (C_op.symm : F →L[ℝ] F) (R_op ε)⟩

section CalibrationMatrices
variable (R : Matrix (Fin p) (Fin m) ℝ) (Φ : Matrix (Fin m) (Fin p) ℝ)

/-- Response-free calibration matrix $\mathbf{C} = \mathcal{R}\boldsymbol{\Phi}$. -/
def calibrationMatrix : Matrix (Fin p) (Fin p) ℝ := R * Φ
theorem calibrationMatrix_def : calibrationMatrix R Φ = R * Φ := by rfl
@[simp, grind =]
theorem calibrationMatrix_apply (i j : Fin p) :
    calibrationMatrix R Φ i j = ∑ k : Fin m, R i k * Φ k j := by rfl
theorem calibrationMatrix_col_eq_mulVec (j : Fin p) :
    (fun i ↦ calibrationMatrix R Φ i j) = R.mulVec (fun k ↦ Φ k j) := by
  ext i; simp [calibrationMatrix_apply, Matrix.mulVec, dotProduct]
@[simp]
theorem calibrationMatrix_mulVec (β : Fin p → ℝ) :
    (calibrationMatrix R Φ).mulVec β = R.mulVec (Φ.mulVec β) := by
  rw [calibrationMatrix_def, Matrix.mulVec_mulVec]

/-- Raw projection $\widehat{\boldsymbol{\beta}}_{\mathrm{raw}} = \mathcal{R}\mathbf{y}$. -/
def rawProjection (y : Fin m → ℝ) : Fin p → ℝ := R.mulVec y
theorem rawProjection_def (y : Fin m → ℝ) : rawProjection R y = R.mulVec y := by rfl
@[simp, grind =]
theorem rawProjection_apply (y : Fin m → ℝ) (i : Fin p) :
    rawProjection R y i = R.mulVec y i := by rfl
theorem rawProjection_add (y₁ y₂ : Fin m → ℝ) :
    rawProjection R (y₁ + y₂) = rawProjection R y₁ + rawProjection R y₂ :=
  Matrix.mulVec_add R y₁ y₂

/-- Response-free calibrated projection
$\widehat{\boldsymbol{\beta}} = \mathbf{C}^{-1}\mathcal{R}\mathbf{y}$. -/
noncomputable def calibratedProjection (y : Fin m → ℝ) : Fin p → ℝ :=
  (calibrationMatrix R Φ)⁻¹.mulVec (R.mulVec y)
theorem calibratedProjection_def (y : Fin m → ℝ) :
    calibratedProjection R Φ y = (calibrationMatrix R Φ)⁻¹.mulVec (R.mulVec y) := by rfl
@[simp, grind =]
theorem calibratedProjection_apply (y : Fin m → ℝ) (i : Fin p) :
    calibratedProjection R Φ y i = ((calibrationMatrix R Φ)⁻¹.mulVec (R.mulVec y)) i := by rfl
theorem calibratedProjection_eq_inv_mulVec_rawProjection (y : Fin m → ℝ) :
    calibratedProjection R Φ y = (calibrationMatrix R Φ)⁻¹.mulVec (rawProjection R y) := by rfl
theorem calibratedProjection_add (y₁ y₂ : Fin m → ℝ) : calibratedProjection R Φ (y₁ + y₂) =
    calibratedProjection R Φ y₁ + calibratedProjection R Φ y₂ := by
  simp only [calibratedProjection_def, Matrix.mulVec_add]
theorem calibratedProjection_sub (y₁ y₂ : Fin m → ℝ) : calibratedProjection R Φ (y₁ - y₂) =
    calibratedProjection R Φ y₁ - calibratedProjection R Φ y₂ := by
  simp only [calibratedProjection_def, Matrix.mulVec_sub]
theorem calibratedProjection_smul (a : ℝ) (y : Fin m → ℝ) :
    calibratedProjection R Φ (a • y) = a • calibratedProjection R Φ y := by
  simp only [calibratedProjection_def, Matrix.mulVec_smul]

/-- Projected surface predictions $\widehat{m}_{\phi}(\mathbf{X}) =
\boldsymbol{\Phi}\widehat{\boldsymbol{\beta}}$. -/
noncomputable def calibratedBasisPrediction (y : Fin m → ℝ) : Fin m → ℝ :=
  Φ.mulVec (calibratedProjection R Φ y)
theorem calibratedBasisPrediction_def (y : Fin m → ℝ) :
    calibratedBasisPrediction R Φ y = Φ.mulVec (calibratedProjection R Φ y) := by rfl

/-- Exact recovery under response-free calibration when `calibrationMatrix R Φ` is nonsingular. -/
theorem calibratedProjection_exact_recovery (hC : IsUnit (calibrationMatrix R Φ).det)
    (β : Fin p → ℝ) : calibratedProjection R Φ (Φ.mulVec β) = β := by
  rw [calibratedProjection_def, ← calibrationMatrix_mulVec, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ hC, Matrix.one_mulVec]
theorem calibratedBasisPrediction_exact_recovery (hC : IsUnit (calibrationMatrix R Φ).det)
    (β : Fin p → ℝ) : calibratedBasisPrediction R Φ (Φ.mulVec β) = Φ.mulVec β := by
  rw [calibratedBasisPrediction_def, calibratedProjection_exact_recovery R Φ hC β]
/-- Calibrated projection error identity under noisy response `Φ *ᵥ β + ε`. -/
theorem calibratedProjection_error_eq (hC : IsUnit (calibrationMatrix R Φ).det)
    (β : Fin p → ℝ) (ε : Fin m → ℝ) :
    calibratedProjection R Φ (Φ.mulVec β + ε) - β =
      (calibrationMatrix R Φ)⁻¹.mulVec (R.mulVec ε) := by
  rw [calibratedProjection_add, calibratedProjection_exact_recovery R Φ hC β,
    add_sub_cancel_left, calibratedProjection_def]

/-- Euclidean $L^2$ norm stability bound for the calibrated projection error. -/
theorem calibratedProjection_error_norm_le (hC : IsUnit (calibrationMatrix R Φ).det)
    (β : Fin p → ℝ) (ε : Fin m → ℝ) :
    ‖(WithLp.equiv 2 (Fin p → ℝ)).symm (calibratedProjection R Φ (Φ.mulVec β + ε) - β)‖ ≤
      ‖matrixEuclideanCLM (calibrationMatrix R Φ)⁻¹‖ *
        ‖(WithLp.equiv 2 (Fin p → ℝ)).symm (R.mulVec ε)‖ := by
  rw [calibratedProjection_error_eq R Φ hC β ε, ← matrixEuclideanCLM_symm_apply]
  exact ContinuousLinearMap.le_opNorm (matrixEuclideanCLM (calibrationMatrix R Φ)⁻¹) _

/-- Submultiplicative Euclidean norm bound in terms of `‖ε‖₂`. -/
theorem calibratedProjection_error_norm_le_mul_opNorm (hC : IsUnit (calibrationMatrix R Φ).det)
    (β : Fin p → ℝ) (ε : Fin m → ℝ) :
    ‖(WithLp.equiv 2 (Fin p → ℝ)).symm (calibratedProjection R Φ (Φ.mulVec β + ε) - β)‖ ≤
      ‖matrixEuclideanCLM (calibrationMatrix R Φ)⁻¹‖ * ‖matrixEuclideanCLM R‖ *
        ‖(WithLp.equiv 2 (Fin m → ℝ)).symm ε‖ := by
  have h1 := calibratedProjection_error_norm_le R Φ hC β ε
  rw [← matrixEuclideanCLM_symm_apply R ε] at h1
  exact h1.trans <| (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm
    (matrixEuclideanCLM R) _) (norm_nonneg _)).trans_eq (by ring)

/-- Euclidean recovery and stability via canonical `Matrix.toEuclideanCLE` from
`IsUnit (calibrationMatrix R Φ).det`. -/
theorem calibratedEuclidean_recovery_and_stability_of_isUnit_det
    (hC : IsUnit (calibrationMatrix R Φ).det)
    (β : EuclideanSpace ℝ (Fin p)) (ε : EuclideanSpace ℝ (Fin m)) :
    let C_op := (calibrationMatrix R Φ).toEuclideanCLE hC.ne_zero
    let R_op := matrixEuclideanCLM R
    let Φ_op := matrixEuclideanCLM Φ
    C_op.symm (R_op (Φ_op β)) = β ∧
      C_op.symm (R_op (Φ_op β + ε)) - β = C_op.symm (R_op ε) ∧
      ‖C_op.symm (R_op (Φ_op β + ε)) - β‖ ≤
        ‖matrixEuclideanCLM (calibrationMatrix R Φ)⁻¹‖ * ‖R_op ε‖ ∧
      ‖C_op.symm (R_op (Φ_op β + ε)) - β‖ ≤
        ‖matrixEuclideanCLM (calibrationMatrix R Φ)⁻¹‖ * ‖R_op‖ * ‖ε‖ := by
  intro C_op R_op Φ_op
  have hcoe : (C_op : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)) =
      R_op.comp Φ_op := by
    rw [Matrix.coe_toEuclideanCLE, ← matrixEuclideanCLM_eq_toEuclideanCLM,
      calibrationMatrix_def, matrixEuclideanCLM_comp]
  have hsymm : (C_op.symm : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)) =
      matrixEuclideanCLM (calibrationMatrix R Φ)⁻¹ := by
    ext y i
    change (C_op.symm y).ofLp i = _
    rw [Matrix.toEuclideanCLE_symm_apply]; rfl
  obtain ⟨hExact, hErr, hBound⟩ :=
    calibratedOperator_recovery_and_stability R_op Φ_op C_op hcoe β ε
  rw [hsymm] at hBound
  exact ⟨hExact, hErr, hBound, hBound.trans <| (mul_le_mul_of_nonneg_left
    (ContinuousLinearMap.le_opNorm R_op ε) (norm_nonneg _)).trans_eq (by ring)⟩
end CalibrationMatrices

theorem calibrationMatrix_rodRawRecoveryMatrix {k L : ℕ} (a : ℝ) (hL : 2 ≤ L)
    (cell : Fin m → LatticeCell k L) (s : Fin m → ℝ)
    (K_comp : Matrix (LatticeCell k L) (LatticeCell k L) ℝ) (B : OrthonormalContrastBasis1D L)
    (nStar : ℝ) (J : Finset (NonInterceptContrast k L)) (zProj : Fin m → Fin k → ℝ)
    (Φ : Matrix (Fin m) (Fin p) ℝ) :
    calibrationMatrix (rodRawRecoveryMatrix a k L hL cell s K_comp B nStar J zProj Φ) Φ =
      rodRawRecoveryMatrix a k L hL cell s K_comp B nStar J zProj Φ * Φ := by
  rw [calibrationMatrix_def]

/-- Euclidean operator formulation of exact recovery and calibration stability. -/
theorem calibratedEuclideanOperator_recovery_and_stability
    (R_op : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (Φ_op : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (C_op : EuclideanSpace ℝ (Fin p) ≃L[ℝ] EuclideanSpace ℝ (Fin p))
    (hC : (C_op : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)) = R_op.comp Φ_op)
    (β : EuclideanSpace ℝ (Fin p)) (ε : EuclideanSpace ℝ (Fin m)) :
    C_op.symm (R_op (Φ_op β)) = β ∧
      C_op.symm (R_op (Φ_op β + ε)) - β = C_op.symm (R_op ε) ∧
      ‖C_op.symm (R_op (Φ_op β + ε)) - β‖ ≤
        ‖(C_op.symm : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p))‖ * ‖R_op ε‖ :=
  calibratedOperator_recovery_and_stability R_op Φ_op C_op hC β ε
end Calibration

end Papers.arxiv_2607_26219
