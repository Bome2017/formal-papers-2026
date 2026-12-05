module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hristos Tyralis, Georgia Papacharalampous,
   "Kling-Gupta linear regression", arXiv:2606.09391, https://arxiv.org/abs/2606.09391. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.LinearModel.MultipleOLS
public import PaperLib.Statistics.LinearModel.SimpleOLS
public import Mathlib.Basic.Real.Sign

import Mathlib.Algebra.Order.Star.Real

/-!
# Linear Models, Centering Algebra, and Ordinary Least Squares with Intercept

Finite-sample centering algebra, linear regression models with an unconstrained intercept, full
column-rank equivalences for centered and intercept-augmented design matrices, and ordinary least
squares (OLS) training and test prediction theory from `arXiv:2606.09391` (Sections 2.7.1, 2.7.2,
2.8.1, 2.8.2, equation (3.5), and Appendix A).

All declarations build directly on `ProbabilityTheory.sampleMean`, `ProbabilityTheory.centerVec`,
`ProbabilityTheory.sampleVariance`, `ProbabilityTheory.sampleStdDev`,
`ProbabilityTheory.sampleCovariance`, `ProbabilityTheory.empiricalCorrelation`,
`ProbabilityTheory.gramMatrix`, `ProbabilityTheory.olsObjective`,
`ProbabilityTheory.multipleOlsEstimate`, `ProbabilityTheory.olsSlope`,
`ProbabilityTheory.olsIntercept`, `ProbabilityTheory.olsPredict`, and
`ProbabilityTheory.olsFitted`.

## Main declarations

- `centeringMatrix`, `colSampleMean`, `centerCols`, `augmentOnes`, `linearPred`,
  `sampleCovMatrix`, `sampleCrossCovVec`: centering projection matrix
  $P_n = I_n - n^{-1} \mathbf{1}_n \mathbf{1}_n^{\mathsf{T}}$, column sample-mean vector,
  column-centered design matrix, intercept-augmented design matrix, affine linear model predictor,
  predictor sample covariance matrix, and predictor-response cross-covariance vector, together with
  symmetry, idempotence, Pythagorean norm decomposition, and empirical mean-squared-error expansion.
- `injective_centerCols_iff`, `injective_augmentOnes_iff`,
  `card_lt_of_injective_of_ones_not_mem_range`, `posDef_sampleCovMatrix`,
  `isUnit_det_sampleCovMatrix`: exact Amrhein et al. (1996) Property 4 equivalence between full
  column rank of `centerCols X` on a nonempty sample and full column rank of `X` with the all-ones
  vector excluded from `col(X)`, dimension bound $|\kappa| < |\iota|$, and positive definiteness /
  invertibility of `sampleCovMatrix X`.
- `centerVec_linearPred`, `sampleMean_linearPred`, `sampleVariance_linearPred`,
  `sampleStdDev_linearPred`, `sampleVariance_linearPred_pos_iff`,
  `empiricalCorrelation_linearPred`, `sampleMean_affine_pred`, `sampleStdDev_affine_pred`,
  `empiricalCorrelation_affine_pred`: sample mean, centered vector, variance, standard deviation,
  and Pearson correlation of multiple- and single-predictor linear models.
- `olsSlopeVec`, `olsInterceptVal`, `olsTrainPred`, `olsTestPred`,
  `isMinOn_sum_sq_linearPred_iff_eq_ols`, `olsStdDev`, `olsCorr`, `olsCorrZero`: closed-form OLS
  slope and intercept estimators, unique global mean-squared-error optimality, training prediction
  mean alignment, variance-reduction inequality $\sigma_{\mathrm{OLS}} \le \sigma(y)$, correlation
  identities $\rho_{\mathrm{OLS}} = \sigma_{\mathrm{OLS}} / \sigma(y) > 0$, and zero-extended
  correlation $\rho_{\mathrm{OLS}_{(0)}} \in [0, 1]$.
- `olsSlope_eq_corr_mul_div`, `sampleMean_olsFitted`, `sampleStdDev_olsFitted`,
  `empiricalCorrelation_olsFitted`, `olsSlopeVec_fin_one`, `olsInterceptVal_fin_one`,
  `olsTrainPred_fin_one`, `olsCorrZero_fin_one`: single-predictor OLS identities and exact `Fin 1`
  design-matrix specialization bridges.

## Source correspondence

From `arXiv:2606.09391` (`main.tex`):

- Appendix A, , , ,
  , , , ,
  , , :
  `centeringMatrix`, `centeringMatrix_transpose`, `centeringMatrix_mul_self`,
  `centeringMatrix_mulVec_eq_centerVec`, `centeringMatrix_mulVec_ones`,
  `sum_sq_eq_card_mul_sampleMean_sq_add_sampleVariance`, `dotProduct_centerVec_ones`,
  `sum_sq_sub_div_card_eq`, `colSampleMean`, `centerCols`, `centeringMatrix_mul_eq_centerCols`.
- Section 2.7.1, , ,
  , , ,
  , ,
  , :
  `augmentOnes`, `linearPred`, `augmentOnes_mulVec`, `augmentOnes_mulVec_eq_linearPred`,
  `sampleCovMatrix`, `sampleCovMatrix_apply_eq_sampleCovariance`, `sampleCovMatrix_transpose`,
  `sampleCovMatrix_posSemidef`, `sampleCrossCovVec`, `sampleCrossCovVec_apply_eq_sampleCovariance`,
  `sampleCrossCovVec_eq_transpose_mul_centeringMatrix`, `injective_centerCols_iff`,
  `nonempty_of_ones_not_mem_range`, `injective_centerCols`, `injective_augmentOnes_iff`,
  `injective_augmentOnes`, `card_lt_of_injective_of_ones_not_mem_range`,
  `card_le_of_injective_of_ones_not_mem_range`, `posDef_transpose_mul_centerCols`,
  `posDef_sampleCovMatrix`, `isUnit_det_sampleCovMatrix`, `centerVec_linearPred`,
  `sampleMean_centerVec_linearPred`, `sampleMean_linearPred`, `sampleVariance_linearPred`,
  `sampleStdDev_linearPred`, `sampleVariance_linearPred_pos_iff`,
  `sampleStdDev_linearPred_pos_iff`, `sampleCovariance_linearPred`,
  `empiricalCorrelation_linearPred`.
- Section 2.7.2, , ,
  : `sampleMean_affine_pred`, `sampleVariance_affine_pred`,
  `sampleStdDev_affine_pred`, `empiricalCorrelation_affine_pred`.
- Section 2.8.1 & Section 3.1.1, ,
  , ,
  , ,
  , ,
  , ,
  , ,
  , ,
  : `olsSlopeVec`, `olsSlopeVec_eq_multipleOlsEstimate`,
  `olsInterceptVal`, `olsTrainPred`, `olsTestPred`, `isMinOn_sum_sq_linearPred_iff_eq_ols`,
  `olsStdDev`, `olsCorr`, `olsCorrZero`, `sampleMean_olsTrainPred`, `centerVec_olsTrainPred`,
  `olsStdDev_eq_sqrt_quadForm`, `olsStdDev_sq`, `olsStdDev_eq_sqrt_centering_quadForm`,
  `sampleCrossCovVec_eq_sampleCovMatrix_mulVec_olsSlopeVec`, `olsSlopeVec_eq_zero_iff`,
  `olsStdDev_pos_iff`, `olsStdDev_eq_zero_iff`, `olsTrainPred_of_sampleCrossCovVec_eq_zero`,
  `sampleVariance_pos_of_sampleCrossCovVec_ne_zero`, `olsCorr_eq_div`, `olsCorr_pos`,
  `olsCorr_le_one`, `olsCorrZero_eq_div`, `olsStdDev_eq_olsCorrZero_mul_sampleStdDev`,
  `olsCorrZero_nonneg`, `olsCorrZero_le_one`, `olsStdDev_le_sampleStdDev`.
- Section 2.8.2, ,
  , ,
  , ,
  : `olsSlope_eq_corr_mul_div`,
  `sampleMean_olsFitted`, `sampleStdDev_olsFitted`, `empiricalCorrelation_olsFitted`,
  `injective_fin_one_and_ones_not_mem_range_iff`, `olsSlopeVec_fin_one`,
  `olsInterceptVal_fin_one`, `olsTrainPred_fin_one`, `olsTestPred_fin_one`, `olsStdDev_fin_one`,
  `olsCorrZero_fin_one`, `ols_fin_four_two_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_09391

open ProbabilityTheory
open scoped Matrix

/-! ### Centering Matrix, Pythagorean Norm Identity, and Empirical MSE Expansion -/

section CenteringMatrix

/-- The $n \times n$ centering matrix $P = I - |\iota|^{-1} \mathbf{1}\mathbf{1}^{\mathsf{T}}$ over
a finite index type `ι`. -/
noncomputable def centeringMatrix (ι : Type*) [Fintype ι] [DecidableEq ι] : Matrix ι ι ℝ :=
  1 - ((Fintype.card ι : ℝ))⁻¹ • Matrix.of (fun _ _ ↦ (1 : ℝ))

lemma centeringMatrix_def (ι : Type*) [Fintype ι] [DecidableEq ι] :
    centeringMatrix ι = 1 - ((Fintype.card ι : ℝ))⁻¹ • Matrix.of (fun _ _ ↦ (1 : ℝ)) := by rfl

@[simp, grind =]
lemma centeringMatrix_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    centeringMatrix ι i j = (if i = j then 1 else 0) - ((Fintype.card ι : ℝ))⁻¹ := by
  simp [centeringMatrix_def, Matrix.one_apply]

/-- The centering matrix `centeringMatrix ι` is symmetric. -/
@[simp, grind =]
theorem centeringMatrix_transpose (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (centeringMatrix ι)ᵀ = centeringMatrix ι := by
  ext i j
  simp [eq_comm]

/-- Symmetry predicate `(centeringMatrix ι).IsSymm`. -/
theorem centeringMatrix_isSymm (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (centeringMatrix ι).IsSymm :=
  centeringMatrix_transpose ι

/-- The centering matrix is idempotent: `centeringMatrix ι * centeringMatrix ι = centeringMatrix ι`.
-/
theorem centeringMatrix_mul_self (ι : Type*) [Fintype ι] [DecidableEq ι] :
    centeringMatrix ι * centeringMatrix ι = centeringMatrix ι := by
  ext i j
  have : Nonempty ι := ⟨i⟩
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Matrix.mul_apply]
  have hterm : ∀ k : ι,
      centeringMatrix ι i k * centeringMatrix ι k j =
        (if i = k then (1 : ℝ) else 0) * (if k = j then 1 else 0) -
          (if i = k then 1 else 0) * ((Fintype.card ι : ℝ))⁻¹ -
          (if k = j then 1 else 0) * ((Fintype.card ι : ℝ))⁻¹ +
          ((Fintype.card ι : ℝ))⁻¹ ^ 2 := fun k ↦ by
    rw [centeringMatrix_apply, centeringMatrix_apply]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, centeringMatrix_apply]
  have h1 : (∑ k : ι, (if i = k then (1 : ℝ) else 0) * (if k = j then 1 else 0)) =
      if i = j then 1 else 0 := by
    simp
  have h2 : (∑ k : ι, (if i = k then (1 : ℝ) else 0) * ((Fintype.card ι : ℝ))⁻¹) =
      ((Fintype.card ι : ℝ))⁻¹ := by
    simp
  have h3 : (∑ k : ι, (if k = j then (1 : ℝ) else 0) * ((Fintype.card ι : ℝ))⁻¹) =
      ((Fintype.card ι : ℝ))⁻¹ := by
    simp
  have h4 : (∑ _k : ι, ((Fintype.card ι : ℝ))⁻¹ ^ 2) = ((Fintype.card ι : ℝ))⁻¹ := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sq, ← mul_assoc,
      mul_inv_cancel₀ hn, one_mul]
  rw [h1, h2, h3, h4]
  ring

/-- Transpose-product idempotence `(centeringMatrix ι)ᵀ * centeringMatrix ι = centeringMatrix ι`. -/
theorem centeringMatrix_transpose_mul_self (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (centeringMatrix ι)ᵀ * centeringMatrix ι = centeringMatrix ι := by
  rw [centeringMatrix_transpose, centeringMatrix_mul_self]

/-- Multiplying `centeringMatrix ι` by a vector `x` produces `centerVec x`. -/
theorem centeringMatrix_mulVec_eq_centerVec {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℝ) :
    centeringMatrix ι *ᵥ x = centerVec x := by
  ext i
  rw [Matrix.mulVec, dotProduct, centerVec_apply, sampleMean_apply]
  have hterm : ∀ j : ι,
      centeringMatrix ι i j * x j =
        (if i = j then x j else 0) - ((Fintype.card ι : ℝ))⁻¹ * x j := fun j ↦ by
    rw [centeringMatrix_apply]
    split_ifs with hij <;> ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hi : (∑ j : ι, if i = j then x j else 0) = x i := by simp
  rw [hi, div_eq_inv_mul]

/-- The centering matrix annihilates the all-ones vector. -/
theorem centeringMatrix_mulVec_ones (ι : Type*) [Fintype ι] [DecidableEq ι] :
    centeringMatrix ι *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
  rw [centeringMatrix_mulVec_eq_centerVec, centerVec_const]

end CenteringMatrix

section SampleIdentities

variable {ι : Type*} [Fintype ι]

/-- Orthogonality of any centered vector `centerVec x` to the all-ones vector. -/
theorem dotProduct_centerVec_ones (x : ι → ℝ) :
    centerVec x ⬝ᵥ (fun _ : ι ↦ (1 : ℝ)) = 0 := by
  simpa [dotProduct] using sum_centerVec x

/-- Pythagorean decomposition of the squared Euclidean norm into mean and variance components:
$\sum_{i \in \iota} x_i^2 = |\iota| (\bar{x}^2 + \sigma^2(x))$. -/
theorem sum_sq_eq_card_mul_sampleMean_sq_add_sampleVariance (x : ι → ℝ) :
    (∑ i : ι, x i ^ 2) = (Fintype.card ι : ℝ) * (sampleMean x ^ 2 + sampleVariance x) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  · have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hexp : ∀ i : ι, x i ^ 2 =
        sampleMean x ^ 2 + centerVec x i ^ 2 + 2 * sampleMean x * centerVec x i := fun i ↦ by
      rw [centerVec_apply]
      ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, sum_centerVec, mul_zero, add_zero,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [sampleVariance_def, sampleCentralMoment_eq_sum_centerVec, mul_add, mul_div_cancel₀ _ hn]

/-- Bias--variance--covariance decomposition of the empirical mean squared error on a nonempty
finite sample: $|\iota|^{-1} \sum_i (z_i - y_i)^2 = (\bar{z} - \bar{y})^2 + \sigma^2(z) +
\sigma^2(y) - 2 \mathrm{Cov}_n(z, y)$. -/
theorem sum_sq_sub_div_card_eq [Nonempty ι] (z y : ι → ℝ) :
    (∑ i : ι, (z i - y i) ^ 2) / (Fintype.card ι : ℝ) =
      (sampleMean z - sampleMean y) ^ 2 + sampleVariance z + sampleVariance y -
        2 * sampleCovariance z y := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hmean : sampleMean (fun i ↦ z i - y i) = sampleMean z - sampleMean y := by
    simp only [sampleMean_apply, Finset.sum_sub_distrib, sub_div]
  have hvar : sampleVariance (fun i ↦ z i - y i) =
      sampleVariance z + sampleVariance y - 2 * sampleCovariance z y := by
    rw [sampleVariance_def, sampleCentralMoment_def, hmean, sampleVariance_def,
      sampleCentralMoment_eq_sum_centerVec, sampleVariance_def,
      sampleCentralMoment_eq_sum_centerVec, sampleCovariance_eq_sum_centerVec]
    have hpt : ∀ i : ι, (z i - y i - (sampleMean z - sampleMean y)) ^ 2 =
        centerVec z i ^ 2 + centerVec y i ^ 2 - 2 * (centerVec z i * centerVec y i) := fun i ↦ by
      rw [centerVec_apply, centerVec_apply]
      ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  rw [sum_sq_eq_card_mul_sampleMean_sq_add_sampleVariance (fun i ↦ z i - y i),
    mul_div_cancel_left₀ _ hn, hmean, hvar]
  ring

end SampleIdentities

/-! ### Column Means, Centered Design, Augmented Design, and Linear Model Matrices -/

section LinearModelMatrices

variable {ι κ : Type*}

/-- Componentwise vector of sample means of the columns of `X : Matrix ι κ ℝ`. -/
noncomputable def colSampleMean [Fintype ι] (X : Matrix ι κ ℝ) : κ → ℝ :=
  fun j ↦ sampleMean (fun i ↦ X i j)

lemma colSampleMean_def [Fintype ι] (X : Matrix ι κ ℝ) :
    colSampleMean X = fun j ↦ sampleMean (fun i ↦ X i j) := by rfl

@[simp, grind =]
lemma colSampleMean_apply [Fintype ι] (X : Matrix ι κ ℝ) (j : κ) :
    colSampleMean X j = sampleMean (fun i ↦ X i j) := by rfl

/-- Column-centered design matrix $X_{\mathrm{c}}$ obtained by subtracting each column's sample
mean. -/
noncomputable def centerCols [Fintype ι] (X : Matrix ι κ ℝ) : Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ X i j - colSampleMean X j

lemma centerCols_def [Fintype ι] (X : Matrix ι κ ℝ) :
    centerCols X = Matrix.of fun i j ↦ X i j - colSampleMean X j := by rfl

@[simp, grind =]
lemma centerCols_apply [Fintype ι] (X : Matrix ι κ ℝ) (i : ι) (j : κ) :
    centerCols X i j = X i j - colSampleMean X j := by rfl

/-- Column `j` of `centerCols X` equals `centerVec` of column `j` of `X`. -/
theorem centerCols_col_eq_centerVec [Fintype ι] (X : Matrix ι κ ℝ) (j : κ) :
    (fun i ↦ centerCols X i j) = centerVec (fun i ↦ X i j) := by rfl

/-- Left-multiplying `X` by `centeringMatrix ι` produces `centerCols X`. -/
theorem centeringMatrix_mul_eq_centerCols [Fintype ι] [DecidableEq ι] (X : Matrix ι κ ℝ) :
    centeringMatrix ι * X = centerCols X := by
  ext i j
  change (centeringMatrix ι *ᵥ fun k ↦ X k j) i = centerCols X i j
  rw [centeringMatrix_mulVec_eq_centerVec, centerVec_apply, centerCols_apply, colSampleMean_apply]

/-- Intercept-augmented design matrix
$\widetilde{X} \in \mathbb{R}^{\iota \times \mathrm{Option}\,\kappa}$ mapping `none` to the
all-ones intercept column and `some j` to predictor column `j`. -/
def augmentOnes (X : Matrix ι κ ℝ) : Matrix ι (Option κ) ℝ :=
  Matrix.of fun i o ↦ Option.casesOn o 1 (fun j ↦ X i j)

lemma augmentOnes_def (X : Matrix ι κ ℝ) :
    augmentOnes X = Matrix.of fun i o ↦ Option.casesOn o 1 (fun j ↦ X i j) := by rfl

@[simp, grind =]
lemma augmentOnes_apply_none (X : Matrix ι κ ℝ) (i : ι) :
    augmentOnes X i none = 1 := by rfl

@[simp, grind =]
lemma augmentOnes_apply_some (X : Matrix ι κ ℝ) (i : ι) (j : κ) :
    augmentOnes X i (some j) = X i j := by rfl

/-- Linear model prediction vector $z = X a + b \mathbf{1}$ for design matrix `X : Matrix ι κ ℝ`,
slope vector `a : κ → ℝ`, and scalar intercept `b : ℝ`. -/
def linearPred [Fintype κ] (X : Matrix ι κ ℝ) (a : κ → ℝ) (b : ℝ) : ι → ℝ :=
  fun i ↦ (X *ᵥ a) i + b

lemma linearPred_def [Fintype κ] (X : Matrix ι κ ℝ) (a : κ → ℝ) (b : ℝ) :
    linearPred X a b = fun i ↦ (X *ᵥ a) i + b := by rfl

@[simp, grind =]
lemma linearPred_apply [Fintype κ] (X : Matrix ι κ ℝ) (a : κ → ℝ) (b : ℝ) (i : ι) :
    linearPred X a b i = (X *ᵥ a) i + b := by rfl

/-- Bridge expressing `linearPred X a b` as matrix-vector multiplication by `augmentOnes X`. -/
theorem augmentOnes_mulVec [Fintype κ] (X : Matrix ι κ ℝ) (a : κ → ℝ) (b : ℝ) :
    augmentOnes X *ᵥ (fun o ↦ Option.casesOn o b a) = linearPred X a b := by
  ext i
  rw [Matrix.mulVec, dotProduct, Fintype.sum_option, augmentOnes_apply_none, one_mul,
    linearPred_apply, Matrix.mulVec, dotProduct, add_comm]
  rfl

/-- Every matrix-vector product `augmentOnes X *ᵥ θ` is `linearPred` with slope `j ↦ θ (some j)`
and intercept `θ none`. -/
theorem augmentOnes_mulVec_eq_linearPred [Fintype κ] (X : Matrix ι κ ℝ) (θ : Option κ → ℝ) :
    augmentOnes X *ᵥ θ = linearPred X (fun j ↦ θ (some j)) (θ none) := by
  rw [← augmentOnes_mulVec]
  congr 1
  ext o
  cases o <;> rfl

/-- Sample covariance matrix $S = |\iota|^{-1} X_{\mathrm{c}}^{\mathsf{T}} X_{\mathrm{c}}$ of the
predictor columns of `X`. -/
noncomputable def sampleCovMatrix [Fintype ι] (X : Matrix ι κ ℝ) : Matrix κ κ ℝ :=
  ((Fintype.card ι : ℝ))⁻¹ • ((centerCols X)ᵀ * centerCols X)

lemma sampleCovMatrix_def [Fintype ι] (X : Matrix ι κ ℝ) :
    sampleCovMatrix X = ((Fintype.card ι : ℝ))⁻¹ • ((centerCols X)ᵀ * centerCols X) := by rfl

lemma sampleCovMatrix_eq_smul_gramMatrix [Fintype ι] (X : Matrix ι κ ℝ) :
    sampleCovMatrix X = ((Fintype.card ι : ℝ))⁻¹ • gramMatrix (centerCols X) := by rfl

/-- Entry `(j, l)` of `sampleCovMatrix X` equals `sampleCovariance` of columns `j` and `l`. -/
theorem sampleCovMatrix_apply_eq_sampleCovariance [Fintype ι] (X : Matrix ι κ ℝ) (j l : κ) :
    sampleCovMatrix X j l = sampleCovariance (fun i ↦ X i j) (fun i ↦ X i l) := by
  rw [sampleCovMatrix_eq_smul_gramMatrix, Matrix.smul_apply, smul_eq_mul, gramMatrix_apply,
    sampleCovariance_eq_sum_centerVec, div_eq_inv_mul]
  rfl

/-- The predictor sample covariance matrix `sampleCovMatrix X` is symmetric. -/
@[simp, grind =]
theorem sampleCovMatrix_transpose [Fintype ι] (X : Matrix ι κ ℝ) :
    (sampleCovMatrix X)ᵀ = sampleCovMatrix X := by
  rw [sampleCovMatrix_eq_smul_gramMatrix, Matrix.transpose_smul, gramMatrix_transpose]

/-- Symmetry predicate `(sampleCovMatrix X).IsSymm`. -/
theorem sampleCovMatrix_isSymm [Fintype ι] (X : Matrix ι κ ℝ) :
    (sampleCovMatrix X).IsSymm :=
  sampleCovMatrix_transpose X

/-- The predictor sample covariance matrix `sampleCovMatrix X` is positive semidefinite. -/
theorem sampleCovMatrix_posSemidef [Fintype ι] [Finite κ] (X : Matrix ι κ ℝ) :
    (sampleCovMatrix X).PosSemidef := by
  rw [sampleCovMatrix_eq_smul_gramMatrix]
  exact (gramMatrix_posSemidef (centerCols X)).smul (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- Sample cross-covariance vector $s = |\iota|^{-1} X_{\mathrm{c}}^{\mathsf{T}} y_{\mathrm{c}}$
between the columns of `X` and response `y`. -/
noncomputable def sampleCrossCovVec [Fintype ι] (X : Matrix ι κ ℝ) (y : ι → ℝ) : κ → ℝ :=
  ((Fintype.card ι : ℝ))⁻¹ • ((centerCols X)ᵀ *ᵥ centerVec y)

lemma sampleCrossCovVec_def [Fintype ι] (X : Matrix ι κ ℝ) (y : ι → ℝ) :
    sampleCrossCovVec X y = ((Fintype.card ι : ℝ))⁻¹ • ((centerCols X)ᵀ *ᵥ centerVec y) := by rfl

/-- Coordinate `j` of `sampleCrossCovVec X y` equals `sampleCovariance` of column `j` of `X` with
`y`. -/
theorem sampleCrossCovVec_apply_eq_sampleCovariance [Fintype ι] (X : Matrix ι κ ℝ) (y : ι → ℝ)
    (j : κ) :
    sampleCrossCovVec X y j = sampleCovariance (fun i ↦ X i j) y := by
  rw [sampleCrossCovVec_def, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    sampleCovariance_eq_sum_centerVec, div_eq_inv_mul]
  rfl

/-- Representation $s = |\iota|^{-1} X^{\mathsf{T}} P y$ of `sampleCrossCovVec` via
`centeringMatrix ι`. -/
theorem sampleCrossCovVec_eq_transpose_mul_centeringMatrix [Fintype ι] [DecidableEq ι]
    (X : Matrix ι κ ℝ) (y : ι → ℝ) :
    sampleCrossCovVec X y = ((Fintype.card ι : ℝ))⁻¹ • (Xᵀ *ᵥ (centeringMatrix ι *ᵥ y)) := by
  rw [sampleCrossCovVec_def, ← centeringMatrix_mul_eq_centerCols X,
    ← centeringMatrix_mulVec_eq_centerVec y, Matrix.transpose_mul, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec y (centeringMatrix ι)ᵀ (centeringMatrix ι),
    centeringMatrix_transpose_mul_self]

end LinearModelMatrices

/-! ### Amrhein et al. (1996) Property 4 and Linear-Model Sample Statistics -/

section AugmentOnesRank

variable {ι κ : Type*} [Fintype κ]

/-- Excluding the all-ones vector from `Set.range X.mulVec` forces `Nonempty ι`. -/
theorem nonempty_of_ones_not_mem_range {X : Matrix ι κ ℝ}
    (h1 : (fun _ : ι ↦ (1 : ℝ)) ∉ Set.range X.mulVec) :
    Nonempty ι := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exfalso
    exact h1 ⟨0, Subsingleton.elim _ _⟩
  · exact hι

/-- The intercept-augmented design matrix `augmentOnes X` has full column rank if and only if `X`
has full column rank and the all-ones vector does not lie in `Set.range X.mulVec`. -/
theorem injective_augmentOnes_iff (X : Matrix ι κ ℝ) :
    Function.Injective (augmentOnes X).mulVec ↔
      (Function.Injective X.mulVec ∧ (fun _ : ι ↦ (1 : ℝ)) ∉ Set.range X.mulVec) := by
  constructor
  · intro hinj
    refine ⟨fun u v huv ↦ ?_, ?_⟩
    · have heq : augmentOnes X *ᵥ (fun o ↦ Option.casesOn o 0 u) =
          augmentOnes X *ᵥ (fun o ↦ Option.casesOn o 0 v) := by
        rw [augmentOnes_mulVec, augmentOnes_mulVec]
        ext i
        simp [huv]
      have hθ := hinj heq
      ext j
      exact congrFun hθ (some j)
    · rintro ⟨u, hu⟩
      have heq : augmentOnes X *ᵥ (fun o ↦ Option.casesOn o (-1) u) = augmentOnes X *ᵥ 0 := by
        rw [augmentOnes_mulVec, Matrix.mulVec_zero]
        ext i
        simp [hu]
      have hθ := congrFun (hinj heq) none
      norm_num at hθ
  · rintro ⟨hX, h1⟩ θ₁ θ₂ hθ
    set δ : Option κ → ℝ := θ₁ - θ₂
    set a : κ → ℝ := fun j ↦ δ (some j)
    set b : ℝ := δ none
    have hsub : augmentOnes X *ᵥ δ = 0 := by
      rw [Matrix.mulVec_sub, hθ, sub_self]
    rw [augmentOnes_mulVec_eq_linearPred] at hsub
    have hXa : X *ᵥ a = fun _ ↦ -b := by
      ext i
      have hi : (X *ᵥ a) i + b = 0 := congrFun hsub i
      linarith
    have hb0 : b = 0 := by
      by_contra hb_ne
      apply h1
      refine ⟨(-b)⁻¹ • a, ?_⟩
      ext i
      rw [Matrix.mulVec_smul, hXa, Pi.smul_apply, smul_eq_mul,
        inv_mul_cancel₀ (neg_ne_zero.mpr hb_ne)]
    have ha0 : a = 0 := by
      apply hX
      rw [hXa, hb0, neg_zero, Matrix.mulVec_zero]
      rfl
    have hδ0 : δ = 0 := by
      ext o
      cases o with
      | none => exact hb0
      | some j => exact congrFun ha0 j
    exact sub_eq_zero.mp hδ0

/-- Full column rank of `augmentOnes X` under `Function.Injective X.mulVec` and
`(fun _ ↦ 1) ∉ Set.range X.mulVec`. -/
theorem injective_augmentOnes {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec)
    (h1 : (fun _ : ι ↦ (1 : ℝ)) ∉ Set.range X.mulVec) :
    Function.Injective (augmentOnes X).mulVec :=
  (injective_augmentOnes_iff X).mpr ⟨hX, h1⟩

end AugmentOnesRank

section RankAndLinearModelStats

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

private lemma sampleMean_mulVec (X : Matrix ι κ ℝ) (v : κ → ℝ) :
    sampleMean (X *ᵥ v) = colSampleMean X ⬝ᵥ v := by
  have hsum : (∑ i : ι, (X *ᵥ v) i) = ∑ j : κ, (∑ i : ι, X i j) * v j := by
    have hpt : ∀ i : ι, (X *ᵥ v) i = ∑ j : κ, X i j * v j := fun _ ↦ rfl
    simp_rw [hpt]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ (v j)).symm
  rw [sampleMean_apply, hsum, Finset.sum_div, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [colSampleMean_apply, sampleMean_apply, mul_div_right_comm]

private lemma centerCols_mulVec_apply (X : Matrix ι κ ℝ) (v : κ → ℝ) (i : ι) :
    (centerCols X *ᵥ v) i = (X *ᵥ v) i - colSampleMean X ⬝ᵥ v := by
  change (∑ j : κ, centerCols X i j * v j) =
    (∑ j : κ, X i j * v j) - ∑ j : κ, colSampleMean X j * v j
  simp_rw [centerCols_apply, sub_mul, Finset.sum_sub_distrib]

private lemma centerCols_mulVec_eq_centerVec (X : Matrix ι κ ℝ) (v : κ → ℝ) :
    centerCols X *ᵥ v = centerVec (X *ᵥ v) := by
  ext i
  rw [centerCols_mulVec_apply, centerVec_apply, sampleMean_mulVec]

/-- **Amrhein et al. (1996) Property 4**: on a finite observation type `ι`, `ι` is nonempty and
`centerCols X` has full column rank if and only if `X` has full column rank and the all-ones vector
does not lie in the column space of `X`. -/
theorem injective_centerCols_iff (X : Matrix ι κ ℝ) :
    (Nonempty ι ∧ Function.Injective (centerCols X).mulVec) ↔
      (Function.Injective X.mulVec ∧ (fun _ : ι ↦ (1 : ℝ)) ∉ Set.range X.mulVec) := by
  constructor
  · rintro ⟨⟨i₀⟩, hinj_c⟩
    refine ⟨fun u v huv ↦ hinj_c ?_, ?_⟩
    · rw [centerCols_mulVec_eq_centerVec, centerCols_mulVec_eq_centerVec, huv]
    · rintro ⟨u, hu⟩
      have hu0 : centerCols X *ᵥ u = centerCols X *ᵥ 0 := by
        rw [centerCols_mulVec_eq_centerVec, hu, centerVec_const, Matrix.mulVec_zero]
      have hzero : u = 0 := hinj_c hu0
      rw [hzero, Matrix.mulVec_zero] at hu
      have h10 : (0 : ℝ) = 1 := congrFun hu i₀
      exact zero_ne_one h10
  · rintro ⟨hX, h1⟩
    refine ⟨nonempty_of_ones_not_mem_range h1, fun u v huv ↦ ?_⟩
    set w : κ → ℝ := u - v
    set c : ℝ := colSampleMean X ⬝ᵥ w
    have hw_c : centerCols X *ᵥ w = 0 := by
      rw [Matrix.mulVec_sub, huv, sub_self]
    have hXw : X *ᵥ w = fun _ ↦ c := by
      ext i
      have hi : (centerCols X *ᵥ w) i = 0 := congrFun hw_c i
      rw [centerCols_mulVec_apply] at hi
      exact sub_eq_zero.mp hi
    have hc0 : c = 0 := by
      by_contra hc_ne
      apply h1
      refine ⟨c⁻¹ • w, ?_⟩
      ext i
      rw [Matrix.mulVec_smul, hXw, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hc_ne]
    rw [hc0] at hXw
    have hw0 : w = 0 := hX (hXw.trans (Matrix.mulVec_zero X).symm)
    exact sub_eq_zero.mp hw0

/-- Full column rank of `centerCols X` under `Function.Injective X.mulVec` and
`(fun _ ↦ 1) ∉ Set.range X.mulVec`. -/
theorem injective_centerCols {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec)
    (h1 : (fun _ : ι ↦ (1 : ℝ)) ∉ Set.range X.mulVec) :
    Function.Injective (centerCols X).mulVec :=
  ((injective_centerCols_iff X).mpr ⟨hX, h1⟩).2

/-- Strict sample-size bound $|\kappa| < |\iota|$ whenever `X` has full column rank and the
all-ones vector does not lie in `Set.range X.mulVec`. -/
theorem card_lt_of_injective_of_ones_not_mem_range {X : Matrix ι κ ℝ}
    (hX : Function.Injective X.mulVec) (h1 : (fun _ : ι ↦ (1 : ℝ)) ∉ Set.range X.mulVec) :
    Fintype.card κ < Fintype.card ι := by
  have hinj : Function.Injective (Matrix.mulVecLin (augmentOnes X)) :=
    injective_augmentOnes hX h1
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_option] at hle
  omega

/-- Sample-size bound $|\kappa| \le |\iota|$ whenever `X` has full column rank and the all-ones
vector does not lie in `Set.range X.mulVec`. -/
theorem card_le_of_injective_of_ones_not_mem_range {X : Matrix ι κ ℝ}
    (hX : Function.Injective X.mulVec) (h1 : (fun _ : ι ↦ (1 : ℝ)) ∉ Set.range X.mulVec) :
    Fintype.card κ ≤ Fintype.card ι :=
  (card_lt_of_injective_of_ones_not_mem_range hX h1).le

/-- Positive definiteness of `(centerCols X)ᵀ * centerCols X` when `X` has full column rank and
`(fun _ ↦ 1) ∉ Set.range X.mulVec`. -/
theorem posDef_transpose_mul_centerCols {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec)
    (h1 : (fun _ : ι ↦ (1 : ℝ)) ∉ Set.range X.mulVec) :
    ((centerCols X)ᵀ * centerCols X).PosDef :=
  (posDef_gramMatrix_iff_injective (centerCols X)).mpr (injective_centerCols hX h1)

/-- Positive definiteness of `sampleCovMatrix X` when `X` has full column rank and
`(fun _ ↦ 1) ∉ Set.range X.mulVec`. -/
theorem posDef_sampleCovMatrix {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec)
    (h1 : (fun _ : ι ↦ (1 : ℝ)) ∉ Set.range X.mulVec) :
    (sampleCovMatrix X).PosDef := by
  have : Nonempty ι := nonempty_of_ones_not_mem_range h1
  rw [sampleCovMatrix_def]
  exact (posDef_transpose_mul_centerCols hX h1).smul
    (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))

/-- Determinant invertibility `IsUnit (sampleCovMatrix X).det` when `X` has full column rank and
`(fun _ ↦ 1) ∉ Set.range X.mulVec`. -/
theorem isUnit_det_sampleCovMatrix [DecidableEq κ] {X : Matrix ι κ ℝ}
    (hX : Function.Injective X.mulVec) (h1 : (fun _ : ι ↦ (1 : ℝ)) ∉ Set.range X.mulVec) :
    IsUnit (sampleCovMatrix X).det :=
  (Matrix.isUnit_iff_isUnit_det (sampleCovMatrix X)).mp (posDef_sampleCovMatrix hX h1).isUnit

/-- Centering `linearPred X a b` eliminates the intercept `b` and gives `centerCols X *ᵥ a`. -/
theorem centerVec_linearPred (X : Matrix ι κ ℝ) (a : κ → ℝ) (b : ℝ) :
    centerVec (linearPred X a b) = centerCols X *ᵥ a := by
  rw [linearPred_def, centerVec_add_const, centerCols_mulVec_eq_centerVec]

/-- The sample mean of the centered prediction vector `centerVec (linearPred X a b)` is zero. -/
theorem sampleMean_centerVec_linearPred (X : Matrix ι κ ℝ) (a : κ → ℝ) (b : ℝ) :
    sampleMean (centerVec (linearPred X a b)) = 0 :=
  sampleMean_centerVec _

/-- Sample mean of `linearPred X a b` on a nonempty sample:
$\mu(X a + b \mathbf{1}) = \bar{X}^{\mathsf{T}} a + b$. -/
theorem sampleMean_linearPred [Nonempty ι] (X : Matrix ι κ ℝ) (a : κ → ℝ) (b : ℝ) :
    sampleMean (linearPred X a b) = colSampleMean X ⬝ᵥ a + b := by
  rw [linearPred_def, sampleMean_add_const, sampleMean_mulVec]

/-- Sample variance of `linearPred X a b` as the quadratic form $a^{\mathsf{T}} S a$. -/
theorem sampleVariance_linearPred (X : Matrix ι κ ℝ) (a : κ → ℝ) (b : ℝ) :
    sampleVariance (linearPred X a b) = a ⬝ᵥ (sampleCovMatrix X *ᵥ a) := by
  rw [sampleVariance_def, sampleCentralMoment_eq_sum_centerVec, centerVec_linearPred,
    ← dotProduct_gramMatrix_mulVec, sampleCovMatrix_eq_smul_gramMatrix, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul, div_eq_inv_mul]

/-- Sample standard deviation of `linearPred X a b`: $\sigma(X a + b \mathbf{1}) =
\sqrt{a^{\mathsf{T}} S a}$. -/
theorem sampleStdDev_linearPred (X : Matrix ι κ ℝ) (a : κ → ℝ) (b : ℝ) :
    sampleStdDev (linearPred X a b) = √(a ⬝ᵥ (sampleCovMatrix X *ᵥ a)) := by
  rw [sampleStdDev_def, sampleVariance_linearPred]

/-- Under full column rank of `X` and `(fun _ ↦ 1) ∉ Set.range X.mulVec`, the sample variance of
`linearPred X a b` is strictly positive if and only if `a ≠ 0`. -/
theorem sampleVariance_linearPred_pos_iff {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec)
    (h1 : (fun _ : ι ↦ (1 : ℝ)) ∉ Set.range X.mulVec) (a : κ → ℝ) (b : ℝ) :
    0 < sampleVariance (linearPred X a b) ↔ a ≠ 0 := by
  rw [sampleVariance_linearPred]
  have hpos := posDef_sampleCovMatrix hX h1
  refine ⟨fun h ha ↦ ?_, fun ha ↦ by simpa using hpos.dotProduct_mulVec_pos ha⟩
  subst ha
  simp at h

/-- Under full column rank of `X` and `(fun _ ↦ 1) ∉ Set.range X.mulVec`, the sample standard
deviation of `linearPred X a b` is strictly positive if and only if `a ≠ 0`. -/
theorem sampleStdDev_linearPred_pos_iff {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec)
    (h1 : (fun _ : ι ↦ (1 : ℝ)) ∉ Set.range X.mulVec) (a : κ → ℝ) (b : ℝ) :
    0 < sampleStdDev (linearPred X a b) ↔ a ≠ 0 := by
  rw [sampleStdDev_pos_iff_sampleVariance_pos, sampleVariance_linearPred_pos_iff hX h1]

/-- Sample covariance between `linearPred X a b` and response `y` equals
`a ⬝ᵥ sampleCrossCovVec X y`. -/
theorem sampleCovariance_linearPred (X : Matrix ι κ ℝ) (a : κ → ℝ) (b : ℝ) (y : ι → ℝ) :
    sampleCovariance (linearPred X a b) y = a ⬝ᵥ sampleCrossCovVec X y := by
  rw [sampleCovariance_eq_sum_centerVec, centerVec_linearPred, div_eq_inv_mul]
  change ((Fintype.card ι : ℝ))⁻¹ * ((centerCols X *ᵥ a) ⬝ᵥ centerVec y) =
    a ⬝ᵥ sampleCrossCovVec X y
  rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, ← smul_eq_mul, ← dotProduct_smul,
    sampleCrossCovVec_def]

/-- Empirical Pearson correlation between `linearPred X a b` and response `y`:
$\rho(X a + b \mathbf{1}, y) = (a^{\mathsf{T}} s) / (\sqrt{a^{\mathsf{T}} S a}\,\sigma(y))$. -/
theorem empiricalCorrelation_linearPred (X : Matrix ι κ ℝ) (a : κ → ℝ) (b : ℝ) (y : ι → ℝ) :
    empiricalCorrelation (linearPred X a b) y =
      (a ⬝ᵥ sampleCrossCovVec X y) /
        (√(a ⬝ᵥ (sampleCovMatrix X *ᵥ a)) * sampleStdDev y) := by
  rw [empiricalCorrelation_def, sampleCovariance_linearPred, sampleStdDev_linearPred]

end RankAndLinearModelStats

/-! ### Single-Predictor Linear Model Sample Statistics -/

section SinglePredictorStats

variable {ι : Type*} [Fintype ι]

/-- Sample mean of a single-predictor affine model `i ↦ a * x i + b` on a nonempty sample. -/
theorem sampleMean_affine_pred [Nonempty ι] (a b : ℝ) (x : ι → ℝ) :
    sampleMean (fun i ↦ a * x i + b) = a * sampleMean x + b := by
  rw [sampleMean_add_const, sampleMean_const_mul]

/-- Sample variance of a single-predictor affine model `i ↦ a * x i + b`. -/
theorem sampleVariance_affine_pred (a b : ℝ) (x : ι → ℝ) :
    sampleVariance (fun i ↦ a * x i + b) = a ^ 2 * sampleVariance x := by
  rw [sampleVariance_add_const, sampleVariance_const_mul]

/-- Sample standard deviation of a single-predictor affine model `i ↦ a * x i + b`:
$\sigma(a x + b \mathbf{1}) = |a| \sigma(x)$. -/
theorem sampleStdDev_affine_pred (a b : ℝ) (x : ι → ℝ) :
    sampleStdDev (fun i ↦ a * x i + b) = |a| * sampleStdDev x := by
  rw [sampleStdDev_add_const, sampleStdDev_const_mul]

/-- Empirical Pearson correlation of `i ↦ a * x i + b` with `y` for nonzero slope `a ≠ 0`:
$\rho(a x + b \mathbf{1}, y) = \mathrm{sign}(a)\,\rho(x, y)$. -/
theorem empiricalCorrelation_affine_pred {a : ℝ} (ha : a ≠ 0) (b : ℝ) (x y : ι → ℝ) :
    empiricalCorrelation (fun i ↦ a * x i + b) y = Real.sign a * empiricalCorrelation x y := by
  rw [empiricalCorrelation_add_const_left]
  rcases lt_or_gt_of_ne ha with ha_neg | ha_pos
  · rw [empiricalCorrelation_const_mul_neg_left ha_neg, Real.sign_of_neg ha_neg, neg_one_mul]
  · rw [empiricalCorrelation_const_mul_pos_left ha_pos, Real.sign_of_pos ha_pos, one_mul]

end SinglePredictorStats

/-! ### Multiple-Predictor OLS with Intercept -/

section MultipleOLSWithIntercept

variable {ι κ : Type*} [Fintype ι]

/-- Nonvanishing cross-covariance `sampleCrossCovVec X y ≠ 0` forces strictly positive response
variance `0 < sampleVariance y`. -/
theorem sampleVariance_pos_of_sampleCrossCovVec_ne_zero {X : Matrix ι κ ℝ} {y : ι → ℝ}
    (hs : sampleCrossCovVec X y ≠ 0) :
    0 < sampleVariance y := by
  refine lt_of_le_of_ne (sampleVariance_nonneg y) fun hy0 ↦ hs ?_
  have hsdy : sampleStdDev y = 0 := by
    rw [sampleStdDev_def, ← hy0, Real.sqrt_zero]
  ext j
  rw [sampleCrossCovVec_apply_eq_sampleCovariance, Pi.zero_apply]
  have hle := abs_sampleCovariance_le (fun i ↦ X i j) y
  rw [hsdy, mul_zero] at hle
  exact abs_nonpos_iff.mp hle

private lemma sum_sq_linearPred_sub_eq [Fintype κ] [Nonempty ι] (X : Matrix ι κ ℝ) (y : ι → ℝ)
    (a : κ → ℝ) (b : ℝ) :
    (∑ i : ι, (linearPred X a b i - y i) ^ 2) =
      (Fintype.card ι : ℝ) * (colSampleMean X ⬝ᵥ a + b - sampleMean y) ^ 2 +
        olsObjective (centerCols X) (centerVec y) a := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hmean : sampleMean (fun i ↦ linearPred X a b i - y i) =
      colSampleMean X ⬝ᵥ a + b - sampleMean y := by
    simp only [sampleMean_apply, Finset.sum_sub_distrib, sub_div]
    rw [← sampleMean_apply, sampleMean_linearPred]
  have hvar : (Fintype.card ι : ℝ) * sampleVariance (fun i ↦ linearPred X a b i - y i) =
      olsObjective (centerCols X) (centerVec y) a := by
    rw [sampleVariance_def, sampleCentralMoment_def, hmean, mul_div_cancel₀ _ hn, olsObjective_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hca : centerVec (linearPred X a b) i = (centerCols X *ᵥ a) i :=
      congrFun (centerVec_linearPred X a b) i
    rw [← hca, centerVec_apply, centerVec_apply, sampleMean_linearPred]
    ring
  rw [sum_sq_eq_card_mul_sampleMean_sq_add_sampleVariance (fun i ↦ linearPred X a b i - y i),
    mul_add, hmean, hvar]

section EstimatorDefsAndProps

variable [Fintype κ] [DecidableEq κ]

/-- Multiple-predictor OLS slope estimator $\hat{a}_{\mathrm{OLS}} = S^{-1} s$ in a linear model
with intercept. -/
noncomputable def olsSlopeVec (X : Matrix ι κ ℝ) (y : ι → ℝ) : κ → ℝ :=
  (sampleCovMatrix X)⁻¹ *ᵥ sampleCrossCovVec X y

lemma olsSlopeVec_def (X : Matrix ι κ ℝ) (y : ι → ℝ) :
    olsSlopeVec X y = (sampleCovMatrix X)⁻¹ *ᵥ sampleCrossCovVec X y := by rfl

@[simp, grind =]
lemma olsSlopeVec_apply (X : Matrix ι κ ℝ) (y : ι → ℝ) (j : κ) :
    olsSlopeVec X y j = ((sampleCovMatrix X)⁻¹ *ᵥ sampleCrossCovVec X y) j := by rfl

/-- Multiple-predictor OLS intercept estimator $\hat{b}_{\mathrm{OLS}} = \bar{y} -
\bar{X}^{\mathsf{T}} \hat{a}_{\mathrm{OLS}}$. -/
noncomputable def olsInterceptVal (X : Matrix ι κ ℝ) (y : ι → ℝ) : ℝ :=
  sampleMean y - colSampleMean X ⬝ᵥ olsSlopeVec X y

lemma olsInterceptVal_def (X : Matrix ι κ ℝ) (y : ι → ℝ) :
    olsInterceptVal X y = sampleMean y - colSampleMean X ⬝ᵥ olsSlopeVec X y := by rfl

/-- In-sample training prediction vector $z_{\mathrm{OLS}} = X \hat{a}_{\mathrm{OLS}} +
\hat{b}_{\mathrm{OLS}} \mathbf{1}$. -/
noncomputable def olsTrainPred (X : Matrix ι κ ℝ) (y : ι → ℝ) : ι → ℝ :=
  linearPred X (olsSlopeVec X y) (olsInterceptVal X y)

lemma olsTrainPred_def (X : Matrix ι κ ℝ) (y : ι → ℝ) :
    olsTrainPred X y = linearPred X (olsSlopeVec X y) (olsInterceptVal X y) := by rfl

@[simp, grind =]
lemma olsTrainPred_apply (X : Matrix ι κ ℝ) (y : ι → ℝ) (i : ι) :
    olsTrainPred X y i = linearPred X (olsSlopeVec X y) (olsInterceptVal X y) i := by rfl

/-- Out-of-sample test prediction vector $z_{\mathrm{OLS,test}} = X_{\mathrm{test}}
\hat{a}_{\mathrm{OLS}} + \hat{b}_{\mathrm{OLS}} \mathbf{1}$ on a test design matrix `Xtest`. -/
noncomputable def olsTestPred {ι' : Type*} (Xtest : Matrix ι' κ ℝ) (X : Matrix ι κ ℝ)
    (y : ι → ℝ) : ι' → ℝ :=
  linearPred Xtest (olsSlopeVec X y) (olsInterceptVal X y)

lemma olsTestPred_def {ι' : Type*} (Xtest : Matrix ι' κ ℝ) (X : Matrix ι κ ℝ) (y : ι → ℝ) :
    olsTestPred Xtest X y = linearPred Xtest (olsSlopeVec X y) (olsInterceptVal X y) := by rfl

@[simp, grind =]
lemma olsTestPred_apply {ι' : Type*} (Xtest : Matrix ι' κ ℝ) (X : Matrix ι κ ℝ) (y : ι → ℝ)
    (i : ι') :
    olsTestPred Xtest X y i = linearPred Xtest (olsSlopeVec X y) (olsInterceptVal X y) i := by rfl

/-- Standard deviation $\sigma_{\mathrm{OLS}} = \sigma(z_{\mathrm{OLS}})$ of the OLS training
predictions. -/
noncomputable def olsStdDev (X : Matrix ι κ ℝ) (y : ι → ℝ) : ℝ :=
  sampleStdDev (olsTrainPred X y)

lemma olsStdDev_def (X : Matrix ι κ ℝ) (y : ι → ℝ) :
    olsStdDev X y = sampleStdDev (olsTrainPred X y) := by rfl

/-- Sample Pearson correlation $\rho_{\mathrm{OLS}} = \rho(z_{\mathrm{OLS}}, y)$ between OLS
training predictions and observations. -/
noncomputable def olsCorr (X : Matrix ι κ ℝ) (y : ι → ℝ) : ℝ :=
  empiricalCorrelation (olsTrainPred X y) y

lemma olsCorr_def (X : Matrix ι κ ℝ) (y : ι → ℝ) :
    olsCorr X y = empiricalCorrelation (olsTrainPred X y) y := by rfl

/-- Zero-extended OLS correlation $\rho_{\mathrm{OLS}_{(0)}}$, equal to `olsCorr X y` when
`sampleCrossCovVec X y ≠ 0` and `0` when `sampleCrossCovVec X y = 0`. -/
noncomputable def olsCorrZero (X : Matrix ι κ ℝ) (y : ι → ℝ) : ℝ :=
  if sampleCrossCovVec X y ≠ 0 then olsCorr X y else 0

lemma olsCorrZero_def (X : Matrix ι κ ℝ) (y : ι → ℝ) :
    olsCorrZero X y = if sampleCrossCovVec X y ≠ 0 then olsCorr X y else 0 := by rfl

/-- Under full column rank of `X` and `(fun _ ↦ 1) ∉ Set.range X.mulVec`, `olsSlopeVec X y`
coincides with `multipleOlsEstimate (centerCols X) (centerVec y)`. -/
theorem olsSlopeVec_eq_multipleOlsEstimate {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec)
    (h1 : (fun _ : ι ↦ (1 : ℝ)) ∉ Set.range X.mulVec) (y : ι → ℝ) :
    olsSlopeVec X y = multipleOlsEstimate (centerCols X) (centerVec y) := by
  have hdet_c : IsUnit (gramMatrix (centerCols X)).det :=
    (isUnit_det_gramMatrix_iff_injective (centerCols X)).mpr (injective_centerCols hX h1)
  have hdet_S : IsUnit (sampleCovMatrix X).det := isUnit_det_sampleCovMatrix hX h1
  have hnorm : sampleCovMatrix X *ᵥ multipleOlsEstimate (centerCols X) (centerVec y) =
      sampleCrossCovVec X y := by
    rw [sampleCovMatrix_eq_smul_gramMatrix, Matrix.smul_mulVec,
      gramMatrix_mulVec_multipleOlsEstimate hdet_c, sampleCrossCovVec_def]
  rw [olsSlopeVec_def, ← hnorm, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet_S,
    Matrix.one_mulVec]

/-- Global empirical MSE optimality and uniqueness: under full column rank of `X` and
`(fun _ ↦ 1) ∉ Set.range X.mulVec`, a parameter pair `θ : (κ → ℝ) × ℝ` minimizes the training
mean squared error over `Set.univ` if and only if `θ = (olsSlopeVec X y, olsInterceptVal X y)`. -/
theorem isMinOn_sum_sq_linearPred_iff_eq_ols {X : Matrix ι κ ℝ}
    (hX : Function.Injective X.mulVec) (h1 : (fun _ : ι ↦ (1 : ℝ)) ∉ Set.range X.mulVec)
    (y : ι → ℝ) (θ : (κ → ℝ) × ℝ) :
    IsMinOn (fun θ' : (κ → ℝ) × ℝ ↦
        (∑ i : ι, (linearPred X θ'.1 θ'.2 i - y i) ^ 2) / (Fintype.card ι : ℝ))
      Set.univ θ ↔
      θ = (olsSlopeVec X y, olsInterceptVal X y) := by
  have : Nonempty ι := nonempty_of_ones_not_mem_range h1
  have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hdet_c : IsUnit (gramMatrix (centerCols X)).det :=
    (isUnit_det_gramMatrix_iff_injective (centerCols X)).mpr (injective_centerCols hX h1)
  have ha₀ : olsSlopeVec X y = multipleOlsEstimate (centerCols X) (centerVec y) :=
    olsSlopeVec_eq_multipleOlsEstimate hX h1 y
  have hb₀_zero : colSampleMean X ⬝ᵥ olsSlopeVec X y + olsInterceptVal X y - sampleMean y = 0 := by
    rw [olsInterceptVal_def]
    ring
  have hsum_ols : (∑ i : ι, (linearPred X (olsSlopeVec X y) (olsInterceptVal X y) i - y i) ^ 2) =
      olsObjective (centerCols X) (centerVec y) (olsSlopeVec X y) := by
    rw [sum_sq_linearPred_sub_eq X y (olsSlopeVec X y) (olsInterceptVal X y), hb₀_zero,
      zero_pow two_ne_zero, mul_zero, zero_add]
  rw [isMinOn_univ_iff]
  constructor
  · intro hmin
    have hle_div := hmin (olsSlopeVec X y, olsInterceptVal X y)
    have hle : (∑ i : ι, (linearPred X θ.1 θ.2 i - y i) ^ 2) ≤
        (∑ i : ι, (linearPred X (olsSlopeVec X y) (olsInterceptVal X y) i - y i) ^ 2) :=
      (div_le_div_iff_of_pos_right hn_pos).mp hle_div
    rw [sum_sq_linearPred_sub_eq X y θ.1 θ.2, hsum_ols] at hle
    have hmean_nn : 0 ≤ (Fintype.card ι : ℝ) *
        (colSampleMean X ⬝ᵥ θ.1 + θ.2 - sampleMean y) ^ 2 :=
      mul_nonneg hn_pos.le (sq_nonneg _)
    have hmin_a : IsMinOn (olsObjective (centerCols X) (centerVec y)) Set.univ θ.1 := by
      rw [isMinOn_univ_iff]
      intro β
      have hβ : olsObjective (centerCols X) (centerVec y) (olsSlopeVec X y) ≤
          olsObjective (centerCols X) (centerVec y) β := by
        rw [ha₀]
        exact olsObjective_multipleOlsEstimate_le hdet_c (centerVec y) β
      linarith
    have hθ1 : θ.1 = olsSlopeVec X y := by
      rw [ha₀]
      exact (isMinOn_olsObjective_iff_eq_multipleOlsEstimate hdet_c (centerVec y) θ.1).mp hmin_a
    have hobj_ge : olsObjective (centerCols X) (centerVec y) (olsSlopeVec X y) ≤
        olsObjective (centerCols X) (centerVec y) θ.1 := by
      rw [hθ1]
    have hsq_le : (Fintype.card ι : ℝ) *
        (colSampleMean X ⬝ᵥ θ.1 + θ.2 - sampleMean y) ^ 2 ≤ 0 := by
      linarith
    have hsq_eq : (colSampleMean X ⬝ᵥ θ.1 + θ.2 - sampleMean y) ^ 2 = 0 := by
      have hmul0 := le_antisymm hsq_le hmean_nn
      exact (mul_eq_zero.mp hmul0).resolve_left hn_pos.ne'
    have hlin0 : colSampleMean X ⬝ᵥ θ.1 + θ.2 - sampleMean y = 0 := sq_eq_zero_iff.mp hsq_eq
    have hθ2 : θ.2 = olsInterceptVal X y := by
      rw [hθ1] at hlin0
      rw [olsInterceptVal_def]
      linarith
    exact Prod.ext hθ1 hθ2
  · rintro rfl θ'
    refine (div_le_div_iff_of_pos_right hn_pos).mpr ?_
    rw [hsum_ols, sum_sq_linearPred_sub_eq X y θ'.1 θ'.2]
    have hmean_nn : 0 ≤ (Fintype.card ι : ℝ) *
        (colSampleMean X ⬝ᵥ θ'.1 + θ'.2 - sampleMean y) ^ 2 :=
      mul_nonneg hn_pos.le (sq_nonneg _)
    have hobj_le : olsObjective (centerCols X) (centerVec y) (olsSlopeVec X y) ≤
        olsObjective (centerCols X) (centerVec y) θ'.1 := by
      rw [ha₀]
      exact olsObjective_multipleOlsEstimate_le hdet_c (centerVec y) θ'.1
    linarith

/-- Mean alignment of OLS training predictions: `sampleMean (olsTrainPred X y) = sampleMean y`. -/
theorem sampleMean_olsTrainPred (X : Matrix ι κ ℝ) (y : ι → ℝ) :
    sampleMean (olsTrainPred X y) = sampleMean y := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  · rw [olsTrainPred_def, sampleMean_linearPred, olsInterceptVal_def]
    ring

/-- Centered OLS training predictions equal `centerCols X *ᵥ olsSlopeVec X y`. -/
theorem centerVec_olsTrainPred (X : Matrix ι κ ℝ) (y : ι → ℝ) :
    centerVec (olsTrainPred X y) = centerCols X *ᵥ olsSlopeVec X y := by
  rw [olsTrainPred_def, centerVec_linearPred]

/-- Quadratic-form expansion of `olsStdDev`:
$\sigma_{\mathrm{OLS}} = \sqrt{\hat{a}_{\mathrm{OLS}}^{\mathsf{T}} S \hat{a}_{\mathrm{OLS}}}$. -/
theorem olsStdDev_eq_sqrt_quadForm (X : Matrix ι κ ℝ) (y : ι → ℝ) :
    olsStdDev X y = √(olsSlopeVec X y ⬝ᵥ (sampleCovMatrix X *ᵥ olsSlopeVec X y)) := by
  rw [olsStdDev_def, olsTrainPred_def, sampleStdDev_linearPred]

/-- Squared OLS prediction standard deviation:
$\sigma_{\mathrm{OLS}}^2 = \hat{a}_{\mathrm{OLS}}^{\mathsf{T}} S \hat{a}_{\mathrm{OLS}}$. -/
theorem olsStdDev_sq (X : Matrix ι κ ℝ) (y : ι → ℝ) :
    olsStdDev X y ^ 2 = olsSlopeVec X y ⬝ᵥ (sampleCovMatrix X *ᵥ olsSlopeVec X y) := by
  rw [olsStdDev_def, sampleStdDev_sq, olsTrainPred_def, sampleVariance_linearPred]

/-- Normal equation $s = S \hat{a}_{\mathrm{OLS}}$ under full column rank of `X` and
`(fun _ ↦ 1) ∉ Set.range X.mulVec`. -/
theorem sampleCrossCovVec_eq_sampleCovMatrix_mulVec_olsSlopeVec {X : Matrix ι κ ℝ}
    (hX : Function.Injective X.mulVec) (h1 : (fun _ : ι ↦ (1 : ℝ)) ∉ Set.range X.mulVec)
    (y : ι → ℝ) :
    sampleCrossCovVec X y = sampleCovMatrix X *ᵥ olsSlopeVec X y := by
  rw [olsSlopeVec_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_det_sampleCovMatrix hX h1), Matrix.one_mulVec]

/-- Projection quadratic-form representation of `olsStdDev` via `centeringMatrix ι`:
$\sigma_{\mathrm{OLS}} = \sqrt{|\iota|^{-1} y^{\mathsf{T}} P X (X^{\mathsf{T}} P X)^{-1}
X^{\mathsf{T}} P y}$. -/
theorem olsStdDev_eq_sqrt_centering_quadForm [DecidableEq ι] {X : Matrix ι κ ℝ}
    (hX : Function.Injective X.mulVec) (h1 : (fun _ : ι ↦ (1 : ℝ)) ∉ Set.range X.mulVec)
    (y : ι → ℝ) :
    olsStdDev X y =
      √((y ⬝ᵥ ((centeringMatrix ι * X * (Xᵀ * centeringMatrix ι * X)⁻¹ *
          Xᵀ * centeringMatrix ι) *ᵥ y)) / (Fintype.card ι : ℝ)) := by
  rw [olsStdDev_eq_sqrt_quadForm, ← sampleCrossCovVec_eq_sampleCovMatrix_mulVec_olsSlopeVec hX h1,
    olsSlopeVec_eq_multipleOlsEstimate hX h1, multipleOlsEstimate_def]
  congr 1
  have hgram : Xᵀ * centeringMatrix ι * X = gramMatrix (centerCols X) := by
    rw [← centeringMatrix_transpose_mul_self ι, ← Matrix.mul_assoc Xᵀ,
      Matrix.mul_assoc (Xᵀ * (centeringMatrix ι)ᵀ) (centeringMatrix ι) X,
      ← Matrix.transpose_mul, centeringMatrix_mul_eq_centerCols, gramMatrix_def]
  have hvec : (centerCols X)ᵀ *ᵥ centerVec y = Xᵀ *ᵥ (centeringMatrix ι *ᵥ y) := by
    rw [← centeringMatrix_mul_eq_centerCols X, ← centeringMatrix_mulVec_eq_centerVec y,
      Matrix.transpose_mul, ← Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec y (centeringMatrix ι)ᵀ (centeringMatrix ι),
      centeringMatrix_transpose_mul_self]
  rw [hgram, hvec, sampleCrossCovVec_eq_transpose_mul_centeringMatrix, dotProduct_smul,
    smul_eq_mul, div_eq_inv_mul]
  congr 1
  set Ginv : Matrix κ κ ℝ := (gramMatrix (centerCols X))⁻¹
  set v : κ → ℝ := Xᵀ *ᵥ (centeringMatrix ι *ᵥ y)
  have hsymm : Ginvᵀ = Ginv := by
    rw [Matrix.transpose_nonsing_inv, gramMatrix_transpose]
  have hyP : y ᵥ* centeringMatrix ι = centeringMatrix ι *ᵥ y := by
    nth_rw 1 [← centeringMatrix_transpose ι]
    exact Matrix.vecMul_transpose (centeringMatrix ι) y
  have hPyX : (centeringMatrix ι *ᵥ y) ᵥ* X = v := by
    nth_rw 1 [← Matrix.transpose_transpose X]
    exact Matrix.vecMul_transpose Xᵀ (centeringMatrix ι *ᵥ y)
  have hvG : v ᵥ* Ginv = Ginv *ᵥ v := by
    nth_rw 1 [← hsymm]
    exact Matrix.vecMul_transpose Ginv v
  have hrhs : (centeringMatrix ι * X * Ginv * Xᵀ * centeringMatrix ι) *ᵥ y =
      centeringMatrix ι *ᵥ (X *ᵥ (Ginv *ᵥ v)) := by
    simp only [v, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  symm
  calc y ⬝ᵥ ((centeringMatrix ι * X * Ginv * Xᵀ * centeringMatrix ι) *ᵥ y)
      = y ⬝ᵥ (centeringMatrix ι *ᵥ (X *ᵥ (Ginv *ᵥ v))) := by rw [hrhs]
    _ = (y ᵥ* centeringMatrix ι) ⬝ᵥ (X *ᵥ (Ginv *ᵥ v)) := Matrix.dotProduct_mulVec _ _ _
    _ = (centeringMatrix ι *ᵥ y) ⬝ᵥ (X *ᵥ (Ginv *ᵥ v)) := by rw [hyP]
    _ = ((centeringMatrix ι *ᵥ y) ᵥ* X) ⬝ᵥ (Ginv *ᵥ v) := Matrix.dotProduct_mulVec _ _ _
    _ = v ⬝ᵥ (Ginv *ᵥ v) := by rw [hPyX]
    _ = (v ᵥ* Ginv) ⬝ᵥ v := Matrix.dotProduct_mulVec _ _ _
    _ = (Ginv *ᵥ v) ⬝ᵥ v := by rw [hvG]

/-- Under full column rank of `X` and `(fun _ ↦ 1) ∉ Set.range X.mulVec`, the OLS slope vector
vanishes if and only if `sampleCrossCovVec X y = 0`. -/
theorem olsSlopeVec_eq_zero_iff {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec)
    (h1 : (fun _ : ι ↦ (1 : ℝ)) ∉ Set.range X.mulVec) (y : ι → ℝ) :
    olsSlopeVec X y = 0 ↔ sampleCrossCovVec X y = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [olsSlopeVec_def, h, Matrix.mulVec_zero]⟩
  rw [sampleCrossCovVec_eq_sampleCovMatrix_mulVec_olsSlopeVec hX h1, h, Matrix.mulVec_zero]

/-- Under full column rank of `X` and `(fun _ ↦ 1) ∉ Set.range X.mulVec`, `0 < olsStdDev X y`
holds if and only if `sampleCrossCovVec X y ≠ 0`. -/
theorem olsStdDev_pos_iff {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec)
    (h1 : (fun _ : ι ↦ (1 : ℝ)) ∉ Set.range X.mulVec) (y : ι → ℝ) :
    0 < olsStdDev X y ↔ sampleCrossCovVec X y ≠ 0 := by
  rw [olsStdDev_def, olsTrainPred_def, sampleStdDev_linearPred_pos_iff hX h1, not_iff_not]
  exact olsSlopeVec_eq_zero_iff hX h1 y

/-- Under full column rank of `X` and `(fun _ ↦ 1) ∉ Set.range X.mulVec`, `olsStdDev X y = 0`
holds if and only if `sampleCrossCovVec X y = 0`. -/
theorem olsStdDev_eq_zero_iff {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec)
    (h1 : (fun _ : ι ↦ (1 : ℝ)) ∉ Set.range X.mulVec) (y : ι → ℝ) :
    olsStdDev X y = 0 ↔ sampleCrossCovVec X y = 0 := by
  have hnn : 0 ≤ olsStdDev X y := by
    rw [olsStdDev_def]
    exact sampleStdDev_nonneg _
  rw [← not_iff_not, ← ne_eq, ← ne_eq, ← olsStdDev_pos_iff hX h1]
  exact ⟨fun h ↦ lt_of_le_of_ne hnn (Ne.symm h), ne_of_gt⟩

/-- When `sampleCrossCovVec X y = 0`, the OLS training predictions collapse to the constant sample
mean `fun _ ↦ sampleMean y`. -/
theorem olsTrainPred_of_sampleCrossCovVec_eq_zero {X : Matrix ι κ ℝ} {y : ι → ℝ}
    (hs : sampleCrossCovVec X y = 0) :
    olsTrainPred X y = fun _ ↦ sampleMean y := by
  have ha0 : olsSlopeVec X y = 0 := by rw [olsSlopeVec_def, hs, Matrix.mulVec_zero]
  ext i
  rw [olsTrainPred_apply, linearPred_apply, olsInterceptVal_def, ha0, Matrix.mulVec_zero,
    dotProduct_zero, Pi.zero_apply, sub_zero, zero_add]

/-- When `sampleCrossCovVec X y ≠ 0` under full column rank of `X` and
`(fun _ ↦ 1) ∉ Set.range X.mulVec`, the OLS correlation equals the standard-deviation ratio
$\rho_{\mathrm{OLS}} = \sigma_{\mathrm{OLS}} / \sigma(y)$. -/
theorem olsCorr_eq_div {X : Matrix ι κ ℝ} {y : ι → ℝ} (hX : Function.Injective X.mulVec)
    (h1 : (fun _ : ι ↦ (1 : ℝ)) ∉ Set.range X.mulVec) (hs : sampleCrossCovVec X y ≠ 0) :
    olsCorr X y = olsStdDev X y / sampleStdDev y := by
  have hσ : 0 < olsStdDev X y := (olsStdDev_pos_iff hX h1 y).mpr hs
  rw [olsCorr_def, olsTrainPred_def, empiricalCorrelation_linearPred,
    sampleCrossCovVec_eq_sampleCovMatrix_mulVec_olsSlopeVec hX h1, ← olsStdDev_sq,
    Real.sqrt_sq hσ.le, sq, mul_div_mul_left _ _ hσ.ne']

/-- Strict positivity $0 < \rho_{\mathrm{OLS}}$ whenever `sampleCrossCovVec X y ≠ 0` under full
column rank of `X` and `(fun _ ↦ 1) ∉ Set.range X.mulVec`. -/
theorem olsCorr_pos {X : Matrix ι κ ℝ} {y : ι → ℝ} (hX : Function.Injective X.mulVec)
    (h1 : (fun _ : ι ↦ (1 : ℝ)) ∉ Set.range X.mulVec) (hs : sampleCrossCovVec X y ≠ 0) :
    0 < olsCorr X y := by
  rw [olsCorr_eq_div hX h1 hs]
  exact div_pos ((olsStdDev_pos_iff hX h1 y).mpr hs)
    ((sampleStdDev_pos_iff_sampleVariance_pos y).mpr
      (sampleVariance_pos_of_sampleCrossCovVec_ne_zero hs))

/-- Upper bound $\rho_{\mathrm{OLS}} \le 1$. -/
theorem olsCorr_le_one (X : Matrix ι κ ℝ) (y : ι → ℝ) :
    olsCorr X y ≤ 1 := by
  rw [olsCorr_def]
  exact (abs_le.mp (abs_empiricalCorrelation_le_one _ _)).2

/-- Unified correlation-ratio identity $\rho_{\mathrm{OLS}_{(0)}} = \sigma_{\mathrm{OLS}} /
\sigma(y)$ under full column rank of `X` and `(fun _ ↦ 1) ∉ Set.range X.mulVec`. -/
theorem olsCorrZero_eq_div {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec)
    (h1 : (fun _ : ι ↦ (1 : ℝ)) ∉ Set.range X.mulVec) (y : ι → ℝ) :
    olsCorrZero X y = olsStdDev X y / sampleStdDev y := by
  rw [olsCorrZero_def]
  by_cases hs : sampleCrossCovVec X y ≠ 0
  · rw [ite_eq_left hs, olsCorr_eq_div hX h1 hs]
  · push Not at hs
    rw [ite_eq_right (not_not.mpr hs), (olsStdDev_eq_zero_iff hX h1 y).mpr hs, zero_div]

/-- Product form $\sigma_{\mathrm{OLS}} = \rho_{\mathrm{OLS}_{(0)}} \sigma(y)$ under full column
rank of `X` and `(fun _ ↦ 1) ∉ Set.range X.mulVec`. -/
theorem olsStdDev_eq_olsCorrZero_mul_sampleStdDev {X : Matrix ι κ ℝ}
    (hX : Function.Injective X.mulVec) (h1 : (fun _ : ι ↦ (1 : ℝ)) ∉ Set.range X.mulVec)
    (y : ι → ℝ) :
    olsStdDev X y = olsCorrZero X y * sampleStdDev y := by
  by_cases hs : sampleCrossCovVec X y ≠ 0
  · have hy : 0 < sampleStdDev y :=
      (sampleStdDev_pos_iff_sampleVariance_pos y).mpr
        (sampleVariance_pos_of_sampleCrossCovVec_ne_zero hs)
    rw [olsCorrZero_eq_div hX h1, div_mul_cancel₀ _ hy.ne']
  · push Not at hs
    rw [olsCorrZero_def, ite_eq_right (not_not.mpr hs), zero_mul,
      (olsStdDev_eq_zero_iff hX h1 y).mpr hs]

/-- Nonnegativity $0 \le \rho_{\mathrm{OLS}_{(0)}}$ under full column rank of `X` and
`(fun _ ↦ 1) ∉ Set.range X.mulVec`. -/
theorem olsCorrZero_nonneg {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec)
    (h1 : (fun _ : ι ↦ (1 : ℝ)) ∉ Set.range X.mulVec) (y : ι → ℝ) :
    0 ≤ olsCorrZero X y := by
  rw [olsCorrZero_def]
  split_ifs with hs
  · exact (olsCorr_pos hX h1 hs).le
  · exact le_rfl

/-- Upper bound $\rho_{\mathrm{OLS}_{(0)}} \le 1$. -/
theorem olsCorrZero_le_one (X : Matrix ι κ ℝ) (y : ι → ℝ) :
    olsCorrZero X y ≤ 1 := by
  rw [olsCorrZero_def]
  split_ifs with hs
  · exact olsCorr_le_one X y
  · exact zero_le_one

/-- OLS predictive variance reduction $\sigma_{\mathrm{OLS}} \le \sigma(y)$ under full column rank
of `X` and `(fun _ ↦ 1) ∉ Set.range X.mulVec`. -/
theorem olsStdDev_le_sampleStdDev {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec)
    (h1 : (fun _ : ι ↦ (1 : ℝ)) ∉ Set.range X.mulVec) (y : ι → ℝ) :
    olsStdDev X y ≤ sampleStdDev y := by
  rw [olsStdDev_eq_olsCorrZero_mul_sampleStdDev hX h1]
  exact mul_le_of_le_one_left (sampleStdDev_nonneg y) (olsCorrZero_le_one X y)

end EstimatorDefsAndProps

end MultipleOLSWithIntercept

/-! ### Single-Predictor OLS Identities and `Fin 1` Design-Matrix Bridge -/

section SinglePredictorOLSBridge

variable {ι : Type*} [Fintype ι]

private lemma sign_mul_self (r : ℝ) : Real.sign r * r = |r| := by
  obtain hn | rfl | hp := lt_trichotomy r 0
  · rw [Real.sign_of_neg hn, abs_of_neg hn, neg_one_mul]
  · simp
  · rw [Real.sign_of_pos hp, abs_of_pos hp, one_mul]

/-- Single-predictor OLS slope in correlation--scale form:
$\hat{a}_{\mathrm{OLS}} = \rho(x, y) \frac{\sigma(y)}{\sigma(x)}$ whenever `0 < sampleVariance x`.
-/
theorem olsSlope_eq_corr_mul_div {x : ι → ℝ} (hx : 0 < sampleVariance x) (y : ι → ℝ) :
    olsSlope x y = empiricalCorrelation x y * (sampleStdDev y / sampleStdDev x) := by
  have hsdx : 0 < sampleStdDev x := (sampleStdDev_pos_iff_sampleVariance_pos x).mpr hx
  rw [olsSlope_def, empiricalCorrelation_def]
  rcases eq_or_lt_of_le (sampleStdDev_nonneg y) with hy0 | hsdy
  · have hcov : sampleCovariance x y = 0 := by
      have hle := abs_sampleCovariance_le x y
      rw [← hy0, mul_zero] at hle
      exact abs_nonpos_iff.mp hle
    rw [hcov, ← hy0, zero_div, zero_div, zero_mul]
  · have hvarx : sampleVariance x = sampleStdDev x ^ 2 := (sampleStdDev_sq x).symm
    rw [hvarx]
    have hx_ne : sampleStdDev x ≠ 0 := hsdx.ne'
    have hy_ne : sampleStdDev y ≠ 0 := hsdy.ne'
    field_simp

/-- Mean alignment of single-predictor OLS fitted values:
`sampleMean (olsFitted x y) = sampleMean y`. -/
theorem sampleMean_olsFitted (x y : ι → ℝ) :
    sampleMean (olsFitted x y) = sampleMean y := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  · have heq : olsFitted x y = fun i ↦ olsSlope x y * x i + olsIntercept x y := by
      ext i
      rw [olsFitted_apply, olsPredict_apply, add_comm]
    rw [heq, sampleMean_affine_pred, olsIntercept_def]
    ring

/-- Sample standard deviation of single-predictor OLS fitted values:
$\sigma(z_{\mathrm{OLS}}) = |\rho(x, y)|\,\sigma(y)$ whenever `0 < sampleVariance x`. -/
theorem sampleStdDev_olsFitted {x : ι → ℝ} (hx : 0 < sampleVariance x) (y : ι → ℝ) :
    sampleStdDev (olsFitted x y) = |empiricalCorrelation x y| * sampleStdDev y := by
  have hsdx : 0 < sampleStdDev x := (sampleStdDev_pos_iff_sampleVariance_pos x).mpr hx
  have heq : olsFitted x y = fun i ↦ olsSlope x y * x i + olsIntercept x y := by
    ext i
    rw [olsFitted_apply, olsPredict_apply, add_comm]
  rw [heq, sampleStdDev_affine_pred, olsSlope_eq_corr_mul_div hx, abs_mul,
    abs_div, abs_of_nonneg (sampleStdDev_nonneg y), abs_of_pos hsdx, mul_assoc,
    div_mul_cancel₀ _ hsdx.ne']

/-- Empirical correlation between single-predictor OLS fitted values and observations:
$\rho(z_{\mathrm{OLS}}, y) = |\rho(x, y)|$ whenever `0 < sampleVariance x` and
`empiricalCorrelation x y ≠ 0`. -/
theorem empiricalCorrelation_olsFitted {x y : ι → ℝ} (hx : 0 < sampleVariance x)
    (hρ : empiricalCorrelation x y ≠ 0) :
    empiricalCorrelation (olsFitted x y) y = |empiricalCorrelation x y| := by
  have hsdx : 0 < sampleStdDev x := (sampleStdDev_pos_iff_sampleVariance_pos x).mpr hx
  have hsdy : 0 < sampleStdDev y := by
    refine lt_of_le_of_ne (sampleStdDev_nonneg y) fun hy0 ↦ hρ ?_
    rw [empiricalCorrelation_def, ← hy0, mul_zero, div_zero]
  have hratio : 0 < sampleStdDev y / sampleStdDev x := div_pos hsdy hsdx
  have hslope_eq := olsSlope_eq_corr_mul_div hx y
  have hslope_ne : olsSlope x y ≠ 0 := by
    rw [hslope_eq]
    exact mul_ne_zero hρ hratio.ne'
  have hsign : Real.sign (olsSlope x y) = Real.sign (empiricalCorrelation x y) := by
    rw [hslope_eq]
    rcases lt_or_gt_of_ne hρ with hneg | hpos
    · rw [Real.sign_of_neg (mul_neg_of_neg_of_pos hneg hratio), Real.sign_of_neg hneg]
    · rw [Real.sign_of_pos (mul_pos hpos hratio), Real.sign_of_pos hpos]
  have heq : olsFitted x y = fun i ↦ olsSlope x y * x i + olsIntercept x y := by
    ext i
    rw [olsFitted_apply, olsPredict_apply, add_comm]
  rw [heq, empiricalCorrelation_affine_pred hslope_ne, hsign, sign_mul_self]

/-- For a single-column design matrix `Matrix.of fun i (_ : Fin 1) ↦ x i`, full column rank plus
exclusion of the all-ones vector is equivalent to `0 < sampleVariance x`. -/
theorem injective_fin_one_and_ones_not_mem_range_iff (x : ι → ℝ) :
    (Function.Injective (Matrix.of fun i (_ : Fin 1) ↦ x i).mulVec ∧
      (fun _ : ι ↦ (1 : ℝ)) ∉ Set.range (Matrix.of fun i (_ : Fin 1) ↦ x i).mulVec) ↔
      0 < sampleVariance x := by
  rw [← injective_centerCols_iff]
  set X : Matrix ι (Fin 1) ℝ := Matrix.of fun i _ ↦ x i
  constructor
  · rintro ⟨hι, hinj⟩
    rw [sampleVariance_pos_iff, ← centeredL2Norm_ne_zero_iff_exists_ne]
    intro hnorm0
    have hconst := (centeredL2Norm_eq_zero_iff_const x).mp hnorm0
    have hc0 : centerVec x = 0 := by
      ext i
      rcases hι with ⟨i₀⟩
      have hx_eq : x = fun _ ↦ x i₀ := funext fun k ↦ hconst k i₀
      rw [hx_eq, centerVec_const, Pi.zero_apply]
    have hmul : centerCols X *ᵥ (1 : Fin 1 → ℝ) = centerCols X *ᵥ 0 := by
      ext i
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.mulVec_zero, Pi.zero_apply,
        Pi.one_apply, mul_one, centerCols_apply, colSampleMean_apply]
      exact congrFun hc0 i
    have h10 : (1 : Fin 1 → ℝ) = 0 := hinj hmul
    exact one_ne_zero (congrFun h10 0)
  · intro hx
    refine ⟨nonempty_of_sampleVariance_pos hx, fun u v huv ↦ ?_⟩
    obtain ⟨i₁, i₂, hne⟩ := (sampleVariance_pos_iff x).mp hx
    have hdiff : (x i₁ - x i₂) * (u 0 - v 0) = 0 := by
      have h1 := congrFun huv i₁
      have h2 := congrFun huv i₂
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, centerCols_apply, X,
        Matrix.of_apply] at h1 h2
      linarith
    have hu0 : u 0 = v 0 := by
      rcases mul_eq_zero.mp hdiff with hx0 | huv0
      · exact absurd (sub_eq_zero.mp hx0) hne
      · exact sub_eq_zero.mp huv0
    ext j
    fin_cases j
    exact hu0

/-- Coordinate `0` of `olsSlopeVec` on a `Fin 1` design matrix equals `olsSlope x y`. -/
theorem olsSlopeVec_fin_one (x y : ι → ℝ) :
    olsSlopeVec (Matrix.of fun i (_ : Fin 1) ↦ x i) y 0 = olsSlope x y := by
  set X : Matrix ι (Fin 1) ℝ := Matrix.of fun i _ ↦ x i
  have hS : sampleCovMatrix X 0 0 = sampleVariance x := by
    rw [sampleCovMatrix_apply_eq_sampleCovariance]
    exact sampleCovariance_self x
  have hs : sampleCrossCovVec X y 0 = sampleCovariance x y :=
    sampleCrossCovVec_apply_eq_sampleCovariance X y 0
  have hinv : (sampleCovMatrix X)⁻¹ 0 0 = (sampleVariance x)⁻¹ := by
    rw [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_fin_one, Matrix.det_fin_one, hS,
      Ring.inverse_eq_inv', Matrix.one_apply_eq, smul_eq_mul, mul_one]
  rw [olsSlopeVec_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one, hinv, hs, olsSlope_def,
    div_eq_inv_mul]

/-- `olsInterceptVal` on a `Fin 1` design matrix equals `olsIntercept x y`. -/
theorem olsInterceptVal_fin_one (x y : ι → ℝ) :
    olsInterceptVal (Matrix.of fun i (_ : Fin 1) ↦ x i) y = olsIntercept x y := by
  rw [olsInterceptVal_def, dotProduct, Fin.sum_univ_one, colSampleMean_apply, olsSlopeVec_fin_one,
    olsIntercept_def]
  simp only [Matrix.of_apply]
  ring

/-- `olsTrainPred` on a `Fin 1` design matrix coincides with `olsFitted x y`. -/
theorem olsTrainPred_fin_one (x y : ι → ℝ) :
    olsTrainPred (Matrix.of fun i (_ : Fin 1) ↦ x i) y = olsFitted x y := by
  ext i
  rw [olsTrainPred_apply, linearPred_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
    Matrix.of_apply, olsSlopeVec_fin_one, olsInterceptVal_fin_one, olsFitted_apply,
    olsPredict_apply]
  ring

/-- `olsTestPred` on `Fin 1` training and test design matrices coincides with `olsPredict x y`. -/
theorem olsTestPred_fin_one {ι' : Type*} (xtest : ι' → ℝ) (x y : ι → ℝ) :
    olsTestPred (Matrix.of fun i (_ : Fin 1) ↦ xtest i)
      (Matrix.of fun i (_ : Fin 1) ↦ x i) y = fun i ↦ olsPredict x y (xtest i) := by
  ext i
  rw [olsTestPred_apply, linearPred_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
    Matrix.of_apply, olsSlopeVec_fin_one, olsInterceptVal_fin_one, olsPredict_apply]
  ring

/-- `olsStdDev` on a `Fin 1` design matrix equals `|empiricalCorrelation x y| * sampleStdDev y`
whenever `0 < sampleVariance x`. -/
theorem olsStdDev_fin_one {x : ι → ℝ} (hx : 0 < sampleVariance x) (y : ι → ℝ) :
    olsStdDev (Matrix.of fun i (_ : Fin 1) ↦ x i) y =
      |empiricalCorrelation x y| * sampleStdDev y := by
  rw [olsStdDev_def, olsTrainPred_fin_one, sampleStdDev_olsFitted hx]

/-- `olsCorrZero` on a `Fin 1` design matrix equals `|empiricalCorrelation x y|` whenever
`0 < sampleVariance x`. -/
theorem olsCorrZero_fin_one {x : ι → ℝ} (hx : 0 < sampleVariance x) (y : ι → ℝ) :
    olsCorrZero (Matrix.of fun i (_ : Fin 1) ↦ x i) y = |empiricalCorrelation x y| := by
  set X : Matrix ι (Fin 1) ℝ := Matrix.of fun i _ ↦ x i
  have hsdx : 0 < sampleStdDev x := (sampleStdDev_pos_iff_sampleVariance_pos x).mpr hx
  have hs_iff : sampleCrossCovVec X y ≠ 0 ↔ sampleCovariance x y ≠ 0 := by
    rw [not_iff_not]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h0 := congrFun h 0
      rwa [sampleCrossCovVec_apply_eq_sampleCovariance] at h0
    · ext j
      fin_cases j
      rwa [sampleCrossCovVec_apply_eq_sampleCovariance]
  rw [olsCorrZero_def]
  by_cases hcov : sampleCovariance x y ≠ 0
  · have hs : sampleCrossCovVec X y ≠ 0 := hs_iff.mpr hcov
    have hsdy : 0 < sampleStdDev y :=
      (sampleStdDev_pos_iff_sampleVariance_pos y).mpr
        (sampleVariance_pos_of_sampleCrossCovVec_ne_zero hs)
    have hρ : empiricalCorrelation x y ≠ 0 := by
      rw [empiricalCorrelation_def]
      exact div_ne_zero hcov (mul_pos hsdx hsdy).ne'
    rw [ite_eq_left hs, olsCorr_def, olsTrainPred_fin_one, empiricalCorrelation_olsFitted hx hρ]
  · push Not at hcov
    have hs : ¬ sampleCrossCovVec X y ≠ 0 := fun h ↦ (hs_iff.mp h) hcov
    rw [ite_eq_right hs, empiricalCorrelation_def, hcov, zero_div, abs_zero]

end SinglePredictorOLSBridge

/-! ### Concrete Non-Vacuity Witness on a Two-Predictor Model -/

section NonVacuityWitness

/-- Concrete `Fin 4 × Fin 2` witness demonstrating joint inhabitation of full column rank and
exclusion of the all-ones vector, strict OLS variance reduction `olsStdDev X y < sampleStdDev y`
with `0 < olsCorrZero X y` for correlated response `y`, and constant-mean collapse
`olsTrainPred X y₀ = fun _ ↦ sampleMean y₀` when `sampleCrossCovVec X y₀ = 0`. -/
theorem ols_fin_four_two_witness :
    let x₁ : Fin 4 → ℝ := ![0, 1, 0, 1]
    let x₂ : Fin 4 → ℝ := ![0, 0, 1, 1]
    let X : Matrix (Fin 4) (Fin 2) ℝ := designMatrixTwo x₁ x₂
    let y : Fin 4 → ℝ := ![0, 2, 2, 0]
    let y₁ : Fin 4 → ℝ := ![0, 1, 1, 4]
    Function.Injective X.mulVec ∧
      (fun _ : Fin 4 ↦ (1 : ℝ)) ∉ Set.range X.mulVec ∧
      sampleCrossCovVec X y = 0 ∧
      olsCorrZero X y = 0 ∧
      olsTrainPred X y = (fun _ ↦ sampleMean y) ∧
      sampleCrossCovVec X y₁ ≠ 0 ∧
      0 < olsCorrZero X y₁ ∧
      olsStdDev X y₁ < sampleStdDev y₁ := by
  intro x₁ x₂ X y y₁
  have hX : Function.Injective X.mulVec := by
    intro u v huv
    have h0 := congrFun huv 1
    have h1 := congrFun huv 2
    simp only [X, designMatrixTwo_mulVec, x₁, x₂] at h0 h1
    norm_num at h0 h1
    ext j
    fin_cases j
    · exact h0
    · exact h1
  have h1 : (fun _ : Fin 4 ↦ (1 : ℝ)) ∉ Set.range X.mulVec := by
    rintro ⟨u, hu⟩
    have h0 := congrFun hu 0
    simp [X, designMatrixTwo_mulVec, x₁, x₂] at h0
  have hym : sampleMean y = 1 := by
    rw [sampleMean_apply, Fin.sum_univ_four, Fintype.card_fin]
    norm_num [y]
  have hx₁m : sampleMean x₁ = 1 / 2 := by
    rw [sampleMean_apply, Fin.sum_univ_four, Fintype.card_fin]
    norm_num [x₁]
  have hx₂m : sampleMean x₂ = 1 / 2 := by
    rw [sampleMean_apply, Fin.sum_univ_four, Fintype.card_fin]
    norm_num [x₂]
  have hs0 : sampleCrossCovVec X y = 0 := by
    ext j
    fin_cases j
    · change sampleCrossCovVec X y 0 = 0
      rw [sampleCrossCovVec_apply_eq_sampleCovariance]
      change sampleCovariance x₁ y = 0
      rw [sampleCovariance_def, hx₁m, hym, Fin.sum_univ_four, Fintype.card_fin]
      norm_num [x₁, y]
    · change sampleCrossCovVec X y 1 = 0
      rw [sampleCrossCovVec_apply_eq_sampleCovariance]
      change sampleCovariance x₂ y = 0
      rw [sampleCovariance_def, hx₂m, hym, Fin.sum_univ_four, Fintype.card_fin]
      norm_num [x₂, y]
  have hy₁m : sampleMean y₁ = 3 / 2 := by
    rw [sampleMean_apply, Fin.sum_univ_four, Fintype.card_fin]
    norm_num [y₁]
  have hs1 : sampleCrossCovVec X y₁ ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    rw [sampleCrossCovVec_apply_eq_sampleCovariance] at h0
    change sampleCovariance x₁ y₁ = 0 at h0
    rw [sampleCovariance_def, hx₁m, hy₁m, Fin.sum_univ_four, Fintype.card_fin] at h0
    norm_num [x₁, y₁] at h0
  have hcorr_pos : 0 < olsCorrZero X y₁ := by
    rw [olsCorrZero_def, ite_eq_left hs1]
    exact olsCorr_pos hX h1 hs1
  have hstrict : olsStdDev X y₁ < sampleStdDev y₁ := by
    by_contra hge
    have heq_sd : olsStdDev X y₁ = sampleStdDev y₁ :=
      le_antisymm (olsStdDev_le_sampleStdDev hX h1 y₁) (not_lt.mp hge)
    have hdet_c : IsUnit (gramMatrix (centerCols X)).det :=
      (isUnit_det_gramMatrix_iff_injective (centerCols X)).mpr (injective_centerCols hX h1)
    have hpyth := sum_sq_eq_sum_sq_fitted_add_olsObjective hdet_c (centerVec y₁)
    rw [← olsSlopeVec_eq_multipleOlsEstimate hX h1 y₁, ← centerVec_olsTrainPred] at hpyth
    have hsum_y₁ : (∑ i : Fin 4, centerVec y₁ i ^ 2) = 4 * sampleStdDev y₁ ^ 2 := by
      rw [sampleStdDev_sq, sampleVariance_def, sampleCentralMoment_eq_sum_centerVec,
        Fintype.card_fin]
      ring
    have hsum_fit : (∑ i : Fin 4, centerVec (olsTrainPred X y₁) i ^ 2) =
        4 * olsStdDev X y₁ ^ 2 := by
      rw [olsStdDev_def, sampleStdDev_sq, sampleVariance_def,
        sampleCentralMoment_eq_sum_centerVec, Fintype.card_fin]
      ring
    rw [hsum_y₁, hsum_fit, heq_sd] at hpyth
    have hobj0 : olsObjective (centerCols X) (centerVec y₁) (olsSlopeVec X y₁) = 0 := by linarith
    rw [olsObjective_def, ← centerVec_olsTrainPred] at hobj0
    have hfit_eq : ∀ i : Fin 4, centerVec y₁ i = (centerCols X *ᵥ olsSlopeVec X y₁) i := fun i ↦ by
      have hi := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg _).mp hobj0 i
        (Finset.mem_univ i)
      rw [centerVec_olsTrainPred] at hi
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hi)
    have hf0 := hfit_eq 0
    have hf1 := hfit_eq 1
    have hf2 := hfit_eq 2
    have hf3 := hfit_eq 3
    simp only [centerVec_apply, hy₁m, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      centerCols_apply, colSampleMean_apply, X, designMatrixTwo_apply_zero,
      designMatrixTwo_apply_one, hx₁m, hx₂m, x₁, x₂, y₁] at hf0 hf1 hf2 hf3
    norm_num at hf0 hf1 hf2 hf3
    linarith
  exact ⟨hX, h1, hs0, by simp [olsCorrZero_def, hs0],
    olsTrainPred_of_sampleCrossCovVec_eq_zero hs0, hs1, hcorr_pos, hstrict⟩

end NonVacuityWitness

end Papers.arxiv_2606_09391
