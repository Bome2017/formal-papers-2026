module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hedvig Borgen Reiersrud, Clara Bertinelli
   Salucci, Riccardo De Bin, Alessandra Rosalba Brazzale, "Likelihood-Based Confidence Curves
   for Bounded Parameters", arXiv:2610.28235 (v1), https://arxiv.org/abs/2610.28235v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Asymptotic.WaldWilks.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2610_28235.ScalarBounded
public import TauCeti.Probability.Distributions.ChiSquared.Basic

import Mathlib.MeasureTheory.Group.IntegralConvolution
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Bivariate Normal Model and One-Bounded Parameter Space

This module formalizes Section 3.2.1 (`Framework`) and Section 3.2.2 (`One bounded dimension`)
of Reiersrud–Bertinelli Salucci–De Bin–Brazzale (*Likelihood-Based
Confidence Curves for Bounded Parameters*, `arXiv:2610.28235v1`), working under standard Lean
axioms on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Main declarations

* `bivarCov`, `precA`, `precB`, `precC`, `bivarPrec`, `bivarCholesky`: bivariate covariance
  matrix, precision matrix entries and inverse, positive definiteness, and lower-triangular
  Cholesky factorization.
* `qTwoUnbounded`, `map_qTwoUnbounded_multivariateGaussian`, `hasLaw_qTwoUnbounded`: unbounded
  two-dimensional likelihood ratio statistic and its exact `χ²_2` distribution.
* `mleOneBounded`, `mleOneBounded_mem`, `mleOneBounded_optimal`: constrained maximum likelihood
  estimator on `[0, ∞) × ℝ` and its unique global optimality in the precision metric.
* `qOneBounded`, `coordV`, `coordU`, `hasLaw_coordVU`, `qOneBounded_eq_add_branchB`,
  `map_qOneBounded_eq_conv`: likelihood ratio statistic for one bounded dimension, independent
  standard normal whitening coordinates `(V, U)`, decomposition `U² + B_δ(V)`, and exact
  measure-level convolution with `χ²_1`.
* `bivarOneBoundedCDF`, `cdf_qOneBounded_eq_bivarOneBoundedCDF`,
  `bivarOneBoundedCDF_eq_branch_split`, `bivarOneBoundedCDF_zero`,
  `tendsto_bivarOneBoundedCDF_atTop`: integral and branch-split CDF formulas, Self–Liang Case 6
  boundary mixture `(1/2) χ²_1 + (1/2) χ²_2` at `δ = 0`, and deep-interior Wilks limit `χ²_2` as
  `δ → ∞`.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_28235

open MeasureTheory ProbabilityTheory TauCeti.Probability Matrix Set Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace

/-! ### 1. Bivariate Covariance, Precision Matrix, and Cholesky Factor -/

/-- Bivariate normal covariance matrix with marginal standard deviations `σ₁, σ₂` and correlation
coefficient `ρ`. -/
def bivarCov (σ₁ σ₂ ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then (if i = 0 then σ₁ ^ 2 else σ₂ ^ 2) else ρ * σ₁ * σ₂

theorem bivarCov_def : bivarCov = fun σ₁ σ₂ ρ : ℝ ↦
    Matrix.of fun i j ↦ if i = j then (if i = 0 then σ₁ ^ 2 else σ₂ ^ 2) else ρ * σ₁ * σ₂ := by
  rfl

@[simp] theorem bivarCov_apply (σ₁ σ₂ ρ : ℝ) (i j : Fin 2) : bivarCov σ₁ σ₂ ρ i j =
    if i = j then (if i = 0 then σ₁ ^ 2 else σ₂ ^ 2) else ρ * σ₁ * σ₂ := by rfl

/-- Symmetry of the bivariate covariance matrix `bivarCov`. -/
theorem bivarCov_isSymm (σ₁ σ₂ ρ : ℝ) : (bivarCov σ₁ σ₂ ρ).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp] theorem bivarCov_transpose (σ₁ σ₂ ρ : ℝ) : (bivarCov σ₁ σ₂ ρ)ᵀ = bivarCov σ₁ σ₂ ρ :=
  bivarCov_isSymm σ₁ σ₂ ρ

theorem bivarCov_isHermitian (σ₁ σ₂ ρ : ℝ) : (bivarCov σ₁ σ₂ ρ).IsHermitian := by
  simp [Matrix.IsHermitian]

/-- Determinant of the bivariate covariance matrix `bivarCov`. -/
theorem bivarCov_det (σ₁ σ₂ ρ : ℝ) :
    (bivarCov σ₁ σ₂ ρ).det = σ₁ ^ 2 * σ₂ ^ 2 * (1 - ρ ^ 2) := by
  rw [Matrix.det_fin_two]; simp; ring

theorem one_sub_sq_pos_of_abs_lt_one {ρ : ℝ} (hρ : |ρ| < 1) : 0 < 1 - ρ ^ 2 := by
  have h := abs_lt.mp hρ; nlinarith

theorem bivarCov_det_pos {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hρ : |ρ| < 1) :
    0 < (bivarCov σ₁ σ₂ ρ).det := by
  rw [bivarCov_det]; have := one_sub_sq_pos_of_abs_lt_one hρ; positivity

/-- Positive definiteness of `bivarCov σ₁ σ₂ ρ` for `σ₁ > 0, σ₂ > 0, |ρ| < 1`. -/
theorem bivarCov_posDef {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hρ : |ρ| < 1) :
    (bivarCov σ₁ σ₂ ρ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (bivarCov_isHermitian σ₁ σ₂ ρ) fun v hv ↦ ?_
  have hquad : star v ⬝ᵥ (bivarCov σ₁ σ₂ ρ) *ᵥ v =
      (σ₁ * v 0 + ρ * σ₂ * v 1) ^ 2 + (1 - ρ ^ 2) * σ₂ ^ 2 * (v 1) ^ 2 := by
    simp [dotProduct, mulVec, Fin.sum_univ_two]; ring
  rw [hquad]
  have h1 : 0 < 1 - ρ ^ 2 := one_sub_sq_pos_of_abs_lt_one hρ
  by_cases hv1 : v 1 = 0
  · have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (by ext i; fin_cases i <;> assumption)
    rw [hv1]; simp only [mul_zero, add_zero, zero_pow two_ne_zero]
    exact sq_pos_of_ne_zero (mul_ne_zero hσ₁.ne' hv0)
  · have hterm : 0 < (1 - ρ ^ 2) * σ₂ ^ 2 * (v 1) ^ 2 :=
      mul_pos (mul_pos h1 (sq_pos_of_pos hσ₂)) (sq_pos_of_ne_zero hv1)
    nlinarith [sq_nonneg (σ₁ * v 0 + ρ * σ₂ * v 1)]

/-- Upper-left entry `a = (σ₁ ^ 2 * (1 - ρ ^ 2))⁻¹` of the bivariate precision matrix. -/
def precA (σ₁ _σ₂ ρ : ℝ) : ℝ := (σ₁ ^ 2 * (1 - ρ ^ 2))⁻¹

theorem precA_def : precA = fun σ₁ _σ₂ ρ : ℝ ↦ (σ₁ ^ 2 * (1 - ρ ^ 2))⁻¹ := by rfl
@[simp] theorem precA_apply (σ₁ σ₂ ρ : ℝ) : precA σ₁ σ₂ ρ = (σ₁ ^ 2 * (1 - ρ ^ 2))⁻¹ := by rfl

/-- Off-diagonal entry `b = -ρ / (σ₁ * σ₂ * (1 - ρ ^ 2))` of the bivariate precision matrix. -/
def precB (σ₁ σ₂ ρ : ℝ) : ℝ := -ρ / (σ₁ * σ₂ * (1 - ρ ^ 2))

theorem precB_def : precB = fun σ₁ σ₂ ρ : ℝ ↦ -ρ / (σ₁ * σ₂ * (1 - ρ ^ 2)) := by rfl
@[simp] theorem precB_apply (σ₁ σ₂ ρ : ℝ) : precB σ₁ σ₂ ρ = -ρ / (σ₁ * σ₂ * (1 - ρ ^ 2)) := by
  rfl

/-- Lower-right entry `c = (σ₂ ^ 2 * (1 - ρ ^ 2))⁻¹` of the bivariate precision matrix. -/
def precC (_σ₁ σ₂ ρ : ℝ) : ℝ := (σ₂ ^ 2 * (1 - ρ ^ 2))⁻¹

theorem precC_def : precC = fun _σ₁ σ₂ ρ : ℝ ↦ (σ₂ ^ 2 * (1 - ρ ^ 2))⁻¹ := by rfl
@[simp] theorem precC_apply (σ₁ σ₂ ρ : ℝ) : precC σ₁ σ₂ ρ = (σ₂ ^ 2 * (1 - ρ ^ 2))⁻¹ := by rfl

/-- Bivariate precision matrix `Σ⁻¹` with entries `a, b, c`. -/
def bivarPrec (σ₁ σ₂ ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then precA σ₁ σ₂ ρ else precB σ₁ σ₂ ρ)
    else (if j = 0 then precB σ₁ σ₂ ρ else precC σ₁ σ₂ ρ)

theorem bivarPrec_def : bivarPrec = fun σ₁ σ₂ ρ : ℝ ↦ Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then precA σ₁ σ₂ ρ else precB σ₁ σ₂ ρ)
    else (if j = 0 then precB σ₁ σ₂ ρ else precC σ₁ σ₂ ρ) := by rfl

@[simp] theorem bivarPrec_apply (σ₁ σ₂ ρ : ℝ) (i j : Fin 2) : bivarPrec σ₁ σ₂ ρ i j =
    if i = 0 then (if j = 0 then precA σ₁ σ₂ ρ else precB σ₁ σ₂ ρ)
    else (if j = 0 then precB σ₁ σ₂ ρ else precC σ₁ σ₂ ρ) := by rfl

theorem bivarPrec_isSymm (σ₁ σ₂ ρ : ℝ) : (bivarPrec σ₁ σ₂ ρ).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp] theorem bivarPrec_transpose (σ₁ σ₂ ρ : ℝ) : (bivarPrec σ₁ σ₂ ρ)ᵀ = bivarPrec σ₁ σ₂ ρ :=
  bivarPrec_isSymm σ₁ σ₂ ρ

theorem bivarPrec_isHermitian (σ₁ σ₂ ρ : ℝ) : (bivarPrec σ₁ σ₂ ρ).IsHermitian := by
  simp [Matrix.IsHermitian]

/-- Strict positivity of `precA σ₁ σ₂ ρ` for `σ₁ > 0` and `|ρ| < 1`. -/
theorem precA_pos {σ₁ : ℝ} (σ₂ : ℝ) {ρ : ℝ} (hσ₁ : 0 < σ₁) (hρ : |ρ| < 1) :
    0 < precA σ₁ σ₂ ρ := by
  rw [precA_apply]; have := one_sub_sq_pos_of_abs_lt_one hρ; positivity

/-- Strict positivity of `precC σ₁ σ₂ ρ` for `σ₂ > 0` and `|ρ| < 1`. -/
theorem precC_pos (σ₁ : ℝ) {σ₂ ρ : ℝ} (hσ₂ : 0 < σ₂) (hρ : |ρ| < 1) :
    0 < precC σ₁ σ₂ ρ := by
  rw [precC_apply]; have := one_sub_sq_pos_of_abs_lt_one hρ; positivity

/-- Algebraic determinant identity `a * c - b ^ 2 = (σ₁ ^ 2 * σ₂ ^ 2 * (1 - ρ ^ 2))⁻¹`. -/
theorem precDet_eq (σ₁ σ₂ ρ : ℝ) :
    precA σ₁ σ₂ ρ * precC σ₁ σ₂ ρ - (precB σ₁ σ₂ ρ) ^ 2 =
      (σ₁ ^ 2 * σ₂ ^ 2 * (1 - ρ ^ 2))⁻¹ := by
  rw [precA_apply, precB_apply, precC_apply]
  by_cases h1 : σ₁ = 0; · simp [h1]
  by_cases h2 : σ₂ = 0; · simp [h2]
  by_cases h3 : 1 - ρ ^ 2 = 0; · simp [h3]
  field_simp [h1, h2, h3]

/-- Strict positivity of `a * c - b ^ 2` for `σ₁ > 0, σ₂ > 0, |ρ| < 1`. -/
theorem precDet_pos {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hρ : |ρ| < 1) :
    0 < precA σ₁ σ₂ ρ * precC σ₁ σ₂ ρ - (precB σ₁ σ₂ ρ) ^ 2 := by
  rw [precDet_eq]; have := one_sub_sq_pos_of_abs_lt_one hρ; positivity

theorem bivarPrec_det (σ₁ σ₂ ρ : ℝ) :
    (bivarPrec σ₁ σ₂ ρ).det = (σ₁ ^ 2 * σ₂ ^ 2 * (1 - ρ ^ 2))⁻¹ := by
  rw [Matrix.det_fin_two, ← precDet_eq]
  simp only [bivarPrec_apply, Fin.isValue, one_ne_zero, ↓reduceIte]; ring

theorem precB_div_precC {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hρ : |ρ| < 1) :
    precB σ₁ σ₂ ρ / precC σ₁ σ₂ ρ = -ρ * σ₂ / σ₁ := by
  rw [precB_apply, precC_apply]
  field_simp [hσ₁.ne', hσ₂.ne', (one_sub_sq_pos_of_abs_lt_one hρ).ne']

theorem precB_div_precA {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hρ : |ρ| < 1) :
    precB σ₁ σ₂ ρ / precA σ₁ σ₂ ρ = -ρ * σ₁ / σ₂ := by
  rw [precB_apply, precA_apply]
  field_simp [hσ₁.ne', hσ₂.ne', (one_sub_sq_pos_of_abs_lt_one hρ).ne']

theorem precDet_div_precC {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hρ : |ρ| < 1) :
    (precA σ₁ σ₂ ρ * precC σ₁ σ₂ ρ - (precB σ₁ σ₂ ρ) ^ 2) / precC σ₁ σ₂ ρ = (σ₁ ^ 2)⁻¹ := by
  rw [precDet_eq, precC_apply]
  field_simp [hσ₁.ne', hσ₂.ne', (one_sub_sq_pos_of_abs_lt_one hρ).ne']

theorem precDet_div_precA {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hρ : |ρ| < 1) :
    (precA σ₁ σ₂ ρ * precC σ₁ σ₂ ρ - (precB σ₁ σ₂ ρ) ^ 2) / precA σ₁ σ₂ ρ = (σ₂ ^ 2)⁻¹ := by
  rw [precDet_eq, precA_apply]
  field_simp [hσ₁.ne', hσ₂.ne', (one_sub_sq_pos_of_abs_lt_one hρ).ne']

theorem precA_sub_sq_precB_div_precC {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hρ : |ρ| < 1) : precA σ₁ σ₂ ρ - (precB σ₁ σ₂ ρ) ^ 2 / precC σ₁ σ₂ ρ = (σ₁ ^ 2)⁻¹ := by
  rw [← precDet_div_precC hσ₁ hσ₂ hρ, sub_div,
    mul_div_cancel_right₀ _ (precC_pos σ₁ hσ₂ hρ).ne']

/-- Right-inverse identity `bivarCov σ₁ σ₂ ρ * bivarPrec σ₁ σ₂ ρ = 1`. -/
theorem bivarCov_mul_bivarPrec {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hρ : |ρ| < 1) :
    bivarCov σ₁ σ₂ ρ * bivarPrec σ₁ σ₂ ρ = 1 := by
  have h1 : 1 - ρ ^ 2 ≠ 0 := (one_sub_sq_pos_of_abs_lt_one hρ).ne'
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp [Matrix.mul_apply, Fin.sum_univ_two]; field_simp [hσ₁.ne', hσ₂.ne', h1]; ring)

/-- Left-inverse identity `bivarPrec σ₁ σ₂ ρ * bivarCov σ₁ σ₂ ρ = 1`. -/
theorem bivarPrec_mul_bivarCov {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hρ : |ρ| < 1) :
    bivarPrec σ₁ σ₂ ρ * bivarCov σ₁ σ₂ ρ = 1 := by
  have h1 : 1 - ρ ^ 2 ≠ 0 := (one_sub_sq_pos_of_abs_lt_one hρ).ne'
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp [Matrix.mul_apply, Fin.sum_univ_two]; field_simp [hσ₁.ne', hσ₂.ne', h1]; ring)

/-- Exact matrix inverse `(bivarCov σ₁ σ₂ ρ)⁻¹ = bivarPrec σ₁ σ₂ ρ`. -/
theorem bivarCov_inv_eq_bivarPrec {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hρ : |ρ| < 1) :
    (bivarCov σ₁ σ₂ ρ)⁻¹ = bivarPrec σ₁ σ₂ ρ :=
  Matrix.inv_eq_right_inv (bivarCov_mul_bivarPrec hσ₁ hσ₂ hρ)

/-- Exact matrix inverse `(bivarPrec σ₁ σ₂ ρ)⁻¹ = bivarCov σ₁ σ₂ ρ`. -/
theorem bivarPrec_inv_eq_bivarCov {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hρ : |ρ| < 1) :
    (bivarPrec σ₁ σ₂ ρ)⁻¹ = bivarCov σ₁ σ₂ ρ :=
  Matrix.inv_eq_right_inv (bivarPrec_mul_bivarCov hσ₁ hσ₂ hρ)

/-- Positive definiteness of `bivarPrec σ₁ σ₂ ρ` for `σ₁ > 0, σ₂ > 0, |ρ| < 1`. -/
theorem bivarPrec_posDef {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hρ : |ρ| < 1) :
    (bivarPrec σ₁ σ₂ ρ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (bivarPrec_isHermitian σ₁ σ₂ ρ) fun v hv ↦ ?_
  have hc : 0 < precC σ₁ σ₂ ρ := precC_pos σ₁ hσ₂ hρ
  have h1 : 1 - ρ ^ 2 ≠ 0 := (one_sub_sq_pos_of_abs_lt_one hρ).ne'
  have hquad : star v ⬝ᵥ (bivarPrec σ₁ σ₂ ρ) *ᵥ v =
      precC σ₁ σ₂ ρ * (v 1 + (precB σ₁ σ₂ ρ / precC σ₁ σ₂ ρ) * v 0) ^ 2 +
        (σ₁ ^ 2)⁻¹ * (v 0) ^ 2 := by
    simp [dotProduct, mulVec, Fin.sum_univ_two]; field_simp [hσ₁.ne', hσ₂.ne', h1]; ring
  rw [hquad]
  by_cases hv0 : v 0 = 0
  · have hv1 : v 1 ≠ 0 := fun h1' ↦ hv (by ext i; fin_cases i <;> assumption)
    rw [hv0]; simp only [mul_zero, add_zero, zero_pow two_ne_zero]
    exact mul_pos hc (sq_pos_of_ne_zero hv1)
  · have hterm : 0 < (σ₁ ^ 2)⁻¹ * (v 0) ^ 2 :=
      mul_pos (inv_pos.mpr (sq_pos_of_pos hσ₁)) (sq_pos_of_ne_zero hv0)
    nlinarith [mul_nonneg hc.le (sq_nonneg (v 1 + (precB σ₁ σ₂ ρ / precC σ₁ σ₂ ρ) * v 0))]

/-- Lower-triangular Cholesky factor `L` of `bivarCov σ₁ σ₂ ρ`. -/
def bivarCholesky (σ₁ σ₂ ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then σ₁ else 0)
    else (if j = 0 then ρ * σ₂ else σ₂ * √(1 - ρ ^ 2))

theorem bivarCholesky_def : bivarCholesky = fun σ₁ σ₂ ρ : ℝ ↦ Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then σ₁ else 0)
    else (if j = 0 then ρ * σ₂ else σ₂ * √(1 - ρ ^ 2)) := by rfl

@[simp] theorem bivarCholesky_apply (σ₁ σ₂ ρ : ℝ) (i j : Fin 2) : bivarCholesky σ₁ σ₂ ρ i j =
    if i = 0 then (if j = 0 then σ₁ else 0)
    else (if j = 0 then ρ * σ₂ else σ₂ * √(1 - ρ ^ 2)) := by rfl

/-- Determinant of the Cholesky factor `bivarCholesky`. -/
theorem bivarCholesky_det (σ₁ σ₂ ρ : ℝ) :
    (bivarCholesky σ₁ σ₂ ρ).det = σ₁ * σ₂ * √(1 - ρ ^ 2) := by
  rw [Matrix.det_fin_two]; simp; ring

/-- Exact Cholesky factorization `L * Lᵀ = Σ` for `|ρ| ≤ 1`. -/
theorem bivarCholesky_mul_transpose (σ₁ σ₂ : ℝ) {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    bivarCholesky σ₁ σ₂ ρ * (bivarCholesky σ₁ σ₂ ρ)ᵀ = bivarCov σ₁ σ₂ ρ := by
  have hsq : √(1 - ρ ^ 2) ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt (by have := abs_le.mp hρ; nlinarith)
  ext i j; fin_cases i <;> fin_cases j
  · suffices σ₁ * σ₁ = σ₁ ^ 2 by simpa [Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · suffices σ₁ * (ρ * σ₂) = ρ * σ₁ * σ₂ by simpa [Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · suffices ρ * σ₂ * σ₁ = ρ * σ₁ * σ₂ by simpa [Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · suffices ρ * σ₂ * (ρ * σ₂) + σ₂ * √(1 - ρ ^ 2) * (σ₂ * √(1 - ρ ^ 2)) = σ₂ ^ 2 by
      simpa [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination σ₂ ^ 2 * hsq

/-- Affine Cholesky pushforward transporting `N₂(0, I₂)` to `N₂(μ, bivarCov σ₁ σ₂ ρ)`. -/
theorem map_bivarCholesky_multivariateGaussian (σ₁ σ₂ : ℝ) {ρ : ℝ} (hρ : |ρ| ≤ 1)
    (μ : EuclideanSpace ℝ (Fin 2)) :
    (multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)).map
        (fun y ↦ (bivarCholesky σ₁ σ₂ ρ).toEuclideanLin y + μ) =
      multivariateGaussian μ (bivarCov σ₁ σ₂ ρ) := by
  rw [map_affine_multivariateGaussian 0 Matrix.PosSemidef.one (bivarCholesky σ₁ σ₂ ρ) μ]
  simp [bivarCholesky_mul_transpose σ₁ σ₂ hρ]

/-! ### 2. Quadratic Form Expansion and Unbounded Bivariate LRT -/

/-- Explicit expansion of `mahalanobisForm (bivarCov σ₁ σ₂ ρ) z` in terms of `precA, precB, precC`
for `σ₁ > 0, σ₂ > 0, |ρ| < 1`. -/
theorem mahalanobisForm_bivarCov_eq {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hρ : |ρ| < 1) (z : EuclideanSpace ℝ (Fin 2)) :
    mahalanobisForm (bivarCov σ₁ σ₂ ρ) z =
      precA σ₁ σ₂ ρ * (z 0) ^ 2 + 2 * precB σ₁ σ₂ ρ * z 0 * z 1 +
        precC σ₁ σ₂ ρ * (z 1) ^ 2 := by
  rw [mahalanobisForm_def, bivarCov_inv_eq_bivarPrec hσ₁ hσ₂ hρ]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two, bivarPrec_apply, Fin.isValue, one_ne_zero,
    ↓reduceIte]
  ring

/-- Completed-square decomposition of `mahalanobisForm (bivarCov σ₁ σ₂ ρ) z` along coordinate `1`
for `σ₁ > 0, σ₂ > 0, |ρ| < 1`. -/
theorem mahalanobisForm_bivarCov_complete_sq {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hρ : |ρ| < 1) (z : EuclideanSpace ℝ (Fin 2)) :
    mahalanobisForm (bivarCov σ₁ σ₂ ρ) z =
      precC σ₁ σ₂ ρ * (z 1 + (precB σ₁ σ₂ ρ / precC σ₁ σ₂ ρ) * z 0) ^ 2 +
        (z 0) ^ 2 / σ₁ ^ 2 := by
  have h1 : 1 - ρ ^ 2 ≠ 0 := (one_sub_sq_pos_of_abs_lt_one hρ).ne'
  rw [mahalanobisForm_bivarCov_eq hσ₁ hσ₂ hρ, precA_apply, precB_apply, precC_apply]
  field_simp [hσ₁.ne', hσ₂.ne', h1]; ring

/-- Unbounded two-dimensional likelihood ratio statistic `(x - μ)ᵀ S⁻¹ (x - μ)`. -/
def qTwoUnbounded (S : Matrix (Fin 2) (Fin 2) ℝ) (μ x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  mahalanobisForm S (x - μ)

theorem qTwoUnbounded_def :
    qTwoUnbounded = fun (S : Matrix (Fin 2) (Fin 2) ℝ) (μ x : EuclideanSpace ℝ (Fin 2)) ↦
      mahalanobisForm S (x - μ) := by rfl

@[simp] theorem qTwoUnbounded_apply (S : Matrix (Fin 2) (Fin 2) ℝ)
    (μ x : EuclideanSpace ℝ (Fin 2)) : qTwoUnbounded S μ x = mahalanobisForm S (x - μ) := by rfl

@[continuity, fun_prop]
theorem continuous_qTwoUnbounded (S : Matrix (Fin 2) (Fin 2) ℝ)
    (μ : EuclideanSpace ℝ (Fin 2)) : Continuous (qTwoUnbounded S μ) := by
  rw [show qTwoUnbounded S μ = fun x ↦ ⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫ from
    funext fun x ↦ (qTwoUnbounded_apply S μ x).trans (mahalanobisForm_def S (x - μ))]
  exact Continuous.inner (continuous_id.sub continuous_const)
    (S⁻¹.toEuclideanLin.toContinuousLinearMap.continuous.comp
      (continuous_id.sub continuous_const))

@[fun_prop]
theorem measurable_qTwoUnbounded (S : Matrix (Fin 2) (Fin 2) ℝ)
    (μ : EuclideanSpace ℝ (Fin 2)) : Measurable (qTwoUnbounded S μ) :=
  (continuous_qTwoUnbounded S μ).measurable

/-- Pushforward of `N₂(μ, S)` by `qTwoUnbounded S μ` equals `chiSquaredMeasure 2` when
`S.PosDef`. -/
theorem map_qTwoUnbounded_multivariateGaussian {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef)
    (μ : EuclideanSpace ℝ (Fin 2)) :
    (multivariateGaussian μ S).map (qTwoUnbounded S μ) = chiSquaredMeasure 2 := by
  have hshift : (multivariateGaussian μ S).map (fun x ↦ x - μ) = multivariateGaussian 0 S := by
    simpa [sub_eq_add_neg] using
      map_affine_multivariateGaussian μ hS.posSemidef (1 : Matrix (Fin 2) (Fin 2) ℝ) (-μ)
  have hcomp : qTwoUnbounded S μ = mahalanobisForm S ∘ fun x ↦ x - μ :=
    funext (qTwoUnbounded_apply S μ)
  have hm : Measurable (mahalanobisForm S) :=
    (Continuous.inner continuous_id
      S⁻¹.toEuclideanLin.toContinuousLinearMap.continuous).measurable
  rw [hcomp, ← Measure.map_map hm (by fun_prop), hshift,
    map_mahalanobisForm_multivariateGaussian_zero hS]
  norm_num

/-- Exact `χ²_2` law of `qTwoUnbounded S μ` under `multivariateGaussian μ S` for `S.PosDef`. -/
theorem hasLaw_qTwoUnbounded {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef)
    (μ : EuclideanSpace ℝ (Fin 2)) :
    HasLaw (qTwoUnbounded S μ) (chiSquaredMeasure 2) (multivariateGaussian μ S) :=
  ⟨(measurable_qTwoUnbounded S μ).aemeasurable, map_qTwoUnbounded_multivariateGaussian hS μ⟩

/-! ### 3. One Bounded Dimension: Constrained MLE and Whitening Coordinates -/

/-- Constrained maximum likelihood estimator on `[0, ∞) × ℝ` projecting `x` onto the boundary
face `{0} × ℝ` along the precision metric when `x 0 ≤ 0`. -/
def mleOneBounded (σ₁ σ₂ ρ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  if 0 < x 0 then x else WithLp.toLp 2 ![0, x 1 + (precB σ₁ σ₂ ρ / precC σ₁ σ₂ ρ) * x 0]

theorem mleOneBounded_def :
    mleOneBounded = fun (σ₁ σ₂ ρ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) ↦
      if 0 < x 0 then x
      else WithLp.toLp 2 ![0, x 1 + (precB σ₁ σ₂ ρ / precC σ₁ σ₂ ρ) * x 0] := by rfl

@[simp] theorem mleOneBounded_apply (σ₁ σ₂ ρ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    mleOneBounded σ₁ σ₂ ρ x =
      if 0 < x 0 then x
      else WithLp.toLp 2 ![0, x 1 + (precB σ₁ σ₂ ρ / precC σ₁ σ₂ ρ) * x 0] := by rfl

theorem mleOneBounded_of_pos (σ₁ σ₂ ρ : ℝ) {x : EuclideanSpace ℝ (Fin 2)} (hx : 0 < x 0) :
    mleOneBounded σ₁ σ₂ ρ x = x := by simp [hx]

theorem mleOneBounded_of_nonpos (σ₁ σ₂ ρ : ℝ) {x : EuclideanSpace ℝ (Fin 2)} (hx : x 0 ≤ 0) :
    mleOneBounded σ₁ σ₂ ρ x =
      WithLp.toLp 2 ![0, x 1 + (precB σ₁ σ₂ ρ / precC σ₁ σ₂ ρ) * x 0] := by
  simp [not_lt.mpr hx]

theorem mleOneBounded_of_nonneg (σ₁ σ₂ ρ : ℝ) {x : EuclideanSpace ℝ (Fin 2)} (hx : 0 ≤ x 0) :
    mleOneBounded σ₁ σ₂ ρ x = x := by
  rcases eq_or_lt_of_le hx with h0 | hpos
  · rw [mleOneBounded_of_nonpos σ₁ σ₂ ρ h0.symm.le]; ext i; fin_cases i <;> simp [← h0]
  · exact mleOneBounded_of_pos σ₁ σ₂ ρ hpos

/-- Feasibility of `mleOneBounded`: its first coordinate is always nonnegative. -/
theorem mleOneBounded_mem (σ₁ σ₂ ρ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ mleOneBounded σ₁ σ₂ ρ x 0 := by
  by_cases hx : 0 < x 0
  · rw [mleOneBounded_of_pos σ₁ σ₂ ρ hx]; exact hx.le
  · rw [mleOneBounded_of_nonpos σ₁ σ₂ ρ (not_lt.mp hx)]; simp

@[continuity, fun_prop]
theorem continuous_mleOneBounded (σ₁ σ₂ ρ : ℝ) : Continuous (mleOneBounded σ₁ σ₂ ρ) := by
  have heq : mleOneBounded σ₁ σ₂ ρ = fun x : EuclideanSpace ℝ (Fin 2) ↦
      if 0 ≤ x 0 then x
      else WithLp.toLp 2 ![0, x 1 + (precB σ₁ σ₂ ρ / precC σ₁ σ₂ ρ) * x 0] := by
    ext x i; by_cases hx : 0 ≤ x 0
    · rw [mleOneBounded_of_nonneg σ₁ σ₂ ρ hx, ite_eq_left_iff.mpr fun h ↦ absurd hx h]
    · rw [mleOneBounded_of_nonpos σ₁ σ₂ ρ (not_le.mp hx).le,
        ite_eq_right_iff.mpr fun h ↦ absurd h hx]
  rw [heq]
  have hproj : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦
      WithLp.toLp 2 ![0, x 1 + (precB σ₁ σ₂ ρ / precC σ₁ σ₂ ρ) * x 0] :=
    (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i ↦ by
      fin_cases i
      · exact continuous_const
      · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).add
          (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0))
  exact Continuous.if_le continuous_id hproj continuous_const
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0) fun x hx ↦ by
      ext i; fin_cases i <;> simp [← hx]

@[fun_prop]
theorem measurable_mleOneBounded (σ₁ σ₂ ρ : ℝ) : Measurable (mleOneBounded σ₁ σ₂ ρ) :=
  (continuous_mleOneBounded σ₁ σ₂ ρ).measurable

theorem mahalanobisForm_sub_mleOneBounded_of_nonpos {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁)
    (hσ₂ : 0 < σ₂) (hρ : |ρ| < 1) {x : EuclideanSpace ℝ (Fin 2)} (hx : x 0 ≤ 0) :
    mahalanobisForm (bivarCov σ₁ σ₂ ρ) (x - mleOneBounded σ₁ σ₂ ρ x) = (x 0) ^ 2 / σ₁ ^ 2 := by
  rw [mahalanobisForm_bivarCov_complete_sq hσ₁ hσ₂ hρ, mleOneBounded_of_nonpos σ₁ σ₂ ρ hx]
  have h0 : (x - WithLp.toLp 2 ![0, x 1 + (precB σ₁ σ₂ ρ / precC σ₁ σ₂ ρ) * x 0]) 0 = x 0 := by
    simp
  have h1 : (x - WithLp.toLp 2 ![0, x 1 + (precB σ₁ σ₂ ρ / precC σ₁ σ₂ ρ) * x 0]) 1 =
      -(precB σ₁ σ₂ ρ / precC σ₁ σ₂ ρ) * x 0 := by simp
  rw [h0, h1]; ring

/-- Constrained quadratic optimality inequality for `mleOneBounded` on `[0, ∞) × ℝ`. -/
theorem mleOneBounded_le {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hρ : |ρ| < 1)
    (x : EuclideanSpace ℝ (Fin 2)) {m : EuclideanSpace ℝ (Fin 2)} (hm : 0 ≤ m 0) :
    mahalanobisForm (bivarCov σ₁ σ₂ ρ) (x - mleOneBounded σ₁ σ₂ ρ x) ≤
      mahalanobisForm (bivarCov σ₁ σ₂ ρ) (x - m) := by
  have hpos := bivarCov_posDef hσ₁ hσ₂ hρ
  by_cases hx : 0 < x 0
  · rw [mleOneBounded_of_pos σ₁ σ₂ ρ hx, sub_self, mahalanobisForm_zero]
    exact mahalanobisForm_nonneg hpos (x - m)
  · have hxle := not_lt.mp hx
    have hc : 0 < precC σ₁ σ₂ ρ := precC_pos σ₁ hσ₂ hρ
    rw [mahalanobisForm_sub_mleOneBounded_of_nonpos hσ₁ hσ₂ hρ hxle,
      mahalanobisForm_bivarCov_complete_sq hσ₁ hσ₂ hρ]
    have h0 : (x - m) 0 = x 0 - m 0 := rfl
    have hdiv : (x 0) ^ 2 / σ₁ ^ 2 ≤ ((x - m) 0) ^ 2 / σ₁ ^ 2 := by
      rw [h0]; exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (m 0)]) (sq_nonneg σ₁)
    have hnonneg : 0 ≤ precC σ₁ σ₂ ρ *
        ((x - m) 1 + (precB σ₁ σ₂ ρ / precC σ₁ σ₂ ρ) * (x - m) 0) ^ 2 :=
      mul_nonneg hc.le (sq_nonneg _)
    linarith

/-- Uniqueness of the constrained Mahalanobis minimizer `mleOneBounded` on `[0, ∞) × ℝ`. -/
theorem mleOneBounded_eq_iff {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hρ : |ρ| < 1)
    (x : EuclideanSpace ℝ (Fin 2)) {m : EuclideanSpace ℝ (Fin 2)} (hm : 0 ≤ m 0) :
    mahalanobisForm (bivarCov σ₁ σ₂ ρ) (x - m) =
        mahalanobisForm (bivarCov σ₁ σ₂ ρ) (x - mleOneBounded σ₁ σ₂ ρ x) ↔
      m = mleOneBounded σ₁ σ₂ ρ x := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  have hpos := bivarCov_posDef hσ₁ hσ₂ hρ
  by_cases hx : 0 < x 0
  · rw [mleOneBounded_of_pos σ₁ σ₂ ρ hx] at heq ⊢
    rw [sub_self, mahalanobisForm_zero, mahalanobisForm_eq_zero_iff hpos, sub_eq_zero] at heq
    exact heq.symm
  · have hxle := not_lt.mp hx
    have hc : 0 < precC σ₁ σ₂ ρ := precC_pos σ₁ hσ₂ hρ
    rw [mahalanobisForm_sub_mleOneBounded_of_nonpos hσ₁ hσ₂ hρ hxle,
      mahalanobisForm_bivarCov_complete_sq hσ₁ hσ₂ hρ] at heq
    have h0 : (x - m) 0 = x 0 - m 0 := rfl
    have h1 : (x - m) 1 = x 1 - m 1 := rfl
    rw [h0, h1] at heq
    have hsq_le : (x 0) ^ 2 / σ₁ ^ 2 ≤ (x 0 - m 0) ^ 2 / σ₁ ^ 2 :=
      div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (m 0)]) (sq_nonneg σ₁)
    have hterm_nonneg : 0 ≤ precC σ₁ σ₂ ρ *
        (x 1 - m 1 + (precB σ₁ σ₂ ρ / precC σ₁ σ₂ ρ) * (x 0 - m 0)) ^ 2 :=
      mul_nonneg hc.le (sq_nonneg _)
    have hsq_eq : (x 0 - m 0) ^ 2 = (x 0) ^ 2 :=
      (div_left_inj₀ (pow_ne_zero 2 hσ₁.ne')).mp (by linarith)
    have hm0 : m 0 = 0 := by
      rcases eq_or_lt_of_le hm with hm0 | hmpos
      · exact hm0.symm
      · exfalso; nlinarith
    have hmul0 : precC σ₁ σ₂ ρ *
        (x 1 - m 1 + (precB σ₁ σ₂ ρ / precC σ₁ σ₂ ρ) * (x 0 - m 0)) ^ 2 = 0 := by linarith
    have hlin_zero : x 1 - m 1 + (precB σ₁ σ₂ ρ / precC σ₁ σ₂ ρ) * (x 0 - m 0) = 0 :=
      sq_eq_zero_iff.mp ((mul_eq_zero.mp hmul0).resolve_left hc.ne')
    rw [hm0, sub_zero] at hlin_zero
    rw [mleOneBounded_of_nonpos σ₁ σ₂ ρ hxle]
    ext i; fin_cases i
    · exact hm0
    · change m 1 = x 1 + precB σ₁ σ₂ ρ / precC σ₁ σ₂ ρ * x 0; linarith

/-- Global constrained optimality and uniqueness of `mleOneBounded` on `[0, ∞) × ℝ`. -/
theorem mleOneBounded_optimal {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hρ : |ρ| < 1)
    (x : EuclideanSpace ℝ (Fin 2)) {m : EuclideanSpace ℝ (Fin 2)} (hm : 0 ≤ m 0) :
    mahalanobisForm (bivarCov σ₁ σ₂ ρ) (x - mleOneBounded σ₁ σ₂ ρ x) ≤
        mahalanobisForm (bivarCov σ₁ σ₂ ρ) (x - m) ∧
      (mahalanobisForm (bivarCov σ₁ σ₂ ρ) (x - m) =
          mahalanobisForm (bivarCov σ₁ σ₂ ρ) (x - mleOneBounded σ₁ σ₂ ρ x) ↔
        m = mleOneBounded σ₁ σ₂ ρ x) :=
  ⟨mleOneBounded_le hσ₁ hσ₂ hρ x hm, mleOneBounded_eq_iff hσ₁ hσ₂ hρ x hm⟩

/-- Likelihood ratio statistic `q(μ; x)` for the bivariate normal model with one bounded
coordinate `μ ∈ [0, ∞) × ℝ`. -/
def qOneBounded (σ₁ σ₂ ρ : ℝ) (μ x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  mahalanobisForm (bivarCov σ₁ σ₂ ρ) (x - μ) -
    mahalanobisForm (bivarCov σ₁ σ₂ ρ) (x - mleOneBounded σ₁ σ₂ ρ x)

theorem qOneBounded_def :
    qOneBounded = fun (σ₁ σ₂ ρ : ℝ) (μ x : EuclideanSpace ℝ (Fin 2)) ↦
      mahalanobisForm (bivarCov σ₁ σ₂ ρ) (x - μ) -
        mahalanobisForm (bivarCov σ₁ σ₂ ρ) (x - mleOneBounded σ₁ σ₂ ρ x) := by rfl

@[simp] theorem qOneBounded_apply (σ₁ σ₂ ρ : ℝ) (μ x : EuclideanSpace ℝ (Fin 2)) :
    qOneBounded σ₁ σ₂ ρ μ x =
      mahalanobisForm (bivarCov σ₁ σ₂ ρ) (x - μ) -
        mahalanobisForm (bivarCov σ₁ σ₂ ρ) (x - mleOneBounded σ₁ σ₂ ρ x) := by rfl

theorem qOneBounded_nonneg {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hρ : |ρ| < 1)
    {μ : EuclideanSpace ℝ (Fin 2)} (hμ : 0 ≤ μ 0) (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ qOneBounded σ₁ σ₂ ρ μ x :=
  sub_nonneg.mpr (mleOneBounded_le hσ₁ hσ₂ hρ x hμ)

@[continuity, fun_prop]
theorem continuous_qOneBounded (σ₁ σ₂ ρ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) :
    Continuous (qOneBounded σ₁ σ₂ ρ μ) := by
  rw [show qOneBounded σ₁ σ₂ ρ μ = fun x ↦
      mahalanobisForm (bivarCov σ₁ σ₂ ρ) (x - μ) -
        mahalanobisForm (bivarCov σ₁ σ₂ ρ) (x - mleOneBounded σ₁ σ₂ ρ x) from
    funext (qOneBounded_apply σ₁ σ₂ ρ μ)]
  have hm : Continuous (mahalanobisForm (bivarCov σ₁ σ₂ ρ)) :=
    Continuous.inner continuous_id
      (bivarCov σ₁ σ₂ ρ)⁻¹.toEuclideanLin.toContinuousLinearMap.continuous
  exact (hm.comp (continuous_id.sub continuous_const)).sub
    (hm.comp (continuous_id.sub (continuous_mleOneBounded σ₁ σ₂ ρ)))

@[fun_prop]
theorem measurable_qOneBounded (σ₁ σ₂ ρ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) :
    Measurable (qOneBounded σ₁ σ₂ ρ μ) :=
  (continuous_qOneBounded σ₁ σ₂ ρ μ).measurable

/-- Standardized bounded coordinate `V = (x 0 - μ 0) / σ₁`. -/
def coordV (σ₁ : ℝ) (μ x : EuclideanSpace ℝ (Fin 2)) : ℝ := (x 0 - μ 0) / σ₁

theorem coordV_def :
    coordV = fun (σ₁ : ℝ) (μ x : EuclideanSpace ℝ (Fin 2)) ↦ (x 0 - μ 0) / σ₁ := by rfl

@[simp] theorem coordV_apply (σ₁ : ℝ) (μ x : EuclideanSpace ℝ (Fin 2)) :
    coordV σ₁ μ x = (x 0 - μ 0) / σ₁ := by rfl

/-- Orthogonal standardized unbounded coordinate `U = (b x₀ + c x₁ - (b μ₀ + c μ₁)) / √c`. -/
def coordU (σ₁ σ₂ ρ : ℝ) (μ x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (precB σ₁ σ₂ ρ * x 0 + precC σ₁ σ₂ ρ * x 1 -
    (precB σ₁ σ₂ ρ * μ 0 + precC σ₁ σ₂ ρ * μ 1)) / √(precC σ₁ σ₂ ρ)

theorem coordU_def :
    coordU = fun (σ₁ σ₂ ρ : ℝ) (μ x : EuclideanSpace ℝ (Fin 2)) ↦
      (precB σ₁ σ₂ ρ * x 0 + precC σ₁ σ₂ ρ * x 1 -
        (precB σ₁ σ₂ ρ * μ 0 + precC σ₁ σ₂ ρ * μ 1)) / √(precC σ₁ σ₂ ρ) := by rfl

@[simp] theorem coordU_apply (σ₁ σ₂ ρ : ℝ) (μ x : EuclideanSpace ℝ (Fin 2)) :
    coordU σ₁ σ₂ ρ μ x =
      (precB σ₁ σ₂ ρ * x 0 + precC σ₁ σ₂ ρ * x 1 -
        (precB σ₁ σ₂ ρ * μ 0 + precC σ₁ σ₂ ρ * μ 1)) / √(precC σ₁ σ₂ ρ) := by rfl

@[continuity, fun_prop]
theorem continuous_coordV (σ₁ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) :
    Continuous (coordV σ₁ μ) := by
  rw [show coordV σ₁ μ = fun x ↦ (x 0 - μ 0) / σ₁ from funext (coordV_apply σ₁ μ)]
  exact ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).sub continuous_const).div_const σ₁

@[fun_prop]
theorem measurable_coordV (σ₁ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) :
    Measurable (coordV σ₁ μ) :=
  (continuous_coordV σ₁ μ).measurable

@[continuity, fun_prop]
theorem continuous_coordU (σ₁ σ₂ ρ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) :
    Continuous (coordU σ₁ σ₂ ρ μ) := by
  rw [show coordU σ₁ σ₂ ρ μ = fun x ↦
      (precB σ₁ σ₂ ρ * x 0 + precC σ₁ σ₂ ρ * x 1 -
        (precB σ₁ σ₂ ρ * μ 0 + precC σ₁ σ₂ ρ * μ 1)) / √(precC σ₁ σ₂ ρ) from
    funext (coordU_apply σ₁ σ₂ ρ μ)]
  exact (((continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).add
    (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1))).sub
      continuous_const).div_const _

@[fun_prop]
theorem measurable_coordU (σ₁ σ₂ ρ : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) :
    Measurable (coordU σ₁ σ₂ ρ μ) :=
  (continuous_coordU σ₁ σ₂ ρ μ).measurable

private def whiteningMatVU (σ₁ σ₂ ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then σ₁⁻¹ else 0)
    else (if j = 0 then precB σ₁ σ₂ ρ / √(precC σ₁ σ₂ ρ) else √(precC σ₁ σ₂ ρ))

private lemma whiteningMatVU_mul_cov_mul_transpose {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hρ : |ρ| < 1) :
    whiteningMatVU σ₁ σ₂ ρ * bivarCov σ₁ σ₂ ρ * (whiteningMatVU σ₁ σ₂ ρ)ᵀ = 1 := by
  have h1_pos : 0 < 1 - ρ ^ 2 := one_sub_sq_pos_of_abs_lt_one hρ
  have hc_pos : 0 < precC σ₁ σ₂ ρ := precC_pos σ₁ hσ₂ hρ
  have hsqrt_ne : √(precC σ₁ σ₂ ρ) ≠ 0 := (Real.sqrt_pos.mpr hc_pos).ne'
  have hsq_sqrt : √(precC σ₁ σ₂ ρ) ^ 2 = precC σ₁ σ₂ ρ := Real.sq_sqrt hc_pos.le
  ext i j; fin_cases i <;> fin_cases j
  · suffices σ₁⁻¹ * σ₁ ^ 2 * σ₁⁻¹ = 1 by
      simpa [whiteningMatVU, Matrix.mul_apply, Fin.sum_univ_two]
    field_simp [hσ₁.ne']
  · suffices σ₁⁻¹ * σ₁ ^ 2 * (precB σ₁ σ₂ ρ / √(precC σ₁ σ₂ ρ)) +
        σ₁⁻¹ * (ρ * σ₁ * σ₂) * √(precC σ₁ σ₂ ρ) = 0 by
      simpa [whiteningMatVU, Matrix.mul_apply, Fin.sum_univ_two, -precB_apply, -precC_apply]
    rw [show σ₁⁻¹ * σ₁ ^ 2 * (precB σ₁ σ₂ ρ / √(precC σ₁ σ₂ ρ)) +
        σ₁⁻¹ * (ρ * σ₁ * σ₂) * √(precC σ₁ σ₂ ρ) =
        (precB σ₁ σ₂ ρ * σ₁ + precC σ₁ σ₂ ρ * (ρ * σ₂)) / √(precC σ₁ σ₂ ρ) by
      field_simp [hσ₁.ne', hsqrt_ne]; rw [hsq_sqrt]; ring]
    rw [precB_apply, precC_apply]; field_simp [hσ₁.ne', hσ₂.ne', h1_pos.ne', hsqrt_ne]; ring
  · suffices (precB σ₁ σ₂ ρ / √(precC σ₁ σ₂ ρ) * σ₁ ^ 2 +
        √(precC σ₁ σ₂ ρ) * (ρ * σ₁ * σ₂)) * σ₁⁻¹ = 0 by
      simpa [whiteningMatVU, Matrix.mul_apply, Fin.sum_univ_two, -precB_apply, -precC_apply]
    rw [show (precB σ₁ σ₂ ρ / √(precC σ₁ σ₂ ρ) * σ₁ ^ 2 +
        √(precC σ₁ σ₂ ρ) * (ρ * σ₁ * σ₂)) * σ₁⁻¹ =
        (precB σ₁ σ₂ ρ * σ₁ + precC σ₁ σ₂ ρ * (ρ * σ₂)) / √(precC σ₁ σ₂ ρ) by
      field_simp [hσ₁.ne', hsqrt_ne]; rw [hsq_sqrt]; ring]
    rw [precB_apply, precC_apply]; field_simp [hσ₁.ne', hσ₂.ne', h1_pos.ne', hsqrt_ne]; ring
  · suffices (precB σ₁ σ₂ ρ / √(precC σ₁ σ₂ ρ) * σ₁ ^ 2 +
        √(precC σ₁ σ₂ ρ) * (ρ * σ₁ * σ₂)) * (precB σ₁ σ₂ ρ / √(precC σ₁ σ₂ ρ)) +
        (precB σ₁ σ₂ ρ / √(precC σ₁ σ₂ ρ) * (ρ * σ₁ * σ₂) +
        √(precC σ₁ σ₂ ρ) * σ₂ ^ 2) * √(precC σ₁ σ₂ ρ) = 1 by
      simpa [whiteningMatVU, Matrix.mul_apply, Fin.sum_univ_two, -precB_apply, -precC_apply]
    rw [show (precB σ₁ σ₂ ρ / √(precC σ₁ σ₂ ρ) * σ₁ ^ 2 +
        √(precC σ₁ σ₂ ρ) * (ρ * σ₁ * σ₂)) * (precB σ₁ σ₂ ρ / √(precC σ₁ σ₂ ρ)) +
        (precB σ₁ σ₂ ρ / √(precC σ₁ σ₂ ρ) * (ρ * σ₁ * σ₂) +
        √(precC σ₁ σ₂ ρ) * σ₂ ^ 2) * √(precC σ₁ σ₂ ρ) =
        ((precB σ₁ σ₂ ρ) ^ 2 * σ₁ ^ 2 + 2 * precB σ₁ σ₂ ρ * precC σ₁ σ₂ ρ * (ρ * σ₁ * σ₂) +
          (precC σ₁ σ₂ ρ) ^ 2 * σ₂ ^ 2) / precC σ₁ σ₂ ρ by
      field_simp [hsqrt_ne, hc_pos.ne']; rw [hsq_sqrt]; ring]
    rw [precB_apply, precC_apply]; field_simp [hσ₁.ne', hσ₂.ne', h1_pos.ne']; ring

/-- Pushforward of `multivariateGaussian μ (bivarCov σ₁ σ₂ ρ)` by `(coordV, coordU)` equals
`(gaussianReal 0 1).prod (gaussianReal 0 1)`. -/
theorem map_coordVU {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hρ : |ρ| < 1)
    (μ : EuclideanSpace ℝ (Fin 2)) :
    (multivariateGaussian μ (bivarCov σ₁ σ₂ ρ)).map
        (fun x ↦ (coordV σ₁ μ x, coordU σ₁ σ₂ ρ μ x)) =
      (gaussianReal 0 1).prod (gaussianReal 0 1) := by
  let W := whiteningMatVU σ₁ σ₂ ρ
  have hc_pos : 0 < precC σ₁ σ₂ ρ := precC_pos σ₁ hσ₂ hρ
  have hsqrt_ne : √(precC σ₁ σ₂ ρ) ≠ 0 := (Real.sqrt_pos.mpr hc_pos).ne'
  have hsq_sqrt : √(precC σ₁ σ₂ ρ) ^ 2 = precC σ₁ σ₂ ρ := Real.sq_sqrt hc_pos.le
  have haff : (multivariateGaussian μ (bivarCov σ₁ σ₂ ρ)).map
      (fun x ↦ W.toEuclideanLin x + -W.toEuclideanLin μ) =
      multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [map_affine_multivariateGaussian μ (bivarCov_posDef hσ₁ hσ₂ hρ).posSemidef W
      (-W.toEuclideanLin μ), add_neg_cancel, whiteningMatVU_mul_cov_mul_transpose hσ₁ hσ₂ hρ]
  have hpair : (fun x ↦ (coordV σ₁ μ x, coordU σ₁ σ₂ ρ μ x)) =
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0, y 1)) ∘
        fun x ↦ W.toEuclideanLin x + -W.toEuclideanLin μ := by
    ext x
    · simp only [Function.comp_apply, coordV_apply, PiLp.add_apply, PiLp.neg_apply,
        Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, W, whiteningMatVU,
        Matrix.of_apply, Fin.isValue, one_ne_zero, ↓reduceIte]; ring
    · simp only [Function.comp_apply, coordU_apply, PiLp.add_apply, PiLp.neg_apply,
        Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, W, whiteningMatVU,
        Matrix.of_apply, Fin.isValue, one_ne_zero, ↓reduceIte]
      field_simp [hsqrt_ne]; rw [hsq_sqrt]; ring
  have hm_eval : Measurable (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0, y 1)) :=
    ((PiLp.continuous_apply 2 _ 0).prodMk (PiLp.continuous_apply 2 _ 1)).measurable
  have hm_aff : Measurable (fun x ↦ W.toEuclideanLin x + -W.toEuclideanLin μ) :=
    (W.toEuclideanLin.toContinuousLinearMap.continuous.add continuous_const).measurable
  rw [hpair, ← Measure.map_map hm_eval hm_aff, haff, multivariateGaussian_one_eq_map_pi 0,
    Measure.map_map hm_eval (PiLp.continuous_toLp 2 _).measurable]
  simp only [PiLp.zero_apply]
  exact (TauCeti.measurePreserving_eval_pair (fun _ : Fin 2 ↦ gaussianReal 0 1)
    (by decide : (0 : Fin 2) ≠ 1)).map_eq

/-- Under `multivariateGaussian μ (bivarCov σ₁ σ₂ ρ)`, `(coordV, coordU)` are independent
standard normal variables. -/
theorem hasLaw_coordVU {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hρ : |ρ| < 1)
    (μ : EuclideanSpace ℝ (Fin 2)) :
    HasLaw (fun x ↦ (coordV σ₁ μ x, coordU σ₁ σ₂ ρ μ x))
      ((gaussianReal 0 1).prod (gaussianReal 0 1))
      (multivariateGaussian μ (bivarCov σ₁ σ₂ ρ)) :=
  ⟨((measurable_coordV σ₁ μ).prodMk (measurable_coordU σ₁ σ₂ ρ μ)).aemeasurable,
    map_coordVU hσ₁ hσ₂ hρ μ⟩

/-! ### 4. Decomposition `U² + B_δ(V)`, Convolution Law, and Exact CDF -/

theorem mahalanobisForm_sub_eq_sq_coordU_add_sq_coordV {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁)
    (hσ₂ : 0 < σ₂) (hρ : |ρ| < 1) (μ x : EuclideanSpace ℝ (Fin 2)) :
    mahalanobisForm (bivarCov σ₁ σ₂ ρ) (x - μ) =
      (coordU σ₁ σ₂ ρ μ x) ^ 2 + (coordV σ₁ μ x) ^ 2 := by
  have hc_pos : 0 < precC σ₁ σ₂ ρ := precC_pos σ₁ hσ₂ hρ
  have hsq_sqrt : √(precC σ₁ σ₂ ρ) ^ 2 = precC σ₁ σ₂ ρ := Real.sq_sqrt hc_pos.le
  rw [mahalanobisForm_bivarCov_complete_sq hσ₁ hσ₂ hρ, coordU_apply, coordV_apply,
    div_pow, div_pow, hsq_sqrt]
  have h0 : (x - μ) 0 = x 0 - μ 0 := rfl
  have h1 : (x - μ) 1 = x 1 - μ 1 := rfl
  rw [h0, h1]; field_simp [hc_pos.ne', hσ₁.ne']; ring

/-- Exact algebraic decomposition `qOneBounded σ₁ σ₂ ρ μ x = U² + B_δ(V)` with `δ = μ 0 / σ₁`. -/
theorem qOneBounded_eq_add_branchB {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hρ : |ρ| < 1) (μ x : EuclideanSpace ℝ (Fin 2)) :
    qOneBounded σ₁ σ₂ ρ μ x =
      (coordU σ₁ σ₂ ρ μ x) ^ 2 + branchB (μ 0 / σ₁) (coordV σ₁ μ x) := by
  have hcond : -(μ 0 / σ₁) < coordV σ₁ μ x ↔ 0 < x 0 := by
    rw [coordV_apply, ← neg_div, div_lt_div_iff_of_pos_right hσ₁]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  by_cases hx : 0 < x 0
  · rw [qOneBounded_apply, mleOneBounded_of_pos σ₁ σ₂ ρ hx, sub_self, mahalanobisForm_zero,
      sub_zero, mahalanobisForm_sub_eq_sq_coordU_add_sq_coordV hσ₁ hσ₂ hρ,
      branchB_of_gt (hcond.mpr hx)]
  · have hxle := not_lt.mp hx
    rw [qOneBounded_apply, mahalanobisForm_sub_eq_sq_coordU_add_sq_coordV hσ₁ hσ₂ hρ,
      mahalanobisForm_sub_mleOneBounded_of_nonpos hσ₁ hσ₂ hρ hxle,
      branchB_of_le (not_lt.mp (mt hcond.mp hx)), coordV_apply]
    field_simp [hσ₁.ne']; ring

private lemma map_prod_add_eq_conv {μ ν : Measure ℝ} [IsProbabilityMeasure ν] {f g : ℝ → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    (μ.prod ν).map (fun p : ℝ × ℝ ↦ f p.1 + g p.2) = (μ.map f) ∗ (ν.map g) := by
  have : IsProbabilityMeasure (ν.map g) :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance
  refine Measure.ext_of_lintegral _ fun φ hφ ↦ ?_
  have hm1 : Measurable fun p : ℝ × ℝ ↦ f p.1 + g p.2 := by fun_prop
  have hm2 : Measurable fun u : ℝ ↦ ∫⁻ v, φ (u + v) ∂(ν.map g) :=
    (hφ.comp measurable_add).lintegral_prod_right'
  rw [lintegral_map hφ hm1,
    lintegral_prod (fun p : ℝ × ℝ ↦ φ (f p.1 + g p.2)) (hφ.comp hm1).aemeasurable,
    Measure.lintegral_conv hφ,
    lintegral_map (f := fun u : ℝ ↦ ∫⁻ v, φ (u + v) ∂(ν.map g)) hm2 hf]
  exact lintegral_congr fun x ↦
    (lintegral_map (f := fun v : ℝ ↦ φ (f x + v))
      (hφ.comp (measurable_const.add measurable_id)) hg).symm

/-- Exact convolution law: under `N₂(μ, bivarCov σ₁ σ₂ ρ)`, `qOneBounded` has the law of the
additive convolution of `branchB (μ 0 / σ₁)` under `N(0, 1)` with `χ²_1`. -/
theorem map_qOneBounded_eq_conv {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hρ : |ρ| < 1)
    (μ : EuclideanSpace ℝ (Fin 2)) :
    (multivariateGaussian μ (bivarCov σ₁ σ₂ ρ)).map (qOneBounded σ₁ σ₂ ρ μ) =
      ((gaussianReal 0 1).map (branchB (μ 0 / σ₁))) ∗ chiSquaredMeasure 1 := by
  have hcomp : qOneBounded σ₁ σ₂ ρ μ =
      (fun p : ℝ × ℝ ↦ branchB (μ 0 / σ₁) p.1 + p.2 ^ 2) ∘
        fun x ↦ (coordV σ₁ μ x, coordU σ₁ σ₂ ρ μ x) := by
    ext x; simp only [Function.comp_apply]
    rw [qOneBounded_eq_add_branchB hσ₁ hσ₂ hρ μ x, add_comm]
  have hm_sum : Measurable (fun p : ℝ × ℝ ↦ branchB (μ 0 / σ₁) p.1 + p.2 ^ 2) :=
    ((measurable_branchB (μ 0 / σ₁)).comp measurable_fst).add (measurable_snd.pow_const 2)
  have hm_pair : Measurable (fun x ↦ (coordV σ₁ μ x, coordU σ₁ σ₂ ρ μ x)) :=
    (measurable_coordV σ₁ μ).prodMk (measurable_coordU σ₁ σ₂ ρ μ)
  rw [hcomp, ← Measure.map_map hm_sum hm_pair, map_coordVU hσ₁ hσ₂ hρ μ,
    map_prod_add_eq_conv (measurable_branchB (μ 0 / σ₁))
      (by fun_prop : Measurable fun u : ℝ ↦ u ^ 2),
    gaussianReal_map_sq]

/-- Convolution CDF `∫ F_{χ²_1}(t - B_δ(v)) φ(v) dv` of `qOneBounded` at standardized boundary
distance `δ = μ 0 / σ₁`. -/
def bivarOneBoundedCDF (δ t : ℝ) : ℝ :=
  ∫ v : ℝ, cdf (chiSquaredMeasure 1) (t - branchB δ v) * gaussianPDFReal 0 1 v

theorem bivarOneBoundedCDF_def : bivarOneBoundedCDF = fun δ t : ℝ ↦
    ∫ v : ℝ, cdf (chiSquaredMeasure 1) (t - branchB δ v) * gaussianPDFReal 0 1 v := by rfl

@[simp] theorem bivarOneBoundedCDF_apply (δ t : ℝ) : bivarOneBoundedCDF δ t =
    ∫ v : ℝ, cdf (chiSquaredMeasure 1) (t - branchB δ v) * gaussianPDFReal 0 1 v := by rfl

private lemma integrable_bivarOneBoundedCDF_integrand (δ t : ℝ) :
    Integrable (fun v : ℝ ↦
      cdf (chiSquaredMeasure 1) (t - branchB δ v) * gaussianPDFReal 0 1 v) := by
  refine (integrable_gaussianPDFReal 0 1).mono' ?_ (Filter.Eventually.of_forall fun v ↦ ?_)
  · exact (((monotone_cdf (chiSquaredMeasure 1)).measurable.comp
      (measurable_const.sub (measurable_branchB δ))).mul
        (measurable_gaussianPDFReal 0 1)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (mul_nonneg (cdf_nonneg _ _) (gaussianPDFReal_nonneg 0 1 v))]
    exact mul_le_of_le_one_left (gaussianPDFReal_nonneg 0 1 v) (cdf_le_one _ _)

theorem cdf_conv_map_branchB_eq_bivarOneBoundedCDF (δ t : ℝ) :
    cdf (((gaussianReal 0 1).map (branchB δ)) ∗ chiSquaredMeasure 1) t =
      bivarOneBoundedCDF δ t := by
  have : IsProbabilityMeasure ((gaussianReal 0 1).map (branchB δ)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_branchB δ).aemeasurable).mpr inferInstance
  have := isProbabilityMeasure_chiSquaredMeasure zero_le_one
  have hmeas : AEStronglyMeasurable (fun y : ℝ ↦ cdf (chiSquaredMeasure 1) (t - y))
      ((gaussianReal 0 1).map (branchB δ)) :=
    ((monotone_cdf (chiSquaredMeasure 1)).measurable.comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable
  rw [Measure.cdf_conv,
    integral_map (f := fun y : ℝ ↦ cdf (chiSquaredMeasure 1) (t - y))
      (measurable_branchB δ).aemeasurable hmeas,
    integral_gaussianReal_eq_integral_smul one_ne_zero, bivarOneBoundedCDF_apply]
  exact integral_congr_ae (Filter.Eventually.of_forall fun v ↦ by
    dsimp only; rw [smul_eq_mul, mul_comm])

/-- Exact CDF of `qOneBounded σ₁ σ₂ ρ μ` under `multivariateGaussian μ (bivarCov σ₁ σ₂ ρ)`. -/
theorem cdf_qOneBounded_eq_bivarOneBoundedCDF {σ₁ σ₂ ρ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hρ : |ρ| < 1) (μ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    cdf ((multivariateGaussian μ (bivarCov σ₁ σ₂ ρ)).map (qOneBounded σ₁ σ₂ ρ μ)) t =
      bivarOneBoundedCDF (μ 0 / σ₁) t := by
  rw [map_qOneBounded_eq_conv hσ₁ hσ₂ hρ μ, cdf_conv_map_branchB_eq_bivarOneBoundedCDF]

/-- Branch-split interval-integral representation of `bivarOneBoundedCDF δ t` for `0 < δ` and
`0 ≤ t`. -/
theorem bivarOneBoundedCDF_eq_branch_split {δ t : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t) :
    bivarOneBoundedCDF δ t =
      (∫ v in max (-δ) (-√t)..√t,
        cdf (chiSquaredMeasure 1) (t - v ^ 2) * gaussianPDFReal 0 1 v) +
      (if δ ^ 2 ≤ t then
        ∫ v in (-(t + δ ^ 2) / (2 * δ))..(-δ),
          cdf (chiSquaredMeasure 1) (t + δ ^ 2 + 2 * δ * v) * gaussianPDFReal 0 1 v
      else 0) := by
  let g : ℝ → ℝ := fun v ↦ cdf (chiSquaredMeasure 1) (t - branchB δ v) * gaussianPDFReal 0 1 v
  let f₁ : ℝ → ℝ := fun v ↦ cdf (chiSquaredMeasure 1) (t - v ^ 2) * gaussianPDFReal 0 1 v
  let f₂ : ℝ → ℝ := fun v ↦
    cdf (chiSquaredMeasure 1) (t + δ ^ 2 + 2 * δ * v) * gaussianPDFReal 0 1 v
  rw [bivarOneBoundedCDF_apply,
    ← integral_add_compl (s := Set.Ioi (-δ)) measurableSet_Ioi
      (integrable_bivarOneBoundedCDF_integrand δ t),
    compl_Ioi]
  congr 1
  · have hcongr₁ : ∫ v in Set.Ioi (-δ), g v = ∫ v in Set.Ioi (-δ), f₁ v :=
      setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ by
        simp only [g, f₁, branchB_of_gt (mem_Ioi.mp hv)]
    have ha_le : max (-δ) (-√t) ≤ √t :=
      max_le (by linarith [Real.sqrt_nonneg t]) (by linarith [Real.sqrt_nonneg t])
    have hsub₁ : Set.Ioc (max (-δ) (-√t)) √t ⊆ Set.Ioi (-δ) := fun v hv ↦
      lt_of_le_of_lt (le_max_left (-δ) (-√t)) hv.1
    rw [hcongr₁, intervalIntegral.integral_of_le ha_le]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hsub₁ fun v hv ↦ ?_
    have hv_gt : -δ < v := hv.1
    have hv_not : ¬(max (-δ) (-√t) < v ∧ v ≤ √t) := hv.2
    have htsq : t - v ^ 2 ≤ 0 := by
      by_cases hleft : max (-δ) (-√t) < v
      · have hv_gt_sqrt : √t < v := not_le.mp fun hle ↦ hv_not ⟨hleft, hle⟩
        have hsq : (√t) ^ 2 < v ^ 2 := sq_lt_sq' (by linarith [Real.sqrt_nonneg t]) hv_gt_sqrt
        rw [Real.sq_sqrt ht] at hsq; linarith
      · have hv_le_max : v ≤ max (-δ) (-√t) := not_lt.mp hleft
        have hv_le_neg : v ≤ -√t := by
          rcases max_choice (-δ) (-√t) with hmax | hmax <;> rw [hmax] at hv_le_max
          · exfalso; linarith
          · exact hv_le_max
        have hsq : (√t) ^ 2 ≤ (-v) ^ 2 :=
          sq_le_sq' (by linarith [Real.sqrt_nonneg t]) (by linarith)
        rw [Real.sq_sqrt ht, neg_sq] at hsq; linarith
    simp only [f₁, cdf_chiSquaredMeasure_one_of_nonpos htsq, zero_mul]
  · have hcongr₂ : ∫ v in Set.Iic (-δ), g v = ∫ v in Set.Iic (-δ), f₂ v :=
      setIntegral_congr_fun measurableSet_Iic fun v hv ↦ by
        simp only [g, f₂, branchB_of_le (mem_Iic.mp hv)]; congr 2; ring
    rw [hcongr₂]
    by_cases htd : δ ^ 2 ≤ t
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd htd h]
      have hb_le : -(t + δ ^ 2) / (2 * δ) ≤ -δ := by
        rw [div_le_iff₀ (by positivity)]; nlinarith
      have hsub₂ : Set.Ioc (-(t + δ ^ 2) / (2 * δ)) (-δ) ⊆ Set.Iic (-δ) := fun v hv ↦ hv.2
      rw [intervalIntegral.integral_of_le hb_le]
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Iic hsub₂
        fun v hv ↦ ?_
      have hv_le_b : v ≤ -(t + δ ^ 2) / (2 * δ) := not_lt.mp fun hlt ↦ hv.2 ⟨hlt, hv.1⟩
      have hmul : 2 * δ * v ≤ -(t + δ ^ 2) := by
        have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * δ)).mp hv_le_b; linarith
      have harg : t + δ ^ 2 + 2 * δ * v ≤ 0 := by linarith
      simp only [f₂, cdf_chiSquaredMeasure_one_of_nonpos harg, zero_mul]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h htd]
      have hlt : t < δ ^ 2 := not_le.mp htd
      have hzero : ∫ v in Set.Iic (-δ), f₂ v = ∫ _v in Set.Iic (-δ), (0 : ℝ) :=
        setIntegral_congr_fun measurableSet_Iic fun v hv ↦ by
          have hvle : v ≤ -δ := mem_Iic.mp hv
          simp only [f₂, cdf_chiSquaredMeasure_one_of_nonpos
            (by nlinarith : t + δ ^ 2 + 2 * δ * v ≤ 0), zero_mul]
      rw [hzero, integral_zero]

private lemma isProbabilityMeasure_half_chiOne_add_two :
    IsProbabilityMeasure
      ((1 / 2 : ℝ≥0) • chiSquaredMeasure 1 + (1 / 2 : ℝ≥0) • chiSquaredMeasure 2) := by
  have := isProbabilityMeasure_chiSquaredMeasure zero_le_one
  have := isProbabilityMeasure_chiSquaredMeasure (by norm_num : (0 : ℝ) ≤ 2)
  refine ⟨?_⟩
  simp only [add_apply, smul_apply, measure_univ, ENNReal.smul_def, smul_eq_mul, mul_one,
    ← ENNReal.coe_add]
  norm_num

/-- Exact measure-level Self–Liang (1987) Case 6 boundary law at `δ = 0`:
`((gaussianReal 0 1).map (branchB 0)) ∗ χ²_1 = (1 / 2) • χ²_1 + (1 / 2) • χ²_2`. -/
theorem conv_map_branchB_zero :
    ((gaussianReal 0 1).map (branchB 0)) ∗ chiSquaredMeasure 1 =
      (1 / 2 : ℝ≥0) • chiSquaredMeasure 1 + (1 / 2 : ℝ≥0) • chiSquaredMeasure 2 := by
  have hb0 : (gaussianReal 0 1).map (branchB 0) =
      (1 / 2 : ℝ≥0) • chiSquaredMeasure 0 + (1 / 2 : ℝ≥0) • chiSquaredMeasure 1 := by
    simpa only [zero_div] using
      (map_qOneDim_eq_map_branchB 0 zero_lt_one).symm.trans (map_qOneDim_boundary zero_lt_one)
  have := isProbabilityMeasure_chiSquaredMeasure (le_rfl : (0 : ℝ) ≤ 0)
  have := isProbabilityMeasure_chiSquaredMeasure zero_le_one
  rw [hb0, ENNReal.smul_def, ENNReal.smul_def, Measure.add_conv, Measure.conv_smul_left,
    Measure.conv_smul_left, chiSquaredMeasure_conv_chiSquaredMeasure le_rfl zero_le_one,
    chiSquaredMeasure_conv_chiSquaredMeasure zero_le_one zero_le_one, zero_add,
    show (1 : ℝ) + 1 = 2 by norm_num, ← ENNReal.smul_def, ← ENNReal.smul_def]

/-- Boundary limit `δ = 0` (Self & Liang 1987, Case 6): `bivarOneBoundedCDF 0 t` reduces to the
`50:50` chi-bar-square mixture `(1 / 2) F_{χ²_1}(t) + (1 / 2) F_{χ²_2}(t)`. -/
theorem bivarOneBoundedCDF_zero (t : ℝ) :
    bivarOneBoundedCDF 0 t =
      (1 / 2 : ℝ) * cdf (chiSquaredMeasure 1) t +
        (1 / 2 : ℝ) * cdf (chiSquaredMeasure 2) t := by
  have := isProbabilityMeasure_half_chiOne_add_two
  have := isProbabilityMeasure_chiSquaredMeasure zero_le_one
  have := isProbabilityMeasure_chiSquaredMeasure (by norm_num : (0 : ℝ) ≤ 2)
  rw [← cdf_conv_map_branchB_eq_bivarOneBoundedCDF 0 t, conv_map_branchB_zero, cdf_eq_real,
    measureReal_def, add_apply, smul_apply, smul_apply, ENNReal.smul_def, ENNReal.smul_def,
    smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _))
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ← measureReal_def,
    ← measureReal_def, ← cdf_eq_real, ← cdf_eq_real]
  push_cast; ring

private lemma cdf_chiSquaredMeasure_two_eq_integral (t : ℝ) :
    cdf (chiSquaredMeasure 2) t =
      ∫ v : ℝ, cdf (chiSquaredMeasure 1) (t - v ^ 2) * gaussianPDFReal 0 1 v := by
  have := isProbabilityMeasure_chiSquaredMeasure zero_le_one
  have hsq_meas : Measurable fun v : ℝ ↦ v ^ 2 := by fun_prop
  have h2 : chiSquaredMeasure 2 =
      ((gaussianReal 0 1).map (fun v : ℝ ↦ v ^ 2)) ∗ chiSquaredMeasure 1 := by
    rw [gaussianReal_map_sq, chiSquaredMeasure_conv_chiSquaredMeasure zero_le_one zero_le_one]
    norm_num
  have : IsProbabilityMeasure ((gaussianReal 0 1).map (fun v : ℝ ↦ v ^ 2)) :=
    (Measure.isProbabilityMeasure_map_iff hsq_meas.aemeasurable).mpr inferInstance
  have hmeas : AEStronglyMeasurable (fun y : ℝ ↦ cdf (chiSquaredMeasure 1) (t - y))
      ((gaussianReal 0 1).map (fun v : ℝ ↦ v ^ 2)) :=
    ((monotone_cdf (chiSquaredMeasure 1)).measurable.comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable
  rw [h2, Measure.cdf_conv,
    integral_map (f := fun y : ℝ ↦ cdf (chiSquaredMeasure 1) (t - y)) hsq_meas.aemeasurable hmeas,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  exact integral_congr_ae (Filter.Eventually.of_forall fun v ↦ by
    dsimp only; rw [smul_eq_mul, mul_comm])

/-- Deep interior limit `δ → ∞` (Wilks' theorem): `bivarOneBoundedCDF δ t` converges to
`cdf (chiSquaredMeasure 2) t`. -/
theorem tendsto_bivarOneBoundedCDF_atTop (t : ℝ) :
    Filter.Tendsto (fun δ ↦ bivarOneBoundedCDF δ t) Filter.atTop
      (nhds (cdf (chiSquaredMeasure 2) t)) := by
  simp_rw [bivarOneBoundedCDF_apply]
  rw [cdf_chiSquaredMeasure_two_eq_integral t]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (gaussianPDFReal 0 1) ?_ ?_ (integrable_gaussianPDFReal 0 1) ?_
  · exact Filter.Eventually.of_forall fun δ ↦
      (((monotone_cdf (chiSquaredMeasure 1)).measurable.comp
        (measurable_const.sub (measurable_branchB δ))).mul
          (measurable_gaussianPDFReal 0 1)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun δ ↦ Filter.Eventually.of_forall fun v ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (cdf_nonneg _ _) (gaussianPDFReal_nonneg 0 1 v))]
      exact mul_le_of_le_one_left (gaussianPDFReal_nonneg 0 1 v) (cdf_le_one _ _)
  · exact Filter.Eventually.of_forall fun v ↦
      tendsto_const_nhds.congr' <| Filter.eventually_atTop.mpr ⟨-v + 1, fun δ hδ ↦ by
        dsimp only; rw [branchB_of_gt (by linarith : -δ < v)]⟩

end Papers.arxiv_2610_28235
