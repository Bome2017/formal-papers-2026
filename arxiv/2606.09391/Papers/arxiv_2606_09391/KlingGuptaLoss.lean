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

public import PaperLib.Statistics.Estimation.Elicitability.Basic
public import PaperLib.Statistics.DecisionTheory.ErrorMetrics.Basic

import Mathlib.Probability.Independence.Integrable
import Mathlib.Probability.StrongLaw
import TauCeti.Probability.Density

/-!
# Kling--Gupta Loss, Nash--Sutcliffe Efficiency, and Extremum Estimation Foundations

Loss-function, efficiency-metric, and extremum-estimation foundations for Kling--Gupta linear
regression on finite real sample vectors `ι → ℝ` and Borel probability measures on `ℝ`:

1. **Squared error loss, sample average loss, and MSE decompositions**:
   `squaredErrorLoss`, `sampleAvgLoss`, and `sampleMSEVec`, bridges to `Statistics.sampleMSE` and
   `Statistics.residualSumSquares`, quadratic scaling homogeneity, and finite-sample moment,
   bias--variance--covariance, bias--variance--correlation, and constant-mean decompositions.
2. **Nash--Sutcliffe efficiency**: `nashSutcliffeEfficiency`, bridge to
   `Statistics.varianceAccountedFor`, sharp upper bound `≤ 1` and attainment characterization,
   climatology benchmark `= 0`, constant-predictor nonpositivity, degree-zero homogeneity for all
   nonzero scalars `c ≠ 0`, and monotonic ranking / extremum-estimation equivalence with
   `sampleMSEVec`.
3. **Measure-level consistency of loss functions and sample-mean $M$-estimation**:
   `IsConsistentLoss` and `IsStrictlyConsistentLoss`, density bridges to `Statistics.IsConsistent`
   and `Statistics.IsStrictlyConsistent`, strict consistency of `squaredErrorLoss` for the
   expectation functional on square-integrable probability measures, finite-sample Steiner
   optimality of `sampleMean`, and consistency in probability of the sample mean for pairwise
   independent identically distributed integrable observations.
4. **Euclidean Cauchy--Schwarz equality and Kling--Gupta efficiency / loss**:
   `abs_sum_mul_le_sqrt_sum_sq_mul`, `abs_sum_mul_eq_sqrt_sum_sq_mul_iff`,
   `dotProduct_eq_sqrt_sum_sq_mul_iff`, `empiricalCorrelation_eq_one_iff`, non-squared components
   `kgeBiasComp`, `kgeVarComp`, and `kgeCorrComp`, `klingGuptaLoss` and `klingGuptaEfficiency`,
   bijective quadratic/square-root inversion, ranking and optimization equivalence, matched-moment
   uncorrelated benchmark (`L_KG = 1`, `KGE = 0`), degree-zero homogeneity for all `c ≠ 0`,
   constant-prediction domain exclusion, uniqueness of the global minimizer `z = y` on
   `{z | 0 < sampleVariance z}`, and `Fin 3 → ℝ` benchmark and guard-sharpness witnesses.

## Main declarations

- `squaredErrorLoss`, `sampleAvgLoss`, `sampleMSEVec`: pointwise squared error, empirical average
  loss, and vector MSE.
- `sampleMSEVec_eq_mean_sq_add_var`, `sampleMSEVec_eq_bias_sq_add_var_sub_cov`,
  `sampleMSEVec_eq_bias_sq_add_var_sub_corr`, `sampleMSEVec_const_sampleMean`: finite-sample MSE
  moment decompositions.
- `nashSutcliffeEfficiency`, `nashSutcliffeEfficiency_eq_varianceAccountedFor`,
  `nashSutcliffeEfficiency_const_mul`, `nashSutcliffeEfficiency_le_iff_sampleMSEVec_ge`,
  `isMaxOn_nashSutcliffeEfficiency_iff_isMinOn_sampleMSEVec`: Nash--Sutcliffe skill score,
  degree-zero homogeneity, and MSE optimization equivalence.
- `IsConsistentLoss`, `IsStrictlyConsistentLoss`,
  `isStrictlyConsistentLoss_image_withDensity_iff`,
  `isStrictlyConsistentLoss_squaredErrorLoss_mean`: measure-level loss consistency and strict
  consistency of squared error for the mean.
- `sampleMSEVec_const_eq_sampleVariance_add`, `isMinOn_sampleMSEVec_const_iff`,
  `isMinOn_sampleMSEVec_const_eq_sampleMean_iff`, `ae_tendsto_sampleMean_of_iid`,
  `tendstoInMeasure_sampleMean_of_iid`: finite-sample optimality and asymptotic consistency in
  probability of the sample-mean $M$-estimator.
- `dotProduct_eq_sqrt_sum_sq_mul_iff`, `empiricalCorrelation_eq_one_iff`: positive-scalar Euclidean
  Cauchy--Schwarz and unit-correlation characterizations.
- `kgeBiasComp`, `kgeVarComp`, `kgeCorrComp`, `klingGuptaLoss`, `klingGuptaEfficiency`:
  Kling--Gupta components, loss, and efficiency, together with `klingGuptaLoss_const_mul`,
  `klingGuptaLoss_eq_zero_iff`, `klingGuptaEfficiency_eq_one_iff`,
  `isMinOn_klingGuptaLoss_iff_eq`, and `isMaxOn_klingGuptaEfficiency_iff_eq`.

## Source correspondence

From `main.tex` (`arXiv:2606.09391`):

- : `eq:squared_error_loss` (`squaredErrorLoss`),
  `eq:mean_squared_error` (`sampleMSEVec`), `eq:Nash_Sutcliffe_Efficiency`
  (`nashSutcliffeEfficiency`), `eq:kge` (`klingGuptaEfficiency`).
- : `eq:consistency_definition`
  (`IsConsistentLoss`, `IsStrictlyConsistentLoss`,
  `isStrictlyConsistentLoss_squaredErrorLoss_mean`), `eq:sample_average_loss` (`sampleAvgLoss`).
- : `eq:extremum_estimator`, `eq:scalar_M_estimator`, and
  sample-mean $M$-estimator optimality and consistency (`sampleMSEVec_const_eq_sampleVariance_add`,
  `isMinOn_sampleMSEVec_const_iff`, `isMinOn_sampleMSEVec_const_eq_sampleMean_iff`,
  `tendstoInMeasure_sampleMean_of_iid`).
- : `nashSutcliffeEfficiency_le_one`,
  `nashSutcliffeEfficiency_eq_one_iff`, `nashSutcliffeEfficiency_const_sampleMean`,
  `nashSutcliffeEfficiency_const_le_zero`, `nashSutcliffeEfficiency_const_mul`,
  `nashSutcliffeEfficiency_le_iff_sampleMSEVec_ge`,
  `isMaxOn_nashSutcliffeEfficiency_iff_isMinOn_sampleMSEVec`.
- : `eq:Kling_Gupta_loss` (`klingGuptaLoss`),
  `eq:KGE_LKG_relation` (`klingGuptaLoss_eq_one_sub_klingGuptaEfficiency_sq`,
  `klingGuptaEfficiency_eq_one_sub_sqrt`), matched-moment uncorrelated benchmark
  (`klingGuptaLoss_of_uncorrelated_matched_moments`,
  `klingGuptaEfficiency_of_uncorrelated_matched_moments`), degree-zero homogeneity
  (`klingGuptaLoss_const_mul`, `klingGuptaEfficiency_const_mul`), and constant-predictor domain
  violation (`not_sampleStdDev_const_ne_zero`, `klingGuptaLoss_const_left`).
- : `kgeBiasComp`, `kgeVarComp`, `kgeCorrComp`.
- : `eq:MSE_general_1` (`sampleMSEVec_eq_mean_sq_add_var`),
  `eq:MSE_general_2` (`sampleMSEVec_eq_bias_sq_add_var_sub_cov`,
  `sampleMSEVec_eq_bias_sq_add_var_sub_corr`), `eq:MSE_constant_x_n`
  (`sampleMSEVec_const_sampleMean`), `eq:sample_mean_convergence` (`ae_tendsto_sampleMean_of_iid`),
  `eq:Cauchy_Schwarz_inequality` (`abs_sum_mul_le_sqrt_sum_sq_mul`,
  `abs_sum_mul_eq_sqrt_sum_sq_mul_iff`), and `eq:Cauchy_Schwarz_equality_condition`
  (`dotProduct_eq_sqrt_sum_sq_mul_iff`).
- : `eq:cor_equality_KG_minima_unique` (`empiricalCorrelation_eq_one_iff`),
  `eq:sigma_equality_KG_minima_unique`, `klingGuptaLoss_eq_zero_iff`,
  `klingGuptaEfficiency_eq_one_iff`, `isMinOn_klingGuptaLoss_iff_eq`, and
  `isMaxOn_klingGuptaEfficiency_iff_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_09391

open MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

/-! ### Squared Error Loss, Sample Average Loss, and Finite-Sample MSE Decompositions -/

section SquaredErrorAndMSE

/-- Pointwise squared error loss $L_{\mathrm{SE}}(z, y) = (z - y)^2$ between a scalar prediction
`z` and a realized target `y`. -/
def squaredErrorLoss (z y : ℝ) : ℝ :=
  (z - y) ^ 2

lemma squaredErrorLoss_def (z y : ℝ) :
    squaredErrorLoss z y = (z - y) ^ 2 := by rfl

@[simp, grind =]
lemma squaredErrorLoss_apply (z y : ℝ) :
    squaredErrorLoss z y = (z - y) ^ 2 := by rfl

/-- Nonnegativity of `squaredErrorLoss`. -/
theorem squaredErrorLoss_nonneg (z y : ℝ) : 0 ≤ squaredErrorLoss z y :=
  sq_nonneg (z - y)

/-- `squaredErrorLoss z y = 0` holds if and only if `z = y`. -/
theorem squaredErrorLoss_eq_zero_iff {z y : ℝ} :
    squaredErrorLoss z y = 0 ↔ z = y := by
  rw [squaredErrorLoss_apply, sq_eq_zero_iff, sub_eq_zero]

section FiniteSample

open PaperLib

variable {ι : Type*} [Fintype ι]

/-- Empirical sample average loss $|\iota|^{-1} \sum_{i \in \iota} L(z_i, y_i)$ of a pointwise loss
`L : ℝ → ℝ → ℝ` over a finite index type `ι` (totalized to `0` when `ι` is empty). -/
noncomputable def sampleAvgLoss (L : ℝ → ℝ → ℝ) (z y : ι → ℝ) : ℝ :=
  (∑ i, L (z i) (y i)) / (Fintype.card ι : ℝ)

lemma sampleAvgLoss_def (L : ℝ → ℝ → ℝ) (z y : ι → ℝ) :
    sampleAvgLoss L z y = (∑ i, L (z i) (y i)) / (Fintype.card ι : ℝ) := by rfl

@[simp, grind =]
lemma sampleAvgLoss_apply (L : ℝ → ℝ → ℝ) (z y : ι → ℝ) :
    sampleAvgLoss L z y = (∑ i, L (z i) (y i)) / (Fintype.card ι : ℝ) := by rfl

/-- Finite-sample mean squared error $\mathrm{MSE}(z, y) = |\iota|^{-1} \sum_i (z_i - y_i)^2$,
defined as the empirical sample average of `squaredErrorLoss`. -/
noncomputable def sampleMSEVec (z y : ι → ℝ) : ℝ :=
  sampleAvgLoss squaredErrorLoss z y

lemma sampleMSEVec_def (z y : ι → ℝ) :
    sampleMSEVec z y = sampleAvgLoss squaredErrorLoss z y := by rfl

@[simp, grind =]
lemma sampleMSEVec_apply (z y : ι → ℝ) :
    sampleMSEVec z y = (∑ i, (z i - y i) ^ 2) / (Fintype.card ι : ℝ) := by rfl

/-- Exact bridge identifying `sampleMSEVec z y` with `Statistics.sampleMSE Finset.univ z y`. -/
theorem sampleMSEVec_eq_sampleMSE (z y : ι → ℝ) :
    sampleMSEVec z y = Statistics.sampleMSE Finset.univ z y := by
  rw [sampleMSEVec_apply, Statistics.sampleMSE_apply, Finset.card_univ]

/-- Exact bridge expressing `sampleMSEVec z y` as `Statistics.residualSumSquares z y` divided by the
sample size `Fintype.card ι`. -/
theorem sampleMSEVec_eq_residualSumSquares_div (z y : ι → ℝ) :
    sampleMSEVec z y = Statistics.residualSumSquares z y / (Fintype.card ι : ℝ) := by
  rw [sampleMSEVec_eq_sampleMSE, Statistics.sampleMSE_univ_eq_residualSumSquares_div]

/-- Nonnegativity of `sampleMSEVec`. -/
theorem sampleMSEVec_nonneg (z y : ι → ℝ) : 0 ≤ sampleMSEVec z y := by
  rw [sampleMSEVec_eq_sampleMSE]
  exact Statistics.sampleMSE_nonneg Finset.univ z y

/-- Self-vanishing of `sampleMSEVec`. -/
theorem sampleMSEVec_self (z : ι → ℝ) : sampleMSEVec z z = 0 := by
  simp

/-- Symmetry of `sampleMSEVec` in predictions and targets. -/
theorem sampleMSEVec_symm (z y : ι → ℝ) : sampleMSEVec z y = sampleMSEVec y z := by
  rw [sampleMSEVec_eq_sampleMSE, sampleMSEVec_eq_sampleMSE, Statistics.sampleMSE_symm]

/-- On a nonempty finite index type, `sampleMSEVec z y = 0` holds if and only if `z = y`. -/
theorem sampleMSEVec_eq_zero_iff [Nonempty ι] {z y : ι → ℝ} :
    sampleMSEVec z y = 0 ↔ z = y := by
  rw [sampleMSEVec_eq_sampleMSE, Statistics.sampleMSE_eq_zero_iff Finset.univ_nonempty]
  exact ⟨fun h ↦ funext fun i ↦ h i (Finset.mem_univ i), fun h i _ ↦ congrFun h i⟩

/-- Degree-two scalar homogeneity of `sampleMSEVec` under coordinatewise multiplication. -/
theorem sampleMSEVec_const_mul (c : ℝ) (z y : ι → ℝ) :
    sampleMSEVec (fun i ↦ c * z i) (fun i ↦ c * y i) = c ^ 2 * sampleMSEVec z y := by
  have h : ∀ u v : ι → ℝ, sampleMSEVec u v = PaperLib.Statistics.sampleMSE Finset.univ u v :=
    fun u v ↦ by rw [sampleMSEVec_apply, PaperLib.Statistics.sampleMSE_apply, Finset.card_univ]
  rw [h, h]
  exact PaperLib.Statistics.sampleMSE_const_mul c Finset.univ z y

/-- Degree-two scalar homogeneity of `sampleMSEVec` under scalar action `•`. -/
theorem sampleMSEVec_smul (c : ℝ) (z y : ι → ℝ) :
    sampleMSEVec (c • z) (c • y) = c ^ 2 * sampleMSEVec z y :=
  sampleMSEVec_const_mul c z y

private lemma sum_sq_div_card_eq_sampleMean_sq_add_sampleVariance [Nonempty ι] (x : ι → ℝ) :
    (∑ i, x i ^ 2) / (Fintype.card ι : ℝ) = sampleMean x ^ 2 + sampleVariance x := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum : ∑ i, x i = (Fintype.card ι : ℝ) * sampleMean x := by
    rw [sampleMean_apply, mul_div_cancel₀ _ hn]
  rw [sampleVariance_def, sampleCentralMoment_def]
  have hexp : ∑ i, (x i - sampleMean x) ^ 2 =
      (∑ i, x i ^ 2) - 2 * sampleMean x * (∑ i, x i) +
        (Fintype.card ι : ℝ) * sampleMean x ^ 2 := by
    have hpt : ∀ i, (x i - sampleMean x) ^ 2 =
        x i ^ 2 - 2 * sampleMean x * x i + sampleMean x ^ 2 := fun _ ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hexp, hsum]
  field_simp [hn]
  ring

private lemma sampleCovariance_eq_sum_mul_div_sub [Nonempty ι] (x y : ι → ℝ) :
    sampleCovariance x y =
      (∑ i, x i * y i) / (Fintype.card ι : ℝ) - sampleMean x * sampleMean y := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hx : ∑ i, x i = (Fintype.card ι : ℝ) * sampleMean x := by
    rw [sampleMean_apply, mul_div_cancel₀ _ hn]
  have hy : ∑ i, y i = (Fintype.card ι : ℝ) * sampleMean y := by
    rw [sampleMean_apply, mul_div_cancel₀ _ hn]
  rw [sampleCovariance_def]
  have hexp : ∑ i, (x i - sampleMean x) * (y i - sampleMean y) =
      (∑ i, x i * y i) - sampleMean x * (∑ i, y i) - sampleMean y * (∑ i, x i) +
        (Fintype.card ι : ℝ) * (sampleMean x * sampleMean y) := by
    have hpt : ∀ i, (x i - sampleMean x) * (y i - sampleMean y) =
        x i * y i - sampleMean x * y i - sampleMean y * x i +
          sampleMean x * sampleMean y := fun _ ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  rw [hexp, hx, hy]
  field_simp [hn]
  ring

/-- Raw second-moment and inner-product decomposition of `sampleMSEVec` on a nonempty sample:
$\mathrm{MSE}(x, y) = \mu(x)^2 + \mu(y)^2 + \sigma^2(x) + \sigma^2(y) - \frac{2}{n}\sum_i x_i y_i$.
-/
theorem sampleMSEVec_eq_mean_sq_add_var [Nonempty ι] (x y : ι → ℝ) :
    sampleMSEVec x y =
      sampleMean x ^ 2 + sampleMean y ^ 2 + sampleVariance x + sampleVariance y -
        2 * (∑ i, x i * y i) / (Fintype.card ι : ℝ) := by
  rw [sampleMSEVec_apply]
  have hexp : (∑ i, (x i - y i) ^ 2) / (Fintype.card ι : ℝ) =
      (∑ i, x i ^ 2) / (Fintype.card ι : ℝ) + (∑ i, y i ^ 2) / (Fintype.card ι : ℝ) -
        2 * (∑ i, x i * y i) / (Fintype.card ι : ℝ) := by
    have hpt : ∀ i, (x i - y i) ^ 2 = x i ^ 2 + y i ^ 2 - 2 * (x i * y i) := fun _ ↦ by ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  rw [hexp, sum_sq_div_card_eq_sampleMean_sq_add_sampleVariance x,
    sum_sq_div_card_eq_sampleMean_sq_add_sampleVariance y]
  ring

/-- Bias--variance--covariance decomposition of `sampleMSEVec` on a nonempty sample:
$\mathrm{MSE}(x, y) = (\mu(x) - \mu(y))^2 + \sigma^2(x) + \sigma^2(y) - 2\,\mathrm{Cov}_n(x, y)$. -/
theorem sampleMSEVec_eq_bias_sq_add_var_sub_cov [Nonempty ι] (x y : ι → ℝ) :
    sampleMSEVec x y =
      (sampleMean x - sampleMean y) ^ 2 + sampleVariance x + sampleVariance y -
        2 * sampleCovariance x y := by
  rw [sampleMSEVec_eq_mean_sq_add_var, sampleCovariance_eq_sum_mul_div_sub]
  ring

/-- Bias--variance--correlation decomposition of `sampleMSEVec` for nonconstant vectors: when
`0 < sampleVariance x` and `0 < sampleVariance y`,
$\mathrm{MSE}(x, y) = (\mu(x) - \mu(y))^2 + \sigma^2(x) + \sigma^2(y)$
$- 2\rho(x, y)\sigma(x)\sigma(y)$. -/
theorem sampleMSEVec_eq_bias_sq_add_var_sub_corr {x y : ι → ℝ}
    (hx : 0 < sampleVariance x) (hy : 0 < sampleVariance y) :
    sampleMSEVec x y =
      (sampleMean x - sampleMean y) ^ 2 + sampleVariance x + sampleVariance y -
        2 * empiricalCorrelation x y * sampleStdDev x * sampleStdDev y := by
  have : Nonempty ι := nonempty_of_sampleVariance_pos hx
  have hσx : 0 < sampleStdDev x := (sampleStdDev_pos_iff_sampleVariance_pos x).mpr hx
  have hσy : 0 < sampleStdDev y := (sampleStdDev_pos_iff_sampleVariance_pos y).mpr hy
  rw [sampleMSEVec_eq_bias_sq_add_var_sub_cov, empiricalCorrelation_def]
  have hmul : 2 * (sampleCovariance x y / (sampleStdDev x * sampleStdDev y)) *
      sampleStdDev x * sampleStdDev y = 2 * sampleCovariance x y := by
    field_simp [hσx.ne', hσy.ne']
  rw [hmul]

/-- The MSE of the constant sample-mean climatology `fun _ ↦ sampleMean y` against `y` equals
`sampleVariance y`. -/
theorem sampleMSEVec_const_sampleMean (y : ι → ℝ) :
    sampleMSEVec (fun _ ↦ sampleMean y) y = sampleVariance y := by
  rw [sampleMSEVec_symm, sampleMSEVec_apply, sampleVariance_def, sampleCentralMoment_def]

end FiniteSample

end SquaredErrorAndMSE

/-! ### Nash--Sutcliffe Efficiency -/

section NashSutcliffeEfficiency

variable {ι : Type*} [Fintype ι]

/-- Nash--Sutcliffe efficiency
$\mathrm{NSE}(z, y) = 1 - \mathrm{MSE}(z, y) / \mathrm{MSE}(\mu(y)\mathbf{1}, y)$ normalizing the
mean squared error by the MSE of the constant sample-mean climatology. -/
noncomputable def nashSutcliffeEfficiency (z y : ι → ℝ) : ℝ :=
  1 - sampleMSEVec z y / sampleMSEVec (fun _ ↦ sampleMean y) y

lemma nashSutcliffeEfficiency_def (z y : ι → ℝ) :
    nashSutcliffeEfficiency z y =
      1 - sampleMSEVec z y / sampleMSEVec (fun _ ↦ sampleMean y) y := by rfl

/-- Variance-normalized form $\mathrm{NSE}(z, y) = 1 - \mathrm{MSE}(z, y) / \sigma^2(y)$. -/
theorem nashSutcliffeEfficiency_eq_one_sub_div_sampleVariance (z y : ι → ℝ) :
    nashSutcliffeEfficiency z y = 1 - sampleMSEVec z y / sampleVariance y := by
  rw [nashSutcliffeEfficiency_def, sampleMSEVec_const_sampleMean]

/-- On a nonempty finite index type, `nashSutcliffeEfficiency` coincides identically with
`Statistics.varianceAccountedFor`. -/
theorem nashSutcliffeEfficiency_eq_varianceAccountedFor [Nonempty ι] (z y : ι → ℝ) :
    nashSutcliffeEfficiency z y = Statistics.varianceAccountedFor z y := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hvar : sampleVariance y = Statistics.totalSumSquares y / (Fintype.card ι : ℝ) := by
    rw [← olsTSS_eq_totalSumSquares, olsTSS_eq_card_mul_sampleVariance, mul_div_cancel_left₀ _ hn]
  rw [nashSutcliffeEfficiency_eq_one_sub_div_sampleVariance, sampleMSEVec_eq_residualSumSquares_div,
    hvar, div_div_div_cancel_right₀ hn, Statistics.varianceAccountedFor_def]

/-- `nashSutcliffeEfficiency` is bounded above by `1`. -/
theorem nashSutcliffeEfficiency_le_one (z y : ι → ℝ) :
    nashSutcliffeEfficiency z y ≤ 1 := by
  rw [nashSutcliffeEfficiency_eq_one_sub_div_sampleVariance]
  have hnn : 0 ≤ sampleMSEVec z y / sampleVariance y :=
    div_nonneg (sampleMSEVec_nonneg z y) (sampleVariance_nonneg y)
  linarith

/-- For a nonconstant target `y` (`0 < sampleVariance y`), `nashSutcliffeEfficiency z y = 1` holds
if and only if `z = y`. -/
theorem nashSutcliffeEfficiency_eq_one_iff {z y : ι → ℝ} (hy : 0 < sampleVariance y) :
    nashSutcliffeEfficiency z y = 1 ↔ z = y := by
  have : Nonempty ι := nonempty_of_sampleVariance_pos hy
  have htss : 0 < Statistics.totalSumSquares y := by
    rwa [← olsTSS_eq_totalSumSquares, olsTSS_pos_iff_sampleVariance_pos]
  rw [nashSutcliffeEfficiency_eq_varianceAccountedFor,
    Statistics.varianceAccountedFor_eq_one_iff htss]

/-- Perfect predictions on a nonconstant target achieve `nashSutcliffeEfficiency y y = 1`. -/
theorem nashSutcliffeEfficiency_self {y : ι → ℝ} (hy : 0 < sampleVariance y) :
    nashSutcliffeEfficiency y y = 1 :=
  (nashSutcliffeEfficiency_eq_one_iff hy).mpr rfl

/-- On a nonconstant target `y`, the constant sample-mean climatology achieves
`nashSutcliffeEfficiency = 0`. -/
theorem nashSutcliffeEfficiency_const_sampleMean {y : ι → ℝ} (hy : 0 < sampleVariance y) :
    nashSutcliffeEfficiency (fun _ ↦ sampleMean y) y = 0 := by
  rw [nashSutcliffeEfficiency_eq_one_sub_div_sampleVariance, sampleMSEVec_const_sampleMean,
    div_self hy.ne', sub_self]

/-- On a nonconstant target `y`, every constant predictor achieves nonpositive
`nashSutcliffeEfficiency`. -/
theorem nashSutcliffeEfficiency_const_le_zero {y : ι → ℝ} (hy : 0 < sampleVariance y) (c : ℝ) :
    nashSutcliffeEfficiency (fun _ ↦ c) y ≤ 0 := by
  have : Nonempty ι := nonempty_of_sampleVariance_pos hy
  have htss : 0 < Statistics.totalSumSquares y := by
    rwa [← olsTSS_eq_totalSumSquares, olsTSS_pos_iff_sampleVariance_pos]
  rw [nashSutcliffeEfficiency_eq_varianceAccountedFor]
  exact Statistics.varianceAccountedFor_const_le_zero htss c

/-- Degree-zero homogeneity of `nashSutcliffeEfficiency` under coordinatewise scaling by any
nonzero scalar `c ≠ 0`. -/
theorem nashSutcliffeEfficiency_const_mul {c : ℝ} (hc : c ≠ 0) (z y : ι → ℝ) :
    nashSutcliffeEfficiency (fun i ↦ c * z i) (fun i ↦ c * y i) =
      nashSutcliffeEfficiency z y := by
  rw [nashSutcliffeEfficiency_eq_one_sub_div_sampleVariance, sampleMSEVec_const_mul,
    sampleVariance_const_mul, mul_div_mul_left _ _ (pow_ne_zero 2 hc),
    ← nashSutcliffeEfficiency_eq_one_sub_div_sampleVariance]

/-- Degree-zero homogeneity of `nashSutcliffeEfficiency` under scalar multiplication `c • ·` for
`c ≠ 0`. -/
theorem nashSutcliffeEfficiency_smul {c : ℝ} (hc : c ≠ 0) (z y : ι → ℝ) :
    nashSutcliffeEfficiency (c • z) (c • y) = nashSutcliffeEfficiency z y :=
  nashSutcliffeEfficiency_const_mul hc z y

/-- Single-series ranking equivalence: when `0 < sampleVariance y`, `nashSutcliffeEfficiency`
orders candidate prediction vectors identically (with reversed orientation) to `sampleMSEVec`. -/
theorem nashSutcliffeEfficiency_le_iff_sampleMSEVec_ge {z₁ z₂ y : ι → ℝ}
    (hy : 0 < sampleVariance y) :
    nashSutcliffeEfficiency z₁ y ≤ nashSutcliffeEfficiency z₂ y ↔
      sampleMSEVec z₂ y ≤ sampleMSEVec z₁ y := by
  rw [nashSutcliffeEfficiency_eq_one_sub_div_sampleVariance,
    nashSutcliffeEfficiency_eq_one_sub_div_sampleVariance, sub_le_sub_iff_left,
    div_le_div_iff_of_pos_right hy]

/-- Single-series semiparametric parameter-estimation equivalence: for `0 < sampleVariance y`,
maximizing `nashSutcliffeEfficiency` over any parameter set `Θ` is equivalent to minimizing
`sampleMSEVec` over `Θ`. -/
theorem isMaxOn_nashSutcliffeEfficiency_iff_isMinOn_sampleMSEVec {α : Type*}
    {M : α → ι → ℝ} {y : ι → ℝ} (hy : 0 < sampleVariance y) {Θ : Set α} {θ₀ : α} :
    IsMaxOn (fun θ ↦ nashSutcliffeEfficiency (M θ) y) Θ θ₀ ↔
      IsMinOn (fun θ ↦ sampleMSEVec (M θ) y) Θ θ₀ := by
  simp only [isMaxOn_iff, isMinOn_iff, nashSutcliffeEfficiency_le_iff_sampleMSEVec_ge hy]

end NashSutcliffeEfficiency

/-! ### Measure-Level Consistent Loss Functions and Sample-Mean $M$-Estimation -/

section ConsistentLossAndMEstimator

open PaperLib

/-- A loss function `L : ℝ → ℝ → ℝ` is `ℱ`-consistent on action domain `D` for a set-valued
statistical functional `T : Measure ℝ → Set ℝ` if `y ↦ L z y` is `μ`-integrable for all `μ ∈ ℱ`
and `z ∈ D`, and every `t ∈ T μ` minimizes the expected loss `∫ y, L t y ∂μ ≤ ∫ y, L z y ∂μ`. -/
def IsConsistentLoss (ℱ : Set (Measure ℝ)) (D : Set ℝ) (T : Measure ℝ → Set ℝ)
    (L : ℝ → ℝ → ℝ) : Prop :=
  ∀ μ ∈ ℱ, ∀ z ∈ D, Integrable (fun y ↦ L z y) μ ∧
    ∀ t ∈ T μ, ∫ y, L t y ∂μ ≤ ∫ y, L z y ∂μ

lemma isConsistentLoss_def (ℱ : Set (Measure ℝ)) (D : Set ℝ) (T : Measure ℝ → Set ℝ)
    (L : ℝ → ℝ → ℝ) :
    IsConsistentLoss ℱ D T L ↔
      ∀ μ ∈ ℱ, ∀ z ∈ D, Integrable (fun y ↦ L z y) μ ∧
        ∀ t ∈ T μ, ∫ y, L t y ∂μ ≤ ∫ y, L z y ∂μ := Iff.rfl

@[simp, grind =]
lemma isConsistentLoss_iff {ℱ : Set (Measure ℝ)} {D : Set ℝ} {T : Measure ℝ → Set ℝ}
    {L : ℝ → ℝ → ℝ} :
    IsConsistentLoss ℱ D T L ↔
      ∀ μ ∈ ℱ, ∀ z ∈ D, Integrable (fun y ↦ L z y) μ ∧
        ∀ t ∈ T μ, ∫ y, L t y ∂μ ≤ ∫ y, L z y ∂μ := Iff.rfl

/-- A loss function `L : ℝ → ℝ → ℝ` is strictly `ℱ`-consistent on action domain `D` for
`T : Measure ℝ → Set ℝ` if it is `ℱ`-consistent and equality `∫ y, L z y ∂μ = ∫ y, L t y ∂μ`
against any `t ∈ T μ` forces `z ∈ T μ`. -/
def IsStrictlyConsistentLoss (ℱ : Set (Measure ℝ)) (D : Set ℝ) (T : Measure ℝ → Set ℝ)
    (L : ℝ → ℝ → ℝ) : Prop :=
  ∀ μ ∈ ℱ, ∀ z ∈ D, Integrable (fun y ↦ L z y) μ ∧
    ∀ t ∈ T μ, ∫ y, L t y ∂μ ≤ ∫ y, L z y ∂μ ∧
      (∫ y, L z y ∂μ = ∫ y, L t y ∂μ → z ∈ T μ)

lemma isStrictlyConsistentLoss_def (ℱ : Set (Measure ℝ)) (D : Set ℝ) (T : Measure ℝ → Set ℝ)
    (L : ℝ → ℝ → ℝ) :
    IsStrictlyConsistentLoss ℱ D T L ↔
      ∀ μ ∈ ℱ, ∀ z ∈ D, Integrable (fun y ↦ L z y) μ ∧
        ∀ t ∈ T μ, ∫ y, L t y ∂μ ≤ ∫ y, L z y ∂μ ∧
          (∫ y, L z y ∂μ = ∫ y, L t y ∂μ → z ∈ T μ) := Iff.rfl

@[simp, grind =]
lemma isStrictlyConsistentLoss_iff {ℱ : Set (Measure ℝ)} {D : Set ℝ} {T : Measure ℝ → Set ℝ}
    {L : ℝ → ℝ → ℝ} :
    IsStrictlyConsistentLoss ℱ D T L ↔
      ∀ μ ∈ ℱ, ∀ z ∈ D, Integrable (fun y ↦ L z y) μ ∧
        ∀ t ∈ T μ, ∫ y, L t y ∂μ ≤ ∫ y, L z y ∂μ ∧
          (∫ y, L z y ∂μ = ∫ y, L t y ∂μ → z ∈ T μ) := Iff.rfl

/-- Every strictly `ℱ`-consistent loss function is `ℱ`-consistent. -/
theorem IsStrictlyConsistentLoss.isConsistentLoss {ℱ : Set (Measure ℝ)} {D : Set ℝ}
    {T : Measure ℝ → Set ℝ} {L : ℝ → ℝ → ℝ} (h : IsStrictlyConsistentLoss ℱ D T L) :
    IsConsistentLoss ℱ D T L :=
  fun μ hμ z hz ↦ ⟨(h μ hμ z hz).1, fun t ht ↦ ((h μ hμ z hz).2 t ht).1⟩

/-- Measure-level `IsConsistentLoss` on `ℱ` transfers directly to density-level
`Statistics.IsConsistent` on any Lebesgue probability-density class `F'` whose induced
`withDensity` measures lie in `ℱ`. -/
theorem IsConsistentLoss.to_isConsistent {ℱ : Set (Measure ℝ)} {T : Measure ℝ → Set ℝ}
    {L : ℝ → ℝ → ℝ} (h : IsConsistentLoss ℱ Set.univ T L) (hL : Measurable (Function.uncurry L))
    {F' : Set (ℝ → ℝ)} {Td : (ℝ → ℝ) → Set ℝ}
    (hF' : ∀ f ∈ F', InformationTheory.IsProbDensity volume f)
    (hmem : ∀ f ∈ F', volume.withDensity (fun y ↦ ENNReal.ofReal (f y)) ∈ ℱ)
    (hT : ∀ f ∈ F', T (volume.withDensity (fun y ↦ ENNReal.ofReal (f y))) = Td f) :
    Statistics.IsConsistent volume F' Td (Function.uncurry L) := by
  rw [Statistics.isConsistent_iff]
  refine ⟨hL, fun f hf z ↦ ?_⟩
  simp only [Function.uncurry_apply_pair]
  have hf_prob := hF' f hf
  obtain ⟨hint, hopt⟩ := h _ (hmem f hf) z (Set.mem_univ z)
  rw [TauCeti.Probability.integrable_withDensity_ofReal_iff hf_prob.aemeasurable
    hf_prob.ae_nonneg] at hint
  have hint' : Integrable (fun y ↦ L z y * f y) volume := by
    simpa only [smul_eq_mul, mul_comm] using hint
  refine ⟨hint', fun t ht ↦ ?_⟩
  have hle := hopt t ((hT f hf).symm ▸ ht)
  have h_int_eq : ∀ x : ℝ,
      ∫ y, L x y ∂(volume.withDensity (fun y ↦ ENNReal.ofReal (f y))) =
        ∫ y, L x y * f y ∂volume := fun x ↦ by
    rw [TauCeti.Probability.integral_withDensity_ofReal hf_prob.aemeasurable hf_prob.ae_nonneg]
    simp only [smul_eq_mul, mul_comm]
  rwa [h_int_eq t, h_int_eq z] at hle

/-- Exact equivalence between measure-level `IsStrictlyConsistentLoss` on the `withDensity` image
of a Lebesgue probability-density class `F'` and density-level `Statistics.IsStrictlyConsistent`. -/
theorem isStrictlyConsistentLoss_image_withDensity_iff {F' : Set (ℝ → ℝ)}
    (hF' : ∀ f ∈ F', InformationTheory.IsProbDensity volume f) {T : Measure ℝ → Set ℝ}
    {L : ℝ → ℝ → ℝ} (hL : Measurable (Function.uncurry L)) :
    IsStrictlyConsistentLoss
        ((fun f ↦ volume.withDensity (fun y ↦ ENNReal.ofReal (f y))) '' F') Set.univ T L ↔
      Statistics.IsStrictlyConsistent volume F'
        (fun f ↦ T (volume.withDensity (fun y ↦ ENNReal.ofReal (f y)))) (Function.uncurry L) := by
  rw [isStrictlyConsistentLoss_iff, Statistics.isStrictlyConsistent_iff]
  simp only [Function.uncurry_apply_pair]
  constructor
  · intro h
    refine ⟨hL, fun f hf z ↦ ?_⟩
    have hf_prob := hF' f hf
    let μf : Measure ℝ := volume.withDensity (fun y ↦ ENNReal.ofReal (f y))
    have hμf : μf ∈ (fun g ↦ volume.withDensity (fun y ↦ ENNReal.ofReal (g y))) '' F' :=
      ⟨f, hf, rfl⟩
    obtain ⟨hint, hopt⟩ := h μf hμf z (Set.mem_univ z)
    rw [TauCeti.Probability.integrable_withDensity_ofReal_iff hf_prob.aemeasurable
      hf_prob.ae_nonneg] at hint
    have hint' : Integrable (fun y ↦ L z y * f y) volume := by
      simpa only [smul_eq_mul, mul_comm] using hint
    refine ⟨hint', fun t ht ↦ ?_⟩
    obtain ⟨hle, heq⟩ := hopt t ht
    have h_int_eq : ∀ x : ℝ, ∫ y, L x y ∂μf = ∫ y, L x y * f y ∂volume := fun x ↦ by
      rw [TauCeti.Probability.integral_withDensity_ofReal hf_prob.aemeasurable hf_prob.ae_nonneg]
      simp only [smul_eq_mul, mul_comm]
    rw [h_int_eq t, h_int_eq z] at hle heq
    exact ⟨hle, heq⟩
  · rintro ⟨_, h⟩ _ ⟨f, hf, rfl⟩ z _
    have hf_prob := hF' f hf
    obtain ⟨hint, hopt⟩ := h f hf z
    have hint' : Integrable (fun y ↦ L z y)
        (volume.withDensity (fun y ↦ ENNReal.ofReal (f y))) := by
      rw [TauCeti.Probability.integrable_withDensity_ofReal_iff hf_prob.aemeasurable
        hf_prob.ae_nonneg]
      simpa only [smul_eq_mul, mul_comm] using hint
    refine ⟨hint', fun t ht ↦ ?_⟩
    obtain ⟨hle, heq⟩ := hopt t ht
    have h_int_eq : ∀ x : ℝ,
        ∫ y, L x y ∂(volume.withDensity (fun y ↦ ENNReal.ofReal (f y))) =
          ∫ y, L x y * f y ∂volume := fun x ↦ by
      rw [TauCeti.Probability.integral_withDensity_ofReal hf_prob.aemeasurable hf_prob.ae_nonneg]
      simp only [smul_eq_mul, mul_comm]
    rw [h_int_eq t, h_int_eq z]
    exact ⟨hle, heq⟩

/-- Measure-level `IsStrictlyConsistentLoss` on `ℱ` transfers directly to density-level
`Statistics.IsStrictlyConsistent` on any Lebesgue probability-density class `F'` whose induced
`withDensity` measures lie in `ℱ`. -/
theorem IsStrictlyConsistentLoss.to_isStrictlyConsistent {ℱ : Set (Measure ℝ)}
    {T : Measure ℝ → Set ℝ} {L : ℝ → ℝ → ℝ} (h : IsStrictlyConsistentLoss ℱ Set.univ T L)
    (hL : Measurable (Function.uncurry L)) {F' : Set (ℝ → ℝ)} {Td : (ℝ → ℝ) → Set ℝ}
    (hF' : ∀ f ∈ F', InformationTheory.IsProbDensity volume f)
    (hmem : ∀ f ∈ F', volume.withDensity (fun y ↦ ENNReal.ofReal (f y)) ∈ ℱ)
    (hT : ∀ f ∈ F', T (volume.withDensity (fun y ↦ ENNReal.ofReal (f y))) = Td f) :
    Statistics.IsStrictlyConsistent volume F' Td (Function.uncurry L) := by
  have himg : IsStrictlyConsistentLoss
      ((fun f ↦ volume.withDensity (fun y ↦ ENNReal.ofReal (f y))) '' F') Set.univ T L := by
    rintro _ ⟨f, hf, rfl⟩ z hz
    exact h _ (hmem f hf) z hz
  exact ((isStrictlyConsistentLoss_image_withDensity_iff hF' hL).mp himg).congr_functional hT

/-- `squaredErrorLoss` is strictly consistent on `Set.univ` for the expectation functional
`μ ↦ {∫ y, y ∂μ}` across the class `{μ : Measure ℝ | IsProbabilityMeasure μ ∧ MemLp id 2 μ}` of
Borel probability measures with finite second moment. -/
theorem isStrictlyConsistentLoss_squaredErrorLoss_mean :
    IsStrictlyConsistentLoss
      {μ : Measure ℝ | IsProbabilityMeasure μ ∧ MemLp id 2 μ}
      Set.univ
      (fun μ ↦ {∫ y, y ∂μ})
      squaredErrorLoss := by
  rintro μ ⟨hprob, hL2⟩ z _
  have : IsProbabilityMeasure μ := hprob
  have hid : Integrable (fun y : ℝ ↦ y) μ := hL2.integrable one_le_two
  have hsq : Integrable (fun y : ℝ ↦ y ^ 2) μ := hL2.integrable_sq
  have hint : ∀ x : ℝ, Integrable (fun y ↦ squaredErrorLoss x y) μ := fun x ↦ by
    have hfun : (fun y ↦ squaredErrorLoss x y) =
        fun y : ℝ ↦ (x ^ 2 - 2 * x * y) + y ^ 2 := by
      ext y; simp only [squaredErrorLoss_apply]; ring
    rw [hfun]
    exact ((integrable_const (x ^ 2)).sub (hid.const_mul (2 * x))).add hsq
  refine ⟨hint z, fun t ht ↦ ?_⟩
  rw [Set.mem_singleton_iff] at ht
  have hdiff : ∫ y, squaredErrorLoss z y ∂μ - ∫ y, squaredErrorLoss t y ∂μ = (z - t) ^ 2 := by
    rw [← integral_sub (hint z) (hint t)]
    have hsub : (fun y ↦ squaredErrorLoss z y - squaredErrorLoss t y) =
        fun y : ℝ ↦ (z - t) ^ 2 + 2 * (z - t) * (t - y) := by
      ext y; simp only [squaredErrorLoss_apply]; ring
    have hint1 : Integrable (fun _ : ℝ ↦ (z - t) ^ 2) μ := integrable_const _
    have hint2 : Integrable (fun y : ℝ ↦ 2 * (z - t) * (t - y)) μ :=
      ((integrable_const t).sub hid).const_mul (2 * (z - t))
    rw [hsub, integral_add hint1 hint2, integral_const, probReal_univ, one_smul,
      integral_const_mul, integral_sub (integrable_const t) hid, integral_const, probReal_univ,
      one_smul, ← ht, sub_self, mul_zero, add_zero]
  refine ⟨by linarith [sq_nonneg (z - t)], fun heq ↦ ?_⟩
  have hsq0 : (z - t) ^ 2 = 0 := by linarith
  rw [Set.mem_singleton_iff, sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0), ht]

/-- Density-level specialization of `squaredErrorLoss` strict consistency for `Statistics.meanSet`
on second-moment Lebesgue probability densities. -/
theorem isStrictlyConsistent_uncurry_squaredErrorLoss_meanSet :
    Statistics.IsStrictlyConsistent volume
      {f : ℝ → ℝ | InformationTheory.IsProbDensity volume f ∧
        Integrable (fun y ↦ y ^ 2 * f y) volume}
      Statistics.meanSet (Function.uncurry squaredErrorLoss) := by
  have heq : Function.uncurry squaredErrorLoss = fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2 := by
    ext ⟨z, y⟩; rfl
  rw [heq]
  exact Statistics.squaredLoss_isStrictlyConsistent_mean

section SampleMeanMEstimator

variable {ι : Type*} [Fintype ι]

/-- Finite-sample Steiner decomposition of constant-prediction MSE on a nonempty sample:
$\mathrm{MSE}(\theta\mathbf{1}, y) = \sigma^2(y) + (\theta - \mu(y))^2$. -/
theorem sampleMSEVec_const_eq_sampleVariance_add [Nonempty ι] (θ : ℝ) (y : ι → ℝ) :
    sampleMSEVec (fun _ ↦ θ) y = sampleVariance y + (θ - sampleMean y) ^ 2 := by
  rw [sampleMSEVec_eq_bias_sq_add_var_sub_cov, sampleMean_const, sampleVariance_const,
    sampleCovariance_const_left]
  ring

/-- Scalar $M$-estimator optimality criterion under `squaredErrorLoss`: on a nonempty sample,
`θ₀` minimizes `θ ↦ sampleMSEVec (fun _ ↦ θ) y` relative to `Θ` if and only if `θ₀` is at least
as close to `sampleMean y` as every `θ ∈ Θ`. -/
theorem isMinOn_sampleMSEVec_const_iff [Nonempty ι] {y : ι → ℝ} {Θ : Set ℝ} {θ₀ : ℝ} :
    IsMinOn (fun θ ↦ sampleMSEVec (fun _ ↦ θ) y) Θ θ₀ ↔
      ∀ θ ∈ Θ, |θ₀ - sampleMean y| ≤ |θ - sampleMean y| := by
  simp only [isMinOn_iff, sampleMSEVec_const_eq_sampleVariance_add, add_le_add_iff_left,
    sq_le_sq]

/-- Constrained scalar $M$-estimator optimality criterion on `Θ`: `θ₀ ∈ Θ` minimizes
`θ ↦ sampleMSEVec (fun _ ↦ θ) y` on `Θ` if and only if `θ₀ ∈ Θ` and
`|θ₀ - sampleMean y| ≤ |θ - sampleMean y|` for all `θ ∈ Θ`. -/
theorem isMinOn_sampleMSEVec_const_mem_iff [Nonempty ι] {y : ι → ℝ} {Θ : Set ℝ} {θ₀ : ℝ} :
    (θ₀ ∈ Θ ∧ IsMinOn (fun θ ↦ sampleMSEVec (fun _ ↦ θ) y) Θ θ₀) ↔
      θ₀ ∈ Θ ∧ ∀ θ ∈ Θ, |θ₀ - sampleMean y| ≤ |θ - sampleMean y| :=
  and_congr_right' isMinOn_sampleMSEVec_const_iff

/-- `sampleMean y` globally minimizes `θ ↦ sampleMSEVec (fun _ ↦ θ) y` over any parameter set
`Θ ⊆ ℝ`. -/
theorem isMinOn_sampleMSEVec_const_sampleMean [Nonempty ι] (y : ι → ℝ) (Θ : Set ℝ) :
    IsMinOn (fun θ ↦ sampleMSEVec (fun _ ↦ θ) y) Θ (sampleMean y) := by
  rw [isMinOn_sampleMSEVec_const_iff]
  intro θ _
  rw [sub_self, abs_zero]
  exact abs_nonneg _

/-- When `sampleMean y ∈ Θ`, `sampleMean y` is the unique minimizer of
`θ ↦ sampleMSEVec (fun _ ↦ θ) y` relative to `Θ`. -/
theorem isMinOn_sampleMSEVec_const_eq_sampleMean_iff [Nonempty ι] {y : ι → ℝ} {Θ : Set ℝ}
    (hμ : sampleMean y ∈ Θ) {θ₀ : ℝ} :
    IsMinOn (fun θ ↦ sampleMSEVec (fun _ ↦ θ) y) Θ θ₀ ↔ θ₀ = sampleMean y := by
  rw [isMinOn_sampleMSEVec_const_iff]
  constructor
  · intro h
    have h0 := h (sampleMean y) hμ
    rw [sub_self, abs_zero, abs_nonpos_iff, sub_eq_zero] at h0
    exact h0
  · rintro rfl θ _
    rw [sub_self, abs_zero]
    exact abs_nonneg _

end SampleMeanMEstimator

/-- Almost-sure strong-law convergence of the finite-prefix sample mean
`sampleMean (fun i : Fin n ↦ Y i ω)` to `∫ ω, Y 0 ω ∂P` for pairwise independent identically
distributed integrable real random variables. -/
theorem ae_tendsto_sampleMean_of_iid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → ℝ} (hindep : Pairwise fun i j ↦ IndepFun (Y i) (Y j) P)
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P) (hint : Integrable (Y 0) P) :
    ∀ᵐ ω ∂P, Filter.Tendsto (fun n ↦ sampleMean (fun i : Fin n ↦ Y i ω)) Filter.atTop
      (nhds (∫ ω, Y 0 ω ∂P)) := by
  filter_upwards [strong_law_ae_real Y hint hindep hident] with ω hω
  refine hω.congr fun n ↦ ?_
  rw [sampleMean_apply, Fintype.card_fin, Fin.sum_univ_eq_sum_range (fun i ↦ Y i ω) n]

/-- Consistency in probability of the sample-mean $M$-estimator: for pairwise independent
identically distributed integrable real observations `Y : ℕ → Ω → ℝ`, the finite-sample mean
`ω ↦ sampleMean (fun i : Fin n ↦ Y i ω)` converges in measure to the population expectation
`∫ ω, Y 0 ω ∂P`. -/
theorem tendstoInMeasure_sampleMean_of_iid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → ℝ} (hindep : Pairwise fun i j ↦ IndepFun (Y i) (Y j) P)
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P) (hint : Integrable (Y 0) P) :
    TendstoInMeasure P (fun n ω ↦ sampleMean (fun i : Fin n ↦ Y i ω)) Filter.atTop
      (fun _ ↦ ∫ ω, Y 0 ω ∂P) := by
  by_cases hzero : ∀ᵐ ω ∂P, Y 0 ω = 0
  · have hall : ∀ᵐ ω ∂P, ∀ i, Y i ω = 0 :=
      ae_all_iff.mpr fun i ↦ (hident i).symm.ae_snd (p := fun x ↦ x = 0) measurableSet_eq hzero
    have hmean0 : ∫ ω, Y 0 ω ∂P = 0 := integral_eq_zero_of_ae hzero
    rw [hmean0, tendstoInMeasure_iff_norm]
    intro ε hε
    have hmeas0 : ∀ n : ℕ,
        P {ω | ε ≤ ‖sampleMean (fun i : Fin n ↦ Y i ω) - 0‖} = 0 := fun n ↦ by
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hall)
      change ¬ ∀ i, Y i ω = 0
      intro hallω
      simp only [Set.mem_ofPred_eq, sampleMean_apply, hallω, Finset.sum_const_zero, zero_div,
        sub_zero, norm_zero] at hω
      exact hε.not_ge hω
    simpa only [hmeas0] using tendsto_const_nhds
  · have : IsProbabilityMeasure P :=
      hint.isProbabilityMeasure_of_indepFun (Y 0) (Y 1) hzero (hindep zero_ne_one)
    have hmeas : ∀ i, AEStronglyMeasurable (Y i) P := fun i ↦
      (hident i).aestronglyMeasurable_iff.mpr hint.aestronglyMeasurable
    have havg : ∀ n : ℕ,
        AEStronglyMeasurable (fun ω ↦ sampleMean (fun i : Fin n ↦ Y i ω)) P := fun n ↦ by
      have hfun : (fun ω ↦ sampleMean (fun i : Fin n ↦ Y i ω)) =
          fun ω ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, Y i ω := by
        ext ω; simp [sampleMean_apply, div_eq_inv_mul]
      rw [hfun]
      exact (Finset.aestronglyMeasurable_fun_sum (Finset.univ : Finset (Fin n))
        fun i _ ↦ hmeas i).const_smul (n : ℝ)⁻¹
    exact tendstoInMeasure_of_tendsto_ae havg (ae_tendsto_sampleMean_of_iid hindep hident hint)

end ConsistentLossAndMEstimator

/-! ### Euclidean Cauchy--Schwarz Equality and Kling--Gupta Efficiency / Loss -/

section CauchySchwarz

variable {ι : Type*} [Fintype ι]

private lemma real_inner_toLp_eq_sum_mul (x y : ι → ℝ) :
    inner ℝ (WithLp.toLp 2 x) (WithLp.toLp 2 y) = ∑ i, x i * y i := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm (y i) (x i)

private lemma norm_toLp_eq_sqrt_sum_sq (x : ι → ℝ) :
    ‖WithLp.toLp 2 x‖ = √(∑ i, x i ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  simp only [Real.norm_eq_abs, sq_abs]

/-- Finite-dimensional Euclidean Cauchy--Schwarz inequality
$|\sum_i x_i y_i| \le \sqrt{\sum_i x_i^2}\,\sqrt{\sum_i y_i^2}$ on `ι → ℝ`. -/
theorem abs_sum_mul_le_sqrt_sum_sq_mul (x y : ι → ℝ) :
    |∑ i, x i * y i| ≤ √(∑ i, x i ^ 2) * √(∑ i, y i ^ 2) := by
  rw [← real_inner_toLp_eq_sum_mul, ← norm_toLp_eq_sqrt_sum_sq, ← norm_toLp_eq_sqrt_sum_sq]
  exact abs_real_inner_le_norm (WithLp.toLp 2 x) (WithLp.toLp 2 y)

/-- Equality in $|\sum_i x_i y_i| = \sqrt{\sum_i x_i^2}\,\sqrt{\sum_i y_i^2}$ holds if and only if
`x = 0`, `y = 0`, or `x = a • y` for some scalar `a : ℝ`. -/
theorem abs_sum_mul_eq_sqrt_sum_sq_mul_iff {x y : ι → ℝ} :
    |∑ i, x i * y i| = √(∑ i, x i ^ 2) * √(∑ i, y i ^ 2) ↔
      x = 0 ∨ y = 0 ∨ ∃ a : ℝ, x = a • y := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rcases eq_or_ne y 0 with rfl | hy
  · simp [hx]
  simp only [hx, hy, false_or]
  have hxL : WithLp.toLp 2 x ≠ 0 := fun h0 ↦ hx (WithLp.toLp_injective 2 h0)
  have hyL : WithLp.toLp 2 y ≠ 0 := fun h0 ↦ hy (WithLp.toLp_injective 2 h0)
  have hnorm := norm_inner_eq_norm_iff (𝕜 := ℝ) hyL hxL
  rw [real_inner_comm, real_inner_toLp_eq_sum_mul, Real.norm_eq_abs, norm_toLp_eq_sqrt_sum_sq,
    norm_toLp_eq_sqrt_sum_sq, mul_comm √(∑ i, y i ^ 2)] at hnorm
  rw [hnorm]
  constructor
  · rintro ⟨a, _, ha⟩
    exact ⟨a, WithLp.toLp_injective 2 ha⟩
  · rintro ⟨a, rfl⟩
    refine ⟨a, ?_, rfl⟩
    intro ha0
    exact hx (by simp [ha0])

/-- Positive-scalar Euclidean Cauchy--Schwarz equality condition on `ι → ℝ`:
$\sum_i x_i y_i = \sqrt{\sum_i x_i^2}\,\sqrt{\sum_i y_i^2}$ holds if and only if `x = 0`, `y = 0`,
or `x = a • y` for some strictly positive real scalar `a > 0`. -/
theorem dotProduct_eq_sqrt_sum_sq_mul_iff {x y : ι → ℝ} :
    (∑ i, x i * y i) = √(∑ i, x i ^ 2) * √(∑ i, y i ^ 2) ↔
      x = 0 ∨ y = 0 ∨ ∃ a : ℝ, 0 < a ∧ x = a • y := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rcases eq_or_ne y 0 with rfl | hy
  · simp [hx]
  simp only [hx, hy, false_or]
  have hxL : 0 < ‖WithLp.toLp 2 x‖ :=
    norm_pos_iff.mpr fun h0 ↦ hx (WithLp.toLp_injective 2 h0)
  have hyL : 0 < ‖WithLp.toLp 2 y‖ :=
    norm_pos_iff.mpr fun h0 ↦ hy (WithLp.toLp_injective 2 h0)
  rw [← real_inner_toLp_eq_sum_mul, ← norm_toLp_eq_sqrt_sum_sq, ← norm_toLp_eq_sqrt_sum_sq,
    inner_eq_norm_mul_iff_real]
  constructor
  · intro hsmul
    refine ⟨‖WithLp.toLp 2 x‖ / ‖WithLp.toLp 2 y‖, div_pos hxL hyL, ?_⟩
    ext i
    have hi := congrFun (congrArg WithLp.ofLp hsmul) i
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at hi ⊢
    calc
      x i = ‖WithLp.toLp 2 y‖ * x i / ‖WithLp.toLp 2 y‖ :=
        (mul_div_cancel_left₀ (x i) hyL.ne').symm
      _ = ‖WithLp.toLp 2 x‖ * y i / ‖WithLp.toLp 2 y‖ := by rw [hi]
      _ = (‖WithLp.toLp 2 x‖ / ‖WithLp.toLp 2 y‖) * y i := by ring
  · rintro ⟨a, ha, rfl⟩
    have hnorm : ‖WithLp.toLp 2 (a • y)‖ = a * ‖WithLp.toLp 2 y‖ := by
      change ‖a • WithLp.toLp 2 y‖ = a * ‖WithLp.toLp 2 y‖
      rw [norm_smul, Real.norm_of_nonneg ha.le]
    rw [hnorm]
    ext i
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    ring

/-- For nonconstant vectors `z, y : ι → ℝ` (`0 < sampleVariance z`, `0 < sampleVariance y`),
`empiricalCorrelation z y = 1` holds if and only if `centerVec z = a • centerVec y` for some
strictly positive real scalar `a > 0`. -/
theorem empiricalCorrelation_eq_one_iff {z y : ι → ℝ}
    (hz : 0 < sampleVariance z) (hy : 0 < sampleVariance y) :
    empiricalCorrelation z y = 1 ↔ ∃ a : ℝ, 0 < a ∧ centerVec z = a • centerVec y := by
  have : Nonempty ι := nonempty_of_sampleVariance_pos hz
  have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hσz : 0 < sampleStdDev z := (sampleStdDev_pos_iff_sampleVariance_pos z).mpr hz
  have hσy : 0 < sampleStdDev y := (sampleStdDev_pos_iff_sampleVariance_pos y).mpr hy
  have hnorm_eq : ∀ x : ι → ℝ, √(Fintype.card ι : ℝ) * sampleStdDev x = centeredL2Norm x :=
    fun x ↦ by
      rw [sampleStdDev_def, sampleVariance_eq_centeredL2Norm_sq_div,
        Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (centeredL2Norm_nonneg x),
        mul_div_cancel₀ _ (Real.sqrt_pos.mpr hn_pos).ne']
  have hcz_ne : centerVec z ≠ 0 := by
    intro h0
    have hvar0 : sampleVariance z = 0 := by
      rw [sampleVariance_def, sampleCentralMoment_eq_sum_centerVec, h0]
      simp
    exact hz.ne' hvar0
  have hcy_ne : centerVec y ≠ 0 := by
    intro h0
    have hvar0 : sampleVariance y = 0 := by
      rw [sampleVariance_def, sampleCentralMoment_eq_sum_centerVec, h0]
      simp
    exact hy.ne' hvar0
  have hprod : (Fintype.card ι : ℝ) * (sampleStdDev z * sampleStdDev y) =
      √(∑ i, centerVec z i ^ 2) * √(∑ i, centerVec y i ^ 2) := by
    calc
      (Fintype.card ι : ℝ) * (sampleStdDev z * sampleStdDev y) =
          (√(Fintype.card ι : ℝ) * sampleStdDev z) *
            (√(Fintype.card ι : ℝ) * sampleStdDev y) := by
        have hsq : √(Fintype.card ι : ℝ) * √(Fintype.card ι : ℝ) = (Fintype.card ι : ℝ) :=
          Real.mul_self_sqrt hn_pos.le
        calc
          (Fintype.card ι : ℝ) * (sampleStdDev z * sampleStdDev y) =
              (√(Fintype.card ι : ℝ) * √(Fintype.card ι : ℝ)) *
                (sampleStdDev z * sampleStdDev y) := by rw [hsq]
          _ = (√(Fintype.card ι : ℝ) * sampleStdDev z) *
                (√(Fintype.card ι : ℝ) * sampleStdDev y) := by ring
      _ = centeredL2Norm z * centeredL2Norm y := by rw [hnorm_eq z, hnorm_eq y]
      _ = √(∑ i, centerVec z i ^ 2) * √(∑ i, centerVec y i ^ 2) := by
        rw [centeredL2Norm_apply, centeredL2Norm_apply]
  rw [empiricalCorrelation_def, div_eq_one_iff_eq (mul_pos hσz hσy).ne',
    sampleCovariance_eq_sum_centerVec, div_eq_iff hn_pos.ne', mul_comm _ (Fintype.card ι : ℝ),
    hprod, dotProduct_eq_sqrt_sum_sq_mul_iff]
  simp only [hcz_ne, hcy_ne, false_or]

end CauchySchwarz

section KlingGupta

variable {ι : Type*} [Fintype ι]

/-- Non-squared bias component $1 - \mu(z) / \mu(y)$ of the Kling--Gupta efficiency and loss. -/
noncomputable def kgeBiasComp (z y : ι → ℝ) : ℝ :=
  1 - sampleMean z / sampleMean y

lemma kgeBiasComp_def (z y : ι → ℝ) :
    kgeBiasComp z y = 1 - sampleMean z / sampleMean y := by rfl

@[simp, grind =]
lemma kgeBiasComp_apply (z y : ι → ℝ) :
    kgeBiasComp z y = 1 - sampleMean z / sampleMean y := by rfl

/-- Non-squared variability component $1 - \sigma(z) / \sigma(y)$ of the Kling--Gupta efficiency
and loss. -/
noncomputable def kgeVarComp (z y : ι → ℝ) : ℝ :=
  1 - sampleStdDev z / sampleStdDev y

lemma kgeVarComp_def (z y : ι → ℝ) :
    kgeVarComp z y = 1 - sampleStdDev z / sampleStdDev y := by rfl

@[simp, grind =]
lemma kgeVarComp_apply (z y : ι → ℝ) :
    kgeVarComp z y = 1 - sampleStdDev z / sampleStdDev y := by rfl

/-- Non-squared correlation component $1 - \rho(z, y)$ of the Kling--Gupta efficiency and loss. -/
noncomputable def kgeCorrComp (z y : ι → ℝ) : ℝ :=
  1 - empiricalCorrelation z y

lemma kgeCorrComp_def (z y : ι → ℝ) :
    kgeCorrComp z y = 1 - empiricalCorrelation z y := by rfl

@[simp, grind =]
lemma kgeCorrComp_apply (z y : ι → ℝ) :
    kgeCorrComp z y = 1 - empiricalCorrelation z y := by rfl

/-- Kling--Gupta loss
$L_{\mathrm{KG}}(z, y) = (1 - \mu(z)/\mu(y))^2 + (1 - \sigma(z)/\sigma(y))^2 + (1 - \rho(z, y))^2$.
-/
noncomputable def klingGuptaLoss (z y : ι → ℝ) : ℝ :=
  kgeBiasComp z y ^ 2 + kgeVarComp z y ^ 2 + kgeCorrComp z y ^ 2

lemma klingGuptaLoss_def (z y : ι → ℝ) :
    klingGuptaLoss z y = kgeBiasComp z y ^ 2 + kgeVarComp z y ^ 2 + kgeCorrComp z y ^ 2 := by rfl

/-- Expanded three-term squared decomposition of `klingGuptaLoss`. -/
theorem klingGuptaLoss_eq_sum_sq (z y : ι → ℝ) :
    klingGuptaLoss z y =
      (1 - sampleMean z / sampleMean y) ^ 2 +
        (1 - sampleStdDev z / sampleStdDev y) ^ 2 +
        (1 - empiricalCorrelation z y) ^ 2 := by rfl

/-- Kling--Gupta efficiency $\mathrm{KGE}(z, y) = 1 - \sqrt{L_{\mathrm{KG}}(z, y)}$. -/
noncomputable def klingGuptaEfficiency (z y : ι → ℝ) : ℝ :=
  1 - √(klingGuptaLoss z y)

lemma klingGuptaEfficiency_def (z y : ι → ℝ) :
    klingGuptaEfficiency z y = 1 - √(klingGuptaLoss z y) := by rfl

/-- Nonnegativity of `klingGuptaLoss`. -/
theorem klingGuptaLoss_nonneg (z y : ι → ℝ) : 0 ≤ klingGuptaLoss z y := by
  rw [klingGuptaLoss_def]
  positivity

/-- `klingGuptaEfficiency` is bounded above by `1`. -/
theorem klingGuptaEfficiency_le_one (z y : ι → ℝ) : klingGuptaEfficiency z y ≤ 1 := by
  rw [klingGuptaEfficiency_def]
  linarith [Real.sqrt_nonneg (klingGuptaLoss z y)]

/-- Quadratic bijective inversion $L_{\mathrm{KG}}(z, y) = (1 - \mathrm{KGE}(z, y))^2$. -/
theorem klingGuptaLoss_eq_one_sub_klingGuptaEfficiency_sq (z y : ι → ℝ) :
    klingGuptaLoss z y = (1 - klingGuptaEfficiency z y) ^ 2 := by
  rw [klingGuptaEfficiency_def, sub_sub_cancel, Real.sq_sqrt (klingGuptaLoss_nonneg z y)]

/-- Square-root bijective inversion $\mathrm{KGE}(z, y) = 1 - \sqrt{L_{\mathrm{KG}}(z, y)}$. -/
theorem klingGuptaEfficiency_eq_one_sub_sqrt (z y : ι → ℝ) :
    klingGuptaEfficiency z y = 1 - √(klingGuptaLoss z y) := by rfl

/-- Expanded Euclidean-distance formula for `klingGuptaEfficiency`. -/
theorem klingGuptaEfficiency_eq_one_sub_sqrt_sum_sq (z y : ι → ℝ) :
    klingGuptaEfficiency z y =
      1 - √((1 - sampleMean z / sampleMean y) ^ 2 +
        (1 - sampleStdDev z / sampleStdDev y) ^ 2 +
        (1 - empiricalCorrelation z y) ^ 2) := by rfl

/-- Monotonic ranking equivalence between `klingGuptaEfficiency` and `klingGuptaLoss` on a single
target series `y`. -/
theorem klingGuptaEfficiency_le_iff_klingGuptaLoss_ge {z₁ z₂ y : ι → ℝ} :
    klingGuptaEfficiency z₁ y ≤ klingGuptaEfficiency z₂ y ↔
      klingGuptaLoss z₂ y ≤ klingGuptaLoss z₁ y := by
  rw [klingGuptaEfficiency_def, klingGuptaEfficiency_def, sub_le_sub_iff_left,
    Real.sqrt_le_sqrt_iff (klingGuptaLoss_nonneg z₁ y)]

/-- Extremum-estimation equivalence: minimizing `klingGuptaLoss` over any parameter set `Θ` is
equivalent to maximizing `klingGuptaEfficiency` over `Θ`. -/
theorem isMinOn_klingGuptaLoss_iff_isMaxOn_klingGuptaEfficiency {α : Type*}
    {M : α → ι → ℝ} {y : ι → ℝ} {Θ : Set α} {θ₀ : α} :
    IsMinOn (fun θ ↦ klingGuptaLoss (M θ) y) Θ θ₀ ↔
      IsMaxOn (fun θ ↦ klingGuptaEfficiency (M θ) y) Θ θ₀ := by
  simp only [isMinOn_iff, isMaxOn_iff, klingGuptaEfficiency_le_iff_klingGuptaLoss_ge]

/-- Matched-moment uncorrelated benchmark for `klingGuptaLoss`: when `sampleMean z = sampleMean y`,
`sampleStdDev z = sampleStdDev y`, and `empiricalCorrelation z y = 0` on a target with
`sampleMean y ≠ 0` and `0 < sampleVariance y`, `klingGuptaLoss z y = 1`. -/
theorem klingGuptaLoss_of_uncorrelated_matched_moments {z y : ι → ℝ}
    (hmean : sampleMean z = sampleMean y) (hstd : sampleStdDev z = sampleStdDev y)
    (hcorr : empiricalCorrelation z y = 0) (hy_mean : sampleMean y ≠ 0)
    (hy_var : 0 < sampleVariance y) :
    klingGuptaLoss z y = 1 := by
  have hy_std : 0 < sampleStdDev y := (sampleStdDev_pos_iff_sampleVariance_pos y).mpr hy_var
  rw [klingGuptaLoss_eq_sum_sq, hmean, div_self hy_mean, hstd, div_self hy_std.ne', hcorr]
  norm_num

/-- Matched-moment uncorrelated benchmark for `klingGuptaEfficiency`: when
`sampleMean z = sampleMean y`, `sampleStdDev z = sampleStdDev y`, and
`empiricalCorrelation z y = 0` on a target with `sampleMean y ≠ 0` and `0 < sampleVariance y`,
`klingGuptaEfficiency z y = 0`. -/
theorem klingGuptaEfficiency_of_uncorrelated_matched_moments {z y : ι → ℝ}
    (hmean : sampleMean z = sampleMean y) (hstd : sampleStdDev z = sampleStdDev y)
    (hcorr : empiricalCorrelation z y = 0) (hy_mean : sampleMean y ≠ 0)
    (hy_var : 0 < sampleVariance y) :
    klingGuptaEfficiency z y = 0 := by
  rw [klingGuptaEfficiency_def,
    klingGuptaLoss_of_uncorrelated_matched_moments hmean hstd hcorr hy_mean hy_var,
    Real.sqrt_one, sub_self]

/-- Degree-zero homogeneity of `kgeBiasComp` for any nonzero scalar `c ≠ 0`. -/
theorem kgeBiasComp_const_mul {c : ℝ} (hc : c ≠ 0) (z y : ι → ℝ) :
    kgeBiasComp (fun i ↦ c * z i) (fun i ↦ c * y i) = kgeBiasComp z y := by
  rw [kgeBiasComp_apply, sampleMean_const_mul, sampleMean_const_mul,
    mul_div_mul_left _ _ hc, kgeBiasComp_apply]

/-- Degree-zero homogeneity of `kgeVarComp` for any nonzero scalar `c ≠ 0`. -/
theorem kgeVarComp_const_mul {c : ℝ} (hc : c ≠ 0) (z y : ι → ℝ) :
    kgeVarComp (fun i ↦ c * z i) (fun i ↦ c * y i) = kgeVarComp z y := by
  rw [kgeVarComp_apply, sampleStdDev_const_mul, sampleStdDev_const_mul,
    mul_div_mul_left _ _ (abs_ne_zero.mpr hc), kgeVarComp_apply]

/-- Degree-zero homogeneity of `kgeCorrComp` for any nonzero scalar `c ≠ 0` (both `c > 0` and
`c < 0`). -/
theorem kgeCorrComp_const_mul {c : ℝ} (hc : c ≠ 0) (z y : ι → ℝ) :
    kgeCorrComp (fun i ↦ c * z i) (fun i ↦ c * y i) = kgeCorrComp z y := by
  rw [kgeCorrComp_apply, kgeCorrComp_apply]
  rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
  · rw [empiricalCorrelation_const_mul_neg_left hc_neg,
      empiricalCorrelation_const_mul_neg_right hc_neg, neg_neg]
  · rw [empiricalCorrelation_const_mul_pos_left hc_pos,
      empiricalCorrelation_const_mul_pos_right hc_pos]

/-- Degree-zero homogeneity of `klingGuptaLoss` under coordinatewise scaling by any nonzero scalar
`c ≠ 0` (positive or negative). -/
theorem klingGuptaLoss_const_mul {c : ℝ} (hc : c ≠ 0) (z y : ι → ℝ) :
    klingGuptaLoss (fun i ↦ c * z i) (fun i ↦ c * y i) = klingGuptaLoss z y := by
  rw [klingGuptaLoss_def, kgeBiasComp_const_mul hc, kgeVarComp_const_mul hc,
    kgeCorrComp_const_mul hc, klingGuptaLoss_def]

/-- Degree-zero homogeneity of `klingGuptaLoss` under scalar multiplication `c • ·` for `c ≠ 0`. -/
theorem klingGuptaLoss_smul {c : ℝ} (hc : c ≠ 0) (z y : ι → ℝ) :
    klingGuptaLoss (c • z) (c • y) = klingGuptaLoss z y :=
  klingGuptaLoss_const_mul hc z y

/-- Degree-zero homogeneity of `klingGuptaEfficiency` under coordinatewise scaling by any nonzero
scalar `c ≠ 0` (positive or negative). -/
theorem klingGuptaEfficiency_const_mul {c : ℝ} (hc : c ≠ 0) (z y : ι → ℝ) :
    klingGuptaEfficiency (fun i ↦ c * z i) (fun i ↦ c * y i) = klingGuptaEfficiency z y := by
  rw [klingGuptaEfficiency_def, klingGuptaLoss_const_mul hc, klingGuptaEfficiency_def]

/-- Degree-zero homogeneity of `klingGuptaEfficiency` under scalar multiplication `c • ·` for
`c ≠ 0`. -/
theorem klingGuptaEfficiency_smul {c : ℝ} (hc : c ≠ 0) (z y : ι → ℝ) :
    klingGuptaEfficiency (c • z) (c • y) = klingGuptaEfficiency z y :=
  klingGuptaEfficiency_const_mul hc z y

/-- Constant-prediction domain violation: every constant predictor `fun _ : ι ↦ θ` has zero sample
standard deviation (`sampleStdDev (fun _ ↦ θ) = 0`), violating the admissibility guard
`sampleStdDev z ≠ 0` (equivalently `0 < sampleVariance z`) required by Kling--Gupta estimation. -/
theorem not_sampleStdDev_const_ne_zero (θ : ℝ) :
    (fun _ : ι ↦ θ) ∉ {z : ι → ℝ | sampleStdDev z ≠ 0} := by
  simp [sampleStdDev_const]

/-- Under totalized division, any constant predictor `fun _ : ι ↦ θ` incurs unit variability and
correlation penalties in `klingGuptaLoss`, yielding
`klingGuptaLoss (fun _ ↦ θ) y = kgeBiasComp (fun _ ↦ θ) y ^ 2 + 2`. -/
theorem klingGuptaLoss_const_left (θ : ℝ) (y : ι → ℝ) :
    klingGuptaLoss (fun _ : ι ↦ θ) y = kgeBiasComp (fun _ : ι ↦ θ) y ^ 2 + 2 := by
  have hcorr0 : empiricalCorrelation (fun _ : ι ↦ θ) y = 0 := by
    rw [empiricalCorrelation_def, sampleCovariance_const_left, zero_div]
  rw [klingGuptaLoss_def, kgeVarComp_apply, sampleStdDev_const, zero_div, sub_zero,
    kgeCorrComp_apply, hcorr0, sub_zero]
  ring

/-- Perfect-prediction vanishing of `klingGuptaLoss` on admissible targets (`sampleMean y ≠ 0`,
`0 < sampleVariance y`). -/
theorem klingGuptaLoss_self {y : ι → ℝ} (hy_mean : sampleMean y ≠ 0)
    (hy_var : 0 < sampleVariance y) :
    klingGuptaLoss y y = 0 := by
  have hy_std : 0 < sampleStdDev y := (sampleStdDev_pos_iff_sampleVariance_pos y).mpr hy_var
  rw [klingGuptaLoss_eq_sum_sq, div_self hy_mean, div_self hy_std.ne',
    empiricalCorrelation_self hy_var]
  norm_num

/-- Perfect-prediction attainment `klingGuptaEfficiency y y = 1` on admissible targets
(`sampleMean y ≠ 0`, `0 < sampleVariance y`). -/
theorem klingGuptaEfficiency_self {y : ι → ℝ} (hy_mean : sampleMean y ≠ 0)
    (hy_var : 0 < sampleVariance y) :
    klingGuptaEfficiency y y = 1 := by
  rw [klingGuptaEfficiency_def, klingGuptaLoss_self hy_mean hy_var, Real.sqrt_zero, sub_zero]

/-- Uniqueness of the zero of `klingGuptaLoss`: under the domain guards `sampleMean y ≠ 0`,
`0 < sampleVariance y`, and `0 < sampleVariance z`, `klingGuptaLoss z y = 0` holds if and only if
`z = y`. -/
theorem klingGuptaLoss_eq_zero_iff {z y : ι → ℝ} (hy_mean : sampleMean y ≠ 0)
    (hy_var : 0 < sampleVariance y) (hz_var : 0 < sampleVariance z) :
    klingGuptaLoss z y = 0 ↔ z = y := by
  constructor
  · intro hloss
    have hy_std : 0 < sampleStdDev y := (sampleStdDev_pos_iff_sampleVariance_pos y).mpr hy_var
    have hb2 : kgeBiasComp z y ^ 2 = 0 := by
      nlinarith [klingGuptaLoss_def z y, sq_nonneg (kgeBiasComp z y),
        sq_nonneg (kgeVarComp z y), sq_nonneg (kgeCorrComp z y)]
    have hv2 : kgeVarComp z y ^ 2 = 0 := by
      nlinarith [klingGuptaLoss_def z y, sq_nonneg (kgeBiasComp z y),
        sq_nonneg (kgeVarComp z y), sq_nonneg (kgeCorrComp z y)]
    have hc2 : kgeCorrComp z y ^ 2 = 0 := by
      nlinarith [klingGuptaLoss_def z y, sq_nonneg (kgeBiasComp z y),
        sq_nonneg (kgeVarComp z y), sq_nonneg (kgeCorrComp z y)]
    have hmean : sampleMean z = sampleMean y := by
      have hb : 1 - sampleMean z / sampleMean y = 0 := sq_eq_zero_iff.mp hb2
      exact (div_eq_one_iff_eq hy_mean).mp (sub_eq_zero.mp hb).symm
    have hstd : sampleStdDev z = sampleStdDev y := by
      have hv : 1 - sampleStdDev z / sampleStdDev y = 0 := sq_eq_zero_iff.mp hv2
      exact (div_eq_one_iff_eq hy_std.ne').mp (sub_eq_zero.mp hv).symm
    have hcorr : empiricalCorrelation z y = 1 := by
      have hc : 1 - empiricalCorrelation z y = 0 := sq_eq_zero_iff.mp hc2
      linarith
    obtain ⟨a, ha_pos, hcz⟩ := (empiricalCorrelation_eq_one_iff hz_var hy_var).mp hcorr
    have hy_norm : 0 < centeredL2Norm y :=
      (centeredL2Norm_pos_iff_exists_ne y).mpr ((sampleVariance_pos_iff y).mp hy_var)
    have hnorm_eq : centeredL2Norm z = centeredL2Norm y := by
      have : Nonempty ι := nonempty_of_sampleVariance_pos hy_var
      have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      have hvar_eq : sampleVariance z = sampleVariance y := by
        rw [← sampleStdDev_sq z, ← sampleStdDev_sq y, hstd]
      rw [sampleVariance_eq_centeredL2Norm_sq_div,
        sampleVariance_eq_centeredL2Norm_sq_div, div_left_inj₀ hn_pos.ne'] at hvar_eq
      nlinarith [centeredL2Norm_nonneg z, centeredL2Norm_nonneg y]
    have hnorm_scale : centeredL2Norm z = a * centeredL2Norm y := by
      rw [centeredL2Norm_apply, hcz]
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
      rw [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha_pos.le, ← centeredL2Norm_apply]
    have ha_one : a = 1 := by
      nlinarith [hy_norm]
    ext i
    have hci : centerVec z i = centerVec y i := by
      simpa [ha_one] using congrFun hcz i
    rw [centerVec_apply, centerVec_apply, hmean] at hci
    linarith
  · rintro rfl
    exact klingGuptaLoss_self hy_mean hy_var

/-- Uniqueness of unit `klingGuptaEfficiency`: under `sampleMean y ≠ 0`, `0 < sampleVariance y`,
and `0 < sampleVariance z`, `klingGuptaEfficiency z y = 1` holds if and only if `z = y`. -/
theorem klingGuptaEfficiency_eq_one_iff {z y : ι → ℝ} (hy_mean : sampleMean y ≠ 0)
    (hy_var : 0 < sampleVariance y) (hz_var : 0 < sampleVariance z) :
    klingGuptaEfficiency z y = 1 ↔ z = y := by
  rw [klingGuptaEfficiency_def, sub_eq_self, Real.sqrt_eq_zero (klingGuptaLoss_nonneg z y),
    klingGuptaLoss_eq_zero_iff hy_mean hy_var hz_var]

/-- On admissible targets (`sampleMean y ≠ 0`, `0 < sampleVariance y`), `y` globally minimizes
`z ↦ klingGuptaLoss z y` on `{z : ι → ℝ | 0 < sampleVariance z}`. -/
theorem isMinOn_klingGuptaLoss_self {y : ι → ℝ} (hy_mean : sampleMean y ≠ 0)
    (hy_var : 0 < sampleVariance y) :
    IsMinOn (fun z ↦ klingGuptaLoss z y) {z : ι → ℝ | 0 < sampleVariance z} y := by
  intro z _
  change klingGuptaLoss y y ≤ klingGuptaLoss z y
  rw [klingGuptaLoss_self hy_mean hy_var]
  exact klingGuptaLoss_nonneg z y

/-- `y` is the unique global minimizer of `w ↦ klingGuptaLoss w y` among admissible nonconstant
predictions `z ∈ {w : ι → ℝ | 0 < sampleVariance w}`. -/
theorem isMinOn_klingGuptaLoss_iff_eq {z y : ι → ℝ} (hy_mean : sampleMean y ≠ 0)
    (hy_var : 0 < sampleVariance y) (hz_var : 0 < sampleVariance z) :
    IsMinOn (fun w ↦ klingGuptaLoss w y) {w : ι → ℝ | 0 < sampleVariance w} z ↔ z = y := by
  constructor
  · intro hmin
    have hle : klingGuptaLoss z y ≤ klingGuptaLoss y y := hmin hy_var
    rw [klingGuptaLoss_self hy_mean hy_var] at hle
    exact (klingGuptaLoss_eq_zero_iff hy_mean hy_var hz_var).mp
      (le_antisymm hle (klingGuptaLoss_nonneg z y))
  · rintro rfl
    exact isMinOn_klingGuptaLoss_self hy_mean hy_var

/-- On admissible targets (`sampleMean y ≠ 0`, `0 < sampleVariance y`), `y` globally maximizes
`z ↦ klingGuptaEfficiency z y` on `{z : ι → ℝ | 0 < sampleVariance z}`. -/
theorem isMaxOn_klingGuptaEfficiency_self {y : ι → ℝ} (hy_mean : sampleMean y ≠ 0)
    (hy_var : 0 < sampleVariance y) :
    IsMaxOn (fun z ↦ klingGuptaEfficiency z y) {z : ι → ℝ | 0 < sampleVariance z} y :=
  isMinOn_klingGuptaLoss_iff_isMaxOn_klingGuptaEfficiency.mp
    (isMinOn_klingGuptaLoss_self hy_mean hy_var)

/-- `y` is the unique global maximizer of `w ↦ klingGuptaEfficiency w y` among admissible
nonconstant predictions `z ∈ {w : ι → ℝ | 0 < sampleVariance w}`. -/
theorem isMaxOn_klingGuptaEfficiency_iff_eq {z y : ι → ℝ} (hy_mean : sampleMean y ≠ 0)
    (hy_var : 0 < sampleVariance y) (hz_var : 0 < sampleVariance z) :
    IsMaxOn (fun w ↦ klingGuptaEfficiency w y) {w : ι → ℝ | 0 < sampleVariance w} z ↔ z = y :=
  (isMinOn_klingGuptaLoss_iff_isMaxOn_klingGuptaEfficiency (M := id)).symm.trans
    (isMinOn_klingGuptaLoss_iff_eq hy_mean hy_var hz_var)

end KlingGupta

/-! ### Concrete `Fin 3 → ℝ` Benchmark and Domain-Guard Sharpness Witnesses -/

section FinThreeWitnesses

/-- Non-vacuity and ranking-reversal benchmark on `Fin 3 → ℝ`: for `y = ![1, 2, 3]`
(`sampleMean y = 2 ≠ 0`, `0 < sampleVariance y = 2 / 3`), there exists a variance-matched,
mean-matched, uncorrelated vector `z : Fin 3 → ℝ` (`0 < sampleVariance z`) achieving
`klingGuptaLoss z y = 1` and `klingGuptaEfficiency z y = 0` while `nashSutcliffeEfficiency z y = -1`
falls strictly below the constant mean-climatology benchmark `0`. -/
theorem exists_finThree_klingGupta_benchmark :
    ∃ z y : Fin 3 → ℝ,
      sampleMean y ≠ 0 ∧ 0 < sampleVariance y ∧ 0 < sampleVariance z ∧
      sampleMean z = sampleMean y ∧ sampleStdDev z = sampleStdDev y ∧
      empiricalCorrelation z y = 0 ∧
      klingGuptaLoss y y = 0 ∧ klingGuptaEfficiency y y = 1 ∧
      klingGuptaLoss z y = 1 ∧ klingGuptaEfficiency z y = 0 ∧
      nashSutcliffeEfficiency z y < nashSutcliffeEfficiency (fun _ ↦ sampleMean y) y := by
  let y : Fin 3 → ℝ := ![1, 2, 3]
  let u : Fin 3 → ℝ := ![1, -2, 1]
  let z : Fin 3 → ℝ := fun i ↦ 2 + (1 / √3) * u i
  have hy_mean : sampleMean y = 2 := by
    rw [sampleMean_apply, Fin.sum_univ_three, Fintype.card_fin]
    norm_num [y]
  have hy_var : sampleVariance y = 2 / 3 := by
    rw [sampleVariance_def, sampleCentralMoment_def, hy_mean, Fin.sum_univ_three, Fintype.card_fin]
    norm_num [y]
  have hy_var_pos : 0 < sampleVariance y := by rw [hy_var]; norm_num
  have hu_mean : sampleMean u = 0 := by
    rw [sampleMean_apply, Fin.sum_univ_three, Fintype.card_fin]
    norm_num [u]
  have hu_var : sampleVariance u = 2 := by
    rw [sampleVariance_def, sampleCentralMoment_def, hu_mean, Fin.sum_univ_three, Fintype.card_fin]
    norm_num [u]
  have hz_eq_add : z = fun i ↦ ((1 / √3) * u i) + 2 := by
    ext i; dsimp [z]; ring
  have hz_mean : sampleMean z = 2 := by
    rw [hz_eq_add, sampleMean_add_const, sampleMean_const_mul, hu_mean]
    norm_num
  have hz_var : sampleVariance z = 2 / 3 := by
    rw [hz_eq_add, sampleVariance_add_const, sampleVariance_const_mul, hu_var, div_pow, one_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  have hz_var_pos : 0 < sampleVariance z := by rw [hz_var]; norm_num
  have hstd_eq : sampleStdDev z = sampleStdDev y := by
    rw [sampleStdDev_def, sampleStdDev_def, hz_var, hy_var]
  have hcov_uy : sampleCovariance u y = 0 := by
    rw [sampleCovariance_def, hu_mean, hy_mean, Fin.sum_univ_three, Fintype.card_fin]
    norm_num [u, y]
  have hcov_zy : sampleCovariance z y = 0 := by
    rw [hz_eq_add, sampleCovariance_add_const_left, sampleCovariance_const_mul_left, hcov_uy,
      mul_zero]
  have hcorr_zy : empiricalCorrelation z y = 0 := by
    rw [empiricalCorrelation_def, hcov_zy, zero_div]
  have hmean_eq : sampleMean z = sampleMean y := hz_mean.trans hy_mean.symm
  have hy_mean_ne : sampleMean y ≠ 0 := by rw [hy_mean]; norm_num
  have hmse_zy : sampleMSEVec z y = 4 / 3 := by
    rw [sampleMSEVec_eq_bias_sq_add_var_sub_cov, hz_mean, hy_mean, hz_var, hy_var, hcov_zy]
    norm_num
  have hnse_zy : nashSutcliffeEfficiency z y = -1 := by
    rw [nashSutcliffeEfficiency_eq_one_sub_div_sampleVariance, hmse_zy, hy_var]
    norm_num
  refine ⟨z, y, hy_mean_ne, hy_var_pos, hz_var_pos, hmean_eq, hstd_eq, hcorr_zy,
    klingGuptaLoss_self hy_mean_ne hy_var_pos,
    klingGuptaEfficiency_self hy_mean_ne hy_var_pos,
    klingGuptaLoss_of_uncorrelated_matched_moments hmean_eq hstd_eq hcorr_zy hy_mean_ne hy_var_pos,
    klingGuptaEfficiency_of_uncorrelated_matched_moments hmean_eq hstd_eq hcorr_zy hy_mean_ne
      hy_var_pos, ?_⟩
  rw [hnse_zy, nashSutcliffeEfficiency_const_sampleMean hy_var_pos]
  norm_num

/-- Sharpness of the `sampleMean y ≠ 0` guard in `klingGuptaLoss_eq_zero_iff` and
`klingGuptaEfficiency_eq_one_iff`: on `Fin 3 → ℝ`, `y = ![-1, 0, 1]` has `0 < sampleVariance y`
and `sampleMean y = 0`, and under totalized real division `klingGuptaLoss y y = 1 ≠ 0` and
`klingGuptaEfficiency y y = 0 ≠ 1`. -/
theorem exists_finThree_klingGuptaLoss_self_ne_zero_of_sampleMean_eq_zero :
    ∃ y : Fin 3 → ℝ,
      sampleMean y = 0 ∧ 0 < sampleVariance y ∧
      klingGuptaLoss y y = 1 ∧ klingGuptaEfficiency y y = 0 := by
  let y : Fin 3 → ℝ := ![-1, 0, 1]
  have hy_mean : sampleMean y = 0 := by
    rw [sampleMean_apply, Fin.sum_univ_three, Fintype.card_fin]
    norm_num [y]
  have hy_var : 0 < sampleVariance y :=
    (sampleVariance_pos_iff y).mpr ⟨0, 1, by norm_num [y]⟩
  have hy_std : 0 < sampleStdDev y := (sampleStdDev_pos_iff_sampleVariance_pos y).mpr hy_var
  have hloss : klingGuptaLoss y y = 1 := by
    rw [klingGuptaLoss_eq_sum_sq, hy_mean, div_zero, div_self hy_std.ne',
      empiricalCorrelation_self hy_var]
    norm_num
  refine ⟨y, hy_mean, hy_var, hloss, ?_⟩
  rw [klingGuptaEfficiency_def, hloss, Real.sqrt_one, sub_self]

/-- Sharpness of the positive-variance domain guard (`0 < sampleVariance`) in
`klingGuptaLoss_eq_zero_iff` and `klingGuptaEfficiency_eq_one_iff`: on `Fin 3 → ℝ`, the nonzero
constant vector `y = ![2, 2, 2]` satisfies `sampleMean y ≠ 0` and `sampleVariance y = 0`, yet
`klingGuptaLoss y y = 2 ≠ 0` and `klingGuptaEfficiency y y = 1 - √2 ≠ 1`. -/
theorem exists_finThree_klingGuptaLoss_self_ne_zero_of_sampleVariance_eq_zero :
    ∃ y : Fin 3 → ℝ,
      sampleMean y ≠ 0 ∧ sampleVariance y = 0 ∧
      klingGuptaLoss y y = 2 ∧ klingGuptaEfficiency y y = 1 - √2 := by
  let y : Fin 3 → ℝ := fun _ ↦ 2
  have hy_mean : sampleMean y = 2 := sampleMean_const 2
  have hy_mean_ne : sampleMean y ≠ 0 := by rw [hy_mean]; norm_num
  have hy_var : sampleVariance y = 0 := sampleVariance_const 2
  have hloss : klingGuptaLoss y y = 2 := by
    rw [klingGuptaLoss_const_left, kgeBiasComp_apply, hy_mean, div_self (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num
  exact ⟨y, hy_mean_ne, hy_var, hloss, by rw [klingGuptaEfficiency_def, hloss]⟩

end FinThreeWitnesses

end Papers.arxiv_2606_09391
