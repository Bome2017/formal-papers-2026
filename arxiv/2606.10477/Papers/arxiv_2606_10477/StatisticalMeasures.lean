module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yun-Soo Park, Hyunmin Choi, Hyoungshick
   Kim, Mun-Kyu Lee, "HE-DAP: Homomorphic Encryption-based Dynamic Adaptive Parameter
   Optimization for Statistical Computation", arXiv:2606.10477,
   https://arxiv.org/abs/2606.10477, DOI: https://doi.org/10.1145/3748522.3779981. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Probability.Moments.Variance
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Encrypted Statistical Measures, Scale Invariance, and Inverse-Square-Root Error Propagation

This module formalizes the four statistical measures evaluated with HE-DAP in Sections 1,
5.2, and 5.3 of Park, Choi, Kim, and Lee, *HE-DAP: Homomorphic Encryption-based Dynamic
Adaptive Parameter Optimization for Statistical Computation* (`arXiv:2606.10477`,
`main.tex`): Z-score normalization (`ZNorm`), skewness
(`Skew`), excess kurtosis (`Kurt`), and the Pearson correlation coefficient (`PCC`).

## Main definitions

* `Papers.arxiv_2606_10477.uniformFinMeasure`: empirical uniform probability measure on
  `Fin n`, bridging sample moments to Mathlib's `ProbabilityTheory.variance` and
  `ProbabilityTheory.covariance`.
* `Papers.arxiv_2606_10477.sampleMean`, `centralMoment`, `sampleVariance`,
  `sampleCovariance`, `sampleInvStd`: empirical moments and inverse standard deviation
  `1 / √(Var(x))`.
* `Papers.arxiv_2606_10477.zScoreNorm`, `sampleSkewness`, `sampleExcessKurtosis`,
  `pearsonCorr`: the four statistical measures evaluated via `1 / √(Var(x))`
  (`main.tex:188, 787-788, 847, 902`).
* `Papers.arxiv_2606_10477.zScoreNormApprox`, `sampleSkewnessApprox`,
  `sampleNormalKurtosisApprox`, `pearsonCorrApprox`: evaluations using an approximate
  inverse square root `sHat` returned by `CryptoInvSqrt`.

## Main results

* `Papers.arxiv_2606_10477.sampleVariance_eq_variance`,
  `Papers.arxiv_2606_10477.sampleCovariance_eq_covariance`: exact identification with
  Mathlib's `ProbabilityTheory.variance` and `ProbabilityTheory.covariance`.
* `Papers.arxiv_2606_10477.pearsonCorr_affine_invariant`,
  `Papers.arxiv_2606_10477.pearsonCorr_div_thousand`: positive-affine and scaling
  invariance of PCC (`main.tex:890`).
* `Papers.arxiv_2606_10477.zScoreNorm_affine_invariant`,
  `Papers.arxiv_2606_10477.sampleSkewness_affine_invariant`,
  `Papers.arxiv_2606_10477.sampleExcessKurtosis_affine_invariant`: positive-affine
  invariance of `ZNorm`, `Skew`, and `Kurt`.
* `Papers.arxiv_2606_10477.abs_pearsonCorr_le_one`: Cauchy–Schwarz bound `|PCC(x, y)| ≤ 1`.
* `Papers.arxiv_2606_10477.zScoreNormApprox_relError_eq`,
  `Papers.arxiv_2606_10477.sampleSkewnessApprox_relError_le`,
  `Papers.arxiv_2606_10477.sampleNormalKurtosisApprox_relError_le`,
  `Papers.arxiv_2606_10477.pearsonCorrApprox_relError_le`: exact propagation of relative
  error in `CryptoInvSqrt` into all four statistical measures (`main.tex:795-797`).
-/

public section

namespace Papers.arxiv_2606_10477

open MeasureTheory ProbabilityTheory

/-! ### Empirical uniform measure and bridge to Mathlib `ProbabilityTheory` -/

/-- Empirical uniform probability measure `(1 / n) • Measure.count` on `Fin n` with the
discrete measurable space. -/
noncomputable def uniformFinMeasure (n : ℕ) : Measure (Fin n) :=
  ((n : ENNReal)⁻¹) • Measure.count

/-- For `n ≠ 0`, `uniformFinMeasure n` is a probability measure on `Fin n`. -/
theorem isProbabilityMeasure_uniformFinMeasure (n : ℕ) [NeZero n] :
    IsProbabilityMeasure (uniformFinMeasure n) := by
  constructor
  unfold uniformFinMeasure
  rw [smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
    Fintype.card_fin]
  have hne0 : (n : ENNReal) ≠ 0 := by exact_mod_cast NeZero.ne n
  exact ENNReal.inv_mul_cancel hne0 (ENNReal.natCast_ne_top n)

/-- Integration against `uniformFinMeasure n` equals the empirical average `(1 / n) ∑ f i`. -/
theorem integral_uniformFinMeasure {n : ℕ} (f : Fin n → ℝ) :
    ∫ i, f i ∂(uniformFinMeasure n) = (n : ℝ)⁻¹ * ∑ i : Fin n, f i := by
  unfold uniformFinMeasure
  rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul,
    integral_fintype Integrable.of_finite]
  simp

/-! ### Empirical moments and statistical measures -/

/-- Empirical sample mean `(1 / n) ∑ x_i`. -/
noncomputable def sampleMean {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, x i

/-- Empirical `k`-th central moment `(1 / n) ∑ (x_i - μ(x))^k`. -/
noncomputable def centralMoment {n : ℕ} (k : ℕ) (x : Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, (x i - sampleMean x) ^ k

/-- Empirical variance `σ²(x) = (1 / n) ∑ (x_i - μ(x))^2` (`main.tex:788`). -/
noncomputable def sampleVariance {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  centralMoment 2 x

/-- Empirical covariance `cov(x, y) = (1 / n) ∑ (x_i - μ(x)) (y_i - μ(y))`. -/
noncomputable def sampleCovariance {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, (x i - sampleMean x) * (y i - sampleMean y)

/-- Inverse standard deviation `1 / √(Var(x))` computed via `CryptoInvSqrt`
(`main.tex:188, 318, 788`). -/
noncomputable def sampleInvStd {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (Real.sqrt (sampleVariance x))⁻¹

/-- `sampleMean x` equals the Bochner expectation under `uniformFinMeasure n`. -/
theorem sampleMean_eq_integral {n : ℕ} (x : Fin n → ℝ) :
    sampleMean x = ∫ i, x i ∂(uniformFinMeasure n) :=
  (integral_uniformFinMeasure x).symm

/-- `sampleCovariance x y` coincides with Mathlib's `ProbabilityTheory.covariance` under
`uniformFinMeasure n`. -/
theorem sampleCovariance_eq_covariance {n : ℕ} (x y : Fin n → ℝ) :
    sampleCovariance x y = covariance x y (uniformFinMeasure n) := by
  rw [covariance, integral_uniformFinMeasure]
  simp only [sampleCovariance, sampleMean_eq_integral]

/-- `sampleVariance x` coincides with Mathlib's `ProbabilityTheory.variance` under
`uniformFinMeasure n`. -/
theorem sampleVariance_eq_variance {n : ℕ} (x : Fin n → ℝ) :
    sampleVariance x = variance x (uniformFinMeasure n) := by
  have hcov : covariance x x (uniformFinMeasure n) = variance x (uniformFinMeasure n) :=
    covariance_self (Measurable.of_discrete.aemeasurable)
  rw [← hcov, ← sampleCovariance_eq_covariance]
  simp only [sampleVariance, centralMoment, sampleCovariance, sq]

/-- `sampleVariance x` is nonnegative. -/
theorem sampleVariance_nonneg {n : ℕ} (x : Fin n → ℝ) :
    0 ≤ sampleVariance x := by
  unfold sampleVariance centralMoment
  exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Z-score normalization `ZNorm(x)_i = (x_i - μ(x)) / √(Var(x))` (`main.tex:188, 787`). -/
noncomputable def zScoreNorm {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  (x i - sampleMean x) * sampleInvStd x

/-- Sample skewness `Skew(x) = m_3(x) * (1 / √(Var(x)))^3` (`main.tex:188, 787`). -/
noncomputable def sampleSkewness {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  centralMoment 3 x * sampleInvStd x ^ 3

/-- Sample excess kurtosis `Kurt(x) = m_4(x) * (1 / √(Var(x)))^4 - 3`
(`main.tex:188, 787, 847, 902`). -/
noncomputable def sampleExcessKurtosis {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  centralMoment 4 x * sampleInvStd x ^ 4 - 3

/-- Pearson correlation coefficient `PCC(x, y) = cov(x, y) * (1 / √(Var(x))) * (1 / √(Var(y)))`
(`main.tex:188, 787, 890`). -/
noncomputable def pearsonCorr {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  sampleCovariance x y * sampleInvStd x * sampleInvStd y

/-! ### Affine and scale invariance (`main.tex:890`) -/

/-- Sample mean transforms affinely: `μ(c x + b) = c μ(x) + b` for `n > 0`. -/
theorem sampleMean_affine {n : ℕ} [NeZero n] (x : Fin n → ℝ) (c b : ℝ) :
    sampleMean (fun i ↦ c * x i + b) = c * sampleMean x + b := by
  unfold sampleMean
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- The `k`-th central moment is shift-invariant and homogeneous of degree `k`. -/
theorem centralMoment_affine {n : ℕ} [NeZero n] (k : ℕ) (x : Fin n → ℝ) (c b : ℝ) :
    centralMoment k (fun i ↦ c * x i + b) = c ^ k * centralMoment k x := by
  unfold centralMoment
  rw [sampleMean_affine]
  have hterm : ∀ i : Fin n, (c * x i + b - (c * sampleMean x + b)) ^ k =
      c ^ k * (x i - sampleMean x) ^ k := by
    intro i
    have hsub : c * x i + b - (c * sampleMean x + b) = c * (x i - sampleMean x) := by ring
    rw [hsub, mul_pow]
  simp_rw [hterm, ← Finset.mul_sum]
  ring

/-- Sample variance satisfies `Var(c x + b) = c^2 Var(x)`. -/
theorem sampleVariance_affine {n : ℕ} [NeZero n] (x : Fin n → ℝ) (c b : ℝ) :
    sampleVariance (fun i ↦ c * x i + b) = c ^ 2 * sampleVariance x :=
  centralMoment_affine 2 x c b

/-- Sample covariance is bilinear in positive/real scalings and shift-invariant. -/
theorem sampleCovariance_affine {n : ℕ} [NeZero n] (x y : Fin n → ℝ) (c₁ b₁ c₂ b₂ : ℝ) :
    sampleCovariance (fun i ↦ c₁ * x i + b₁) (fun i ↦ c₂ * y i + b₂) =
      c₁ * c₂ * sampleCovariance x y := by
  unfold sampleCovariance
  rw [sampleMean_affine, sampleMean_affine]
  have hterm : ∀ i : Fin n,
      (c₁ * x i + b₁ - (c₁ * sampleMean x + b₁)) *
        (c₂ * y i + b₂ - (c₂ * sampleMean y + b₂)) =
      c₁ * c₂ * ((x i - sampleMean x) * (y i - sampleMean y)) := by
    intro i
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  ring

/-- For `c > 0`, inverse standard deviation scales by `c⁻¹`:
`sampleInvStd (c x + b) = c⁻¹ * sampleInvStd x`. -/
theorem sampleInvStd_affine {n : ℕ} [NeZero n] (x : Fin n → ℝ) {c : ℝ} (hc : 0 < c) (b : ℝ) :
    sampleInvStd (fun i ↦ c * x i + b) = c⁻¹ * sampleInvStd x := by
  unfold sampleInvStd
  rw [sampleVariance_affine, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq (le_of_lt hc),
    mul_inv]

/-- Positive-affine and scale invariance of Pearson correlation coefficient (`main.tex:890`):
for `c₁ > 0`, `c₂ > 0`, and arbitrary shifts `b₁, b₂`,
`PCC(c₁ x + b₁, c₂ y + b₂) = PCC(x, y)`. -/
theorem pearsonCorr_affine_invariant {n : ℕ} [NeZero n] (x y : Fin n → ℝ)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (b₁ b₂ : ℝ) :
    pearsonCorr (fun i ↦ c₁ * x i + b₁) (fun i ↦ c₂ * y i + b₂) = pearsonCorr x y := by
  unfold pearsonCorr
  rw [sampleCovariance_affine, sampleInvStd_affine x hc₁ b₁, sampleInvStd_affine y hc₂ b₂]
  have h1 : c₁ ≠ 0 := ne_of_gt hc₁
  have h2 : c₂ ≠ 0 := ne_of_gt hc₂
  field_simp

/-- Exact scale invariance of PCC under the `1 / 1000` feature rescaling applied to `charges`
on the Medical Cost Insurance dataset (`main.tex:890`). -/
theorem pearsonCorr_div_thousand {n : ℕ} [NeZero n] (x y : Fin n → ℝ) :
    pearsonCorr (fun i ↦ x i / 1000) y = pearsonCorr x y := by
  have h : (fun i ↦ x i / 1000) = (fun i ↦ (1 / 1000 : ℝ) * x i + 0) := by
    funext i; ring
  have hy : y = (fun i ↦ (1 : ℝ) * y i + 0) := by
    funext i; ring
  conv_lhs => rw [h, hy]
  exact pearsonCorr_affine_invariant x y (by norm_num) (by norm_num) 0 0

/-- Positive-affine invariance of Z-score normalization. -/
theorem zScoreNorm_affine_invariant {n : ℕ} [NeZero n] (x : Fin n → ℝ)
    {c : ℝ} (hc : 0 < c) (b : ℝ) (i : Fin n) :
    zScoreNorm (fun j ↦ c * x j + b) i = zScoreNorm x i := by
  unfold zScoreNorm
  rw [sampleMean_affine, sampleInvStd_affine x hc b]
  have hne : c ≠ 0 := ne_of_gt hc
  have hsub : c * x i + b - (c * sampleMean x + b) = c * (x i - sampleMean x) := by ring
  rw [hsub]
  field_simp

/-- Positive-affine invariance of sample skewness. -/
theorem sampleSkewness_affine_invariant {n : ℕ} [NeZero n] (x : Fin n → ℝ)
    {c : ℝ} (hc : 0 < c) (b : ℝ) :
    sampleSkewness (fun j ↦ c * x j + b) = sampleSkewness x := by
  unfold sampleSkewness
  rw [centralMoment_affine 3 x c b, sampleInvStd_affine x hc b, mul_pow]
  have hne : c ≠ 0 := ne_of_gt hc
  field_simp

/-- Positive-affine invariance of sample excess kurtosis. -/
theorem sampleExcessKurtosis_affine_invariant {n : ℕ} [NeZero n] (x : Fin n → ℝ)
    {c : ℝ} (hc : 0 < c) (b : ℝ) :
    sampleExcessKurtosis (fun j ↦ c * x j + b) = sampleExcessKurtosis x := by
  unfold sampleExcessKurtosis
  rw [centralMoment_affine 4 x c b, sampleInvStd_affine x hc b, mul_pow]
  have hne : c ≠ 0 := ne_of_gt hc
  field_simp

/-- Cauchy–Schwarz bound: `|pearsonCorr x y| ≤ 1` for all sample vectors `x, y : Fin n → ℝ`. -/
theorem abs_pearsonCorr_le_one {n : ℕ} (x y : Fin n → ℝ) :
    |pearsonCorr x y| ≤ 1 := by
  by_cases hvx : sampleVariance x = 0
  · simp [pearsonCorr, sampleInvStd, hvx]
  · by_cases hvy : sampleVariance y = 0
    · simp [pearsonCorr, sampleInvStd, hvy]
    · have hvx_pos : 0 < sampleVariance x := lt_of_le_of_ne (sampleVariance_nonneg x) (Ne.symm hvx)
      have hvy_pos : 0 < sampleVariance y := lt_of_le_of_ne (sampleVariance_nonneg y) (Ne.symm hvy)
      have hcs : (∑ i : Fin n, (x i - sampleMean x) * (y i - sampleMean y)) ^ 2 ≤
          (∑ i : Fin n, (x i - sampleMean x) ^ 2) *
            (∑ i : Fin n, (y i - sampleMean y) ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ x i - sampleMean x)
          (fun i ↦ y i - sampleMean y)
      have hcov_sq : sampleCovariance x y ^ 2 ≤ sampleVariance x * sampleVariance y := by
        unfold sampleCovariance sampleVariance centralMoment
        rw [mul_pow]
        have hn2 : 0 ≤ ((n : ℝ)⁻¹) ^ 2 := sq_nonneg _
        have hmul := mul_le_mul_of_nonneg_left hcs hn2
        linarith [hmul]
      have hsq_le : pearsonCorr x y ^ 2 ≤ 1 := by
        unfold pearsonCorr sampleInvStd
        rw [mul_pow, mul_pow, inv_pow, inv_pow,
          Real.sq_sqrt (le_of_lt hvx_pos), Real.sq_sqrt (le_of_lt hvy_pos)]
        have hprod_pos : 0 < sampleVariance x * sampleVariance y := mul_pos hvx_pos hvy_pos
        have hdiv : sampleCovariance x y ^ 2 * (sampleVariance x)⁻¹ * (sampleVariance y)⁻¹ =
            sampleCovariance x y ^ 2 / (sampleVariance x * sampleVariance y) := by
          field_simp
        rw [hdiv, div_le_one hprod_pos]
        exact hcov_sq
      exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

/-! ### Error propagation from approximate `CryptoInvSqrt` (`main.tex:795-797`) -/

/-- Approximate Z-score computed with an approximate inverse standard deviation `sHat`. -/
noncomputable def zScoreNormApprox {n : ℕ} (x : Fin n → ℝ) (sHat : ℝ) (i : Fin n) : ℝ :=
  (x i - sampleMean x) * sHat

/-- Approximate skewness computed with an approximate inverse standard deviation `sHat`. -/
noncomputable def sampleSkewnessApprox {n : ℕ} (x : Fin n → ℝ) (sHat : ℝ) : ℝ :=
  centralMoment 3 x * sHat ^ 3

/-- Approximate normal kurtosis `m_4(x) * sHat^4` computed with approximate `sHat`. -/
noncomputable def sampleNormalKurtosisApprox {n : ℕ} (x : Fin n → ℝ) (sHat : ℝ) : ℝ :=
  centralMoment 4 x * sHat ^ 4

/-- Approximate Pearson correlation computed with approximate inverse standard deviations
`sHatX`, `sHatY`. -/
noncomputable def pearsonCorrApprox {n : ℕ} (x y : Fin n → ℝ) (sHatX sHatY : ℝ) : ℝ :=
  sampleCovariance x y * sHatX * sHatY

/-- Exact relative-error transfer for Z-score normalization: on every non-mean coordinate,
the relative error of `zScoreNormApprox` equals the relative error of `sHat` against
`sampleInvStd x`. -/
theorem zScoreNormApprox_relError_eq {n : ℕ} {x : Fin n → ℝ} {i : Fin n}
    (hvar : 0 < sampleVariance x) (hne : x i ≠ sampleMean x) (sHat : ℝ) :
    |zScoreNormApprox x sHat i - zScoreNorm x i| / |zScoreNorm x i| =
      |sHat - sampleInvStd x| / sampleInvStd x := by
  unfold zScoreNormApprox zScoreNorm
  have hs_pos : 0 < sampleInvStd x := inv_pos.2 (Real.sqrt_pos.2 hvar)
  have hdiff_ne : x i - sampleMean x ≠ 0 := sub_ne_zero.2 hne
  rw [← mul_sub, abs_mul, abs_mul, abs_of_pos hs_pos,
    mul_div_mul_left _ _ (abs_ne_zero.2 hdiff_ne)]

/-- Cubic error-amplification bound for sample skewness: if `sHat` approximates
`sampleInvStd x` with relative error `≤ ε`, then `sampleSkewnessApprox` has relative
error at most `3ε + 3ε² + ε³`. -/
theorem sampleSkewnessApprox_relError_le {n : ℕ} {x : Fin n → ℝ} {sHat ε : ℝ}
    (hvar : 0 < sampleVariance x) (hm3 : centralMoment 3 x ≠ 0)
    (herr : |sHat - sampleInvStd x| / sampleInvStd x ≤ ε) :
    |sampleSkewnessApprox x sHat - sampleSkewness x| / |sampleSkewness x| ≤
      3 * ε + 3 * ε ^ 2 + ε ^ 3 := by
  unfold sampleSkewnessApprox sampleSkewness
  have hs_pos : 0 < sampleInvStd x := inv_pos.2 (Real.sqrt_pos.2 hvar)
  have hs_ne : sampleInvStd x ≠ 0 := ne_of_gt hs_pos
  set u : ℝ := (sHat - sampleInvStd x) / sampleInvStd x
  have hu_le : |u| ≤ ε := by
    have : |u| = |sHat - sampleInvStd x| / sampleInvStd x := by
      rw [abs_div, abs_of_pos hs_pos]
    rwa [this]
  have hsHat : sHat = (1 + u) * sampleInvStd x := by
    dsimp only [u]
    field_simp
    ring
  have hnum : centralMoment 3 x * sHat ^ 3 - centralMoment 3 x * sampleInvStd x ^ 3 =
      (centralMoment 3 x * sampleInvStd x ^ 3) * (3 * u + 3 * u ^ 2 + u ^ 3) := by
    rw [hsHat]
    ring
  have hden_ne : |centralMoment 3 x * sampleInvStd x ^ 3| ≠ 0 :=
    abs_ne_zero.2 (mul_ne_zero hm3 (pow_ne_zero 3 hs_ne))
  rw [hnum, abs_mul, mul_div_cancel_left₀ _ hden_ne]
  have htri : |3 * u + 3 * u ^ 2 + u ^ 3| ≤ 3 * |u| + 3 * |u| ^ 2 + |u| ^ 3 := by
    have h1 := abs_add_le (3 * u + 3 * u ^ 2) (u ^ 3)
    have h2 := abs_add_le (3 * u) (3 * u ^ 2)
    rw [abs_pow] at h1
    rw [abs_mul, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at h2
    linarith
  have hε0 : 0 ≤ ε := le_trans (abs_nonneg u) hu_le
  have hsq : |u| ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ (abs_nonneg u) hu_le 2
  have hcu : |u| ^ 3 ≤ ε ^ 3 := pow_le_pow_left₀ (abs_nonneg u) hu_le 3
  linarith

/-- Quartic error-amplification bound for normal kurtosis `m_4(x) * s^4`: if `sHat`
approximates `sampleInvStd x` with relative error `≤ ε`, then `sampleNormalKurtosisApprox`
has relative error at most `4ε + 6ε² + 4ε³ + ε⁴` (explaining the stronger kurtosis
sensitivity observed in Tables 6 and 7, `main.tex:795-797`). -/
theorem sampleNormalKurtosisApprox_relError_le {n : ℕ} {x : Fin n → ℝ} {sHat ε : ℝ}
    (hvar : 0 < sampleVariance x) (hm4 : centralMoment 4 x ≠ 0)
    (herr : |sHat - sampleInvStd x| / sampleInvStd x ≤ ε) :
    |sampleNormalKurtosisApprox x sHat - centralMoment 4 x * sampleInvStd x ^ 4| /
        |centralMoment 4 x * sampleInvStd x ^ 4| ≤
      4 * ε + 6 * ε ^ 2 + 4 * ε ^ 3 + ε ^ 4 := by
  unfold sampleNormalKurtosisApprox
  have hs_pos : 0 < sampleInvStd x := inv_pos.2 (Real.sqrt_pos.2 hvar)
  have hs_ne : sampleInvStd x ≠ 0 := ne_of_gt hs_pos
  set u : ℝ := (sHat - sampleInvStd x) / sampleInvStd x
  have hu_le : |u| ≤ ε := by
    have : |u| = |sHat - sampleInvStd x| / sampleInvStd x := by
      rw [abs_div, abs_of_pos hs_pos]
    rwa [this]
  have hsHat : sHat = (1 + u) * sampleInvStd x := by
    dsimp only [u]
    field_simp
    ring
  have hnum : centralMoment 4 x * sHat ^ 4 - centralMoment 4 x * sampleInvStd x ^ 4 =
      (centralMoment 4 x * sampleInvStd x ^ 4) *
        (4 * u + 6 * u ^ 2 + 4 * u ^ 3 + u ^ 4) := by
    rw [hsHat]
    ring
  have hden_ne : |centralMoment 4 x * sampleInvStd x ^ 4| ≠ 0 :=
    abs_ne_zero.2 (mul_ne_zero hm4 (pow_ne_zero 4 hs_ne))
  rw [hnum, abs_mul, mul_div_cancel_left₀ _ hden_ne]
  have htri : |4 * u + 6 * u ^ 2 + 4 * u ^ 3 + u ^ 4| ≤
      4 * |u| + 6 * |u| ^ 2 + 4 * |u| ^ 3 + |u| ^ 4 := by
    have h1 := abs_add_le (4 * u + 6 * u ^ 2 + 4 * u ^ 3) (u ^ 4)
    have h2 := abs_add_le (4 * u + 6 * u ^ 2) (4 * u ^ 3)
    have h3 := abs_add_le (4 * u) (6 * u ^ 2)
    rw [abs_pow] at h1
    rw [abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h2
    rw [abs_mul, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      abs_of_pos (by norm_num : (0 : ℝ) < 6)] at h3
    linarith
  have h2 : |u| ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ (abs_nonneg u) hu_le 2
  have h3 : |u| ^ 3 ≤ ε ^ 3 := pow_le_pow_left₀ (abs_nonneg u) hu_le 3
  have h4 : |u| ^ 4 ≤ ε ^ 4 := pow_le_pow_left₀ (abs_nonneg u) hu_le 4
  linarith

/-- Bilinear error-propagation bound for Pearson correlation coefficient: if `sHatX` and
`sHatY` have relative errors `≤ εX` and `≤ εY`, then `pearsonCorrApprox` has relative
error at most `εX + εY + εX * εY`. -/
theorem pearsonCorrApprox_relError_le {n : ℕ} {x y : Fin n → ℝ} {sHatX sHatY εX εY : ℝ}
    (hvx : 0 < sampleVariance x) (hvy : 0 < sampleVariance y)
    (hcov : sampleCovariance x y ≠ 0)
    (herrX : |sHatX - sampleInvStd x| / sampleInvStd x ≤ εX)
    (herrY : |sHatY - sampleInvStd y| / sampleInvStd y ≤ εY) :
    |pearsonCorrApprox x y sHatX sHatY - pearsonCorr x y| / |pearsonCorr x y| ≤
      εX + εY + εX * εY := by
  unfold pearsonCorrApprox pearsonCorr
  have hsx_pos : 0 < sampleInvStd x := inv_pos.2 (Real.sqrt_pos.2 hvx)
  have hsy_pos : 0 < sampleInvStd y := inv_pos.2 (Real.sqrt_pos.2 hvy)
  set ux : ℝ := (sHatX - sampleInvStd x) / sampleInvStd x
  set uy : ℝ := (sHatY - sampleInvStd y) / sampleInvStd y
  have hux : |ux| ≤ εX := by
    have : |ux| = |sHatX - sampleInvStd x| / sampleInvStd x := by
      rw [abs_div, abs_of_pos hsx_pos]
    rwa [this]
  have huy : |uy| ≤ εY := by
    have : |uy| = |sHatY - sampleInvStd y| / sampleInvStd y := by
      rw [abs_div, abs_of_pos hsy_pos]
    rwa [this]
  have hsHatX_eq : sHatX = (1 + ux) * sampleInvStd x := by
    dsimp only [ux]
    have := ne_of_gt hsx_pos
    field_simp
    ring
  have hsHatY_eq : sHatY = (1 + uy) * sampleInvStd y := by
    dsimp only [uy]
    have := ne_of_gt hsy_pos
    field_simp
    ring
  have hnum : sampleCovariance x y * sHatX * sHatY -
        sampleCovariance x y * sampleInvStd x * sampleInvStd y =
      (sampleCovariance x y * sampleInvStd x * sampleInvStd y) * (ux + uy + ux * uy) := by
    rw [hsHatX_eq, hsHatY_eq]
    ring
  have hden_ne : |sampleCovariance x y * sampleInvStd x * sampleInvStd y| ≠ 0 :=
    abs_ne_zero.2 (mul_ne_zero (mul_ne_zero hcov (ne_of_gt hsx_pos)) (ne_of_gt hsy_pos))
  rw [hnum, abs_mul, mul_div_cancel_left₀ _ hden_ne]
  have htri : |ux + uy + ux * uy| ≤ |ux| + |uy| + |ux| * |uy| := by
    calc |ux + uy + ux * uy|
        ≤ |ux + uy| + |ux * uy| := abs_add_le _ _
      _ ≤ |ux| + |uy| + |ux| * |uy| := by
          rw [abs_mul]
          linarith [abs_add_le ux uy]
  have hprod : |ux| * |uy| ≤ εX * εY :=
    mul_le_mul hux huy (abs_nonneg uy) (le_trans (abs_nonneg ux) hux)
  linarith

/-- Concrete non-degenerate intended-domain witness on `Fin 4` showing that all variance,
moment, covariance, and correlation non-degeneracy hypotheses are jointly inhabited. -/
theorem statisticalMeasures_nonvacuous_witness :
    ∃ (x y : Fin 4 → ℝ),
      0 < sampleVariance x ∧ 0 < sampleVariance y ∧
      centralMoment 3 x ≠ 0 ∧ centralMoment 4 x ≠ 0 ∧
      sampleCovariance x y ≠ 0 ∧
      |pearsonCorr x y| ≤ 1 := by
  let x : Fin 4 → ℝ := ![0, 1, 2, 5]
  let y : Fin 4 → ℝ := ![1, 2, 4, 9]
  have hmx : sampleMean x = 2 := by
    unfold sampleMean
    simp [x, Fin.sum_univ_four]
    norm_num
  have hmy : sampleMean y = 4 := by
    unfold sampleMean
    simp [y, Fin.sum_univ_four]
    norm_num
  refine ⟨x, y, ?_, ?_, ?_, ?_, ?_, abs_pearsonCorr_le_one x y⟩
  · unfold sampleVariance centralMoment
    rw [hmx]
    simp [x, Fin.sum_univ_four]
    norm_num
  · unfold sampleVariance centralMoment
    rw [hmy]
    simp [y, Fin.sum_univ_four]
    norm_num
  · unfold centralMoment
    rw [hmx]
    simp [x, Fin.sum_univ_four]
    norm_num
  · unfold centralMoment
    rw [hmx]
    simp [x, Fin.sum_univ_four]
    norm_num
  · unfold sampleCovariance
    rw [hmx, hmy]
    simp [x, y, Fin.sum_univ_four]
    norm_num

end Papers.arxiv_2606_10477

end
