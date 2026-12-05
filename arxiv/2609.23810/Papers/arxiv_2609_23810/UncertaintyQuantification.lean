module

/- Source paper attribution (adapted work):
   Adapted from: Lorenzo Lazzarino, Katherine J. Pearce, and Nathaniel Pritchard,
   "Blind error estimation for CUR approximation", arXiv:2609.23810 (2026),
   https://arxiv.org/abs/2609.23810. Copyright (c) 2026 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization;
   no endorsement by the original authors is implied.
-/

public import PaperLib.Statistics.Resampling.Bootstrap
public import Papers.arxiv_2609_23810.BlindEstimator
public import TauCeti.Data.Fin.Tuple.OrderStatistic

import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Uncertainty Quantification for Blind CUR Error Estimation

Formalization of Section 5 (Gaussian delta-method variance estimation, Horvitz–Thompson sample
variance estimation, and nonparametric bootstrap confidence intervals) of Lorenzo Lazzarino,
Katherine J. Pearce, and Nathaniel Pritchard, *"Blind error estimation for CUR approximation"*
(`arXiv:2609.23810`), inside `namespace Matrix.BlindCUR`:

1. **Gaussian Estimation via the Delta Method and Horvitz–Thompson Sample Variance (Section 5.1)**:
   - `Matrix.BlindCUR.asympSqrtVariance` and `Matrix.BlindCUR.asympSqrtVariance_eq_delta_method`
     formalize the first-order delta-method variance `sqVar / (4 * trueErrSq)` for the root-scale
     Frobenius error estimator.
   - `Matrix.BlindCUR.sketchedColNormSq`, `Matrix.BlindCUR.gaussianVarEstNumerator`, and
     `Matrix.BlindCUR.gaussianVarEst` formalize the sketched column residual squared norms and the
     plug-in Horvitz–Thompson sample variance estimator under uniform extra-column sampling.
   - `Matrix.BlindCUR.gaussianVarEstNumerator_unbiased` proves unbiasedness of
     `gaussianVarEstNumerator` for the exact variance of the squared blind CUR estimator under
     `Matrix.BlindCUR.uniformExtraColMeasure`.
   - `Matrix.BlindCUR.gaussianConfidenceInterval` constructs symmetric classical `z`-intervals, with
     ordering (`gaussianConfidenceInterval_le`, `gaussianConfidenceInterval_lt`) and 95%
     specialization (`gaussianConfidenceInterval_ninetyFive`).
2. **Bootstrap Estimation and Algorithm 1 (Section 5.2)**:
   - `Matrix.BlindCUR.bootstrapSumStat`, `Matrix.BlindCUR.bootstrapCenteredLaw`,
     `Matrix.BlindCUR.integral_bootstrapCenteredLaw_eq_zero`, and
     `Matrix.BlindCUR.variance_bootstrapSumStat_bootstrapSampleLaw` establish zero-centering and
     the exact conditional variance of the bootstrap sum functional under
     `ProbabilityTheory.bootstrapSampleLaw`.
   - `Matrix.BlindCUR.finiteSampleBootstrap_variance_eq_gaussianVarEstNumerator` relates the
     finite-population Rao–Wu scaled and Bessel-corrected bootstrap variance to
     `gaussianVarEstNumerator`.
   - `Matrix.BlindCUR.bootstrapEmpiricalDiffs`, `Matrix.BlindCUR.empiricalQuantile`,
     `Matrix.BlindCUR.empiricalQuantile_mono`, `Matrix.BlindCUR.bootstrapConfidenceInterval`, and
     `Matrix.BlindCUR.bootstrapConfidenceInterval_le` formalize Algorithm 1 and interval ordering.
3. **Joint Concrete Witness**:
   - `Matrix.BlindCUR.exists_uq_joint_witness` instantiates all Gaussian and bootstrap identities,
     unbiased variance estimation, and strictly ordered 95% confidence intervals on a `4 × 5` matrix
     with `r = 2`, `q = 2`, and `N = 3`.

## Main declarations

- `Matrix.BlindCUR.asympSqrtVariance`, `Matrix.BlindCUR.asympSqrtVariance_def`,
  `Matrix.BlindCUR.asympSqrtVariance_zero_left`, `Matrix.BlindCUR.asympSqrtVariance_nonneg`,
  `Matrix.BlindCUR.asympSqrtVariance_eq_delta_method`.
- `Matrix.BlindCUR.sketchedColNormSq`, `Matrix.BlindCUR.sketchedColNormSq_def`,
  `Matrix.BlindCUR.sketchedColNormSq_nonneg`, `Matrix.BlindCUR.sketchedColNormSq_apply`,
  `Matrix.BlindCUR.sum_sketchedColNormSq_eq`.
- `Matrix.BlindCUR.gaussianVarEstNumerator`, `Matrix.BlindCUR.gaussianVarEstNumerator_def`,
  `Matrix.BlindCUR.gaussianVarEstNumerator_zero`, `Matrix.BlindCUR.gaussianVarEstNumerator_const`,
  `Matrix.BlindCUR.gaussianVarEstNumerator_nonneg`,
  `Matrix.BlindCUR.gaussianVarEstNumerator_eq_uniformSampleVarHT`,
  `Matrix.BlindCUR.gaussianVarEstNumerator_unbiased`.
- `Matrix.BlindCUR.gaussianVarEst`, `Matrix.BlindCUR.gaussianVarEst_def`,
  `Matrix.BlindCUR.gaussianVarEst_eq_asympSqrtVariance`, `Matrix.BlindCUR.gaussianVarEst_eq`,
  `Matrix.BlindCUR.gaussianVarEst_nonneg`.
- `Matrix.BlindCUR.gaussianConfidenceInterval`, `Matrix.BlindCUR.gaussianConfidenceInterval_def`,
  `Matrix.BlindCUR.gaussianConfidenceInterval_le`, `Matrix.BlindCUR.gaussianConfidenceInterval_lt`,
  `Matrix.BlindCUR.gaussianConfidenceInterval_ninetyFive`.
- `Matrix.BlindCUR.bootstrapSumStat`, `Matrix.BlindCUR.bootstrapSumStat_def`,
  `Matrix.BlindCUR.bootstrapSumStat_zero`, `Matrix.BlindCUR.bootstrapSumStat_add`,
  `Matrix.BlindCUR.bootstrapSumStat_smul`, `Matrix.BlindCUR.bootstrapSumStat_sketchedColNormSq`,
  `Matrix.BlindCUR.measurable_bootstrapSumStat`,
  `Matrix.BlindCUR.integrable_bootstrapSumStat_bootstrapSampleLaw`,
  `Matrix.BlindCUR.integral_bootstrapSumStat_bootstrapSampleLaw`.
- `Matrix.BlindCUR.bootstrapCenteredLaw`, `Matrix.BlindCUR.bootstrapCenteredLaw_def`,
  `Matrix.BlindCUR.isProbabilityMeasure_bootstrapCenteredLaw`,
  `Matrix.BlindCUR.integral_bootstrapCenteredLaw_eq_zero`,
  `Matrix.BlindCUR.variance_bootstrapSumStat_bootstrapSampleLaw`,
  `Matrix.BlindCUR.finiteSampleBootstrap_variance_eq_gaussianVarEstNumerator`,
  `Matrix.BlindCUR.finiteSampleBootstrap_variance_sketchedColNormSq`.
- `Matrix.BlindCUR.bootstrapEmpiricalDiffs`, `Matrix.BlindCUR.bootstrapEmpiricalDiffs_def`,
  `Matrix.BlindCUR.bootstrapEmpiricalDiffs_apply`, `Matrix.BlindCUR.empiricalQuantile`,
  `Matrix.BlindCUR.empiricalQuantile_def`, `Matrix.BlindCUR.empiricalQuantile_zero_len`,
  `Matrix.BlindCUR.empiricalQuantile_mono`, `Matrix.BlindCUR.exists_eq_empiricalQuantile`,
  `Matrix.BlindCUR.empiricalQuantile_le_iff`, `Matrix.BlindCUR.bootstrapConfidenceInterval`,
  `Matrix.BlindCUR.bootstrapConfidenceInterval_def`,
  `Matrix.BlindCUR.bootstrapConfidenceInterval_le`.
- `Matrix.BlindCUR.exists_uq_joint_witness`.

## Source correspondence

Source: `sections/blindcur_analysis_revision.tex` (Section 5):

- `\label{eq:asym_dixt}`: `Matrix.BlindCUR.asympSqrtVariance`,
  `Matrix.BlindCUR.asympSqrtVariance_eq_delta_method`.
- `\label{eq:varaince-approx}`: `Matrix.BlindCUR.sketchedColNormSq`,
  `Matrix.BlindCUR.gaussianVarEstNumerator`, `Matrix.BlindCUR.gaussianVarEst`,
  `Matrix.BlindCUR.gaussianVarEst_eq`, `Matrix.BlindCUR.gaussianVarEstNumerator_unbiased`,
  `Matrix.BlindCUR.gaussianConfidenceInterval`, `Matrix.BlindCUR.gaussianConfidenceInterval_le`,
  `Matrix.BlindCUR.gaussianConfidenceInterval_ninetyFive`.
- `\label{sec:boot}` and `\label{alg:boot}`: `Matrix.BlindCUR.bootstrapSumStat`,
  `Matrix.BlindCUR.bootstrapCenteredLaw`, `Matrix.BlindCUR.integral_bootstrapCenteredLaw_eq_zero`,
  `Matrix.BlindCUR.variance_bootstrapSumStat_bootstrapSampleLaw`,
  `Matrix.BlindCUR.finiteSampleBootstrap_variance_eq_gaussianVarEstNumerator`,
  `Matrix.BlindCUR.bootstrapEmpiricalDiffs`, `Matrix.BlindCUR.empiricalQuantile`,
  `Matrix.BlindCUR.empiricalQuantile_mono`, `Matrix.BlindCUR.bootstrapConfidenceInterval`,
  `Matrix.BlindCUR.bootstrapConfidenceInterval_le`.

## Formalization notes

- Section 5.2 writes `(n-r - q) / n-r` without parentheses around the denominator `n - r` (the
  accompanying numerical ratio confirms `(n - r - q) / (n - r) = (N - q) / N`), and equating the
  scaled conditional variance of the bootstrap sum statistic to `gaussianVarEstNumerator` combines
  the Rao–Wu finite-population factor `(N - q) / N` with the Bessel factor `q / (q - 1)`
  (`Matrix.BlindCUR.finiteSampleBootstrap_variance_eq_gaussianVarEstNumerator`).
- Algorithm 1 returns square-root bounds
  `[\sqrt{\bar\theta - \Theta_{1-\alpha/2}}, \sqrt{\bar\theta - \Theta_{\alpha/2}}]`; in Lean,
  `Real.sqrt` totalizes negative inputs to `0`, while nonnegativity holds on well-behaved samples
  such as `Matrix.BlindCUR.exists_uq_joint_witness`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ComplexOrder Matrix.Norms.Frobenius ProbabilityTheory

namespace Matrix.BlindCUR

/-! ### 1. Gaussian delta-method variance and Horvitz–Thompson sample variance -/

section GaussianEstimation

/-- First-order delta-method variance `sqVar / (4 * trueErrSq)` for the Frobenius norm estimator
around `trueErrSq = ‖A - A.pinvCurApprox I J‖_F ^ 2`. -/
noncomputable def asympSqrtVariance (sqVar trueErrSq : ℝ) : ℝ :=
  sqVar / (4 * trueErrSq)

/-- Definitional expansion of `Matrix.BlindCUR.asympSqrtVariance`. -/
theorem asympSqrtVariance_def (sqVar trueErrSq : ℝ) :
    asympSqrtVariance sqVar trueErrSq = sqVar / (4 * trueErrSq) := rfl

/-- Zero squared-norm variance yields zero root-scale delta-method variance. -/
@[simp, grind =]
theorem asympSqrtVariance_zero_left (trueErrSq : ℝ) :
    asympSqrtVariance 0 trueErrSq = 0 := by
  simp [asympSqrtVariance_def]

/-- Nonnegativity of `Matrix.BlindCUR.asympSqrtVariance` for nonnegative inputs. -/
theorem asympSqrtVariance_nonneg {sqVar trueErrSq : ℝ} (hsq : 0 ≤ sqVar) (herr : 0 ≤ trueErrSq) :
    0 ≤ asympSqrtVariance sqVar trueErrSq := by
  rw [asympSqrtVariance_def]
  positivity

/-- **Delta-method root-scale variance identity**: for `0 < trueErrSq`, the squared derivative of
`Real.sqrt` at `trueErrSq` times `sqVar` equals `asympSqrtVariance sqVar trueErrSq`. -/
theorem asympSqrtVariance_eq_delta_method {sqVar trueErrSq : ℝ} (hpos : 0 < trueErrSq) :
    (deriv Real.sqrt trueErrSq) ^ 2 * sqVar = asympSqrtVariance sqVar trueErrSq := by
  rw [asympSqrtVariance_def]
  exact ProbabilityTheory.deriv_sqrt_sq_mul hpos sqVar

/-- Squared Euclidean norm `‖(A - A.pinvCurApprox I J) * S_q (:, i)‖_2 ^ 2` of the `i`-th
column of the sketched CUR residual matrix. -/
noncomputable def sketchedColNormSq {𝕜 : Type*} [RCLike 𝕜] {m n s r q : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝕜) (I : Fin s ↪ Fin m) (J : Fin r ↪ Fin n)
    (w : Fin n → ℝ) (Jq : Finset (Fin n)) (hq : Jq.card = q) (i : Fin q) : ℝ :=
  colNormSq ((A - A.pinvCurApprox I J) * extraColSketchMatrix w Jq hq) i

/-- Definitional expansion of `Matrix.BlindCUR.sketchedColNormSq`. -/
theorem sketchedColNormSq_def {𝕜 : Type*} [RCLike 𝕜] {m n s r q : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝕜) (I : Fin s ↪ Fin m) (J : Fin r ↪ Fin n)
    (w : Fin n → ℝ) (Jq : Finset (Fin n)) (hq : Jq.card = q) (i : Fin q) :
    sketchedColNormSq A I J w Jq hq i =
      colNormSq ((A - A.pinvCurApprox I J) * extraColSketchMatrix w Jq hq) i := rfl

/-- Every sketched column squared norm is nonnegative. -/
theorem sketchedColNormSq_nonneg {𝕜 : Type*} [RCLike 𝕜] {m n s r q : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝕜) (I : Fin s ↪ Fin m) (J : Fin r ↪ Fin n)
    (w : Fin n → ℝ) (Jq : Finset (Fin n)) (hq : Jq.card = q) (i : Fin q) :
    0 ≤ sketchedColNormSq A I J w Jq hq i := by
  rw [sketchedColNormSq_def]
  exact colNormSq_nonneg _ _

/-- Entrywise expansion of `Matrix.BlindCUR.sketchedColNormSq` in terms of the original residual
column squared norms and squared weights. -/
@[simp, grind =]
theorem sketchedColNormSq_apply {𝕜 : Type*} [RCLike 𝕜] {m n s r q : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝕜) (I : Fin s ↪ Fin m) (J : Fin r ↪ Fin n)
    (w : Fin n → ℝ) (Jq : Finset (Fin n)) (hq : Jq.card = q) (i : Fin q) :
    sketchedColNormSq A I J w Jq hq i =
      (w (Jq.orderEmbOfFin hq i)) ^ 2 *
        colNormSq (A - A.pinvCurApprox I J) (Jq.orderEmbOfFin hq i) := by
  rw [sketchedColNormSq_def, colNormSq_def, colNormSq_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_extraColSketchMatrix_apply, norm_mul, RCLike.norm_ofReal, mul_pow, sq_abs, mul_comm]

/-- The sum of the `q` sketched column squared norms equals the squared Frobenius norm of the
sketched CUR residual `(A - A.pinvCurApprox I J) * extraColSketchMatrix w Jq hq`. -/
theorem sum_sketchedColNormSq_eq {𝕜 : Type*} [RCLike 𝕜] {m n s r q : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝕜) (I : Fin s ↪ Fin m) (J : Fin r ↪ Fin n)
    (w : Fin n → ℝ) (Jq : Finset (Fin n)) (hq : Jq.card = q) :
    ∑ i : Fin q, sketchedColNormSq A I J w Jq hq i =
      ‖(A - A.pinvCurApprox I J) * extraColSketchMatrix w Jq hq‖ ^ 2 := by
  simp_rw [sketchedColNormSq_def]
  exact (frobenius_norm_sq_eq_sum_colNormSq _).symm

/-- Finite-population Horvitz–Thompson sample variance numerator for the squared blind CUR error
estimator: `(q * (N - q) / (N * (q - 1))) * ∑ i, (z i - (∑ j, z j) / q) ^ 2`. -/
noncomputable def gaussianVarEstNumerator (N q : ℕ) (z : Fin q → ℝ) : ℝ :=
  ((q : ℝ) * ((N : ℝ) - q) / ((N : ℝ) * ((q : ℝ) - 1))) *
    ∑ i : Fin q, (z i - (∑ j : Fin q, z j) / q) ^ 2

/-- Definitional expansion of `Matrix.BlindCUR.gaussianVarEstNumerator`. -/
theorem gaussianVarEstNumerator_def (N q : ℕ) (z : Fin q → ℝ) :
    gaussianVarEstNumerator N q z =
      ((q : ℝ) * ((N : ℝ) - q) / ((N : ℝ) * ((q : ℝ) - 1))) *
        ∑ i : Fin q, (z i - (∑ j : Fin q, z j) / q) ^ 2 := rfl

/-- `Matrix.BlindCUR.gaussianVarEstNumerator` vanishes on the zero vector. -/
@[simp, grind =]
theorem gaussianVarEstNumerator_zero (N q : ℕ) :
    gaussianVarEstNumerator N q 0 = 0 := by
  simp [gaussianVarEstNumerator_def]

/-- `Matrix.BlindCUR.gaussianVarEstNumerator` vanishes on constant vectors. -/
@[simp]
theorem gaussianVarEstNumerator_const (N q : ℕ) (c : ℝ) :
    gaussianVarEstNumerator N q (fun _ ↦ c) = 0 := by
  rw [gaussianVarEstNumerator_def]
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  · have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hq_ne]

/-- For `2 ≤ q ≤ N`, `Matrix.BlindCUR.gaussianVarEstNumerator` is nonnegative. -/
theorem gaussianVarEstNumerator_nonneg {N q : ℕ} (hq2 : 2 ≤ q) (hqN : q ≤ N) (z : Fin q → ℝ) :
    0 ≤ gaussianVarEstNumerator N q z := by
  rw [gaussianVarEstNumerator_def]
  have hNq : (0 : ℝ) ≤ (N : ℝ) - q := sub_nonneg.mpr (Nat.cast_le.mpr hqN)
  have hq1 : (0 : ℝ) ≤ (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
    linarith
  exact mul_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg q) hNq)
    (mul_nonneg (Nat.cast_nonneg N) hq1)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Under uniform `q`-subset sampling on `eligibleCols J` (`1 ≤ q ≤ n - r`),
`gaussianVarEstNumerator (n - r) q (sketchedColNormSq A I J w S hS)` coincides with
`ProbabilityTheory.uniformSampleVarHT (n - r) q S (colNormSq (A - A.pinvCurApprox I J))`. -/
theorem gaussianVarEstNumerator_eq_uniformSampleVarHT {𝕜 : Type*} [RCLike 𝕜] {m n s r q : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝕜) (I : Fin s ↪ Fin m) (J : Fin r ↪ Fin n)
    (hq1 : 1 ≤ q) (hqN : q ≤ n - r) {S : Finset (Fin n)} (hS_sub : S ⊆ eligibleCols J)
    (hS : S.card = q) :
    let μ_unif := uniformExtraColMeasure J q
    let w : Fin n → ℝ := fun ℓ ↦ (Real.sqrt (ProbabilityTheory.inclusionProb μ_unif id ℓ))⁻¹
    gaussianVarEstNumerator (n - r) q (sketchedColNormSq A I J w S hS) =
      ProbabilityTheory.uniformSampleVarHT (n - r) q S (colNormSq (A - A.pinvCurApprox I J)) := by
  intro μ_unif w
  have hw_sq : ∀ ℓ ∈ S, (w ℓ) ^ 2 = ((n - r : ℕ) : ℝ) / (q : ℝ) := fun ℓ hℓ ↦ by
    dsimp only [w]
    rw [inv_pow, Real.sq_sqrt (ProbabilityTheory.inclusionProb_nonneg μ_unif id ℓ),
      inclusionProb_uniformExtraColMeasure J hq1 hqN (hS_sub hℓ), inv_div]
  have hz : ∀ i : Fin q,
      sketchedColNormSq A I J w S hS i =
        (((n - r : ℕ) : ℝ) / (q : ℝ)) *
          colNormSq (A - A.pinvCurApprox I J) (S.orderEmbOfFin hS i) := fun i ↦ by
    rw [sketchedColNormSq_apply, hw_sq _ (Finset.orderEmbOfFin_mem S hS i)]
  have hsum_z :
      ∑ j : Fin q, sketchedColNormSq A I J w S hS j =
        (((n - r : ℕ) : ℝ) / (q : ℝ)) * ∑ ℓ ∈ S, colNormSq (A - A.pinvCurApprox I J) ℓ := by
    simp_rw [hz, ← Finset.mul_sum]
    congr 1
    conv_rhs =>
      rw [← Finset.image_orderEmbOfFin_univ S hS,
        Finset.sum_image (fun a _ b _ hab ↦ (S.orderEmbOfFin hS).injective hab)]
  rw [gaussianVarEstNumerator_def, ProbabilityTheory.uniformSampleVarHT_def]
  congr 1
  simp_rw [hsum_z, hz]
  set avg : ℝ := (((n - r : ℕ) : ℝ) / (q : ℝ) * ∑ j ∈ S, colNormSq (A - A.pinvCurApprox I J) j) / q
  change (∑ i : Fin q,
      ((((n - r : ℕ) : ℝ) / (q : ℝ)) *
        colNormSq (A - A.pinvCurApprox I J) (S.orderEmbOfFin hS i) - avg) ^ 2) =
    ∑ ℓ ∈ S, ((((n - r : ℕ) : ℝ) / (q : ℝ)) * colNormSq (A - A.pinvCurApprox I J) ℓ - avg) ^ 2
  conv_rhs => rw [← Finset.image_orderEmbOfFin_univ S hS]
  rw [Finset.sum_image (fun a _ b _ hab ↦ (S.orderEmbOfFin hS).injective hab)]

/-- Plug-in Gaussian delta-method variance estimator `widehat{Var}` for the Frobenius blind CUR
error `‖(A - A.pinvCurApprox I J) * extraColSketchMatrix w Jq hq‖`. -/
noncomputable def gaussianVarEst {𝕜 : Type*} [RCLike 𝕜] {m n s r : ℕ}
    (N q : ℕ) (A : Matrix (Fin m) (Fin n) 𝕜) (I : Fin s ↪ Fin m) (J : Fin r ↪ Fin n)
    (w : Fin n → ℝ) (Jq : Finset (Fin n)) (hq : Jq.card = q) : ℝ :=
  gaussianVarEstNumerator N q (sketchedColNormSq A I J w Jq hq) /
    (4 * ‖(A - A.pinvCurApprox I J) * extraColSketchMatrix w Jq hq‖ ^ 2)

/-- Definitional expansion of `Matrix.BlindCUR.gaussianVarEst`. -/
theorem gaussianVarEst_def {𝕜 : Type*} [RCLike 𝕜] {m n s r : ℕ}
    (N q : ℕ) (A : Matrix (Fin m) (Fin n) 𝕜) (I : Fin s ↪ Fin m) (J : Fin r ↪ Fin n)
    (w : Fin n → ℝ) (Jq : Finset (Fin n)) (hq : Jq.card = q) :
    gaussianVarEst N q A I J w Jq hq =
      gaussianVarEstNumerator N q (sketchedColNormSq A I J w Jq hq) /
        (4 * ‖(A - A.pinvCurApprox I J) * extraColSketchMatrix w Jq hq‖ ^ 2) := rfl

/-- `Matrix.BlindCUR.gaussianVarEst` is `asympSqrtVariance` applied to the sample-variance
numerator `gaussianVarEstNumerator` and plug-in squared Frobenius error estimate. -/
theorem gaussianVarEst_eq_asympSqrtVariance {𝕜 : Type*} [RCLike 𝕜] {m n s r : ℕ}
    (N q : ℕ) (A : Matrix (Fin m) (Fin n) 𝕜) (I : Fin s ↪ Fin m) (J : Fin r ↪ Fin n)
    (w : Fin n → ℝ) (Jq : Finset (Fin n)) (hq : Jq.card = q) :
    gaussianVarEst N q A I J w Jq hq =
      asympSqrtVariance (gaussianVarEstNumerator N q (sketchedColNormSq A I J w Jq hq))
        (‖(A - A.pinvCurApprox I J) * extraColSketchMatrix w Jq hq‖ ^ 2) := rfl

/-- Expanded formula for `Matrix.BlindCUR.gaussianVarEst` matching the plug-in Horvitz–Thompson
delta-method sample variance. -/
theorem gaussianVarEst_eq {𝕜 : Type*} [RCLike 𝕜] {m n s r : ℕ}
    (N q : ℕ) (A : Matrix (Fin m) (Fin n) 𝕜) (I : Fin s ↪ Fin m) (J : Fin r ↪ Fin n)
    (w : Fin n → ℝ) (Jq : Finset (Fin n)) (hq : Jq.card = q) :
    gaussianVarEst N q A I J w Jq hq =
      ((q : ℝ) * ((N : ℝ) - q) /
          (4 * (N : ℝ) * ((q : ℝ) - 1) *
            ‖(A - A.pinvCurApprox I J) * extraColSketchMatrix w Jq hq‖ ^ 2)) *
        ∑ i : Fin q, (sketchedColNormSq A I J w Jq hq i -
          ‖(A - A.pinvCurApprox I J) * extraColSketchMatrix w Jq hq‖ ^ 2 / q) ^ 2 := by
  rw [gaussianVarEst_def, gaussianVarEstNumerator_def, sum_sketchedColNormSq_eq,
    mul_div_right_comm, div_div]
  congr 2
  ring

/-- For `2 ≤ q ≤ N`, `Matrix.BlindCUR.gaussianVarEst` is nonnegative. -/
theorem gaussianVarEst_nonneg {𝕜 : Type*} [RCLike 𝕜] {m n s r q N : ℕ}
    (hq2 : 2 ≤ q) (hqN : q ≤ N) (A : Matrix (Fin m) (Fin n) 𝕜)
    (I : Fin s ↪ Fin m) (J : Fin r ↪ Fin n) (w : Fin n → ℝ) (Jq : Finset (Fin n))
    (hq : Jq.card = q) :
    0 ≤ gaussianVarEst N q A I J w Jq hq := by
  rw [gaussianVarEst_def]
  exact div_nonneg (gaussianVarEstNumerator_nonneg hq2 hqN _) (by positivity)

/-- Classical Gaussian `z`-confidence interval `[est - zAlpha * √hatVar, est + zAlpha * √hatVar]`.
-/
noncomputable def gaussianConfidenceInterval (est hatVar zAlpha : ℝ) : ℝ × ℝ :=
  (est - zAlpha * Real.sqrt hatVar, est + zAlpha * Real.sqrt hatVar)

/-- Definitional expansion of `Matrix.BlindCUR.gaussianConfidenceInterval`. -/
theorem gaussianConfidenceInterval_def (est hatVar zAlpha : ℝ) :
    gaussianConfidenceInterval est hatVar zAlpha =
      (est - zAlpha * Real.sqrt hatVar, est + zAlpha * Real.sqrt hatVar) := rfl

/-- When `0 ≤ zAlpha`, the lower endpoint of `Matrix.BlindCUR.gaussianConfidenceInterval` is at
most its upper endpoint. -/
theorem gaussianConfidenceInterval_le (est hatVar : ℝ) {zAlpha : ℝ} (hz : 0 ≤ zAlpha) :
    (gaussianConfidenceInterval est hatVar zAlpha).1 ≤
      (gaussianConfidenceInterval est hatVar zAlpha).2 := by
  rw [gaussianConfidenceInterval_def]
  have hnonneg : 0 ≤ zAlpha * Real.sqrt hatVar := mul_nonneg hz (Real.sqrt_nonneg hatVar)
  linarith

/-- When `0 < zAlpha` and `0 < hatVar`, the Gaussian confidence interval is strictly
non-degenerate. -/
theorem gaussianConfidenceInterval_lt (est : ℝ) {hatVar zAlpha : ℝ} (hz : 0 < zAlpha)
    (hv : 0 < hatVar) :
    (gaussianConfidenceInterval est hatVar zAlpha).1 <
      (gaussianConfidenceInterval est hatVar zAlpha).2 := by
  rw [gaussianConfidenceInterval_def]
  have hpos : 0 < zAlpha * Real.sqrt hatVar := mul_pos hz (Real.sqrt_pos.mpr hv)
  linarith

/-- Specialization of `Matrix.BlindCUR.gaussianConfidenceInterval` to the 95% normal quantile
`z_{0.975} = 1.96`. -/
theorem gaussianConfidenceInterval_ninetyFive (est hatVar : ℝ) :
    gaussianConfidenceInterval est hatVar 1.96 =
      (est - 1.96 * Real.sqrt hatVar, est + 1.96 * Real.sqrt hatVar) := rfl

private def eligibleSubtypeEmb {n r : ℕ} (J : Fin r ↪ Fin n) :
    Finset {ℓ : Fin n // ℓ ∈ eligibleCols J} ↪ Finset (Fin n) :=
  (Finset.mapEmbedding (Function.Embedding.subtype (· ∈ eligibleCols J))).toEmbedding

private lemma map_eligibleSubtypeEmb_powersetCard {n r q : ℕ} (J : Fin r ↪ Fin n) :
    ((Finset.univ : Finset {ℓ : Fin n // ℓ ∈ eligibleCols J}).powersetCard q).map
        (eligibleSubtypeEmb J) =
      (eligibleCols J).powersetCard q := by
  ext S
  simp only [Finset.mem_map, Finset.mem_powersetCard, Finset.subset_univ, true_and,
    eligibleSubtypeEmb]
  constructor
  · rintro ⟨T, hTcard, rfl⟩
    exact ⟨fun ℓ hℓ ↦ by obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hℓ; exact u.2, by simp [hTcard]⟩
  · rintro ⟨hSsub, hScard⟩
    refine ⟨S.subtype (· ∈ eligibleCols J), ?_, ?_⟩
    · rw [Finset.card_subtype, Finset.filter_true_of_mem (fun ℓ hℓ ↦ hSsub hℓ)]; exact hScard
    · ext ℓ
      simp only [RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply, Finset.mem_map,
        Finset.mem_subtype, Function.Embedding.subtype_apply, Subtype.exists, exists_and_right,
        exists_eq_right]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hSsub h, h⟩⟩

private lemma uniformExtraColMeasure_eq_map_uniformSubsetMeasure {n r q : ℕ} (J : Fin r ↪ Fin n) :
    uniformExtraColMeasure J q =
      (ProbabilityTheory.uniformSubsetMeasure {ℓ : Fin n // ℓ ∈ eligibleCols J} q).map
        (eligibleSubtypeEmb J) := by
  rw [uniformExtraColMeasure_def, ProbabilityTheory.uniformSubsetMeasure_def,
    Function.Embedding.map_uniformOn_finset, map_eligibleSubtypeEmb_powersetCard]

private lemma ae_mem_powersetCard_uniformOn {α : Type*}
    [MeasurableSpace (Finset α)] [MeasurableSingletonClass (Finset α)] (s : Finset α) (q : ℕ) :
    ∀ᵐ T ∂ProbabilityTheory.uniformOn (s.powersetCard q : Set (Finset α)),
      T ∈ s.powersetCard q := by
  classical
  rw [ae_iff]
  change ProbabilityTheory.uniformOn (s.powersetCard q : Set (Finset α))
    {T : Finset α | T ∉ s.powersetCard q} = 0
  rw [← ProbabilityTheory.uniformOn_inter_self (Finset.finite_toSet _),
    show (s.powersetCard q : Set (Finset α)) ∩ {T : Finset α | T ∉ s.powersetCard q} = ∅ by
      ext T; simp, measure_empty]

/-- **Unbiasedness of the Gaussian sample variance numerator**: for `2 ≤ q ≤ n - r`, under
`uniformExtraColMeasure J q`, the expected value of `gaussianVarEstNumerator` equals the exact
variance of the squared blind CUR error estimator. -/
theorem gaussianVarEstNumerator_unbiased {𝕜 : Type*} [RCLike 𝕜] {m n s r q : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝕜) (I : Fin s ↪ Fin m) (J : Fin r ↪ Fin n)
    (hq2 : 2 ≤ q) (hqN : q ≤ n - r) :
    let μ_unif := uniformExtraColMeasure J q
    let w : Fin n → ℝ := fun ℓ ↦ (Real.sqrt (ProbabilityTheory.inclusionProb μ_unif id ℓ))⁻¹
    ∫ S, (if hS : S.card = q then
        gaussianVarEstNumerator (n - r) q (sketchedColNormSq A I J w S hS) else 0) ∂μ_unif =
      Var[fun S ↦ if hS : S.card = q then
        ‖(A - A.pinvCurApprox I J) * extraColSketchMatrix w S hS‖ ^ 2 else 0; μ_unif] := by
  intro μ_unif w
  have hq1 : 1 ≤ q := by omega
  have hN : 2 ≤ n - r := hq2.trans hqN
  let eligible := eligibleCols J
  let U := {ℓ : Fin n // ℓ ∈ eligible}
  let μU := ProbabilityTheory.uniformSubsetMeasure U q
  let fU : U → ℝ := fun u ↦ colNormSq (A - A.pinvCurApprox I J) u.1
  have hcardU : Fintype.card U = n - r := by rw [Fintype.card_coe, card_eligibleCols]
  have hqU : q ≤ Fintype.card U := hcardU.symm ▸ hqN
  have hU2 : 2 ≤ Fintype.card U := hcardU.symm ▸ hN
  have hprobU : IsProbabilityMeasure μU :=
    ProbabilityTheory.isProbabilityMeasure_uniformSubsetMeasure hqU
  have hmeas_int : AEStronglyMeasurable (fun S : Finset (Fin n) ↦
      if hS : S.card = q then
        gaussianVarEstNumerator (n - r) q (sketchedColNormSq A I J w S hS)
      else 0) (μU.map (eligibleSubtypeEmb J)) :=
    StronglyMeasurable.of_discrete.aestronglyMeasurable
  have hae_mem : ∀ᵐ T ∂μU, T ∈ (Finset.univ : Finset U).powersetCard q := by
    simpa only [μU, ProbabilityTheory.uniformSubsetMeasure_def] using
      ae_mem_powersetCard_uniformOn (Finset.univ : Finset U) q
  have hae_eq : (fun T : Finset U ↦
      if hT : (eligibleSubtypeEmb J T).card = q then
        gaussianVarEstNumerator (n - r) q
          (sketchedColNormSq A I J w (eligibleSubtypeEmb J T) hT)
      else 0) =ᵐ[μU]
      fun T : Finset U ↦ ProbabilityTheory.uniformSampleVarHT (Fintype.card U) q T fU := by
    filter_upwards [hae_mem] with T hT
    have hTcard : T.card = q := (Finset.mem_powersetCard.mp hT).2
    have hScard : (eligibleSubtypeEmb J T).card = q := by
      simp [eligibleSubtypeEmb, hTcard]
    have hSsub : eligibleSubtypeEmb J T ⊆ eligible := fun ℓ hℓ ↦ by
      obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hℓ
      exact u.2
    rw [dite_eq_left_of_eq_true (eq_true hScard),
      gaussianVarEstNumerator_eq_uniformSampleVarHT A I J hq1 hqN hSsub hScard,
      ProbabilityTheory.uniformSampleVarHT_def, ProbabilityTheory.uniformSampleVarHT_def, hcardU]
    simp only [eligibleSubtypeEmb, RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply,
      Finset.sum_map, Function.Embedding.subtype_apply, fU]
    rfl
  have hLHS :
      ∫ S, (if hS : S.card = q then
          gaussianVarEstNumerator (n - r) q (sketchedColNormSq A I J w S hS) else 0) ∂μ_unif =
        Var[ProbabilityTheory.horvitzThompsonEst μU id fU; μU] := by
    dsimp only [μ_unif]
    rw [uniformExtraColMeasure_eq_map_uniformSubsetMeasure J,
      integral_map Measurable.of_discrete.aemeasurable hmeas_int,
      integral_congr_ae hae_eq,
      ProbabilityTheory.integral_uniformSampleVarHT_uniformSubsetMeasure hq2 hqU fU]
  have hsum1 : ∑ u : U, fU u = ∑ ℓ ∈ eligible, colNormSq (A - A.pinvCurApprox I J) ℓ := by
    rw [Finset.univ_eq_attach]
    exact Finset.sum_coe_sort eligible (colNormSq (A - A.pinvCurApprox I J))
  have hsum2 : ∑ u : U, fU u ^ 2 = ∑ ℓ ∈ eligible, colNormSq (A - A.pinvCurApprox I J) ℓ ^ 2 := by
    rw [Finset.univ_eq_attach]
    exact Finset.sum_coe_sort eligible (fun ℓ ↦ colNormSq (A - A.pinvCurApprox I J) ℓ ^ 2)
  rw [hLHS, ProbabilityTheory.variance_horvitzThompsonEst_uniformSubsetMeasure hU2 hq1 hqU fU,
    hcardU, hsum1, hsum2, ← blindErrorSq_uniform_variance A I J hN hq1 hqN]

end GaussianEstimation

/-! ### 2. Nonparametric bootstrap and empirical confidence intervals -/

section BootstrapEstimation

/-- Total-sum functional `t(z) = ∑ i, z i` used in the bootstrap confidence interval algorithm. -/
def bootstrapSumStat {q : ℕ} (z : Fin q → ℝ) : ℝ :=
  ∑ i : Fin q, z i

/-- Definitional expansion of `Matrix.BlindCUR.bootstrapSumStat`. -/
theorem bootstrapSumStat_def {q : ℕ} (z : Fin q → ℝ) :
    bootstrapSumStat z = ∑ i : Fin q, z i := rfl

/-- `Matrix.BlindCUR.bootstrapSumStat` vanishes at `0`. -/
@[simp, grind =]
theorem bootstrapSumStat_zero (q : ℕ) :
    bootstrapSumStat (0 : Fin q → ℝ) = 0 := by
  simp [bootstrapSumStat_def]

/-- Additivity of `Matrix.BlindCUR.bootstrapSumStat`. -/
theorem bootstrapSumStat_add {q : ℕ} (z₁ z₂ : Fin q → ℝ) :
    bootstrapSumStat (z₁ + z₂) = bootstrapSumStat z₁ + bootstrapSumStat z₂ := by
  simp only [bootstrapSumStat_def, Pi.add_apply, Finset.sum_add_distrib]

/-- Scalar homogeneity of `Matrix.BlindCUR.bootstrapSumStat`. -/
theorem bootstrapSumStat_smul {q : ℕ} (c : ℝ) (z : Fin q → ℝ) :
    bootstrapSumStat (c • z) = c * bootstrapSumStat z := by
  simp only [bootstrapSumStat_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]

/-- Applying `Matrix.BlindCUR.bootstrapSumStat` to `sketchedColNormSq` recovers the squared
Frobenius error estimate `‖(A - A.pinvCurApprox I J) * extraColSketchMatrix w Jq hq‖ ^ 2`. -/
theorem bootstrapSumStat_sketchedColNormSq {𝕜 : Type*} [RCLike 𝕜] {m n s r q : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝕜) (I : Fin s ↪ Fin m) (J : Fin r ↪ Fin n)
    (w : Fin n → ℝ) (Jq : Finset (Fin n)) (hq : Jq.card = q) :
    bootstrapSumStat (sketchedColNormSq A I J w Jq hq) =
      ‖(A - A.pinvCurApprox I J) * extraColSketchMatrix w Jq hq‖ ^ 2 :=
  sum_sketchedColNormSq_eq A I J w Jq hq

/-- Measurability of `Matrix.BlindCUR.bootstrapSumStat` on `Fin q → ℝ`. -/
@[fun_prop]
theorem measurable_bootstrapSumStat {q : ℕ} : Measurable (bootstrapSumStat (q := q)) :=
  Finset.measurable_fun_sum Finset.univ fun i _ ↦ measurable_pi_apply i

/-- Integrability of `Matrix.BlindCUR.bootstrapSumStat` under `bootstrapSampleLaw (Fin q) z`. -/
theorem integrable_bootstrapSumStat_bootstrapSampleLaw {q : ℕ} [NeZero q] (z : Fin q → ℝ) :
    Integrable bootstrapSumStat (ProbabilityTheory.bootstrapSampleLaw (Fin q) z) := by
  rw [ProbabilityTheory.bootstrapSampleLaw_eq_map_uniformOn]
  refine (integrable_map_measure measurable_bootstrapSumStat.aestronglyMeasurable
    (measurable_of_finite _).aemeasurable).mpr ?_
  exact Integrable.of_finite

/-- Under `ProbabilityTheory.bootstrapSampleLaw (Fin q) z`, the conditional expectation of
`bootstrapSumStat` equals `bootstrapSumStat z`. -/
theorem integral_bootstrapSumStat_bootstrapSampleLaw {q : ℕ} [NeZero q] (z : Fin q → ℝ) :
    ∫ w : Fin q → ℝ, bootstrapSumStat w ∂(ProbabilityTheory.bootstrapSampleLaw (Fin q) z) =
      bootstrapSumStat z := by
  have hmean := ProbabilityTheory.integral_sampleMean_bootstrapSampleLaw
    (ι := Fin q) (κ := Fin q) measurable_id z
  simp only [id_eq, Fintype.card_fin] at hmean
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hmul := congrArg ((q : ℝ) * ·) hmean
  rw [← integral_const_mul, ← mul_assoc, mul_inv_cancel₀ hq_ne, one_mul] at hmul
  simpa only [bootstrapSumStat_def, ← mul_assoc, mul_inv_cancel₀ hq_ne, one_mul] using hmul

/-- Centered bootstrap distribution of `t(w) - t(z)` under `ProbabilityTheory.bootstrapLaw` for
the sum statistic `bootstrapSumStat`. -/
noncomputable def bootstrapCenteredLaw {q : ℕ} [NeZero q] (z : Fin q → ℝ) : Measure ℝ :=
  ProbabilityTheory.bootstrapLaw (Fin q) (fun w ↦ bootstrapSumStat w - bootstrapSumStat z) z

/-- Definitional expansion of `Matrix.BlindCUR.bootstrapCenteredLaw`. -/
theorem bootstrapCenteredLaw_def {q : ℕ} [NeZero q] (z : Fin q → ℝ) :
    bootstrapCenteredLaw z =
      ProbabilityTheory.bootstrapLaw (Fin q) (fun w ↦ bootstrapSumStat w - bootstrapSumStat z) z :=
  rfl

/-- `Matrix.BlindCUR.bootstrapCenteredLaw z` is a probability measure on `ℝ`. -/
instance isProbabilityMeasure_bootstrapCenteredLaw {q : ℕ} [NeZero q] (z : Fin q → ℝ) :
    IsProbabilityMeasure (bootstrapCenteredLaw z) :=
  ProbabilityTheory.isProbabilityMeasure_bootstrapLaw_of_measurable
    (measurable_bootstrapSumStat.sub measurable_const) z

/-- The centered bootstrap law `Matrix.BlindCUR.bootstrapCenteredLaw z` has expectation `0`. -/
theorem integral_bootstrapCenteredLaw_eq_zero {q : ℕ} [NeZero q] (z : Fin q → ℝ) :
    ∫ t : ℝ, t ∂(bootstrapCenteredLaw z) = 0 := by
  have hT : Measurable (fun w : Fin q → ℝ ↦ bootstrapSumStat w - bootstrapSumStat z) :=
    measurable_bootstrapSumStat.sub measurable_const
  rw [bootstrapCenteredLaw_def, ProbabilityTheory.bootstrapLaw_def,
    show (∫ t : ℝ, t ∂(ProbabilityTheory.bootstrapSampleLaw (Fin q) z).map
        (fun w ↦ bootstrapSumStat w - bootstrapSumStat z)) =
      ∫ t : ℝ, id t ∂(ProbabilityTheory.bootstrapSampleLaw (Fin q) z).map
        (fun w ↦ bootstrapSumStat w - bootstrapSumStat z) from rfl,
    integral_map hT.aemeasurable stronglyMeasurable_id.aestronglyMeasurable,
    show (fun w : Fin q → ℝ ↦ id (bootstrapSumStat w - bootstrapSumStat z)) =
      fun w ↦ bootstrapSumStat w - bootstrapSumStat z from rfl,
    integral_sub (integrable_bootstrapSumStat_bootstrapSampleLaw z) (integrable_const _),
    integral_const, probReal_univ, one_smul, integral_bootstrapSumStat_bootstrapSampleLaw,
    sub_self]

/-- Conditional bootstrap variance of the sum statistic `Matrix.BlindCUR.bootstrapSumStat`:
`Var[bootstrapSumStat; bootstrapSampleLaw (Fin q) z] = ∑ i, (z i - bootstrapSumStat z / q) ^ 2`.
-/
theorem variance_bootstrapSumStat_bootstrapSampleLaw {q : ℕ} [NeZero q] (z : Fin q → ℝ) :
    Var[bootstrapSumStat; ProbabilityTheory.bootstrapSampleLaw (Fin q) z] =
      ∑ i : Fin q, (z i - bootstrapSumStat z / q) ^ 2 := by
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hvar := ProbabilityTheory.variance_sampleMean_bootstrapSampleLaw
    (ι := Fin q) (κ := Fin q) measurable_id z
  simp only [id_eq, Fintype.card_fin] at hvar
  have hfun : (bootstrapSumStat : (Fin q → ℝ) → ℝ) =
      fun y : Fin q → ℝ ↦ (q : ℝ) * (((q : ℝ)⁻¹ * ∑ i : Fin q, y i)) := by
    funext y
    rw [bootstrapSumStat_def, ← mul_assoc, mul_inv_cancel₀ hq_ne, one_mul]
  rw [hfun, variance_const_mul, hvar, ← mul_assoc, ← sq,
    mul_inv_cancel₀ (pow_ne_zero 2 hq_ne), one_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← hfun, bootstrapSumStat_def, div_eq_inv_mul]

/-- Exact equality between the Bessel-corrected, Rao–Wu finite-population-scaled conditional
bootstrap variance and `Matrix.BlindCUR.gaussianVarEstNumerator`. -/
theorem finiteSampleBootstrap_variance_eq_gaussianVarEstNumerator {q : ℕ} [NeZero q] (N : ℕ)
    (z : Fin q → ℝ) :
    ((q : ℝ) / ((q : ℝ) - 1)) * (((N : ℝ) - q) / (N : ℝ)) *
        Var[bootstrapSumStat; ProbabilityTheory.bootstrapSampleLaw (Fin q) z] =
      gaussianVarEstNumerator N q z := by
  rw [variance_bootstrapSumStat_bootstrapSampleLaw, gaussianVarEstNumerator_def,
    div_mul_div_comm, mul_comm ((q : ℝ) - 1) (N : ℝ)]
  congr 2

/-- Finite-sample bootstrap variance of `sketchedColNormSq` coincides with
`ProbabilityTheory.uniformSampleVarHT` under uniform extra-column sampling (`2 ≤ q ≤ n - r`). -/
theorem finiteSampleBootstrap_variance_sketchedColNormSq {𝕜 : Type*} [RCLike 𝕜]
    {m n s r q : ℕ} [NeZero q] (A : Matrix (Fin m) (Fin n) 𝕜) (I : Fin s ↪ Fin m)
    (J : Fin r ↪ Fin n) (hq2 : 2 ≤ q) (hqN : q ≤ n - r) {S : Finset (Fin n)}
    (hS_sub : S ⊆ eligibleCols J) (hS : S.card = q) :
    let μ_unif := uniformExtraColMeasure J q
    let w : Fin n → ℝ := fun ℓ ↦ (Real.sqrt (ProbabilityTheory.inclusionProb μ_unif id ℓ))⁻¹
    ((q : ℝ) / ((q : ℝ) - 1)) * ((((n - r : ℕ) : ℝ) - q) / ((n - r : ℕ) : ℝ)) *
        Var[bootstrapSumStat;
          ProbabilityTheory.bootstrapSampleLaw (Fin q) (sketchedColNormSq A I J w S hS)] =
      ProbabilityTheory.uniformSampleVarHT (n - r) q S (colNormSq (A - A.pinvCurApprox I J)) := by
  intro μ_unif w
  rw [finiteSampleBootstrap_variance_eq_gaussianVarEstNumerator (n - r)
    (sketchedColNormSq A I J w S hS),
    gaussianVarEstNumerator_eq_uniformSampleVarHT A I J (by omega) hqN hS_sub hS]

/-- Centered empirical bootstrap replicate differences `θ̂_{(i)} - θ̄` for `b` resamples
`resamples : Fin b → Fin q → Fin q` of the observed vector `z : Fin q → ℝ`. -/
def bootstrapEmpiricalDiffs {q b : ℕ} (z : Fin q → ℝ)
    (resamples : Fin b → Fin q → Fin q) : Fin b → ℝ :=
  fun i ↦ bootstrapSumStat (fun j ↦ z (resamples i j)) - bootstrapSumStat z

/-- Definitional expansion of `Matrix.BlindCUR.bootstrapEmpiricalDiffs`. -/
theorem bootstrapEmpiricalDiffs_def {q b : ℕ} (z : Fin q → ℝ)
    (resamples : Fin b → Fin q → Fin q) :
    bootstrapEmpiricalDiffs z resamples =
      fun i ↦ bootstrapSumStat (fun j ↦ z (resamples i j)) - bootstrapSumStat z := rfl

/-- Coordinatewise evaluation of `Matrix.BlindCUR.bootstrapEmpiricalDiffs`. -/
@[simp, grind =]
theorem bootstrapEmpiricalDiffs_apply {q b : ℕ} (z : Fin q → ℝ)
    (resamples : Fin b → Fin q → Fin q) (i : Fin b) :
    bootstrapEmpiricalDiffs z resamples i =
      bootstrapSumStat (fun j ↦ z (resamples i j)) - bootstrapSumStat z := rfl

/-- Empirical `p`-quantile of a finite sample `vals : Fin b → ℝ` via the ceiling-index order
statistic `TauCeti.orderStatistic` at index `min (Nat.ceil (b * p) - 1) (b - 1)`, returning `0`
when `b = 0`. -/
noncomputable def empiricalQuantile {b : ℕ} (vals : Fin b → ℝ) (p : ℝ) : ℝ :=
  if hb : 0 < b then
    TauCeti.orderStatistic
      ⟨min (Nat.ceil ((b : ℝ) * p) - 1) (b - 1),
        lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hb Nat.one_pos)⟩
      vals
  else 0

/-- Definitional expansion of `Matrix.BlindCUR.empiricalQuantile`. -/
theorem empiricalQuantile_def {b : ℕ} (vals : Fin b → ℝ) (p : ℝ) :
    empiricalQuantile vals p =
      if hb : 0 < b then
        TauCeti.orderStatistic
          ⟨min (Nat.ceil ((b : ℝ) * p) - 1) (b - 1),
            lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hb Nat.one_pos)⟩
          vals
      else 0 := rfl

/-- On an empty sample (`b = 0`), `Matrix.BlindCUR.empiricalQuantile` returns `0`. -/
@[simp, grind =]
theorem empiricalQuantile_zero_len (vals : Fin 0 → ℝ) (p : ℝ) :
    empiricalQuantile vals p = 0 := by
  simp [empiricalQuantile_def]

/-- Monotonicity of `Matrix.BlindCUR.empiricalQuantile` in the probability level `p`. -/
theorem empiricalQuantile_mono {b : ℕ} (vals : Fin b → ℝ) {p₁ p₂ : ℝ} (hp : p₁ ≤ p₂) :
    empiricalQuantile vals p₁ ≤ empiricalQuantile vals p₂ := by
  rw [empiricalQuantile_def, empiricalQuantile_def]
  split_ifs with hb
  · have hceil : Nat.ceil ((b : ℝ) * p₁) ≤ Nat.ceil ((b : ℝ) * p₂) :=
      Nat.ceil_mono (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg b))
    have hidx :
        (⟨min (Nat.ceil ((b : ℝ) * p₁) - 1) (b - 1),
            lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hb Nat.one_pos)⟩ : Fin b) ≤
          ⟨min (Nat.ceil ((b : ℝ) * p₂) - 1) (b - 1),
            lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hb Nat.one_pos)⟩ :=
      Fin.mk_le_mk.mpr (min_le_min_right _ (Nat.sub_le_sub_right hceil 1))
    simp only [TauCeti.orderStatistic_def]
    exact Tuple.monotone_sort vals hidx
  · exact le_rfl

/-- Every empirical quantile of a nonempty finite sample (`0 < b`) is attained by an observed entry
`vals i`. -/
theorem exists_eq_empiricalQuantile {b : ℕ} (hb : 0 < b) (vals : Fin b → ℝ) (p : ℝ) :
    ∃ i : Fin b, vals i = empiricalQuantile vals p := by
  rw [empiricalQuantile_def, dite_eq_left_of_eq_true (eq_true hb), TauCeti.orderStatistic_def]
  exact ⟨_, rfl⟩

/-- Galois-type counting characterization on `(0, 1]`: for `0 < b` and `p ∈ Set.Ioc 0 1`,
`empiricalQuantile vals p ≤ t` if and only if at least fraction `p` of `vals` are at most `t`. -/
theorem empiricalQuantile_le_iff {b : ℕ} (hb : 0 < b) (vals : Fin b → ℝ) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (t : ℝ) :
    empiricalQuantile vals p ≤ t ↔
      p ≤ ((Finset.univ.filter fun i : Fin b ↦ vals i ≤ t).card : ℝ) / b := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hceil_pos : 1 ≤ Nat.ceil ((b : ℝ) * p) :=
    Nat.succ_le_of_lt (Nat.ceil_pos.mpr (mul_pos hb_pos hp0))
  have hceil_le : Nat.ceil ((b : ℝ) * p) ≤ b :=
    Nat.ceil_le.mpr (by nlinarith)
  have hmin : min (Nat.ceil ((b : ℝ) * p) - 1) (b - 1) = Nat.ceil ((b : ℝ) * p) - 1 :=
    min_eq_left (Nat.sub_le_sub_right hceil_le 1)
  rw [empiricalQuantile_def, dite_eq_left_of_eq_true (eq_true hb)]
  simp only [hmin, TauCeti.orderStatistic_le_iff]
  rw [← Nat.add_one_le_iff, Nat.sub_add_cancel hceil_pos, Nat.ceil_le,
    le_div_iff₀ hb_pos, mul_comm]

/-- Root-scale pivotal empirical bootstrap confidence interval
`[√(θ̄ - Θ_{1 - α/2}), √(θ̄ - Θ_{α/2})]`. -/
noncomputable def bootstrapConfidenceInterval {q b : ℕ} (z : Fin q → ℝ)
    (resamples : Fin b → Fin q → Fin q) (α : ℝ) : ℝ × ℝ :=
  (Real.sqrt (bootstrapSumStat z -
      empiricalQuantile (bootstrapEmpiricalDiffs z resamples) (1 - α / 2)),
    Real.sqrt (bootstrapSumStat z -
      empiricalQuantile (bootstrapEmpiricalDiffs z resamples) (α / 2)))

/-- Definitional expansion of `Matrix.BlindCUR.bootstrapConfidenceInterval`. -/
theorem bootstrapConfidenceInterval_def {q b : ℕ} (z : Fin q → ℝ)
    (resamples : Fin b → Fin q → Fin q) (α : ℝ) :
    bootstrapConfidenceInterval z resamples α =
      (Real.sqrt (bootstrapSumStat z -
          empiricalQuantile (bootstrapEmpiricalDiffs z resamples) (1 - α / 2)),
        Real.sqrt (bootstrapSumStat z -
          empiricalQuantile (bootstrapEmpiricalDiffs z resamples) (α / 2))) := rfl

/-- For `α ≤ 1` (in particular for confidence levels `0 ≤ α ≤ 1`), the lower endpoint of
`Matrix.BlindCUR.bootstrapConfidenceInterval` is at most its upper endpoint. -/
theorem bootstrapConfidenceInterval_le {q b : ℕ} (z : Fin q → ℝ)
    (resamples : Fin b → Fin q → Fin q) {α : ℝ} (hα : α ≤ 1) :
    (bootstrapConfidenceInterval z resamples α).1 ≤
      (bootstrapConfidenceInterval z resamples α).2 := by
  rw [bootstrapConfidenceInterval_def]
  exact Real.sqrt_le_sqrt (sub_le_sub_left (empiricalQuantile_mono _ (by linarith)) _)

end BootstrapEstimation

/-! ### 3. Joint intended-domain witness -/

section Witnesses

private def uqWitnessMatrix : Matrix (Fin 4) (Fin 5) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ (j = 0 ∨ j = 2) then 1 else if i = 1 ∧ j = 1 then 1
    else if i = 2 ∧ j = 2 then 1 else if i = 2 ∧ j = 3 then 2
    else if i = 3 ∧ j = 4 then 3 else 0

private def uqWitnessResamples : Fin 4 → Fin 2 → Fin 2
  | 0 => ![0, 0]
  | 1 => ![0, 1]
  | 2 => ![1, 0]
  | 3 => ![1, 1]

/-- **Joint uncertainty-quantification witness**: on a `4 × 5` matrix `A` with `r = 2`, `q = 2`,
and `N = 3` eligible columns, simultaneously witnesses:
1. Unbiasedness of `gaussianVarEstNumerator` matching the exact variance `49 / 2`.
2. On the sample `Jq = {2, 4}`, positive Gaussian variance estimate `4 / 5`, mean-zero
   `bootstrapCenteredLaw`, exact conditional bootstrap variance `72` matching
   `gaussianVarEstNumerator 3 2 z = 48` under Rao–Wu + Bessel scaling.
3. Strictly ordered, strictly positive 95% Gaussian and empirical bootstrap confidence intervals
   both containing the true residual Frobenius error `‖A - A.pinvCurApprox I J‖ = √14`. -/
theorem exists_uq_joint_witness :
    ∃ (A : Matrix (Fin 4) (Fin 5) ℝ) (I : Fin 2 ↪ Fin 4) (J : Fin 2 ↪ Fin 5)
      (Jq : Finset (Fin 5)) (hq : Jq.card = 2) (resamples : Fin 4 → Fin 2 → Fin 2),
      let μ := uniformExtraColMeasure J 2
      let w : Fin 5 → ℝ := fun ℓ ↦ (Real.sqrt (ProbabilityTheory.inclusionProb μ id ℓ))⁻¹
      let Z : Finset (Fin 5) → ℝ := fun S ↦
        if hS : S.card = 2 then
          ‖(A - A.pinvCurApprox I J) * extraColSketchMatrix w S hS‖ ^ 2
        else 0
      let z := sketchedColNormSq A I J w Jq hq
      let gci := gaussianConfidenceInterval
        ‖(A - A.pinvCurApprox I J) * extraColSketchMatrix w Jq hq‖
        (gaussianVarEst 3 2 A I J w Jq hq) 1.96
      let bci := bootstrapConfidenceInterval z resamples (1 / 20)
      IsUnit (A.submatrix I J) ∧
      (A.submatrix I J).rank = 2 ∧
      A ≠ A.pinvCurApprox I J ∧
      (eligibleCols J).card = 3 ∧
      Jq ⊆ eligibleCols J ∧
      (∫ S, (if hS : S.card = 2 then
          gaussianVarEstNumerator 3 2 (sketchedColNormSq A I J w S hS) else 0) ∂μ = 49 / 2) ∧
      (∫ S, (if hS : S.card = 2 then
          gaussianVarEstNumerator 3 2 (sketchedColNormSq A I J w S hS) else 0) ∂μ =
        Var[Z; μ]) ∧
      gaussianVarEst 3 2 A I J w Jq hq = 4 / 5 ∧
      0 < gaussianVarEst 3 2 A I J w Jq hq ∧
      (∫ t : ℝ, t ∂(bootstrapCenteredLaw z) = 0) ∧
      Var[bootstrapSumStat; ProbabilityTheory.bootstrapSampleLaw (Fin 2) z] = 72 ∧
      ((2 : ℝ) / ((2 : ℝ) - 1)) * (((3 : ℝ) - 2) / (3 : ℝ)) *
          Var[bootstrapSumStat; ProbabilityTheory.bootstrapSampleLaw (Fin 2) z] =
        gaussianVarEstNumerator 3 2 z ∧
      0 < gci.1 ∧ gci.1 < gci.2 ∧ ‖A - A.pinvCurApprox I J‖ ∈ Set.Icc gci.1 gci.2 ∧
      0 < bci.1 ∧ bci.1 < bci.2 ∧ ‖A - A.pinvCurApprox I J‖ ∈ Set.Icc bci.1 bci.2 := by
  let A := uqWitnessMatrix
  let I : Fin 2 ↪ Fin 4 := Fin.castLEEmb (by decide)
  let J : Fin 2 ↪ Fin 5 := Fin.castLEEmb (by decide)
  let Jq : Finset (Fin 5) := {2, 4}
  have hq : Jq.card = 2 := by decide
  let μ := uniformExtraColMeasure J 2
  let w : Fin 5 → ℝ := fun ℓ ↦ (Real.sqrt (ProbabilityTheory.inclusionProb μ id ℓ))⁻¹
  let Z : Finset (Fin 5) → ℝ := fun S ↦
    if hS : S.card = 2 then
      ‖(A - A.pinvCurApprox I J) * extraColSketchMatrix w S hS‖ ^ 2
    else 0
  let z := sketchedColNormSq A I J w Jq hq
  have hAIJ : A.submatrix I J = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, uqWitnessMatrix, I, J]
  have hAIJ_unit : IsUnit (A.submatrix I J) := hAIJ ▸ isUnit_one
  have hAIJ_rank : (A.submatrix I J).rank = 2 := by rw [hAIJ, Matrix.rank_one, Fintype.card_fin]
  have hcur : A.pinvCurApprox I J = Matrix.of fun i j ↦
      if i = 0 ∧ (j = 0 ∨ j = 2) then 1 else if i = 1 ∧ j = 1 then 1 else 0 := by
    rw [Matrix.pinvCurApprox_def, hAIJ, Matrix.pinv_one, Matrix.mul_one]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, uqWitnessMatrix, I, J, Matrix.mul_apply, Fin.sum_univ_two]
  have hres : A - A.pinvCurApprox I J = Matrix.of fun i j ↦
      if i = 2 ∧ j = 2 then 1 else if i = 2 ∧ j = 3 then 2
      else if i = 3 ∧ j = 4 then 3 else 0 := by
    rw [hcur]; ext i j; fin_cases i <;> fin_cases j <;> simp [A, uqWitnessMatrix]
  have hne : A ≠ A.pinvCurApprox I J := fun heq ↦ by
    have h22 := congrArg (fun M : Matrix (Fin 4) (Fin 5) ℝ ↦ M 2 2) (sub_eq_zero.mpr heq)
    rw [hres] at h22; simp at h22
  have hc : ∀ ℓ : Fin 5, colNormSq (A - A.pinvCurApprox I J) ℓ = ![0, 0, 1, 4, 9] ℓ := fun ℓ ↦ by
    fin_cases ℓ <;> simp [colNormSq_def, hres] <;> norm_num
  have hnorm_sq : ‖A - A.pinvCurApprox I J‖ ^ 2 = 14 := by
    rw [frobenius_norm_sq_eq_sum_colNormSq, Fin.sum_univ_five]
    simp only [hc, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have helig_card : (eligibleCols J).card = 3 := by rw [card_eligibleCols]
  have helig_eq : eligibleCols J = {2, 3, 4} := by
    ext ℓ; fin_cases ℓ <;> simp [eligibleCols_def, J]
  have hJq_sub : Jq ⊆ eligibleCols J := by rw [helig_eq]; decide
  have hvarZ : Var[Z; μ] = 49 / 2 := by
    have hvar_eq := blindErrorSq_uniform_variance_of_rank_eq (q := 2) A I J hAIJ_rank
      (by norm_num) (by norm_num) (by norm_num)
    dsimp only at hvar_eq
    rw [hvar_eq, helig_eq, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, hc 2, hc 3, hc 4, hnorm_sq]
    norm_num
  have hunb :
      ∫ S, (if hS : S.card = 2 then
          gaussianVarEstNumerator 3 2 (sketchedColNormSq A I J w S hS) else 0) ∂μ = Var[Z; μ] := by
    simpa using gaussianVarEstNumerator_unbiased (q := 2) A I J (by norm_num) (by norm_num)
  have hunb_val :
      ∫ S, (if hS : S.card = 2 then
          gaussianVarEstNumerator 3 2 (sketchedColNormSq A I J w S hS) else 0) ∂μ = 49 / 2 :=
    hunb.trans hvarZ
  have hw_sq : ∀ ℓ ∈ eligibleCols J, (w ℓ) ^ 2 = 3 / 2 := fun ℓ hℓ ↦ by
    dsimp only [w]
    rw [inv_pow, Real.sq_sqrt (ProbabilityTheory.inclusionProb_nonneg μ id ℓ),
      inclusionProb_uniformExtraColMeasure J (by norm_num) (by norm_num) hℓ]
    norm_num
  have h01 : Jq.orderEmbOfFin hq 0 < Jq.orderEmbOfFin hq 1 :=
    (Jq.orderEmbOfFin hq).strictMono (by decide)
  have hm0 := Finset.orderEmbOfFin_mem Jq hq 0
  have hm1 := Finset.orderEmbOfFin_mem Jq hq 1
  simp only [Jq, Finset.mem_insert, Finset.mem_singleton] at hm0 hm1
  have hemb0 : Jq.orderEmbOfFin hq 0 = 2 := by
    rcases hm0 with h0 | h0
    · exact h0
    · rcases hm1 with h1 | h1 <;> rw [h0, h1] at h01 <;> exact absurd h01 (by decide)
  have hemb1 : Jq.orderEmbOfFin hq 1 = 4 := by
    rcases hm1 with h1 | h1
    · rw [hemb0, h1] at h01; exact absurd h01 (by decide)
    · exact h1
  have hz0 : z 0 = 3 / 2 := by
    dsimp only [z]; rw [sketchedColNormSq_apply, hemb0, hw_sq 2 (by simp [helig_eq]), hc 2]
    norm_num
  have hz1 : z 1 = 27 / 2 := by
    dsimp only [z]; rw [sketchedColNormSq_apply, hemb1, hw_sq 4 (by simp [helig_eq]), hc 4]
    norm_num
  have hsum_z : bootstrapSumStat z = 15 := by
    rw [bootstrapSumStat_def, Fin.sum_univ_two, hz0, hz1]; norm_num
  have hsketch_norm_sq : ‖(A - A.pinvCurApprox I J) * extraColSketchMatrix w Jq hq‖ ^ 2 = 15 := by
    rw [← sum_sketchedColNormSq_eq, ← bootstrapSumStat_def, hsum_z]
  have hnum_val : gaussianVarEstNumerator 3 2 z = 48 := by
    rw [gaussianVarEstNumerator_def, Fin.sum_univ_two, Fin.sum_univ_two, hz0, hz1]; norm_num
  have hgvar_val : gaussianVarEst 3 2 A I J w Jq hq = 4 / 5 := by
    rw [gaussianVarEst_def]
    change gaussianVarEstNumerator 3 2 z /
      (4 * ‖(A - A.pinvCurApprox I J) * extraColSketchMatrix w Jq hq‖ ^ 2) = 4 / 5
    rw [hnum_val, hsketch_norm_sq]; norm_num
  have hboot_mean : ∫ t : ℝ, t ∂(bootstrapCenteredLaw z) = 0 :=
    integral_bootstrapCenteredLaw_eq_zero z
  have hboot_var : Var[bootstrapSumStat; ProbabilityTheory.bootstrapSampleLaw (Fin 2) z] = 72 := by
    rw [variance_bootstrapSumStat_bootstrapSampleLaw, Fin.sum_univ_two, hsum_z, hz0, hz1]
    norm_num
  have hboot_scale :
      ((2 : ℝ) / ((2 : ℝ) - 1)) * (((3 : ℝ) - 2) / (3 : ℝ)) *
          Var[bootstrapSumStat; ProbabilityTheory.bootstrapSampleLaw (Fin 2) z] =
        gaussianVarEstNumerator 3 2 z :=
    finiteSampleBootstrap_variance_eq_gaussianVarEstNumerator 3 z
  have hsketch_norm :
      ‖(A - A.pinvCurApprox I J) * extraColSketchMatrix w Jq hq‖ = Real.sqrt 15 := by
    rw [← hsketch_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  have htrue_norm : ‖A - A.pinvCurApprox I J‖ = Real.sqrt 14 := by
    rw [← hnorm_sq, Real.sqrt_sq (norm_nonneg _)]
  let gci := gaussianConfidenceInterval
    ‖(A - A.pinvCurApprox I J) * extraColSketchMatrix w Jq hq‖
    (gaussianVarEst 3 2 A I J w Jq hq) 1.96
  have hgci_pos : 0 < gci.1 := by
    dsimp only [gci]; rw [gaussianConfidenceInterval_def, hsketch_norm, hgvar_val]
    have hsq : (1.96 * Real.sqrt (4 / 5)) ^ 2 < (Real.sqrt 15) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg (4 / 5), Real.sqrt_nonneg 15]
  have hgci_lt : gci.1 < gci.2 :=
    gaussianConfidenceInterval_lt _ (by norm_num) (by rw [hgvar_val]; norm_num)
  have hgci_cov : ‖A - A.pinvCurApprox I J‖ ∈ Set.Icc gci.1 gci.2 := by
    dsimp only [gci]; rw [gaussianConfidenceInterval_def, hsketch_norm, hgvar_val, htrue_norm]
    have h14_15 : Real.sqrt 14 ≤ Real.sqrt 15 := Real.sqrt_le_sqrt (by norm_num)
    have hs14 : 3.7 < Real.sqrt 14 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 14), Real.sqrt_nonneg 14]
    have hs15 : Real.sqrt 15 < 3.9 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 15), Real.sqrt_nonneg 15]
    have hs45 : 0.8 < Real.sqrt (4 / 5) := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 4 / 5), Real.sqrt_nonneg (4 / 5)]
    exact ⟨by dsimp only; linarith, by dsimp only; linarith⟩
  have hdiffs : ∀ i : Fin 4,
      bootstrapEmpiricalDiffs z uqWitnessResamples i = ![-12, 0, 0, 12] i := fun i ↦ by
    fin_cases i <;> simp [bootstrapEmpiricalDiffs_apply, bootstrapSumStat_def,
      uqWitnessResamples, Fin.sum_univ_two, hz0, hz1] <;> norm_num
  have hq_lo : empiricalQuantile (bootstrapEmpiricalDiffs z uqWitnessResamples) ((1 / 20 : ℝ) / 2) =
      -12 := by
    have hceil : Nat.ceil ((↑(4 : ℕ) : ℝ) * ((1 / 20 : ℝ) / 2)) = 1 := by
      rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
    rw [empiricalQuantile_def, dite_eq_left_of_eq_true (eq_true (by decide))]
    simp only [hceil, Nat.sub_self, Nat.zero_min]
    change TauCeti.orderStatistic 0 (bootstrapEmpiricalDiffs z uqWitnessResamples) = -12
    rw [TauCeti.orderStatistic_zero]
    refine le_antisymm ?_ (Finset.le_inf' _ _ fun i _ ↦ ?_)
    · have hm := Finset.inf'_le (bootstrapEmpiricalDiffs z uqWitnessResamples) (Finset.mem_univ 0)
      rw [hdiffs 0] at hm; exact hm.trans (by norm_num)
    · fin_cases i <;> rw [hdiffs] <;> norm_num
  have hq_hi :
      empiricalQuantile (bootstrapEmpiricalDiffs z uqWitnessResamples) (1 - (1 / 20 : ℝ) / 2) =
        12 := by
    have hceil : Nat.ceil ((↑(4 : ℕ) : ℝ) * (1 - (1 / 20 : ℝ) / 2)) = 4 := by
      rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
    rw [empiricalQuantile_def, dite_eq_left_of_eq_true (eq_true (by decide))]
    simp only [hceil, Nat.reduceSub, min_self]
    change TauCeti.orderStatistic (Fin.last 3) (bootstrapEmpiricalDiffs z uqWitnessResamples) = 12
    rw [TauCeti.orderStatistic_last]
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
    · fin_cases i <;> rw [hdiffs] <;> norm_num
    · have hm := Finset.le_sup' (bootstrapEmpiricalDiffs z uqWitnessResamples) (Finset.mem_univ 3)
      rw [hdiffs 3] at hm; exact le_trans (by norm_num) hm
  have hbci_eq : bootstrapConfidenceInterval z uqWitnessResamples (1 / 20) =
      (Real.sqrt 3, Real.sqrt 27) := by
    rw [bootstrapConfidenceInterval_def, hsum_z, hq_hi, hq_lo]; norm_num
  refine ⟨A, I, J, Jq, hq, uqWitnessResamples, hAIJ_unit, hAIJ_rank, hne, helig_card, hJq_sub,
    hunb_val, hunb, hgvar_val, by rw [hgvar_val]; norm_num, hboot_mean, hboot_var, hboot_scale,
    hgci_pos, hgci_lt, hgci_cov, ?_, ?_, ?_⟩
  · rw [hbci_eq]; exact Real.sqrt_pos.mpr (by norm_num)
  · rw [hbci_eq]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [hbci_eq, htrue_norm]
    exact ⟨Real.sqrt_le_sqrt (by norm_num), Real.sqrt_le_sqrt (by norm_num)⟩

end Witnesses

end Matrix.BlindCUR
