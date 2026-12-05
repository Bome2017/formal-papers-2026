module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ş. İlker Birbil, Wenhao Chi, "Local
   Violation Certification for Linear Predict-Then-Optimize Pipelines", arXiv:2608.04474 (v1),
   https://arxiv.org/abs/2608.04474. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2608_04474.Defs
public import Papers.arxiv_2608_04474.LinearGeometry
public import TauCeti.Probability.Distributions.TruncatedNormal.Moments
public import TauCeti.Probability.Moments.Covariance

import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Closed-Form Violation Certificate Statistics and Sensitivity (`arXiv:2608.04474v1`)

This module formalizes Section 5.5 (, Corollary 1
, equations , ,
, ) and Appendix  (equation
) of Ş. İlker Birbil and Wenhao Chi, *"Local Violation Certification for
Linear Predict-Then-Optimize Pipelines"* (`arXiv:2608.04474v1`), under standard Lean axioms.

Given a Gaussian perturbation law `localInputDist x₀ Sigma = multivariateGaussian x₀ Sigma` with
`Sigma.PosDef` and a nonzero half-space normal `a : EuclideanSpace ℝ ι`, conditioning on the
half-space violation event `{x | b₀ ≤ ⟪a, x⟫}` yields closed-form expressions in terms of
`s = mahalanobisStdDev Sigma a`, `α = mahalanobisSignedDist Sigma x₀ a b₀`, and
`λ = invMillsRatio α`:

1. **Truncated projection moments**: the univariate truncated normal law
   `truncatedNormalMeasure ⟪a, x₀⟫ (s ^ 2).toNNReal (Set.Ici b₀)` (and the projection `x ↦ ⟪a, x⟫`
   under the conditional half-space law) has mean `⟪a, x₀⟫ + s * λ` and variance
   `s ^ 2 * (1 - λ * (λ - α)) > 0`.
2. **Typical violating input**: the conditional expectation of `X` given
   `b₀ ≤ ⟪a, X⟫` equals `x₀ + (λ / s) • Sigma.toEuclideanLin a = x₀ + λ • mostSensitiveDir Sigma a`.
3. **Conditional spread**: the conditional covariance matrix
   `TauCeti.covMatrix` (along with coordinatewise covariances and `covarianceBilin`) equals
   `Sigma - ((λ * (λ - α)) / s ^ 2) • Matrix.vecMulVec (Sigma *ᵥ a.ofLp) (Sigma *ᵥ a.ofLp)`, and
   remains strictly positive definite.
4. **Expected violation severity and tail quantiles**: the conditional
   expectation of `⟪a, X⟫ - b₀` and of the linear pipeline margin `w ⬝ᵥ (C₀ *ᵥ X + d₀) - γ` equals
   `s * (λ - α) > 0`, and for `0 ≤ t` the conditional severity upper-tail probability equals
   `gaussianQ (α + t / s) / gaussianQ α`.
5. **Closed-form rate sensitivity and attribution**: the closed-form
   local violation rate `localRateClosedForm Sigma a b₀ x = stdNormalCDF (-d^*_Σ(x))` has Fréchet
   derivative and Euclidean gradient `(gaussianPDFReal 0 1 α / s) • a` at `x₀`, and
   `mostSensitiveDir Sigma a` uniquely maximizes `localRateClosedForm` over the unit `Σ⁻¹`-ball,
   reducing in the isotropic case `Σ = σ ^ 2 • 1` to `(σ / ‖a‖) • a` along the unit vector
   `‖a‖⁻¹ • a`.

## Main declarations

- **Truncated normal projection**: `invMillsRatio_mul_sub_lt_one`,
  `isProbabilityMeasure_truncatedUpperHalf`, `integral_id_truncatedUpperHalf`,
  `variance_id_truncatedUpperHalf`, `variance_id_truncatedUpperHalf_pos`,
  `isProbabilityMeasure_condHalfspace`, `memLp_two_id_condHalfspace`,
  `integrable_id_condHalfspace`, `map_inner_condHalfspace`, `integral_inner_condHalfspace`,
  `variance_inner_condHalfspace`.
- **Conditional mean and covariance**:
  `integral_id_condHalfspace`, `integral_id_condHalfspace_eq_mostSensitiveDir`,
  `covariance_eval_condHalfspace`, `covMatrix_condHalfspace`,
  `covMatrix_condHalfspace_eq_mul_vecMulVec_mul`, `covarianceBilin_condHalfspace`,
  `posDef_covMatrix_condHalfspace`.
- **Expected severity and tail quantiles**:
  `integral_halfspace_excess_condHalfspace`, `integral_halfspace_excess_condHalfspace_pos`,
  `condHalfspace_real_excess_ge`, `integral_linear_severity_condHalfspace`,
  `integral_basicSolution_severity_condHalfspace`,
  `integral_lpOptimalSol_severity_condHalfspace_of_basisRegion_eq_univ`,
  `condHalfspace_real_linear_severity_ge`.
- **Rate sensitivity, attribution, and Corollary 1**: `localRateClosedForm`,
  `hasFDerivAt_mahalanobisSignedDist`,
  `hasGradientAt_mahalanobisSignedDist`, `hasFDerivAt_localRateClosedForm`,
  `hasGradientAt_localRateClosedForm`, `gradient_localRateClosedForm`,
  `inner_inv_mostSensitiveDir`, `localRateClosedForm_add_le_mostSensitiveDir`,
  `mostSensitiveDir_smul_one`, `mostSensitiveDir_one`,
  `norm_inv_smul_mostSensitiveDir_smul_one`, `closed_form_violation_statistics`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2608.04474v1`):
- Section 5.5.
- Appendix.

## Formalization Notes

None.
-/

public section

noncomputable section

open InnerProductSpace MeasureTheory ProbabilityTheory Set
open scoped ENNReal Gradient Matrix NNReal RealInnerProductSpace

namespace Papers.arxiv_2608_04474

/-! ### 1. Univariate Upper-Tail Truncated Normal Moments (`eq:T-moments`) -/

section TruncatedMoments

/-- Sampford's strict bound in inverse-Mills-ratio form: `λ(x) (λ(x) - x) < 1` for all `x : ℝ`,
ensuring strictly positive variance of every non-degenerate one-sided truncated normal law. -/
lemma invMillsRatio_mul_sub_lt_one (x : ℝ) :
    invMillsRatio x * (invMillsRatio x - x) < 1 := by
  have hQ_pos : 0 < gaussianQ x := gaussianQ_pos x
  have hQ_sq_pos : 0 < gaussianQ x ^ 2 := sq_pos_of_pos hQ_pos
  have hsamp := sampford_strict_inequality x
  have hdiv : 0 < (gaussianQ x ^ 2 + gaussianQ x * gaussianPDFReal 0 1 x * x -
      gaussianPDFReal 0 1 x ^ 2) / gaussianQ x ^ 2 :=
    div_pos hsamp hQ_sq_pos
  have hident :
      (gaussianQ x ^ 2 + gaussianQ x * gaussianPDFReal 0 1 x * x -
          gaussianPDFReal 0 1 x ^ 2) / gaussianQ x ^ 2 =
        1 - invMillsRatio x * (invMillsRatio x - x) := by
    rw [invMillsRatio_def]
    field_simp [hQ_pos.ne']
    ring
  linarith

private lemma gaussianReal_real_Ici_eq_gaussianQ {m s : ℝ} (hs : 0 < s) (c : ℝ) :
    (gaussianReal m (s ^ 2).toNNReal).real (Ici c) = gaussianQ ((c - m) / s) := by
  set v : ℝ≥0 := (s ^ 2).toNNReal
  have hv_pos : 0 < s ^ 2 := sq_pos_of_pos hs
  have hv_ne : v ≠ 0 := by
    intro h0
    have hcoe : (v : ℝ) = 0 := by exact_mod_cast h0
    rw [Real.coe_toNNReal _ hv_pos.le] at hcoe
    exact hv_pos.ne' hcoe
  have hv_sqrt : √(v : ℝ) = s := by
    rw [Real.coe_toNNReal _ hv_pos.le, Real.sqrt_sq hs.le]
  have := nullSingletonClass_gaussianReal (μ := m) hv_ne
  rw [measureReal_congr Ioi_ae_eq_Ici.symm,
    TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf m hv_ne c, hv_sqrt,
    gaussianQ_eq_cdf_neg, show -((c - m) / s) = (m - c) / s by ring]

private lemma preimage_Ioo_subset_Ici (b₀ : ℝ) :
    Real.toEReal ⁻¹' Ioo (b₀ : EReal) ⊤ ⊆ Ici b₀ := by
  intro x hx
  exact (EReal.coe_lt_coe_iff.mp hx.1).le

private lemma Ici_subset_preimage_Icc (b₀ : ℝ) :
    Ici b₀ ⊆ Real.toEReal ⁻¹' Icc (b₀ : EReal) ⊤ := by
  intro x hx
  exact ⟨EReal.coe_le_coe_iff.mpr hx, le_top⟩

/-- At positive definite covariance `Sigma` and nonzero normal `a`, the univariate Gaussian
`N(⟪a, x₀⟫, s ^ 2)` truncated to `[b₀, ∞)` is a probability measure. -/
lemma isProbabilityMeasure_truncatedUpperHalf {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x₀ : EuclideanSpace ℝ ι) {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.PosDef)
    {a : EuclideanSpace ℝ ι} (ha : a ≠ 0) (b₀ : ℝ) :
    IsProbabilityMeasure
      (TauCeti.Probability.truncatedNormalMeasure ⟪a, x₀⟫
        (mahalanobisStdDev Sigma a ^ 2).toNNReal (Ici b₀)) := by
  have hs : 0 < mahalanobisStdDev Sigma a := mahalanobisStdDev_pos hSigma ha
  have hv_ne : (mahalanobisStdDev Sigma a ^ 2).toNNReal ≠ 0 := by
    have hv_pos : 0 < mahalanobisStdDev Sigma a ^ 2 := sq_pos_of_pos hs
    intro h0
    have hcoe : (((mahalanobisStdDev Sigma a ^ 2).toNNReal : ℝ≥0) : ℝ) = 0 := by
      exact_mod_cast h0
    rw [Real.coe_toNNReal _ hv_pos.le] at hcoe
    exact hv_pos.ne' hcoe
  exact TauCeti.Probability.isProbabilityMeasure_truncatedNormalMeasure_of_lt hv_ne
    (EReal.coe_lt_top b₀) (preimage_Ioo_subset_Ici b₀)

/-- **Truncated projection expectation (`eq:T-moments`, part 1)**: for `T ~ N(⟪a, x₀⟫, s ^ 2)`
conditioned on `T ≥ b₀`, `𝔼[T | T ≥ b₀] = ⟪a, x₀⟫ + s * λ`, where `s = mahalanobisStdDev Sigma a`,
`α = mahalanobisSignedDist Sigma x₀ a b₀`, and `λ = invMillsRatio α`. -/
theorem integral_id_truncatedUpperHalf {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x₀ : EuclideanSpace ℝ ι) {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.PosDef)
    {a : EuclideanSpace ℝ ι} (ha : a ≠ 0) (b₀ : ℝ) :
    ∫ t, t ∂TauCeti.Probability.truncatedNormalMeasure ⟪a, x₀⟫
        (mahalanobisStdDev Sigma a ^ 2).toNNReal (Ici b₀) =
      ⟪a, x₀⟫ + mahalanobisStdDev Sigma a *
        invMillsRatio (mahalanobisSignedDist Sigma x₀ a b₀) := by
  set s := mahalanobisStdDev Sigma a
  set v : ℝ≥0 := (s ^ 2).toNNReal
  have hs : 0 < s := mahalanobisStdDev_pos hSigma ha
  have hv_pos : 0 < s ^ 2 := sq_pos_of_pos hs
  have hv_coe : (v : ℝ) = s ^ 2 := Real.coe_toNNReal _ hv_pos.le
  have hv_ne : v ≠ 0 := by
    intro h0
    have hcoe : (v : ℝ) = 0 := by exact_mod_cast h0
    linarith
  rw [TauCeti.Probability.integral_id_truncatedNormalMeasure (l := (b₀ : EReal)) (r := ⊤) hv_ne
      (EReal.coe_lt_top b₀) (preimage_Ioo_subset_Ici b₀) (Ici_subset_preimage_Icc b₀),
    gaussianReal_real_Ici_eq_gaussianQ hs b₀,
    TauCeti.Probability.gaussianPDFRealEReal_coe,
    TauCeti.Probability.gaussianPDFRealEReal_top, sub_zero,
    TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one, hv_coe,
    Real.sqrt_sq hs.le, ← mahalanobisSignedDist_def, invMillsRatio_def]
  have hQ_ne : gaussianQ (mahalanobisSignedDist Sigma x₀ a b₀) ≠ 0 :=
    gaussianQ_ne_zero _
  field_simp [hs.ne', hQ_ne]

/-- **Truncated projection variance (`eq:T-moments`, part 2)**: for `T ~ N(⟪a, x₀⟫, s ^ 2)`
conditioned on `T ≥ b₀`, `Var[T | T ≥ b₀] = s ^ 2 * (1 - λ * (λ - α))`. -/
theorem variance_id_truncatedUpperHalf {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x₀ : EuclideanSpace ℝ ι) {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.PosDef)
    {a : EuclideanSpace ℝ ι} (ha : a ≠ 0) (b₀ : ℝ) :
    Var[id; TauCeti.Probability.truncatedNormalMeasure ⟪a, x₀⟫
        (mahalanobisStdDev Sigma a ^ 2).toNNReal (Ici b₀)] =
      mahalanobisStdDev Sigma a ^ 2 *
        (1 - invMillsRatio (mahalanobisSignedDist Sigma x₀ a b₀) *
          (invMillsRatio (mahalanobisSignedDist Sigma x₀ a b₀) -
            mahalanobisSignedDist Sigma x₀ a b₀)) := by
  set s := mahalanobisStdDev Sigma a
  set α := mahalanobisSignedDist Sigma x₀ a b₀
  set v : ℝ≥0 := (s ^ 2).toNNReal
  have hs : 0 < s := mahalanobisStdDev_pos hSigma ha
  have hv_pos : 0 < s ^ 2 := sq_pos_of_pos hs
  have hv_coe : (v : ℝ) = s ^ 2 := Real.coe_toNNReal _ hv_pos.le
  have hv_ne : v ≠ 0 := by
    intro h0
    have hcoe : (v : ℝ) = 0 := by exact_mod_cast h0
    linarith
  have hb_sub : b₀ - ⟪a, x₀⟫ = s * α := by
    dsimp [α, s]
    rw [mahalanobisSignedDist_def, mul_div_cancel₀ _ hs.ne']
  rw [TauCeti.Probability.variance_id_truncatedNormalMeasure (l := (b₀ : EReal)) (r := ⊤) hv_ne
      (EReal.coe_lt_top b₀) (preimage_Ioo_subset_Ici b₀) (Ici_subset_preimage_Icc b₀),
    gaussianReal_real_Ici_eq_gaussianQ hs b₀, EReal.toReal_coe,
    TauCeti.Probability.gaussianPDFRealEReal_coe,
    TauCeti.Probability.gaussianPDFRealEReal_top, mul_zero, sub_zero, sub_zero,
    TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one, hv_coe,
    Real.sqrt_sq hs.le, show (b₀ - ⟪a, x₀⟫) / s = α from rfl, hb_sub, invMillsRatio_def]
  have hQ_ne : gaussianQ α ≠ 0 := gaussianQ_ne_zero α
  field_simp [hs.ne', hQ_ne]
  ring

/-- The variance of the upper-tail truncated normal projection is strictly positive. -/
lemma variance_id_truncatedUpperHalf_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x₀ : EuclideanSpace ℝ ι) {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.PosDef)
    {a : EuclideanSpace ℝ ι} (ha : a ≠ 0) (b₀ : ℝ) :
    0 < Var[id; TauCeti.Probability.truncatedNormalMeasure ⟪a, x₀⟫
        (mahalanobisStdDev Sigma a ^ 2).toNNReal (Ici b₀)] := by
  rw [variance_id_truncatedUpperHalf x₀ hSigma ha b₀]
  exact mul_pos (sq_pos_of_pos (mahalanobisStdDev_pos hSigma ha))
    (sub_pos.mpr (invMillsRatio_mul_sub_lt_one _))

end TruncatedMoments

/-! ### 2. Orthogonal Gaussian Residual Decomposition and Half-Space Conditioning -/

section HalfspaceDecomposition

private def halfspaceSlope {ι : Type*} [Fintype ι] [DecidableEq ι] (Sigma : Matrix ι ι ℝ)
    (a : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  (mahalanobisStdDev Sigma a ^ 2)⁻¹ • Sigma.toEuclideanLin a

private lemma halfspaceSlope_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (Sigma : Matrix ι ι ℝ)
    (a : EuclideanSpace ℝ ι) (i : ι) :
    halfspaceSlope Sigma a i = (mahalanobisStdDev Sigma a ^ 2)⁻¹ * (Sigma *ᵥ a.ofLp) i := by
  simp [halfspaceSlope, Matrix.toLpLin_apply]

private def halfspaceResidualMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Sigma : Matrix ι ι ℝ) (a : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  1 - (mahalanobisStdDev Sigma a ^ 2)⁻¹ • Matrix.vecMulVec (Sigma *ᵥ a.ofLp) a.ofLp

private def halfspaceResidualCov {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Sigma : Matrix ι ι ℝ) (a : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  Sigma - (mahalanobisStdDev Sigma a ^ 2)⁻¹ •
    Matrix.vecMulVec (Sigma *ᵥ a.ofLp) (Sigma *ᵥ a.ofLp)

private lemma halfspaceResidualMatrix_toEuclideanLin {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Sigma : Matrix ι ι ℝ) (a x : EuclideanSpace ℝ ι) :
    (halfspaceResidualMatrix Sigma a).toEuclideanLin x = x - ⟪a, x⟫ • halfspaceSlope Sigma a := by
  ext i
  have hvec : (Matrix.vecMulVec (Sigma *ᵥ a.ofLp) a.ofLp *ᵥ x.ofLp) i =
      ⟪a, x⟫ * (Sigma *ᵥ a.ofLp) i := by
    rw [Matrix.mulVec, dotProduct]
    simp only [Matrix.vecMulVec_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  change ((halfspaceResidualMatrix Sigma a) *ᵥ x.ofLp) i =
    x i - ⟪a, x⟫ * halfspaceSlope Sigma a i
  rw [halfspaceResidualMatrix, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hvec, halfspaceSlope_apply]
  ring

private lemma halfspaceResidualMatrix_mul_sigma {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.PosSemidef) (a : EuclideanSpace ℝ ι) :
    halfspaceResidualMatrix Sigma a * Sigma = halfspaceResidualCov Sigma a := by
  ext i j
  have hsymm : ∀ k, Sigma k j = Sigma j k := fun k ↦ by
    simpa using hSigma.isHermitian.apply j k
  have hmul : (Matrix.vecMulVec (Sigma *ᵥ a.ofLp) a.ofLp * Sigma) i j =
      Matrix.vecMulVec (Sigma *ᵥ a.ofLp) (Sigma *ᵥ a.ofLp) i j := by
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hsymm l]
    ring
  simp only [halfspaceResidualMatrix, halfspaceResidualCov, Matrix.sub_mul, Matrix.one_mul,
    Matrix.smul_mul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hmul]

private lemma halfspaceResidualCov_transpose {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.PosSemidef) (a : EuclideanSpace ℝ ι) :
    (halfspaceResidualCov Sigma a).transpose = halfspaceResidualCov Sigma a := by
  ext i j
  have hS : Sigma j i = Sigma i j := by simpa using hSigma.isHermitian.apply i j
  simp only [Matrix.transpose_apply, halfspaceResidualCov, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, smul_eq_mul, hS]
  ring

private lemma halfspaceResidualCov_mulVec_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.PosDef) {a : EuclideanSpace ℝ ι} (ha : a ≠ 0) :
    halfspaceResidualCov Sigma a *ᵥ a.ofLp = 0 := by
  ext i
  have hs : 0 < mahalanobisStdDev Sigma a := mahalanobisStdDev_pos hSigma ha
  have hdot : a.ofLp ⬝ᵥ (Sigma *ᵥ a.ofLp) = mahalanobisStdDev Sigma a ^ 2 := by
    rw [mahalanobisStdDev_sq hSigma.posSemidef a]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply]
    rw [dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hvv : (Matrix.vecMulVec (Sigma *ᵥ a.ofLp) (Sigma *ᵥ a.ofLp) *ᵥ a.ofLp) i =
      (mahalanobisStdDev Sigma a ^ 2) * (Sigma *ᵥ a.ofLp) i := by
    rw [← hdot, Matrix.mulVec]
    simp only [dotProduct, Matrix.vecMulVec_apply]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  simp only [halfspaceResidualCov, Matrix.sub_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
    Pi.smul_apply, Pi.zero_apply, smul_eq_mul, hvv, inv_mul_cancel_left₀ (sq_pos_of_pos hs).ne',
    sub_self]

private lemma halfspaceResidualMatrix_mul_cov_mul_transpose {ι : Type*} [Fintype ι]
    [DecidableEq ι] {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.PosDef) {a : EuclideanSpace ℝ ι}
    (ha : a ≠ 0) :
    halfspaceResidualMatrix Sigma a * Sigma * (halfspaceResidualMatrix Sigma a).transpose =
      halfspaceResidualCov Sigma a := by
  rw [halfspaceResidualMatrix_mul_sigma hSigma.posSemidef a]
  ext i j
  have hzero : (halfspaceResidualCov Sigma a *
      (Matrix.vecMulVec (Sigma *ᵥ a.ofLp) a.ofLp).transpose) i j = 0 := by
    have hrow : ∑ k, halfspaceResidualCov Sigma a i k * a.ofLp k = 0 := by
      simpa [Matrix.mulVec, dotProduct] using
        congrFun (halfspaceResidualCov_mulVec_self hSigma ha) i
    calc
      (halfspaceResidualCov Sigma a *
          (Matrix.vecMulVec (Sigma *ᵥ a.ofLp) a.ofLp).transpose) i j
          = (∑ k, halfspaceResidualCov Sigma a i k * a.ofLp k) * (Sigma *ᵥ a.ofLp) j := by
            rw [Matrix.mul_apply, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp only [Matrix.transpose_apply, Matrix.vecMulVec_apply]
            ring
      _ = 0 := by rw [hrow, zero_mul]
  simp only [halfspaceResidualMatrix, Matrix.transpose_sub, Matrix.transpose_one,
    Matrix.transpose_smul, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, hzero, mul_zero, sub_zero]

private lemma posSemidef_halfspaceResidualCov {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.PosDef) {a : EuclideanSpace ℝ ι} (ha : a ≠ 0) :
    (halfspaceResidualCov Sigma a).PosSemidef := by
  rw [← halfspaceResidualMatrix_mul_cov_mul_transpose hSigma ha]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hSigma.posSemidef.mul_mul_conjTranspose_same (halfspaceResidualMatrix Sigma a)

private lemma hasLaw_inner_localInputDist {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x₀ : EuclideanSpace ℝ ι) {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.PosSemidef)
    (a : EuclideanSpace ℝ ι) :
    HasLaw (fun x : EuclideanSpace ℝ ι ↦ ⟪a, x⟫)
      (gaussianReal ⟪a, x₀⟫ (mahalanobisStdDev Sigma a ^ 2).toNNReal)
      (localInputDist x₀ Sigma) := by
  refine ⟨by fun_prop, ?_⟩
  rw [localInputDist_def, TauCeti.Probability.map_inner_multivariateGaussian x₀ a hSigma,
    mahalanobisStdDev_sq hSigma a]

private lemma hasLaw_residual_localInputDist {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x₀ : EuclideanSpace ℝ ι) {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.PosDef)
    {a : EuclideanSpace ℝ ι} (ha : a ≠ 0) :
    HasLaw (fun x : EuclideanSpace ℝ ι ↦ x - x₀ - (⟪a, x⟫ - ⟪a, x₀⟫) • halfspaceSlope Sigma a)
      (multivariateGaussian 0 (halfspaceResidualCov Sigma a))
      (localInputDist x₀ Sigma) := by
  let L := halfspaceResidualMatrix Sigma a
  let c := -(L.toEuclideanLin x₀)
  have hfun : (fun x : EuclideanSpace ℝ ι ↦
      x - x₀ - (⟪a, x⟫ - ⟪a, x₀⟫) • halfspaceSlope Sigma a) =
      fun x ↦ L.toEuclideanLin x + c := by
    funext x
    simp only [L, c, halfspaceResidualMatrix_toEuclideanLin, sub_smul]
    abel
  refine ⟨by fun_prop, ?_⟩
  rw [hfun, localInputDist_def,
    TauCeti.Probability.map_affine_multivariateGaussian x₀ hSigma.posSemidef L c]
  simp only [c, add_neg_cancel, L, halfspaceResidualMatrix_mul_cov_mul_transpose hSigma ha]

private lemma indepFun_inner_residual_localInputDist {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x₀ : EuclideanSpace ℝ ι) {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.PosDef)
    {a : EuclideanSpace ℝ ι} (ha : a ≠ 0) :
    IndepFun (fun x : EuclideanSpace ℝ ι ↦ ⟪a, x⟫)
      (fun x : EuclideanSpace ℝ ι ↦ x - x₀ - (⟪a, x⟫ - ⟪a, x₀⟫) • halfspaceSlope Sigma a)
      (localInputDist x₀ Sigma) := by
  let L := halfspaceResidualMatrix Sigma a
  let Φ : EuclideanSpace ℝ ι →L[ℝ] ℝ × EuclideanSpace ℝ ι :=
    (innerSL ℝ a).prod L.toEuclideanLin.toContinuousLinearMap
  have hgauss : HasGaussianLaw
      (fun x : EuclideanSpace ℝ ι ↦ (⟪a, x⟫, L.toEuclideanLin x))
      (multivariateGaussian x₀ Sigma) := by
    refine ⟨by fun_prop, ?_⟩
    have hfun : (fun x : EuclideanSpace ℝ ι ↦ (⟪a, x⟫, L.toEuclideanLin x)) = Φ := rfl
    rw [hfun]
    exact isGaussian_map_of_measurable (by fun_prop)
  have hind₀ : IndepFun (fun x : EuclideanSpace ℝ ι ↦ ⟪a, x⟫)
      (fun x : EuclideanSpace ℝ ι ↦ L.toEuclideanLin x)
      (multivariateGaussian x₀ Sigma) := by
    refine hgauss.indepFun_of_covariance_inner fun r y ↦ ?_
    have hlhs : (fun x : EuclideanSpace ℝ ι ↦ ⟪r, ⟪a, x⟫⟫) =
        fun x ↦ ⟪r • a, (1 : Matrix ι ι ℝ).toEuclideanLin x⟫ := by
      funext x
      simp [real_inner_smul_left, mul_comm]
    have hsymm : Sigma.transpose = Sigma := by
      ext i j; simpa using hSigma.isHermitian.apply i j
    have hSL : (1 : Matrix ι ι ℝ) * Sigma * L.transpose = halfspaceResidualCov Sigma a := by
      calc
        (1 : Matrix ι ι ℝ) * Sigma * L.transpose
            = (L * Sigma.transpose).transpose := by
              rw [Matrix.one_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
        _ = (L * Sigma).transpose := by rw [hsymm]
        _ = halfspaceResidualCov Sigma a := by
              rw [halfspaceResidualMatrix_mul_sigma hSigma.posSemidef a,
                halfspaceResidualCov_transpose hSigma.posSemidef a]
    rw [hlhs,
      TauCeti.Probability.covariance_inner_matrix_multivariateGaussian x₀ hSigma.posSemidef 1 L
        (r • a) y,
      hSL, WithLp.ofLp_smul, smul_dotProduct, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, halfspaceResidualCov_transpose hSigma.posSemidef a,
      halfspaceResidualCov_mulVec_self hSigma ha, zero_dotProduct, smul_eq_mul, mul_zero]
  have hsub_meas : Measurable fun w : EuclideanSpace ℝ ι ↦ w - L.toEuclideanLin x₀ := by fun_prop
  have hcomp := hind₀.comp measurable_id hsub_meas
  rw [localInputDist_def]
  convert hcomp using 1
  · rfl
  · funext x
    simp only [Function.comp_apply, L, halfspaceResidualMatrix_toEuclideanLin, sub_smul]
    abel

private lemma cond_prod_univ {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure ν]
    {E : Set α} (hE : MeasurableSet E) :
    (μ.prod ν)[|E ×ˢ univ] = (μ[|E]).prod ν := by
  refine Measure.ext_prod fun {s t} hs ht ↦ ?_
  have hinter : (E ×ˢ (univ : Set β)) ∩ (s ×ˢ t) = (E ∩ s) ×ˢ t := by
    ext p
    simp [and_assoc]
  rw [cond_apply (hE.prod .univ), hinter, Measure.prod_prod, Measure.prod_prod,
    measure_univ, mul_one, Measure.prod_prod, cond_apply hE, mul_assoc]

private abbrev halfspaceDecompMap {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x₀ : EuclideanSpace ℝ ι) (Sigma : Matrix ι ι ℝ) (a : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι → ℝ × EuclideanSpace ℝ ι :=
  fun x ↦ (⟪a, x⟫, x - x₀ - (⟪a, x⟫ - ⟪a, x₀⟫) • halfspaceSlope Sigma a)

private abbrev halfspaceReconstructMap {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x₀ : EuclideanSpace ℝ ι) (Sigma : Matrix ι ι ℝ) (a : EuclideanSpace ℝ ι) :
    ℝ × EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
  fun p ↦ x₀ + (p.1 - ⟪a, x₀⟫) • halfspaceSlope Sigma a + p.2

private lemma halfspaceReconstruct_comp_decomp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x₀ : EuclideanSpace ℝ ι) (Sigma : Matrix ι ι ℝ) (a : EuclideanSpace ℝ ι) :
    halfspaceReconstructMap x₀ Sigma a ∘ halfspaceDecompMap x₀ Sigma a = id := by
  funext x
  simp only [Function.comp_apply, id_eq, halfspaceReconstructMap]
  abel

private lemma map_decomp_condHalfspace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x₀ : EuclideanSpace ℝ ι) {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.PosDef)
    {a : EuclideanSpace ℝ ι} (ha : a ≠ 0) (b₀ : ℝ) :
    ((localInputDist x₀ Sigma)[|{x | b₀ ≤ ⟪a, x⟫}]).map (halfspaceDecompMap x₀ Sigma a) =
      (TauCeti.Probability.truncatedNormalMeasure ⟪a, x₀⟫
          (mahalanobisStdDev Sigma a ^ 2).toNNReal (Ici b₀)).prod
        (multivariateGaussian 0 (halfspaceResidualCov Sigma a)) := by
  let Φ := halfspaceDecompMap x₀ Sigma a
  have hΦ_meas : Measurable Φ := by fun_prop
  have hprod : (localInputDist x₀ Sigma).map Φ =
      (gaussianReal ⟪a, x₀⟫ (mahalanobisStdDev Sigma a ^ 2).toNNReal).prod
        (multivariateGaussian 0 (halfspaceResidualCov Sigma a)) :=
    ((indepFun_inner_residual_localInputDist x₀ hSigma ha).hasLaw_prod
      (hasLaw_inner_localInputDist x₀ hSigma.posSemidef a)
      (hasLaw_residual_localInputDist x₀ hSigma ha)).map_eq
  have hpre : {x : EuclideanSpace ℝ ι | b₀ ≤ ⟪a, x⟫} = Φ ⁻¹' (Ici b₀ ×ˢ univ) := by
    ext x
    simp [Φ, halfspaceDecompMap]
  rw [hpre, map_cond_preimage hΦ_meas one_ne_zero ENNReal.one_ne_top
      (fun A hA ↦ by rw [one_mul, Measure.map_apply hΦ_meas hA])
      (measurableSet_Ici.prod .univ),
    hprod, cond_prod_univ _ _ measurableSet_Ici,
    TauCeti.Probability.truncatedNormalMeasure_def]

private lemma condHalfspace_eq_map_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x₀ : EuclideanSpace ℝ ι) {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.PosDef)
    {a : EuclideanSpace ℝ ι} (ha : a ≠ 0) (b₀ : ℝ) :
    (localInputDist x₀ Sigma)[|{x | b₀ ≤ ⟪a, x⟫}] =
      ((TauCeti.Probability.truncatedNormalMeasure ⟪a, x₀⟫
          (mahalanobisStdDev Sigma a ^ 2).toNNReal (Ici b₀)).prod
        (multivariateGaussian 0 (halfspaceResidualCov Sigma a))).map
        (halfspaceReconstructMap x₀ Sigma a) := by
  have hΦ_meas : Measurable (halfspaceDecompMap x₀ Sigma a) := by fun_prop
  have hΨ_meas : Measurable (halfspaceReconstructMap x₀ Sigma a) := by fun_prop
  rw [← map_decomp_condHalfspace x₀ hSigma ha b₀, Measure.map_map hΨ_meas hΦ_meas,
    halfspaceReconstruct_comp_decomp, Measure.map_id]

private lemma localInputDist_real_halfspace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x₀ : EuclideanSpace ℝ ι) {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.PosDef)
    {a : EuclideanSpace ℝ ι} (ha : a ≠ 0) (c : ℝ) :
    (localInputDist x₀ Sigma).real {x | c ≤ ⟪a, x⟫} =
      gaussianQ ((c - ⟪a, x₀⟫) / mahalanobisStdDev Sigma a) := by
  have hmeas : Measurable (fun x : EuclideanSpace ℝ ι ↦ ⟪a, x⟫) := by fun_prop
  have hpre : {x : EuclideanSpace ℝ ι | c ≤ ⟪a, x⟫} = (fun x ↦ ⟪a, x⟫) ⁻¹' Ici c := rfl
  rw [hpre, ← map_measureReal_apply hmeas measurableSet_Ici,
    (hasLaw_inner_localInputDist x₀ hSigma.posSemidef a).map_eq,
    gaussianReal_real_Ici_eq_gaussianQ (mahalanobisStdDev_pos hSigma ha) c]

/-- Conditioning `localInputDist x₀ Sigma` on a nontrivial half-space `{x | b₀ ≤ ⟪a, x⟫}` yields a
probability measure. -/
lemma isProbabilityMeasure_condHalfspace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x₀ : EuclideanSpace ℝ ι) {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.PosDef)
    {a : EuclideanSpace ℝ ι} (ha : a ≠ 0) (b₀ : ℝ) :
    IsProbabilityMeasure ((localInputDist x₀ Sigma)[|{x | b₀ ≤ ⟪a, x⟫}]) := by
  refine cond_isProbabilityMeasure ?_
  have hreal : 0 < (localInputDist x₀ Sigma).real {x | b₀ ≤ ⟪a, x⟫} := by
    rw [localInputDist_real_halfspace x₀ hSigma ha b₀]
    exact gaussianQ_pos _
  exact (measureReal_ne_zero_iff (measure_ne_top _ _)).mp hreal.ne'

/-- Under `Q_half = (localInputDist x₀ Sigma)[| {x | b₀ ≤ ⟪a, x⟫}]`, the identity map has finite
second moment (`MemLp id 2 Q_half`). -/
lemma memLp_two_id_condHalfspace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x₀ : EuclideanSpace ℝ ι) {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.PosDef)
    {a : EuclideanSpace ℝ ι} (ha : a ≠ 0) (b₀ : ℝ) :
    MemLp id 2 ((localInputDist x₀ Sigma)[|{x | b₀ ≤ ⟪a, x⟫}]) := by
  set μ₁ := TauCeti.Probability.truncatedNormalMeasure ⟪a, x₀⟫
    (mahalanobisStdDev Sigma a ^ 2).toNNReal (Ici b₀)
  set μ₂ := multivariateGaussian (0 : EuclideanSpace ℝ ι) (halfspaceResidualCov Sigma a)
  have : IsProbabilityMeasure μ₁ := isProbabilityMeasure_truncatedUpperHalf x₀ hSigma ha b₀
  have hΨ_meas : Measurable (halfspaceReconstructMap x₀ Sigma a) := by fun_prop
  rw [condHalfspace_eq_map_prod x₀ hSigma ha b₀]
  refine (memLp_map_measure_iff aestronglyMeasurable_id hΨ_meas.aemeasurable).mpr ?_
  have hfst : MemLp (fun p : ℝ × EuclideanSpace ℝ ι ↦ p.1 - ⟪a, x₀⟫) 2 (μ₁.prod μ₂) :=
    ((TauCeti.Probability.memLp_id_truncatedNormalMeasure ⟪a, x₀⟫
      (mahalanobisStdDev Sigma a ^ 2).toNNReal (Ici b₀) 2).comp_fst μ₂).sub (memLp_const _)
  have hsmul : MemLp (fun p : ℝ × EuclideanSpace ℝ ι ↦
      (p.1 - ⟪a, x₀⟫) • halfspaceSlope Sigma a) 2 (μ₁.prod μ₂) :=
    ((1 : ℝ →L[ℝ] ℝ).smulRight (halfspaceSlope Sigma a)).comp_memLp' hfst
  have hsnd : MemLp (fun p : ℝ × EuclideanSpace ℝ ι ↦ p.2) 2 (μ₁.prod μ₂) :=
    (IsGaussian.memLp_two_id (μ := μ₂)).comp_snd μ₁
  exact ((memLp_const x₀).add hsmul).add hsnd

/-- Under `Q_half = (localInputDist x₀ Sigma)[| {x | b₀ ≤ ⟪a, x⟫}]`, the identity map is Bochner
integrable. -/
lemma integrable_id_condHalfspace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x₀ : EuclideanSpace ℝ ι) {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.PosDef)
    {a : EuclideanSpace ℝ ι} (ha : a ≠ 0) (b₀ : ℝ) :
    Integrable id ((localInputDist x₀ Sigma)[|{x | b₀ ≤ ⟪a, x⟫}]) := by
  have := isProbabilityMeasure_condHalfspace x₀ hSigma ha b₀
  exact (memLp_two_id_condHalfspace x₀ hSigma ha b₀).integrable one_le_two

/-- Pushing `Q_half = (localInputDist x₀ Sigma)[| {x | b₀ ≤ ⟪a, x⟫}]` forward along `x ↦ ⟪a, x⟫`
recovers the univariate truncated normal law `N(⟪a, x₀⟫, s ^ 2)` truncated to `[b₀, ∞)`. -/
theorem map_inner_condHalfspace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x₀ : EuclideanSpace ℝ ι) {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.PosSemidef)
    (a : EuclideanSpace ℝ ι) (b₀ : ℝ) :
    ((localInputDist x₀ Sigma)[|{x | b₀ ≤ ⟪a, x⟫}]).map (fun x ↦ ⟪a, x⟫) =
      TauCeti.Probability.truncatedNormalMeasure ⟪a, x₀⟫
        (mahalanobisStdDev Sigma a ^ 2).toNNReal (Ici b₀) := by
  have hmeas : Measurable (fun x : EuclideanSpace ℝ ι ↦ ⟪a, x⟫) := by fun_prop
  have hpre : {x : EuclideanSpace ℝ ι | b₀ ≤ ⟪a, x⟫} = (fun x ↦ ⟪a, x⟫) ⁻¹' Ici b₀ := rfl
  rw [hpre, map_cond_preimage hmeas one_ne_zero ENNReal.one_ne_top
      (fun A hA ↦ by rw [one_mul, Measure.map_apply hmeas hA]) measurableSet_Ici,
    (hasLaw_inner_localInputDist x₀ hSigma a).map_eq,
    TauCeti.Probability.truncatedNormalMeasure_def]

/-- Conditional expectation of the normal projection `x ↦ ⟪a, x⟫` on `{x | b₀ ≤ ⟪a, x⟫}`
(`eq:T-moments`, part 1). -/
theorem integral_inner_condHalfspace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x₀ : EuclideanSpace ℝ ι) {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.PosDef)
    {a : EuclideanSpace ℝ ι} (ha : a ≠ 0) (b₀ : ℝ) :
    ∫ x, ⟪a, x⟫ ∂(localInputDist x₀ Sigma)[|{x | b₀ ≤ ⟪a, x⟫}] =
      ⟪a, x₀⟫ + mahalanobisStdDev Sigma a *
        invMillsRatio (mahalanobisSignedDist Sigma x₀ a b₀) := by
  have hmeas : Measurable (fun x : EuclideanSpace ℝ ι ↦ ⟪a, x⟫) := by fun_prop
  have hmap := integral_map (μ := (localInputDist x₀ Sigma)[|{x | b₀ ≤ ⟪a, x⟫}])
    (φ := fun x ↦ ⟪a, x⟫) hmeas.aemeasurable
    (f := fun t : ℝ ↦ t) aestronglyMeasurable_id
  rw [← hmap, map_inner_condHalfspace x₀ hSigma.posSemidef a b₀,
    integral_id_truncatedUpperHalf x₀ hSigma ha b₀]

/-- Conditional variance of the normal projection `x ↦ ⟪a, x⟫` on `{x | b₀ ≤ ⟪a, x⟫}`
(`eq:T-moments`, part 2). -/
theorem variance_inner_condHalfspace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x₀ : EuclideanSpace ℝ ι) {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.PosDef)
    {a : EuclideanSpace ℝ ι} (ha : a ≠ 0) (b₀ : ℝ) :
    Var[fun x ↦ ⟪a, x⟫; (localInputDist x₀ Sigma)[|{x | b₀ ≤ ⟪a, x⟫}]] =
      mahalanobisStdDev Sigma a ^ 2 *
        (1 - invMillsRatio (mahalanobisSignedDist Sigma x₀ a b₀) *
          (invMillsRatio (mahalanobisSignedDist Sigma x₀ a b₀) -
            mahalanobisSignedDist Sigma x₀ a b₀)) := by
  have hmeas : Measurable (fun x : EuclideanSpace ℝ ι ↦ ⟪a, x⟫) := by fun_prop
  rw [← variance_id_map hmeas.aemeasurable, map_inner_condHalfspace x₀ hSigma.posSemidef a b₀,
    variance_id_truncatedUpperHalf x₀ hSigma ha b₀]

end HalfspaceDecomposition

/-! ### 3. Closed-Form Conditional Mean and Covariance (`eq:cond-mean`, `eq:cond-cov`) -/

section ConditionalMoments

/-- **Closed-form typical violating input (`eq:cond-mean`)**: under `X ~ N(x₀, Σ)` conditioned on
`{b₀ ≤ ⟪a, X⟫}`, `𝔼[X | b₀ ≤ ⟪a, X⟫] = x₀ + (λ / s) • Σ a`. -/
theorem integral_id_condHalfspace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x₀ : EuclideanSpace ℝ ι) {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.PosDef)
    {a : EuclideanSpace ℝ ι} (ha : a ≠ 0) (b₀ : ℝ) :
    ∫ x, x ∂(localInputDist x₀ Sigma)[|{x | b₀ ≤ ⟪a, x⟫}] =
      x₀ + (invMillsRatio (mahalanobisSignedDist Sigma x₀ a b₀) /
        mahalanobisStdDev Sigma a) • Sigma.toEuclideanLin a := by
  set μ₁ := TauCeti.Probability.truncatedNormalMeasure ⟪a, x₀⟫
    (mahalanobisStdDev Sigma a ^ 2).toNNReal (Ici b₀)
  set μ₂ := multivariateGaussian (0 : EuclideanSpace ℝ ι) (halfspaceResidualCov Sigma a)
  have : IsProbabilityMeasure μ₁ := isProbabilityMeasure_truncatedUpperHalf x₀ hSigma ha b₀
  have hΨ_meas : Measurable (halfspaceReconstructMap x₀ Sigma a) := by fun_prop
  have hint_t : Integrable (fun p : ℝ × EuclideanSpace ℝ ι ↦ p.1 - ⟪a, x₀⟫) (μ₁.prod μ₂) :=
    (((TauCeti.Probability.memLp_id_truncatedNormalMeasure ⟪a, x₀⟫
      (mahalanobisStdDev Sigma a ^ 2).toNNReal (Ici b₀) 2).comp_fst μ₂).sub
      (memLp_const _)).integrable one_le_two
  have hint_w : Integrable (fun p : ℝ × EuclideanSpace ℝ ι ↦ p.2) (μ₁.prod μ₂) :=
    ((IsGaussian.memLp_two_id (μ := μ₂)).comp_snd μ₁).integrable one_le_two
  rw [condHalfspace_eq_map_prod x₀ hSigma ha b₀]
  have hmap := integral_map (μ := μ₁.prod μ₂) (φ := halfspaceReconstructMap x₀ Sigma a)
    hΨ_meas.aemeasurable (f := fun x : EuclideanSpace ℝ ι ↦ x) aestronglyMeasurable_id
  rw [hmap]
  dsimp only [halfspaceReconstructMap]
  rw [integral_add (f := fun p ↦ x₀ + (p.1 - ⟪a, x₀⟫) • halfspaceSlope Sigma a)
      ((integrable_const x₀).add (hint_t.smul_const _)) hint_w,
    integral_add (f := fun _ ↦ x₀) (integrable_const x₀) (hint_t.smul_const _),
    integral_const, probReal_univ, one_smul, integral_smul_const]
  have hmean_t : ∫ p : ℝ × EuclideanSpace ℝ ι, (p.1 - ⟪a, x₀⟫) ∂(μ₁.prod μ₂) =
      mahalanobisStdDev Sigma a * invMillsRatio (mahalanobisSignedDist Sigma x₀ a b₀) := by
    have hmap_fst := integral_map (μ := μ₁.prod μ₂) (φ := Prod.fst) measurable_fst.aemeasurable
      (f := fun t : ℝ ↦ t - ⟪a, x₀⟫) (by fun_prop)
    have hint_id : Integrable (fun t : ℝ ↦ t) μ₁ :=
      (TauCeti.Probability.memLp_id_truncatedNormalMeasure ⟪a, x₀⟫
        (mahalanobisStdDev Sigma a ^ 2).toNNReal (Ici b₀) 2).integrable one_le_two
    rw [← hmap_fst, (measurePreserving_fst (μ := μ₁) (ν := μ₂)).map_eq,
      integral_sub hint_id (integrable_const _),
      integral_id_truncatedUpperHalf x₀ hSigma ha b₀, integral_const, probReal_univ, smul_eq_mul,
      one_mul, add_sub_cancel_left]
  have hmean_w : ∫ p : ℝ × EuclideanSpace ℝ ι, p.2 ∂(μ₁.prod μ₂) = 0 := by
    have hmap_snd := integral_map (μ := μ₁.prod μ₂) (φ := Prod.snd) measurable_snd.aemeasurable
      (f := fun w : EuclideanSpace ℝ ι ↦ w) aestronglyMeasurable_id
    rw [← hmap_snd, (measurePreserving_snd (μ := μ₁) (ν := μ₂)).map_eq]
    exact integral_id_multivariateGaussian
  have hs_ne : mahalanobisStdDev Sigma a ≠ 0 := (mahalanobisStdDev_pos hSigma ha).ne'
  rw [hmean_t, hmean_w, add_zero, halfspaceSlope, smul_smul]
  congr 2
  field_simp [hs_ne]

/-- Equivalent form of `eq:cond-mean` in terms of `mostSensitiveDir`:
`𝔼[X | b₀ ≤ ⟪a, X⟫] = x₀ + λ • v^*`. -/
theorem integral_id_condHalfspace_eq_mostSensitiveDir {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x₀ : EuclideanSpace ℝ ι) {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.PosDef)
    {a : EuclideanSpace ℝ ι} (ha : a ≠ 0) (b₀ : ℝ) :
    ∫ x, x ∂(localInputDist x₀ Sigma)[|{x | b₀ ≤ ⟪a, x⟫}] =
      x₀ + invMillsRatio (mahalanobisSignedDist Sigma x₀ a b₀) • mostSensitiveDir Sigma a := by
  rw [integral_id_condHalfspace x₀ hSigma ha b₀, mostSensitiveDir_def, smul_smul, div_eq_mul_inv]

/-- **Coordinatewise conditional covariance (`eq:cond-cov`)**: for any coordinates `i, j : ι`,
`cov[fun x ↦ x i, fun x ↦ x j; Q_half] = Σ i j - (λ (λ - α) / s ^ 2) * (Σ *ᵥ a) i * (Σ *ᵥ a) j`. -/
theorem covariance_eval_condHalfspace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x₀ : EuclideanSpace ℝ ι) {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.PosDef)
    {a : EuclideanSpace ℝ ι} (ha : a ≠ 0) (b₀ : ℝ) (i j : ι) :
    cov[fun x ↦ x i, fun x ↦ x j; (localInputDist x₀ Sigma)[|{x | b₀ ≤ ⟪a, x⟫}]] =
      Sigma i j -
        (invMillsRatio (mahalanobisSignedDist Sigma x₀ a b₀) *
          (invMillsRatio (mahalanobisSignedDist Sigma x₀ a b₀) -
            mahalanobisSignedDist Sigma x₀ a b₀) /
          mahalanobisStdDev Sigma a ^ 2) *
          (Sigma *ᵥ a.ofLp) i * (Sigma *ᵥ a.ofLp) j := by
  set s := mahalanobisStdDev Sigma a
  set α := mahalanobisSignedDist Sigma x₀ a b₀
  set lam := invMillsRatio α
  have hΨ_meas : Measurable (halfspaceReconstructMap x₀ Sigma a) := by fun_prop
  rw [condHalfspace_eq_map_prod x₀ hSigma ha b₀]
  set μ₁ := TauCeti.Probability.truncatedNormalMeasure ⟪a, x₀⟫ (s ^ 2).toNNReal (Ici b₀)
  set μ₂ := multivariateGaussian (0 : EuclideanSpace ℝ ι) (halfspaceResidualCov Sigma a)
  have : IsProbabilityMeasure μ₁ := isProbabilityMeasure_truncatedUpperHalf x₀ hSigma ha b₀
  rw [covariance_map (by fun_prop) (by fun_prop) hΨ_meas.aemeasurable]
  let fT : ι → ℝ × EuclideanSpace ℝ ι → ℝ := fun k p ↦ halfspaceSlope Sigma a k * p.1
  let fW : ι → ℝ × EuclideanSpace ℝ ι → ℝ := fun k p ↦ p.2 k
  let c₀ : ι → ℝ := fun k ↦ x₀ k - halfspaceSlope Sigma a k * ⟪a, x₀⟫
  have hcoord : ∀ k, ((fun x : EuclideanSpace ℝ ι ↦ x k) ∘ halfspaceReconstructMap x₀ Sigma a) =
      fun p ↦ c₀ k + (fT k + fW k) p := by
    intro k
    funext p
    simp only [Function.comp_apply, halfspaceReconstructMap, PiLp.add_apply, PiLp.smul_apply,
      Pi.add_apply, smul_eq_mul, c₀, fT, fW]
    ring
  have hmemT : ∀ k, MemLp (fT k) 2 (μ₁.prod μ₂) := fun k ↦
    ((TauCeti.Probability.memLp_id_truncatedNormalMeasure ⟪a, x₀⟫ (s ^ 2).toNNReal (Ici b₀) 2)
      |>.comp_fst μ₂).const_mul (halfspaceSlope Sigma a k)
  have hmemW : ∀ k, MemLp (fW k) 2 (μ₁.prod μ₂) := fun k ↦ by
    have hw : MemLp (fun w : EuclideanSpace ℝ ι ↦ w k) 2 μ₂ := by
      simpa only [id_eq, EuclideanSpace.coe_proj] using
        (IsGaussian.memLp_two_id (μ := μ₂)).continuousLinearMap_comp
          (EuclideanSpace.proj (𝕜 := ℝ) k)
    exact hw.comp_snd μ₁
  have hcov_TW : ∀ k l, cov[fT k, fW l; μ₁.prod μ₂] = 0 := fun k l ↦ by
    have hind : IndepFun (fT k) (fW l) (μ₁.prod μ₂) :=
      indepFun_prod₀ (X := fun t : ℝ ↦ halfspaceSlope Sigma a k * t)
        (Y := fun w : EuclideanSpace ℝ ι ↦ w l) (by fun_prop) (by fun_prop)
    exact hind.covariance_eq_zero (hmemT k) (hmemW l)
  have hcov_WT : ∀ k l, cov[fW k, fT l; μ₁.prod μ₂] = 0 := fun k l ↦ by
    rw [covariance_comm, hcov_TW l k]
  rw [hcoord i, hcoord j,
    covariance_const_add_left ((hmemT i).add (hmemW i) |>.integrable one_le_two),
    covariance_const_add_right ((hmemT j).add (hmemW j) |>.integrable one_le_two),
    covariance_add_left (hmemT i) (hmemW i) ((hmemT j).add (hmemW j)),
    covariance_add_right (hmemT i) (hmemT j) (hmemW j),
    covariance_add_right (hmemW i) (hmemT j) (hmemW j),
    hcov_TW i j, hcov_WT i j, add_zero, zero_add]
  have hcov_TT : cov[fT i, fT j; μ₁.prod μ₂] =
      halfspaceSlope Sigma a i * halfspaceSlope Sigma a j * Var[id; μ₁] := by
    have hvar : Var[Prod.fst; μ₁.prod μ₂] = Var[id; μ₁] :=
      (measurePreserving_fst (μ := μ₁) (ν := μ₂)).variance_fun_comp
        (f := id) measurable_id.aemeasurable
    dsimp [fT]
    rw [covariance_const_mul_left, covariance_const_mul_right, covariance_self
        measurable_fst.aemeasurable, hvar]
    ring
  have hcov_WW : cov[fW i, fW j; μ₁.prod μ₂] = halfspaceResidualCov Sigma a i j := by
    have hmp : cov[fun w : EuclideanSpace ℝ ι ↦ w i, fun w ↦ w j; (μ₁.prod μ₂).map Prod.snd] =
        cov[fW i, fW j; μ₁.prod μ₂] :=
      covariance_map (by fun_prop) (by fun_prop) measurable_snd.aemeasurable
    rw [← hmp, (measurePreserving_snd (μ := μ₁) (ν := μ₂)).map_eq, ← TauCeti.covMatrix_apply,
      TauCeti.Probability.covMatrix_multivariateGaussian 0
        (posSemidef_halfspaceResidualCov hSigma ha)]
  have hs_ne : s ≠ 0 := (mahalanobisStdDev_pos hSigma ha).ne'
  rw [hcov_TT, hcov_WW, variance_id_truncatedUpperHalf x₀ hSigma ha b₀]
  simp only [halfspaceSlope_apply, halfspaceResidualCov, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, smul_eq_mul, s, α, lam]
  field_simp [hs_ne]
  ring

/-- **Closed-form conditional covariance matrix (`eq:cond-cov`)**: under `X ~ N(x₀, Σ)` conditioned
on `{b₀ ≤ ⟪a, X⟫}`,
`Cov[X | b₀ ≤ ⟪a, X⟫] = Σ - (λ (λ - α) / s ^ 2) • (Σ a) (Σ a)ᵀ`. -/
theorem covMatrix_condHalfspace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x₀ : EuclideanSpace ℝ ι) {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.PosDef)
    {a : EuclideanSpace ℝ ι} (ha : a ≠ 0) (b₀ : ℝ) :
    TauCeti.covMatrix ((localInputDist x₀ Sigma)[|{x | b₀ ≤ ⟪a, x⟫}]) =
      Sigma -
        ((invMillsRatio (mahalanobisSignedDist Sigma x₀ a b₀) *
          (invMillsRatio (mahalanobisSignedDist Sigma x₀ a b₀) -
            mahalanobisSignedDist Sigma x₀ a b₀)) /
          mahalanobisStdDev Sigma a ^ 2) •
          Matrix.vecMulVec (Sigma *ᵥ a.ofLp) (Sigma *ᵥ a.ofLp) := by
  ext i j
  rw [TauCeti.covMatrix_apply, covariance_eval_condHalfspace x₀ hSigma ha b₀ i j]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  ring

/-- Equivalent matrix-product form of `eq:cond-cov` matching `Σ - (Σ a aᵀ Σ / s ^ 2) λ (λ - α)`. -/
theorem covMatrix_condHalfspace_eq_mul_vecMulVec_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x₀ : EuclideanSpace ℝ ι) {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.PosDef)
    {a : EuclideanSpace ℝ ι} (ha : a ≠ 0) (b₀ : ℝ) :
    TauCeti.covMatrix ((localInputDist x₀ Sigma)[|{x | b₀ ≤ ⟪a, x⟫}]) =
      Sigma -
        ((invMillsRatio (mahalanobisSignedDist Sigma x₀ a b₀) *
          (invMillsRatio (mahalanobisSignedDist Sigma x₀ a b₀) -
            mahalanobisSignedDist Sigma x₀ a b₀)) /
          mahalanobisStdDev Sigma a ^ 2) •
          (Sigma * Matrix.vecMulVec a.ofLp a.ofLp * Sigma) := by
  rw [covMatrix_condHalfspace x₀ hSigma ha b₀]
  congr 2
  ext i j
  have hsymm : ∀ l, Sigma l j = Sigma j l := fun l ↦ by
    simpa using hSigma.isHermitian.apply j l
  rw [Matrix.vecMulVec_apply, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct,
    Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, Matrix.vecMulVec_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hsymm l]
  ring

/-- Basis-free `covarianceBilin` form of the closed-form conditional covariance (`eq:cond-cov`). -/
theorem covarianceBilin_condHalfspace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x₀ : EuclideanSpace ℝ ι) {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.PosDef)
    {a : EuclideanSpace ℝ ι} (ha : a ≠ 0) (b₀ : ℝ) (u v : EuclideanSpace ℝ ι) :
    covarianceBilin ((localInputDist x₀ Sigma)[|{x | b₀ ≤ ⟪a, x⟫}]) u v =
      ⟪u, Sigma.toEuclideanLin v⟫ -
        (invMillsRatio (mahalanobisSignedDist Sigma x₀ a b₀) *
          (invMillsRatio (mahalanobisSignedDist Sigma x₀ a b₀) -
            mahalanobisSignedDist Sigma x₀ a b₀) /
          mahalanobisStdDev Sigma a ^ 2) *
          ⟪u, Sigma.toEuclideanLin a⟫ * ⟪v, Sigma.toEuclideanLin a⟫ := by
  have := isProbabilityMeasure_condHalfspace x₀ hSigma ha b₀
  set c := invMillsRatio (mahalanobisSignedDist Sigma x₀ a b₀) *
      (invMillsRatio (mahalanobisSignedDist Sigma x₀ a b₀) -
        mahalanobisSignedDist Sigma x₀ a b₀) /
      mahalanobisStdDev Sigma a ^ 2
  have hlin :
      (Sigma - c • Matrix.vecMulVec (Sigma *ᵥ a.ofLp) (Sigma *ᵥ a.ofLp)).toEuclideanLin v =
        Sigma.toEuclideanLin v - c • (⟪v, Sigma.toEuclideanLin a⟫ • Sigma.toEuclideanLin a) := by
    ext i
    change ((Sigma - c • Matrix.vecMulVec (Sigma *ᵥ a.ofLp) (Sigma *ᵥ a.ofLp)) *ᵥ v.ofLp) i =
      (Sigma *ᵥ v.ofLp) i - c * (⟪v, Sigma.toEuclideanLin a⟫ * (Sigma *ᵥ a.ofLp) i)
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    congr 2
    rw [Matrix.mulVec, dotProduct]
    simp only [Matrix.vecMulVec_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Matrix.toLpLin_apply]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [TauCeti.covarianceBilin_eq_covMatrix _ (memLp_two_id_condHalfspace x₀ hSigma ha b₀) u v,
    covMatrix_condHalfspace x₀ hSigma ha b₀,
    show (invMillsRatio (mahalanobisSignedDist Sigma x₀ a b₀) *
      (invMillsRatio (mahalanobisSignedDist Sigma x₀ a b₀) -
        mahalanobisSignedDist Sigma x₀ a b₀)) /
      mahalanobisStdDev Sigma a ^ 2 = c from rfl,
    hlin, inner_sub_right, real_inner_smul_right, real_inner_smul_right]
  ring

/-- The conditional covariance matrix `TauCeti.covMatrix Q_half` remains strictly positive definite
whenever `Sigma.PosDef` and `a ≠ 0`. -/
theorem posDef_covMatrix_condHalfspace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x₀ : EuclideanSpace ℝ ι) {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.PosDef)
    {a : EuclideanSpace ℝ ι} (ha : a ≠ 0) (b₀ : ℝ) :
    (TauCeti.covMatrix ((localInputDist x₀ Sigma)[|{x | b₀ ≤ ⟪a, x⟫}])).PosDef := by
  set Q := (localInputDist x₀ Sigma)[|{x | b₀ ≤ ⟪a, x⟫}]
  set s := mahalanobisStdDev Sigma a
  set α := mahalanobisSignedDist Sigma x₀ a b₀
  set lam := invMillsRatio α
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (TauCeti.isHermitian_covMatrix Q) fun u hu ↦ ?_
  have hs_pos : 0 < s := mahalanobisStdDev_pos hSigma ha
  have h1_pos : 0 < 1 - lam * (lam - α) := sub_pos.mpr (invMillsRatio_mul_sub_lt_one α)
  have hres_nonneg : 0 ≤ star u ⬝ᵥ (halfspaceResidualCov Sigma a *ᵥ u) :=
    (posSemidef_halfspaceResidualCov hSigma ha).dotProduct_mulVec_nonneg u
  have hvv : star u ⬝ᵥ (Matrix.vecMulVec (Sigma *ᵥ a.ofLp) (Sigma *ᵥ a.ofLp) *ᵥ u) =
      (u ⬝ᵥ (Sigma *ᵥ a.ofLp)) ^ 2 := by
    generalize Sigma *ᵥ a.ofLp = w
    simp only [star_trivial, sq, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hsplit : star u ⬝ᵥ (TauCeti.covMatrix Q *ᵥ u) =
      star u ⬝ᵥ (halfspaceResidualCov Sigma a *ᵥ u) +
        ((1 - lam * (lam - α)) / s ^ 2) * (u ⬝ᵥ (Sigma *ᵥ a.ofLp)) ^ 2 := by
    have hcov_u : star u ⬝ᵥ (TauCeti.covMatrix Q *ᵥ u) =
        star u ⬝ᵥ (Sigma *ᵥ u) - ((lam * (lam - α)) / s ^ 2) * (u ⬝ᵥ (Sigma *ᵥ a.ofLp)) ^ 2 := by
      rw [covMatrix_condHalfspace x₀ hSigma ha b₀, Matrix.sub_mulVec, Matrix.smul_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul, hvv]
    have hres_u : star u ⬝ᵥ (halfspaceResidualCov Sigma a *ᵥ u) =
        star u ⬝ᵥ (Sigma *ᵥ u) - (s ^ 2)⁻¹ * (u ⬝ᵥ (Sigma *ᵥ a.ofLp)) ^ 2 := by
      rw [halfspaceResidualCov, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul, hvv]
    rw [hcov_u, hres_u]
    field_simp [hs_pos.ne']
    ring
  rw [hsplit]
  by_cases hdot : u ⬝ᵥ (Sigma *ᵥ a.ofLp) = 0
  · have hres_eq : star u ⬝ᵥ (halfspaceResidualCov Sigma a *ᵥ u) = star u ⬝ᵥ (Sigma *ᵥ u) := by
      rw [halfspaceResidualCov, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul, hvv, hdot, zero_pow two_ne_zero, mul_zero, sub_zero]
    rw [hdot, zero_pow two_ne_zero, mul_zero, add_zero, hres_eq]
    exact hSigma.dotProduct_mulVec_pos hu
  · have hsq_pos : 0 < ((1 - lam * (lam - α)) / s ^ 2) * (u ⬝ᵥ (Sigma *ᵥ a.ofLp)) ^ 2 :=
      mul_pos (div_pos h1_pos (sq_pos_of_pos hs_pos)) (sq_pos_of_ne_zero hdot)
    linarith

end ConditionalMoments

/-! ### 4. Closed-Form Expected Violation Severity and Tail Quantiles (`eq:severity`) -/

section Severity

/-- **Closed-form half-space excess expectation**: under `X ~ N(x₀, Σ)` conditioned on
`{b₀ ≤ ⟪a, X⟫}`, `𝔼[⟪a, X⟫ - b₀ | b₀ ≤ ⟪a, X⟫] = s * (λ - α)`. -/
theorem integral_halfspace_excess_condHalfspace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x₀ : EuclideanSpace ℝ ι) {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.PosDef)
    {a : EuclideanSpace ℝ ι} (ha : a ≠ 0) (b₀ : ℝ) :
    ∫ x, (⟪a, x⟫ - b₀) ∂(localInputDist x₀ Sigma)[|{x | b₀ ≤ ⟪a, x⟫}] =
      mahalanobisStdDev Sigma a *
        (invMillsRatio (mahalanobisSignedDist Sigma x₀ a b₀) -
          mahalanobisSignedDist Sigma x₀ a b₀) := by
  have := isProbabilityMeasure_condHalfspace x₀ hSigma ha b₀
  have hint_inner : Integrable (fun x : EuclideanSpace ℝ ι ↦ ⟪a, x⟫)
      ((localInputDist x₀ Sigma)[|{x | b₀ ≤ ⟪a, x⟫}]) :=
    (innerSL ℝ a).integrable_comp (integrable_id_condHalfspace x₀ hSigma ha b₀)
  have hs_ne : mahalanobisStdDev Sigma a ≠ 0 := (mahalanobisStdDev_pos hSigma ha).ne'
  rw [integral_sub hint_inner (integrable_const b₀), integral_inner_condHalfspace x₀ hSigma ha b₀,
    integral_const, probReal_univ, smul_eq_mul, one_mul, mahalanobisSignedDist_def]
  field_simp [hs_ne]
  ring

/-- The expected half-space violation excess `𝔼[⟪a, X⟫ - b₀ | b₀ ≤ ⟪a, X⟫]` is strictly positive. -/
lemma integral_halfspace_excess_condHalfspace_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x₀ : EuclideanSpace ℝ ι) {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.PosDef)
    {a : EuclideanSpace ℝ ι} (ha : a ≠ 0) (b₀ : ℝ) :
    0 < ∫ x, (⟪a, x⟫ - b₀) ∂(localInputDist x₀ Sigma)[|{x | b₀ ≤ ⟪a, x⟫}] := by
  rw [integral_halfspace_excess_condHalfspace x₀ hSigma ha b₀]
  exact mul_pos (mahalanobisStdDev_pos hSigma ha)
    (sub_pos.mpr (gt_invMillsRatio_sub_self _))

/-- **Half-space excess survival probability**: for `0 ≤ t`, the conditional probability that the
violation excess `⟪a, X⟫ - b₀` is at least `t` given `b₀ ≤ ⟪a, X⟫` equals
`gaussianQ (α + t / s) / gaussianQ α`. -/
theorem condHalfspace_real_excess_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x₀ : EuclideanSpace ℝ ι) {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.PosDef)
    {a : EuclideanSpace ℝ ι} (ha : a ≠ 0) (b₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ((localInputDist x₀ Sigma)[|{x | b₀ ≤ ⟪a, x⟫}]).real {x | t ≤ ⟪a, x⟫ - b₀} =
      gaussianQ (mahalanobisSignedDist Sigma x₀ a b₀ + t / mahalanobisStdDev Sigma a) /
        gaussianQ (mahalanobisSignedDist Sigma x₀ a b₀) := by
  have hset : {x : EuclideanSpace ℝ ι | t ≤ ⟪a, x⟫ - b₀} = {x | b₀ + t ≤ ⟪a, x⟫} := by
    ext x
    simp only [mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  have hmeas_t : MeasurableSet {x : EuclideanSpace ℝ ι | b₀ + t ≤ ⟪a, x⟫} :=
    measurableSet_le measurable_const (by fun_prop)
  have hsub : {x : EuclideanSpace ℝ ι | b₀ + t ≤ ⟪a, x⟫} ⊆ {x | b₀ ≤ ⟪a, x⟫} :=
    fun x hx ↦ by dsimp at hx ⊢; linarith
  rw [hset, cond_real_of_subset hmeas_t hsub,
    localInputDist_real_halfspace x₀ hSigma ha (b₀ + t),
    localInputDist_real_halfspace x₀ hSigma ha b₀, mahalanobisSignedDist_def,
    show (b₀ + t - ⟪a, x₀⟫) / mahalanobisStdDev Sigma a =
      (b₀ - ⟪a, x₀⟫) / mahalanobisStdDev Sigma a + t / mahalanobisStdDev Sigma a by ring]

/-- **Closed-form expected linear violation severity (`eq:severity`)**: for an affine optimal-basis
piece `Z₀(x) = C₀ *ᵥ x.ofLp + d₀` with half-space normal `a = violationHalfspaceNormal C₀ w`
(`a ≠ 0`) and offset `b₀ = violationHalfspaceOffset w d₀ γ`,
`𝔼[w ⬝ᵥ (C₀ *ᵥ X + d₀) - γ | b₀ ≤ ⟪a, X⟫] = s * (λ - α)`. -/
theorem integral_linear_severity_condHalfspace {m p : ℕ}
    (C₀ : Matrix (Fin m) (Fin p) ℝ) (d₀ w : Fin m → ℝ) (γ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin p)) {Sigma : Matrix (Fin p) (Fin p) ℝ} (hSigma : Sigma.PosDef)
    (ha : violationHalfspaceNormal C₀ w ≠ 0) :
    let a := violationHalfspaceNormal C₀ w
    let b₀ := violationHalfspaceOffset w d₀ γ
    let s := mahalanobisStdDev Sigma a
    let α := mahalanobisSignedDist Sigma x₀ a b₀
    ∫ x, (w ⬝ᵥ (C₀ *ᵥ x.ofLp + d₀) - γ) ∂(localInputDist x₀ Sigma)[|{x | b₀ ≤ ⟪a, x⟫}] =
      s * (invMillsRatio α - α) := by
  dsimp only
  simp_rw [linear_violation_margin_eq_inner_sub C₀ d₀ w γ]
  exact integral_halfspace_excess_condHalfspace x₀ hSigma ha (violationHalfspaceOffset w d₀ γ)

/-- Expected violation severity in terms of `basicSolution A (affinePredictor B b x) B₀ hcard`
for an optimal basis `B₀` (`eq:severity`). -/
theorem integral_basicSolution_severity_condHalfspace {d m p : ℕ}
    (A : Matrix (Fin d) (Fin m) ℝ) (B : Matrix (Fin d) (Fin p) ℝ) (b : Fin d → ℝ)
    (B₀ : Finset (Fin d)) (hcard : B₀.card = m) (w : Fin m → ℝ) (γ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin p)) {Sigma : Matrix (Fin p) (Fin p) ℝ} (hSigma : Sigma.PosDef)
    (ha : violationHalfspaceNormal (affineCoeffMatrix A B B₀ hcard) w ≠ 0) :
    let C₀ := affineCoeffMatrix A B B₀ hcard
    let d₀ := affineOffsetVec A b B₀ hcard
    let a := violationHalfspaceNormal C₀ w
    let b₀ := violationHalfspaceOffset w d₀ γ
    let s := mahalanobisStdDev Sigma a
    let α := mahalanobisSignedDist Sigma x₀ a b₀
    ∫ x, (w ⬝ᵥ basicSolution A (affinePredictor B b x) B₀ hcard - γ)
        ∂(localInputDist x₀ Sigma)[|{x | b₀ ≤ ⟪a, x⟫}] =
      s * (invMillsRatio α - α) := by
  dsimp only
  simp_rw [basicSolution_affinePredictor_eq A B b B₀ hcard]
  exact integral_linear_severity_condHalfspace _ _ w γ x₀ hSigma ha

/-- When `basisRegion A B b B₀ _` covers `Set.univ` (no non-trivial basis-change facets), the true
LP optimal solution `lpOptimalSol A c (affinePredictor B b x)` agrees globally with `Z₀(x)` and its
conditional expected violation severity equals `s * (λ - α)` exactly. -/
theorem integral_lpOptimalSol_severity_condHalfspace_of_basisRegion_eq_univ {d m p : ℕ}
    {A : Matrix (Fin d) (Fin m) ℝ} {B : Matrix (Fin d) (Fin p) ℝ} {b : Fin d → ℝ}
    {c z₀ : Fin m → ℝ} {x₀ : EuclideanSpace ℝ (Fin p)}
    (hopt : IsNondegenerateVertexOptimal A (affinePredictor B b x₀) c z₀)
    (huniv : basisRegion A B b (activeConstraints A (affinePredictor B b x₀) z₀)
      hopt.activeConstraints_card_eq = univ)
    (w : Fin m → ℝ) (γ : ℝ) {Sigma : Matrix (Fin p) (Fin p) ℝ} (hSigma : Sigma.PosDef)
    (ha : violationHalfspaceNormal
      (affineCoeffMatrix A B (activeConstraints A (affinePredictor B b x₀) z₀)
        hopt.activeConstraints_card_eq) w ≠ 0) :
    let B₀ := activeConstraints A (affinePredictor B b x₀) z₀
    let C₀ := affineCoeffMatrix A B B₀ hopt.activeConstraints_card_eq
    let d₀ := affineOffsetVec A b B₀ hopt.activeConstraints_card_eq
    let a := violationHalfspaceNormal C₀ w
    let b₀ := violationHalfspaceOffset w d₀ γ
    let S := linearViolationSet w γ (fun x ↦ lpOptimalSol A c (affinePredictor B b x))
    ∫ x, (w ⬝ᵥ lpOptimalSol A c (affinePredictor B b x) - γ)
        ∂violationDistribution (localInputDist x₀ Sigma) S =
      mahalanobisStdDev Sigma a *
        (invMillsRatio (mahalanobisSignedDist Sigma x₀ a b₀) -
          mahalanobisSignedDist Sigma x₀ a b₀) := by
  intro B₀ C₀ d₀ a b₀ S
  have hlp : ∀ x, lpOptimalSol A c (affinePredictor B b x) = C₀ *ᵥ x.ofLp + d₀ := fun x ↦
    hopt.lpOptimalSol_eq_affine_on_basisRegion (huniv ▸ mem_univ x)
  have hS : S = {x | b₀ ≤ ⟪a, x⟫} := by
    ext x
    rw [mem_linearViolationSet_iff, hlp x, mem_ofPred_eq]
    have hm := linear_violation_margin_eq_inner_sub C₀ d₀ w γ x
    change γ ≤ w ⬝ᵥ (C₀ *ᵥ x.ofLp + d₀) ↔
      violationHalfspaceOffset w d₀ γ ≤ ⟪violationHalfspaceNormal C₀ w, x⟫
    constructor <;> intro h <;> linarith
  rw [violationDistribution_eq_cond, hS]
  simp_rw [hlp]
  exact integral_linear_severity_condHalfspace C₀ d₀ w γ x₀ hSigma ha

/-- **Closed-form linear violation severity upper-tail identity**: for `0 ≤ t`, the conditional
probability that `w ⬝ᵥ (C₀ *ᵥ X + d₀) - γ ≥ t` given `b₀ ≤ ⟪a, X⟫` equals
`gaussianQ (α + t / s) / gaussianQ α`. -/
theorem condHalfspace_real_linear_severity_ge {m p : ℕ}
    (C₀ : Matrix (Fin m) (Fin p) ℝ) (d₀ w : Fin m → ℝ) (γ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin p)) {Sigma : Matrix (Fin p) (Fin p) ℝ} (hSigma : Sigma.PosDef)
    (ha : violationHalfspaceNormal C₀ w ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    let a := violationHalfspaceNormal C₀ w
    let b₀ := violationHalfspaceOffset w d₀ γ
    let s := mahalanobisStdDev Sigma a
    let α := mahalanobisSignedDist Sigma x₀ a b₀
    ((localInputDist x₀ Sigma)[|{x | b₀ ≤ ⟪a, x⟫}]).real
        {x | t ≤ w ⬝ᵥ (C₀ *ᵥ x.ofLp + d₀) - γ} =
      gaussianQ (α + t / s) / gaussianQ α := by
  dsimp only
  simp_rw [linear_violation_margin_eq_inner_sub C₀ d₀ w γ]
  exact condHalfspace_real_excess_ge x₀ hSigma ha (violationHalfspaceOffset w d₀ γ) ht

end Severity

/-! ### 5. Rate Sensitivity, Attribution Direction, and Corollary 1 (`eq:sensitivity`,
`cor:statistics`) -/

section SensitivityAndCertificate

/-- Closed-form single-region local violation rate `ν_local(x) = Φ(-d^*_Σ(x))` as a function of the
reference input `x : EuclideanSpace ℝ ι`. -/
def localRateClosedForm {ι : Type*} [Fintype ι] [DecidableEq ι] (Sigma : Matrix ι ι ℝ)
    (a : EuclideanSpace ℝ ι) (b₀ : ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  stdNormalCDF (-mahalanobisSignedDist Sigma x a b₀)

lemma localRateClosedForm_def {ι : Type*} [Fintype ι] [DecidableEq ι] (Sigma : Matrix ι ι ℝ)
    (a : EuclideanSpace ℝ ι) (b₀ : ℝ) :
    localRateClosedForm Sigma a b₀ =
      fun x ↦ stdNormalCDF (-mahalanobisSignedDist Sigma x a b₀) := by
  rfl

@[simp, grind =]
lemma localRateClosedForm_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (Sigma : Matrix ι ι ℝ)
    (a : EuclideanSpace ℝ ι) (b₀ : ℝ) (x : EuclideanSpace ℝ ι) :
    localRateClosedForm Sigma a b₀ x = stdNormalCDF (-mahalanobisSignedDist Sigma x a b₀) := by
  rfl

lemma localRateClosedForm_eq_gaussianQ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Sigma : Matrix ι ι ℝ) (a : EuclideanSpace ℝ ι) (b₀ : ℝ) (x : EuclideanSpace ℝ ι) :
    localRateClosedForm Sigma a b₀ x = gaussianQ (mahalanobisSignedDist Sigma x a b₀) :=
  stdNormalCDF_neg_eq_gaussianQ _

/-- Fréchet derivative of `x ↦ mahalanobisSignedDist Sigma x a b₀` with respect to `x`:
`∂ d^*_Σ / ∂ x₀ = -(s⁻¹ • a)`. -/
theorem hasFDerivAt_mahalanobisSignedDist {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x₀ : EuclideanSpace ℝ ι) (Sigma : Matrix ι ι ℝ) (a : EuclideanSpace ℝ ι) (b₀ : ℝ) :
    HasFDerivAt (fun x ↦ mahalanobisSignedDist Sigma x a b₀)
      (innerSL ℝ (-(mahalanobisStdDev Sigma a)⁻¹ • a)) x₀ := by
  set s := mahalanobisStdDev Sigma a
  have hfun : (fun x ↦ mahalanobisSignedDist Sigma x a b₀) =
      fun x ↦ b₀ / s + innerSL ℝ (-s⁻¹ • a) x := by
    funext x
    rw [mahalanobisSignedDist_def, innerSL_apply_apply, real_inner_smul_left, div_eq_mul_inv,
      div_eq_mul_inv]
    ring
  rw [hfun]
  exact ((hasFDerivAt_const (b₀ / s) x₀).fun_add
    (innerSL ℝ (-s⁻¹ • a)).hasFDerivAt).congr_fderiv (zero_add _)

/-- Euclidean gradient of `x ↦ mahalanobisSignedDist Sigma x a b₀` with respect to `x`:
`∇ (d^*_Σ)(x₀) = -(s⁻¹ • a)`. -/
theorem hasGradientAt_mahalanobisSignedDist {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x₀ : EuclideanSpace ℝ ι) (Sigma : Matrix ι ι ℝ) (a : EuclideanSpace ℝ ι) (b₀ : ℝ) :
    HasGradientAt (fun x ↦ mahalanobisSignedDist Sigma x a b₀)
      (-(mahalanobisStdDev Sigma a)⁻¹ • a) x₀ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hasFDerivAt_mahalanobisSignedDist x₀ Sigma a b₀).congr_fderiv ?_
  ext v
  simp

/-- **Closed-form Fréchet sensitivity (`eq:sensitivity`)**: the Fréchet derivative of
`localRateClosedForm Sigma a b₀` at `x₀` is `innerSL ℝ ((gaussianPDFReal 0 1 α / s) • a)`. -/
theorem hasFDerivAt_localRateClosedForm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x₀ : EuclideanSpace ℝ ι) (Sigma : Matrix ι ι ℝ) (a : EuclideanSpace ℝ ι) (b₀ : ℝ) :
    HasFDerivAt (localRateClosedForm Sigma a b₀)
      (innerSL ℝ
        ((gaussianPDFReal 0 1 (mahalanobisSignedDist Sigma x₀ a b₀) /
          mahalanobisStdDev Sigma a) • a))
      x₀ := by
  set α := mahalanobisSignedDist Sigma x₀ a b₀
  set s := mahalanobisStdDev Sigma a
  have hd : HasFDerivAt (fun x ↦ -mahalanobisSignedDist Sigma x a b₀)
      (-innerSL ℝ (-s⁻¹ • a)) x₀ :=
    (hasFDerivAt_mahalanobisSignedDist x₀ Sigma a b₀).neg
  have hcomp : HasFDerivAt (localRateClosedForm Sigma a b₀)
      (gaussianPDFReal 0 1 (-α) • (-innerSL ℝ (-s⁻¹ • a))) x₀ :=
    (hasDerivAt_stdNormalCDF (-α)).comp_hasFDerivAt x₀ hd
  rw [TauCeti.Probability.gaussianPDFReal_zero_neg 1 α] at hcomp
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [smul_apply, neg_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul,
    div_eq_mul_inv]
  ring

/-- **Closed-form Euclidean gradient sensitivity (`eq:sensitivity`)**:
`∂ ν_local / ∂ x₀ = (φ(α) / s) • a`, where `s = mahalanobisStdDev Sigma a` and
`α = mahalanobisSignedDist Sigma x₀ a b₀`. -/
theorem hasGradientAt_localRateClosedForm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x₀ : EuclideanSpace ℝ ι) (Sigma : Matrix ι ι ℝ) (a : EuclideanSpace ℝ ι) (b₀ : ℝ) :
    HasGradientAt (localRateClosedForm Sigma a b₀)
      ((gaussianPDFReal 0 1 (mahalanobisSignedDist Sigma x₀ a b₀) /
        mahalanobisStdDev Sigma a) • a)
      x₀ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hasFDerivAt_localRateClosedForm x₀ Sigma a b₀).congr_fderiv ?_
  ext v
  simp

/-- Value of `gradient (localRateClosedForm Sigma a b₀) x₀` (`eq:sensitivity`). -/
theorem gradient_localRateClosedForm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x₀ : EuclideanSpace ℝ ι) (Sigma : Matrix ι ι ℝ) (a : EuclideanSpace ℝ ι) (b₀ : ℝ) :
    ∇ (localRateClosedForm Sigma a b₀) x₀ =
      (gaussianPDFReal 0 1 (mahalanobisSignedDist Sigma x₀ a b₀) /
        mahalanobisStdDev Sigma a) • a :=
  (hasGradientAt_localRateClosedForm x₀ Sigma a b₀).gradient

/-- The most-sensitive perturbation direction `v^* = mostSensitiveDir Sigma a` has unit squared
`Σ⁻¹`-Mahalanobis norm: `⟪v^*, Σ⁻¹ v^*⟫ = 1`. -/
theorem inner_inv_mostSensitiveDir {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.PosDef) {a : EuclideanSpace ℝ ι} (ha : a ≠ 0) :
    ⟪mostSensitiveDir Sigma a, Sigma⁻¹.toEuclideanLin (mostSensitiveDir Sigma a)⟫ = 1 := by
  have hs_pos : 0 < mahalanobisStdDev Sigma a := mahalanobisStdDev_pos hSigma ha
  have hdet : IsUnit Sigma.det := (Matrix.isUnit_iff_isUnit_det Sigma).mp hSigma.isUnit
  have hinv_lin : Sigma⁻¹.toEuclideanLin (Sigma.toEuclideanLin a) = a := by
    ext i
    change (Sigma⁻¹ *ᵥ (Sigma *ᵥ a.ofLp)) i = a i
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Sigma hdet, Matrix.one_mulVec]
  rw [mostSensitiveDir_def, map_smul, hinv_lin, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm a (Sigma.toEuclideanLin a), ← mahalanobisStdDev_sq hSigma.posSemidef a]
  field_simp [hs_pos.ne']

/-- **Variational characterization of `mostSensitiveDir` (`subsec:local-audit`)**: over the unit
`Σ⁻¹`-Mahalanobis perturbation ball `{δ | ⟪δ, Σ⁻¹ δ⟫ ≤ 1}`, `δ = mostSensitiveDir Sigma a`
uniquely maximizes the closed-form local violation rate `localRateClosedForm Sigma a b₀ (x₀ + δ)`.
-/
theorem localRateClosedForm_add_le_mostSensitiveDir {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x₀ : EuclideanSpace ℝ ι) {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.PosDef)
    {a : EuclideanSpace ℝ ι} (ha : a ≠ 0) (b₀ : ℝ) {δ : EuclideanSpace ℝ ι}
    (hδ : ⟪δ, Sigma⁻¹.toEuclideanLin δ⟫ ≤ 1) :
    localRateClosedForm Sigma a b₀ (x₀ + δ) ≤
        localRateClosedForm Sigma a b₀ (x₀ + mostSensitiveDir Sigma a) ∧
      (localRateClosedForm Sigma a b₀ (x₀ + δ) =
          localRateClosedForm Sigma a b₀ (x₀ + mostSensitiveDir Sigma a) ↔
        δ = mostSensitiveDir Sigma a) := by
  set s := mahalanobisStdDev Sigma a
  set vstar := mostSensitiveDir Sigma a
  have hs_pos : 0 < s := mahalanobisStdDev_pos hSigma ha
  have hSigma_inv : Sigma⁻¹.PosDef := Matrix.posDef_inv_iff.mpr hSigma
  have hdet : IsUnit Sigma.det := (Matrix.isUnit_iff_isUnit_det Sigma).mp hSigma.isUnit
  have hinv_vstar : Sigma⁻¹.toEuclideanLin vstar = s⁻¹ • a := by
    rw [show vstar = s⁻¹ • Sigma.toEuclideanLin a from rfl, map_smul]
    congr 1
    ext i
    change (Sigma⁻¹ *ᵥ (Sigma *ᵥ a.ofLp)) i = a i
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Sigma hdet, Matrix.one_mulVec]
  have hs_sq : s ^ 2 = ⟪a, Sigma.toEuclideanLin a⟫ := mahalanobisStdDev_sq hSigma.posSemidef a
  have hinner_vstar : ⟪a, vstar⟫ = s := by
    rw [show vstar = s⁻¹ • Sigma.toEuclideanLin a from rfl, real_inner_smul_right, ← hs_sq]
    field_simp [hs_pos.ne']
  have hinv_symm : ∀ u w : EuclideanSpace ℝ ι,
      ⟪u, Sigma⁻¹.toEuclideanLin w⟫ = ⟪w, Sigma⁻¹.toEuclideanLin u⟫ := by
    intro u w
    have htr : Sigma⁻¹.transpose = Sigma⁻¹ := by
      ext i j; simpa using hSigma_inv.isHermitian.apply i j
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply]
    change (Sigma⁻¹ *ᵥ w.ofLp) ⬝ᵥ u.ofLp = (Sigma⁻¹ *ᵥ u.ofLp) ⬝ᵥ w.ofLp
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, htr]
  have hdiff_quad : ⟪δ - vstar, Sigma⁻¹.toEuclideanLin (δ - vstar)⟫ =
      ⟪δ, Sigma⁻¹.toEuclideanLin δ⟫ - 2 * (⟪a, δ⟫ / s) + 1 := by
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right,
      hinv_symm vstar δ, inner_inv_mostSensitiveDir hSigma ha, hinv_vstar,
      real_inner_smul_right, real_inner_comm δ a, div_eq_inv_mul]
    ring
  have hdiff_nonneg : 0 ≤ ⟪δ - vstar, Sigma⁻¹.toEuclideanLin (δ - vstar)⟫ := by
    by_cases hne : δ - vstar = 0
    · simp [hne]
    · exact (inner_toEuclideanLin_pos_of_posDef hSigma_inv hne).le
  have hinner_le : ⟪a, δ⟫ ≤ s := by
    have hdiv_le : ⟪a, δ⟫ / s ≤ 1 := by linarith
    exact (div_le_one hs_pos).mp hdiv_le
  have harg_le : -mahalanobisSignedDist Sigma (x₀ + δ) a b₀ ≤
      -mahalanobisSignedDist Sigma (x₀ + vstar) a b₀ := by
    rw [mahalanobisSignedDist_def, mahalanobisSignedDist_def, inner_add_right, inner_add_right,
      hinner_vstar]
    have hsub_ge : b₀ - (⟪a, x₀⟫ + s) ≤ b₀ - (⟪a, x₀⟫ + ⟪a, δ⟫) := by linarith
    exact neg_le_neg (div_le_div_of_nonneg_right hsub_ge hs_pos.le)
  have hmono := TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero
  refine ⟨hmono.monotone harg_le, ?_⟩
  constructor
  · intro heq
    have harg_eq : -mahalanobisSignedDist Sigma (x₀ + δ) a b₀ =
        -mahalanobisSignedDist Sigma (x₀ + vstar) a b₀ :=
      hmono.injective heq
    have hinner_eq : ⟪a, δ⟫ = s := by
      rw [mahalanobisSignedDist_def, mahalanobisSignedDist_def, inner_add_right, inner_add_right,
        hinner_vstar, neg_inj, div_left_inj₀ hs_pos.ne'] at harg_eq
      linarith
    have hquad_zero : ⟪δ - vstar, Sigma⁻¹.toEuclideanLin (δ - vstar)⟫ = 0 := by
      have hdiv_one : ⟪a, δ⟫ / s = 1 := by rw [hinner_eq, div_self hs_pos.ne']
      linarith
    by_contra hne
    exact (inner_toEuclideanLin_pos_of_posDef hSigma_inv (sub_ne_zero.mpr hne)).ne' hquad_zero
  · rintro rfl
    rfl

/-- In the isotropic case `Σ = σ ^ 2 • 1` (`0 < σ`, `a ≠ 0`), `mostSensitiveDir` equals
`(σ / ‖a‖) • a`. -/
theorem mostSensitiveDir_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι] {σ : ℝ} (hσ : 0 < σ)
    (a : EuclideanSpace ℝ ι) :
    mostSensitiveDir (σ ^ 2 • (1 : Matrix ι ι ℝ)) a = (σ / ‖a‖) • a := by
  by_cases ha : a = 0
  · simp [mostSensitiveDir_def, ha]
  · have hlin : (σ ^ 2 • (1 : Matrix ι ι ℝ)).toEuclideanLin a = σ ^ 2 • a := by simp
    rw [mostSensitiveDir_def, mahalanobisStdDev_smul_one hσ.le a, hlin, smul_smul]
    congr 1
    field_simp [hσ.ne', norm_ne_zero_iff.mpr ha]

/-- At unit isotropic covariance `Σ = 1`, `mostSensitiveDir 1 a` reduces directly to the Euclidean
unit vector `‖a‖⁻¹ • a`. -/
theorem mostSensitiveDir_one {ι : Type*} [Fintype ι] [DecidableEq ι] (a : EuclideanSpace ℝ ι) :
    mostSensitiveDir (1 : Matrix ι ι ℝ) a = ‖a‖⁻¹ • a := by
  simpa [one_div] using mostSensitiveDir_smul_one (ι := ι) zero_lt_one a

/-- In the isotropic case `Σ = σ ^ 2 • 1` (`0 < σ`, `a ≠ 0`), normalizing `mostSensitiveDir` in
Euclidean norm recovers the unit normal `‖a‖⁻¹ • a` (`a / ‖a‖`). -/
theorem norm_inv_smul_mostSensitiveDir_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {σ : ℝ} (hσ : 0 < σ) {a : EuclideanSpace ℝ ι} (ha : a ≠ 0) :
    ‖mostSensitiveDir (σ ^ 2 • (1 : Matrix ι ι ℝ)) a‖⁻¹ •
        mostSensitiveDir (σ ^ 2 • (1 : Matrix ι ι ℝ)) a =
      ‖a‖⁻¹ • a := by
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  rw [mostSensitiveDir_smul_one hσ a, norm_smul, Real.norm_of_nonneg (div_nonneg hσ.le ha_pos.le),
    div_mul_cancel₀ _ ha_pos.ne', smul_smul]
  congr 1
  field_simp [hσ.ne', ha_pos.ne']

/-- **Corollary 1: Closed-form violation statistics (`cor:statistics`)**.
For `X ~ N(x₀, Σ)` (`localInputDist x₀ Sigma`) with `Sigma.PosDef` and an affine LP piece
`Z₀(x) = C₀ *ᵥ x.ofLp + d₀` with nonzero violation normal `a = violationHalfspaceNormal C₀ w`,
offset `b₀ = violationHalfspaceOffset w d₀ γ`, dual norm `s = mahalanobisStdDev Sigma a`,
standardized signed distance `α = mahalanobisSignedDist Sigma x₀ a b₀`, and inverse Mills ratio
`λ = invMillsRatio α`, conditioning on the half-space violation event `H = {x | b₀ ≤ ⟪a, x⟫}`
yields in closed form:
1. `𝔼[X | X ∈ H] = x₀ + (λ / s) • Σ a` (`eq:cond-mean`),
2. `Cov[X | X ∈ H] = Σ - (λ (λ - α) / s ^ 2) • (Σ a) (Σ a)ᵀ` (`eq:cond-cov`),
3. `𝔼[w ⬝ᵥ Z₀(X) - γ | X ∈ H] = s * (λ - α)` (`eq:severity`),
4. `∇ (localRateClosedForm Sigma a b₀) x₀ = (φ(α) / s) • a` (`eq:sensitivity`). -/
theorem closed_form_violation_statistics {m p : ℕ}
    (C₀ : Matrix (Fin m) (Fin p) ℝ) (d₀ w : Fin m → ℝ) (γ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin p)) {Sigma : Matrix (Fin p) (Fin p) ℝ} (hSigma : Sigma.PosDef)
    (ha : violationHalfspaceNormal C₀ w ≠ 0) :
    let a := violationHalfspaceNormal C₀ w
    let b₀ := violationHalfspaceOffset w d₀ γ
    let s := mahalanobisStdDev Sigma a
    let α := mahalanobisSignedDist Sigma x₀ a b₀
    let lam := invMillsRatio α
    let Q_half := (localInputDist x₀ Sigma)[|{x | b₀ ≤ ⟪a, x⟫}]
    ∫ x, x ∂Q_half = x₀ + (lam / s) • Sigma.toEuclideanLin a ∧
      TauCeti.covMatrix Q_half =
        Sigma - ((lam * (lam - α)) / s ^ 2) •
          Matrix.vecMulVec (Sigma *ᵥ a.ofLp) (Sigma *ᵥ a.ofLp) ∧
      ∫ x, (w ⬝ᵥ (C₀ *ᵥ x.ofLp + d₀) - γ) ∂Q_half = s * (lam - α) ∧
      HasGradientAt (localRateClosedForm Sigma a b₀)
        ((gaussianPDFReal 0 1 α / s) • a) x₀ :=
  ⟨integral_id_condHalfspace x₀ hSigma ha _,
    covMatrix_condHalfspace x₀ hSigma ha _,
    integral_linear_severity_condHalfspace C₀ d₀ w γ x₀ hSigma ha,
    hasGradientAt_localRateClosedForm x₀ Sigma _ _⟩

end SensitivityAndCertificate

end Papers.arxiv_2608_04474
