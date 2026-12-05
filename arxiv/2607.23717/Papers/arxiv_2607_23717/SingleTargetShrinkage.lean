module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pankaj Bhagwat, William E. Strawderman,
   Edward I. George, "Proper Bayes minimax multiple shrinkage estimation", arXiv:2607.23717,
   https://arxiv.org/abs/2607.23717. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Decision.BayesEstimator
public import PaperLib.Statistics.HighDimensional.MinimaxRisk
public import PaperLib.Statistics.Estimation.JamesStein.GaussianScore
public import PaperLib.Statistics.Estimation.JamesStein.SteinRisk
public import TauCeti.Analysis.Calculus.Gradient
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Probability.Kernel.Composition.WithDensity
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Single-Target Minimax Bayes Shrinkage Estimation and Stein's Unbiased Risk Estimate

This module formalizes the decision-theoretic Gaussian location setup, Brown's posterior mean
representation, proper Bayes optimality, Stein's unbiased risk difference estimate (SURE), and
the Baranchik radial shrinkage superharmonic and square-root superharmonic dominance criteria for
estimating the mean of an isotropic multivariate normal distribution `N_d(θ, I_d)` under squared
error loss, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2607_23717.squaredErrorLoss`, `Papers.arxiv_2607_23717.gaussianLocationKernel`,
  `Papers.arxiv_2607_23717.quadraticRisk`, `Papers.arxiv_2607_23717.mleEstimator`:
  squared error loss, Gaussian location Markov kernel, real quadratic risk, and maximum likelihood
  estimator `δ_mle(x) = x` with constant risk `d`.
- `Papers.arxiv_2607_23717.minimaxRisk_gaussianLocationKernel_eq`,
  `Papers.arxiv_2607_23717.IsMinimaxEstimator`,
  `Papers.arxiv_2607_23717.isMinimaxEstimator_iff_quadraticRisk_le`,
  `Papers.arxiv_2607_23717.isMinimaxEstimator_mleEstimator`:
  exact evaluation `minimaxRisk = d` via proper conjugate Gaussian priors and characterization of
  minimax deterministic estimators.
- `Papers.arxiv_2607_23717.priorMarginalDensity`, `Papers.arxiv_2607_23717.brownEstimator`,
  `Papers.arxiv_2607_23717.gaussianPosteriorKernel`,
  `Papers.arxiv_2607_23717.brownEstimator_priorMarginalDensity_eq`,
  `Papers.arxiv_2607_23717.isArgminEstimator_brownEstimator`,
  `Papers.arxiv_2607_23717.isBayesEstimator_brownEstimator`:
  prior marginal density, Brown's representation `x + ∇ m(x) / m(x)`, explicit posterior kernel,
  and proper Bayes optimality without moment assumptions on the prior.
- `Papers.arxiv_2607_23717.steinRiskDiffEstimate`,
  `Papers.arxiv_2607_23717.steinRiskDiffEstimate_eq_four_mul_laplacian_sqrt`,
  `Papers.arxiv_2607_23717.quadraticRisk_brownEstimator_sub_mleEstimator`,
  `Papers.arxiv_2607_23717.isMinimaxEstimator_brownEstimator_of_steinRiskDiffEstimate_nonpos`,
  `Papers.arxiv_2607_23717.isMinimaxEstimator_brownEstimator_of_bounded_score`:
  Stein's unbiased risk difference estimate, its square-root Laplacian form, exact risk identity,
  and radial-cutoff Fatou minimax dominance criterion requiring no integrability assumption on
  `Δ m / m`.

## Source correspondence

Corresponds to Sections 1 and 2 (setup, Bayes optimality, and Stein risk theory) of Pankaj Bhagwat,
William E. Strawderman, and Edward I. George, "Proper Bayes minimax multiple shrinkage estimation",
`arXiv:2607.23717`:
- Section 1, eq. : `squaredErrorLoss`, `gaussianLocationKernel`,
  `quadraticRisk`, `mleEstimator`, `minimaxRisk_gaussianLocationKernel_eq`, `IsMinimaxEstimator`.
- Section 2, eq. : `priorMarginalDensity`, `brownEstimator`,
  `brownEstimator_priorMarginalDensity_eq`, `gaussianPosteriorKernel`,
  `isArgminEstimator_brownEstimator`, `isBayesEstimator_brownEstimator`.
- Section 2, eqs. –: `steinRiskDiffEstimate`,
  `steinRiskDiffEstimate_eq_four_mul_laplacian_sqrt`,
  `quadraticRisk_brownEstimator_sub_mleEstimator`,
  `isMinimaxEstimator_brownEstimator_of_steinRiskDiffEstimate_nonpos`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology RealInnerProductSpace Gradient Laplacian MatrixOrder

namespace Papers.arxiv_2607_23717

/-! ### 1. Decision-Theoretic Setup, MLE Risk, and Minimax Risk -/

/-- Squared Euclidean estimation loss `‖y - θ‖²` valued in `ℝ≥0∞` on `EuclideanSpace ℝ (Fin d)`. -/
def squaredErrorLoss {d : ℕ} (θ y : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ENNReal.ofReal (‖y - θ‖ ^ 2)

/-- Definitional unfolding of `squaredErrorLoss`. -/
lemma squaredErrorLoss_def {d : ℕ} (θ y : EuclideanSpace ℝ (Fin d)) :
    squaredErrorLoss θ y = ENNReal.ofReal (‖y - θ‖ ^ 2) := rfl

/-- Evaluation of `squaredErrorLoss` at `(θ, y)`. -/
@[simp, grind =]
lemma squaredErrorLoss_apply {d : ℕ} (θ y : EuclideanSpace ℝ (Fin d)) :
    squaredErrorLoss θ y = ENNReal.ofReal (‖y - θ‖ ^ 2) := rfl

/-- `squaredErrorLoss` vanishes on the diagonal `y = θ`. -/
lemma squaredErrorLoss_self {d : ℕ} (θ : EuclideanSpace ℝ (Fin d)) :
    squaredErrorLoss θ θ = 0 := by simp [squaredErrorLoss]

/-- Joint measurability of `squaredErrorLoss`. -/
@[fun_prop]
lemma measurable_uncurry_squaredErrorLoss (d : ℕ) :
    Measurable (Function.uncurry (squaredErrorLoss (d := d))) := by
  unfold squaredErrorLoss Function.uncurry; fun_prop

/-- Measurability of `squaredErrorLoss θ` in the action argument. -/
@[fun_prop]
lemma measurable_squaredErrorLoss {d : ℕ} (θ : EuclideanSpace ℝ (Fin d)) :
    Measurable (squaredErrorLoss θ) := by
  unfold squaredErrorLoss; fun_prop

/-- The isotropic Gaussian location Markov kernel `θ ↦ N_d(θ, I_d)` on
`EuclideanSpace ℝ (Fin d)`. -/
def gaussianLocationKernel (d : ℕ) :
    Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) where
  toFun θ := multivariateGaussian θ (1 : Matrix (Fin d) (Fin d) ℝ)
  measurable' := measurable_multivariateGaussian.comp (measurable_id.prodMk measurable_const)

/-- Definitional evaluation of `gaussianLocationKernel`. -/
@[simp, grind =]
lemma gaussianLocationKernel_apply (d : ℕ) (θ : EuclideanSpace ℝ (Fin d)) :
    gaussianLocationKernel d θ = multivariateGaussian θ (1 : Matrix (Fin d) (Fin d) ℝ) := rfl

instance instIsMarkovKernelGaussianLocationKernel (d : ℕ) :
    IsMarkovKernel (gaussianLocationKernel d) :=
  ⟨fun θ ↦ by rw [gaussianLocationKernel_apply]; infer_instance⟩

/-- Real-valued quadratic risk `R(θ, δ) = E_θ[‖δ(X) - θ‖²]` of a point estimator `δ` under
`X ~ N_d(θ, I_d)`. -/
def quadraticRisk {d : ℕ} (θ : EuclideanSpace ℝ (Fin d))
    (δ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ x, ‖δ x - θ‖ ^ 2 ∂multivariateGaussian θ 1

/-- Definitional unfolding of `quadraticRisk`. -/
lemma quadraticRisk_def {d : ℕ} (θ : EuclideanSpace ℝ (Fin d))
    (δ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    quadraticRisk θ δ = ∫ x, ‖δ x - θ‖ ^ 2 ∂multivariateGaussian θ 1 := rfl

/-- Quadratic risk is always nonnegative. -/
lemma quadraticRisk_nonneg {d : ℕ} (θ : EuclideanSpace ℝ (Fin d))
    (δ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    0 ≤ quadraticRisk θ δ :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Bridge between the `ℝ≥0∞` Lebesgue integral of `squaredErrorLoss` and `quadraticRisk` when
`x ↦ ‖δ x - θ‖²` is integrable. -/
theorem lintegral_squaredErrorLoss_eq_ofReal_quadraticRisk {d : ℕ}
    (θ : EuclideanSpace ℝ (Fin d)) {δ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hint : Integrable (fun x ↦ ‖δ x - θ‖ ^ 2) (multivariateGaussian θ 1)) :
    ∫⁻ x, squaredErrorLoss θ (δ x) ∂multivariateGaussian θ 1 =
      ENNReal.ofReal (quadraticRisk θ δ) := by
  simp_rw [squaredErrorLoss_apply]
  rw [quadraticRisk_def,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _)]

/-- Bridge between `ProbabilityTheory.estimatorRisk` of a deterministic estimator and
`quadraticRisk` under integrability of `x ↦ ‖δ x - θ‖²`. -/
theorem estimatorRisk_deterministic_eq_ofReal_quadraticRisk {d : ℕ}
    (θ : EuclideanSpace ℝ (Fin d)) {δ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hδ : Measurable δ)
    (hint : Integrable (fun x ↦ ‖δ x - θ‖ ^ 2) (multivariateGaussian θ 1)) :
    estimatorRisk squaredErrorLoss (gaussianLocationKernel d) (Kernel.deterministic δ hδ) θ =
      ENNReal.ofReal (quadraticRisk θ δ) := by
  rw [estimatorRisk_def, Kernel.deterministic_comp_eq_map, Kernel.map_apply _ hδ,
    lintegral_map (measurable_squaredErrorLoss θ) hδ, gaussianLocationKernel_apply,
    lintegral_squaredErrorLoss_eq_ofReal_quadraticRisk θ hint]

/-- The maximum likelihood estimator `δ_mle(x) = x` for the Gaussian location model. -/
def mleEstimator (d : ℕ) : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := id

/-- Definitional unfolding of `mleEstimator`. -/
lemma mleEstimator_def (d : ℕ) :
    mleEstimator d = (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) := rfl

/-- Pointwise evaluation of `mleEstimator`. -/
@[simp, grind =]
lemma mleEstimator_apply (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    mleEstimator d x = x := rfl

/-- Measurability of `mleEstimator`. -/
@[fun_prop]
lemma measurable_mleEstimator (d : ℕ) : Measurable (mleEstimator d) := measurable_id

/-- Square-integrability of the centered observation `x - θ` under `N_d(θ, I_d)`. -/
lemma integrable_norm_sub_sq_multivariateGaussian_one {d : ℕ} (θ : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x ↦ ‖x - θ‖ ^ 2) (multivariateGaussian θ 1) := by
  have hm : MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ x - θ) 2 (multivariateGaussian θ 1) :=
    IsGaussian.memLp_two_id.sub (memLp_const θ)
  exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).1 hm

/-- The maximum likelihood estimator `δ_mle(x) = x` has constant quadratic risk `d`. -/
@[simp, grind =]
theorem quadraticRisk_mleEstimator (d : ℕ) (θ : EuclideanSpace ℝ (Fin d)) :
    quadraticRisk θ (mleEstimator d) = d := by
  simpa [quadraticRisk_def, mleEstimator_apply] using
    PaperLib.ProbabilityTheory.integral_norm_sub_sq_multivariateGaussian_one θ

/-- Decision-theoretic risk of `Kernel.id` (`mleEstimator`) equals `d` at every `θ`. -/
theorem estimatorRisk_mleEstimator (d : ℕ) (θ : EuclideanSpace ℝ (Fin d)) :
    estimatorRisk squaredErrorLoss (gaussianLocationKernel d) Kernel.id θ = d := by
  rw [estimatorRisk_id_right, gaussianLocationKernel_apply]
  exact (lintegral_squaredErrorLoss_eq_ofReal_quadraticRisk θ (δ := mleEstimator d)
    (integrable_norm_sub_sq_multivariateGaussian_one θ)).trans
    (by rw [quadraticRisk_mleEstimator, ENNReal.ofReal_natCast])

/-! ### 2. Brown's Posterior Mean Representation and Proper Bayes Optimality -/

/-- Marginal observation density `m_π(x) = ∫ φ_d(x - θ) dπ(θ)` of `X ~ N_d(θ, I_d)` under a prior
measure `π` on `EuclideanSpace ℝ (Fin d)`. -/
def priorMarginalDensity {d : ℕ} (prior : Measure (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ θ, multivariateGaussianPDFReal θ 1 x ∂prior

/-- Definitional unfolding of `priorMarginalDensity`. -/
lemma priorMarginalDensity_def {d : ℕ} (prior : Measure (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    priorMarginalDensity prior x = ∫ θ, multivariateGaussianPDFReal θ 1 x ∂prior := rfl

/-- Evaluation of `priorMarginalDensity` at `x`. -/
@[simp, grind =]
lemma priorMarginalDensity_apply {d : ℕ} (prior : Measure (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    priorMarginalDensity prior x = ∫ θ, multivariateGaussianPDFReal θ 1 x ∂prior := rfl

/-- Brown's posterior mean representation `δ(x) = x + ∇ m(x) / m(x)` associated with a positive
marginal density `m : EuclideanSpace ℝ (Fin d) → ℝ`. -/
def brownEstimator {d : ℕ} (m : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  x + (m x)⁻¹ • ∇ m x

/-- Definitional unfolding of `brownEstimator`. -/
lemma brownEstimator_def {d : ℕ} (m : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    brownEstimator m x = x + (m x)⁻¹ • ∇ m x := rfl

/-- Evaluation of `brownEstimator` at `x`. -/
@[simp, grind =]
lemma brownEstimator_apply {d : ℕ} (m : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    brownEstimator m x = x + (m x)⁻¹ • ∇ m x := rfl

/-- Borel measurability of `brownEstimator m` for any measurable `m`. -/
@[fun_prop]
theorem measurable_brownEstimator {d : ℕ} {m : EuclideanSpace ℝ (Fin d) → ℝ} (hm : Measurable m) :
    Measurable (brownEstimator m) := by
  unfold brownEstimator
  have hgrad : Measurable (∇ m) := TauCeti.measurable_gradient m
  fun_prop

private lemma multivariateGaussianPDFReal_smul_one_apply {d : ℕ} {c : ℝ} (hc : 0 < c)
    (m x : EuclideanSpace ℝ (Fin d)) :
    multivariateGaussianPDFReal m (c • (1 : Matrix (Fin d) (Fin d) ℝ)) x =
      (2 * Real.pi) ^ (-(d : ℝ) / 2) * c ^ (-(d : ℝ) / 2) *
        Real.exp (-c⁻¹ * ‖x - m‖ ^ 2 / 2) := by
  have hdet : (c • (1 : Matrix (Fin d) (Fin d) ℝ)).det = c ^ d := by
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
  have hinv : (c • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ = c⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    ext i j
    have hunit : IsUnit (c • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
      rw [Matrix.isUnit_iff_isUnit_det, hdet]; exact (pow_pos hc d).ne'.isUnit
    have hmul : (c • (1 : Matrix (Fin d) (Fin d) ℝ)) * (c⁻¹ • 1) = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hc.ne',
        one_smul]
    exact congrFun (congrFun (Matrix.inv_eq_right_inv hmul) i) j
  have hlin : (c⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin (x - m) = c⁻¹ • (x - m) := by
    rw [Matrix.toEuclideanLin, map_smul, Matrix.toLpLin_one, LinearMap.smul_apply,
      LinearMap.id_apply]
  rw [multivariateGaussianPDFReal_def]
  dsimp only
  rw [Fintype.card_fin, hdet, ← Real.rpow_natCast c d, ← Real.rpow_mul hc.le, hinv, hlin,
    inner_smul_right, real_inner_self_eq_norm_sq]
  have h1 : (d : ℝ) * (-1 / 2) = -(d : ℝ) / 2 := by ring
  have h2 : -(c⁻¹ * ‖x - m‖ ^ 2) / 2 = -c⁻¹ * ‖x - m‖ ^ 2 / 2 := by ring
  rw [h1, h2]

private lemma multivariateGaussianPDFReal_one_eq {d : ℕ} (θ x : EuclideanSpace ℝ (Fin d)) :
    multivariateGaussianPDFReal θ (1 : Matrix (Fin d) (Fin d) ℝ) x =
      (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖x - θ‖ ^ 2 / 2) := by
  simpa using multivariateGaussianPDFReal_smul_one_apply zero_lt_one θ x

private lemma multivariateGaussianPDFReal_one_le {d : ℕ} (θ x : EuclideanSpace ℝ (Fin d)) :
    multivariateGaussianPDFReal θ (1 : Matrix (Fin d) (Fin d) ℝ) x ≤
      (2 * Real.pi) ^ (-(d : ℝ) / 2) := by
  rw [multivariateGaussianPDFReal_one_eq]
  have hpos : 0 ≤ (2 * Real.pi) ^ (-(d : ℝ) / 2) :=
    Real.rpow_nonneg (mul_pos zero_lt_two Real.pi_pos).le _
  exact mul_le_of_le_one_right hpos (Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg ‖x - θ‖]))

private lemma norm_sub_mul_multivariateGaussianPDFReal_one_le {d : ℕ}
    (θ x : EuclideanSpace ℝ (Fin d)) :
    ‖θ - x‖ * multivariateGaussianPDFReal θ (1 : Matrix (Fin d) (Fin d) ℝ) x ≤
      (2 * Real.pi) ^ (-(d : ℝ) / 2) := by
  rw [multivariateGaussianPDFReal_one_eq, norm_sub_rev θ x, ← mul_assoc,
    mul_comm ‖x - θ‖ ((2 * Real.pi) ^ (-(d : ℝ) / 2)), mul_assoc]
  refine mul_le_of_le_one_right (Real.rpow_nonneg (mul_pos zero_lt_two Real.pi_pos).le _) ?_
  have hlin : ‖x - θ‖ ≤ Real.exp (‖x - θ‖ ^ 2 / 2) :=
    (by nlinarith [sq_nonneg (‖x - θ‖ - 1)] : ‖x - θ‖ ≤ ‖x - θ‖ ^ 2 / 2 + 1).trans
      (Real.add_one_le_exp _)
  have hmul := mul_le_mul_of_nonneg_right hlin (Real.exp_nonneg (-‖x - θ‖ ^ 2 / 2))
  rwa [← Real.exp_add, show ‖x - θ‖ ^ 2 / 2 + -‖x - θ‖ ^ 2 / 2 = 0 by ring, Real.exp_zero] at hmul

private lemma norm_sub_sq_mul_multivariateGaussianPDFReal_one_le {d : ℕ}
    (θ x : EuclideanSpace ℝ (Fin d)) :
    ‖θ - x‖ ^ 2 * multivariateGaussianPDFReal θ (1 : Matrix (Fin d) (Fin d) ℝ) x ≤
      2 * (2 * Real.pi) ^ (-(d : ℝ) / 2) := by
  rw [multivariateGaussianPDFReal_one_eq, norm_sub_rev θ x]
  have h1 : ‖x - θ‖ ^ 2 / 2 ≤ Real.exp (‖x - θ‖ ^ 2 / 2) := by
    linarith [Real.add_one_le_exp (‖x - θ‖ ^ 2 / 2)]
  have h2 : ‖x - θ‖ ^ 2 * Real.exp (-‖x - θ‖ ^ 2 / 2) ≤ 2 := by
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg (-‖x - θ‖ ^ 2 / 2))
    rw [← Real.exp_add, show ‖x - θ‖ ^ 2 / 2 + -‖x - θ‖ ^ 2 / 2 = 0 by ring, Real.exp_zero]
      at hmul
    linarith
  have hpos : 0 ≤ (2 * Real.pi) ^ (-(d : ℝ) / 2) :=
    Real.rpow_nonneg (mul_pos zero_lt_two Real.pi_pos).le _
  calc ‖x - θ‖ ^ 2 * ((2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖x - θ‖ ^ 2 / 2))
      = (2 * Real.pi) ^ (-(d : ℝ) / 2) * (‖x - θ‖ ^ 2 * Real.exp (-‖x - θ‖ ^ 2 / 2)) := by ring
    _ ≤ (2 * Real.pi) ^ (-(d : ℝ) / 2) * 2 := mul_le_mul_of_nonneg_left h2 hpos
    _ = 2 * (2 * Real.pi) ^ (-(d : ℝ) / 2) := by ring

private lemma integrable_multivariateGaussianPDFReal_prior {d : ℕ}
    (prior : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure prior]
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun θ ↦ multivariateGaussianPDFReal θ 1 x) prior := by
  refine Integrable.of_bound ?_ ((2 * Real.pi) ^ (-(d : ℝ) / 2)) (ae_of_all _ fun θ ↦ ?_)
  · refine Continuous.aestronglyMeasurable ?_
    simp_rw [multivariateGaussianPDFReal_one_eq]; fun_prop
  · rw [Real.norm_of_nonneg (multivariateGaussianPDFReal_nonneg θ 1 x)]
    exact multivariateGaussianPDFReal_one_le θ x

/-- Under any nonzero finite prior `prior`, `priorMarginalDensity prior x` is strictly positive
for all `x ∈ ℝ^d`. -/
theorem priorMarginalDensity_pos {d : ℕ} (prior : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure prior] [NeZero prior] (x : EuclideanSpace ℝ (Fin d)) :
    0 < priorMarginalDensity prior x := by
  rw [priorMarginalDensity_def, integral_pos_iff_support_of_nonneg
    (fun θ ↦ multivariateGaussianPDFReal_nonneg θ 1 x)
    (integrable_multivariateGaussianPDFReal_prior prior x)]
  have hsupp : Function.support (fun θ ↦ multivariateGaussianPDFReal θ 1 x) = univ := by
    ext θ; simp [(multivariateGaussianPDFReal_pos Matrix.PosDef.one.det_pos θ x).ne']
  rw [hsupp]
  exact Measure.measure_univ_pos.2 (NeZero.ne prior)

/-- Measurability of `priorMarginalDensity prior` for any finite prior `prior`. -/
@[fun_prop]
theorem measurable_priorMarginalDensity {d : ℕ} (prior : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure prior] : Measurable (priorMarginalDensity prior) := by
  unfold priorMarginalDensity
  refine (Continuous.stronglyMeasurable ?_).integral_prod_left.measurable
  unfold Function.uncurry; simp_rw [multivariateGaussianPDFReal_one_eq]; fun_prop

/-- The marginal distribution `(gaussianLocationKernel d) ∘ₘ prior` has Lebesgue density
`priorMarginalDensity prior`. -/
theorem gaussianLocationKernel_comp_eq_withDensity {d : ℕ}
    (prior : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure prior] :
    (gaussianLocationKernel d) ∘ₘ prior =
      volume.withDensity (fun x ↦ ENNReal.ofReal (priorMarginalDensity prior x)) := by
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _), withDensity_apply _ hs]
  simp_rw [gaussianLocationKernel_apply,
    multivariateGaussian_eq_withDensity Matrix.PosDef.one _, withDensity_apply _ hs]
  have hm : Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      s.indicator (multivariateGaussianPDF p.1 1) p.2 := by
    have hpdf : Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        multivariateGaussianPDF p.1 1 p.2 := by
      simp_rw [multivariateGaussianPDF_def]
      refine Measurable.ennreal_ofReal ?_
      simp_rw [multivariateGaussianPDFReal_one_eq]; fun_prop
    exact Measurable.ite (measurable_snd hs) hpdf measurable_const
  calc ∫⁻ θ, ∫⁻ x in s, multivariateGaussianPDF θ 1 x ∂volume ∂prior
      = ∫⁻ θ, ∫⁻ x, s.indicator (multivariateGaussianPDF θ 1) x ∂volume ∂prior := by
        simp_rw [lintegral_indicator hs]
    _ = ∫⁻ x, ∫⁻ θ, s.indicator (multivariateGaussianPDF θ 1) x ∂prior ∂volume :=
        lintegral_lintegral_swap hm.aemeasurable
    _ = ∫⁻ x in s, ENNReal.ofReal (priorMarginalDensity prior x) ∂volume := by
        rw [← lintegral_indicator hs]
        refine lintegral_congr fun x ↦ ?_
        by_cases hx : x ∈ s
        · simp only [indicator_of_mem hx, priorMarginalDensity_def, multivariateGaussianPDF_def]
          exact (ofReal_integral_eq_lintegral_ofReal
            (integrable_multivariateGaussianPDFReal_prior prior x)
            (ae_of_all _ fun θ ↦ multivariateGaussianPDFReal_nonneg θ 1 x)).symm
        · simp [hx]

private lemma hasGradientAt_multivariateGaussianPDFReal_one {d : ℕ}
    (θ x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fun y ↦ multivariateGaussianPDFReal θ 1 y)
      (multivariateGaussianPDFReal θ 1 x • (θ - x)) x := by
  have hfun : (fun y ↦ multivariateGaussianPDFReal θ 1 y) =
      ((fun u : ℝ ↦ (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-u / 2)) ∘
        fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y - θ‖ ^ 2) := by
    ext y; simp [multivariateGaussianPDFReal_one_eq]
  rw [hfun]
  have hd : HasDerivAt (fun u : ℝ ↦ (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-u / 2))
      ((2 * Real.pi) ^ (-(d : ℝ) / 2) * (Real.exp (-‖x - θ‖ ^ 2 / 2) * (-1 / 2)))
      (‖x - θ‖ ^ 2) := by
    have h1 : HasDerivAt (fun u : ℝ ↦ -u / 2) (-1 / 2) (‖x - θ‖ ^ 2) := by
      simpa [neg_div] using (hasDerivAt_id (‖x - θ‖ ^ 2)).neg.div_const 2
    exact h1.exp.const_mul ((2 * Real.pi) ^ (-(d : ℝ) / 2))
  have hcomp := HasDerivAt.comp_hasGradientAt (g := fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y - θ‖ ^ 2)
    hd (hasGradientAt_norm_sq_sub θ x)
  have hgrad_eq : ((2 * Real.pi) ^ (-(d : ℝ) / 2) * (Real.exp (-‖x - θ‖ ^ 2 / 2) * (-1 / 2))) •
      (2 : ℝ) • (x - θ) = multivariateGaussianPDFReal θ 1 x • (θ - x) := by
    rw [multivariateGaussianPDFReal_one_eq, smul_smul, ← neg_sub θ x, smul_neg, ← neg_smul]
    congr 1; ring
  rwa [hgrad_eq] at hcomp

private lemma integrable_pdf_smul_sub_prior {d : ℕ}
    (prior : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure prior]
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun θ ↦ multivariateGaussianPDFReal θ 1 x • (θ - x)) prior := by
  refine Integrable.of_bound ?_ ((2 * Real.pi) ^ (-(d : ℝ) / 2)) (ae_of_all _ fun θ ↦ ?_)
  · refine Continuous.aestronglyMeasurable ?_
    simp_rw [multivariateGaussianPDFReal_one_eq]; fun_prop
  · rw [norm_smul, Real.norm_of_nonneg (multivariateGaussianPDFReal_nonneg θ 1 x), mul_comm]
    exact norm_sub_mul_multivariateGaussianPDFReal_one_le θ x

private lemma integrable_pdf_smul_id_prior {d : ℕ}
    (prior : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure prior]
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun θ ↦ multivariateGaussianPDFReal θ 1 x • θ) prior :=
  ((integrable_pdf_smul_sub_prior prior x).add
    ((integrable_multivariateGaussianPDFReal_prior prior x).smul_const x)).congr
    (ae_of_all _ fun _ ↦ by simp [smul_sub])

/-- Differentiability under the integral sign for the marginal Gaussian density: for any finite
prior `prior`, `priorMarginalDensity prior` has gradient `∫ θ, φ_d(x - θ) • (θ - x) ∂prior` at
every `x` with zero moment assumptions on `prior`. -/
theorem hasGradientAt_priorMarginalDensity {d : ℕ}
    (prior : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure prior]
    (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (priorMarginalDensity prior)
      (∫ θ, multivariateGaussianPDFReal θ 1 x • (θ - x) ∂prior) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let F' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :=
    fun y θ ↦ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
      (multivariateGaussianPDFReal θ 1 y • (θ - y))
  have hfderiv : HasFDerivAt (priorMarginalDensity prior) (∫ θ, F' x θ ∂prior) x := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (s := Metric.ball x 1)
      (Metric.ball_mem_nhds x zero_lt_one)
      (Eventually.of_forall fun y ↦ (integrable_multivariateGaussianPDFReal_prior prior y).1)
      (integrable_multivariateGaussianPDFReal_prior prior x) ?_
      (ae_of_all _ fun θ y _ ↦ ?_) (integrable_const ((2 * Real.pi) ^ (-(d : ℝ) / 2)))
      (ae_of_all _ fun θ y _ ↦
        hasGradientAt_iff_hasFDerivAt.1 (hasGradientAt_multivariateGaussianPDFReal_one θ y))
    · refine Continuous.aestronglyMeasurable ?_
      dsimp [F']; simp_rw [multivariateGaussianPDFReal_one_eq]; fun_prop
    · dsimp [F']
      rw [LinearIsometryEquiv.norm_map, norm_smul,
        Real.norm_of_nonneg (multivariateGaussianPDFReal_nonneg θ 1 y), mul_comm]
      exact norm_sub_mul_multivariateGaussianPDFReal_one_le θ y
  have hcomm :
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).toContinuousLinearMap
        (∫ θ, multivariateGaussianPDFReal θ 1 x • (θ - x) ∂prior) =
      ∫ θ, F' x θ ∂prior :=
    ((InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ (Fin d))).toContinuousLinearMap.integral_comp_comm
      (integrable_pdf_smul_sub_prior prior x)).symm
  exact hcomm ▸ hfderiv

/-- Gradient formula for `priorMarginalDensity prior` at every `x`. -/
theorem gradient_priorMarginalDensity {d : ℕ}
    (prior : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure prior]
    (x : EuclideanSpace ℝ (Fin d)) :
    ∇ (priorMarginalDensity prior) x =
      ∫ θ, multivariateGaussianPDFReal θ 1 x • (θ - x) ∂prior :=
  (hasGradientAt_priorMarginalDensity prior x).gradient

/-- **Brown's posterior mean identity**: for any nonzero finite prior `prior` (and in particular
any proper probability prior) and every `x ∈ ℝ^d`, `brownEstimator (priorMarginalDensity prior) x`
equals `(m_prior(x))⁻¹ • ∫ θ, φ_d(x - θ) • θ ∂prior`. -/
theorem brownEstimator_priorMarginalDensity_eq {d : ℕ}
    (prior : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure prior] [NeZero prior]
    (x : EuclideanSpace ℝ (Fin d)) :
    brownEstimator (priorMarginalDensity prior) x =
      (priorMarginalDensity prior x)⁻¹ • ∫ θ, multivariateGaussianPDFReal θ 1 x • θ ∂prior := by
  have hm_ne : priorMarginalDensity prior x ≠ 0 := (priorMarginalDensity_pos prior x).ne'
  rw [brownEstimator_def, gradient_priorMarginalDensity]
  have hsplit : ∫ θ, multivariateGaussianPDFReal θ 1 x • (θ - x) ∂prior =
      (∫ θ, multivariateGaussianPDFReal θ 1 x • θ ∂prior) -
        priorMarginalDensity prior x • x := by
    have hsub := integral_sub (integrable_pdf_smul_id_prior prior x)
      ((integrable_multivariateGaussianPDFReal_prior prior x).smul_const x)
    simp_rw [← smul_sub] at hsub
    rw [hsub, integral_smul_const, priorMarginalDensity_def]
  rw [hsplit, smul_sub, smul_smul, inv_mul_cancel₀ hm_ne, one_smul]; abel

/-- Explicit posterior Markov kernel `θ | X = x` on `EuclideanSpace ℝ (Fin d)` associated with a
finite prior `prior`, defined by the normalized density
`θ ↦ ENNReal.ofReal (φ_d(x - θ) / m_prior(x))` with respect to `prior`. -/
def gaussianPosteriorKernel {d : ℕ} (prior : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure prior] :
    Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) :=
  Kernel.withDensity (Kernel.const _ prior) fun x θ ↦
    ENNReal.ofReal (multivariateGaussianPDFReal θ 1 x / priorMarginalDensity prior x)

private lemma measurable_uncurry_posterior_density {d : ℕ}
    (prior : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure prior] :
    Measurable (Function.uncurry fun (x θ : EuclideanSpace ℝ (Fin d)) ↦
      ENNReal.ofReal (multivariateGaussianPDFReal θ 1 x / priorMarginalDensity prior x)) := by
  refine Measurable.ennreal_ofReal ?_
  have h1 : Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      multivariateGaussianPDFReal p.2 1 p.1 := by
    simp_rw [multivariateGaussianPDFReal_one_eq]; fun_prop
  exact h1.div ((measurable_priorMarginalDensity prior).comp measurable_fst)

/-- Evaluation of `gaussianPosteriorKernel prior` at `x` as a `withDensity` measure over
`prior`. -/
theorem gaussianPosteriorKernel_apply {d : ℕ} (prior : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure prior] (x : EuclideanSpace ℝ (Fin d)) :
    gaussianPosteriorKernel prior x =
      prior.withDensity (fun θ ↦
        ENNReal.ofReal (multivariateGaussianPDFReal θ 1 x / priorMarginalDensity prior x)) := by
  rw [gaussianPosteriorKernel,
    Kernel.withDensity_apply _ (measurable_uncurry_posterior_density prior), Kernel.const_apply]

instance instIsMarkovKernelGaussianPosteriorKernel {d : ℕ}
    (prior : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure prior] [NeZero prior] :
    IsMarkovKernel (gaussianPosteriorKernel prior) := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  rw [gaussianPosteriorKernel_apply, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hm_pos : 0 < priorMarginalDensity prior x := priorMarginalDensity_pos prior x
  have hint : Integrable (fun θ ↦ multivariateGaussianPDFReal θ 1 x / priorMarginalDensity prior x)
      prior := (integrable_multivariateGaussianPDFReal_prior prior x).div_const _
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun θ ↦ div_nonneg (multivariateGaussianPDFReal_nonneg θ 1 x) hm_pos.le),
    integral_div, ← priorMarginalDensity_def, div_self hm_pos.ne', ENNReal.ofReal_one]

/-- `gaussianPosteriorKernel prior` agrees `(gaussianLocationKernel d ∘ₘ prior)`-almost
everywhere with the abstract disintegration posterior `(gaussianLocationKernel d)†prior`. -/
theorem gaussianPosteriorKernel_ae_eq_posterior {d : ℕ}
    (prior : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure prior] [NeZero prior] :
    gaussianPosteriorKernel prior =ᵐ[(gaussianLocationKernel d) ∘ₘ prior]
      (gaussianLocationKernel d)†prior := by
  refine ae_eq_posterior_of_compProd_eq (Measure.ext_of_lintegral _ fun f hf ↦ ?_)
  rw [Measure.lintegral_compProd hf, MeasureTheory.lintegral_map hf measurable_swap,
    show ∫⁻ x, f (Prod.swap x) ∂(prior ⊗ₘ gaussianLocationKernel d) =
        ∫⁻ x, ∫⁻ y, f (y, x) ∂gaussianLocationKernel d x ∂prior from
      Measure.lintegral_compProd (hf.comp measurable_swap),
    gaussianLocationKernel_comp_eq_withDensity,
    lintegral_withDensity_eq_lintegral_mul _
      (measurable_priorMarginalDensity prior).ennreal_ofReal
      hf.lintegral_kernel_prod_right']
  have hlhs : ∀ x, ENNReal.ofReal (priorMarginalDensity prior x) *
        ∫⁻ θ, f (x, θ) ∂gaussianPosteriorKernel prior x =
      ∫⁻ θ, multivariateGaussianPDF θ 1 x * f (x, θ) ∂prior := fun x ↦ by
    have hm_pos : 0 < priorMarginalDensity prior x := priorMarginalDensity_pos prior x
    have hm_meas : Measurable fun θ ↦
        ENNReal.ofReal (multivariateGaussianPDFReal θ 1 x / priorMarginalDensity prior x) :=
      (measurable_uncurry_posterior_density prior).of_uncurry_left
    have hfx : Measurable (fun θ ↦ f (x, θ)) := hf.comp (measurable_const.prodMk measurable_id)
    rw [gaussianPosteriorKernel_apply,
      lintegral_withDensity_eq_lintegral_mul _ hm_meas hfx,
      ← lintegral_const_mul _ (hm_meas.mul hfx)]
    refine lintegral_congr fun θ ↦ ?_
    simp only [Pi.mul_apply, ← mul_assoc, multivariateGaussianPDF_def]
    rw [← ENNReal.ofReal_mul hm_pos.le, mul_div_cancel₀ _ hm_pos.ne']
  have hrhs : ∀ θ, ∫⁻ x, f (x, θ) ∂gaussianLocationKernel d θ =
      ∫⁻ x, multivariateGaussianPDF θ 1 x * f (x, θ) ∂volume := fun θ ↦ by
    have hfθ : Measurable (fun x ↦ f (x, θ)) := hf.comp (measurable_id.prodMk measurable_const)
    rw [gaussianLocationKernel_apply, multivariateGaussian_eq_withDensity Matrix.PosDef.one,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_multivariateGaussianPDF θ 1) hfθ]
    rfl
  calc ∫⁻ x, ENNReal.ofReal (priorMarginalDensity prior x) *
          ∫⁻ θ, f (x, θ) ∂gaussianPosteriorKernel prior x ∂volume
      = ∫⁻ x, ∫⁻ θ, multivariateGaussianPDF θ 1 x * f (x, θ) ∂prior ∂volume :=
        lintegral_congr hlhs
    _ = ∫⁻ θ, ∫⁻ x, multivariateGaussianPDF θ 1 x * f (x, θ) ∂volume ∂prior := by
        symm
        refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
        have hpdf : Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            multivariateGaussianPDF p.1 1 p.2 := by
          simp_rw [multivariateGaussianPDF_def]
          refine Measurable.ennreal_ofReal ?_
          simp_rw [multivariateGaussianPDFReal_one_eq]; fun_prop
        exact hpdf.mul (hf.comp measurable_swap)
    _ = ∫⁻ θ, ∫⁻ x, f (x, θ) ∂gaussianLocationKernel d θ ∂prior :=
        lintegral_congr fun θ ↦ (hrhs θ).symm

/-- At every observation `x`, `brownEstimator (priorMarginalDensity prior) x` equals the Bochner
posterior mean `∫ θ, θ ∂gaussianPosteriorKernel prior x`. -/
theorem brownEstimator_eq_integral_gaussianPosteriorKernel {d : ℕ}
    (prior : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure prior] [NeZero prior]
    (x : EuclideanSpace ℝ (Fin d)) :
    brownEstimator (priorMarginalDensity prior) x =
      ∫ θ, θ ∂gaussianPosteriorKernel prior x := by
  have hm_pos : 0 < priorMarginalDensity prior x := priorMarginalDensity_pos prior x
  have hρ_meas : AEMeasurable
      (fun θ ↦ multivariateGaussianPDFReal θ 1 x / priorMarginalDensity prior x) prior :=
    ((integrable_multivariateGaussianPDFReal_prior prior x).div_const _).1.aemeasurable
  have hρ_nn : 0 ≤ᵐ[prior]
      fun θ ↦ multivariateGaussianPDFReal θ 1 x / priorMarginalDensity prior x :=
    ae_of_all _ fun θ ↦ div_nonneg (multivariateGaussianPDFReal_nonneg θ 1 x) hm_pos.le
  rw [gaussianPosteriorKernel_apply,
    TauCeti.Probability.integral_withDensity_ofReal hρ_meas hρ_nn,
    brownEstimator_priorMarginalDensity_eq]
  simp_rw [div_eq_inv_mul, mul_smul]; rw [integral_smul]

private lemma memLp_two_id_gaussianPosteriorKernel {d : ℕ}
    (prior : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure prior] [NeZero prior]
    (x : EuclideanSpace ℝ (Fin d)) :
    MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2
      (gaussianPosteriorKernel prior x) := by
  have hm_pos : 0 < priorMarginalDensity prior x := priorMarginalDensity_pos prior x
  have hsub : MemLp (fun θ : EuclideanSpace ℝ (Fin d) ↦ θ - x) 2
      (gaussianPosteriorKernel prior x) := by
    have hm_sub : AEStronglyMeasurable (fun θ : EuclideanSpace ℝ (Fin d) ↦ θ - x)
        (gaussianPosteriorKernel prior x) :=
      (continuous_id.sub continuous_const).aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq_norm hm_sub,
      gaussianPosteriorKernel_apply, TauCeti.Probability.integrable_withDensity_ofReal_iff
        (((integrable_multivariateGaussianPDFReal_prior prior x).div_const _).1.aemeasurable)
        (ae_of_all _ fun θ ↦ div_nonneg (multivariateGaussianPDFReal_nonneg θ 1 x) hm_pos.le)]
    refine Integrable.of_bound ?_
      (2 * (2 * Real.pi) ^ (-(d : ℝ) / 2) / priorMarginalDensity prior x) (ae_of_all _ fun θ ↦ ?_)
    · refine Continuous.aestronglyMeasurable ?_
      simp_rw [multivariateGaussianPDFReal_one_eq]; fun_prop
    · simp only [smul_eq_mul]
      rw [Real.norm_of_nonneg (mul_nonneg
        (div_nonneg (multivariateGaussianPDFReal_nonneg θ 1 x) hm_pos.le) (sq_nonneg _)),
        div_mul_eq_mul_div, mul_comm _ (‖θ - x‖ ^ 2)]
      exact div_le_div_of_nonneg_right
        (norm_sub_sq_mul_multivariateGaussianPDFReal_one_le θ x) hm_pos.le
  have hadd : MemLp (fun θ : EuclideanSpace ℝ (Fin d) ↦ (θ - x) + x) 2
      (gaussianPosteriorKernel prior x) := hsub.add (memLp_const x)
  exact hadd.congr_norm aestronglyMeasurable_id (ae_of_all _ fun θ ↦ by simp)

private lemma posterior_squaredErrorLoss_eq_mean_add_trace {d : ℕ}
    (prior : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure prior] [NeZero prior]
    (x z : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ θ, squaredErrorLoss θ z ∂gaussianPosteriorKernel prior x =
      ENNReal.ofReal (‖brownEstimator (priorMarginalDensity prior) x - z‖ ^ 2 +
        Matrix.trace (covMatrix (gaussianPosteriorKernel prior x))) := by
  let post := gaussianPosteriorKernel prior x
  have hm2 : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 post :=
    memLp_two_id_gaussianPosteriorKernel prior x
  have hmz : MemLp (fun θ : EuclideanSpace ℝ (Fin d) ↦ θ - z) 2 post := hm2.sub (memLp_const z)
  have hint : Integrable (fun θ : EuclideanSpace ℝ (Fin d) ↦ ‖θ - z‖ ^ 2) post :=
    (memLp_two_iff_integrable_sq_norm hmz.aestronglyMeasurable).1 hmz
  have hsymm : (fun θ ↦ squaredErrorLoss θ z) = fun θ ↦ ENNReal.ofReal (‖θ - z‖ ^ 2) := by
    ext θ; simp [squaredErrorLoss, norm_sub_rev]
  rw [hsymm, ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _),
    TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix post hm2 z,
    ← brownEstimator_eq_integral_gaussianPosteriorKernel prior x]

/-- **Posterior expected loss minimization**: for any nonzero finite prior `prior` (including any
proper probability prior), `brownEstimator (priorMarginalDensity prior)` is an `IsArgminEstimator`
for `squaredErrorLoss` and `gaussianLocationKernel d` without any moment assumptions on `prior`.
-/
theorem isArgminEstimator_brownEstimator {d : ℕ}
    (prior : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure prior] [NeZero prior] :
    IsArgminEstimator squaredErrorLoss (gaussianLocationKernel d) prior
      (brownEstimator (priorMarginalDensity prior)) := by
  refine ⟨measurable_brownEstimator (measurable_priorMarginalDensity prior), ?_⟩
  filter_upwards [gaussianPosteriorKernel_ae_eq_posterior prior] with x hx
  simp_rw [← hx, posterior_squaredErrorLoss_eq_mean_add_trace prior x]
  refine le_antisymm (le_iInf fun y ↦ ?_) (iInf_le _ _)
  rw [sub_self, norm_zero, zero_pow two_ne_zero, zero_add]
  exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (sq_nonneg _))

/-- **Proper Bayes optimality of Brown's estimator**: for any proper probability prior `prior` on
`EuclideanSpace ℝ (Fin d)`, the deterministic Markov kernel induced by
`brownEstimator (priorMarginalDensity prior)` achieves the Bayes risk `bayesRisk` under squared
error loss. -/
theorem isBayesEstimator_brownEstimator {d : ℕ}
    (prior : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure prior] :
    IsBayesEstimator squaredErrorLoss (gaussianLocationKernel d)
      (Kernel.deterministic (brownEstimator (priorMarginalDensity prior))
        (measurable_brownEstimator (measurable_priorMarginalDensity prior))) prior :=
  (isArgminEstimator_brownEstimator prior).isBayesEstimator (measurable_uncurry_squaredErrorLoss d)

/-! ### 3. Conjugate Gaussian Bayes Risk and Minimax Risk = `d` -/

private lemma conjugate_pdf_mul_eq {d : ℕ} {τ : ℝ} (hτ : 0 < τ)
    (x θ : EuclideanSpace ℝ (Fin d)) :
    multivariateGaussianPDFReal 0 (τ • (1 : Matrix (Fin d) (Fin d) ℝ)) θ *
        multivariateGaussianPDFReal θ (1 : Matrix (Fin d) (Fin d) ℝ) x =
      multivariateGaussianPDFReal 0 ((τ + 1) • (1 : Matrix (Fin d) (Fin d) ℝ)) x *
        multivariateGaussianPDFReal ((τ / (τ + 1)) • x)
          ((τ / (τ + 1)) • (1 : Matrix (Fin d) (Fin d) ℝ)) θ := by
  have hτ1 : 0 < τ + 1 := by linarith
  have hσ : 0 < τ / (τ + 1) := div_pos hτ hτ1
  rw [multivariateGaussianPDFReal_smul_one_apply hτ, multivariateGaussianPDFReal_one_eq,
    multivariateGaussianPDFReal_smul_one_apply hτ1, multivariateGaussianPDFReal_smul_one_apply hσ]
  simp only [sub_zero]
  have hpow : τ ^ (-(d : ℝ) / 2) =
      (τ + 1) ^ (-(d : ℝ) / 2) * (τ / (τ + 1)) ^ (-(d : ℝ) / 2) := by
    rw [← Real.mul_rpow hτ1.le hσ.le, mul_div_cancel₀ _ hτ1.ne']
  have hquad : -τ⁻¹ * ‖θ‖ ^ 2 / 2 + -‖x - θ‖ ^ 2 / 2 =
      -(τ + 1)⁻¹ * ‖x‖ ^ 2 / 2 +
        -(τ / (τ + 1))⁻¹ * ‖θ - (τ / (τ + 1)) • x‖ ^ 2 / 2 := by
    rw [norm_sub_sq_real x θ, norm_sub_sq_real θ ((τ / (τ + 1)) • x),
      inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hσ, mul_pow,
      real_inner_comm x θ]
    field_simp [hτ.ne', hτ1.ne']; ring
  calc (2 * Real.pi) ^ (-(d : ℝ) / 2) * τ ^ (-(d : ℝ) / 2) * Real.exp (-τ⁻¹ * ‖θ‖ ^ 2 / 2) *
        ((2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖x - θ‖ ^ 2 / 2))
      = (2 * Real.pi) ^ (-(d : ℝ) / 2) * (2 * Real.pi) ^ (-(d : ℝ) / 2) *
          τ ^ (-(d : ℝ) / 2) * Real.exp (-τ⁻¹ * ‖θ‖ ^ 2 / 2 + -‖x - θ‖ ^ 2 / 2) := by
        rw [Real.exp_add]; ring
    _ = _ := by rw [hpow, hquad, Real.exp_add]; ring

private lemma integral_multivariateGaussianPDFReal_posDef {d : ℕ}
    (m : EuclideanSpace ℝ (Fin d)) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    ∫ x, multivariateGaussianPDFReal m S x ∂volume = 1 := by
  have hprob : (multivariateGaussian m S).real univ = 1 := probReal_univ
  have hdens := multivariateGaussian_eq_withDensity hS m
  have hmeas : AEMeasurable (multivariateGaussianPDFReal m S) volume :=
    (measurable_multivariateGaussianPDFReal m S).aemeasurable
  have hnn : 0 ≤ᵐ[volume] multivariateGaussianPDFReal m S :=
    ae_of_all _ fun x ↦ multivariateGaussianPDFReal_nonneg m S x
  have hint : Integrable (multivariateGaussianPDFReal m S) volume :=
    TauCeti.Probability.integrable_of_eq_withDensity
      (by simpa [multivariateGaussianPDF_def] using hdens) hmeas hnn
  have heq : (multivariateGaussian m S).real univ =
      ∫ x, multivariateGaussianPDFReal m S x ∂volume := by
    rw [hdens, measureReal_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      multivariateGaussianPDF_def, ← ofReal_integral_eq_lintegral_ofReal hint hnn,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ multivariateGaussianPDFReal_nonneg m S _)]
  exact heq.symm.trans hprob

private lemma conjugate_gaussian_posterior_eq {d : ℕ} {τ : ℝ} (hτ : 0 < τ)
    (x : EuclideanSpace ℝ (Fin d)) :
    let πτ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
      (τ • (1 : Matrix (Fin d) (Fin d) ℝ))
    gaussianPosteriorKernel πτ x =
      multivariateGaussian ((τ / (τ + 1)) • x)
        ((τ / (τ + 1)) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  intro πτ
  have hτ1 : 0 < τ + 1 := by linarith
  have hσ : 0 < τ / (τ + 1) := div_pos hτ hτ1
  have hSτ : (τ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := Matrix.PosDef.one.smul hτ
  have hSσ : ((τ / (τ + 1)) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
    Matrix.PosDef.one.smul hσ
  have hmarg : priorMarginalDensity πτ x =
      multivariateGaussianPDFReal 0 ((τ + 1) • (1 : Matrix (Fin d) (Fin d) ℝ)) x := by
    rw [priorMarginalDensity_def]
    have hlaw : πτ =
        volume.withDensity (fun θ ↦ ENNReal.ofReal
          (multivariateGaussianPDFReal 0 (τ • (1 : Matrix (Fin d) (Fin d) ℝ)) θ)) := by
      simpa [πτ, multivariateGaussianPDF_def] using multivariateGaussian_eq_withDensity hSτ 0
    have hmeas_ρ : AEMeasurable
        (multivariateGaussianPDFReal 0 (τ • (1 : Matrix (Fin d) (Fin d) ℝ))) volume :=
      (measurable_multivariateGaussianPDFReal _ _).aemeasurable
    have hnn_ρ : 0 ≤ᵐ[volume]
        multivariateGaussianPDFReal 0 (τ • (1 : Matrix (Fin d) (Fin d) ℝ)) :=
      ae_of_all _ fun θ ↦ multivariateGaussianPDFReal_nonneg _ _ θ
    rw [hlaw, TauCeti.Probability.integral_withDensity_ofReal hmeas_ρ hnn_ρ]
    simp_rw [smul_eq_mul, conjugate_pdf_mul_eq hτ x]
    rw [integral_const_mul, integral_multivariateGaussianPDFReal_posDef _ hSσ, mul_one]
  have hm_pos : 0 < multivariateGaussianPDFReal 0 ((τ + 1) • (1 : Matrix (Fin d) (Fin d) ℝ)) x :=
    multivariateGaussianPDFReal_pos (Matrix.PosDef.one.smul hτ1).det_pos 0 x
  rw [gaussianPosteriorKernel_apply, hmarg]
  have hlaw : πτ = volume.withDensity (multivariateGaussianPDF 0 (τ • 1)) :=
    multivariateGaussian_eq_withDensity hSτ 0
  have hm_post : Measurable fun θ ↦ ENNReal.ofReal
      (multivariateGaussianPDFReal θ 1 x /
        multivariateGaussianPDFReal 0 ((τ + 1) • (1 : Matrix (Fin d) (Fin d) ℝ)) x) := by
    refine Measurable.ennreal_ofReal ?_
    have hnum : Measurable fun θ : EuclideanSpace ℝ (Fin d) ↦
        multivariateGaussianPDFReal θ 1 x := by
      simp_rw [multivariateGaussianPDFReal_one_eq]; fun_prop
    exact hnum.div_const _
  rw [hlaw, multivariateGaussian_eq_withDensity hSσ,
    ← MeasureTheory.withDensity_mul volume (measurable_multivariateGaussianPDF _ _) hm_post]
  refine withDensity_congr_ae (ae_of_all _ fun θ ↦ ?_)
  simp only [Pi.mul_apply, multivariateGaussianPDF_def]
  rw [← ENNReal.ofReal_mul (multivariateGaussianPDFReal_nonneg _ _ _),
    mul_div_assoc', conjugate_pdf_mul_eq hτ x θ, mul_div_cancel_left₀ _ hm_pos.ne']

/-- **Gaussian location minimax risk theorem** (Hodges–Lehmann): the minimax risk of estimating
`θ ∈ ℝ^d` from `X ~ N_d(θ, I_d)` under squared Euclidean error loss over all Markov-kernel
estimators equals `d`. -/
theorem minimaxRisk_gaussianLocationKernel_eq (d : ℕ) :
    minimaxRisk (squaredErrorLoss (d := d)) (gaussianLocationKernel d) = d := by
  refine le_antisymm ?_ ?_
  · exact (minimaxRisk_le_iSup_estimatorRisk _ _ Kernel.id).trans
      (iSup_le fun θ ↦ (estimatorRisk_mleEstimator d θ).le)
  · have hbound : ∀ n : ℕ, ENNReal.ofReal ((d : ℝ) * ((n : ℝ) + 1) / (((n : ℝ) + 1) + 1)) ≤
        minimaxRisk (squaredErrorLoss (d := d)) (gaussianLocationKernel d) := fun n ↦ by
      set τ : ℝ := (n : ℝ) + 1
      have hτ : 0 < τ := by positivity
      have hσ : 0 < τ / (τ + 1) := div_pos hτ (by linarith)
      let πτ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
        (τ • (1 : Matrix (Fin d) (Fin d) ℝ))
      have hb : ENNReal.ofReal ((d : ℝ) * τ / (τ + 1)) ≤
          bayesRisk squaredErrorLoss (gaussianLocationKernel d) πτ := by
        rw [(HasArgminEstimator.mk ⟨_, isArgminEstimator_brownEstimator πτ⟩).bayesRisk_eq
          (measurable_uncurry_squaredErrorLoss d)]
        calc ENNReal.ofReal ((d : ℝ) * τ / (τ + 1))
            = ∫⁻ _x, ENNReal.ofReal ((d : ℝ) * τ / (τ + 1))
                ∂((gaussianLocationKernel d) ∘ₘ πτ) := by
              rw [lintegral_const, measure_univ, mul_one]
          _ ≤ ∫⁻ x, ⨅ y, ∫⁻ θ, squaredErrorLoss θ y ∂((gaussianLocationKernel d)†πτ) x
                ∂((gaussianLocationKernel d) ∘ₘ πτ) := by
              refine lintegral_mono_ae ?_
              filter_upwards [gaussianPosteriorKernel_ae_eq_posterior πτ] with x hx
              have hpost : gaussianPosteriorKernel πτ x =
                  multivariateGaussian ((τ / (τ + 1)) • x)
                    ((τ / (τ + 1)) • (1 : Matrix (Fin d) (Fin d) ℝ)) :=
                conjugate_gaussian_posterior_eq hτ x
              simp_rw [← hx, posterior_squaredErrorLoss_eq_mean_add_trace πτ x, hpost,
                covMatrix_multivariateGaussian _ (Matrix.PosDef.one.smul hσ).posSemidef,
                Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
              refine le_iInf fun y ↦ ENNReal.ofReal_le_ofReal ?_
              have htr : (τ / (τ + 1)) * (d : ℝ) = (d : ℝ) * τ / (τ + 1) := by ring
              rw [htr]
              exact le_add_of_nonneg_left (sq_nonneg _)
      exact hb.trans (bayesRisk_le_minimaxRisk _ _ πτ)
    have htend_real : Tendsto (fun n : ℕ ↦ (d : ℝ) * ((n : ℝ) + 1) / (((n : ℝ) + 1) + 1))
        atTop (𝓝 (d : ℝ)) := by
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1 + 1)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
          dsimp [Function.comp_def]; push_cast; ring
      have h2 := (tendsto_const_nhds (x := (d : ℝ))).mul
        (tendsto_const_nhds (x := (1 : ℝ)) |>.sub h1)
      rw [sub_zero, mul_one] at h2
      refine h2.congr fun n ↦ ?_
      have hne : ((n : ℝ) + 1) + 1 ≠ 0 := by positivity
      field_simp [hne]; ring
    have htend :
        Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((d : ℝ) * ((n : ℝ) + 1) / (((n : ℝ) + 1) + 1)))
          atTop (𝓝 (d : ℝ≥0∞)) := by
      rw [← ENNReal.ofReal_natCast d]
      exact (ENNReal.continuous_ofReal.tendsto (d : ℝ)).comp htend_real
    exact le_of_tendsto_of_frequently htend (Eventually.of_forall hbound).frequently

/-- A deterministic point estimator `δ : ℝ^d → ℝ^d` is **minimax** for the Gaussian location model
under squared error loss if it is Borel measurable and its worst-case risk achieves the minimax
risk `minimaxRisk squaredErrorLoss (gaussianLocationKernel d)`. -/
def IsMinimaxEstimator {d : ℕ}
    (δ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ hδ : Measurable δ,
    (⨆ θ, estimatorRisk squaredErrorLoss (gaussianLocationKernel d)
      (Kernel.deterministic δ hδ) θ) =
      minimaxRisk squaredErrorLoss (gaussianLocationKernel d)

/-- Definitional unfolding of `IsMinimaxEstimator`. -/
lemma isMinimaxEstimator_def {d : ℕ}
    (δ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsMinimaxEstimator δ ↔
      ∃ hδ : Measurable δ,
        (⨆ θ, estimatorRisk squaredErrorLoss (gaussianLocationKernel d)
          (Kernel.deterministic δ hδ) θ) =
          minimaxRisk squaredErrorLoss (gaussianLocationKernel d) := Iff.rfl

/-- Equivalent characterization of `IsMinimaxEstimator` via worst-case risk at most `d`. -/
theorem isMinimaxEstimator_iff_estimatorRisk_le {d : ℕ}
    (δ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsMinimaxEstimator δ ↔
      ∃ hδ : Measurable δ, ∀ θ,
        estimatorRisk squaredErrorLoss (gaussianLocationKernel d)
          (Kernel.deterministic δ hδ) θ ≤ d := by
  rw [isMinimaxEstimator_def, minimaxRisk_gaussianLocationKernel_eq]
  refine ⟨fun ⟨hδ, heq⟩ ↦ ⟨hδ, fun θ ↦ (le_iSup _ θ).trans_eq heq⟩, fun ⟨hδ, hle⟩ ↦ ⟨hδ, ?_⟩⟩
  refine le_antisymm (iSup_le hle) ?_
  rw [← minimaxRisk_gaussianLocationKernel_eq]
  exact minimaxRisk_le_iSup_estimatorRisk _ _ (Kernel.deterministic δ hδ)

/-- Exact characterization of `IsMinimaxEstimator` in terms of the real quadratic risk
`R(θ, δ) ≤ d` for a measurable estimator with finite risk. -/
theorem isMinimaxEstimator_iff_quadraticRisk_le {d : ℕ}
    {δ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hδ : Measurable δ)
    (hint : ∀ θ, Integrable (fun x ↦ ‖δ x - θ‖ ^ 2) (multivariateGaussian θ 1)) :
    IsMinimaxEstimator δ ↔ ∀ θ, quadraticRisk θ δ ≤ d := by
  rw [isMinimaxEstimator_iff_estimatorRisk_le]
  constructor
  · rintro ⟨hδ', hle⟩ θ
    have hθ := hle θ
    have hdet : Kernel.deterministic δ hδ' = Kernel.deterministic δ hδ := rfl
    rwa [hdet, estimatorRisk_deterministic_eq_ofReal_quadraticRisk θ hδ (hint θ),
      ← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg d)] at hθ
  · exact fun hle ↦ ⟨hδ, fun θ ↦ by
      rw [estimatorRisk_deterministic_eq_ofReal_quadraticRisk θ hδ (hint θ),
        ← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (hle θ)⟩

/-- The maximum likelihood estimator `δ_mle(x) = x` is minimax in every dimension `d`. -/
theorem isMinimaxEstimator_mleEstimator (d : ℕ) : IsMinimaxEstimator (mleEstimator d) := by
  rw [isMinimaxEstimator_iff_quadraticRisk_le (measurable_mleEstimator d)
    fun θ ↦ by simpa [mleEstimator_apply] using integrable_norm_sub_sq_multivariateGaussian_one θ]
  exact fun θ ↦ (quadraticRisk_mleEstimator d θ).le

/-! ### 4. Stein's Unbiased Risk Difference Estimate and Dominance Criteria -/

/-- Stein's unbiased risk difference estimate
`Δ̂ δ_m(x) = 2 Δ m(x) / m(x) - ‖∇ m(x)‖² / m(x)²` associated with a marginal density `m`. -/
def steinRiskDiffEstimate {d : ℕ} (m : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  2 * Δ m x / m x - ‖∇ m x‖ ^ 2 / (m x) ^ 2

/-- Definitional unfolding of `steinRiskDiffEstimate`. -/
lemma steinRiskDiffEstimate_def {d : ℕ} (m : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    steinRiskDiffEstimate m x = 2 * Δ m x / m x - ‖∇ m x‖ ^ 2 / (m x) ^ 2 := rfl

/-- Evaluation of `steinRiskDiffEstimate` at `x`. -/
@[simp, grind =]
lemma steinRiskDiffEstimate_apply {d : ℕ} (m : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    steinRiskDiffEstimate m x = 2 * Δ m x / m x - ‖∇ m x‖ ^ 2 / (m x) ^ 2 := rfl

private lemma contDiffAt_two_sqrt {u : ℝ} (hu : 0 < u) : ContDiffAt ℝ 2 Real.sqrt u := by
  have heq : Real.sqrt =ᶠ[𝓝 u] fun t : ℝ ↦ t ^ (1 / 2 : ℝ) := by
    filter_upwards [lt_mem_nhds hu] with t _ using Real.sqrt_eq_rpow t
  exact (ContDiffAt.rpow_const_of_ne contDiffAt_id hu.ne').congr_of_eventuallyEq heq

private lemma deriv_deriv_sqrt_of_pos {u : ℝ} (hu : 0 < u) :
    deriv (deriv Real.sqrt) u = -(4 * (√u) ^ 3)⁻¹ := by
  have hsqrt_pos : 0 < √u := Real.sqrt_pos.2 hu
  have hd1 : deriv Real.sqrt =ᶠ[𝓝 u] fun t : ℝ ↦ (2 * √t)⁻¹ := by
    filter_upwards [lt_mem_nhds hu] with t ht
    rw [(Real.hasDerivAt_sqrt ht.ne').deriv, one_div]
  have hd2 : HasDerivAt (fun t : ℝ ↦ (2 * √t)⁻¹) (-((2 * (2 * √u)⁻¹) / (2 * √u) ^ 2)) u := by
    have hsqrt := (Real.hasDerivAt_sqrt hu.ne').const_mul 2
    have hinv := hsqrt.inv (by positivity)
    refine hinv.congr_deriv ?_
    ring
  rw [hd1.deriv_eq, hd2.deriv]
  field_simp [hsqrt_pos.ne']; ring

/-- **Square-root Laplacian identity for SURE**: if `m` is `C²` at `x` with `0 < m x`, then
`steinRiskDiffEstimate m x = 4 * Δ (√m)(x) / √(m x)`. -/
theorem steinRiskDiffEstimate_eq_four_mul_laplacian_sqrt {d : ℕ}
    {m : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hm : ContDiffAt ℝ 2 m x) (hpos : 0 < m x) :
    steinRiskDiffEstimate m x = 4 * Δ (fun y ↦ √(m y)) x / √(m x) := by
  have hsqrt_pos : 0 < √(m x) := Real.sqrt_pos.2 hpos
  have hcomp : Δ (fun y ↦ √(m y)) x =
      deriv (deriv Real.sqrt) (m x) * ‖∇ m x‖ ^ 2 + deriv Real.sqrt (m x) * Δ m x :=
    (contDiffAt_two_sqrt hpos).laplacian_comp hm
  have hpow3 : √(m x) ^ 3 = m x * √(m x) := by
    rw [pow_succ', Real.sq_sqrt hpos.le, mul_comm]
  rw [hcomp, deriv_deriv_sqrt_of_pos hpos, (Real.hasDerivAt_sqrt hpos.ne').deriv,
    steinRiskDiffEstimate_def, hpow3]
  have hsq : √(m x) ^ 2 = m x := Real.sq_sqrt hpos.le
  field_simp [hpos.ne', hsqrt_pos.ne']
  rw [hsq]; ring

/-- Superharmonicity (`Δ m(x) ≤ 0` with `0 < m(x)`) implies `steinRiskDiffEstimate m x ≤ 0`. -/
theorem steinRiskDiffEstimate_nonpos_of_laplacian_nonpos {d : ℕ}
    {m : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hpos : 0 < m x) (hlap : Δ m x ≤ 0) :
    steinRiskDiffEstimate m x ≤ 0 := by
  rw [steinRiskDiffEstimate_def]
  linarith [div_nonpos_of_nonpos_of_nonneg (by linarith : 2 * Δ m x ≤ 0) hpos.le,
    div_nonneg (sq_nonneg ‖∇ m x‖) (sq_nonneg (m x))]

/-- Square-root superharmonicity (`Δ (√m)(x) ≤ 0` with `ContDiffAt ℝ 2 m x` and `0 < m(x)`)
implies `steinRiskDiffEstimate m x ≤ 0`. -/
theorem steinRiskDiffEstimate_nonpos_of_laplacian_sqrt_nonpos {d : ℕ}
    {m : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hm : ContDiffAt ℝ 2 m x) (hpos : 0 < m x) (hlap : Δ (fun y ↦ √(m y)) x ≤ 0) :
    steinRiskDiffEstimate m x ≤ 0 := by
  rw [steinRiskDiffEstimate_eq_four_mul_laplacian_sqrt hm hpos]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (Real.sqrt_nonneg _)

private lemma sum_fderiv_score_eq_laplacian_div_sub_norm_sq {d : ℕ}
    {m : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hm : ContDiffAt ℝ 2 m x) (hpos : 0 < m x) :
    (∑ j : Fin d, fderiv ℝ (fun y ↦ ((m y)⁻¹ • ∇ m y) j) x (EuclideanSpace.single j 1)) =
      Δ m x / m x - ‖∇ m x‖ ^ 2 / (m x) ^ 2 := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hb_apply : ∀ j : Fin d, b j = EuclideanSpace.single j 1 :=
    EuclideanSpace.basisFun_apply (Fin d) ℝ
  have hm_diff : DifferentiableAt ℝ m x := hm.differentiableAt (by simp)
  have hf'_diff : DifferentiableAt ℝ (fderiv ℝ m) x :=
    (hm.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hinv_diff : DifferentiableAt ℝ (fun y ↦ (m y)⁻¹) x := hm_diff.inv hpos.ne'
  have hinv_fderiv : fderiv ℝ (fun y ↦ (m y)⁻¹) x = -((m x) ^ 2)⁻¹ • fderiv ℝ m x := by
    simpa [Function.comp_def] using
      ((hasDerivAt_inv hpos.ne').comp_hasFDerivAt x hm_diff.hasFDerivAt).fderiv
  have hcoord : ∀ j : Fin d,
      fderiv ℝ (fun y ↦ ((m y)⁻¹ • ∇ m y) j) x (b j) =
        (m x)⁻¹ * fderiv ℝ (fun y ↦ fderiv ℝ m y (b j)) x (b j) -
          (fderiv ℝ m x (b j)) ^ 2 / (m x) ^ 2 := fun j ↦ by
    have hfun : (fun y ↦ ((m y)⁻¹ • ∇ m y) j) = fun y ↦ (m y)⁻¹ * fderiv ℝ m y (b j) := by
      ext y
      rw [PiLp.smul_apply, smul_eq_mul, ← inner_gradient_left, hb_apply j,
        EuclideanSpace.inner_single_right]
      simp
    rw [hfun, fderiv_fun_mul hinv_diff (hf'_diff.clm_apply (differentiableAt_const _)),
      hinv_fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    have hm_ne : m x ≠ 0 := hpos.ne'
    field_simp [hm_ne]; ring
  simp_rw [← hb_apply, hcoord]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div,
    ← laplacian_eq_sum_fderiv_fderiv_apply b hf'_diff]
  have hgrad_sq : ∑ j : Fin d, (fderiv ℝ m x (b j)) ^ 2 = ‖∇ m x‖ ^ 2 := by
    rw [← b.sum_sq_inner_left (∇ m x)]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [inner_gradient_left]
  rw [hgrad_sq, inv_mul_eq_div]

private abbrev radialCutoff {d : ℕ} (R : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.smoothTransition (2 - ‖x‖ ^ 2 / R ^ 2)

private lemma contDiff_radialCutoff {d : ℕ} (R : ℝ) :
    ContDiff ℝ 1 (radialCutoff (d := d) R) :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.sub ((contDiff_norm_sq ℝ).div_const (R ^ 2)))

private lemma hasCompactSupport_radialCutoff {d : ℕ} {R : ℝ} (hR : 1 ≤ R) :
    HasCompactSupport (radialCutoff (d := d) R) := by
  have hR_pos : 0 < R := zero_lt_one.trans_le hR
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (√2 * R)) fun x hx ↦ ?_
  rw [Function.mem_support, ne_eq, Real.smoothTransition.zero_iff_nonpos, not_le] at hx
  rw [Metric.mem_closedBall, dist_zero_right]
  have hlt : ‖x‖ ^ 2 < (√2 * R) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt zero_le_two]
    exact (div_lt_iff₀ (pow_pos hR_pos 2)).1 (by linarith)
  nlinarith [norm_nonneg x, mul_nonneg (Real.sqrt_nonneg 2) hR_pos.le]

private lemma smooth_radial_cutoff_div_identity {d : ℕ}
    {m : EuclideanSpace ℝ (Fin d) → ℝ} (hm : ContDiff ℝ 2 m) (hpos : ∀ x, 0 < m x)
    (θ : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 1 ≤ R) :
    let g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ (m x)⁻¹ • ∇ m x
    ∫ x, radialCutoff R x * ⟪x - θ, g x⟫ ∂multivariateGaussian θ 1 =
      ∫ x, (radialCutoff R x * ((steinRiskDiffEstimate m x - ‖g x‖ ^ 2) / 2) +
        ⟪∇ (radialCutoff R) x, g x⟫) ∂multivariateGaussian θ 1 := by
  intro g
  let γ := multivariateGaussian θ (1 : Matrix (Fin d) (Fin d) ℝ)
  have hχ_cd := contDiff_radialCutoff (d := d) R
  have hχ_supp := hasCompactSupport_radialCutoff (d := d) hR
  have hg_cd : ContDiff ℝ 1 g :=
    (hm.of_le one_le_two |>.inv fun x ↦ (hpos x).ne').smul
      (hm.gradient_right (m := 1) (by norm_num))
  have hFi : ∀ j : Fin d,
      Integrable (fun x ↦ (x j - θ j) * (radialCutoff R x * g x j)) γ := fun j ↦ by
    have hgj_c : Continuous (fun x ↦ g x j) :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp hg_cd.continuous
    exact (((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.sub continuous_const).mul
      (hχ_cd.continuous.mul hgj_c)).integrable_of_hasCompactSupport (hχ_supp.mul_right.mul_left)
  have hGi : ∀ j : Fin d, Integrable
      (fun x ↦ radialCutoff R x * fderiv ℝ (fun y ↦ g y j) x (EuclideanSpace.single j 1) +
        fderiv ℝ (radialCutoff R) x (EuclideanSpace.single j 1) * g x j) γ := fun j ↦ by
    have hgj_cd : ContDiff ℝ 1 (fun x ↦ g x j) :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hg_cd
    have hc1 : Continuous
        (fun x ↦ radialCutoff R x * fderiv ℝ (fun y ↦ g y j) x (EuclideanSpace.single j 1)) :=
      hχ_cd.continuous.mul ((hgj_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    have hc2 : Continuous
        (fun x ↦ fderiv ℝ (radialCutoff R) x (EuclideanSpace.single j 1) * g x j) :=
      ((hχ_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul hgj_cd.continuous
    have hs2 : HasCompactSupport
        (fun x ↦ fderiv ℝ (radialCutoff R) x (EuclideanSpace.single j 1) * g x j) :=
      (hχ_supp.fderiv ℝ |>.mono fun _ hx h0 ↦ hx (by simp [h0])).mul_right
    exact (hc1.integrable_of_hasCompactSupport hχ_supp.mul_right).add
      (hc2.integrable_of_hasCompactSupport hs2)
  have hcoord_ibp : ∀ j : Fin d,
      ∫ x, (x j - θ j) * (radialCutoff R x * g x j) ∂γ =
        ∫ x, (radialCutoff R x * fderiv ℝ (fun y ↦ g y j) x (EuclideanSpace.single j 1) +
          fderiv ℝ (radialCutoff R) x (EuclideanSpace.single j 1) * g x j) ∂γ := fun j ↦ by
    let fj : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ radialCutoff R x * g x j
    have hgj_cd : ContDiff ℝ 1 (fun x ↦ g x j) :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hg_cd
    have hfj_cd : ContDiff ℝ 1 fj := hχ_cd.mul hgj_cd
    have hfj_supp : HasCompactSupport fj := hχ_supp.mul_right
    have hdfj_supp : HasCompactSupport (fun x ↦ fderiv ℝ fj x (EuclideanSpace.single j 1)) :=
      hfj_supp.fderiv ℝ |>.mono fun _ hx h0 ↦ hx (by simp [h0])
    have hibp :=
      PaperLib.ProbabilityTheory.integral_sub_mul_eq_integral_fderiv_multivariateGaussian θ fj j
      (hfj_cd.differentiable one_ne_zero) (hFi j)
      (((hfj_cd.continuous_fderiv one_ne_zero).clm_apply
        continuous_const).integrable_of_hasCompactSupport hdfj_supp)
    refine hibp.trans (integral_congr_ae (ae_of_all _ fun x ↦ ?_))
    change fderiv ℝ (fun y ↦ radialCutoff R y * g y j) x (EuclideanSpace.single j 1) = _
    rw [fderiv_fun_mul (hχ_cd.differentiable one_ne_zero x) (hgj_cd.differentiable one_ne_zero x)]
    simp only [add_apply, smul_apply, smul_eq_mul]; ring
  have hlhs_eq : (fun x ↦ radialCutoff R x * ⟪x - θ, g x⟫) =
      fun x ↦ ∑ j : Fin d, (x j - θ j) * (radialCutoff R x * g x j) := by
    ext x; rw [PiLp.inner_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply]; ring
  have hrhs_eq : (fun x ↦ radialCutoff R x * ((steinRiskDiffEstimate m x - ‖g x‖ ^ 2) / 2) +
        ⟪∇ (radialCutoff R) x, g x⟫) =
      fun x ↦ ∑ j : Fin d,
        (radialCutoff R x * fderiv ℝ (fun y ↦ g y j) x (EuclideanSpace.single j 1) +
          fderiv ℝ (radialCutoff R) x (EuclideanSpace.single j 1) * g x j) := by
    ext x
    rw [Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_fderiv_score_eq_laplacian_div_sub_norm_sq hm.contDiffAt (hpos x)]
    have hnorm_g : ‖g x‖ ^ 2 = ‖∇ m x‖ ^ 2 / (m x) ^ 2 := by
      dsimp [g]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hpos x).le), mul_pow, inv_pow,
        div_eq_inv_mul]
    have hgrad_inner : ⟪∇ (radialCutoff R) x, g x⟫ =
        ∑ j : Fin d, fderiv ℝ (radialCutoff R) x (EuclideanSpace.single j 1) * g x j := by
      let b := EuclideanSpace.basisFun (Fin d) ℝ
      rw [← b.sum_inner_mul_inner (∇ (radialCutoff R) x) (g x)]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [inner_gradient_left, EuclideanSpace.basisFun_apply, real_inner_comm,
          EuclideanSpace.inner_single_right]
        simp
    rw [hnorm_g, hgrad_inner, steinRiskDiffEstimate_def]; ring
  rw [hlhs_eq, hrhs_eq, integral_finsetSum Finset.univ (fun j _ ↦ hFi j),
    integral_finsetSum Finset.univ (fun j _ ↦ hGi j)]
  exact Finset.sum_congr rfl fun j _ ↦ hcoord_ibp j

private lemma norm_deriv_smoothTransition_bounded :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ C₀ := by
  obtain ⟨C, hC⟩ := isCompact_Icc (a := (0 : ℝ)) (b := 1) |>.exists_bound_of_continuousOn
    ((@Real.smoothTransition.contDiff 1).continuous_deriv le_rfl).continuousOn
  refine ⟨max C 0, le_max_right _ _, fun t ↦ ?_⟩
  rcases lt_or_ge t 0 with hlt | ht0
  · have heq : Real.smoothTransition =ᶠ[𝓝 t] fun _ ↦ 0 := by
      filter_upwards [gt_mem_nhds hlt] with s hs using Real.smoothTransition.zero_of_nonpos hs.le
    rw [heq.deriv_eq, deriv_const, abs_zero]; exact le_max_right _ _
  · rcases le_or_gt t 1 with ht1 | hgt
    · have hCt : |deriv Real.smoothTransition t| ≤ C := by
        simpa [Real.norm_eq_abs] using hC t ⟨ht0, ht1⟩
      exact hCt.trans (le_max_left _ _)
    · have heq : Real.smoothTransition =ᶠ[𝓝 t] fun _ ↦ 1 := by
        filter_upwards [lt_mem_nhds hgt] with s hs using Real.smoothTransition.one_of_one_le hs.le
      rw [heq.deriv_eq, deriv_const, abs_zero]; exact le_max_right _ _

private lemma cutoff_gradient_bound {d : ℕ} :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ ⦃R : ℝ⦄, 1 ≤ R → ∀ x : EuclideanSpace ℝ (Fin d),
      ‖∇ (radialCutoff R) x‖ ≤ C₁ / R := by
  obtain ⟨C₀, hC₀_nn, hC₀⟩ := norm_deriv_smoothTransition_bounded
  refine ⟨2 * √2 * C₀, by positivity, fun {R} hR x ↦ ?_⟩
  have hR_pos : 0 < R := zero_lt_one.trans_le hR
  have hq : HasGradientAt (fun y : EuclideanSpace ℝ (Fin d) ↦ 2 - ‖y‖ ^ 2 / R ^ 2)
      (-(2 / R ^ 2) • x) x :=
    (hasGradientAt_mul_norm_sq_add (-(2 / R ^ 2)) 2 x).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by dsimp; field_simp [hR_pos.ne']; ring)
  have hd : HasDerivAt Real.smoothTransition
      (deriv Real.smoothTransition (2 - ‖x‖ ^ 2 / R ^ 2)) (2 - ‖x‖ ^ 2 / R ^ 2) :=
    ((@Real.smoothTransition.contDiff 1).differentiable one_ne_zero
      (2 - ‖x‖ ^ 2 / R ^ 2)).hasDerivAt
  change ‖∇ (Real.smoothTransition ∘ fun y ↦ 2 - ‖y‖ ^ 2 / R ^ 2) x‖ ≤ _
  rw [(HasDerivAt.comp_hasGradientAt (g := fun y : EuclideanSpace ℝ (Fin d) ↦ 2 - ‖y‖ ^ 2 / R ^ 2)
      hd hq).gradient,
    norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg,
    abs_of_pos (by positivity : 0 < 2 / R ^ 2)]
  by_cases hx : ‖x‖ ≤ √2 * R
  · calc |deriv Real.smoothTransition (2 - ‖x‖ ^ 2 / R ^ 2)| * (2 / R ^ 2 * ‖x‖)
        ≤ C₀ * (2 / R ^ 2 * (√2 * R)) := by gcongr; exact hC₀ _
      _ = 2 * √2 * C₀ / R := by field_simp [hR_pos.ne']
  · push Not at hx
    have hgt : 2 < ‖x‖ ^ 2 / R ^ 2 := by
      rw [lt_div_iff₀ (pow_pos hR_pos 2)]
      have hsq := pow_lt_pow_left₀ hx (by positivity) two_ne_zero
      rwa [mul_pow, Real.sq_sqrt zero_le_two] at hsq
    have heq : Real.smoothTransition =ᶠ[𝓝 (2 - ‖x‖ ^ 2 / R ^ 2)] fun _ ↦ 0 := by
      filter_upwards [gt_mem_nhds (by linarith : 2 - ‖x‖ ^ 2 / R ^ 2 < 0)] with s hs
        using Real.smoothTransition.zero_of_nonpos hs.le
    rw [heq.deriv_eq, deriv_const, abs_zero, zero_mul]; positivity

private lemma tendsto_radialCutoff_one {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun n : ℕ ↦ radialCutoff ((n : ℝ) + 1) x) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (Nat.ceil ‖x‖)] with n hn
  have hx_le : ‖x‖ ≤ (n : ℝ) + 1 := by
    linarith [Nat.le_ceil ‖x‖, (by exact_mod_cast hn : (Nat.ceil ‖x‖ : ℝ) < (n : ℝ))]
  have hdiv : ‖x‖ ^ 2 / ((n : ℝ) + 1) ^ 2 ≤ 1 :=
    (div_le_one (by positivity)).2 (pow_le_pow_left₀ (norm_nonneg x) hx_le 2)
  exact (Real.smoothTransition.one_of_one_le (by linarith)).symm

private lemma abs_radialCutoff_le_one {d : ℕ} (R : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    |radialCutoff R x| ≤ 1 := by
  rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

private lemma tendsto_integral_grad_radialCutoff_inner {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hg_cont : Continuous g)
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hg_int : Integrable (fun x ↦ ‖g x‖) μ) :
    Tendsto (fun n : ℕ ↦ ∫ x, ⟪∇ (radialCutoff ((n : ℝ) + 1)) x, g x⟫ ∂μ) atTop (𝓝 0) := by
  obtain ⟨C₁, hC₁_nn, hC₁⟩ := cutoff_gradient_bound (d := d)
  rw [show (0 : ℝ) = ∫ _x, (0 : ℝ) ∂μ by simp]
  refine tendsto_integral_of_dominated_convergence (fun x ↦ C₁ * ‖g x‖)
    (fun n ↦ (TauCeti.measurable_gradient _).aestronglyMeasurable.inner
      hg_cont.aestronglyMeasurable)
    (hg_int.const_mul C₁) (fun n ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
  · have hRn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right ((hC₁ hRn x).trans (div_le_self hC₁_nn hRn)) (norm_nonneg _))
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (Nat.ceil ‖x‖)] with n hn
    have hx_lt : ‖x‖ < (n : ℝ) + 1 := by
      linarith [Nat.le_ceil ‖x‖, (by exact_mod_cast hn : (Nat.ceil ‖x‖ : ℝ) < (n : ℝ))]
    have hdiv_lt : ‖x‖ ^ 2 / ((n : ℝ) + 1) ^ 2 < 1 :=
      (div_lt_one (by positivity)).2 (pow_lt_pow_left₀ hx_lt (norm_nonneg x) two_ne_zero)
    have heq : radialCutoff ((n : ℝ) + 1) =ᶠ[𝓝 x] Function.const _ 1 := by
      have hc : Continuous fun y : EuclideanSpace ℝ (Fin d) ↦
          2 - ‖y‖ ^ 2 / ((n : ℝ) + 1) ^ 2 := by fun_prop
      filter_upwards [hc.continuousAt.eventually (lt_mem_nhds (by linarith :
          (1 : ℝ) < 2 - ‖x‖ ^ 2 / ((n : ℝ) + 1) ^ 2))] with y hy
        using Real.smoothTransition.one_of_one_le (le_of_lt hy)
    have hgrad0 : ∇ (radialCutoff ((n : ℝ) + 1)) x = 0 := by
      rw [gradient, heq.fderiv_eq, fderiv_const, Pi.zero_apply, map_zero]
    rw [hgrad0, inner_zero_left]

private lemma integrable_grad_radialCutoff_inner {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hg_cont : Continuous g)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hg_int : Integrable (fun x ↦ ‖g x‖) μ)
    {R : ℝ} (hR : 1 ≤ R) :
    Integrable (fun x ↦ ⟪∇ (radialCutoff R) x, g x⟫) μ := by
  obtain ⟨C₁, hC₁_nn, hC₁⟩ := cutoff_gradient_bound (d := d)
  refine (hg_int.const_mul C₁).mono'
    ((TauCeti.measurable_gradient _).aestronglyMeasurable.inner hg_cont.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right ((hC₁ hR x).trans (div_le_self hC₁_nn hR)) (norm_nonneg _))

private lemma tendsto_integral_radialCutoff_mul {d : ℕ}
    {h : EuclideanSpace ℝ (Fin d) → ℝ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hh : Integrable h μ) :
    Tendsto (fun n : ℕ ↦ ∫ x, radialCutoff ((n : ℝ) + 1) x * h x ∂μ) atTop (𝓝 (∫ x, h x ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun x ↦ |h x|)
    (fun n ↦ (contDiff_radialCutoff _).continuous.aestronglyMeasurable.mul hh.aestronglyMeasurable)
    hh.abs (fun n ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
  · rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_radialCutoff_le_one _ x)
  · simpa using (tendsto_radialCutoff_one x).mul_const (h x)

/-- **Stein's Unbiased Risk Identity** for Brown's estimator `δ_m(x) = x + ∇ m(x) / m(x)`:
when `m` is `C²` and strictly positive everywhere with `‖∇ m / m‖²` and `Δ m / m` integrable
under `N_d(θ, I_d)`, the risk difference `R(θ, δ_m) - R(θ, δ_mle)` equals the expectation of
`steinRiskDiffEstimate m`. -/
theorem quadraticRisk_brownEstimator_sub_mleEstimator {d : ℕ}
    {m : EuclideanSpace ℝ (Fin d) → ℝ} (hm : ContDiff ℝ 2 m) (hpos : ∀ x, 0 < m x)
    (θ : EuclideanSpace ℝ (Fin d))
    (hgrad : Integrable (fun x ↦ ‖∇ m x‖ ^ 2 / (m x) ^ 2) (multivariateGaussian θ 1))
    (hlap : Integrable (fun x ↦ Δ m x / m x) (multivariateGaussian θ 1)) :
    quadraticRisk θ (brownEstimator m) - quadraticRisk θ (mleEstimator d) =
      ∫ x, steinRiskDiffEstimate m x ∂multivariateGaussian θ 1 := by
  let γ := multivariateGaussian θ (1 : Matrix (Fin d) (Fin d) ℝ)
  let g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ (m x)⁻¹ • ∇ m x
  have hg_cont : Continuous g :=
    ((hm.of_le one_le_two |>.inv fun x ↦ (hpos x).ne').smul
      (hm.gradient_right (m := 1) (by norm_num))).continuous
  have hnorm_g : ∀ x, ‖g x‖ ^ 2 = ‖∇ m x‖ ^ 2 / (m x) ^ 2 := fun x ↦ by
    dsimp [g]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hpos x).le), mul_pow, inv_pow,
      div_eq_inv_mul]
  have hg_memLp : MemLp g 2 γ :=
    (memLp_two_iff_integrable_sq_norm hg_cont.aestronglyMeasurable).2
      (hgrad.congr (ae_of_all _ fun x ↦ (hnorm_g x).symm))
  have hx_memLp : MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ x - θ) 2 γ :=
    IsGaussian.memLp_two_id.sub (memLp_const θ)
  have hcross_int : Integrable (fun x ↦ ⟪x - θ, g x⟫) γ :=
    MemLp.integrable_inner (𝕜 := ℝ) hx_memLp hg_memLp
  have hg2_int : Integrable (fun x ↦ ‖g x‖ ^ 2) γ :=
    (memLp_two_iff_integrable_sq_norm hg_memLp.aestronglyMeasurable).1 hg_memLp
  have hg_norm_int : Integrable (fun x ↦ ‖g x‖) γ := (hg_memLp.integrable one_le_two).norm
  have hsure_int : Integrable (steinRiskDiffEstimate m) γ :=
    ((hlap.const_mul 2).sub hgrad).congr (ae_of_all _ fun x ↦ by simp [mul_div_assoc])
  have hdiv_int : Integrable (fun x ↦ (steinRiskDiffEstimate m x - ‖g x‖ ^ 2) / 2) γ :=
    (hsure_int.sub hg2_int).div_const 2
  have heq_n : ∀ n : ℕ, ∫ x, radialCutoff ((n : ℝ) + 1) x * ⟪x - θ, g x⟫ ∂γ =
      ∫ x, radialCutoff ((n : ℝ) + 1) x * ((steinRiskDiffEstimate m x - ‖g x‖ ^ 2) / 2) ∂γ +
        ∫ x, ⟪∇ (radialCutoff ((n : ℝ) + 1)) x, g x⟫ ∂γ := fun n ↦ by
    have hRn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hi1 : Integrable
        (fun x ↦ radialCutoff ((n : ℝ) + 1) x * ((steinRiskDiffEstimate m x - ‖g x‖ ^ 2) / 2))
        γ :=
      hdiv_int.abs.mono'
        ((contDiff_radialCutoff _).continuous.aestronglyMeasurable.mul
          hdiv_int.aestronglyMeasurable)
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_of_le_one_left (abs_nonneg _) (abs_radialCutoff_le_one _ x))
    exact (smooth_radial_cutoff_div_identity hm hpos θ hRn).trans
      (integral_add hi1 (integrable_grad_radialCutoff_inner hg_cont hg_norm_int hRn))
  have hcross_eq : ∫ x, ⟪x - θ, g x⟫ ∂γ =
      ∫ x, (steinRiskDiffEstimate m x - ‖g x‖ ^ 2) / 2 ∂γ := by
    have hrhs_lim := ((tendsto_integral_radialCutoff_mul hdiv_int).add
      (tendsto_integral_grad_radialCutoff_inner hg_cont hg_norm_int)).congr fun n ↦ (heq_n n).symm
    rw [add_zero] at hrhs_lim
    exact tendsto_nhds_unique (tendsto_integral_radialCutoff_mul hcross_int) hrhs_lim
  have hml_int := integrable_norm_sub_sq_multivariateGaussian_one θ
  have hexp_pt : ∀ x, ‖brownEstimator m x - θ‖ ^ 2 =
      (‖x - θ‖ ^ 2 + 2 * ⟪x - θ, g x⟫) + ‖g x‖ ^ 2 := fun x ↦ by
    rw [show brownEstimator m x - θ = (x - θ) + g x by dsimp [brownEstimator, g]; abel,
      norm_add_sq_real]
  rw [quadraticRisk_def, quadraticRisk_def]
  simp_rw [mleEstimator_apply, hexp_pt]
  rw [integral_add (f := fun x ↦ ‖x - θ‖ ^ 2 + 2 * ⟪x - θ, g x⟫) (g := fun x ↦ ‖g x‖ ^ 2)
      (hml_int.add (hcross_int.const_mul 2)) hg2_int,
    integral_add (f := fun x ↦ ‖x - θ‖ ^ 2) (g := fun x ↦ 2 * ⟪x - θ, g x⟫)
      hml_int (hcross_int.const_mul 2),
    integral_const_mul, hcross_eq, integral_div, integral_sub hsure_int hg2_int]
  ring

/-- **Pointwise nonpositivity of SURE implies risk dominance and integrability of SURE** with NO
a priori integrability assumption on `Δ m / m`: if `m` is `C²` and strictly positive, the score
`x ↦ (m x)⁻¹ • ∇ m x` is in `L²(N_d(θ, I_d))`, and `steinRiskDiffEstimate m x ≤ 0` everywhere,
then `steinRiskDiffEstimate m` is integrable under `N_d(θ, I_d)` and
`quadraticRisk θ (brownEstimator m) ≤ d`. -/
theorem integrable_and_quadraticRisk_brownEstimator_le_of_steinRiskDiffEstimate_nonpos {d : ℕ}
    {m : EuclideanSpace ℝ (Fin d) → ℝ} (hm : ContDiff ℝ 2 m) (hpos : ∀ x, 0 < m x)
    (θ : EuclideanSpace ℝ (Fin d))
    (hmem : MemLp (fun x ↦ (m x)⁻¹ • ∇ m x) 2 (multivariateGaussian θ 1))
    (hsure : ∀ x, steinRiskDiffEstimate m x ≤ 0) :
    Integrable (steinRiskDiffEstimate m) (multivariateGaussian θ 1) ∧
      Integrable (fun x ↦ ‖brownEstimator m x - θ‖ ^ 2) (multivariateGaussian θ 1) ∧
      quadraticRisk θ (brownEstimator m) ≤ d := by
  let γ := multivariateGaussian θ (1 : Matrix (Fin d) (Fin d) ℝ)
  let g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ (m x)⁻¹ • ∇ m x
  let ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ -steinRiskDiffEstimate m x
  have hψ_nn : ∀ x, 0 ≤ ψ x := fun x ↦ neg_nonneg.2 (hsure x)
  have hψ_cont : Continuous ψ := by
    dsimp [ψ, steinRiskDiffEstimate]
    have hlap_c : Continuous (Δ m) := hm.continuous_laplacian
    have hgrad_c : Continuous (∇ m) := hm.continuous_gradient (by norm_num)
    have hm_c : Continuous m := hm.continuous
    have hm_ne : ∀ x, m x ≠ 0 := fun x ↦ (hpos x).ne'
    have hm2_ne : ∀ x, m x ^ 2 ≠ 0 := fun x ↦ pow_ne_zero 2 (hm_ne x)
    fun_prop (disch := assumption)
  have hg_cont : Continuous g :=
    ((hm.of_le one_le_two |>.inv fun x ↦ (hpos x).ne').smul
      (hm.gradient_right (m := 1) (by norm_num))).continuous
  have hx_memLp : MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ x - θ) 2 γ :=
    IsGaussian.memLp_two_id.sub (memLp_const θ)
  have hcross_int : Integrable (fun x ↦ ⟪x - θ, g x⟫) γ :=
    MemLp.integrable_inner (𝕜 := ℝ) hx_memLp hmem
  have hg2_int : Integrable (fun x ↦ ‖g x‖ ^ 2) γ :=
    (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).1 hmem
  have hg_norm_int : Integrable (fun x ↦ ‖g x‖) γ := (hmem.integrable one_le_two).norm
  have hχψ_int : ∀ n : ℕ, Integrable (fun x ↦ radialCutoff ((n : ℝ) + 1) x * ψ x) γ := fun n ↦
    ((contDiff_radialCutoff _).continuous.mul hψ_cont).integrable_of_hasCompactSupport
      (hasCompactSupport_radialCutoff (by linarith [Nat.cast_nonneg (α := ℝ) n])).mul_right
  have hψ_n_eq : ∀ n : ℕ, ∫ x, radialCutoff ((n : ℝ) + 1) x * ψ x ∂γ =
      -2 * (∫ x, radialCutoff ((n : ℝ) + 1) x * ⟪x - θ, g x⟫ ∂γ) -
        (∫ x, radialCutoff ((n : ℝ) + 1) x * ‖g x‖ ^ 2 ∂γ) +
        2 * ∫ x, ⟪∇ (radialCutoff ((n : ℝ) + 1)) x, g x⟫ ∂γ := fun n ↦ by
    have hRn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hid := smooth_radial_cutoff_div_identity hm hpos θ hRn
    have hi_g2 : Integrable (fun x ↦ radialCutoff ((n : ℝ) + 1) x * ‖g x‖ ^ 2) γ :=
      ((contDiff_radialCutoff _).continuous.mul
        (hg_cont.norm.pow 2)).integrable_of_hasCompactSupport
        (hasCompactSupport_radialCutoff hRn).mul_right
    have hi_grad := integrable_grad_radialCutoff_inner hg_cont hg_norm_int hRn
    have hpt : (fun x ↦ radialCutoff ((n : ℝ) + 1) x *
          ((steinRiskDiffEstimate m x - ‖g x‖ ^ 2) / 2)) =
        fun x ↦ -(1 / 2) * (radialCutoff ((n : ℝ) + 1) x * ψ x) -
          (1 / 2) * (radialCutoff ((n : ℝ) + 1) x * ‖g x‖ ^ 2) := by
      ext x; dsimp [ψ]; ring
    have hrhs_split : ∫ x, (radialCutoff ((n : ℝ) + 1) x *
          ((steinRiskDiffEstimate m x - ‖g x‖ ^ 2) / 2) +
          ⟪∇ (radialCutoff ((n : ℝ) + 1)) x, g x⟫) ∂γ =
        -(1 / 2) * (∫ x, radialCutoff ((n : ℝ) + 1) x * ψ x ∂γ) -
          (1 / 2) * (∫ x, radialCutoff ((n : ℝ) + 1) x * ‖g x‖ ^ 2 ∂γ) +
          ∫ x, ⟪∇ (radialCutoff ((n : ℝ) + 1)) x, g x⟫ ∂γ := by
      rw [integral_add (by rw [hpt]; exact ((hχψ_int n).const_mul _).sub (hi_g2.const_mul _))
        hi_grad, hpt, integral_sub ((hχψ_int n).const_mul _) (hi_g2.const_mul _),
        integral_const_mul, integral_const_mul]
    linarith [hid.trans hrhs_split]
  set L : ℝ := -2 * (∫ x, ⟪x - θ, g x⟫ ∂γ) - ∫ x, ‖g x‖ ^ 2 ∂γ
  have htend_ψ : Tendsto (fun n : ℕ ↦ ∫ x, radialCutoff ((n : ℝ) + 1) x * ψ x ∂γ) atTop (𝓝 L) := by
    have hlim := (((tendsto_integral_radialCutoff_mul hcross_int).const_mul (-2)).sub
      (tendsto_integral_radialCutoff_mul hg2_int)).add
      ((tendsto_integral_grad_radialCutoff_inner hg_cont hg_norm_int).const_mul 2)
    rw [mul_zero, add_zero] at hlim
    exact hlim.congr fun n ↦ (hψ_n_eq n).symm
  have hfatou : ∫⁻ x, ENNReal.ofReal (ψ x) ∂γ ≤ ENNReal.ofReal L := by
    have hliminf_eq : ∀ x, ENNReal.ofReal (ψ x) =
        liminf (fun n : ℕ ↦ ENNReal.ofReal (radialCutoff ((n : ℝ) + 1) x * ψ x)) atTop :=
      fun x ↦ (((ENNReal.continuous_ofReal.tendsto (1 * ψ x)).comp
        ((tendsto_radialCutoff_one x).mul_const (ψ x))).liminf_eq.trans (by simp)).symm
    calc ∫⁻ x, ENNReal.ofReal (ψ x) ∂γ
        = ∫⁻ x, liminf (fun n : ℕ ↦ ENNReal.ofReal (radialCutoff ((n : ℝ) + 1) x * ψ x))
            atTop ∂γ := by simp_rw [← hliminf_eq]
      _ ≤ liminf (fun n : ℕ ↦ ∫⁻ x, ENNReal.ofReal (radialCutoff ((n : ℝ) + 1) x * ψ x) ∂γ)
            atTop :=
          lintegral_liminf_le fun n ↦
            ((contDiff_radialCutoff _).continuous.mul hψ_cont).measurable.ennreal_ofReal
      _ = ENNReal.ofReal L := by
          have heq_lint : ∀ n : ℕ,
              ∫⁻ x, ENNReal.ofReal (radialCutoff ((n : ℝ) + 1) x * ψ x) ∂γ =
                ENNReal.ofReal (∫ x, radialCutoff ((n : ℝ) + 1) x * ψ x ∂γ) := fun n ↦
            (ofReal_integral_eq_lintegral_ofReal (hχψ_int n)
              (ae_of_all _ fun x ↦ mul_nonneg (Real.smoothTransition.nonneg _) (hψ_nn x))).symm
          simp_rw [heq_lint]
          exact ((ENNReal.continuous_ofReal.tendsto L).comp htend_ψ).liminf_eq
  have hψ_int : Integrable ψ γ :=
    ⟨hψ_cont.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ hψ_nn)).2 (hfatou.trans_lt ENNReal.ofReal_lt_top)⟩
  have hL_nn : 0 ≤ L := ge_of_tendsto htend_ψ (Eventually.of_forall fun n ↦
    integral_nonneg fun x ↦ mul_nonneg (Real.smoothTransition.nonneg _) (hψ_nn x))
  have hψ_le_L : ∫ x, ψ x ∂γ ≤ L := by
    rwa [← ofReal_integral_eq_lintegral_ofReal hψ_int (ae_of_all _ hψ_nn),
      ENNReal.ofReal_le_ofReal_iff hL_nn] at hfatou
  have hbrown_memLp : MemLp (fun x ↦ brownEstimator m x - θ) 2 γ :=
    (hx_memLp.add hmem).congr_norm
      ((measurable_brownEstimator hm.continuous.measurable).sub
        measurable_const).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by congr 1; dsimp [brownEstimator, g]; abel)
  have hml_int := integrable_norm_sub_sq_multivariateGaussian_one θ
  have hrisk_le : quadraticRisk θ (brownEstimator m) ≤ d := by
    rw [quadraticRisk_def]
    simp_rw [show ∀ x, ‖brownEstimator m x - θ‖ ^ 2 =
        (‖x - θ‖ ^ 2 + 2 * ⟪x - θ, g x⟫) + ‖g x‖ ^ 2 from fun x ↦ by
      rw [show brownEstimator m x - θ = (x - θ) + g x by dsimp [brownEstimator, g]; abel,
        norm_add_sq_real]]
    rw [integral_add (f := fun x ↦ ‖x - θ‖ ^ 2 + 2 * ⟪x - θ, g x⟫) (g := fun x ↦ ‖g x‖ ^ 2)
        (hml_int.add (hcross_int.const_mul 2)) hg2_int,
      integral_add (f := fun x ↦ ‖x - θ‖ ^ 2) (g := fun x ↦ 2 * ⟪x - θ, g x⟫)
        hml_int (hcross_int.const_mul 2),
      integral_const_mul,
      PaperLib.ProbabilityTheory.integral_norm_sub_sq_multivariateGaussian_one θ,
      Fintype.card_fin]
    have hψ_int_nn : 0 ≤ ∫ x, ψ x ∂γ := integral_nonneg hψ_nn
    dsimp [L] at hψ_le_L; linarith
  exact ⟨hψ_int.neg.congr (ae_of_all _ fun x ↦ by dsimp [ψ]; ring),
    (memLp_two_iff_integrable_sq_norm hbrown_memLp.aestronglyMeasurable).1 hbrown_memLp,
    hrisk_le⟩

/-- **Minimax dominance criterion for Brown's estimator via SURE** (requiring NO integrability
assumption on `Δ m / m`): if `m` is `C²` and strictly positive, `(m x)⁻¹ • ∇ m x` lies in
`L²(N_d(θ, I_d))` for every `θ`, and `steinRiskDiffEstimate m x ≤ 0` everywhere, then
`brownEstimator m` is minimax (`IsMinimaxEstimator (brownEstimator m)`). -/
theorem isMinimaxEstimator_brownEstimator_of_steinRiskDiffEstimate_nonpos {d : ℕ}
    {m : EuclideanSpace ℝ (Fin d) → ℝ} (hm : ContDiff ℝ 2 m) (hpos : ∀ x, 0 < m x)
    (hmem : ∀ θ, MemLp (fun x ↦ (m x)⁻¹ • ∇ m x) 2 (multivariateGaussian θ 1))
    (hsure : ∀ x, steinRiskDiffEstimate m x ≤ 0) :
    IsMinimaxEstimator (brownEstimator m) := by
  have hall := fun θ ↦
    integrable_and_quadraticRisk_brownEstimator_le_of_steinRiskDiffEstimate_nonpos
      hm hpos θ (hmem θ) hsure
  rw [isMinimaxEstimator_iff_quadraticRisk_le
    (measurable_brownEstimator hm.continuous.measurable) (fun θ ↦ (hall θ).2.1)]
  exact fun θ ↦ (hall θ).2.2

/-- Bounded-score specialization of
`isMinimaxEstimator_brownEstimator_of_steinRiskDiffEstimate_nonpos`: if `m` is `C²` and strictly
positive, `‖∇ m x‖ / m x ≤ M` globally for some constant `M`, and `steinRiskDiffEstimate m x ≤ 0`
for all `x`, then `brownEstimator m` is minimax. -/
theorem isMinimaxEstimator_brownEstimator_of_bounded_score {d : ℕ}
    {m : EuclideanSpace ℝ (Fin d) → ℝ} (hm : ContDiff ℝ 2 m) (hpos : ∀ x, 0 < m x)
    (hbound : ∃ M : ℝ, ∀ x, ‖∇ m x‖ / m x ≤ M)
    (hsure : ∀ x, steinRiskDiffEstimate m x ≤ 0) :
    IsMinimaxEstimator (brownEstimator m) := by
  obtain ⟨M, hM⟩ := hbound
  refine isMinimaxEstimator_brownEstimator_of_steinRiskDiffEstimate_nonpos hm hpos (fun θ ↦ ?_)
    hsure
  have hg_cont : Continuous (fun x ↦ (m x)⁻¹ • ∇ m x) :=
    ((hm.of_le one_le_two |>.inv fun x ↦ (hpos x).ne').smul
      (hm.gradient_right (m := 1) (by norm_num))).continuous
  refine MemLp.of_bound hg_cont.aestronglyMeasurable (max M 0) (ae_of_all _ fun x ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hpos x).le), ← div_eq_inv_mul]
  exact (hM x).trans (le_max_left _ _)

end Papers.arxiv_2607_23717
