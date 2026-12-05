module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhuoer Shen, "A statistical theory for
   blind denoising: minimax estimation of the noise level from a single sample",
   arXiv:2609.33008, https://arxiv.org/abs/2609.33008v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Integral.StrongLogConcave.Basic
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Topology.MetricSpace.CoveringNumbers

/-!
# Statistical Formulation of Blind Noise-Level Estimation

This module defines the observation model, likelihood and posterior functionals, estimation risks,
constrained maximum-likelihood estimator, $P$-centered norm estimator, and the low-dimensional and
strongly log-concave structural prior classes for estimating an unknown isotropic Gaussian noise
precision $\lambda = \sigma^{-2} \in \Lambda = [\lambda_{\min}, \lambda_{\max}]$ from a single
observation $Y = X + \lambda^{-1/2} Z \in \mathbb{R}^d$ with known signal law $P$.

## Main declarations

* `Papers.arxiv_2609_33008.precisionSet`, `Papers.arxiv_2609_33008.precisionWidth`,
  `Papers.arxiv_2609_33008.varianceSet`, `Papers.arxiv_2609_33008.lowDimResolution`,
  `Papers.arxiv_2609_33008.slcScale`, `Papers.arxiv_2609_33008.slcMinimaxRate`: parameter
  intervals $\Lambda$, $\mathcal{A}_\Lambda$, interval width $\Delta_\Lambda$, covering resolution
  $r_0$, inverse-curvature scale $s_{\alpha,\Lambda}$, and rate $\rho_{\alpha,d}(\Lambda)$.
* `Papers.arxiv_2609_33008.noiseLaw`, `Papers.arxiv_2609_33008.obsLaw`,
  `Papers.arxiv_2609_33008.obsDensity`: isotropic Gaussian corruption law
  $\mathcal{N}(0, \lambda^{-1} I_d)$, observation marginal $P_\lambda$, and Lebesgue density
  $p_\lambda(y)$.
* `Papers.arxiv_2609_33008.posteriorKernel`, `Papers.arxiv_2609_33008.posteriorPartition`,
  `Papers.arxiv_2609_33008.posteriorLaw`, `Papers.arxiv_2609_33008.bayesDenoiser`,
  `Papers.arxiv_2609_33008.negLogLikelihood`, `Papers.arxiv_2609_33008.posteriorQuadError`,
  `Papers.arxiv_2609_33008.gaussianExcessLikelihood`: posterior law $q_\lambda(dx \mid y)$,
  noise-conditioned Bayes denoiser $f_\sigma^\star(y)$, negative log-likelihood
  $\ell(\lambda \mid y)$, posterior quadratic error $D_\lambda(y)$, and Gaussian reference excess
  likelihood $\Psi_{\lambda^\star}(\lambda)$.
* `Papers.arxiv_2609_33008.IsAdmissibleEstimator`, `Papers.arxiv_2609_33008.estimatorMSE`,
  `Papers.arxiv_2609_33008.estimatorSupRisk`, `Papers.arxiv_2609_33008.pointwiseMinimaxRisk`,
  `Papers.arxiv_2609_33008.IsConstrainedMLE`, `Papers.arxiv_2609_33008.mleEstimator`:
  admissible $\Lambda$-valued estimators, mean-squared error, fixed-$P$ minimax risk
  $\mathcal{R}(P; \Lambda)$, and constrained maximum-likelihood estimators.
* `Papers.arxiv_2609_33008.IsLowDimPrior`, `Papers.arxiv_2609_33008.lowDimMinimaxRisk`,
  `Papers.arxiv_2609_33008.IsStrongLogConcavePrior`, `Papers.arxiv_2609_33008.slcMinimaxRisk`:
  structural prior classes $\mathcal{P}_{\mathrm{LD}}(k, R)$ and
  $\mathcal{P}_{\mathrm{SLC}}(\alpha)$ together with their worst-case minimax risks
  $\mathcal{R}^\star_{\mathrm{LD}}$ and $\mathcal{R}^\star_{\mathrm{SLC}}$.
* `Papers.arxiv_2609_33008.signalMean`, `Papers.arxiv_2609_33008.rawNormVarStat`,
  `Papers.arxiv_2609_33008.uncenteredNormVarStat`,
  `Papers.arxiv_2609_33008.centeredNormVarStat`,
  `Papers.arxiv_2609_33008.projectedNormVarEst`,
  `Papers.arxiv_2609_33008.centeredNormEstimator`: raw, uncentered, and $P$-centered norm-based
  variance statistics and the projected precision estimator $\widehat{\lambda}_{\mathrm{norm},P}$.

## Source correspondence

* `arXiv:2609.33008`, `sections/02_background.tex`, `sections/03_main_results.tex`,
  `sections/04_techniques.tex`,
  `appendix/01_preliminaries.tex`,
  `appendix/02_low_intrinsic.tex`, and
  `appendix/03_strong_log_concavity.tex`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_33008

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Parameter intervals and structural scales -/

/-- The compact precision interval $\Lambda = [\lambda_{\min}, \lambda_{\max}]$. -/
def precisionSet (lamMin lamMax : ℝ) : Set ℝ :=
  Icc lamMin lamMax

theorem precisionSet_def (lamMin lamMax : ℝ) :
    precisionSet lamMin lamMax = Icc lamMin lamMax := by
  rfl

@[simp, grind =]
theorem mem_precisionSet_iff {lamMin lamMax lam : ℝ} :
    lam ∈ precisionSet lamMin lamMax ↔ lamMin ≤ lam ∧ lam ≤ lamMax := by
  rfl

/-- Width $\Delta_\Lambda := \lambda_{\max} - \lambda_{\min}$ of the precision interval. -/
def precisionWidth (lamMin lamMax : ℝ) : ℝ :=
  lamMax - lamMin

theorem precisionWidth_def (lamMin lamMax : ℝ) :
    precisionWidth lamMin lamMax = lamMax - lamMin := by
  rfl

@[simp, grind =]
theorem precisionWidth_apply (lamMin lamMax : ℝ) :
    precisionWidth lamMin lamMax = lamMax - lamMin := by
  rfl

/-- The admissible noise-variance interval
$\mathcal{A}_\Lambda = [\lambda_{\max}^{-1}, \lambda_{\min}^{-1}]$. -/
def varianceSet (lamMin lamMax : ℝ) : Set ℝ :=
  Icc lamMax⁻¹ lamMin⁻¹

theorem varianceSet_def (lamMin lamMax : ℝ) :
    varianceSet lamMin lamMax = Icc lamMax⁻¹ lamMin⁻¹ := by
  rfl

@[simp, grind =]
theorem mem_varianceSet_iff {lamMin lamMax a : ℝ} :
    a ∈ varianceSet lamMin lamMax ↔ lamMax⁻¹ ≤ a ∧ a ≤ lamMin⁻¹ := by
  rfl

/-- The covering resolution $r_0 := \sqrt{\lambda_{\min}} / (\lambda_{\max} \sqrt{d})$ at ambient
dimension $d$. -/
def lowDimResolution (d : ℕ) (lamMin lamMax : ℝ) : ℝ :=
  Real.sqrt lamMin / (lamMax * Real.sqrt (d : ℝ))

theorem lowDimResolution_def (d : ℕ) (lamMin lamMax : ℝ) :
    lowDimResolution d lamMin lamMax = Real.sqrt lamMin / (lamMax * Real.sqrt (d : ℝ)) := by
  rfl

@[simp, grind =]
theorem lowDimResolution_apply (d : ℕ) (lamMin lamMax : ℝ) :
    lowDimResolution d lamMin lamMax = Real.sqrt lamMin / (lamMax * Real.sqrt (d : ℝ)) := by
  rfl

/-- Inverse-curvature scale $s_{\alpha, \Lambda} := \alpha^{-1} + \lambda_{\min}^{-1}$ governing
Gaussian-smoothed $\alpha$-strongly log-concave marginals on $\Lambda$. -/
def slcScale (α lamMin : ℝ) : ℝ :=
  α⁻¹ + lamMin⁻¹

theorem slcScale_def (α lamMin : ℝ) :
    slcScale α lamMin = α⁻¹ + lamMin⁻¹ := by
  rfl

@[simp, grind =]
theorem slcScale_apply (α lamMin : ℝ) :
    slcScale α lamMin = α⁻¹ + lamMin⁻¹ := by
  rfl

/-- Minimax rate $\rho_{\alpha, d}(\Lambda) := \min\{\Delta_\Lambda^2, (1 + \alpha^{-1})^2 / d\}$
for $\alpha$-strongly log-concave signal laws on $\mathbb{R}^d$. -/
def slcMinimaxRate (d : ℕ) (α lamMin lamMax : ℝ) : ℝ :=
  min (precisionWidth lamMin lamMax ^ 2) ((1 + α⁻¹) ^ 2 / (d : ℝ))

theorem slcMinimaxRate_def (d : ℕ) (α lamMin lamMax : ℝ) :
    slcMinimaxRate d α lamMin lamMax =
      min (precisionWidth lamMin lamMax ^ 2) ((1 + α⁻¹) ^ 2 / (d : ℝ)) := by
  rfl

@[simp, grind =]
theorem slcMinimaxRate_apply (d : ℕ) (α lamMin lamMax : ℝ) :
    slcMinimaxRate d α lamMin lamMax =
      min ((lamMax - lamMin) ^ 2) ((1 + α⁻¹) ^ 2 / (d : ℝ)) := by
  rfl

/-! ### Additive Gaussian observation model, posterior law, and likelihood -/

/-- Centered isotropic Gaussian noise law $\mathcal{N}(0, \lambda^{-1} I_d)$ on
`EuclideanSpace ℝ (Fin d)` at precision $\lambda$. -/
def noiseLaw (d : ℕ) (lam : ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  multivariateGaussian 0 (lam⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ))

theorem noiseLaw_def (d : ℕ) (lam : ℝ) :
    noiseLaw d lam = multivariateGaussian 0 (lam⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  rfl

/-- Noisy observation marginal $P_\lambda := P * \mathcal{N}(0, \lambda^{-1} I_d)$ at precision
$\lambda$ for a signal law $P$ on `EuclideanSpace ℝ (Fin d)`. -/
def obsLaw {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d))) (lam : ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  P.conv (noiseLaw d lam)

theorem obsLaw_def {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d))) (lam : ℝ) :
    obsLaw P lam = P.conv (noiseLaw d lam) := by
  rfl

/-- Unnormalized Gaussian likelihood kernel $\exp(-\frac{\lambda}{2} \|x - y\|^2)$ on
`EuclideanSpace ℝ (Fin d)`. -/
def posteriorKernel {d : ℕ} (lam : ℝ) (y x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-(lam / 2) * ‖x - y‖ ^ 2)

theorem posteriorKernel_def {d : ℕ} (lam : ℝ) (y x : EuclideanSpace ℝ (Fin d)) :
    posteriorKernel lam y x = Real.exp (-(lam / 2) * ‖x - y‖ ^ 2) := by
  rfl

@[simp, grind =]
theorem posteriorKernel_apply {d : ℕ} (lam : ℝ) (y x : EuclideanSpace ℝ (Fin d)) :
    posteriorKernel lam y x = Real.exp (-(lam / 2) * ‖x - y‖ ^ 2) := by
  rfl

/-- Marginal normalizing integral $\int \exp(-\frac{\lambda}{2} \|x - y\|^2) \, P(dx)$ for the
posterior distribution of $X$ given $Y = y$ at precision $\lambda$. -/
def posteriorPartition {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d))) (lam : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ x, posteriorKernel lam y x ∂P

theorem posteriorPartition_def {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d))) (lam : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    posteriorPartition P lam y = ∫ x, Real.exp (-(lam / 2) * ‖x - y‖ ^ 2) ∂P := by
  rfl

/-- Lebesgue density
$p_\lambda(y) = (\frac{\lambda}{2\pi})^{d/2} \int e^{-\frac{\lambda}{2}\|x-y\|^2} \, P(dx)$ of the
noisy observation law $P_\lambda$. -/
def obsDensity {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d))) (lam : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (lam / (2 * Real.pi)) ^ ((d : ℝ) / 2) * posteriorPartition P lam y

theorem obsDensity_def {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d))) (lam : ℝ) :
    obsDensity P lam = fun y ↦
      (lam / (2 * Real.pi)) ^ ((d : ℝ) / 2) *
        ∫ x, Real.exp (-(lam / 2) * ‖x - y‖ ^ 2) ∂P := by
  rfl

@[simp, grind =]
theorem obsDensity_apply {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d))) (lam : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    obsDensity P lam y =
      (lam / (2 * Real.pi)) ^ ((d : ℝ) / 2) * posteriorPartition P lam y := by
  rfl

/-- Posterior distribution $q_\lambda(dx \mid y)$ of the signal $X \sim P$ conditioned on observing
$Y = y$ at noise precision $\lambda$. -/
def posteriorLaw {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d))) (lam : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : Measure (EuclideanSpace ℝ (Fin d)) :=
  P.withDensity fun x ↦
    ENNReal.ofReal ((posteriorPartition P lam y)⁻¹ * posteriorKernel lam y x)

theorem posteriorLaw_def {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d))) (lam : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    posteriorLaw P lam y = P.withDensity fun x ↦
      ENNReal.ofReal ((posteriorPartition P lam y)⁻¹ * posteriorKernel lam y x) := by
  rfl

/-- Noise-conditioned Bayes denoiser $f_\sigma^\star(y) := \mathbb{E}[X \mid Y_\sigma = y]$ at
noise standard deviation $\sigma > 0$ (precision $\lambda = \sigma^{-2}$). -/
def bayesDenoiser {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d))) (σ : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∫ x, x ∂(posteriorLaw P (σ ^ (-2 : ℝ)) y)

theorem bayesDenoiser_def {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d))) (σ : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    bayesDenoiser P σ y = ∫ x, x ∂(posteriorLaw P (σ ^ (-2 : ℝ)) y) := by
  rfl

/-- Negative marginal log-likelihood $\ell(\lambda \mid y) := -\log p_\lambda(y)$. -/
def negLogLikelihood {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d))) (lam : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -Real.log (obsDensity P lam y)

theorem negLogLikelihood_def {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d))) (lam : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    negLogLikelihood P lam y = -Real.log (obsDensity P lam y) := by
  rfl

@[simp, grind =]
theorem negLogLikelihood_apply {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d))) (lam : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    negLogLikelihood P lam y = -Real.log (obsDensity P lam y) := by
  rfl

/-- Posterior quadratic error $D_\lambda(y) := \mathbb{E}_{q_\lambda(\cdot \mid y)} \|X - y\|^2$. -/
def posteriorQuadError {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d))) (lam : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ x, ‖x - y‖ ^ 2 ∂(posteriorLaw P lam y)

theorem posteriorQuadError_def {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d))) (lam : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    posteriorQuadError P lam y = ∫ x, ‖x - y‖ ^ 2 ∂(posteriorLaw P lam y) := by
  rfl

/-- Gaussian reference excess negative log-likelihood
$\Psi_{\lambda^\star}(\lambda) := \frac{d}{2}(\frac{\lambda}{\lambda^\star} - 1
- \log \frac{\lambda}{\lambda^\star})$. -/
def gaussianExcessLikelihood (d : ℕ) (lamStar lam : ℝ) : ℝ :=
  ((d : ℝ) / 2) * (lam / lamStar - 1 - Real.log (lam / lamStar))

theorem gaussianExcessLikelihood_def (d : ℕ) (lamStar lam : ℝ) :
    gaussianExcessLikelihood d lamStar lam =
      ((d : ℝ) / 2) * (lam / lamStar - 1 - Real.log (lam / lamStar)) := by
  rfl

@[simp, grind =]
theorem gaussianExcessLikelihood_apply (d : ℕ) (lamStar lam : ℝ) :
    gaussianExcessLikelihood d lamStar lam =
      ((d : ℝ) / 2) * (lam / lamStar - 1 - Real.log (lam / lamStar)) := by
  rfl

/-! ### Estimators, minimax risks, and constrained MLE -/

/-- A Borel-measurable precision estimator taking values in $\Lambda = [\lambda_{\min},
\lambda_{\max}]$. -/
def IsAdmissibleEstimator {d : ℕ} (lamMin lamMax : ℝ)
    (est : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  Measurable est ∧ ∀ y, est y ∈ precisionSet lamMin lamMax

theorem isAdmissibleEstimator_def {d : ℕ} (lamMin lamMax : ℝ)
    (est : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsAdmissibleEstimator lamMin lamMax est =
      (Measurable est ∧ ∀ y, est y ∈ precisionSet lamMin lamMax) := by
  rfl

@[simp, grind =]
theorem isAdmissibleEstimator_iff {d : ℕ} {lamMin lamMax : ℝ}
    {est : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsAdmissibleEstimator lamMin lamMax est ↔
      Measurable est ∧ ∀ y, lamMin ≤ est y ∧ est y ≤ lamMax := by
  rfl

/-- Mean-squared error $\mathbb{E}_{\lambda, P}[(\widehat{\lambda}(Y) - \lambda)^2]$ of an estimator
$\widehat{\lambda}$ at signal law $P$ and true precision $\lambda$. -/
def estimatorMSE {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d))) (lam : ℝ)
    (est : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ y, (est y - lam) ^ 2 ∂(obsLaw P lam)

theorem estimatorMSE_def {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d))) (lam : ℝ)
    (est : EuclideanSpace ℝ (Fin d) → ℝ) :
    estimatorMSE P lam est = ∫ y, (est y - lam) ^ 2 ∂(obsLaw P lam) := by
  rfl

/-- Worst-case mean-squared error $\sup_{\lambda \in \Lambda}
\mathbb{E}_{\lambda, P}[(\widehat{\lambda}(Y) - \lambda)^2]$ of an estimator $\widehat{\lambda}$
over $\Lambda = [\lambda_{\min}, \lambda_{\max}]$. -/
def estimatorSupRisk {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d))) (lamMin lamMax : ℝ)
    (est : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  sSup ((fun lam ↦ estimatorMSE P lam est) '' precisionSet lamMin lamMax)

theorem estimatorSupRisk_def {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d))) (lamMin lamMax : ℝ)
    (est : EuclideanSpace ℝ (Fin d) → ℝ) :
    estimatorSupRisk P lamMin lamMax est =
      sSup ((fun lam ↦ estimatorMSE P lam est) '' precisionSet lamMin lamMax) := by
  rfl

/-- Fixed-$P$ minimax risk $\mathcal{R}(P; \Lambda) := \inf_{\widehat{\lambda}_P}
\sup_{\lambda \in \Lambda} \mathbb{E}_{\lambda, P}[(\widehat{\lambda}_P(Y) - \lambda)^2]$ over
admissible $\Lambda$-valued Borel estimators $\widehat{\lambda}_P : \mathbb{R}^d \to \Lambda$. -/
def pointwiseMinimaxRisk {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    (lamMin lamMax : ℝ) : ℝ :=
  sInf ((estimatorSupRisk P lamMin lamMax) '' {est | IsAdmissibleEstimator lamMin lamMax est})

theorem pointwiseMinimaxRisk_def {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    (lamMin lamMax : ℝ) :
    pointwiseMinimaxRisk P lamMin lamMax =
      sInf ((estimatorSupRisk P lamMin lamMax) ''
        {est | IsAdmissibleEstimator lamMin lamMax est}) := by
  rfl

/-- Predicate characterizing constrained maximum-likelihood estimators
$\widehat{\lambda}_{\mathrm{MLE}, P}(y) \in \arg\min_{\lambda \in \Lambda} \ell(\lambda \mid y)$
that are admissible Borel maps into $\Lambda$. -/
def IsConstrainedMLE {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d))) (lamMin lamMax : ℝ)
    (est : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  IsAdmissibleEstimator lamMin lamMax est ∧
    ∀ y, ∀ lam ∈ precisionSet lamMin lamMax,
      negLogLikelihood P (est y) y ≤ negLogLikelihood P lam y

theorem isConstrainedMLE_def {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d))) (lamMin lamMax : ℝ)
    (est : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsConstrainedMLE P lamMin lamMax est =
      (IsAdmissibleEstimator lamMin lamMax est ∧
        ∀ y, ∀ lam ∈ precisionSet lamMin lamMax,
          negLogLikelihood P (est y) y ≤ negLogLikelihood P lam y) := by
  rfl

@[simp, grind =]
theorem isConstrainedMLE_iff {d : ℕ} {P : Measure (EuclideanSpace ℝ (Fin d))} {lamMin lamMax : ℝ}
    {est : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsConstrainedMLE P lamMin lamMax est ↔
      IsAdmissibleEstimator lamMin lamMax est ∧
        ∀ y, ∀ lam ∈ precisionSet lamMin lamMax,
          negLogLikelihood P (est y) y ≤ negLogLikelihood P lam y := by
  rfl

/-- Canonical constrained maximum-likelihood estimator $\widehat{\lambda}_{\mathrm{MLE}, P}(y)$,
defined as the smallest minimizer of $\lambda \mapsto \ell(\lambda \mid y)$ on the compact interval
$\Lambda = [\lambda_{\min}, \lambda_{\max}]$. -/
def mleEstimator {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d))) (lamMin lamMax : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sInf {lam ∈ precisionSet lamMin lamMax |
    ∀ u ∈ precisionSet lamMin lamMax, negLogLikelihood P lam y ≤ negLogLikelihood P u y}

theorem mleEstimator_def {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d))) (lamMin lamMax : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    mleEstimator P lamMin lamMax y =
      sInf {lam ∈ precisionSet lamMin lamMax |
        ∀ u ∈ precisionSet lamMin lamMax, negLogLikelihood P lam y ≤ negLogLikelihood P u y} := by
  rfl

/-! ### Structural prior classes and worst-case minimax risks -/

/-- The low-intrinsic-dimensionality signal class $\mathcal{P}_{\mathrm{LD}}(k, R)$ on
`EuclideanSpace ℝ (Fin d)`: Borel probability measures $P$ supported inside the closed Euclidean
ball $\overline{B}(0, R)$ whose support has finite internal Euclidean covering number $N =
N(\mathrm{supp}(P), r_0)$ at scale $r_0 = \sqrt{\lambda_{\min}} / (\lambda_{\max} \sqrt{d})$
satisfying $1 + \log N \le k$. -/
def IsLowDimPrior {d : ℕ} (lamMin lamMax k R : ℝ)
    (P : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsProbabilityMeasure P ∧
    P.support ⊆ Metric.closedBall 0 R ∧
    Metric.coveringNumber (Real.toNNReal (lowDimResolution d lamMin lamMax)) P.support ≠ ⊤ ∧
    1 + Real.log
      (((Metric.coveringNumber (Real.toNNReal (lowDimResolution d lamMin lamMax))
        P.support).toNat : ℕ) : ℝ) ≤ k

theorem isLowDimPrior_def {d : ℕ} (lamMin lamMax k R : ℝ)
    (P : Measure (EuclideanSpace ℝ (Fin d))) :
    IsLowDimPrior lamMin lamMax k R P =
      (IsProbabilityMeasure P ∧
        P.support ⊆ Metric.closedBall 0 R ∧
        Metric.coveringNumber (Real.toNNReal (lowDimResolution d lamMin lamMax)) P.support ≠ ⊤ ∧
        1 + Real.log
          (((Metric.coveringNumber (Real.toNNReal (lowDimResolution d lamMin lamMax))
            P.support).toNat : ℕ) : ℝ) ≤ k) := by
  rfl

/-- Minimax risk $\mathcal{R}^\star_{\mathrm{LD}}(d, k, R; \Lambda) :=
\sup_{P \in \mathcal{P}_{\mathrm{LD}}(k, R)} \mathcal{R}(P; \Lambda)$ over the low-dimensional
signal class. -/
def lowDimMinimaxRisk (d : ℕ) (k R lamMin lamMax : ℝ) : ℝ :=
  sSup ((fun P ↦ pointwiseMinimaxRisk P lamMin lamMax) ''
    {P : Measure (EuclideanSpace ℝ (Fin d)) | IsLowDimPrior lamMin lamMax k R P})

theorem lowDimMinimaxRisk_def (d : ℕ) (k R lamMin lamMax : ℝ) :
    lowDimMinimaxRisk d k R lamMin lamMax =
      sSup ((fun P ↦ pointwiseMinimaxRisk P lamMin lamMax) ''
        {P : Measure (EuclideanSpace ℝ (Fin d)) | IsLowDimPrior lamMin lamMax k R P}) := by
  rfl

/-- The $\alpha$-strongly log-concave signal class $\mathcal{P}_{\mathrm{SLC}}(\alpha)$ on
`EuclideanSpace ℝ (Fin d)`: laws $P(dx) = Z_V^{-1} e^{-V(x)} dx$
(`MeasureTheory.logConcaveMeasure V`) associated with a $C^2$ potential
$V : \mathbb{R}^d \to \mathbb{R}$ satisfying the uniform Hessian lower bound
$D^2 V(x)(v, v) \ge \alpha \|v\|^2$ for all $x, v \in \mathbb{R}^d$. -/
def IsStrongLogConcavePrior {d : ℕ} (α : ℝ)
    (P : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ V : EuclideanSpace ℝ (Fin d) → ℝ,
    ContDiff ℝ 2 V ∧
      (∀ x v : EuclideanSpace ℝ (Fin d), α * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ V) x v v) ∧
      P = MeasureTheory.logConcaveMeasure V

theorem isStrongLogConcavePrior_def {d : ℕ} (α : ℝ)
    (P : Measure (EuclideanSpace ℝ (Fin d))) :
    IsStrongLogConcavePrior α P =
      ∃ V : EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiff ℝ 2 V ∧
          (∀ x v : EuclideanSpace ℝ (Fin d), α * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ V) x v v) ∧
          P = MeasureTheory.logConcaveMeasure V := by
  rfl

@[simp, grind =]
theorem isStrongLogConcavePrior_iff {d : ℕ} {α : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin d))} :
    IsStrongLogConcavePrior α P ↔
      ∃ V : EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiff ℝ 2 V ∧
          (∀ x v : EuclideanSpace ℝ (Fin d), α * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ V) x v v) ∧
          P = MeasureTheory.logConcaveMeasure V := by
  rfl

/-- Minimax risk $\mathcal{R}^\star_{\mathrm{SLC}}(d, \alpha; \Lambda) :=
\sup_{P \in \mathcal{P}_{\mathrm{SLC}}(\alpha)} \mathcal{R}(P; \Lambda)$ over $\alpha$-strongly
log-concave signal laws. -/
def slcMinimaxRisk (d : ℕ) (α lamMin lamMax : ℝ) : ℝ :=
  sSup ((fun P ↦ pointwiseMinimaxRisk P lamMin lamMax) ''
    {P : Measure (EuclideanSpace ℝ (Fin d)) | IsStrongLogConcavePrior α P})

theorem slcMinimaxRisk_def (d : ℕ) (α lamMin lamMax : ℝ) :
    slcMinimaxRisk d α lamMin lamMax =
      sSup ((fun P ↦ pointwiseMinimaxRisk P lamMin lamMax) ''
        {P : Measure (EuclideanSpace ℝ (Fin d)) | IsStrongLogConcavePrior α P}) := by
  rfl

/-! ### Norm-based variance statistics and the $P$-centered norm estimator -/

/-- Mean vector $\mu_P := \mathbb{E}_P[X]$ of a signal distribution $P$ on
`EuclideanSpace ℝ (Fin d)`. -/
def signalMean {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d))) : EuclideanSpace ℝ (Fin d) :=
  ∫ x, x ∂P

theorem signalMean_def {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d))) :
    signalMean P = ∫ x, x ∂P := by
  rfl

/-- Raw squared-norm variance statistic $\widetilde{a}_{\mathrm{raw}}(y) := \|y\|^2 / d$. -/
def rawNormVarStat {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖y‖ ^ 2 / (d : ℝ)

theorem rawNormVarStat_def {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) :
    rawNormVarStat y = ‖y‖ ^ 2 / (d : ℝ) := by
  rfl

@[simp, grind =]
theorem rawNormVarStat_apply {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) :
    rawNormVarStat y = ‖y‖ ^ 2 / (d : ℝ) := by
  rfl

/-- Uncentered energy-corrected norm statistic
$\widetilde{a}_P(y) := (\|y\|^2 - \mathbb{E}_P\|X\|^2) / d$. -/
def uncenteredNormVarStat {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (‖y‖ ^ 2 - ∫ x, ‖x‖ ^ 2 ∂P) / (d : ℝ)

theorem uncenteredNormVarStat_def {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    (y : EuclideanSpace ℝ (Fin d)) :
    uncenteredNormVarStat P y = (‖y‖ ^ 2 - ∫ x, ‖x‖ ^ 2 ∂P) / (d : ℝ) := by
  rfl

@[simp, grind =]
theorem uncenteredNormVarStat_apply {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    (y : EuclideanSpace ℝ (Fin d)) :
    uncenteredNormVarStat P y = (‖y‖ ^ 2 - ∫ x, ‖x‖ ^ 2 ∂P) / (d : ℝ) := by
  rfl

/-- $P$-centered norm variance statistic
$\widetilde{a}_P(y) := (\|y - \mu_P\|^2 - \mathbb{E}_P\|X - \mu_P\|^2) / d$. -/
def centeredNormVarStat {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (‖y - signalMean P‖ ^ 2 - ∫ x, ‖x - signalMean P‖ ^ 2 ∂P) / (d : ℝ)

theorem centeredNormVarStat_def {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    (y : EuclideanSpace ℝ (Fin d)) :
    centeredNormVarStat P y =
      (‖y - signalMean P‖ ^ 2 - ∫ x, ‖x - signalMean P‖ ^ 2 ∂P) / (d : ℝ) := by
  rfl

@[simp, grind =]
theorem centeredNormVarStat_apply {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    (y : EuclideanSpace ℝ (Fin d)) :
    centeredNormVarStat P y =
      (‖y - signalMean P‖ ^ 2 - ∫ x, ‖x - signalMean P‖ ^ 2 ∂P) / (d : ℝ) := by
  rfl

/-- Euclidean projection $\widehat{a}_P(y) := \Pi_{\mathcal{A}_\Lambda}(\widetilde{a}_P(y))$ of the
$P$-centered norm variance statistic onto $\mathcal{A}_\Lambda = [\lambda_{\max}^{-1},
\lambda_{\min}^{-1}]$. -/
def projectedNormVarEst {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d))) (lamMin lamMax : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  max lamMax⁻¹ (min lamMin⁻¹ (centeredNormVarStat P y))

theorem projectedNormVarEst_def {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    (lamMin lamMax : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    projectedNormVarEst P lamMin lamMax y =
      max lamMax⁻¹ (min lamMin⁻¹ (centeredNormVarStat P y)) := by
  rfl

@[simp, grind =]
theorem projectedNormVarEst_apply {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    (lamMin lamMax : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    projectedNormVarEst P lamMin lamMax y =
      max lamMax⁻¹ (min lamMin⁻¹ (centeredNormVarStat P y)) := by
  rfl

/-- The $P$-centered norm precision estimator
$\widehat{\lambda}_{\mathrm{norm}, P}(y) := \widehat{a}_P(y)^{-1}$. -/
def centeredNormEstimator {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d))) (lamMin lamMax : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (projectedNormVarEst P lamMin lamMax y)⁻¹

theorem centeredNormEstimator_def {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    (lamMin lamMax : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    centeredNormEstimator P lamMin lamMax y = (projectedNormVarEst P lamMin lamMax y)⁻¹ := by
  rfl

@[simp, grind =]
theorem centeredNormEstimator_apply {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    (lamMin lamMax : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    centeredNormEstimator P lamMin lamMax y =
      (max lamMax⁻¹ (min lamMin⁻¹ (centeredNormVarStat P y)))⁻¹ := by
  rfl

/-! ### Basic interval and covering-complexity API lemmas -/

/-- Equivalent natural-number witness characterization of `IsLowDimPrior`, avoiding `ℕ∞.toNat`
junk values. -/
theorem isLowDimPrior_iff_exists_nat {d : ℕ} {lamMin lamMax k R : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin d))} :
    IsLowDimPrior lamMin lamMax k R P ↔
      IsProbabilityMeasure P ∧
        P.support ⊆ Metric.closedBall 0 R ∧
        ∃ n : ℕ,
          Metric.coveringNumber (Real.toNNReal (lowDimResolution d lamMin lamMax)) P.support ≤ n ∧
          1 + Real.log (n : ℝ) ≤ k := by
  rw [isLowDimPrior_def]
  refine and_congr_right fun hP ↦ and_congr_right fun _ ↦ ?_
  set N := Metric.coveringNumber (Real.toNNReal (lowDimResolution d lamMin lamMax)) P.support
  constructor
  · rintro ⟨hN, hlog⟩
    refine ⟨N.toNat, ?_, hlog⟩
    exact le_of_eq (ENat.natCast_toNat hN).symm
  · rintro ⟨n, hn, hlog⟩
    have hN : N ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top n) hn
    refine ⟨hN, ?_⟩
    have hpos_supp : P.support.Nonempty := by
      by_contra h_empty
      rw [not_nonempty_iff_eq_empty] at h_empty
      have h1 : P P.supportᶜ = 0 := Measure.measure_compl_support
      rw [h_empty, compl_empty, hP.measure_univ] at h1
      exact one_ne_zero h1
    have hN_pos : 0 < N := Metric.coveringNumber_pos_iff.mpr hpos_supp
    have htoNat_pos : 0 < N.toNat := by
      by_contra h0
      push Not at h0
      have h0' : N.toNat = 0 := Nat.le_zero.mp h0
      have : N = 0 := by rw [← ENat.natCast_toNat hN, h0']; rfl
      exact hN_pos.ne' this
    have hle_nat : N.toNat ≤ n := by
      rw [← ENat.natCast_le_natCast, ENat.natCast_toNat hN]
      exact hn
    have hlog_mono : Real.log ((N.toNat : ℕ) : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr htoNat_pos) (Nat.cast_le.mpr hle_nat)
    linarith

/-- If $0 < \lambda_{\min} \le \lambda_{\max}$, projecting any real value onto
$[\lambda_{\max}^{-1}, \lambda_{\min}^{-1}]$ and inverting lands in
$\Lambda = [\lambda_{\min}, \lambda_{\max}]$. -/
theorem centeredNormEstimator_mem_precisionSet {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    {lamMin lamMax : ℝ} (hmin : 0 < lamMin) (hle : lamMin ≤ lamMax)
    (y : EuclideanSpace ℝ (Fin d)) :
    centeredNormEstimator P lamMin lamMax y ∈ precisionSet lamMin lamMax := by
  have hmax : 0 < lamMax := hmin.trans_le hle
  have ha_ge : lamMax⁻¹ ≤ projectedNormVarEst P lamMin lamMax y := le_max_left _ _
  have ha_le : projectedNormVarEst P lamMin lamMax y ≤ lamMin⁻¹ :=
    max_le (inv_anti₀ hmin hle) (min_le_left _ _)
  have ha_pos : 0 < projectedNormVarEst P lamMin lamMax y :=
    (inv_pos.mpr hmax).trans_le ha_ge
  rw [mem_precisionSet_iff, centeredNormEstimator_def]
  exact ⟨by simpa using inv_anti₀ ha_pos ha_le,
    by simpa using inv_anti₀ (inv_pos.mpr hmax) ha_ge⟩

/-- The $P$-centered norm estimator is an admissible $\Lambda$-valued Borel estimator whenever
$0 < \lambda_{\min} \le \lambda_{\max}$. -/
theorem isAdmissibleEstimator_centeredNormEstimator {d : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) {lamMin lamMax : ℝ}
    (hmin : 0 < lamMin) (hle : lamMin ≤ lamMax) :
    IsAdmissibleEstimator lamMin lamMax (centeredNormEstimator P lamMin lamMax) := by
  refine ⟨?_, centeredNormEstimator_mem_precisionSet P hmin hle⟩
  unfold centeredNormEstimator projectedNormVarEst centeredNormVarStat
  fun_prop

end Papers.arxiv_2609_33008

end
