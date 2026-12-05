module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leighton P. Barnes and Alex Dytso,
   "Sub-Gaussian Concentration and Entropic Normality of the Maximum Likelihood Estimator",
   arXiv:2605.07107v4, https://arxiv.org/abs/2605.07107v4.
   Original paper copyright (c) 2026 the author(s), licensed under Creative Commons Attribution 4.0
   International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Euclidean
public import PaperLib.InformationTheory.KullbackLeibler.GreedyMixture
public import Papers.arxiv_2605_07107.SubgaussianBridge
public import TauCeti.Probability.Moments.SubExponential

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Probability.Moments.SubGaussian.SubExponential

/-!
# Problem Definition, Likelihood Score Regularity, and Sub-Gaussian Envelope Conditions for the MLE

Formalizes the statistical setup, maximum likelihood estimator (MLE) objective, score function,
Fisher information, density relative entropy (Kullback–Leibler divergence), Gaussian smoothing
operators, and the regularity conditions from Sections I and II of Barnes and Dytso,
*Sub-Gaussian Concentration and Entropic Normality of the Maximum Likelihood Estimator*.

## Main declarations

* `Papers.arxiv_2605_07107.stdNormalPDF`, `Papers.arxiv_2605_07107.densityKLDiv`,
  `Papers.arxiv_2605_07107.IsProbabilityDensity`,
  `Papers.arxiv_2605_07107.densityKLDiv_stdNormalPDF_eq`: standard normal density $\phi$, density
  KL divergence $D(W \| V) = \int_{\mathbb{R}} f_W(x) \log(f_W(x) / f_V(x))\,dx$, probability
  density predicate, and the expansion of $D(p \| \phi)$ into differential negative entropy and
  second moment.
* `Papers.arxiv_2605_07107.normLogLikelihood`,
  `Papers.arxiv_2605_07107.expectedLogLikelihood`, `Papers.arxiv_2605_07107.IsMLEOn`,
  `Papers.arxiv_2605_07107.exists_maximizer_normLogLikelihood`: empirical normalized
  log-likelihood $L_n(\theta) = \frac{1}{n} \sum_{i=1}^n \log f(X_i \mid \theta)$, population
  log-likelihood $L(\theta) = \mathbb{E}_{\theta_0}[\log f(X \mid \theta)]$, compact-domain MLE
  characterization $\widehat{\theta}_n \in \arg\max_{\theta \in K} L_n(\theta)$, and existence of
  maximizers on compact parameter domains.
* `Papers.arxiv_2605_07107.scoreFun`, `Papers.arxiv_2605_07107.scoreDerivFun`,
  `Papers.arxiv_2605_07107.empScore`, `Papers.arxiv_2605_07107.empScoreDeriv`,
  `Papers.arxiv_2605_07107.deriv_normLogLikelihood_eq_zero_of_isMLEOn`,
  `Papers.arxiv_2605_07107.empScore_eq_zero_of_isMLEOn`: score function
  $s_\theta(x) = \frac{\partial}{\partial \theta} \log f(x \mid \theta)$, score derivative
  $s'_\theta(x)$, empirical score $L'_n(\theta)$ and its derivative $L''_n(\theta)$, and the
  interior critical-point equation $L'_n(\widehat{\theta}_n) = 0$.
* `Papers.arxiv_2605_07107.modelFisherInfo`, `Papers.arxiv_2605_07107.normalizedMLEError`,
  `Papers.arxiv_2605_07107.smoothedEstimator`, `Papers.arxiv_2605_07107.smoothedDensity`,
  `Papers.arxiv_2605_07107.smoothedDensity_le_inv_sqrt_two_pi_mul`: Fisher information
  $I_X(\theta_0) = -\mathbb{E}_{X \mid \theta_0}[s'_{\theta_0}(X)]$, normalized estimation error
  $Z_n = \sqrt{I_X(\theta_0) n}(\widehat{\theta}_n - \theta_0)$, Gaussian-smoothed estimator
  $\widetilde{Z}_n = \sqrt{1 - \varepsilon}\,Z_n + \sqrt{\varepsilon}\,Z$, convolved density
  $\widetilde{p}_n$, and its uniform upper bound $(2\pi\varepsilon)^{-1/2}$.
* `Papers.arxiv_2605_07107.HasSubGaussianLogLikLipschitz`,
  `Papers.arxiv_2605_07107.HasSubGaussianLogLikLipschitz.isSubgaussianMomentBounded_scoreFun`,
  `Papers.arxiv_2605_07107.HasSubExponentialScoreDerivLipschitz`,
  `Papers.arxiv_2605_07107.HasUniformBoundedFisherInfo`,
  `Papers.arxiv_2605_07107.HasUniformBoundedDensityDeriv`,
  `Papers.arxiv_2605_07107.HasSmoothNormalizedDensity`,
  `Papers.arxiv_2605_07107.IsUniformSubGaussianSeq`: sub-Gaussian log-likelihood Lipschitz
  envelope, sub-Gaussianity of the score function, sub-exponential control of the score derivative,
  density Fisher-information and derivative smoothness conditions, and uniform $O(1)$ sub-Gaussian
  moment bounds.

## Source correspondence

* Section I (`ITW_v3_extended.tex`, lines 260–266): `Papers.arxiv_2605_07107.stdNormalPDF`,
  `Papers.arxiv_2605_07107.densityKLDiv`.
* Section II (`ITW_v3_extended.tex`, lines 270–305):
  `Papers.arxiv_2605_07107.normLogLikelihood`, `Papers.arxiv_2605_07107.IsMLEOn`,
  `Papers.arxiv_2605_07107.deriv_normLogLikelihood_eq_zero_of_isMLEOn`,
  `Papers.arxiv_2605_07107.normalizedMLEError`, `Papers.arxiv_2605_07107.modelFisherInfo`,
  `Papers.arxiv_2605_07107.scoreFun`.
* Subsection II-A (`ITW_v3_extended.tex`, lines 307–358):
  `Papers.arxiv_2605_07107.HasSubGaussianLogLikLipschitz`,
  `Papers.arxiv_2605_07107.abs_log_sub_log_le_of_abs_scoreFun_le` and
  `Papers.arxiv_2605_07107.HasSubGaussianLogLikLipschitz.isSubgaussianMomentBounded_scoreFun`,
  `Papers.arxiv_2605_07107.HasSubExponentialScoreDerivLipschitz`,
  `Papers.arxiv_2605_07107.HasUniformBoundedFisherInfo`,
  `Papers.arxiv_2605_07107.HasUniformBoundedDensityDeriv`, and
  `Papers.arxiv_2605_07107.HasSmoothNormalizedDensity`.
* Subsection II-B and Section V-B (`ITW_v3_extended.tex`, lines 362–365, 698–701):
  `Papers.arxiv_2605_07107.smoothedEstimator`, `Papers.arxiv_2605_07107.smoothedDensity`,
  `Papers.arxiv_2605_07107.smoothedDensity_le_inv_sqrt_two_pi_mul`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2605_07107

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### 1. Standard Normal Density and Density KL Divergence -/

/-- The standard normal probability density function
$\phi(z) = (2\pi)^{-1/2} \exp(-z^2 / 2)$ on $\mathbb{R}$. -/
noncomputable def stdNormalPDF (z : ℝ) : ℝ :=
  ProbabilityTheory.gaussianPDFReal 0 1 z

/-- Definitional unfolding of `Papers.arxiv_2605_07107.stdNormalPDF`. -/
theorem stdNormalPDF_def (z : ℝ) :
    stdNormalPDF z = ProbabilityTheory.gaussianPDFReal 0 1 z := rfl

/-- Evaluation of `Papers.arxiv_2605_07107.stdNormalPDF` at `z`. -/
@[simp, grind =]
theorem stdNormalPDF_apply (z : ℝ) :
    stdNormalPDF z = ProbabilityTheory.gaussianPDFReal 0 1 z := rfl

/-- The standard normal density is strictly positive everywhere on $\mathbb{R}$. -/
theorem stdNormalPDF_pos (z : ℝ) : 0 < stdNormalPDF z :=
  ProbabilityTheory.gaussianPDFReal_pos 0 1 z one_ne_zero

/-- The standard normal density is nonnegative everywhere on $\mathbb{R}$. -/
theorem stdNormalPDF_nonneg (z : ℝ) : 0 ≤ stdNormalPDF z :=
  (stdNormalPDF_pos z).le

/-- The standard normal density is integrable with respect to Lebesgue measure on $\mathbb{R}$. -/
theorem integrable_stdNormalPDF : Integrable stdNormalPDF volume := by
  have h_eq : stdNormalPDF = fun z ↦ (ProbabilityTheory.gaussianPDF 0 1 z).toReal := by
    ext z
    simp [stdNormalPDF, ProbabilityTheory.gaussianPDF,
      ENNReal.toReal_ofReal (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 z)]
  rw [h_eq]
  exact integrable_toReal_of_lintegral_ne_top
    (ProbabilityTheory.measurable_gaussianPDF 0 1).aemeasurable
    (by simp [ProbabilityTheory.lintegral_gaussianPDF_eq_one 0 one_ne_zero])

/-- The Lebesgue integral of the standard normal density over $\mathbb{R}$ equals $1$. -/
theorem integral_stdNormalPDF_eq_one : ∫ z : ℝ, stdNormalPDF z = 1 :=
  ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 one_ne_zero

/-- Pointwise logarithm of the standard normal density:
$\log \phi(z) = -\frac{1}{2} \log(2\pi) - \frac{z^2}{2}$. -/
theorem log_stdNormalPDF (z : ℝ) :
    Real.log (stdNormalPDF z) = -(1 / 2) * Real.log (2 * Real.pi) - z ^ 2 / 2 := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have hsqrt : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr hpi
  rw [stdNormalPDF_apply, ProbabilityTheory.gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  rw [Real.log_mul (inv_ne_zero hsqrt.ne') (Real.exp_ne_zero _),
    Real.log_inv, Real.log_sqrt hpi.le, Real.log_exp]
  ring

/-- Pointwise reciprocal of the standard normal density:
$\phi(z)^{-1} = \sqrt{2\pi} \exp(z^2 / 2)$. -/
theorem inv_stdNormalPDF (z : ℝ) :
    (stdNormalPDF z)⁻¹ = Real.sqrt (2 * Real.pi) * Real.exp (z ^ 2 / 2) := by
  rw [stdNormalPDF_apply, ProbabilityTheory.gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero, mul_inv, inv_inv, ← Real.exp_neg]
  congr 2
  ring

/-- Relative entropy (Kullback–Leibler divergence) between two real probability densities
$f_W$ and $f_V$, defined by $D(W \| V) = \int_{\mathbb{R}} f_W(x) \log(f_W(x) / f_V(x))\,dx$. -/
noncomputable abbrev densityKLDiv (f_W f_V : ℝ → ℝ) : ℝ :=
  InformationTheory.densityKLDiv volume f_W f_V

/-- Definitional unfolding of `Papers.arxiv_2605_07107.densityKLDiv`. -/
theorem densityKLDiv_def (f_W f_V : ℝ → ℝ) :
    densityKLDiv f_W f_V = ∫ x : ℝ, f_W x * Real.log (f_W x / f_V x) :=
  InformationTheory.densityKLDiv_def volume f_W f_V

/-- The density KL divergence of any density $f$ with itself is zero. -/
theorem densityKLDiv_self (f : ℝ → ℝ) : densityKLDiv f f = 0 :=
  InformationTheory.densityKLDiv_self volume f

/-- A real-valued function $p : \mathbb{R} \to \mathbb{R}$ is a probability density with respect
to Lebesgue measure if it is everywhere nonnegative, integrable, and integrates to $1$. -/
abbrev IsProbabilityDensity (p : ℝ → ℝ) : Prop :=
  InformationTheory.IsProbabilityDensity p

/-- Definitional unfolding of `Papers.arxiv_2605_07107.IsProbabilityDensity`. -/
theorem isProbabilityDensity_def (p : ℝ → ℝ) :
    IsProbabilityDensity p = ((∀ z, 0 ≤ p z) ∧ Integrable p volume ∧ ∫ z, p z = 1) :=
  propext (InformationTheory.isProbabilityDensity_def p)

/-- Characterization of `Papers.arxiv_2605_07107.IsProbabilityDensity`. -/
theorem isProbabilityDensity_iff (p : ℝ → ℝ) :
    IsProbabilityDensity p ↔ (∀ z, 0 ≤ p z) ∧ Integrable p volume ∧ ∫ z, p z = 1 :=
  InformationTheory.isProbabilityDensity_iff

/-- The standard normal density `stdNormalPDF` is a probability density on $\mathbb{R}$. -/
theorem isProbabilityDensity_stdNormalPDF : IsProbabilityDensity stdNormalPDF :=
  ⟨stdNormalPDF_nonneg, integrable_stdNormalPDF, integral_stdNormalPDF_eq_one⟩

/-- Any probability density $p$ induces a probability measure `volume.withDensity (ofReal ∘ p)`
on $\mathbb{R}$. -/
theorem isProbabilityMeasure_withDensity_of_isProbabilityDensity {p : ℝ → ℝ}
    (hp : IsProbabilityDensity p) :
    IsProbabilityMeasure (volume.withDensity (fun z ↦ ENNReal.ofReal (p z))) :=
  hp.isProbabilityMeasure_withDensity

/-- Decomposition of the relative entropy $D(p \| \phi)$ from a probability density $p$ to the
standard normal density $\phi$:
$$D(p \| \phi) = \int_{\mathbb{R}} p(z)\log p(z)\,dz + \frac{1}{2}\log(2\pi)
  + \frac{1}{2}\int_{\mathbb{R}} z^2 p(z)\,dz.$$ -/
theorem densityKLDiv_stdNormalPDF_eq {p : ℝ → ℝ} (hp : IsProbabilityDensity p)
    (h_ent : Integrable (fun z ↦ p z * Real.log (p z)) volume)
    (h_sq : Integrable (fun z ↦ z ^ 2 * p z) volume) :
    densityKLDiv p stdNormalPDF =
      (∫ z, p z * Real.log (p z)) + 2⁻¹ * Real.log (2 * Real.pi) +
        2⁻¹ * ∫ z, z ^ 2 * p z := by
  rw [densityKLDiv_def]
  have h_pt : (fun z : ℝ ↦ p z * Real.log (p z / stdNormalPDF z)) =
      fun z : ℝ ↦ (p z * Real.log (p z) + 2⁻¹ * Real.log (2 * Real.pi) * p z) +
        2⁻¹ * (z ^ 2 * p z) := by
    ext z
    by_cases hpz : p z = 0
    · simp [hpz]
    · have hpz_pos : 0 < p z := lt_of_le_of_ne (hp.1 z) (Ne.symm hpz)
      rw [Real.log_div hpz_pos.ne' (stdNormalPDF_pos z).ne', log_stdNormalPDF]
      ring
  have h_int_const : Integrable (fun z ↦ 2⁻¹ * Real.log (2 * Real.pi) * p z) volume :=
    hp.2.1.const_mul (2⁻¹ * Real.log (2 * Real.pi))
  have h_int_12 :
      Integrable (fun z ↦ p z * Real.log (p z) + 2⁻¹ * Real.log (2 * Real.pi) * p z) volume :=
    h_ent.add h_int_const
  have h_int_sq : Integrable (fun z ↦ 2⁻¹ * (z ^ 2 * p z)) volume :=
    h_sq.const_mul 2⁻¹
  rw [h_pt, integral_add h_int_12 h_int_sq,
    integral_add h_ent h_int_const, integral_const_mul, integral_const_mul, hp.2.2, mul_one]

/-! ### 2. Normalized Log-Likelihood, Maximum Likelihood Estimator, Score, and Fisher Information -/

/-- The empirical normalized log-likelihood
$L_n(\theta) = \frac{1}{n} \sum_{i=1}^n \log f(X_i \mid \theta)$ for a parametric density model
$f : \mathbb{R} \to \mathcal{X} \to \mathbb{R}$ and sample tuple `samples : Fin n → X`. -/
noncomputable def normLogLikelihood {X : Type*} (f : ℝ → X → ℝ) (n : ℕ)
    (samples : Fin n → X) (θ : ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, Real.log (f θ (samples i))

/-- Definitional unfolding of `Papers.arxiv_2605_07107.normLogLikelihood`. -/
theorem normLogLikelihood_def {X : Type*} (f : ℝ → X → ℝ) (n : ℕ)
    (samples : Fin n → X) (θ : ℝ) :
    normLogLikelihood f n samples θ =
      (n : ℝ)⁻¹ * ∑ i : Fin n, Real.log (f θ (samples i)) := rfl

/-- Evaluation of `Papers.arxiv_2605_07107.normLogLikelihood` at $\theta$. -/
@[simp, grind =]
theorem normLogLikelihood_apply {X : Type*} (f : ℝ → X → ℝ) (n : ℕ)
    (samples : Fin n → X) (θ : ℝ) :
    normLogLikelihood f n samples θ =
      (n : ℝ)⁻¹ * ∑ i : Fin n, Real.log (f θ (samples i)) := rfl

/-- The normalized log-likelihood on an empty sample ($n = 0$) vanishes identically. -/
theorem normLogLikelihood_zero {X : Type*} (f : ℝ → X → ℝ)
    (samples : Fin 0 → X) (θ : ℝ) :
    normLogLikelihood f 0 samples θ = 0 := by
  simp [normLogLikelihood]

/-- The expected (population) log-likelihood
$L(\theta) = \mathbb{E}_{\theta_0}[\log f(X \mid \theta)] = \int \log f(x \mid \theta)\,dP_0(x)$
under the true data-generating distribution $P_0$. -/
noncomputable def expectedLogLikelihood {X : Type*} [MeasurableSpace X]
    (P₀ : Measure X) (f : ℝ → X → ℝ) (θ : ℝ) : ℝ :=
  ∫ x, Real.log (f θ x) ∂P₀

/-- Definitional unfolding of `Papers.arxiv_2605_07107.expectedLogLikelihood`. -/
theorem expectedLogLikelihood_def {X : Type*} [MeasurableSpace X]
    (P₀ : Measure X) (f : ℝ → X → ℝ) (θ : ℝ) :
    expectedLogLikelihood P₀ f θ = ∫ x, Real.log (f θ x) ∂P₀ := rfl

/-- Evaluation of `Papers.arxiv_2605_07107.expectedLogLikelihood` at $\theta$. -/
@[simp, grind =]
theorem expectedLogLikelihood_apply {X : Type*} [MeasurableSpace X]
    (P₀ : Measure X) (f : ℝ → X → ℝ) (θ : ℝ) :
    expectedLogLikelihood P₀ f θ = ∫ x, Real.log (f θ x) ∂P₀ := rfl

/-- An estimator $\widehat{\theta}_n : \Omega \to \mathbb{R}$ is a maximum likelihood estimator
(MLE) over the parameter domain $K \subseteq \mathbb{R}$ for sample realizations
`samples : Ω → Fin n → X` if $\widehat{\theta}_n(\omega) \in \arg\max_{\theta \in K} L_n(\theta)$
for every $\omega \in \Omega$. -/
def IsMLEOn {Ω X : Type*} (K : Set ℝ) (f : ℝ → X → ℝ) (n : ℕ)
    (samples : Ω → Fin n → X) (θ_hat : Ω → ℝ) : Prop :=
  ∀ ω, θ_hat ω ∈ K ∧
    ∀ θ ∈ K, normLogLikelihood f n (samples ω) θ ≤ normLogLikelihood f n (samples ω) (θ_hat ω)

/-- Definitional unfolding of `Papers.arxiv_2605_07107.IsMLEOn`. -/
theorem isMLEOn_def {Ω X : Type*} (K : Set ℝ) (f : ℝ → X → ℝ) (n : ℕ)
    (samples : Ω → Fin n → X) (θ_hat : Ω → ℝ) :
    IsMLEOn K f n samples θ_hat =
      (∀ ω, θ_hat ω ∈ K ∧ ∀ θ ∈ K,
        normLogLikelihood f n (samples ω) θ ≤ normLogLikelihood f n (samples ω) (θ_hat ω)) := rfl

/-- Characterization of `Papers.arxiv_2605_07107.IsMLEOn`. -/
@[simp, grind =]
theorem isMLEOn_iff {Ω X : Type*} (K : Set ℝ) (f : ℝ → X → ℝ) (n : ℕ)
    (samples : Ω → Fin n → X) (θ_hat : Ω → ℝ) :
    IsMLEOn K f n samples θ_hat ↔
      ∀ ω, θ_hat ω ∈ K ∧ ∀ θ ∈ K,
        normLogLikelihood f n (samples ω) θ ≤ normLogLikelihood f n (samples ω) (θ_hat ω) :=
  Iff.rfl

/-- If the parameter domain $K \subseteq \mathbb{R}$ is compact and nonempty and each sample
log-density $\theta \mapsto \log f(X_i \mid \theta)$ is continuous on $K$, then the normalized
log-likelihood $L_n(\theta)$ achieves its maximum on $K$. -/
theorem exists_maximizer_normLogLikelihood {X : Type*} {K : Set ℝ}
    (hK_compact : IsCompact K) (hK_nonempty : K.Nonempty) (f : ℝ → X → ℝ) (n : ℕ)
    (samples : Fin n → X)
    (h_cont : ∀ i : Fin n, ContinuousOn (fun θ ↦ Real.log (f θ (samples i))) K) :
    ∃ θ_hat ∈ K, ∀ θ ∈ K,
      normLogLikelihood f n samples θ ≤ normLogLikelihood f n samples θ_hat := by
  have h_sum_cont :
      ContinuousOn (fun θ ↦ ∑ i : Fin n, Real.log (f θ (samples i))) K := by
    classical
    refine Finset.induction_on Finset.univ (by simpa using continuousOn_const) ?_
    intro i s hi ih
    have h_add :
        ContinuousOn (fun θ ↦ Real.log (f θ (samples i)) +
          ∑ j ∈ s, Real.log (f θ (samples j))) K :=
      (h_cont i).add ih
    simpa only [Finset.sum_insert hi] using h_add
  have hL_cont : ContinuousOn (normLogLikelihood f n samples) K :=
    continuousOn_const.mul h_sum_cont
  obtain ⟨θ_hat, hθ_in, hθ_max⟩ := hK_compact.exists_isMaxOn hK_nonempty hL_cont
  exact ⟨θ_hat, hθ_in, fun θ hθ ↦ isMaxOn_iff.mp hθ_max θ hθ⟩

/-- The score function $s_\theta(x) = \frac{\partial}{\partial \theta} \log f(x \mid \theta)$ of
a parametric density family $f$. -/
noncomputable def scoreFun {X : Type*} (f : ℝ → X → ℝ) (θ : ℝ) (x : X) : ℝ :=
  deriv (fun u ↦ Real.log (f u x)) θ

/-- Definitional unfolding of `Papers.arxiv_2605_07107.scoreFun`. -/
theorem scoreFun_def {X : Type*} (f : ℝ → X → ℝ) (θ : ℝ) (x : X) :
    scoreFun f θ x = deriv (fun u ↦ Real.log (f u x)) θ := rfl

/-- Evaluation of `Papers.arxiv_2605_07107.scoreFun` at $(\theta, x)$. -/
@[simp, grind =]
theorem scoreFun_apply {X : Type*} (f : ℝ → X → ℝ) (θ : ℝ) (x : X) :
    scoreFun f θ x = deriv (fun u ↦ Real.log (f u x)) θ := rfl

/-- The parameter derivative of the score function,
$s'_\theta(x) = \frac{\partial}{\partial \theta} s_\theta(x) =
\frac{\partial^2}{\partial \theta^2} \log f(x \mid \theta)$. -/
noncomputable def scoreDerivFun {X : Type*} (f : ℝ → X → ℝ) (θ : ℝ) (x : X) : ℝ :=
  deriv (fun u ↦ scoreFun f u x) θ

/-- Definitional unfolding of `Papers.arxiv_2605_07107.scoreDerivFun`. -/
theorem scoreDerivFun_def {X : Type*} (f : ℝ → X → ℝ) (θ : ℝ) (x : X) :
    scoreDerivFun f θ x = deriv (fun u ↦ scoreFun f u x) θ := rfl

/-- Evaluation of `Papers.arxiv_2605_07107.scoreDerivFun` at $(\theta, x)$. -/
@[simp, grind =]
theorem scoreDerivFun_apply {X : Type*} (f : ℝ → X → ℝ) (θ : ℝ) (x : X) :
    scoreDerivFun f θ x = deriv (fun u ↦ scoreFun f u x) θ := rfl

/-- The empirical average score
$L'_n(\theta) = \frac{1}{n} \sum_{i=1}^n s_\theta(X_i)$. -/
noncomputable def empScore {X : Type*} (f : ℝ → X → ℝ) (n : ℕ)
    (samples : Fin n → X) (θ : ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, scoreFun f θ (samples i)

/-- Definitional unfolding of `Papers.arxiv_2605_07107.empScore`. -/
theorem empScore_def {X : Type*} (f : ℝ → X → ℝ) (n : ℕ)
    (samples : Fin n → X) (θ : ℝ) :
    empScore f n samples θ = (n : ℝ)⁻¹ * ∑ i : Fin n, scoreFun f θ (samples i) := rfl

/-- Evaluation of `Papers.arxiv_2605_07107.empScore` at $\theta$. -/
@[simp, grind =]
theorem empScore_apply {X : Type*} (f : ℝ → X → ℝ) (n : ℕ)
    (samples : Fin n → X) (θ : ℝ) :
    empScore f n samples θ = (n : ℝ)⁻¹ * ∑ i : Fin n, scoreFun f θ (samples i) := rfl

/-- If each sample log-likelihood $u \mapsto \log f(X_i \mid u)$ is differentiable at $\theta$,
then `normLogLikelihood` has derivative `empScore` at $\theta$. -/
theorem hasDerivAt_normLogLikelihood {X : Type*} (f : ℝ → X → ℝ) (n : ℕ)
    (samples : Fin n → X) (θ : ℝ)
    (h_diff : ∀ i : Fin n, DifferentiableAt ℝ (fun u ↦ Real.log (f u (samples i))) θ) :
    HasDerivAt (normLogLikelihood f n samples) (empScore f n samples θ) θ := by
  unfold normLogLikelihood empScore scoreFun
  have h_sum : HasDerivAt (fun u ↦ ∑ i : Fin n, Real.log (f u (samples i)))
      (∑ i : Fin n, deriv (fun u ↦ Real.log (f u (samples i))) θ) θ :=
    HasDerivAt.fun_sum fun i _ ↦ (h_diff i).hasDerivAt
  exact h_sum.const_mul (n : ℝ)⁻¹

/-- Under pointwise differentiability of the sample log-likelihoods at $\theta$, the derivative
of the normalized log-likelihood $L_n$ at $\theta$ equals the empirical score $L'_n(\theta)$. -/
theorem deriv_normLogLikelihood_eq_empScore {X : Type*} (f : ℝ → X → ℝ) (n : ℕ)
    (samples : Fin n → X) (θ : ℝ)
    (h_diff : ∀ i : Fin n, DifferentiableAt ℝ (fun u ↦ Real.log (f u (samples i))) θ) :
    deriv (normLogLikelihood f n samples) θ = empScore f n samples θ :=
  (hasDerivAt_normLogLikelihood f n samples θ h_diff).deriv

/-- Interior critical-point theorem for the MLE: if $\widehat{\theta}_n$ maximizes $L_n$ over
$K$ and $\widehat{\theta}_n(\omega)$ lies in an open subset $\Theta \subseteq K$, then
$L'_n(\widehat{\theta}_n(\omega)) = 0$. -/
theorem deriv_normLogLikelihood_eq_zero_of_isMLEOn {Ω X : Type*} {K Θ : Set ℝ}
    {f : ℝ → X → ℝ} {n : ℕ} {samples : Ω → Fin n → X} {θ_hat : Ω → ℝ}
    (h_mle : IsMLEOn K f n samples θ_hat) (hΘ_sub : Θ ⊆ K) (hΘ_open : IsOpen Θ)
    {ω : Ω} (h_mem : θ_hat ω ∈ Θ) :
    deriv (normLogLikelihood f n (samples ω)) (θ_hat ω) = 0 := by
  have h_local_max : IsLocalMax (normLogLikelihood f n (samples ω)) (θ_hat ω) := by
    filter_upwards [hΘ_open.mem_nhds h_mem] with θ hθ
    exact (h_mle ω).2 θ (hΘ_sub hθ)
  exact h_local_max.deriv_eq_zero

/-- Interior score equation for the MLE: if $\widehat{\theta}_n$ maximizes $L_n$ over $K$,
$\widehat{\theta}_n(\omega)$ lies in an open subset $\Theta \subseteq K$, and each sample
log-likelihood is differentiable at $\widehat{\theta}_n(\omega)$, then the empirical score
vanishes at $\widehat{\theta}_n(\omega)$. -/
theorem empScore_eq_zero_of_isMLEOn {Ω X : Type*} {K Θ : Set ℝ}
    {f : ℝ → X → ℝ} {n : ℕ} {samples : Ω → Fin n → X} {θ_hat : Ω → ℝ}
    (h_mle : IsMLEOn K f n samples θ_hat) (hΘ_sub : Θ ⊆ K) (hΘ_open : IsOpen Θ)
    {ω : Ω} (h_mem : θ_hat ω ∈ Θ)
    (h_diff : ∀ i : Fin n, DifferentiableAt ℝ (fun u ↦ Real.log (f u (samples ω i))) (θ_hat ω)) :
    empScore f n (samples ω) (θ_hat ω) = 0 := by
  rw [← deriv_normLogLikelihood_eq_empScore f n (samples ω) (θ_hat ω) h_diff]
  exact deriv_normLogLikelihood_eq_zero_of_isMLEOn h_mle hΘ_sub hΘ_open h_mem

/-- The empirical average score derivative
$L''_n(\theta) = \frac{1}{n} \sum_{i=1}^n s'_\theta(X_i)$. -/
noncomputable def empScoreDeriv {X : Type*} (f : ℝ → X → ℝ) (n : ℕ)
    (samples : Fin n → X) (θ : ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, scoreDerivFun f θ (samples i)

/-- Definitional unfolding of `Papers.arxiv_2605_07107.empScoreDeriv`. -/
theorem empScoreDeriv_def {X : Type*} (f : ℝ → X → ℝ) (n : ℕ)
    (samples : Fin n → X) (θ : ℝ) :
    empScoreDeriv f n samples θ =
      (n : ℝ)⁻¹ * ∑ i : Fin n, scoreDerivFun f θ (samples i) := rfl

/-- Evaluation of `Papers.arxiv_2605_07107.empScoreDeriv` at $\theta$. -/
@[simp, grind =]
theorem empScoreDeriv_apply {X : Type*} (f : ℝ → X → ℝ) (n : ℕ)
    (samples : Fin n → X) (θ : ℝ) :
    empScoreDeriv f n samples θ =
      (n : ℝ)⁻¹ * ∑ i : Fin n, scoreDerivFun f θ (samples i) := rfl

/-- If each sample score function $u \mapsto s_u(X_i)$ is differentiable at $\theta$, then
`empScore` has derivative `empScoreDeriv` at $\theta$. -/
theorem hasDerivAt_empScore {X : Type*} (f : ℝ → X → ℝ) (n : ℕ)
    (samples : Fin n → X) (θ : ℝ)
    (h_diff : ∀ i : Fin n, DifferentiableAt ℝ (fun u ↦ scoreFun f u (samples i)) θ) :
    HasDerivAt (empScore f n samples) (empScoreDeriv f n samples θ) θ := by
  unfold empScore empScoreDeriv scoreDerivFun
  have h_sum : HasDerivAt (fun u ↦ ∑ i : Fin n, scoreFun f u (samples i))
      (∑ i : Fin n, deriv (fun u ↦ scoreFun f u (samples i)) θ) θ :=
    HasDerivAt.fun_sum fun i _ ↦ (h_diff i).hasDerivAt
  exact h_sum.const_mul (n : ℝ)⁻¹

/-- Under pointwise differentiability of the sample score functions at $\theta$, the derivative
of the empirical score $L'_n$ at $\theta$ equals $L''_n(\theta)$. -/
theorem deriv_empScore_eq_empScoreDeriv {X : Type*} (f : ℝ → X → ℝ) (n : ℕ)
    (samples : Fin n → X) (θ : ℝ)
    (h_diff : ∀ i : Fin n, DifferentiableAt ℝ (fun u ↦ scoreFun f u (samples i)) θ) :
    deriv (empScore f n samples) θ = empScoreDeriv f n samples θ :=
  (hasDerivAt_empScore f n samples θ h_diff).deriv

/-- The Fisher information of the parametric model $f$ at $\theta_0$ under the true law $P_0$,
defined by $I_X(\theta_0) = -\mathbb{E}_{X \mid \theta_0}[s'_{\theta_0}(X)]$. -/
noncomputable def modelFisherInfo {X : Type*} [MeasurableSpace X]
    (P₀ : Measure X) (f : ℝ → X → ℝ) (θ₀ : ℝ) : ℝ :=
  -∫ x, scoreDerivFun f θ₀ x ∂P₀

/-- Definitional unfolding of `Papers.arxiv_2605_07107.modelFisherInfo`. -/
theorem modelFisherInfo_def {X : Type*} [MeasurableSpace X]
    (P₀ : Measure X) (f : ℝ → X → ℝ) (θ₀ : ℝ) :
    modelFisherInfo P₀ f θ₀ = -∫ x, scoreDerivFun f θ₀ x ∂P₀ := rfl

/-- Evaluation of `Papers.arxiv_2605_07107.modelFisherInfo` at $\theta_0$. -/
@[simp, grind =]
theorem modelFisherInfo_apply {X : Type*} [MeasurableSpace X]
    (P₀ : Measure X) (f : ℝ → X → ℝ) (θ₀ : ℝ) :
    modelFisherInfo P₀ f θ₀ = -∫ x, scoreDerivFun f θ₀ x ∂P₀ := rfl

/-- The properly normalized MLE estimation error
$Z_n(\omega) = \sqrt{I_X(\theta_0) n}\,(\widehat{\theta}_n(\omega) - \theta_0)$. -/
noncomputable def normalizedMLEError {Ω : Type*} (I₀ θ₀ : ℝ) (n : ℕ)
    (θ_hat : Ω → ℝ) (ω : Ω) : ℝ :=
  Real.sqrt (I₀ * (n : ℝ)) * (θ_hat ω - θ₀)

/-- Definitional unfolding of `Papers.arxiv_2605_07107.normalizedMLEError`. -/
theorem normalizedMLEError_def {Ω : Type*} (I₀ θ₀ : ℝ) (n : ℕ)
    (θ_hat : Ω → ℝ) (ω : Ω) :
    normalizedMLEError I₀ θ₀ n θ_hat ω = Real.sqrt (I₀ * (n : ℝ)) * (θ_hat ω - θ₀) := rfl

/-- Evaluation of `Papers.arxiv_2605_07107.normalizedMLEError` at $\omega$. -/
@[simp, grind =]
theorem normalizedMLEError_apply {Ω : Type*} (I₀ θ₀ : ℝ) (n : ℕ)
    (θ_hat : Ω → ℝ) (ω : Ω) :
    normalizedMLEError I₀ θ₀ n θ_hat ω = Real.sqrt (I₀ * (n : ℝ)) * (θ_hat ω - θ₀) := rfl

/-- The Gaussian-smoothed normalized estimator
$\widetilde{Z}_n(\omega) = \sqrt{1 - \varepsilon}\,Z_n(\omega) + \sqrt{\varepsilon}\,Z(\omega)$
with smoothing parameter $\varepsilon \in (0, 1)$. -/
noncomputable def smoothedEstimator {Ω : Type*} (ε : ℝ) (Z_n Z : Ω → ℝ) (ω : Ω) : ℝ :=
  Real.sqrt (1 - ε) * Z_n ω + Real.sqrt ε * Z ω

/-- Definitional unfolding of `Papers.arxiv_2605_07107.smoothedEstimator`. -/
theorem smoothedEstimator_def {Ω : Type*} (ε : ℝ) (Z_n Z : Ω → ℝ) (ω : Ω) :
    smoothedEstimator ε Z_n Z ω = Real.sqrt (1 - ε) * Z_n ω + Real.sqrt ε * Z ω := rfl

/-- Evaluation of `Papers.arxiv_2605_07107.smoothedEstimator` at $\omega$. -/
@[simp, grind =]
theorem smoothedEstimator_apply {Ω : Type*} (ε : ℝ) (Z_n Z : Ω → ℝ) (ω : Ω) :
    smoothedEstimator ε Z_n Z ω = Real.sqrt (1 - ε) * Z_n ω + Real.sqrt ε * Z ω := rfl

/-- The probability density $\widetilde{p}_n$ of the Gaussian-smoothed estimator
$\widetilde{Z}_n = \sqrt{1 - \varepsilon}\,Z_n + \sqrt{\varepsilon}\,Z$:
$$\widetilde{p}_n(z) = \frac{1}{\sqrt{\varepsilon(1 - \varepsilon)}}
  \int_{\mathbb{R}} p_n\!\left(\frac{z - x}{\sqrt{1 - \varepsilon}}\right)
  \phi\!\left(\frac{x}{\sqrt{\varepsilon}}\right) dx.$$ -/
noncomputable def smoothedDensity (ε : ℝ) (p_n : ℝ → ℝ) (z : ℝ) : ℝ :=
  (Real.sqrt (ε * (1 - ε)))⁻¹ *
    ∫ x : ℝ, p_n ((z - x) / Real.sqrt (1 - ε)) * stdNormalPDF (x / Real.sqrt ε)

/-- Definitional unfolding of `Papers.arxiv_2605_07107.smoothedDensity`. -/
theorem smoothedDensity_def (ε : ℝ) (p_n : ℝ → ℝ) (z : ℝ) :
    smoothedDensity ε p_n z =
      (Real.sqrt (ε * (1 - ε)))⁻¹ *
        ∫ x : ℝ, p_n ((z - x) / Real.sqrt (1 - ε)) * stdNormalPDF (x / Real.sqrt ε) := rfl

/-- Evaluation of `Papers.arxiv_2605_07107.smoothedDensity` at $z$. -/
@[simp, grind =]
theorem smoothedDensity_apply (ε : ℝ) (p_n : ℝ → ℝ) (z : ℝ) :
    smoothedDensity ε p_n z =
      (Real.sqrt (ε * (1 - ε)))⁻¹ *
        ∫ x : ℝ, p_n ((z - x) / Real.sqrt (1 - ε)) * stdNormalPDF (x / Real.sqrt ε) := rfl

/-- Uniform pointwise upper bound on the Gaussian-smoothed density: for $\varepsilon \in (0, 1)$
and any probability density $p_n$,
$$\widetilde{p}_n(z) \le \frac{1}{\sqrt{2\pi\varepsilon}}\quad\text{for all } z \in \mathbb{R}.$$ -/
theorem smoothedDensity_le_inv_sqrt_two_pi_mul {ε : ℝ} {p_n : ℝ → ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hp : IsProbabilityDensity p_n) (z : ℝ) :
    smoothedDensity ε p_n z ≤ (Real.sqrt (2 * Real.pi * ε))⁻¹ := by
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε₁
  have hsqrt1ε : 0 < Real.sqrt (1 - ε) := Real.sqrt_pos.mpr h1ε
  have hsqrtε : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε₀
  have hpi : 0 < 2 * Real.pi := by positivity
  have h_phi_le : ∀ u : ℝ, stdNormalPDF u ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
    intro u
    rw [stdNormalPDF_apply, ProbabilityTheory.gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    refine mul_le_of_le_one_right (by positivity) ?_
    exact Real.exp_le_one_iff.mpr (by linarith [sq_nonneg u])
  have h_aff_int : Integrable (fun x : ℝ ↦ p_n ((z - x) / Real.sqrt (1 - ε))) volume := by
    have h_div : Integrable (fun u : ℝ ↦ p_n (u / Real.sqrt (1 - ε))) volume :=
      hp.2.1.comp_div hsqrt1ε.ne'
    simpa only [sub_eq_neg_add] using h_div.comp_add_right z |>.comp_neg
  have h_aff_eq : (∫ x : ℝ, p_n ((z - x) / Real.sqrt (1 - ε))) = Real.sqrt (1 - ε) := by
    rw [integral_sub_left_eq_self (fun u : ℝ ↦ p_n (u / Real.sqrt (1 - ε))) volume z,
      Measure.integral_comp_div (fun u : ℝ ↦ p_n u) (Real.sqrt (1 - ε)),
      abs_of_pos hsqrt1ε, smul_eq_mul, hp.2.2, mul_one]
  have h_int_bound :
      (∫ x : ℝ, p_n ((z - x) / Real.sqrt (1 - ε)) * stdNormalPDF (x / Real.sqrt ε)) ≤
        Real.sqrt (1 - ε) * (Real.sqrt (2 * Real.pi))⁻¹ := by
    by_cases h_int :
        Integrable (fun x : ℝ ↦
          p_n ((z - x) / Real.sqrt (1 - ε)) * stdNormalPDF (x / Real.sqrt ε)) volume
    · calc
        (∫ x : ℝ, p_n ((z - x) / Real.sqrt (1 - ε)) * stdNormalPDF (x / Real.sqrt ε))
            ≤ ∫ x : ℝ, p_n ((z - x) / Real.sqrt (1 - ε)) * (Real.sqrt (2 * Real.pi))⁻¹ := by
              refine integral_mono h_int (h_aff_int.mul_const _) fun x ↦ ?_
              exact mul_le_mul_of_nonneg_left (h_phi_le _) (hp.1 _)
        _ = (∫ x : ℝ, p_n ((z - x) / Real.sqrt (1 - ε))) * (Real.sqrt (2 * Real.pi))⁻¹ :=
              integral_mul_const _ _
        _ = Real.sqrt (1 - ε) * (Real.sqrt (2 * Real.pi))⁻¹ := by rw [h_aff_eq]
    · rw [integral_undef h_int]
      positivity
  rw [smoothedDensity_def]
  calc
    (Real.sqrt (ε * (1 - ε)))⁻¹ *
        (∫ x : ℝ, p_n ((z - x) / Real.sqrt (1 - ε)) * stdNormalPDF (x / Real.sqrt ε))
        ≤ (Real.sqrt (ε * (1 - ε)))⁻¹ * (Real.sqrt (1 - ε) * (Real.sqrt (2 * Real.pi))⁻¹) := by
          exact mul_le_mul_of_nonneg_left h_int_bound (by positivity)
    _ = (Real.sqrt (2 * Real.pi * ε))⁻¹ := by
          rw [Real.sqrt_mul hε₀.le, mul_inv, mul_assoc,
            inv_mul_cancel_left₀ hsqrt1ε.ne', ← mul_inv, ← Real.sqrt_mul hε₀.le,
            mul_comm ε (2 * Real.pi)]

/-! ### 3. Additional Regularity Conditions and Sub-Gaussian / Sub-Exponential Helpers -/

/-- Almost-surely bounded random variables on a probability space satisfy the sub-Gaussian
$L^p$-moment growth bound `HasSubGaussianMoments` with parameter $M$. -/
theorem isSubgaussianMomentBounded_of_abs_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : Ω → ℝ} {M : ℝ} (hW_meas : AEMeasurable W P) (hM : 0 ≤ M)
    (h_bdd : ∀ᵐ ω ∂P, |W ω| ≤ M) :
    HasSubGaussianMoments W P M := by
  rw [hasSubGaussianMoments_iff]
  refine ⟨hM, fun p hp ↦ ?_⟩
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have h_mem : MemLp W (ENNReal.ofReal p) P :=
    MemLp.of_bound hW_meas.aestronglyMeasurable M (by simpa only [Real.norm_eq_abs] using h_bdd)
  refine ⟨h_mem, ?_⟩
  have h_int_W : Integrable (fun ω ↦ |W ω| ^ p) P := by
    have h1 := h_mem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp_pos.le] at h1
    simpa only [Real.norm_eq_abs] using h1
  have h_int_le : (∫ ω, |W ω| ^ p ∂P) ≤ M ^ p := by
    calc
      (∫ ω, |W ω| ^ p ∂P) ≤ ∫ _ : Ω, M ^ p ∂P :=
        integral_mono_ae h_int_W (integrable_const _)
          (h_bdd.mono fun ω hω ↦ Real.rpow_le_rpow (abs_nonneg _) hω hp_pos.le)
      _ = M ^ p := by simp
  calc
    (∫ ω, |W ω| ^ p ∂P) ^ (1 / p)
        ≤ (M ^ p) ^ (1 / p) :=
          Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
            h_int_le (by positivity)
    _ = M := by rw [← Real.rpow_mul hM, mul_one_div_cancel hp_pos.ne', Real.rpow_one]
    _ = M * 1 := (mul_one M).symm
    _ ≤ M * Real.sqrt p :=
          mul_le_mul_of_nonneg_left (by simpa using Real.sqrt_le_sqrt hp) hM

/-- Pointwise domination $|W(\omega)| \le c\,H(\omega)$ transfers the sub-Gaussian $L^p$-moment
bound from $H$ (with parameter $\sigma_H$) to $W$ (with parameter $c\,\sigma_H$). -/
theorem HasSubGaussianMoments.of_abs_le_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H W : Ω → ℝ} {σ_H c : ℝ} (hH : HasSubGaussianMoments H P σ_H)
    (hW_meas : AEMeasurable W P) (hc : 0 ≤ c) (h_dom : ∀ᵐ ω ∂P, |W ω| ≤ c * H ω) :
    HasSubGaussianMoments W P (c * σ_H) := by
  have h_cH : HasSubGaussianMoments (fun ω ↦ c * H ω) P (c * σ_H) := by
    simpa [abs_of_nonneg hc] using hH.const_mul c
  rw [hasSubGaussianMoments_iff]
  refine ⟨mul_nonneg hc hH.nonneg, fun p hp ↦ ?_⟩
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have h_norm_le : ∀ᵐ ω ∂P, ‖W ω‖ ≤ ‖c * H ω‖ :=
    h_dom.mono fun ω hω ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact hω.trans (le_abs_self _)
  have h_mem : MemLp W (ENNReal.ofReal p) P :=
    (h_cH.memLp_ofReal hp).mono hW_meas.aestronglyMeasurable h_norm_le
  refine ⟨h_mem, ?_⟩
  have h_int_W : Integrable (fun ω ↦ |W ω| ^ p) P := by
    have h1 := h_mem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp_pos.le] at h1
    simpa only [Real.norm_eq_abs] using h1
  have h_int_cH : Integrable (fun ω ↦ |c * H ω| ^ p) P := by
    have h1 := (h_cH.memLp_ofReal hp).integrable_norm_rpow
      (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp_pos.le] at h1
    simpa only [Real.norm_eq_abs] using h1
  have h_int_le : (∫ ω, |W ω| ^ p ∂P) ≤ ∫ ω, |c * H ω| ^ p ∂P :=
    integral_mono_ae h_int_W h_int_cH
      (h_dom.mono fun ω hω ↦
        Real.rpow_le_rpow (abs_nonneg _) (hω.trans (le_abs_self _)) hp_pos.le)
  exact (Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
    h_int_le (by positivity)).trans (h_cH.rpow_integral_abs_rpow_le hp)

/-- Almost-surely bounded random variables $|W(\omega)| \le M$ ($M > 0$) on a probability space
satisfy `TauCeti.Probability.HasSubexponentialMGF W M P` via Hoeffding's lemma on the centered
variable $W - \mathbb{E}[W]$. -/
theorem hasSubexponentialMGF_of_abs_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : Ω → ℝ} {M : ℝ} (hW_meas : AEMeasurable W P) (hM : 0 < M)
    (h_bdd : ∀ᵐ ω ∂P, |W ω| ≤ M) :
    TauCeti.Probability.HasSubexponentialMGF W M P := by
  have h_mem_Icc : ∀ᵐ ω ∂P, W ω ∈ Set.Icc (-M) M :=
    h_bdd.mono fun _ hω ↦ abs_le.mp hω
  have h_subg := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc hW_meas h_mem_Icc
  refine ProbabilityTheory.HasSubgaussianMGF.hasSubexponentialMGF_of_centered h_subg hM ?_
  have h_len : (((‖M - -M‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = M ^ 2 := by
    push_cast
    rw [Real.norm_eq_abs, show M - -M = 2 * M by ring, abs_of_pos (by linarith)]
    ring
  rw [h_len]
  nlinarith [sq_nonneg M]

/-- Sub-Gaussian Lipschitz envelope for the log-likelihood: there exists a nonnegative function
$H : \mathcal{X} \to \mathbb{R}_{\ge 0}$ such that
$|\log f(x \mid \theta) - \log f(x \mid \theta')| \le H(x)|\theta - \theta'|$ for all
$\theta, \theta' \in K$ and $x \in \mathcal{X}$, with $H(X)$ sub-Gaussian under $P_0$. -/
def HasSubGaussianLogLikLipschitz {X : Type*} [MeasurableSpace X]
    (P₀ : Measure X) (K : Set ℝ) (f : ℝ → X → ℝ) (H : X → ℝ) (σ_H : ℝ) : Prop :=
  (∀ x, 0 ≤ H x) ∧
  (∀ θ ∈ K, ∀ θ' ∈ K, ∀ x, |Real.log (f θ x) - Real.log (f θ' x)| ≤ H x * |θ - θ'|) ∧
  0 < σ_H ∧ HasSubGaussianMoments H P₀ σ_H

/-- Definitional unfolding of `Papers.arxiv_2605_07107.HasSubGaussianLogLikLipschitz`. -/
theorem hasSubGaussianLogLikLipschitz_def {X : Type*} [MeasurableSpace X]
    (P₀ : Measure X) (K : Set ℝ) (f : ℝ → X → ℝ) (H : X → ℝ) (σ_H : ℝ) :
    HasSubGaussianLogLikLipschitz P₀ K f H σ_H =
      ((∀ x, 0 ≤ H x) ∧
        (∀ θ ∈ K, ∀ θ' ∈ K, ∀ x, |Real.log (f θ x) - Real.log (f θ' x)| ≤ H x * |θ - θ'|) ∧
        0 < σ_H ∧ HasSubGaussianMoments H P₀ σ_H) := rfl

/-- Characterization of `Papers.arxiv_2605_07107.HasSubGaussianLogLikLipschitz`. -/
@[simp, grind =]
theorem hasSubGaussianLogLikLipschitz_iff {X : Type*} [MeasurableSpace X]
    (P₀ : Measure X) (K : Set ℝ) (f : ℝ → X → ℝ) (H : X → ℝ) (σ_H : ℝ) :
    HasSubGaussianLogLikLipschitz P₀ K f H σ_H ↔
      (∀ x, 0 ≤ H x) ∧
      (∀ θ ∈ K, ∀ θ' ∈ K, ∀ x, |Real.log (f θ x) - Real.log (f θ' x)| ≤ H x * |θ - θ'|) ∧
      0 < σ_H ∧ HasSubGaussianMoments H P₀ σ_H := Iff.rfl

/-- A uniformly bounded nonnegative log-likelihood Lipschitz envelope $H(x) \le M$ ($M > 0$)
satisfies `HasSubGaussianLogLikLipschitz P₀ K f H M`. -/
theorem hasSubGaussianLogLikLipschitz_of_bdd {X : Type*} [MeasurableSpace X]
    (P₀ : Measure X) [IsProbabilityMeasure P₀] (K : Set ℝ) (f : ℝ → X → ℝ) (H : X → ℝ)
    (M : ℝ) (hH_nonneg : ∀ x, 0 ≤ H x)
    (h_lip : ∀ θ ∈ K, ∀ θ' ∈ K, ∀ x, |Real.log (f θ x) - Real.log (f θ' x)| ≤ H x * |θ - θ'|)
    (hH_meas : AEMeasurable H P₀) (hM : 0 < M) (h_bdd : ∀ x, H x ≤ M) :
    HasSubGaussianLogLikLipschitz P₀ K f H M := by
  refine ⟨hH_nonneg, h_lip, hM, isSubgaussianMomentBounded_of_abs_le hH_meas hM.le ?_⟩
  exact ae_of_all P₀ fun x ↦ by rw [abs_of_nonneg (hH_nonneg x)]; exact h_bdd x

/-- Mean-value theorem Lipschitz envelope bound for the log-likelihood: if $D \subseteq \mathbb{R}$
is convex with $K \subseteq D$, $u \mapsto \log f(x \mid u)$ is differentiable on $D$, and
$|s_u(x)| \le H(x)$ for all $u \in D$, then
$|\log f(x \mid \theta) - \log f(x \mid \theta')| \le H(x)|\theta - \theta'|$ for all
$\theta, \theta' \in K$. -/
theorem abs_log_sub_log_le_of_abs_scoreFun_le {X : Type*} {K D : Set ℝ}
    (hD_conv : Convex ℝ D) (hKD : K ⊆ D) (f : ℝ → X → ℝ) (H : X → ℝ) (x : X)
    (h_diff : ∀ u ∈ D, DifferentiableAt ℝ (fun v ↦ Real.log (f v x)) u)
    (h_score : ∀ u ∈ D, |scoreFun f u x| ≤ H x)
    {θ θ' : ℝ} (hθ : θ ∈ K) (hθ' : θ' ∈ K) :
    |Real.log (f θ x) - Real.log (f θ' x)| ≤ H x * |θ - θ'| := by
  have h := hD_conv.norm_image_sub_le_of_norm_deriv_le (f := fun v ↦ Real.log (f v x))
    h_diff (fun u hu ↦ by simpa only [Real.norm_eq_abs, scoreFun_apply] using h_score u hu)
    (hKD hθ') (hKD hθ)
  simpa only [Real.norm_eq_abs] using h

/-- Pointwise score bound from the log-likelihood Lipschitz condition: if
$|\log f(x \mid \theta') - \log f(x \mid \theta)| \le H(x)|\theta' - \theta|$ on a neighborhood
$K \in \mathcal{N}(\theta)$ and $u \mapsto \log f(x \mid u)$ is differentiable at $\theta$, then
$|s_\theta(x)| \le H(x)$. -/
theorem abs_scoreFun_le_of_lipschitz {X : Type*} {K : Set ℝ} {f : ℝ → X → ℝ}
    {H : X → ℝ} {θ : ℝ} {x : X} (hK : K ∈ 𝓝 θ)
    (h_lip : ∀ θ' ∈ K, |Real.log (f θ' x) - Real.log (f θ x)| ≤ H x * |θ' - θ|)
    (h_diff : DifferentiableAt ℝ (fun u ↦ Real.log (f u x)) θ) :
    |scoreFun f θ x| ≤ H x := by
  have h_tendsto :
      Tendsto (fun θ' ↦ |slope (fun u ↦ Real.log (f u x)) θ θ'|)
        (𝓝[≠] θ) (𝓝 |scoreFun f θ x|) :=
    (hasDerivAt_iff_tendsto_slope.mp h_diff.hasDerivAt).abs
  have h_ev : ∀ᶠ θ' in 𝓝[≠] θ, |slope (fun u ↦ Real.log (f u x)) θ θ'| ≤ H x := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds hK, self_mem_nhdsWithin] with θ' hθ'K hθ'ne
    have h_pos : 0 < |θ' - θ| := abs_pos.mpr (sub_ne_zero.mpr hθ'ne)
    rw [slope_def_field, abs_div, div_le_iff₀ h_pos]
    exact h_lip θ' hθ'K
  exact le_of_tendsto h_tendsto h_ev

/-- Under `HasSubGaussianLogLikLipschitz P₀ K f H σ_H`, at any interior parameter point
$\theta$ ($K \in \mathcal{N}(\theta)$) where the log-likelihood is pointwise differentiable and
the score function is `AEMeasurable`, the score $s_\theta(X)$ is sub-Gaussian with parameter
$\sigma_H$. -/
theorem HasSubGaussianLogLikLipschitz.isSubgaussianMomentBounded_scoreFun
    {X : Type*} [MeasurableSpace X] {P₀ : Measure X} {K : Set ℝ} {f : ℝ → X → ℝ}
    {H : X → ℝ} {σ_H θ : ℝ} (h : HasSubGaussianLogLikLipschitz P₀ K f H σ_H)
    (hK : K ∈ 𝓝 θ) (h_diff : ∀ x, DifferentiableAt ℝ (fun u ↦ Real.log (f u x)) θ)
    (h_meas : AEMeasurable (scoreFun f θ) P₀) :
    HasSubGaussianMoments (scoreFun f θ) P₀ σ_H := by
  have h_dom : ∀ᵐ x ∂P₀, |scoreFun f θ x| ≤ 1 * H x := by
    refine ae_of_all P₀ fun x ↦ ?_
    rw [one_mul]
    have hθ : θ ∈ K := mem_of_mem_nhds hK
    exact abs_scoreFun_le_of_lipschitz hK (fun θ' hθ' ↦ h.2.1 θ' hθ' θ hθ x) (h_diff x)
  simpa only [one_mul] using HasSubGaussianMoments.of_abs_le_mul h.2.2.2 h_meas zero_le_one
    h_dom

/-- Sub-exponential control of the score derivative: there exists a nonnegative function
$\bar{H} : \mathcal{X} \to \mathbb{R}_{\ge 0}$ such that
$|s'_{\theta_0}(x) - s'_\theta(x)| \le \bar{H}(x)|\theta - \theta_0|$ for all $\theta \in K$
and $x \in \mathcal{X}$, and both $s'_{\theta_0}(X)$ and $\bar{H}(X)$ are sub-exponential under
$P_0$. -/
def HasSubExponentialScoreDerivLipschitz {X : Type*} [MeasurableSpace X]
    (P₀ : Measure X) [IsProbabilityMeasure P₀] (K : Set ℝ) (f : ℝ → X → ℝ) (θ₀ : ℝ)
    (H_bar : X → ℝ) (K₁ K₂ : ℝ) : Prop :=
  (∀ x, 0 ≤ H_bar x) ∧
  (∀ θ ∈ K, ∀ x, |scoreDerivFun f θ₀ x - scoreDerivFun f θ x| ≤ H_bar x * |θ - θ₀|) ∧
  TauCeti.Probability.HasSubexponentialMGF (scoreDerivFun f θ₀) K₁ P₀ ∧
  TauCeti.Probability.HasSubexponentialMGF H_bar K₂ P₀

/-- Definitional unfolding of `Papers.arxiv_2605_07107.HasSubExponentialScoreDerivLipschitz`. -/
theorem hasSubExponentialScoreDerivLipschitz_def {X : Type*} [MeasurableSpace X]
    (P₀ : Measure X) [IsProbabilityMeasure P₀] (K : Set ℝ) (f : ℝ → X → ℝ) (θ₀ : ℝ)
    (H_bar : X → ℝ) (K₁ K₂ : ℝ) :
    HasSubExponentialScoreDerivLipschitz P₀ K f θ₀ H_bar K₁ K₂ =
      ((∀ x, 0 ≤ H_bar x) ∧
        (∀ θ ∈ K, ∀ x, |scoreDerivFun f θ₀ x - scoreDerivFun f θ x| ≤ H_bar x * |θ - θ₀|) ∧
        TauCeti.Probability.HasSubexponentialMGF (scoreDerivFun f θ₀) K₁ P₀ ∧
        TauCeti.Probability.HasSubexponentialMGF H_bar K₂ P₀) := rfl

/-- Characterization of `Papers.arxiv_2605_07107.HasSubExponentialScoreDerivLipschitz`. -/
@[simp, grind =]
theorem hasSubExponentialScoreDerivLipschitz_iff {X : Type*} [MeasurableSpace X]
    (P₀ : Measure X) [IsProbabilityMeasure P₀] (K : Set ℝ) (f : ℝ → X → ℝ) (θ₀ : ℝ)
    (H_bar : X → ℝ) (K₁ K₂ : ℝ) :
    HasSubExponentialScoreDerivLipschitz P₀ K f θ₀ H_bar K₁ K₂ ↔
      (∀ x, 0 ≤ H_bar x) ∧
      (∀ θ ∈ K, ∀ x, |scoreDerivFun f θ₀ x - scoreDerivFun f θ x| ≤ H_bar x * |θ - θ₀|) ∧
      TauCeti.Probability.HasSubexponentialMGF (scoreDerivFun f θ₀) K₁ P₀ ∧
      TauCeti.Probability.HasSubexponentialMGF H_bar K₂ P₀ := Iff.rfl

/-- If both $|s'_{\theta_0}(x)| \le K_1$ and $\bar{H}(x) \le K_2$ are uniformly bounded
($K_1, K_2 > 0$), then `HasSubExponentialScoreDerivLipschitz P₀ K f θ₀ H_bar K₁ K₂` holds. -/
theorem hasSubExponentialScoreDerivLipschitz_of_bdd {X : Type*} [MeasurableSpace X]
    (P₀ : Measure X) [IsProbabilityMeasure P₀] (K : Set ℝ) (f : ℝ → X → ℝ) (θ₀ : ℝ)
    (H_bar : X → ℝ) (K₁ K₂ : ℝ) (hH_nonneg : ∀ x, 0 ≤ H_bar x)
    (h_lip : ∀ θ ∈ K, ∀ x, |scoreDerivFun f θ₀ x - scoreDerivFun f θ x| ≤ H_bar x * |θ - θ₀|)
    (hs_meas : AEMeasurable (scoreDerivFun f θ₀) P₀) (hH_meas : AEMeasurable H_bar P₀)
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    (hs_bdd : ∀ x, |scoreDerivFun f θ₀ x| ≤ K₁) (hH_bdd : ∀ x, H_bar x ≤ K₂) :
    HasSubExponentialScoreDerivLipschitz P₀ K f θ₀ H_bar K₁ K₂ := by
  refine ⟨hH_nonneg, h_lip,
    hasSubexponentialMGF_of_abs_le hs_meas hK₁ (ae_of_all P₀ hs_bdd),
    hasSubexponentialMGF_of_abs_le hH_meas hK₂ ?_⟩
  exact ae_of_all P₀ fun x ↦ by rw [abs_of_nonneg (hH_nonneg x)]; exact hH_bdd x

/-- Uniform Fisher-information bound for the sequence of densities $p_n$ of the normalized
estimators $Z_n$: there exist $N_0 \in \mathbb{N}$ and $I_0 \ge 0$ such that for all $n \ge N_0$,
$p_n$ is differentiable with integrable derivative and integrable Fisher score integrand
satisfying $\int_{\mathbb{R}} \frac{(p'_n(z))^2}{p_n(z)}\,dz \le I_0$. -/
def HasUniformBoundedFisherInfo (p : ℕ → ℝ → ℝ) : Prop :=
  ∃ (N₀ : ℕ) (I₀ : ℝ), 0 ≤ I₀ ∧ ∀ n ≥ N₀,
    Differentiable ℝ (p n) ∧ Integrable (deriv (p n)) volume ∧
    Integrable (fun z ↦ (deriv (p n) z) ^ 2 / p n z) volume ∧
    ∫ z, (deriv (p n) z) ^ 2 / p n z ≤ I₀

/-- Definitional unfolding of `Papers.arxiv_2605_07107.HasUniformBoundedFisherInfo`. -/
theorem hasUniformBoundedFisherInfo_def (p : ℕ → ℝ → ℝ) :
    HasUniformBoundedFisherInfo p =
      (∃ (N₀ : ℕ) (I₀ : ℝ), 0 ≤ I₀ ∧ ∀ n ≥ N₀,
        Differentiable ℝ (p n) ∧ Integrable (deriv (p n)) volume ∧
        Integrable (fun z ↦ (deriv (p n) z) ^ 2 / p n z) volume ∧
        ∫ z, (deriv (p n) z) ^ 2 / p n z ≤ I₀) := rfl

/-- Characterization of `Papers.arxiv_2605_07107.HasUniformBoundedFisherInfo`. -/
@[simp, grind =]
theorem hasUniformBoundedFisherInfo_iff (p : ℕ → ℝ → ℝ) :
    HasUniformBoundedFisherInfo p ↔
      ∃ (N₀ : ℕ) (I₀ : ℝ), 0 ≤ I₀ ∧ ∀ n ≥ N₀,
        Differentiable ℝ (p n) ∧ Integrable (deriv (p n)) volume ∧
        Integrable (fun z ↦ (deriv (p n) z) ^ 2 / p n z) volume ∧
        ∫ z, (deriv (p n) z) ^ 2 / p n z ≤ I₀ := Iff.rfl

/-- Uniform first-derivative bound for the sequence of densities $p_n$ of the normalized
estimators $Z_n$: there exist $N_0 \in \mathbb{N}$ and $R > 0$ such that for all $n \ge N_0$,
$p_n$ is differentiable and $|p'_n(z)| \le R$ for all $z \in \mathbb{R}$. -/
def HasUniformBoundedDensityDeriv (p : ℕ → ℝ → ℝ) : Prop :=
  ∃ (N₀ : ℕ) (R : ℝ), 0 < R ∧ ∀ n ≥ N₀,
    Differentiable ℝ (p n) ∧ ∀ z, |deriv (p n) z| ≤ R

/-- Definitional unfolding of `Papers.arxiv_2605_07107.HasUniformBoundedDensityDeriv`. -/
theorem hasUniformBoundedDensityDeriv_def (p : ℕ → ℝ → ℝ) :
    HasUniformBoundedDensityDeriv p =
      (∃ (N₀ : ℕ) (R : ℝ), 0 < R ∧ ∀ n ≥ N₀,
        Differentiable ℝ (p n) ∧ ∀ z, |deriv (p n) z| ≤ R) := rfl

/-- Characterization of `Papers.arxiv_2605_07107.HasUniformBoundedDensityDeriv`. -/
@[simp, grind =]
theorem hasUniformBoundedDensityDeriv_iff (p : ℕ → ℝ → ℝ) :
    HasUniformBoundedDensityDeriv p ↔
      ∃ (N₀ : ℕ) (R : ℝ), 0 < R ∧ ∀ n ≥ N₀,
        Differentiable ℝ (p n) ∧ ∀ z, |deriv (p n) z| ≤ R := Iff.rfl

/-- Combined smoothness assumption for the densities $p_n$ of the normalized estimator $Z_n$:
either $p_n$ has uniformly bounded Fisher information (`HasUniformBoundedFisherInfo p`) or
uniformly bounded first derivative (`HasUniformBoundedDensityDeriv p`) for all $n \ge N_0$. -/
def HasSmoothNormalizedDensity (p : ℕ → ℝ → ℝ) : Prop :=
  HasUniformBoundedFisherInfo p ∨ HasUniformBoundedDensityDeriv p

/-- Definitional unfolding of `Papers.arxiv_2605_07107.HasSmoothNormalizedDensity`. -/
theorem hasSmoothNormalizedDensity_def (p : ℕ → ℝ → ℝ) :
    HasSmoothNormalizedDensity p =
      (HasUniformBoundedFisherInfo p ∨ HasUniformBoundedDensityDeriv p) := rfl

/-- Characterization of `Papers.arxiv_2605_07107.HasSmoothNormalizedDensity`. -/
@[simp, grind =]
theorem hasSmoothNormalizedDensity_iff (p : ℕ → ℝ → ℝ) :
    HasSmoothNormalizedDensity p ↔
      HasUniformBoundedFisherInfo p ∨ HasUniformBoundedDensityDeriv p := Iff.rfl

/-- A sequence of random variables $(Z_n)_{n \ge 1}$ on probability spaces $(\Omega_n, P_n)$ is
$O(1)$ sub-Gaussian if there exists a sample-size-independent constant $C > 0$ such that
`HasSubGaussianMoments (Z n) (P n) C` holds for all $n \ge 1$. -/
def IsUniformSubGaussianSeq {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (Z : ∀ n, Ω n → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n ≥ 1, HasSubGaussianMoments (Z n) (P n) C

/-- Definitional unfolding of `Papers.arxiv_2605_07107.IsUniformSubGaussianSeq`. -/
theorem isUniformSubGaussianSeq_def {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (Z : ∀ n, Ω n → ℝ) :
    IsUniformSubGaussianSeq P Z =
      (∃ C : ℝ, 0 < C ∧ ∀ n ≥ 1, HasSubGaussianMoments (Z n) (P n) C) := rfl

/-- Characterization of `Papers.arxiv_2605_07107.IsUniformSubGaussianSeq`. -/
@[simp, grind =]
theorem isUniformSubGaussianSeq_iff {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (Z : ∀ n, Ω n → ℝ) :
    IsUniformSubGaussianSeq P Z ↔
      ∃ C : ℝ, 0 < C ∧ ∀ n ≥ 1, HasSubGaussianMoments (Z n) (P n) C :=
  Iff.rfl

/-- An $O(1)$ sub-Gaussian sequence $(Z_n)_{n \ge 1}$ satisfies the uniform integer moment growth
bound $\mathbb{E}_{P_n}[|Z_n|^m] \le (C\sqrt{m})^m$ for all $n \ge 1$ and $m \ge 1$. -/
theorem IsUniformSubGaussianSeq.integral_abs_pow_le {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} {Z : ∀ n, Ω n → ℝ}
    (h : IsUniformSubGaussianSeq P Z) :
    ∃ C : ℝ, 0 < C ∧ ∀ n ≥ 1, ∀ m : ℕ, 1 ≤ m →
      ∫ ω, |Z n ω| ^ m ∂(P n) ≤ (C * Real.sqrt m) ^ m := by
  obtain ⟨C, hC_pos, hC⟩ := h
  refine ⟨C, hC_pos, fun n hn m hm ↦ ?_⟩
  have h_rpow := (hC n hn).integral_abs_rpow_le (p := (m : ℝ)) (Nat.one_le_cast.mpr hm)
  simpa only [Real.rpow_natCast] using h_rpow

end Papers.arxiv_2605_07107
