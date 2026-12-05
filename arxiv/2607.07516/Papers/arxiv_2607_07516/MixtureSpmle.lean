module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eitan Greenshtein, Ya'acov Ritov,
   "Empirical Bayes Estimation of the Mean of a Function of the Latent Variable with
   Applications to the Treatment of Nonresponse", arXiv:2607.07516v1,
   https://arxiv.org/abs/2607.07516v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Covariance

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.StrongLaw
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Measure.Mixture.Basic
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex
import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.Density

/-!
# Foundations of Empirical Bayes Mixture Models, SPMLE, and Self-Consistency

Foundational measure-theoretic and statistical machinery for nonparametric empirical Bayes
estimation of linear functionals of a latent mixing distribution $G$ via the semiparametric
maximum likelihood estimator (SPMLE).

## Main declarations

- **Mixture densities & Giry measures**: `Papers.«arxiv-2607.07516».mixtureDensity`,
  `Papers.«arxiv-2607.07516».bind_withDensity_ofReal_eq_withDensity_mixtureDensity`,
  `Papers.«arxiv-2607.07516».isProbabilityMeasure_withDensity_mixtureDensity`,
  `Papers.«arxiv-2607.07516».integral_mixtureDensity_eq_one`.
- **Latent functionals & plug-in consistency**: `Papers.«arxiv-2607.07516».latentMean`,
  `Papers.«arxiv-2607.07516».tendsto_latentMean_of_tendsto_boundedContinuous`,
  `Papers.«arxiv-2607.07516».tendsto_latentMean_of_tendsto`,
  `Papers.«arxiv-2607.07516».ae_tendsto_latentMean_of_ae_tendsto`,
  `Papers.«arxiv-2607.07516».ae_tendsto_latentMean_pi_of_ae_tendsto`,
  `Papers.«arxiv-2607.07516».latentMean_eq_integral_bind`,
  `Papers.«arxiv-2607.07516».integral_sampleMean_eq_latentMean`,
  `Papers.«arxiv-2607.07516».ae_tendsto_sampleMean_latentMean`,
  `Papers.«arxiv-2607.07516».ae_tendsto_sampleMean_real_latentMean`.
- **Likelihood, SPMLE & identifiability**: `Papers.«arxiv-2607.07516».sampleLik`,
  `Papers.«arxiv-2607.07516».sampleLogLik`, `Papers.«arxiv-2607.07516».IsSPMLE`,
  `Papers.«arxiv-2607.07516».isSPMLE_iff_sampleLogLik`,
  `Papers.«arxiv-2607.07516».IsIdentifiableMixture`,
  `Papers.«arxiv-2607.07516».IsIdentifiableFunctional`,
  `Papers.«arxiv-2607.07516».IsIdentifiableLatentMean`.
- **Self-consistency**: `Papers.«arxiv-2607.07516».posteriorMean`,
  `Papers.«arxiv-2607.07516».latentMean_eq_avg_posteriorMean_of_bounded`,
  `Papers.«arxiv-2607.07516».latentMean_eq_avg_posteriorMean`.

## Source correspondence

From `ConsistentVerII2.tex`:
- **Section 1** (lines 83–166, `\label{ex:first}`, `\label{eqn:missing}`): `latentMean`,
  plug-in consistency under a.s. weak convergence, tower identity, unbiased sample mean, SLLN.
- **Section 2.1** (lines 168–189): `mixtureDensity`, `sampleLik`, `sampleLogLik`, `IsSPMLE`,
  `IsIdentifiableMixture`, `IsIdentifiableFunctional`.
- **Section 2.2** (lines 191–227): `posteriorMean` and Greenshtein–Ritov self-consistency.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace Papers.arxiv_2607_07516

/-! ### Mixture densities and Giry mixture measures -/

section MixtureDensity

variable {Θ 𝒴 : Type*} [MeasurableSpace Θ]

/-- Mixture density $f_G(y) = \int_\Theta f(\theta, y) \, dG(\theta)$ of a family of densities
`f` with respect to a mixing measure `G`. -/
def mixtureDensity (f : Θ → 𝒴 → ℝ) (G : Measure Θ) (y : 𝒴) : ℝ := ∫ θ, f θ y ∂G

/-- Explicit equational unfolding of `mixtureDensity`. -/
lemma mixtureDensity_def (f : Θ → 𝒴 → ℝ) (G : Measure Θ) :
    mixtureDensity f G = fun y ↦ ∫ θ, f θ y ∂G := rfl

@[simp, grind =] lemma mixtureDensity_apply (f : Θ → 𝒴 → ℝ) (G : Measure Θ) (y : 𝒴) :
    mixtureDensity f G y = ∫ θ, f θ y ∂G := rfl

/-- Mixture density against the zero measure vanishes identically. -/
lemma mixtureDensity_zero (f : Θ → 𝒴 → ℝ) (y : 𝒴) :
    mixtureDensity f (0 : Measure Θ) y = 0 := by simp [mixtureDensity]

/-- Dirac mixture density evaluates the component density at the atom. -/
lemma mixtureDensity_dirac [MeasurableSingletonClass Θ] (f : Θ → 𝒴 → ℝ) (θ₀ : Θ)
    (y : 𝒴) : mixtureDensity f (Measure.dirac θ₀) y = f θ₀ y := by simp [mixtureDensity]

/-- Dirac mixture density evaluation for a strongly measurable integrand without assuming
measurable singletons. -/
lemma mixtureDensity_dirac' (f : Θ → 𝒴 → ℝ) (θ₀ : Θ) (y : 𝒴)
    (hf : StronglyMeasurable fun θ ↦ f θ y) :
    mixtureDensity f (Measure.dirac θ₀) y = f θ₀ y := integral_dirac' (fun θ ↦ f θ y) θ₀ hf

/-- Additivity of `mixtureDensity` in the mixing measure. -/
lemma mixtureDensity_add {f : Θ → 𝒴 → ℝ} {G₀ G₁ : Measure Θ} {y : 𝒴}
    (h₀ : Integrable (fun θ ↦ f θ y) G₀) (h₁ : Integrable (fun θ ↦ f θ y) G₁) :
    mixtureDensity f (G₀ + G₁) y = mixtureDensity f G₀ y + mixtureDensity f G₁ y :=
  integral_add_measure h₀ h₁

/-- Scaling of `mixtureDensity` under extended-real scalar multiplication of the mixing measure. -/
lemma mixtureDensity_smul (f : Θ → 𝒴 → ℝ) (c : ℝ≥0∞) (G : Measure Θ) (y : 𝒴) :
    mixtureDensity f (c • G) y = c.toReal * mixtureDensity f G y := by
  simp [mixtureDensity, integral_smul_measure, smul_eq_mul]

/-- Scaling of `mixtureDensity` under a nonnegative real weight `ENNReal.ofReal c`. -/
lemma mixtureDensity_ofReal_smul (f : Θ → 𝒴 → ℝ) {c : ℝ} (hc : 0 ≤ c) (G : Measure Θ) (y : 𝒴) :
    mixtureDensity f (ENNReal.ofReal c • G) y = c * mixtureDensity f G y := by
  rw [mixtureDensity_smul, ENNReal.toReal_ofReal hc]

/-- Linearity of `mixtureDensity` along a binary convex combination
`ENNReal.ofReal (1 - t) • G₀ + ENNReal.ofReal t • G₁` for `t ∈ [0, 1]`. -/
lemma mixtureDensity_convex_comb {f : Θ → 𝒴 → ℝ} {G₀ G₁ : Measure Θ} {y : 𝒴}
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (h₀ : Integrable (fun θ ↦ f θ y) G₀) (h₁ : Integrable (fun θ ↦ f θ y) G₁) :
    mixtureDensity f (ENNReal.ofReal (1 - t) • G₀ + ENNReal.ofReal t • G₁) y =
      (1 - t) * mixtureDensity f G₀ y + t * mixtureDensity f G₁ y := by
  rw [mixtureDensity_add (h₀.smul_measure ENNReal.ofReal_ne_top)
    (h₁.smul_measure ENNReal.ofReal_ne_top),
    mixtureDensity_ofReal_smul f (sub_nonneg.mpr ht₁), mixtureDensity_ofReal_smul f ht₀]

/-- Linearity of `mixtureDensity` along a convex combination with `ℝ≥0` weights. -/
lemma mixtureDensity_convex_comb_nnreal {f : Θ → 𝒴 → ℝ} {G₀ G₁ : Measure Θ} {y : 𝒴}
    (a b : ℝ≥0) (h₀ : Integrable (fun θ ↦ f θ y) G₀) (h₁ : Integrable (fun θ ↦ f θ y) G₁) :
    mixtureDensity f ((a : ℝ≥0∞) • G₀ + (b : ℝ≥0∞) • G₁) y =
      (a : ℝ) * mixtureDensity f G₀ y + (b : ℝ) * mixtureDensity f G₁ y := by
  rw [mixtureDensity_add (h₀.smul_measure ENNReal.coe_ne_top)
    (h₁.smul_measure ENNReal.coe_ne_top), mixtureDensity_smul, mixtureDensity_smul,
    ENNReal.coe_toReal, ENNReal.coe_toReal]

/-- Nonnegativity of `mixtureDensity` for pointwise nonnegative component densities. -/
lemma mixtureDensity_nonneg {f : Θ → 𝒴 → ℝ} (G : Measure Θ) {y : 𝒴}
    (hf : ∀ θ, 0 ≤ f θ y) : 0 ≤ mixtureDensity f G y := integral_nonneg hf

/-- Giry mixture of component density measures `μ.withDensity (fun y ↦ ENNReal.ofReal (f θ y))`
equals `μ.withDensity (fun y ↦ ENNReal.ofReal (mixtureDensity f G y))` when `f` is jointly
measurable, nonnegative, and integrates to `1` against `μ` for every `θ`. -/
theorem bind_withDensity_ofReal_eq_withDensity_mixtureDensity [MeasurableSpace 𝒴]
    {f : Θ → 𝒴 → ℝ} (G : Measure Θ) (μ : Measure 𝒴) [IsFiniteMeasure G] [SFinite μ]
    (hf : Measurable f.uncurry) (hf_nn : ∀ θ y, 0 ≤ f θ y)
    (hf_one : ∀ θ, ∫ y, f θ y ∂μ = 1) :
    G.bind (fun θ ↦ μ.withDensity (fun y ↦ ENNReal.ofReal (f θ y))) =
      μ.withDensity (fun y ↦ ENNReal.ofReal (mixtureDensity f G y)) := by
  have hf' : Measurable (Function.uncurry fun θ y ↦ ENNReal.ofReal (f θ y)) := hf.ennreal_ofReal
  rw [Measure.bind_withDensity G μ hf']; refine withDensity_congr_ae ?_
  have hf_int : ∀ θ, Integrable (f θ) μ := fun θ ↦ by
    by_contra h; exact one_ne_zero (hf_one θ ▸ integral_undef h)
  have hlint_swap : ∫⁻ y, (∫⁻ θ, ENNReal.ofReal (f θ y) ∂G) ∂μ = G Set.univ := by
    rw [(lintegral_lintegral_swap hf'.aemeasurable).symm]
    have hinner : (fun θ ↦ ∫⁻ y, ENNReal.ofReal (f θ y) ∂μ) = fun _ ↦ 1 := by
      ext θ; rw [← ofReal_integral_eq_lintegral_ofReal (hf_int θ)
        (ae_of_all μ fun y ↦ hf_nn θ y), hf_one θ, ENNReal.ofReal_one]
    simp [hinner]
  have hlt : ∀ᵐ y ∂μ, (∫⁻ θ, ENNReal.ofReal (f θ y) ∂G) < ⊤ :=
    ae_lt_top hf'.lintegral_prod_left (hlint_swap ▸ measure_ne_top G Set.univ)
  filter_upwards [hlt] with y hy
  have hy_int : Integrable (fun θ ↦ f θ y) G := ⟨hf.of_uncurry_right.aestronglyMeasurable, by
    simpa [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hf_nn _ y)] using hy⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hy_int (ae_of_all G fun θ ↦ hf_nn θ y),
    mixtureDensity_apply]

/-- When `G` is a probability measure and `f` is a jointly measurable nonnegative family of
`μ`-probability densities, the mixture measure with density `mixtureDensity f G` is a probability
measure. -/
theorem isProbabilityMeasure_withDensity_mixtureDensity [MeasurableSpace 𝒴]
    {f : Θ → 𝒴 → ℝ} (G : Measure Θ) (μ : Measure 𝒴) [IsProbabilityMeasure G] [SFinite μ]
    (hf : Measurable f.uncurry) (hf_nn : ∀ θ y, 0 ≤ f θ y)
    (hf_one : ∀ θ, ∫ y, f θ y ∂μ = 1) :
    IsProbabilityMeasure (μ.withDensity (fun y ↦ ENNReal.ofReal (mixtureDensity f G y))) := by
  rw [← bind_withDensity_ofReal_eq_withDensity_mixtureDensity G μ hf hf_nn hf_one]; refine ⟨?_⟩
  have hf' : Measurable (Function.uncurry fun θ y ↦ ENNReal.ofReal (f θ y)) := hf.ennreal_ofReal
  rw [Measure.bind_apply MeasurableSet.univ (measurable_withDensity hf').aemeasurable]
  have hf_int : ∀ θ, Integrable (f θ) μ := fun θ ↦ by
    by_contra h; exact one_ne_zero (hf_one θ ▸ integral_undef h)
  have hprob : ∀ θ, μ.withDensity (fun y ↦ ENNReal.ofReal (f θ y)) Set.univ = 1 := fun θ ↦ by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hf_int θ) (ae_of_all μ fun y ↦ hf_nn θ y),
      hf_one θ, ENNReal.ofReal_one]
  simp [hprob]

/-- The mixture density `mixtureDensity f G` integrates to `1` against `μ` when `G` is a
probability measure and each component density integrates to `1`. -/
theorem integral_mixtureDensity_eq_one [MeasurableSpace 𝒴]
    {f : Θ → 𝒴 → ℝ} (G : Measure Θ) (μ : Measure 𝒴) [IsProbabilityMeasure G] [SFinite μ]
    (hf : Measurable f.uncurry) (hf_nn : ∀ θ y, 0 ≤ f θ y)
    (hf_one : ∀ θ, ∫ y, f θ y ∂μ = 1) :
    ∫ y, mixtureDensity f G y ∂μ = 1 := by
  have hprob := isProbabilityMeasure_withDensity_mixtureDensity G μ hf hf_nn hf_one
  have h_nn : 0 ≤ᵐ[μ] fun y ↦ mixtureDensity f G y :=
    ae_of_all μ fun y ↦ mixtureDensity_nonneg G fun θ ↦ hf_nn θ y
  have h_int : Integrable (fun y ↦ mixtureDensity f G y) μ :=
    TauCeti.Probability.integrable_of_eq_withDensity rfl
      hf.stronglyMeasurable.integral_prod_left'.measurable.aemeasurable h_nn
  have h1 : (μ.withDensity (fun y ↦ ENNReal.ofReal (mixtureDensity f G y))) Set.univ = 1 :=
    measure_univ
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal h_int h_nn] at h1
  exact ENNReal.ofReal_eq_one.mp h1

end MixtureDensity

/-! ### Latent functional mean and plug-in consistency -/

section LatentMean

variable {Θ E : Type*} [MeasurableSpace Θ] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Latent functional mean $\eta_G = \mathbb{E}_G[\eta(\theta)] = \int_\Theta \eta(\theta)\,
dG(\theta)$ for a vector-valued or scalar observable `η : Θ → E`. -/
def latentMean (η : Θ → E) (G : Measure Θ) : E := ∫ θ, η θ ∂G

/-- Explicit equational unfolding of `latentMean`. -/
lemma latentMean_def (η : Θ → E) (G : Measure Θ) : latentMean η G = ∫ θ, η θ ∂G := rfl

@[simp, grind =] lemma latentMean_apply (η : Θ → E) (G : Measure Θ) :
    latentMean η G = ∫ θ, η θ ∂G := rfl

/-- Latent functional mean against the zero measure vanishes. -/
lemma latentMean_zero (η : Θ → E) :
    latentMean η (0 : Measure Θ) = 0 := by simp [latentMean]

/-- Dirac evaluation of `latentMean` under measurable singletons. -/
lemma latentMean_dirac [CompleteSpace E] [MeasurableSingletonClass Θ] (η : Θ → E)
    (θ₀ : Θ) : latentMean η (Measure.dirac θ₀) = η θ₀ := by simp [latentMean]

/-- Dirac evaluation of `latentMean` for a strongly measurable functional without assuming
measurable singletons. -/
lemma latentMean_dirac' [CompleteSpace E] (η : Θ → E) (θ₀ : Θ) (hη : StronglyMeasurable η) :
    latentMean η (Measure.dirac θ₀) = η θ₀ := integral_dirac' η θ₀ hη

/-- Scaling of `latentMean` in the mixing measure. -/
lemma latentMean_smul (η : Θ → E) (c : ℝ≥0∞) (G : Measure Θ) :
    latentMean η (c • G) = c.toReal • latentMean η G := by
  simp [latentMean, integral_smul_measure]

/-- Scaling of `latentMean` under a nonnegative real weight `ENNReal.ofReal c`. -/
lemma latentMean_ofReal_smul (η : Θ → E) {c : ℝ} (hc : 0 ≤ c) (G : Measure Θ) :
    latentMean η (ENNReal.ofReal c • G) = c • latentMean η G := by
  rw [latentMean_smul, ENNReal.toReal_ofReal hc]

/-- Additivity of `latentMean` in the mixing measure. -/
lemma latentMean_add {η : Θ → E} {G₀ G₁ : Measure Θ}
    (h₀ : Integrable η G₀) (h₁ : Integrable η G₁) :
    latentMean η (G₀ + G₁) = latentMean η G₀ + latentMean η G₁ := integral_add_measure h₀ h₁

/-- Linearity of `latentMean` along a binary convex combination of mixing measures. -/
lemma latentMean_convex_comb {η : Θ → E} {G₀ G₁ : Measure Θ} {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (h₀ : Integrable η G₀) (h₁ : Integrable η G₁) :
    latentMean η (ENNReal.ofReal (1 - t) • G₀ + ENNReal.ofReal t • G₁) =
      (1 - t) • latentMean η G₀ + t • latentMean η G₁ := by
  rw [latentMean_add (h₀.smul_measure ENNReal.ofReal_ne_top)
    (h₁.smul_measure ENNReal.ofReal_ne_top),
    latentMean_ofReal_smul η (sub_nonneg.mpr ht₁), latentMean_ofReal_smul η ht₀]

/-- `latentMean` of a constant function equals the total real mass times the constant. -/
lemma latentMean_const [CompleteSpace E] (c : E) (G : Measure Θ) :
    latentMean (fun _ ↦ c) G = G.real Set.univ • c := by simp [latentMean]

/-- `latentMean` of a constant function against a probability measure equals the constant. -/
lemma latentMean_const_prob [CompleteSpace E] (c : E) (G : Measure Θ) [IsProbabilityMeasure G] :
    latentMean (fun _ ↦ c) G = c := by rw [latentMean_const, probReal_univ, one_smul]

/-- Linearity of `latentMean` under pointwise addition of functionals. -/
lemma latentMean_fun_add {η₁ η₂ : Θ → E} {G : Measure Θ}
    (h₁ : Integrable η₁ G) (h₂ : Integrable η₂ G) :
    latentMean (fun θ ↦ η₁ θ + η₂ θ) G = latentMean η₁ G + latentMean η₂ G := integral_add h₁ h₂

/-- Linearity of `latentMean` under pointwise subtraction of functionals. -/
lemma latentMean_fun_sub {η₁ η₂ : Θ → E} {G : Measure Θ}
    (h₁ : Integrable η₁ G) (h₂ : Integrable η₂ G) :
    latentMean (fun θ ↦ η₁ θ - η₂ θ) G = latentMean η₁ G - latentMean η₂ G := integral_sub h₁ h₂

/-- Linearity of `latentMean` under scalar multiplication of the functional. -/
lemma latentMean_fun_smul (c : ℝ) (η : Θ → E) (G : Measure Θ) :
    latentMean (fun θ ↦ c • η θ) G = c • latentMean η G := integral_smul c η

/-- Coordinatewise projection of `latentMean` for `Fin p → ℝ`-valued functionals. -/
lemma latentMean_eval {p : ℕ} {η : Θ → Fin p → ℝ} {G : Measure Θ} (hη : Integrable η G)
    (j : Fin p) : latentMean η G j = latentMean (fun θ ↦ η θ j) G := by
  simpa [latentMean] using
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) j).integral_comp_comm hη).symm

end LatentMean

section PlugInConsistency

variable {Θ : Type*} [TopologicalSpace Θ] [MeasurableSpace Θ] [OpensMeasurableSpace Θ]

/-- Weak convergence of probability measures implies convergence of `latentMean` for any bounded
continuous real functional. -/
theorem tendsto_latentMean_of_tendsto_boundedContinuous
    {Ghat : ℕ → ProbabilityMeasure Θ} {G : ProbabilityMeasure Θ}
    (hconv : Tendsto Ghat atTop (𝓝 G)) (η : Θ →ᵇ ℝ) :
    Tendsto (fun n ↦ latentMean η (Ghat n : Measure Θ)) atTop
      (𝓝 (latentMean η (G : Measure Θ))) := by
  simpa [latentMean] using (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hconv) η

/-- Weak convergence of probability measures implies convergence of `latentMean` for any
continuous bounded real-valued function `η : Θ → ℝ`. -/
theorem tendsto_latentMean_of_tendsto
    {Ghat : ℕ → ProbabilityMeasure Θ} {G : ProbabilityMeasure Θ}
    (hconv : Tendsto Ghat atTop (𝓝 G)) {η : Θ → ℝ} (hcont : Continuous η)
    (hbdd : ∃ C, ∀ θ, |η θ| ≤ C) :
    Tendsto (fun n ↦ latentMean η (Ghat n : Measure Θ)) atTop
      (𝓝 (latentMean η (G : Measure Θ))) := by
  rcases hbdd with ⟨C, hC⟩
  let ηb : Θ →ᵇ ℝ := ⟨⟨η, hcont⟩, 2 * C, fun θ₁ θ₂ ↦ by
    rw [Real.dist_eq]; exact (abs_sub (η θ₁) (η θ₂)).trans (by linarith [hC θ₁, hC θ₂])⟩
  exact tendsto_latentMean_of_tendsto_boundedContinuous hconv ηb

/-- Almost-sure weak convergence of random probability measures implies almost-sure plug-in
consistency of `latentMean` for every bounded continuous functional. -/
theorem ae_tendsto_latentMean_of_ae_tendsto_boundedContinuous {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Ghat : ℕ → Ω → ProbabilityMeasure Θ} {G : ProbabilityMeasure Θ}
    (hconv : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Ghat n ω) atTop (𝓝 G)) (η : Θ →ᵇ ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ latentMean η (Ghat n ω : Measure Θ)) atTop
      (𝓝 (latentMean η (G : Measure Θ))) := by
  filter_upwards [hconv] with ω hω; exact tendsto_latentMean_of_tendsto_boundedContinuous hω η

/-- Almost-sure weak convergence of random probability measures implies almost-sure plug-in
consistency of `latentMean` for any continuous bounded `η : Θ → ℝ`. -/
theorem ae_tendsto_latentMean_of_ae_tendsto {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Ghat : ℕ → Ω → ProbabilityMeasure Θ} {G : ProbabilityMeasure Θ}
    (hconv : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Ghat n ω) atTop (𝓝 G))
    {η : Θ → ℝ} (hcont : Continuous η) (hbdd : ∃ C, ∀ θ, |η θ| ≤ C) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ latentMean η (Ghat n ω : Measure Θ)) atTop
      (𝓝 (latentMean η (G : Measure Θ))) := by
  filter_upwards [hconv] with ω hω; exact tendsto_latentMean_of_tendsto hω hcont hbdd

/-- Almost-sure weak convergence of random probability measures implies almost-sure plug-in
consistency for continuous bounded vector-valued functionals `η : Θ → Fin p → ℝ`. -/
theorem ae_tendsto_latentMean_pi_of_ae_tendsto {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Ghat : ℕ → Ω → ProbabilityMeasure Θ} {G : ProbabilityMeasure Θ}
    (hconv : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Ghat n ω) atTop (𝓝 G))
    {p : ℕ} {η : Θ → Fin p → ℝ} (hcont : Continuous η)
    (hbdd : ∃ C, ∀ θ j, |η θ j| ≤ C) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ latentMean η (Ghat n ω : Measure Θ)) atTop
      (𝓝 (latentMean η (G : Measure Θ))) := by
  rcases hbdd with ⟨C, hC⟩
  have hcoord : ∀ j : Fin p, ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ latentMean (fun θ ↦ η θ j) (Ghat n ω : Measure Θ)) atTop
        (𝓝 (latentMean (fun θ ↦ η θ j) (G : Measure Θ))) := fun j ↦
    ae_tendsto_latentMean_of_ae_tendsto hconv ((continuous_apply j).comp hcont) ⟨C, fun θ ↦ hC θ j⟩
  rw [← ae_all_iff] at hcoord
  have hint_mem : ∀ (μ : ProbabilityMeasure Θ), Integrable η (μ : Measure Θ) := fun μ ↦ by
    refine Integrable.of_bound hcont.measurable.aestronglyMeasurable (max C 0) ?_
    filter_upwards with θ
    rw [pi_norm_le_iff_of_nonneg (le_max_right C 0)]
    exact fun j ↦ by simpa [Real.norm_eq_abs] using (hC θ j).trans (le_max_left C 0)
  filter_upwards [hcoord] with ω hω
  rw [tendsto_pi_nhds]
  exact fun j ↦ by simpa only [latentMean_eval (hint_mem _) j] using hω j

end PlugInConsistency

/-! ### Unbiased sample-mean estimation and strong law -/

section SampleMean

variable {Θ 𝒴 E : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝒴]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Tower identity on a mixture measure `G.bind K`: if `η(θ) = ∫ y, h y ∂(K θ)` `G`-a.e.,
then `latentMean η G = ∫ y, h y ∂(G.bind K)`. -/
theorem latentMean_eq_integral_bind {G : Measure Θ} {K : Θ → Measure 𝒴}
    (hK : AEMeasurable K G) {h : 𝒴 → E} {η : Θ → E}
    (hη : ∀ᵐ θ ∂G, η θ = ∫ y, h y ∂(K θ)) (hh : Integrable h (G.bind K)) :
    latentMean η G = ∫ y, h y ∂(G.bind K) := by
  rw [Measure.integral_bind hK hh, latentMean_apply]; exact integral_congr_ae hη

/-- Finite-sample unbiasedness of `(n : ℝ)⁻¹ • ∑ i : Fin n, h (Y i ω)` for `latentMean η G`
when each observation `Y i` has marginal law `G.bind K` and `0 < n`. -/
theorem integral_sampleMean_eq_latentMean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {G : Measure Θ} {K : Θ → Measure 𝒴} (hK : AEMeasurable K G)
    {h : 𝒴 → E} {η : Θ → E} (hη : ∀ᵐ θ ∂G, η θ = ∫ y, h y ∂(K θ))
    (hh : Integrable h (G.bind K)) {n : ℕ} (hn : 0 < n) {Y : Fin n → Ω → 𝒴}
    (hY : ∀ i, HasLaw (Y i) (G.bind K) P) :
    ∫ ω, (n : ℝ)⁻¹ • ∑ i : Fin n, h (Y i ω) ∂P = latentMean η G := by
  have hint_i : ∀ i : Fin n, Integrable (fun ω ↦ h (Y i ω)) P := fun i ↦ by
    have hmap : Integrable h (P.map (Y i)) := (hY i).map_eq.symm ▸ hh
    exact (integrable_map_measure hmap.1 (hY i).aemeasurable).mp hmap
  rw [integral_smul, integral_finsetSum _ (fun i _ ↦ hint_i i)]
  have heq_i : ∀ i : Fin n, ∫ ω, h (Y i ω) ∂P = latentMean η G := fun i ↦ by
    rw [← integral_map (hY i).aemeasurable ((hY i).map_eq.symm ▸ hh.1),
      (hY i).map_eq, latentMean_eq_integral_bind hK hη hh]
  simp only [heq_i, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'),
    one_smul]

/-- Real-valued specialization of `integral_sampleMean_eq_latentMean` with scalar multiplication
written as `(n : ℝ)⁻¹ * ∑ i : Fin n, h (Y i ω)`. -/
theorem integral_sampleMean_real_eq_latentMean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {G : Measure Θ} {K : Θ → Measure 𝒴} (hK : AEMeasurable K G)
    {h : 𝒴 → ℝ} {η : Θ → ℝ} (hη : ∀ᵐ θ ∂G, η θ = ∫ y, h y ∂(K θ))
    (hh : Integrable h (G.bind K)) {n : ℕ} (hn : 0 < n) {Y : Fin n → Ω → 𝒴}
    (hY : ∀ i, HasLaw (Y i) (G.bind K) P) :
    ∫ ω, (n : ℝ)⁻¹ * ∑ i : Fin n, h (Y i ω) ∂P = latentMean η G := by
  simpa only [smul_eq_mul] using integral_sampleMean_eq_latentMean hK hη hh hn hY

/-- Strong law of large numbers for an i.i.d. sequence `Y : ℕ → Ω → 𝒴` drawn from `G.bind K`:
the sample mean `(n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, h (Y i ω)` converges `P`-a.s. to
`latentMean η G`. -/
theorem ae_tendsto_sampleMean_latentMean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    {G : Measure Θ} {K : Θ → Measure 𝒴} (hK : AEMeasurable K G)
    {h : 𝒴 → E} {η : Θ → E} (hη : ∀ᵐ θ ∂G, η θ = ∫ y, h y ∂(K θ))
    (hh : Integrable h (G.bind K)) {Y : ℕ → Ω → 𝒴}
    (hY_ind : iIndepFun Y P) (hY_law : ∀ i, HasLaw (Y i) (G.bind K) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, h (Y i ω)) atTop
      (𝓝 (latentMean η G)) := by
  have hint0 : Integrable (fun ω ↦ h (Y 0 ω)) P := by
    have hmap : Integrable h (P.map (Y 0)) := (hY_law 0).map_eq.symm ▸ hh
    exact (integrable_map_measure hmap.1 (hY_law 0).aemeasurable).mp hmap
  have hae_m : ∀ i, AEMeasurable h (P.map (Y i)) := fun i ↦ by
    rw [(hY_law i).map_eq]; exact hh.1.aemeasurable
  have hindep : Pairwise (Function.onFun (· ⟂ᵢ[P] ·) fun i ω ↦ h (Y i ω)) := fun i j hij ↦ by
    have hcomp := (hY_ind.comp₀ (fun _ ↦ h) (fun k ↦ (hY_law k).aemeasurable) hae_m).indepFun hij
    simpa only [Function.onFun, Function.comp_def] using hcomp
  have hident : ∀ i, IdentDistrib (fun ω ↦ h (Y i ω)) (fun ω ↦ h (Y 0 ω)) P P := fun i ↦
    ({ aemeasurable_fst := (hY_law i).aemeasurable
       aemeasurable_snd := (hY_law 0).aemeasurable
       map_eq := (hY_law i).map_eq.trans (hY_law 0).map_eq.symm } :
      IdentDistrib (Y i) (Y 0) P P).comp_of_aemeasurable (hae_m i)
  have hlim : ∫ ω, h (Y 0 ω) ∂P = latentMean η G := by
    rw [← integral_map (hY_law 0).aemeasurable ((hY_law 0).map_eq.symm ▸ hh.1),
      (hY_law 0).map_eq, latentMean_eq_integral_bind hK hη hh]
  simpa only [hlim] using strong_law_ae (fun i ω ↦ h (Y i ω)) hint0 hindep hident

/-- Real-valued strong law of large numbers for an i.i.d. sequence `Y : ℕ → Ω → 𝒴` drawn from
`G.bind K`, showing `(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, h (Y i ω)` converges `P`-a.s. to
`latentMean η G`. -/
theorem ae_tendsto_sampleMean_real_latentMean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {G : Measure Θ} {K : Θ → Measure 𝒴} (hK : AEMeasurable K G)
    {h : 𝒴 → ℝ} {η : Θ → ℝ} (hη : ∀ᵐ θ ∂G, η θ = ∫ y, h y ∂(K θ))
    (hh : Integrable h (G.bind K)) {Y : ℕ → Ω → 𝒴}
    (hY_ind : iIndepFun Y P) (hY_law : ∀ i, HasLaw (Y i) (G.bind K) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, h (Y i ω)) atTop
      (𝓝 (latentMean η G)) := by
  simpa only [smul_eq_mul] using ae_tendsto_sampleMean_latentMean hK hη hh hY_ind hY_law

end SampleMean

/-! ### Sample likelihood, SPMLE, and identifiability -/

section LikelihoodAndIdentifiability

variable {Θ 𝒴 : Type*} [MeasurableSpace Θ]

/-- Sample likelihood $L_n(G) = \prod_{i=1}^n f_G(Y_i)$ of a mixing measure `G`. -/
def sampleLik {n : ℕ} (f : Θ → 𝒴 → ℝ) (Y : Fin n → 𝒴) (G : Measure Θ) : ℝ :=
  ∏ i : Fin n, mixtureDensity f G (Y i)

/-- Explicit equational unfolding of `sampleLik`. -/
lemma sampleLik_def {n : ℕ} (f : Θ → 𝒴 → ℝ) (Y : Fin n → 𝒴) (G : Measure Θ) :
    sampleLik f Y G = ∏ i : Fin n, mixtureDensity f G (Y i) := rfl

@[simp, grind =]
lemma sampleLik_apply {n : ℕ} (f : Θ → 𝒴 → ℝ) (Y : Fin n → 𝒴) (G : Measure Θ) :
    sampleLik f Y G = ∏ i : Fin n, mixtureDensity f G (Y i) := rfl

/-- Sample log-likelihood $\ell_n(G) = \sum_{i=1}^n \log f_G(Y_i)$ of a mixing measure `G`. -/
def sampleLogLik {n : ℕ} (f : Θ → 𝒴 → ℝ) (Y : Fin n → 𝒴) (G : Measure Θ) : ℝ :=
  ∑ i : Fin n, Real.log (mixtureDensity f G (Y i))

/-- Explicit equational unfolding of `sampleLogLik`. -/
lemma sampleLogLik_def {n : ℕ} (f : Θ → 𝒴 → ℝ) (Y : Fin n → 𝒴) (G : Measure Θ) :
    sampleLogLik f Y G = ∑ i : Fin n, Real.log (mixtureDensity f G (Y i)) := rfl

@[simp, grind =]
lemma sampleLogLik_apply {n : ℕ} (f : Θ → 𝒴 → ℝ) (Y : Fin n → 𝒴) (G : Measure Θ) :
    sampleLogLik f Y G = ∑ i : Fin n, Real.log (mixtureDensity f G (Y i)) := rfl

/-- Nonnegativity of `sampleLik` when all sample mixture densities are nonnegative. -/
lemma sampleLik_nonneg {n : ℕ} {f : Θ → 𝒴 → ℝ} {Y : Fin n → 𝒴} {G : Measure Θ}
    (hnn : ∀ i, 0 ≤ mixtureDensity f G (Y i)) : 0 ≤ sampleLik f Y G :=
  Finset.prod_nonneg fun i _ ↦ hnn i

/-- Positivity of `sampleLik` when all sample mixture densities are strictly positive. -/
lemma sampleLik_pos {n : ℕ} {f : Θ → 𝒴 → ℝ} {Y : Fin n → 𝒴} {G : Measure Θ}
    (hpos : ∀ i, 0 < mixtureDensity f G (Y i)) : 0 < sampleLik f Y G :=
  Finset.prod_pos fun i _ ↦ hpos i

/-- If all sample mixture densities are nonnegative and `sampleLik` is strictly positive, then
every sample mixture density is strictly positive. -/
lemma forall_pos_of_pos_sampleLik {n : ℕ} {f : Θ → 𝒴 → ℝ} {Y : Fin n → 𝒴} {G : Measure Θ}
    (hnn : ∀ i, 0 ≤ mixtureDensity f G (Y i)) (hpos : 0 < sampleLik f Y G) (i : Fin n) :
    0 < mixtureDensity f G (Y i) := by
  by_contra hle
  exact hpos.ne' (Finset.prod_eq_zero (Finset.mem_univ i) (le_antisymm (not_lt.mp hle) (hnn i)))

/-- `Real.log (sampleLik f Y G) = sampleLogLik f Y G` when all sample mixture densities are
strictly positive. -/
lemma log_sampleLik_eq_sampleLogLik {n : ℕ} {f : Θ → 𝒴 → ℝ} {Y : Fin n → 𝒴} {G : Measure Θ}
    (hpos : ∀ i, 0 < mixtureDensity f G (Y i)) :
    Real.log (sampleLik f Y G) = sampleLogLik f Y G := by
  rw [sampleLik_apply, sampleLogLik_apply, Real.log_prod]
  exact fun i _ ↦ (hpos i).ne'

/-- Predicate characterizing a semiparametric maximum likelihood estimator (SPMLE) `Ghat` over a
nonparametric class `𝒢 : Set (Measure Θ)` given observations `Y : Fin n → 𝒴`. -/
def IsSPMLE {n : ℕ} (𝒢 : Set (Measure Θ)) (f : Θ → 𝒴 → ℝ) (Y : Fin n → 𝒴)
    (Ghat : Measure Θ) : Prop :=
  Ghat ∈ 𝒢 ∧ (∀ i, 0 ≤ mixtureDensity f Ghat (Y i)) ∧
    ∀ G ∈ 𝒢, (∀ i, 0 ≤ mixtureDensity f G (Y i)) → sampleLik f Y G ≤ sampleLik f Y Ghat

/-- Explicit equational unfolding of `IsSPMLE`. -/
lemma isSPMLE_def {n : ℕ} (𝒢 : Set (Measure Θ)) (f : Θ → 𝒴 → ℝ) (Y : Fin n → 𝒴)
    (Ghat : Measure Θ) : IsSPMLE 𝒢 f Y Ghat = (Ghat ∈ 𝒢 ∧ (∀ i, 0 ≤ mixtureDensity f Ghat (Y i)) ∧
      ∀ G ∈ 𝒢, (∀ i, 0 ≤ mixtureDensity f G (Y i)) → sampleLik f Y G ≤ sampleLik f Y Ghat) := rfl

@[simp, grind =]
lemma isSPMLE_iff {n : ℕ} (𝒢 : Set (Measure Θ)) (f : Θ → 𝒴 → ℝ) (Y : Fin n → 𝒴)
    (Ghat : Measure Θ) : IsSPMLE 𝒢 f Y Ghat ↔ Ghat ∈ 𝒢 ∧ (∀ i, 0 ≤ mixtureDensity f Ghat (Y i)) ∧
      ∀ G ∈ 𝒢, (∀ i, 0 ≤ mixtureDensity f G (Y i)) → sampleLik f Y G ≤ sampleLik f Y Ghat := Iff.rfl

/-- Equivalence between `IsSPMLE` and maximization of the log-likelihood `sampleLogLik` when
all sample mixture densities under `Ghat` are strictly positive. -/
theorem isSPMLE_iff_sampleLogLik {n : ℕ} {𝒢 : Set (Measure Θ)} {f : Θ → 𝒴 → ℝ}
    {Y : Fin n → 𝒴} {Ghat : Measure Θ} (hpos : ∀ i, 0 < mixtureDensity f Ghat (Y i)) :
    IsSPMLE 𝒢 f Y Ghat ↔ Ghat ∈ 𝒢 ∧
      ∀ G ∈ 𝒢, (∀ i, 0 < mixtureDensity f G (Y i)) →
        sampleLogLik f Y G ≤ sampleLogLik f Y Ghat := by
  constructor
  · rintro ⟨hmem, _, hmax⟩
    refine ⟨hmem, fun G hG hGpos ↦ ?_⟩
    rw [← log_sampleLik_eq_sampleLogLik hGpos, ← log_sampleLik_eq_sampleLogLik hpos]
    exact Real.log_le_log (sampleLik_pos hGpos) (hmax G hG fun i ↦ (hGpos i).le)
  · rintro ⟨hmem, hmax⟩
    refine ⟨hmem, fun i ↦ (hpos i).le, fun G hG hGnn ↦ ?_⟩
    by_cases hGpos : ∀ i, 0 < mixtureDensity f G (Y i)
    · have hlog : sampleLogLik f Y G ≤ sampleLogLik f Y Ghat := hmax G hG hGpos
      rw [← log_sampleLik_eq_sampleLogLik hGpos, ← log_sampleLik_eq_sampleLogLik hpos] at hlog
      exact (Real.log_le_log_iff (sampleLik_pos hGpos) (sampleLik_pos hpos)).mp hlog
    · push Not at hGpos; rcases hGpos with ⟨i, hi⟩
      rw [sampleLik_apply, Finset.prod_eq_zero (Finset.mem_univ i) (le_antisymm hi (hGnn i))]
      exact (sampleLik_pos hpos).le

/-- Model identifiability of `(𝒢, f)` with respect to a dominating measure `μ`: equality of
mixture densities `μ`-a.e. implies equality of mixing measures in `𝒢`. -/
def IsIdentifiableMixture [MeasurableSpace 𝒴] (μ : Measure 𝒴) (𝒢 : Set (Measure Θ))
    (f : Θ → 𝒴 → ℝ) : Prop :=
  ∀ ⦃G₁ G₂⦄, G₁ ∈ 𝒢 → G₂ ∈ 𝒢 → mixtureDensity f G₁ =ᵐ[μ] mixtureDensity f G₂ → G₁ = G₂

/-- Explicit equational unfolding of `IsIdentifiableMixture`. -/
lemma isIdentifiableMixture_def [MeasurableSpace 𝒴] (μ : Measure 𝒴) (𝒢 : Set (Measure Θ))
    (f : Θ → 𝒴 → ℝ) : IsIdentifiableMixture μ 𝒢 f =
      (∀ ⦃G₁ G₂⦄, G₁ ∈ 𝒢 → G₂ ∈ 𝒢 → mixtureDensity f G₁ =ᵐ[μ] mixtureDensity f G₂ → G₁ = G₂) := rfl

@[simp, grind =]
lemma isIdentifiableMixture_iff [MeasurableSpace 𝒴] (μ : Measure 𝒴) (𝒢 : Set (Measure Θ))
    (f : Θ → 𝒴 → ℝ) : IsIdentifiableMixture μ 𝒢 f ↔ ∀ ⦃G₁ G₂⦄,
      G₁ ∈ 𝒢 → G₂ ∈ 𝒢 → mixtureDensity f G₁ =ᵐ[μ] mixtureDensity f G₂ → G₁ = G₂ := Iff.rfl

/-- Functional identifiability: equality of mixture densities `μ`-a.e. for two mixing measures in
`𝒢` implies equality of the target functional `η : Measure Θ → E`. -/
def IsIdentifiableFunctional [MeasurableSpace 𝒴] {E : Type*} (μ : Measure 𝒴)
    (𝒢 : Set (Measure Θ)) (f : Θ → 𝒴 → ℝ) (η : Measure Θ → E) : Prop :=
  ∀ ⦃G₁ G₂⦄, G₁ ∈ 𝒢 → G₂ ∈ 𝒢 → mixtureDensity f G₁ =ᵐ[μ] mixtureDensity f G₂ → η G₁ = η G₂

/-- Explicit equational unfolding of `IsIdentifiableFunctional`. -/
lemma isIdentifiableFunctional_def [MeasurableSpace 𝒴] {E : Type*} (μ : Measure 𝒴)
    (𝒢 : Set (Measure Θ)) (f : Θ → 𝒴 → ℝ) (η : Measure Θ → E) : IsIdentifiableFunctional μ 𝒢 f η =
      (∀ ⦃G₁ G₂⦄, G₁ ∈ 𝒢 → G₂ ∈ 𝒢 → mixtureDensity f G₁ =ᵐ[μ] mixtureDensity f G₂ → η G₁ = η G₂) :=
  rfl

@[simp, grind =]
lemma isIdentifiableFunctional_iff [MeasurableSpace 𝒴] {E : Type*} (μ : Measure 𝒴)
    (𝒢 : Set (Measure Θ)) (f : Θ → 𝒴 → ℝ) (η : Measure Θ → E) : IsIdentifiableFunctional μ 𝒢 f η ↔
      ∀ ⦃G₁ G₂⦄, G₁ ∈ 𝒢 → G₂ ∈ 𝒢 → mixtureDensity f G₁ =ᵐ[μ] mixtureDensity f G₂ → η G₁ = η G₂ :=
  Iff.rfl

/-- Identifiability of the latent mean functional `latentMean g` under `(μ, 𝒢, f)`. -/
def IsIdentifiableLatentMean [MeasurableSpace 𝒴] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (μ : Measure 𝒴) (𝒢 : Set (Measure Θ)) (f : Θ → 𝒴 → ℝ)
    (g : Θ → E) : Prop := IsIdentifiableFunctional μ 𝒢 f (latentMean g)

/-- Explicit equational unfolding of `IsIdentifiableLatentMean`. -/
lemma isIdentifiableLatentMean_def [MeasurableSpace 𝒴] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (μ : Measure 𝒴) (𝒢 : Set (Measure Θ)) (f : Θ → 𝒴 → ℝ) (g : Θ → E) :
    IsIdentifiableLatentMean μ 𝒢 f g = IsIdentifiableFunctional μ 𝒢 f (latentMean g) := rfl

@[simp, grind =]
lemma isIdentifiableLatentMean_iff [MeasurableSpace 𝒴] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (μ : Measure 𝒴) (𝒢 : Set (Measure Θ)) (f : Θ → 𝒴 → ℝ) (g : Θ → E) :
    IsIdentifiableLatentMean μ 𝒢 f g ↔ ∀ ⦃G₁ G₂⦄, G₁ ∈ 𝒢 → G₂ ∈ 𝒢 →
      mixtureDensity f G₁ =ᵐ[μ] mixtureDensity f G₂ → latentMean g G₁ = latentMean g G₂ := Iff.rfl

/-- Model identifiability implies identifiability of every functional on `𝒢`. -/
theorem IsIdentifiableMixture.isIdentifiableFunctional [MeasurableSpace 𝒴] {E : Type*}
    {μ : Measure 𝒴} {𝒢 : Set (Measure Θ)} {f : Θ → 𝒴 → ℝ}
    (hid : IsIdentifiableMixture μ 𝒢 f) (η : Measure Θ → E) :
    IsIdentifiableFunctional μ 𝒢 f η := fun _ _ hG₁ hG₂ hfg ↦ congrArg η (hid hG₁ hG₂ hfg)

/-- Model identifiability implies identifiability of every latent mean functional `latentMean g`. -/
theorem IsIdentifiableMixture.isIdentifiableLatentMean [MeasurableSpace 𝒴] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure 𝒴} {𝒢 : Set (Measure Θ)}
    {f : Θ → 𝒴 → ℝ} (hid : IsIdentifiableMixture μ 𝒢 f) (g : Θ → E) :
    IsIdentifiableLatentMean μ 𝒢 f g := hid.isIdentifiableFunctional (latentMean g)

end LikelihoodAndIdentifiability

/-! ### Posterior mean and Greenshtein–Ritov self-consistency -/

section SelfConsistency

variable {Θ 𝒴 : Type*} [MeasurableSpace Θ]

/-- Posterior expectation $\mathbb{E}_G[\eta(\theta) \mid Y = y] =
(\int \eta(\theta) f(\theta, y)\, dG(\theta)) / f_G(y)$ under mixing distribution `G`. -/
def posteriorMean (f : Θ → 𝒴 → ℝ) (η : Θ → ℝ) (G : Measure Θ) (y : 𝒴) : ℝ :=
  (∫ θ, η θ * f θ y ∂G) / mixtureDensity f G y

/-- Explicit equational unfolding of `posteriorMean`. -/
lemma posteriorMean_def (f : Θ → 𝒴 → ℝ) (η : Θ → ℝ) (G : Measure Θ) (y : 𝒴) :
    posteriorMean f η G y = (∫ θ, η θ * f θ y ∂G) / mixtureDensity f G y := rfl

@[simp, grind =]
lemma posteriorMean_apply (f : Θ → 𝒴 → ℝ) (η : Θ → ℝ) (G : Measure Θ) (y : 𝒴) :
    posteriorMean f η G y = (∫ θ, η θ * f θ y ∂G) / mixtureDensity f G y := rfl

/-- Posterior mean of a constant function equals that constant whenever `mixtureDensity f G y ≠ 0`.
-/
lemma posteriorMean_const (f : Θ → 𝒴 → ℝ) (c : ℝ) (G : Measure Θ) {y : 𝒴}
    (hne : mixtureDensity f G y ≠ 0) :
    posteriorMean f (fun _ ↦ c) G y = c := by
  rw [posteriorMean_apply, integral_const_mul, ← mixtureDensity_apply, mul_div_cancel_right₀ c hne]

/-- **Greenshtein–Ritov self-consistency identity (bounded case)**: for any SPMLE `Ghat` over all
probability measures with `0 < mixtureDensity f Ghat (Y i)` and `Integrable (f · (Y i)) Ghat`,
and any bounded measurable `η : Θ → ℝ`, the plug-in latent mean equals the empirical average of the
posterior means `n⁻¹ * ∑ i, posteriorMean f η Ghat (Y i)`. -/
theorem latentMean_eq_avg_posteriorMean_of_bounded {n : ℕ} (hn : 0 < n)
    {f : Θ → 𝒴 → ℝ} {Y : Fin n → 𝒴} {Ghat : Measure Θ}
    (hspmle : IsSPMLE {G : Measure Θ | IsProbabilityMeasure G} f Y Ghat)
    (hpos : ∀ i, 0 < mixtureDensity f Ghat (Y i))
    (hf_int : ∀ i, Integrable (fun θ ↦ f θ (Y i)) Ghat)
    {η : Θ → ℝ} (hη_meas : Measurable η) (hη_bdd : ∃ M, ∀ θ, |η θ| ≤ M) :
    latentMean η Ghat = (n : ℝ)⁻¹ * ∑ i : Fin n, posteriorMean f η Ghat (Y i) := by
  have : IsProbabilityMeasure Ghat := hspmle.1
  have : Nonempty Θ := nonempty_of_isProbabilityMeasure Ghat
  rcases hη_bdd with ⟨M, hM⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM (Classical.arbitrary Θ))
  let μ₀ : ℝ := latentMean η Ghat
  have hη_int : Integrable η Ghat := Integrable.of_bound hη_meas.aestronglyMeasurable M
    (ae_of_all _ fun θ ↦ by simpa [Real.norm_eq_abs] using hM θ)
  have hμ₀_abs : |μ₀| ≤ M := by
    calc |μ₀| = ‖∫ θ, η θ ∂Ghat‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ θ, ‖η θ‖ ∂Ghat := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : Θ, M ∂Ghat := integral_mono hη_int.norm (integrable_const M) fun θ ↦ by
        simpa [Real.norm_eq_abs] using hM θ
      _ = M := by simp
  have hdiff_bdd : ∀ θ, |η θ - μ₀| ≤ 2 * M := fun θ ↦
    (abs_sub (η θ) μ₀).trans (by linarith [hM θ, hμ₀_abs])
  let a : Fin n → ℝ := fun i ↦ mixtureDensity f Ghat (Y i)
  let b : Fin n → ℝ := fun i ↦ ∫ θ, (η θ - μ₀) * f θ (Y i) ∂Ghat
  have hb_int : ∀ i, Integrable (fun θ ↦ (η θ - μ₀) * f θ (Y i)) Ghat := fun i ↦
    (hf_int i).bdd_mul (hη_meas.sub measurable_const).aestronglyMeasurable
      (ae_of_all _ fun θ ↦ by simpa [Real.norm_eq_abs] using hdiff_bdd θ)
  let δ : ℝ := (2 * M + 1)⁻¹
  have hδ : 0 < δ := inv_pos.mpr (by linarith)
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let r_min : ℝ := Finset.univ.inf' Finset.univ_nonempty fun i ↦ a i / (|b i| + 1)
  have hr_min : 0 < r_min := by
    rw [Finset.lt_inf'_iff]; exact fun i _ ↦ div_pos (hpos i) (by linarith [abs_nonneg (b i)])
  let ε : ℝ := min δ r_min
  have hε : 0 < ε := lt_min hδ hr_min
  let w : ℝ → Θ → ℝ := fun t θ ↦ 1 + t * (η θ - μ₀)
  let Gt : ℝ → Measure Θ := fun t ↦ Ghat.withDensity fun θ ↦ ENNReal.ofReal (w t θ)
  have hw_lt1 : ∀ {t : ℝ}, |t| < ε → ∀ θ, |t * (η θ - μ₀)| < 1 := fun {t} ht θ ↦ by
    have htδ : |t| < δ := ht.trans_le (min_le_left _ _)
    rw [abs_mul]
    calc |t| * |η θ - μ₀| ≤ |t| * (2 * M) := mul_le_mul_of_nonneg_left (hdiff_bdd θ) (abs_nonneg t)
      _ ≤ δ * (2 * M) := mul_le_mul_of_nonneg_right htδ.le (by linarith)
      _ = (2 * M) / (2 * M + 1) := by simp [δ, div_eq_inv_mul]
      _ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hw_pos : ∀ {t : ℝ}, |t| < ε → ∀ θ, 0 < w t θ := fun {t} ht θ ↦ by
    linarith [neg_abs_le (t * (η θ - μ₀)), hw_lt1 ht θ]
  have hGt_prob : ∀ {t : ℝ}, |t| < ε → IsProbabilityMeasure (Gt t) := fun {t} ht ↦ by
    refine ⟨?_⟩
    have hw_meas : Measurable (w t) := by fun_prop
    have hw_int : Integrable (w t) Ghat := Integrable.of_bound hw_meas.aestronglyMeasurable 2
      (ae_of_all _ fun θ ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (hw_pos ht θ)]
        linarith [le_abs_self (t * (η θ - μ₀)), hw_lt1 ht θ])
    have h2 : ∫ θ, t * (η θ - μ₀) ∂Ghat = 0 := by
      rw [integral_const_mul, integral_sub hη_int (integrable_const μ₀), integral_const,
        probReal_univ, one_smul]; simp [μ₀]
    have hint2 : Integrable (fun θ ↦ t * (η θ - μ₀)) Ghat :=
      (hη_int.sub (integrable_const μ₀)).const_mul t
    have hint_w : ∫ θ, w t θ ∂Ghat = 1 := by
      change ∫ θ, (1 : ℝ) + t * (η θ - μ₀) ∂Ghat = 1
      rw [integral_add (integrable_const 1) hint2]
      simp [h2]
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hw_int (ae_of_all _ fun θ ↦ (hw_pos ht θ).le),
      hint_w, ENNReal.ofReal_one]
  have hGt_dens : ∀ {t : ℝ}, |t| < ε → ∀ i,
      mixtureDensity f (Gt t) (Y i) = a i + t * b i := fun {t} ht i ↦ by
    have hw_meas : Measurable (w t) := by fun_prop
    rw [mixtureDensity_apply, TauCeti.Probability.integral_withDensity_ofReal hw_meas.aemeasurable
      (ae_of_all _ fun θ ↦ (hw_pos ht θ).le)]
    have hsplit : (fun θ ↦ w t θ • f θ (Y i)) =
        fun θ ↦ f θ (Y i) + t * ((η θ - μ₀) * f θ (Y i)) := by
      ext θ; simp only [w, smul_eq_mul]; ring
    rw [hsplit, integral_add (hf_int i) ((hb_int i).const_mul t), integral_const_mul]; rfl
  have ha_t_pos : ∀ {t : ℝ}, |t| < ε → ∀ i, 0 < a i + t * b i := fun {t} ht i ↦ by
    have htr : |t| < a i / (|b i| + 1) :=
      (ht.trans_le (min_le_right _ _)).trans_le (Finset.inf'_le _ (Finset.mem_univ i))
    have hmul : |t * b i| < a i := by
      rw [abs_mul]
      calc |t| * |b i| ≤ (a i / (|b i| + 1)) * |b i| :=
          mul_le_mul_of_nonneg_right htr.le (abs_nonneg _)
        _ = a i * (|b i| / (|b i| + 1)) := by ring
        _ < a i * 1 := mul_lt_mul_of_pos_left
          ((div_lt_one (by linarith [abs_nonneg (b i)])).mpr (by linarith)) (hpos i)
        _ = a i := mul_one _
    linarith [neg_abs_le (t * b i)]
  let φ : ℝ → ℝ := fun t ↦ ∑ i : Fin n, Real.log (a i + t * b i)
  have hmax_φ : IsLocalMax φ 0 := by
    have hmax_log := (isSPMLE_iff_sampleLogLik hpos).mp hspmle |>.2
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hε) fun t ht ↦ ?_
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    have hle := hmax_log (Gt t) (hGt_prob ht) fun i ↦ by rw [hGt_dens ht i]; exact ha_t_pos ht i
    have hφ_t : φ t = sampleLogLik f Y (Gt t) := by simp only [φ, sampleLogLik_apply, hGt_dens ht]
    have hφ_0 : φ 0 = sampleLogLik f Y Ghat := by
      simp only [φ, sampleLogLik_apply, zero_mul, add_zero, a]
    rwa [hφ_t, hφ_0]
  have hderiv_φ : HasDerivAt φ (∑ i : Fin n, b i / a i) 0 := by
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have hlin : HasDerivAt (fun t ↦ a i + t * b i) (b i) 0 := by
      simpa using ((hasDerivAt_id 0).mul_const (b i)).const_add (a i)
    have ha0 : a i + 0 * b i ≠ 0 := by dsimp only [a]; simpa using (hpos i).ne'
    simpa using hlin.log ha0
  have hzero : ∑ i : Fin n, b i / a i = 0 := hmax_φ.hasDerivAt_eq_zero hderiv_φ
  have hterm : ∀ i, b i / a i = posteriorMean f η Ghat (Y i) - μ₀ := fun i ↦ by
    have hb_eq : b i = (∫ θ, η θ * f θ (Y i) ∂Ghat) - μ₀ * a i := by
      have hηf_int : Integrable (fun θ ↦ η θ * f θ (Y i)) Ghat :=
        (hf_int i).bdd_mul hη_meas.aestronglyMeasurable
          (ae_of_all _ fun θ ↦ by simpa [Real.norm_eq_abs] using hM θ)
      have hsplit : (fun θ ↦ (η θ - μ₀) * f θ (Y i)) =
          fun θ ↦ η θ * f θ (Y i) - μ₀ * f θ (Y i) := by ext θ; ring
      simp only [b, hsplit, integral_sub hηf_int ((hf_int i).const_mul μ₀), integral_const_mul, a,
        mixtureDensity_apply]
    rw [hb_eq, sub_div, mul_div_cancel_right₀ _ (hpos i).ne', posteriorMean_apply]
  simp only [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, sub_eq_zero] at hzero
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  calc μ₀ = ((n : ℝ) * μ₀) / (n : ℝ) := by rw [mul_div_cancel_left₀ _ hn0]
    _ = (∑ i : Fin n, posteriorMean f η Ghat (Y i)) / (n : ℝ) := by rw [← hzero]
    _ = (n : ℝ)⁻¹ * ∑ i : Fin n, posteriorMean f η Ghat (Y i) := by rw [div_eq_inv_mul]

/-- **Greenshtein–Ritov self-consistency identity (general integrable case)**: for any SPMLE
`Ghat` over all probability measures with `0 < mixtureDensity f Ghat (Y i)` and
`Integrable (f · (Y i)) Ghat`, and any `η : Θ → ℝ` integrable against `Ghat` with
`Integrable (fun θ ↦ η θ * f θ (Y i)) Ghat` for every `i`, the plug-in latent mean equals the
empirical average of the posterior means `n⁻¹ * ∑ i, posteriorMean f η Ghat (Y i)`. -/
theorem latentMean_eq_avg_posteriorMean {n : ℕ} (hn : 0 < n)
    {f : Θ → 𝒴 → ℝ} {Y : Fin n → 𝒴} {Ghat : Measure Θ}
    (hspmle : IsSPMLE {G : Measure Θ | IsProbabilityMeasure G} f Y Ghat)
    (hpos : ∀ i, 0 < mixtureDensity f Ghat (Y i))
    (hf_int : ∀ i, Integrable (fun θ ↦ f θ (Y i)) Ghat)
    {η : Θ → ℝ} (hη_int : Integrable η Ghat)
    (hηf_int : ∀ i, Integrable (fun θ ↦ η θ * f θ (Y i)) Ghat) :
    latentMean η Ghat = (n : ℝ)⁻¹ * ∑ i : Fin n, posteriorMean f η Ghat (Y i) := by
  let η' : Θ → ℝ := hη_int.aestronglyMeasurable.mk η
  have hη'_eq : η' =ᵐ[Ghat] η := hη_int.aestronglyMeasurable.ae_eq_mk.symm
  have hη'_meas : Measurable η' := hη_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hη'_int : Integrable η' Ghat := hη_int.congr hη'_eq.symm
  have hη'f_int : ∀ i, Integrable (fun θ ↦ η' θ * f θ (Y i)) Ghat := fun i ↦
    (hηf_int i).congr (hη'_eq.symm.mono fun θ hθ ↦ by dsimp only; rw [hθ])
  let ηM : ℕ → Θ → ℝ := fun M θ ↦ max (-(M : ℝ)) (min (M : ℝ) (η' θ))
  have hηM_meas : ∀ M, Measurable (ηM M) := fun M ↦
    measurable_const.max (measurable_const.min hη'_meas)
  have hηM_bdd : ∀ M θ, |ηM M θ| ≤ (M : ℝ) := fun M θ ↦
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) M])
      (min_le_left _ _)⟩
  have hηM_abs_le : ∀ M θ, |ηM M θ| ≤ |η' θ| := fun M θ ↦ by
    have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    rcases le_total (η' θ) (-(M : ℝ)) with hlo | hlo
    · have hmin : min (M : ℝ) (η' θ) = η' θ := min_eq_right (hlo.trans (by linarith))
      rw [show ηM M θ = -(M : ℝ) from by simp [ηM, hmin, hlo], abs_neg, abs_of_nonneg hM0,
        abs_of_nonpos (hlo.trans (by linarith))]; linarith
    · rcases le_total (η' θ) (M : ℝ) with hhi | hhi
      · simp [ηM, min_eq_right hhi, hlo]
      · simp [ηM, abs_of_nonneg hM0, abs_of_nonneg (hM0.trans hhi), hhi]
  have hηM_tendsto : ∀ θ, Tendsto (fun M : ℕ ↦ ηM M θ) atTop (𝓝 (η' θ)) := fun θ ↦ by
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_ge |η' θ|
    refine Filter.eventually_atTop.mpr ⟨N, fun M hMN ↦ ?_⟩
    rcases abs_le.mp (hN.trans (Nat.cast_le.mpr hMN)) with ⟨h1, h2⟩
    simp [ηM, min_eq_right h2, max_eq_right h1]
  have hid_M : ∀ M : ℕ,
      latentMean (ηM M) Ghat = (n : ℝ)⁻¹ * ∑ i : Fin n, posteriorMean f (ηM M) Ghat (Y i) :=
    fun M ↦ latentMean_eq_avg_posteriorMean_of_bounded hn hspmle hpos hf_int (hηM_meas M)
      ⟨M, hηM_bdd M⟩
  have hLHS : Tendsto (fun M : ℕ ↦ latentMean (ηM M) Ghat) atTop (𝓝 (latentMean η' Ghat)) :=
    tendsto_integral_of_dominated_convergence (fun θ ↦ |η' θ|)
      (fun M ↦ (hηM_meas M).aestronglyMeasurable) hη'_int.abs
      (fun M ↦ ae_of_all _ fun θ ↦ by simpa [Real.norm_eq_abs] using hηM_abs_le M θ)
      (ae_of_all _ hηM_tendsto)
  have hRHS_i : ∀ i : Fin n, Tendsto (fun M : ℕ ↦ posteriorMean f (ηM M) Ghat (Y i)) atTop
      (𝓝 (posteriorMean f η' Ghat (Y i))) := fun i ↦ by
    simp only [posteriorMean_apply]
    refine Tendsto.div_const ?_ (mixtureDensity f Ghat (Y i))
    exact tendsto_integral_of_dominated_convergence (fun θ ↦ |η' θ * f θ (Y i)|)
      (fun M ↦ (hηM_meas M).aestronglyMeasurable.mul (hf_int i).1)
      (hη'f_int i).abs
      (fun M ↦ ae_of_all _ fun θ ↦ by
        simpa [Real.norm_eq_abs, abs_mul] using
          mul_le_mul_of_nonneg_right (hηM_abs_le M θ) (abs_nonneg (f θ (Y i))))
      (ae_of_all _ fun θ ↦ (hηM_tendsto θ).mul_const (f θ (Y i)))
  have hsum_tendsto : ∀ s : Finset (Fin n),
      Tendsto (fun M : ℕ ↦ ∑ i ∈ s, posteriorMean f (ηM M) Ghat (Y i)) atTop
        (𝓝 (∑ i ∈ s, posteriorMean f η' Ghat (Y i))) := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => simpa only [Finset.sum_insert hi] using (hRHS_i i).add ih
  have hRHS := (hsum_tendsto Finset.univ).const_mul (n : ℝ)⁻¹
  have h_eq' : latentMean η' Ghat = (n : ℝ)⁻¹ * ∑ i : Fin n, posteriorMean f η' Ghat (Y i) :=
    tendsto_nhds_unique (hLHS.congr fun M ↦ hid_M M) hRHS
  have hL_eq : latentMean η' Ghat = latentMean η Ghat := integral_congr_ae hη'_eq
  have hR_eq : ∀ i, posteriorMean f η' Ghat (Y i) = posteriorMean f η Ghat (Y i) := fun i ↦ by
    simp only [posteriorMean_apply]; congr 1
    exact integral_congr_ae (hη'_eq.mono fun θ hθ ↦ by dsimp only; rw [hθ])
  simpa only [hL_eq, hR_eq] using h_eq'

end SelfConsistency


end Papers.arxiv_2607_07516
