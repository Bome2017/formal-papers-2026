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

public import Papers.arxiv_2607_07516.CompleteCaseAndUniqueness
public import TauCeti.MeasureTheory.Measure.Weighted

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Count
import TauCeti.Probability.Density

/-!
# Censored and Truncated Empirical Bayes Mixture Models and SPMLE Uniqueness

Measure-theoretic formulation and fitted-density uniqueness of semiparametric maximum likelihood
estimators (SPMLEs) under censored and truncated observation mechanisms, together with the
acceptance-weighted prior reparametrization $G^A$ and inverse-probability recovery of latent
functional means $\eta_G$.

## Main declarations

- **Acceptance probabilities**: `Papers.«arxiv-2607.07516».acceptProb`,
  `Papers.«arxiv-2607.07516».mixAcceptProb`,
  `Papers.«arxiv-2607.07516».mixAcceptProb_eq_setIntegral_mixtureDensity`,
  `Papers.«arxiv-2607.07516».one_sub_mixAcceptProb_eq_integral`,
  `Papers.«arxiv-2607.07516».one_sub_mixAcceptProb_eq_setIntegral_compl`.
- **Censored mixture model and fitted-density uniqueness**:
  `Papers.«arxiv-2607.07516».censoredKernel`,
  `Papers.«arxiv-2607.07516».censoredObs`,
  `Papers.«arxiv-2607.07516».mixtureDensity_censoredKernel_some`,
  `Papers.«arxiv-2607.07516».mixtureDensity_censoredKernel_none`,
  `Papers.«arxiv-2607.07516».censored_mixtureDensity_eq_of_isSPMLE`,
  `Papers.«arxiv-2607.07516».censored_indicator_eq_of_isSPMLE`,
  `Papers.«arxiv-2607.07516».censored_realIndicator_eq_of_isSPMLE`,
  `Papers.«arxiv-2607.07516».censored_one_sub_mixAcceptProb_eq_of_isSPMLE`,
  `Papers.«arxiv-2607.07516».exists_censored_isSPMLE_mixAcceptProb_ne_of_forall_some`.
- **Truncated mixture model, `G^A` reparametrization, convexity, and SPMLE uniqueness**:
  `Papers.«arxiv-2607.07516».truncatedKernel`,
  `Papers.«arxiv-2607.07516».truncatedPrior`,
  `Papers.«arxiv-2607.07516».truncatedMixtureDensity`,
  `Papers.«arxiv-2607.07516».truncatedSampleLik`,
  `Papers.«arxiv-2607.07516».truncatedSampleLogLik`,
  `Papers.«arxiv-2607.07516».IsTruncatedSPMLE`,
  `Papers.«arxiv-2607.07516».isProbabilityMeasure_truncatedPrior`,
  `Papers.«arxiv-2607.07516».truncatedMixtureDensity_eq_mixtureDensity_truncatedPrior`,
  `Papers.«arxiv-2607.07516».truncatedMixtureDensity_ae_eq_mixtureDensity_truncatedPrior`,
  `Papers.«arxiv-2607.07516».image_truncatedPrior_eq`,
  `Papers.«arxiv-2607.07516».isMeasureConvex_truncatedPriorTarget`,
  `Papers.«arxiv-2607.07516».truncatedMixtureDensity_linearFractional_convexComb`,
  `Papers.«arxiv-2607.07516».truncatedMixtureDensity_eq_of_isTruncatedSPMLE`.
- **Inverse-probability recovery of latent means from `G^A`**:
  `Papers.«arxiv-2607.07516».weighted_truncatedPrior_inv`,
  `Papers.«arxiv-2607.07516».integrable_inv_acceptProb_truncatedPrior`,
  `Papers.«arxiv-2607.07516».integrable_div_acceptProb_truncatedPrior_iff`,
  `Papers.«arxiv-2607.07516».integral_inv_acceptProb_truncatedPrior`,
  `Papers.«arxiv-2607.07516».latentMean_eq_div_integral_truncatedPrior`.

## Source correspondence

From `ConsistentVerII2.tex`:
- **Section 4.2** (`\label{sec:trunc}`, lines 386–419):
  - Acceptance probabilities $P_\theta(A)$ and $P_G(A)$: `acceptProb`, `mixAcceptProb`,
    `mixAcceptProb_eq_setIntegral_mixtureDensity`, `one_sub_mixAcceptProb_eq_setIntegral_compl`.
  - Censored model (lines 388–390, 409–410) and censored half of `\label{lem:mainTruncated}`
    (line 415): `censoredKernel`, `censoredObs`, `censored_mixtureDensity_eq_of_isSPMLE`,
    `censored_indicator_eq_of_isSPMLE`, `censored_realIndicator_eq_of_isSPMLE`,
    `censored_one_sub_mixAcceptProb_eq_of_isSPMLE`.
  - Truncated reparametrization `\label{eq:trun}` (lines 393–404): `truncatedKernel`,
    `truncatedPrior`, `truncatedMixtureDensity`, `isProbabilityMeasure_truncatedPrior`,
    `truncatedMixtureDensity_eq_mixtureDensity_truncatedPrior`,
    `truncatedMixtureDensity_ae_eq_mixtureDensity_truncatedPrior`.
  - Convexity of $\{G^A\}$ and truncated half of `\label{lem:mainTruncated}` (lines 415–419):
    `image_truncatedPrior_eq`, `isMeasureConvex_truncatedPriorTarget`,
    `isTruncatedSPMLE_iff_isSPMLE_truncatedPrior`,
    `truncatedMixtureDensity_linearFractional_convexComb`,
    `truncatedMixtureDensity_eq_of_isTruncatedSPMLE`.
- **Section 4.5** (lines 769–772): inverse-probability recovery of $\eta_G$ from the
  acceptance-weighted mixing distribution $G^A$ (`latentMean_eq_div_integral_truncatedPrior`,
  `weighted_truncatedPrior_inv`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2607_07516

/-! ### Component and mixture acceptance probabilities -/

section ComponentAcceptProb

variable {Θ 𝒴 : Type*} [MeasurableSpace 𝒴]

/-- Component acceptance probability $P_\theta(A) = \int_A f(\theta, y)\, d\mu(y)$ of an
observation region `A` under dominating measure `μ` and component density `f θ`. -/
def acceptProb (μ : Measure 𝒴) (f : Θ → 𝒴 → ℝ) (A : Set 𝒴) (θ : Θ) : ℝ := ∫ y in A, f θ y ∂μ

lemma acceptProb_def (μ : Measure 𝒴) (f : Θ → 𝒴 → ℝ) (A : Set 𝒴) :
    acceptProb μ f A = fun θ ↦ ∫ y in A, f θ y ∂μ := rfl

@[simp, grind =] lemma acceptProb_apply (μ : Measure 𝒴) (f : Θ → 𝒴 → ℝ) (A : Set 𝒴) (θ : Θ) :
    acceptProb μ f A θ = ∫ y in A, f θ y ∂μ := rfl

/-- Acceptance probability of the empty region vanishes. -/
lemma acceptProb_empty (μ : Measure 𝒴) (f : Θ → 𝒴 → ℝ) (θ : Θ) : acceptProb μ f ∅ θ = 0 := by
  simp [acceptProb_apply]

/-- Acceptance probability of the full sample space equals the total integral of `f θ`. -/
lemma acceptProb_univ (μ : Measure 𝒴) (f : Θ → 𝒴 → ℝ) (θ : Θ) :
    acceptProb μ f Set.univ θ = ∫ y, f θ y ∂μ := by simp [acceptProb_apply]

/-- Nonnegativity of `acceptProb` on a measurable region `A` when `f θ` is nonnegative on `A`. -/
lemma acceptProb_nonneg {μ : Measure 𝒴} {f : Θ → 𝒴 → ℝ} {A : Set 𝒴} (hA : MeasurableSet A)
    {θ : Θ} (hf : ∀ y ∈ A, 0 ≤ f θ y) : 0 ≤ acceptProb μ f A θ := setIntegral_nonneg hA hf

/-- Pointwise nonnegativity specialization of `acceptProb_nonneg` without measurability of `A`. -/
lemma acceptProb_nonneg_of_nonneg {μ : Measure 𝒴} {f : Θ → 𝒴 → ℝ} {A : Set 𝒴} {θ : Θ}
    (hf : ∀ y, 0 ≤ f θ y) : 0 ≤ acceptProb μ f A θ := integral_nonneg hf

/-- Upper bound `acceptProb μ f A θ ≤ 1` when `f θ` is a nonnegative `μ`-probability density. -/
lemma acceptProb_le_one {μ : Measure 𝒴} {f : Θ → 𝒴 → ℝ} {A : Set 𝒴} {θ : Θ}
    (hf_nn : ∀ y, 0 ≤ f θ y) (hf_one : ∫ y, f θ y ∂μ = 1) : acceptProb μ f A θ ≤ 1 := by
  have hf_int : Integrable (f θ) μ := by by_contra h; exact one_ne_zero (hf_one ▸ integral_undef h)
  rw [acceptProb_apply, ← hf_one]; exact setIntegral_le_integral hf_int (ae_of_all μ hf_nn)

/-- Two-sided bounds `0 ≤ acceptProb μ f A θ ≤ 1` for a nonnegative `μ`-probability density. -/
lemma acceptProb_mem_Icc {μ : Measure 𝒴} {f : Θ → 𝒴 → ℝ} {A : Set 𝒴} {θ : Θ}
    (hf_nn : ∀ y, 0 ≤ f θ y) (hf_one : ∫ y, f θ y ∂μ = 1) :
    acceptProb μ f A θ ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨acceptProb_nonneg_of_nonneg hf_nn, acceptProb_le_one hf_nn hf_one⟩

/-- Complement identity `1 - acceptProb μ f A θ = acceptProb μ f Aᶜ θ` for measurable `A`. -/
lemma one_sub_acceptProb_eq_compl {μ : Measure 𝒴} {f : Θ → 𝒴 → ℝ} {A : Set 𝒴} {θ : Θ}
    (hA : MeasurableSet A) (hf_one : ∫ y, f θ y ∂μ = 1) :
    1 - acceptProb μ f A θ = acceptProb μ f Aᶜ θ := by
  have hf_int : Integrable (f θ) μ := by by_contra h; exact one_ne_zero (hf_one ▸ integral_undef h)
  have hsum := integral_add_compl hA hf_int
  rw [acceptProb_apply, acceptProb_apply]; linarith

end ComponentAcceptProb

section MixAcceptProb

variable {Θ 𝒴 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝒴]

/-- Mixture acceptance probability $P_G(A) = \int_\Theta P_\theta(A)\, dG(\theta)$ under `G`. -/
def mixAcceptProb (μ : Measure 𝒴) (f : Θ → 𝒴 → ℝ) (A : Set 𝒴) (G : Measure Θ) : ℝ :=
  ∫ θ, acceptProb μ f A θ ∂G

lemma mixAcceptProb_def (μ : Measure 𝒴) (f : Θ → 𝒴 → ℝ) (A : Set 𝒴) :
    mixAcceptProb μ f A = fun G ↦ ∫ θ, acceptProb μ f A θ ∂G := rfl

@[simp, grind =] lemma mixAcceptProb_apply (μ : Measure 𝒴) (f : Θ → 𝒴 → ℝ) (A : Set 𝒴)
    (G : Measure Θ) : mixAcceptProb μ f A G = ∫ θ, acceptProb μ f A θ ∂G := rfl

/-- `mixAcceptProb` equals `latentMean` applied to `acceptProb`. -/
lemma mixAcceptProb_eq_latentMean (μ : Measure 𝒴) (f : Θ → 𝒴 → ℝ) (A : Set 𝒴) (G : Measure Θ) :
    mixAcceptProb μ f A G = latentMean (acceptProb μ f A) G := by
  rw [mixAcceptProb_apply, latentMean_apply]

/-- Mixture acceptance probability against the zero measure vanishes. -/
lemma mixAcceptProb_zero (μ : Measure 𝒴) (f : Θ → 𝒴 → ℝ) (A : Set 𝒴) :
    mixAcceptProb μ f A (0 : Measure Θ) = 0 := by rw [mixAcceptProb_eq_latentMean, latentMean_zero]

/-- Dirac mixture acceptance probability evaluates `acceptProb` at the atom. -/
lemma mixAcceptProb_dirac [MeasurableSingletonClass Θ] (μ : Measure 𝒴) (f : Θ → 𝒴 → ℝ)
    (A : Set 𝒴) (θ₀ : Θ) : mixAcceptProb μ f A (Measure.dirac θ₀) = acceptProb μ f A θ₀ := by
  rw [mixAcceptProb_eq_latentMean, latentMean_dirac]

/-- Additivity of `mixAcceptProb` in the mixing measure. -/
lemma mixAcceptProb_add {μ : Measure 𝒴} {f : Θ → 𝒴 → ℝ} {A : Set 𝒴} {G₀ G₁ : Measure Θ}
    (h₀ : Integrable (acceptProb μ f A) G₀) (h₁ : Integrable (acceptProb μ f A) G₁) :
    mixAcceptProb μ f A (G₀ + G₁) = mixAcceptProb μ f A G₀ + mixAcceptProb μ f A G₁ :=
  integral_add_measure h₀ h₁

/-- Scaling of `mixAcceptProb` under extended-real scalar multiplication of the mixing measure. -/
lemma mixAcceptProb_smul (μ : Measure 𝒴) (f : Θ → 𝒴 → ℝ) (A : Set 𝒴) (c : ℝ≥0∞)
    (G : Measure Θ) : mixAcceptProb μ f A (c • G) = c.toReal * mixAcceptProb μ f A G := by
  rw [mixAcceptProb_eq_latentMean, mixAcceptProb_eq_latentMean, latentMean_smul, smul_eq_mul]

/-- Scaling of `mixAcceptProb` under a nonnegative real scalar `ENNReal.ofReal c`. -/
lemma mixAcceptProb_ofReal_smul (μ : Measure 𝒴) (f : Θ → 𝒴 → ℝ) (A : Set 𝒴) {c : ℝ}
    (hc : 0 ≤ c) (G : Measure Θ) :
    mixAcceptProb μ f A (ENNReal.ofReal c • G) = c * mixAcceptProb μ f A G := by
  rw [mixAcceptProb_smul, ENNReal.toReal_ofReal hc]

/-- Linearity of `mixAcceptProb` along a binary convex combination of mixing measures. -/
lemma mixAcceptProb_convex_comb {μ : Measure 𝒴} {f : Θ → 𝒴 → ℝ} {A : Set 𝒴}
    {G₀ G₁ : Measure Θ} {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (h₀ : Integrable (acceptProb μ f A) G₀) (h₁ : Integrable (acceptProb μ f A) G₁) :
    mixAcceptProb μ f A (ENNReal.ofReal (1 - t) • G₀ + ENNReal.ofReal t • G₁) =
      (1 - t) * mixAcceptProb μ f A G₀ + t * mixAcceptProb μ f A G₁ := by
  rw [mixAcceptProb_add (h₀.smul_measure ENNReal.ofReal_ne_top)
    (h₁.smul_measure ENNReal.ofReal_ne_top),
    mixAcceptProb_ofReal_smul μ f A (sub_nonneg.mpr ht₁), mixAcceptProb_ofReal_smul μ f A ht₀]

/-- Linearity of `mixAcceptProb` along a convex combination with `ℝ≥0` weights. -/
lemma mixAcceptProb_convex_comb_nnreal {μ : Measure 𝒴} {f : Θ → 𝒴 → ℝ} {A : Set 𝒴}
    {G₀ G₁ : Measure Θ} (a b : ℝ≥0)
    (h₀ : Integrable (acceptProb μ f A) G₀) (h₁ : Integrable (acceptProb μ f A) G₁) :
    mixAcceptProb μ f A ((a : ℝ≥0∞) • G₀ + (b : ℝ≥0∞) • G₁) =
      (a : ℝ) * mixAcceptProb μ f A G₀ + (b : ℝ) * mixAcceptProb μ f A G₁ := by
  rw [mixAcceptProb_add (h₀.smul_measure ENNReal.coe_ne_top) (h₁.smul_measure ENNReal.coe_ne_top),
    mixAcceptProb_smul, mixAcceptProb_smul, ENNReal.coe_toReal, ENNReal.coe_toReal]

/-- Nonnegativity of `mixAcceptProb` when `acceptProb` is `G`-a.e. nonnegative. -/
lemma mixAcceptProb_nonneg {μ : Measure 𝒴} {f : Θ → 𝒴 → ℝ} {A : Set 𝒴} {G : Measure Θ}
    (h : 0 ≤ᵐ[G] acceptProb μ f A) : 0 ≤ mixAcceptProb μ f A G := integral_nonneg_of_ae h

/-- Measurability of `acceptProb μ f A` when `f` is jointly measurable and `μ` is s-finite. -/
lemma measurable_acceptProb (μ : Measure 𝒴) [SFinite μ] {f : Θ → 𝒴 → ℝ} (A : Set 𝒴)
    (hf : Measurable f.uncurry) : Measurable (acceptProb μ f A) := by
  rw [acceptProb_def]; exact hf.stronglyMeasurable.integral_prod_right.measurable

/-- Integrability of `acceptProb μ f A` under any finite measure `G` when `f` is a jointly
measurable nonnegative family of `μ`-probability densities. -/
lemma integrable_acceptProb_of_probDensity {μ : Measure 𝒴} [SFinite μ] {f : Θ → 𝒴 → ℝ}
    (A : Set 𝒴) (G : Measure Θ) [IsFiniteMeasure G] (hf : Measurable f.uncurry)
    (hf_nn : ∀ θ y, 0 ≤ f θ y) (hf_one : ∀ θ, ∫ y, f θ y ∂μ = 1) :
    Integrable (acceptProb μ f A) G := by
  refine Integrable.of_bound (measurable_acceptProb μ A hf).aestronglyMeasurable 1 ?_
  filter_upwards with θ
  rw [Real.norm_eq_abs, abs_of_nonneg (acceptProb_nonneg_of_nonneg (hf_nn θ))]
  exact acceptProb_le_one (hf_nn θ) (hf_one θ)

/-- Upper bound `mixAcceptProb μ f A G ≤ 1` when `G` is a probability measure and each `f θ` is
a nonnegative `μ`-probability density. -/
lemma mixAcceptProb_le_one {μ : Measure 𝒴} [SFinite μ] {f : Θ → 𝒴 → ℝ} (A : Set 𝒴)
    (G : Measure Θ) [IsProbabilityMeasure G] (hf : Measurable f.uncurry)
    (hf_nn : ∀ θ y, 0 ≤ f θ y) (hf_one : ∀ θ, ∫ y, f θ y ∂μ = 1) :
    mixAcceptProb μ f A G ≤ 1 := by
  rw [mixAcceptProb_apply]
  calc ∫ θ, acceptProb μ f A θ ∂G ≤ ∫ _ : Θ, (1 : ℝ) ∂G :=
        integral_mono (integrable_acceptProb_of_probDensity A G hf hf_nn hf_one)
          (integrable_const 1) fun θ ↦ acceptProb_le_one (hf_nn θ) (hf_one θ)
    _ = 1 := by simp

/-- Fubini identity `mixAcceptProb μ f A G = ∫ y in A, mixtureDensity f G y ∂μ` under product
integrability on `G.prod (μ.restrict A)`. -/
theorem mixAcceptProb_eq_setIntegral_mixtureDensity_of_integrable {μ : Measure 𝒴} [SFinite μ]
    {f : Θ → 𝒴 → ℝ} {A : Set 𝒴} {G : Measure Θ} [SFinite G]
    (hf_int : Integrable f.uncurry (G.prod (μ.restrict A))) :
    mixAcceptProb μ f A G = ∫ y in A, mixtureDensity f G y ∂μ := by
  rw [mixAcceptProb_apply]; simp only [acceptProb_apply, mixtureDensity_apply]
  exact integral_integral_swap hf_int

/-- Fubini identity `mixAcceptProb μ f A G = ∫ y in A, mixtureDensity f G y ∂μ` when `G` is a
finite measure and `f` is a jointly measurable nonnegative family of `μ`-probability densities. -/
theorem mixAcceptProb_eq_setIntegral_mixtureDensity {μ : Measure 𝒴} [SFinite μ]
    {f : Θ → 𝒴 → ℝ} (A : Set 𝒴) (G : Measure Θ) [IsFiniteMeasure G]
    (hf : Measurable f.uncurry) (hf_nn : ∀ θ y, 0 ≤ f θ y)
    (hf_one : ∀ θ, ∫ y, f θ y ∂μ = 1) :
    mixAcceptProb μ f A G = ∫ y in A, mixtureDensity f G y ∂μ := by
  refine mixAcceptProb_eq_setIntegral_mixtureDensity_of_integrable ⟨hf.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod _ hf.eNorm.aemeasurable]
  have hf_int : ∀ θ, Integrable (f θ) μ := fun θ ↦ by
    by_contra h; exact one_ne_zero (hf_one θ ▸ integral_undef h)
  have hle : ∀ θ, (∫⁻ y in A, ‖f θ y‖ₑ ∂μ) ≤ 1 := fun θ ↦ by
    calc ∫⁻ y in A, ‖f θ y‖ₑ ∂μ ≤ ∫⁻ y, ‖f θ y‖ₑ ∂μ := setLIntegral_le_lintegral _ _
      _ = ∫⁻ y, ENNReal.ofReal (f θ y) ∂μ := lintegral_congr fun y ↦ by
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hf_nn θ y)]
      _ = 1 := by
          rw [← ofReal_integral_eq_lintegral_ofReal (hf_int θ) (ae_of_all μ (hf_nn θ)),
            hf_one θ, ENNReal.ofReal_one]
  calc ∫⁻ θ, (∫⁻ y in A, ‖f θ y‖ₑ ∂μ) ∂G ≤ ∫⁻ _ : Θ, (1 : ℝ≥0∞) ∂G := lintegral_mono hle
    _ = G Set.univ := by simp
    _ < ⊤ := measure_lt_top G Set.univ

/-- Latent complement identity $1 - P_G(A) = \int_\Theta (1 - P_\theta(A))\, dG(\theta)$ for any
probability measure `G` under which `acceptProb μ f A` is integrable. -/
theorem one_sub_mixAcceptProb_eq_integral {μ : Measure 𝒴} {f : Θ → 𝒴 → ℝ} {A : Set 𝒴}
    {G : Measure Θ} [IsProbabilityMeasure G] (h_int : Integrable (acceptProb μ f A) G) :
    1 - mixAcceptProb μ f A G = ∫ θ, (1 - acceptProb μ f A θ) ∂G := by
  rw [integral_sub (integrable_const 1) h_int, integral_const, probReal_univ, one_smul,
    mixAcceptProb_apply]

/-- Marginal complement identity $1 - P_G(A) = \int_{A^c} f_G(y)\, d\mu(y)$ when `G` is a
probability measure, `A` is measurable, and `f` is a jointly measurable nonnegative family of
`μ`-probability densities. -/
theorem one_sub_mixAcceptProb_eq_setIntegral_compl {μ : Measure 𝒴} [SFinite μ]
    {f : Θ → 𝒴 → ℝ} {A : Set 𝒴} (hA : MeasurableSet A) (G : Measure Θ)
    [IsProbabilityMeasure G] (hf : Measurable f.uncurry) (hf_nn : ∀ θ y, 0 ≤ f θ y)
    (hf_one : ∀ θ, ∫ y, f θ y ∂μ = 1) :
    1 - mixAcceptProb μ f A G = ∫ y in Aᶜ, mixtureDensity f G y ∂μ := by
  rw [one_sub_mixAcceptProb_eq_integral (integrable_acceptProb_of_probDensity A G hf hf_nn hf_one)]
  have hcongr : (fun θ ↦ 1 - acceptProb μ f A θ) = acceptProb μ f Aᶜ :=
    funext fun θ ↦ one_sub_acceptProb_eq_compl hA (hf_one θ)
  rw [hcongr, ← mixAcceptProb_apply,
    mixAcceptProb_eq_setIntegral_mixtureDensity Aᶜ G hf hf_nn hf_one]

end MixAcceptProb

/-! ### Censored mixture model and fitted-density uniqueness -/

section CensoredObs

variable {𝒴 : Type*}

/-- Encoding of an indicator-censored observation pair `(y, b)` into `Option 𝒴`: `some y` when
`b = true` (observed) and `none` when `b = false` (censored). -/
def censoredObs (y : 𝒴) (b : Bool) : Option 𝒴 := if b then some y else none

lemma censoredObs_def (y : 𝒴) (b : Bool) : censoredObs y b = if b then some y else none := rfl

@[simp, grind =] lemma censoredObs_true (y : 𝒴) : censoredObs y true = some y := rfl

@[simp, grind =] lemma censoredObs_false (y : 𝒴) : censoredObs y false = none := rfl

end CensoredObs

section CensoredKernel

variable {Θ 𝒴 : Type*} [MeasurableSpace 𝒴]

/-- Component density kernel for a censored sample on `Option 𝒴`: an uncensored outcome
`some y` has density `A.indicator (f θ) y`, and a censored outcome `none` has probability mass
`1 - acceptProb μ f A θ`. -/
def censoredKernel (μ : Measure 𝒴) (f : Θ → 𝒴 → ℝ) (A : Set 𝒴) (θ : Θ) : Option 𝒴 → ℝ
  | some y => A.indicator (f θ) y
  | none => 1 - acceptProb μ f A θ

lemma censoredKernel_def (μ : Measure 𝒴) (f : Θ → 𝒴 → ℝ) (A : Set 𝒴) (θ : Θ) :
    censoredKernel μ f A θ = fun z ↦ match z with
      | some y => A.indicator (f θ) y
      | none => 1 - acceptProb μ f A θ := rfl

@[simp, grind =]
lemma censoredKernel_some (μ : Measure 𝒴) (f : Θ → 𝒴 → ℝ) (A : Set 𝒴) (θ : Θ) (y : 𝒴) :
    censoredKernel μ f A θ (some y) = A.indicator (f θ) y := rfl

@[simp, grind =]
lemma censoredKernel_none (μ : Measure 𝒴) (f : Θ → 𝒴 → ℝ) (A : Set 𝒴) (θ : Θ) :
    censoredKernel μ f A θ none = 1 - acceptProb μ f A θ := rfl

/-- Pointwise nonnegativity of `censoredKernel` when `f θ` is a nonnegative `μ`-probability
density. -/
lemma censoredKernel_nonneg {μ : Measure 𝒴} {f : Θ → 𝒴 → ℝ} {A : Set 𝒴} {θ : Θ}
    (hf_nn : ∀ y, 0 ≤ f θ y) (hf_one : ∫ y, f θ y ∂μ = 1) (z : Option 𝒴) :
    0 ≤ censoredKernel μ f A θ z := by
  cases z with
  | some y => exact Set.indicator_nonneg (fun _ _ ↦ hf_nn _) y
  | none => rw [censoredKernel_none]; linarith [acceptProb_le_one (A := A) hf_nn hf_one]

end CensoredKernel

section CensoredMixture

variable {Θ 𝒴 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝒴]

/-- Linearity of the censored mixture density at an observed value `some y`:
`mixtureDensity (censoredKernel μ f A) G (some y) = A.indicator (mixtureDensity f G) y`. -/
theorem mixtureDensity_censoredKernel_some (μ : Measure 𝒴) (f : Θ → 𝒴 → ℝ) (A : Set 𝒴)
    (G : Measure Θ) (y : 𝒴) :
    mixtureDensity (censoredKernel μ f A) G (some y) = A.indicator (mixtureDensity f G) y := by
  rw [mixtureDensity_apply]; by_cases hy : y ∈ A <;> simp [hy, mixtureDensity_apply]

/-- Evaluation of the censored mixture density at `none` ($P_G(A^c)$): for a probability measure
`G` under which `acceptProb μ f A` is integrable,
`mixtureDensity (censoredKernel μ f A) G none = 1 - mixAcceptProb μ f A G`. -/
theorem mixtureDensity_censoredKernel_none {μ : Measure 𝒴} {f : Θ → 𝒴 → ℝ} {A : Set 𝒴}
    (G : Measure Θ) [IsProbabilityMeasure G] (h_int : Integrable (acceptProb μ f A) G) :
    mixtureDensity (censoredKernel μ f A) G none = 1 - mixAcceptProb μ f A G := by
  rw [mixtureDensity_apply]; simp only [censoredKernel_none]
  exact (one_sub_mixAcceptProb_eq_integral h_int).symm

/-- Any observation `Z i = some y` in a censored sample with strictly positive sample likelihood
under an SPMLE must lie in the observation region `A`. -/
lemma mem_of_censored_isSPMLE_some {n : ℕ} {𝒢 : Set (Measure Θ)} {μ : Measure 𝒴}
    {f : Θ → 𝒴 → ℝ} {A : Set 𝒴} {Z : Fin n → Option 𝒴} {Ghat : Measure Θ}
    (hG : IsSPMLE 𝒢 (censoredKernel μ f A) Z Ghat)
    (hpos : 0 < sampleLik (censoredKernel μ f A) Z Ghat) {i : Fin n} {y : 𝒴}
    (hZi : Z i = some y) : y ∈ A := by
  have hpos_i : 0 < mixtureDensity (censoredKernel μ f A) Ghat (Z i) :=
    forall_pos_of_pos_sampleLik ((isSPMLE_iff _ _ _ _).mp hG).2.1 hpos i
  rw [hZi, mixtureDensity_censoredKernel_some] at hpos_i
  by_contra hy; simp [hy] at hpos_i

/-- Uniqueness of the fitted marginal density at every observed uncensored point `Z i = some y`
for any two censored SPMLEs over a measure-convex class `𝒢`. -/
theorem censored_mixtureDensity_eq_of_isSPMLE {n : ℕ} {𝒢 : Set (Measure Θ)} {μ : Measure 𝒴}
    {f : Θ → 𝒴 → ℝ} {A : Set 𝒴} {Z : Fin n → Option 𝒴} {G₁ G₂ : Measure Θ}
    (h𝒢 : IsMeasureConvex 𝒢) (hG₁ : IsSPMLE 𝒢 (censoredKernel μ f A) Z G₁)
    (hG₂ : IsSPMLE 𝒢 (censoredKernel μ f A) Z G₂)
    (hpos : 0 < sampleLik (censoredKernel μ f A) Z G₁)
    (h₁ : ∀ j, Integrable (fun θ ↦ censoredKernel μ f A θ (Z j)) G₁)
    (h₂ : ∀ j, Integrable (fun θ ↦ censoredKernel μ f A θ (Z j)) G₂)
    {i : Fin n} {y : 𝒴} (hZi : Z i = some y) :
    mixtureDensity f G₁ y = mixtureDensity f G₂ y := by
  have hy : y ∈ A := mem_of_censored_isSPMLE_some hG₁ hpos hZi
  simpa only [hZi, mixtureDensity_censoredKernel_some, Set.indicator_of_mem hy] using
    mixtureDensity_eq_of_isSPMLE h𝒢 hG₁ hG₂ hpos h₁ h₂ i

/-- Uniqueness of the censored nonresponse probability $P_{\hat G}(A^c) = 1 - P_{\hat G}(A)$ (and
consequently of $P_{\hat G}(A)$) for any two censored SPMLEs whenever at least one sample item is
censored (`∃ i, Z i = none`). -/
theorem censored_one_sub_mixAcceptProb_eq_of_isSPMLE {n : ℕ} {𝒢 : Set (Measure Θ)}
    {μ : Measure 𝒴} {f : Θ → 𝒴 → ℝ} {A : Set 𝒴} {Z : Fin n → Option 𝒴} {G₁ G₂ : Measure Θ}
    [IsProbabilityMeasure G₁] [IsProbabilityMeasure G₂] (h𝒢 : IsMeasureConvex 𝒢)
    (hG₁ : IsSPMLE 𝒢 (censoredKernel μ f A) Z G₁)
    (hG₂ : IsSPMLE 𝒢 (censoredKernel μ f A) Z G₂)
    (hpos : 0 < sampleLik (censoredKernel μ f A) Z G₁)
    (h₁ : ∀ j, Integrable (fun θ ↦ censoredKernel μ f A θ (Z j)) G₁)
    (h₂ : ∀ j, Integrable (fun θ ↦ censoredKernel μ f A θ (Z j)) G₂)
    (hcens : ∃ i, Z i = none) :
    1 - mixAcceptProb μ f A G₁ = 1 - mixAcceptProb μ f A G₂ ∧
      mixAcceptProb μ f A G₁ = mixAcceptProb μ f A G₂ := by
  rcases hcens with ⟨i, hZi⟩
  have hintA₁ : Integrable (acceptProb μ f A) G₁ := by
    have hnone : Integrable (fun θ ↦ 1 - acceptProb μ f A θ) G₁ := by
      simpa only [hZi, censoredKernel_none] using h₁ i
    exact ((integrable_const (1 : ℝ)).sub hnone).congr
      (ae_of_all _ fun θ ↦ sub_sub_cancel 1 (acceptProb μ f A θ))
  have hintA₂ : Integrable (acceptProb μ f A) G₂ := by
    have hnone : Integrable (fun θ ↦ 1 - acceptProb μ f A θ) G₂ := by
      simpa only [hZi, censoredKernel_none] using h₂ i
    exact ((integrable_const (1 : ℝ)).sub hnone).congr
      (ae_of_all _ fun θ ↦ sub_sub_cancel 1 (acceptProb μ f A θ))
  have heq := mixtureDensity_eq_of_isSPMLE h𝒢 hG₁ hG₂ hpos h₁ h₂ i
  rw [hZi, mixtureDensity_censoredKernel_none G₁ hintA₁,
    mixtureDensity_censoredKernel_none G₂ hintA₂] at heq
  exact ⟨heq, by linarith⟩

/-- Boolean-indicator form of censored SPMLE uniqueness: for observations encoded via
`Z i = censoredObs (Y i) (I i)`, every sample index satisfies
`mixtureDensity f G₁ (Y i) * (if I i then 1 else 0) =
mixtureDensity f G₂ (Y i) * (if I i then 1 else 0)`, and if `∃ i, I i = false` then
`1 - mixAcceptProb μ f A G₁ = 1 - mixAcceptProb μ f A G₂`. -/
theorem censored_indicator_eq_of_isSPMLE {n : ℕ} {𝒢 : Set (Measure Θ)} {μ : Measure 𝒴}
    {f : Θ → 𝒴 → ℝ} {A : Set 𝒴} {Y : Fin n → 𝒴} {I : Fin n → Bool} {G₁ G₂ : Measure Θ}
    [IsProbabilityMeasure G₁] [IsProbabilityMeasure G₂] (h𝒢 : IsMeasureConvex 𝒢)
    (hG₁ : IsSPMLE 𝒢 (censoredKernel μ f A) (fun i ↦ censoredObs (Y i) (I i)) G₁)
    (hG₂ : IsSPMLE 𝒢 (censoredKernel μ f A) (fun i ↦ censoredObs (Y i) (I i)) G₂)
    (hpos : 0 < sampleLik (censoredKernel μ f A) (fun i ↦ censoredObs (Y i) (I i)) G₁)
    (h₁ : ∀ j, Integrable (fun θ ↦ censoredKernel μ f A θ (censoredObs (Y j) (I j))) G₁)
    (h₂ : ∀ j, Integrable (fun θ ↦ censoredKernel μ f A θ (censoredObs (Y j) (I j))) G₂) :
    (∀ i, mixtureDensity f G₁ (Y i) * (if I i then 1 else 0) =
        mixtureDensity f G₂ (Y i) * (if I i then 1 else 0)) ∧
      ((∃ i, I i = false) → 1 - mixAcceptProb μ f A G₁ = 1 - mixAcceptProb μ f A G₂) := by
  refine ⟨fun i ↦ ?_, fun ⟨i, hi⟩ ↦
    (censored_one_sub_mixAcceptProb_eq_of_isSPMLE h𝒢 hG₁ hG₂ hpos h₁ h₂ ⟨i, by simp [hi]⟩).1⟩
  cases hIi : I i with
  | false => simp
  | true =>
      have hZi : censoredObs (Y i) (I i) = some (Y i) := by simp [hIi]
      have heq := censored_mixtureDensity_eq_of_isSPMLE h𝒢 hG₁ hG₂ hpos h₁ h₂ hZi
      simp only [ite_true, mul_one, heq]

/-- Real `{0, 1}`-indicator form of censored SPMLE uniqueness: for `R : Fin n → ℝ` with
`R i ∈ {0, 1}` and censored observations `censoredObs (Y i) (decide (R i = 1))`, every index
satisfies `mixtureDensity f G₁ (Y i) * R i = mixtureDensity f G₂ (Y i) * R i`, and if
`∃ i, R i = 0` then `1 - mixAcceptProb μ f A G₁ = 1 - mixAcceptProb μ f A G₂`. -/
theorem censored_realIndicator_eq_of_isSPMLE {n : ℕ} {𝒢 : Set (Measure Θ)} {μ : Measure 𝒴}
    {f : Θ → 𝒴 → ℝ} {A : Set 𝒴} {Y : Fin n → 𝒴} {R : Fin n → ℝ} {G₁ G₂ : Measure Θ}
    [IsProbabilityMeasure G₁] [IsProbabilityMeasure G₂] (hR : ∀ i, R i ∈ ({0, 1} : Set ℝ))
    (h𝒢 : IsMeasureConvex 𝒢)
    (hG₁ : IsSPMLE 𝒢 (censoredKernel μ f A) (fun i ↦ censoredObs (Y i) (decide (R i = 1))) G₁)
    (hG₂ : IsSPMLE 𝒢 (censoredKernel μ f A) (fun i ↦ censoredObs (Y i) (decide (R i = 1))) G₂)
    (hpos : 0 < sampleLik (censoredKernel μ f A)
      (fun i ↦ censoredObs (Y i) (decide (R i = 1))) G₁)
    (h₁ : ∀ j, Integrable (fun θ ↦
      censoredKernel μ f A θ (censoredObs (Y j) (decide (R j = 1)))) G₁)
    (h₂ : ∀ j, Integrable (fun θ ↦
      censoredKernel μ f A θ (censoredObs (Y j) (decide (R j = 1)))) G₂) :
    (∀ i, mixtureDensity f G₁ (Y i) * R i = mixtureDensity f G₂ (Y i) * R i) ∧
      ((∃ i, R i = 0) → 1 - mixAcceptProb μ f A G₁ = 1 - mixAcceptProb μ f A G₂) := by
  have hbool := censored_indicator_eq_of_isSPMLE h𝒢 hG₁ hG₂ hpos h₁ h₂
  refine ⟨fun i ↦ ?_, fun ⟨i, hi0⟩ ↦ hbool.2 ⟨i, decide_eq_false (by linarith)⟩⟩
  have hRi : (if decide (R i = 1) then (1 : ℝ) else 0) = R i := by
    rcases hR i with h0 | h1
    · rw [h0]; norm_num
    · rw [Set.mem_singleton_iff.mp h1]; norm_num
  simpa only [hRi] using hbool.1 i

end CensoredMixture

/-- Sharpness of the censored-observation hypothesis: when no sample item is censored
(`Z i = some (Y i)` for every `i : Fin n`), there exist a genuine probability-density kernel
`f : Bool → Fin 3 → ℝ` with respect to counting measure on `Fin 3`, a measurable observation
region `A`, and two censored SPMLEs `G₁, G₂` over `{G | IsProbabilityMeasure G}` with strictly
positive likelihood such that `1 - mixAcceptProb Measure.count f A G₁ ≠
1 - mixAcceptProb Measure.count f A G₂`. -/
theorem exists_censored_isSPMLE_mixAcceptProb_ne_of_forall_some (n : ℕ) :
    ∃ (f : Bool → Fin 3 → ℝ) (A : Set (Fin 3)) (Y : Fin n → Fin 3) (G₁ G₂ : Measure Bool),
      MeasurableSet A ∧ (∀ θ y, 0 ≤ f θ y) ∧
      (∀ θ, ∫ y, f θ y ∂(Measure.count : Measure (Fin 3)) = 1) ∧ (∀ i, Y i ∈ A) ∧
      IsSPMLE {G : Measure Bool | IsProbabilityMeasure G}
        (censoredKernel Measure.count f A) (fun i ↦ some (Y i)) G₁ ∧
      IsSPMLE {G : Measure Bool | IsProbabilityMeasure G}
        (censoredKernel Measure.count f A) (fun i ↦ some (Y i)) G₂ ∧
      0 < sampleLik (censoredKernel Measure.count f A) (fun i ↦ some (Y i)) G₁ ∧
      1 - mixAcceptProb Measure.count f A G₁ ≠ 1 - mixAcceptProb Measure.count f A G₂ := by
  let f : Bool → Fin 3 → ℝ := fun θ y ↦ match θ, y.val with
    | false, 0 => 1 / 2 | false, 1 => 1 / 2 | false, _ => 0
    | true, 0 => 1 / 2 | true, 2 => 1 / 2 | true, _ => 0
  let A : Set (Fin 3) := {0, 1}
  let Y : Fin n → Fin 3 := fun _ ↦ 0
  let G₁ : Measure Bool := Measure.dirac false
  let G₂ : Measure Bool := Measure.dirac true
  have hf_nn : ∀ θ y, 0 ≤ f θ y := fun θ y ↦ by fin_cases y <;> cases θ <;> simp [f]
  have hf_one : ∀ θ, ∫ y, f θ y ∂(Measure.count : Measure (Fin 3)) = 1 := fun θ ↦ by
    rw [integral_fintype Integrable.of_finite, Fin.sum_univ_three]
    cases θ <;> simp [f, Measure.real] <;> norm_num
  have hY_mem : ∀ i, Y i ∈ A := fun _ ↦ by simp [Y, A]
  have hf0 : ∀ θ, f θ 0 = 1 / 2 := fun θ ↦ by cases θ <;> rfl
  have hdens_prob : ∀ G : Measure Bool, IsProbabilityMeasure G →
      ∀ i : Fin n, mixtureDensity (censoredKernel Measure.count f A) G (some (Y i)) = 1 / 2 := by
    intro G hG i; have : IsProbabilityMeasure G := hG
    rw [mixtureDensity_censoredKernel_some, Set.indicator_of_mem (hY_mem i), mixtureDensity_apply]
    simp only [Y, hf0, integral_const, probReal_univ, one_smul]
  have hisSPMLE : ∀ Ghat : Measure Bool, IsProbabilityMeasure Ghat →
      IsSPMLE {G : Measure Bool | IsProbabilityMeasure G}
        (censoredKernel Measure.count f A) (fun i ↦ some (Y i)) Ghat := fun Ghat hGhat ↦ by
    rw [isSPMLE_iff]
    refine ⟨hGhat, fun i ↦ by rw [hdens_prob Ghat hGhat i]; norm_num, fun G hG _ ↦ ?_⟩
    rw [sampleLik_apply, sampleLik_apply]
    simp only [hdens_prob G hG, hdens_prob Ghat hGhat, le_rfl]
  refine ⟨f, A, Y, G₁, G₂, MeasurableSet.of_discrete, hf_nn, hf_one, hY_mem,
    hisSPMLE G₁ inferInstance, hisSPMLE G₂ inferInstance, ?_, ?_⟩
  · rw [sampleLik_apply]
    exact Finset.prod_pos fun i _ ↦ by rw [hdens_prob G₁ inferInstance i]; norm_num
  · have hacc : ∀ θ, acceptProb Measure.count f A θ = f θ 0 + f θ 1 := fun θ ↦ by
      rw [acceptProb_apply, ← integral_indicator MeasurableSet.of_discrete,
        integral_fintype Integrable.of_finite, Fin.sum_univ_three]
      simp [A, Measure.real]
    have hP₁ : mixAcceptProb Measure.count f A G₁ = 1 := by
      rw [mixAcceptProb_dirac, hacc]; norm_num [f]
    have hP₂ : mixAcceptProb Measure.count f A G₂ = 1 / 2 := by
      rw [mixAcceptProb_dirac, hacc]; norm_num [f]
    rw [hP₁, hP₂]; norm_num

/-! ### Truncated mixture model, `G^A` reparametrization, convexity, and SPMLE uniqueness -/

section TruncatedKernel

variable {Θ 𝒴 : Type*} [MeasurableSpace 𝒴]

/-- Truncated component density $f^A(y \mid \theta) = \mathbf{1}_A(y) f(\theta, y) / P_\theta(A)$
supported on the observation region `A`. -/
def truncatedKernel (μ : Measure 𝒴) (f : Θ → 𝒴 → ℝ) (A : Set 𝒴) (θ : Θ) (y : 𝒴) : ℝ :=
  A.indicator (f θ) y / acceptProb μ f A θ

lemma truncatedKernel_def (μ : Measure 𝒴) (f : Θ → 𝒴 → ℝ) (A : Set 𝒴) :
    truncatedKernel μ f A = fun θ y ↦ A.indicator (f θ) y / acceptProb μ f A θ := rfl

@[simp, grind =]
lemma truncatedKernel_apply (μ : Measure 𝒴) (f : Θ → 𝒴 → ℝ) (A : Set 𝒴) (θ : Θ) (y : 𝒴) :
    truncatedKernel μ f A θ y = A.indicator (f θ) y / acceptProb μ f A θ := rfl

/-- Pointwise nonnegativity of `truncatedKernel` when `f θ` is nonnegative. -/
lemma truncatedKernel_nonneg {μ : Measure 𝒴} {f : Θ → 𝒴 → ℝ} {A : Set 𝒴} {θ : Θ} {y : 𝒴}
    (hf : ∀ z, 0 ≤ f θ z) : 0 ≤ truncatedKernel μ f A θ y :=
  div_nonneg (Set.indicator_nonneg (fun _ _ ↦ hf _) y) (acceptProb_nonneg_of_nonneg hf)

/-- When `A` is measurable and `0 < acceptProb μ f A θ`, `truncatedKernel μ f A θ` integrates to
`1` against `μ`. -/
lemma integral_truncatedKernel_eq_one {μ : Measure 𝒴} {f : Θ → 𝒴 → ℝ} {A : Set 𝒴} {θ : Θ}
    (hA : MeasurableSet A) (hpos : 0 < acceptProb μ f A θ) :
    ∫ y, truncatedKernel μ f A θ y ∂μ = 1 := by
  simp only [truncatedKernel_apply]
  rw [integral_div, integral_indicator hA, ← acceptProb_apply, div_self hpos.ne']

end TruncatedKernel

private lemma pos_lintegral_toNNReal_of_forall_pos {Θ : Type*} [MeasurableSpace Θ] {g : Θ → ℝ}
    {H : Measure Θ} [IsProbabilityMeasure H] (hg_pos : ∀ θ, 0 < g θ) (hg_meas : Measurable g) :
    0 < ∫⁻ θ, ((Real.toNNReal (g θ) : ℝ≥0) : ℝ≥0∞) ∂H := by
  by_contra hle
  have h0 : ∫⁻ θ, ((Real.toNNReal (g θ) : ℝ≥0) : ℝ≥0∞) ∂H = 0 :=
    nonpos_iff_eq_zero.mp (not_lt.mp hle)
  have hae := (lintegral_eq_zero_iff
    (measurable_real_toNNReal.comp hg_meas).coe_nnreal_ennreal).mp h0
  have hfalse : ∀ᵐ _ : Θ ∂H, False := by
    filter_upwards [hae] with θ hθ
    exact (ENNReal.ofReal_pos.mpr (hg_pos θ)).ne' hθ
  have huniv : H Set.univ = 0 := by simpa using ae_iff.mp hfalse
  exact one_ne_zero (measure_univ (μ := H) ▸ huniv)

section TruncatedMixture

variable {Θ 𝒴 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝒴]

/-- Acceptance-weighted mixing measure $G^A$ obtained by weighting `G` by
`θ ↦ Real.toNNReal (acceptProb μ f A θ)` and normalizing by total acceptance mass. -/
def truncatedPrior (μ : Measure 𝒴) (f : Θ → 𝒴 → ℝ) (A : Set 𝒴) (G : Measure Θ) : Measure Θ :=
  G.weighted (fun θ ↦ Real.toNNReal (acceptProb μ f A θ))

lemma truncatedPrior_def (μ : Measure 𝒴) (f : Θ → 𝒴 → ℝ) (A : Set 𝒴) (G : Measure Θ) :
    truncatedPrior μ f A G = G.weighted (fun θ ↦ Real.toNNReal (acceptProb μ f A θ)) := rfl

@[simp, grind =]
lemma truncatedPrior_apply (μ : Measure 𝒴) (f : Θ → 𝒴 → ℝ) (A : Set 𝒴) (G : Measure Θ) :
    truncatedPrior μ f A G = G.weighted (fun θ ↦ Real.toNNReal (acceptProb μ f A θ)) := rfl

/-- Observed marginal density $f_G^A(y) = \mathbf{1}_A(y) f_G(y) / P_G(A)$ under truncation to
the observation region `A`. -/
def truncatedMixtureDensity (μ : Measure 𝒴) (f : Θ → 𝒴 → ℝ) (A : Set 𝒴) (G : Measure Θ)
    (y : 𝒴) : ℝ := A.indicator (mixtureDensity f G) y / mixAcceptProb μ f A G

lemma truncatedMixtureDensity_def (μ : Measure 𝒴) (f : Θ → 𝒴 → ℝ) (A : Set 𝒴) (G : Measure Θ) :
    truncatedMixtureDensity μ f A G =
      fun y ↦ A.indicator (mixtureDensity f G) y / mixAcceptProb μ f A G := rfl

@[simp, grind =]
lemma truncatedMixtureDensity_apply (μ : Measure 𝒴) (f : Θ → 𝒴 → ℝ) (A : Set 𝒴)
    (G : Measure Θ) (y : 𝒴) :
    truncatedMixtureDensity μ f A G y =
      A.indicator (mixtureDensity f G) y / mixAcceptProb μ f A G := rfl

/-- Evaluation of `truncatedMixtureDensity` at a point `y ∈ A`. -/
lemma truncatedMixtureDensity_of_mem {μ : Measure 𝒴} {f : Θ → 𝒴 → ℝ} {A : Set 𝒴}
    (G : Measure Θ) {y : 𝒴} (hy : y ∈ A) :
    truncatedMixtureDensity μ f A G y = mixtureDensity f G y / mixAcceptProb μ f A G := by
  rw [truncatedMixtureDensity_apply, Set.indicator_of_mem hy]

/-- Evaluation of `truncatedMixtureDensity` outside `A`. -/
lemma truncatedMixtureDensity_of_notMem {μ : Measure 𝒴} {f : Θ → 𝒴 → ℝ} {A : Set 𝒴}
    (G : Measure Θ) {y : 𝒴} (hy : y ∉ A) : truncatedMixtureDensity μ f A G y = 0 := by
  rw [truncatedMixtureDensity_apply, Set.indicator_of_notMem hy, zero_div]

/-- Truncated sample likelihood $\prod_{i=1}^n \mathbf{1}_A(Y_i) f_G(Y_i) / P_G(A)$. -/
def truncatedSampleLik {n : ℕ} (μ : Measure 𝒴) (f : Θ → 𝒴 → ℝ) (A : Set 𝒴) (Y : Fin n → 𝒴)
    (G : Measure Θ) : ℝ := ∏ i : Fin n, truncatedMixtureDensity μ f A G (Y i)

lemma truncatedSampleLik_def {n : ℕ} (μ : Measure 𝒴) (f : Θ → 𝒴 → ℝ) (A : Set 𝒴)
    (Y : Fin n → 𝒴) (G : Measure Θ) :
    truncatedSampleLik μ f A Y G = ∏ i : Fin n, truncatedMixtureDensity μ f A G (Y i) := rfl

@[simp, grind =]
lemma truncatedSampleLik_apply {n : ℕ} (μ : Measure 𝒴) (f : Θ → 𝒴 → ℝ) (A : Set 𝒴)
    (Y : Fin n → 𝒴) (G : Measure Θ) :
    truncatedSampleLik μ f A Y G = ∏ i : Fin n, truncatedMixtureDensity μ f A G (Y i) := rfl

/-- Truncated sample log-likelihood $\sum_{i=1}^n \log(\mathbf{1}_A(Y_i) f_G(Y_i) / P_G(A))$. -/
def truncatedSampleLogLik {n : ℕ} (μ : Measure 𝒴) (f : Θ → 𝒴 → ℝ) (A : Set 𝒴)
    (Y : Fin n → 𝒴) (G : Measure Θ) : ℝ :=
  ∑ i : Fin n, Real.log (truncatedMixtureDensity μ f A G (Y i))

lemma truncatedSampleLogLik_def {n : ℕ} (μ : Measure 𝒴) (f : Θ → 𝒴 → ℝ) (A : Set 𝒴)
    (Y : Fin n → 𝒴) (G : Measure Θ) :
    truncatedSampleLogLik μ f A Y G =
      ∑ i : Fin n, Real.log (truncatedMixtureDensity μ f A G (Y i)) := rfl

@[simp, grind =]
lemma truncatedSampleLogLik_apply {n : ℕ} (μ : Measure 𝒴) (f : Θ → 𝒴 → ℝ) (A : Set 𝒴)
    (Y : Fin n → 𝒴) (G : Measure Θ) :
    truncatedSampleLogLik μ f A Y G =
      ∑ i : Fin n, Real.log (truncatedMixtureDensity μ f A G (Y i)) := rfl

/-- Semiparametric maximum likelihood estimator `Ghat` in the truncated model over a class `𝒢`:
`Ghat ∈ 𝒢` has strictly positive mixture acceptance probability `0 < mixAcceptProb μ f A Ghat`,
nonnegative truncated sample densities with strictly positive truncated sample likelihood, and
maximizes `truncatedSampleLik` over all `G ∈ 𝒢` with `0 < mixAcceptProb μ f A G` and nonnegative
truncated sample densities. -/
def IsTruncatedSPMLE {n : ℕ} (𝒢 : Set (Measure Θ)) (μ : Measure 𝒴) (f : Θ → 𝒴 → ℝ)
    (A : Set 𝒴) (Y : Fin n → 𝒴) (Ghat : Measure Θ) : Prop :=
  Ghat ∈ 𝒢 ∧ 0 < mixAcceptProb μ f A Ghat ∧
    (∀ i, 0 ≤ truncatedMixtureDensity μ f A Ghat (Y i)) ∧
    0 < truncatedSampleLik μ f A Y Ghat ∧
    ∀ G ∈ 𝒢, 0 < mixAcceptProb μ f A G →
      (∀ i, 0 ≤ truncatedMixtureDensity μ f A G (Y i)) →
      truncatedSampleLik μ f A Y G ≤ truncatedSampleLik μ f A Y Ghat

lemma isTruncatedSPMLE_def {n : ℕ} (𝒢 : Set (Measure Θ)) (μ : Measure 𝒴) (f : Θ → 𝒴 → ℝ)
    (A : Set 𝒴) (Y : Fin n → 𝒴) (Ghat : Measure Θ) :
    IsTruncatedSPMLE 𝒢 μ f A Y Ghat =
      (Ghat ∈ 𝒢 ∧ 0 < mixAcceptProb μ f A Ghat ∧
        (∀ i, 0 ≤ truncatedMixtureDensity μ f A Ghat (Y i)) ∧
        0 < truncatedSampleLik μ f A Y Ghat ∧
        ∀ G ∈ 𝒢, 0 < mixAcceptProb μ f A G →
          (∀ i, 0 ≤ truncatedMixtureDensity μ f A G (Y i)) →
          truncatedSampleLik μ f A Y G ≤ truncatedSampleLik μ f A Y Ghat) := rfl

@[simp, grind =]
lemma isTruncatedSPMLE_iff {n : ℕ} (𝒢 : Set (Measure Θ)) (μ : Measure 𝒴) (f : Θ → 𝒴 → ℝ)
    (A : Set 𝒴) (Y : Fin n → 𝒴) (Ghat : Measure Θ) :
    IsTruncatedSPMLE 𝒢 μ f A Y Ghat ↔
      Ghat ∈ 𝒢 ∧ 0 < mixAcceptProb μ f A Ghat ∧
        (∀ i, 0 ≤ truncatedMixtureDensity μ f A Ghat (Y i)) ∧
        0 < truncatedSampleLik μ f A Y Ghat ∧
        ∀ G ∈ 𝒢, 0 < mixAcceptProb μ f A G →
          (∀ i, 0 ≤ truncatedMixtureDensity μ f A G (Y i)) →
          truncatedSampleLik μ f A Y G ≤ truncatedSampleLik μ f A Y Ghat := Iff.rfl

/-- Every sample point has strictly positive truncated marginal density under a truncated SPMLE. -/
lemma forall_pos_of_isTruncatedSPMLE {n : ℕ} {𝒢 : Set (Measure Θ)} {μ : Measure 𝒴}
    {f : Θ → 𝒴 → ℝ} {A : Set 𝒴} {Y : Fin n → 𝒴} {Ghat : Measure Θ}
    (hG : IsTruncatedSPMLE 𝒢 μ f A Y Ghat) (i : Fin n) :
    0 < truncatedMixtureDensity μ f A Ghat (Y i) := by
  rcases (isTruncatedSPMLE_iff _ _ _ _ _ _).mp hG with ⟨_, _, hnn, hpos, _⟩
  by_contra hle; rw [truncatedSampleLik_apply] at hpos
  exact hpos.ne' (Finset.prod_eq_zero (Finset.mem_univ i) (le_antisymm (not_lt.mp hle) (hnn i)))

/-- Every sample point of a truncated SPMLE lies in the observation region `A`. -/
lemma mem_of_isTruncatedSPMLE {n : ℕ} {𝒢 : Set (Measure Θ)} {μ : Measure 𝒴}
    {f : Θ → 𝒴 → ℝ} {A : Set 𝒴} {Y : Fin n → 𝒴} {Ghat : Measure Θ}
    (hG : IsTruncatedSPMLE 𝒢 μ f A Y Ghat) (i : Fin n) : Y i ∈ A := by
  have hpos := forall_pos_of_isTruncatedSPMLE hG i
  by_contra hy; rw [truncatedMixtureDensity_of_notMem Ghat hy] at hpos; exact lt_irrefl 0 hpos

/-- `Real.log (truncatedSampleLik μ f A Y G) = truncatedSampleLogLik μ f A Y G` when all sample
truncated mixture densities are strictly positive. -/
lemma log_truncatedSampleLik_eq_truncatedSampleLogLik {n : ℕ} {μ : Measure 𝒴}
    {f : Θ → 𝒴 → ℝ} {A : Set 𝒴} {Y : Fin n → 𝒴} {G : Measure Θ}
    (hpos : ∀ i, 0 < truncatedMixtureDensity μ f A G (Y i)) :
    Real.log (truncatedSampleLik μ f A Y G) = truncatedSampleLogLik μ f A Y G := by
  rw [truncatedSampleLik_apply, truncatedSampleLogLik_apply, Real.log_prod]
  exact fun i _ ↦ (hpos i).ne'

/-- Equivalence between `IsTruncatedSPMLE` and maximization of `truncatedSampleLogLik` among
competitors with strictly positive mixture acceptance probability and strictly positive sample
truncated densities. -/
theorem isTruncatedSPMLE_iff_truncatedSampleLogLik {n : ℕ} {𝒢 : Set (Measure Θ)}
    {μ : Measure 𝒴} {f : Θ → 𝒴 → ℝ} {A : Set 𝒴} {Y : Fin n → 𝒴} {Ghat : Measure Θ} :
    IsTruncatedSPMLE 𝒢 μ f A Y Ghat ↔
      Ghat ∈ 𝒢 ∧ 0 < mixAcceptProb μ f A Ghat ∧
        (∀ i, 0 < truncatedMixtureDensity μ f A Ghat (Y i)) ∧
        ∀ G ∈ 𝒢, 0 < mixAcceptProb μ f A G →
          (∀ i, 0 < truncatedMixtureDensity μ f A G (Y i)) →
          truncatedSampleLogLik μ f A Y G ≤ truncatedSampleLogLik μ f A Y Ghat := by
  constructor
  · intro hGhat
    have hpos := forall_pos_of_isTruncatedSPMLE hGhat
    rcases (isTruncatedSPMLE_iff _ _ _ _ _ _).mp hGhat with ⟨hmem, hacc, _, _, hmax⟩
    refine ⟨hmem, hacc, hpos, fun G hG hGacc hGpos ↦ ?_⟩
    rw [← log_truncatedSampleLik_eq_truncatedSampleLogLik hGpos,
      ← log_truncatedSampleLik_eq_truncatedSampleLogLik hpos]
    exact Real.log_le_log (Finset.prod_pos fun i _ ↦ hGpos i)
      (hmax G hG hGacc fun i ↦ (hGpos i).le)
  · rintro ⟨hmem, hacc, hpos, hmax⟩
    rw [isTruncatedSPMLE_iff]
    have hlik_pos : 0 < truncatedSampleLik μ f A Y Ghat := by
      rw [truncatedSampleLik_apply]; exact Finset.prod_pos fun i _ ↦ hpos i
    refine ⟨hmem, hacc, fun i ↦ (hpos i).le, hlik_pos, fun G hG hGacc hGnn ↦ ?_⟩
    by_cases hGpos : ∀ i, 0 < truncatedMixtureDensity μ f A G (Y i)
    · have hlog := hmax G hG hGacc hGpos
      rw [← log_truncatedSampleLik_eq_truncatedSampleLogLik hGpos,
        ← log_truncatedSampleLik_eq_truncatedSampleLogLik hpos] at hlog
      have hGlik_pos : 0 < truncatedSampleLik μ f A Y G := by
        rw [truncatedSampleLik_apply]; exact Finset.prod_pos fun i _ ↦ hGpos i
      exact (Real.log_le_log_iff hGlik_pos hlik_pos).mp hlog
    · push Not at hGpos; rcases hGpos with ⟨i, hi⟩
      rw [truncatedSampleLik_apply,
        Finset.prod_eq_zero (Finset.mem_univ i) (le_antisymm hi (hGnn i))]
      exact hlik_pos.le

private lemma lintegral_toNNReal_acceptProb {μ : Measure 𝒴} {f : Θ → 𝒴 → ℝ} {A : Set 𝒴}
    {G : Measure Θ} (h_nn : 0 ≤ᵐ[G] acceptProb μ f A)
    (h_int : Integrable (acceptProb μ f A) G) :
    ∫⁻ θ, ((Real.toNNReal (acceptProb μ f A θ) : ℝ≥0) : ℝ≥0∞) ∂G =
      ENNReal.ofReal (mixAcceptProb μ f A G) := by
  have hcoe : (fun θ ↦ ((Real.toNNReal (acceptProb μ f A θ) : ℝ≥0) : ℝ≥0∞)) =
      fun θ ↦ ENNReal.ofReal (acceptProb μ f A θ) := rfl
  rw [hcoe, ← ofReal_integral_eq_lintegral_ofReal h_int h_nn, mixAcceptProb_apply]

/-- When `acceptProb μ f A` is `G`-a.e. nonnegative and integrable with
`0 < mixAcceptProb μ f A G`, the acceptance-weighted mixing measure `truncatedPrior μ f A G` is a
probability measure. -/
theorem isProbabilityMeasure_truncatedPrior {μ : Measure 𝒴} {f : Θ → 𝒴 → ℝ} {A : Set 𝒴}
    {G : Measure Θ} (h_nn : 0 ≤ᵐ[G] acceptProb μ f A)
    (h_int : Integrable (acceptProb μ f A) G) (h_pos : 0 < mixAcceptProb μ f A G) :
    IsProbabilityMeasure (truncatedPrior μ f A G) := by
  rw [truncatedPrior_apply]; refine Measure.isProbabilityMeasure_weighted ?_ ?_
  · rw [lintegral_toNNReal_acceptProb h_nn h_int]; exact ENNReal.ofReal_pos.mpr h_pos
  · rw [lintegral_toNNReal_acceptProb h_nn h_int]; exact ENNReal.ofReal_ne_top

/-- Integration against `truncatedPrior μ f A G` reduces to acceptance-weighted integration
divided by `mixAcceptProb μ f A G`. -/
theorem integral_truncatedPrior {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure 𝒴} {f : Θ → 𝒴 → ℝ} {A : Set 𝒴} {G : Measure Θ}
    (h_nn : 0 ≤ᵐ[G] acceptProb μ f A) (h_int : Integrable (acceptProb μ f A) G)
    (h_pos : 0 < mixAcceptProb μ f A G) (g : Θ → E) :
    ∫ θ, g θ ∂(truncatedPrior μ f A G) =
      (mixAcceptProb μ f A G)⁻¹ • ∫ θ, acceptProb μ f A θ • g θ ∂G := by
  have hw : AEMeasurable (fun θ ↦ Real.toNNReal (acceptProb μ f A θ)) G :=
    measurable_real_toNNReal.comp_aemeasurable h_int.aemeasurable
  rw [truncatedPrior_apply, Measure.integral_weighted hw g,
    lintegral_toNNReal_acceptProb h_nn h_int, ENNReal.toReal_ofReal h_pos.le]
  congr 1; refine integral_congr_ae ?_; filter_upwards [h_nn] with θ hθ
  change (Real.toNNReal (acceptProb μ f A θ) : ℝ) • g θ = acceptProb μ f A θ • g θ
  rw [Real.coe_toNNReal _ hθ]

/-- Weighted intermediate identity for the truncated marginal density:
`mixtureDensity (truncatedKernel μ f A) (truncatedPrior μ f A G) y =
(∫ θ, truncatedKernel μ f A θ y * acceptProb μ f A θ ∂G) / mixAcceptProb μ f A G`. -/
theorem mixtureDensity_truncatedPrior_eq_div {μ : Measure 𝒴} {f : Θ → 𝒴 → ℝ} {A : Set 𝒴}
    {G : Measure Θ} (h_nn : 0 ≤ᵐ[G] acceptProb μ f A)
    (h_int : Integrable (acceptProb μ f A) G) (h_pos : 0 < mixAcceptProb μ f A G) (y : 𝒴) :
    mixtureDensity (truncatedKernel μ f A) (truncatedPrior μ f A G) y =
      (∫ θ, truncatedKernel μ f A θ y * acceptProb μ f A θ ∂G) / mixAcceptProb μ f A G := by
  rw [mixtureDensity_apply, integral_truncatedPrior h_nn h_int h_pos, smul_eq_mul, div_eq_inv_mul]
  congr 1; refine integral_congr_ae (ae_of_all G fun θ ↦ ?_)
  dsimp only; rw [smul_eq_mul, mul_comm]

/-- Pointwise reparametrization identity $f_G(y)\mathbf{1}_A(y)/P_G(A) =
\int_\Theta f^A(y \mid \theta)\, dG^A(\theta)$ whenever `G`-a.e. vanishing of `acceptProb μ f A θ`
implies vanishing of `A.indicator (f θ) y`. -/
theorem truncatedMixtureDensity_eq_mixtureDensity_truncatedPrior {μ : Measure 𝒴}
    {f : Θ → 𝒴 → ℝ} {A : Set 𝒴} {G : Measure Θ} (h_nn : 0 ≤ᵐ[G] acceptProb μ f A)
    (h_int : Integrable (acceptProb μ f A) G) (h_pos : 0 < mixAcceptProb μ f A G) {y : 𝒴}
    (h_zero : ∀ᵐ θ ∂G, acceptProb μ f A θ = 0 → A.indicator (f θ) y = 0) :
    truncatedMixtureDensity μ f A G y =
      mixtureDensity (truncatedKernel μ f A) (truncatedPrior μ f A G) y := by
  rw [mixtureDensity_truncatedPrior_eq_div h_nn h_int h_pos y, truncatedMixtureDensity_apply]
  congr 1
  have hcongr : (fun θ ↦ A.indicator (f θ) y) =ᵐ[G]
      fun θ ↦ truncatedKernel μ f A θ y * acceptProb μ f A θ := by
    filter_upwards [h_zero] with θ hθ; rw [truncatedKernel_apply]
    by_cases hp : acceptProb μ f A θ = 0
    · rw [hp, mul_zero, hθ hp]
    · exact (div_mul_cancel₀ _ hp).symm
  rw [← integral_congr_ae hcongr]; by_cases hy : y ∈ A <;> simp [hy, mixtureDensity_apply]

/-- Strictly positive acceptance probability under a probability measure `G` whenever
`∀ᵐ θ ∂G, 0 < acceptProb μ f A θ` and `Integrable (acceptProb μ f A) G`. -/
theorem mixAcceptProb_pos_of_ae_pos {μ : Measure 𝒴} {f : Θ → 𝒴 → ℝ} {A : Set 𝒴}
    {G : Measure Θ} [IsProbabilityMeasure G] (h_pos : ∀ᵐ θ ∂G, 0 < acceptProb μ f A θ)
    (h_int : Integrable (acceptProb μ f A) G) : 0 < mixAcceptProb μ f A G := by
  rw [mixAcceptProb_apply, integral_pos_iff_support_of_nonneg_ae (h_pos.mono fun _ h ↦ h.le) h_int]
  have hcompl : G (Function.support (acceptProb μ f A))ᶜ = 0 :=
    ae_iff.mp (h_pos.mono fun θ hθ ↦ hθ.ne')
  by_contra hle
  have h0 : G (Function.support (acceptProb μ f A)) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hle)
  have huniv : G Set.univ = 0 := nonpos_iff_eq_zero.mp <|
    calc G Set.univ = G (Function.support (acceptProb μ f A) ∪
            (Function.support (acceptProb μ f A))ᶜ) := by rw [Set.union_compl_self]
      _ ≤ G (Function.support (acceptProb μ f A)) +
            G (Function.support (acceptProb μ f A))ᶜ := measure_union_le _ _
      _ = 0 := by simp [h0, hcompl]
  exact one_ne_zero (measure_univ (μ := G) ▸ huniv)

/-- Everywhere pointwise reparametrization identity when `∀ᵐ θ ∂G, 0 < acceptProb μ f A θ` under a
probability measure `G`. -/
theorem truncatedMixtureDensity_eq_mixtureDensity_truncatedPrior_of_ae_pos {μ : Measure 𝒴}
    {f : Θ → 𝒴 → ℝ} {A : Set 𝒴} {G : Measure Θ} [IsProbabilityMeasure G]
    (h_pos : ∀ᵐ θ ∂G, 0 < acceptProb μ f A θ)
    (h_int : Integrable (acceptProb μ f A) G) (y : 𝒴) :
    truncatedMixtureDensity μ f A G y =
      mixtureDensity (truncatedKernel μ f A) (truncatedPrior μ f A G) y :=
  truncatedMixtureDensity_eq_mixtureDensity_truncatedPrior
    (h_pos.mono fun _ h ↦ h.le) h_int (mixAcceptProb_pos_of_ae_pos h_pos h_int)
    (h_pos.mono fun _ h h0 ↦ absurd h0 h.ne')

/-- Almost-everywhere reparametrization identity `truncatedMixtureDensity μ f A G =ᵐ[μ]
mixtureDensity (truncatedKernel μ f A) (truncatedPrior μ f A G)` without assuming strict
positivity of component acceptance probabilities `P_θ(A)`. -/
theorem truncatedMixtureDensity_ae_eq_mixtureDensity_truncatedPrior {μ : Measure 𝒴} [SFinite μ]
    {f : Θ → 𝒴 → ℝ} {A : Set 𝒴} (hA : MeasurableSet A) {G : Measure Θ} [SFinite G]
    (hf : Measurable f.uncurry) (hf_nn : ∀ θ y, 0 ≤ f θ y)
    (hf_intA : ∀ θ, IntegrableOn (f θ) A μ)
    (h_int : Integrable (acceptProb μ f A) G) (h_pos : 0 < mixAcceptProb μ f A G) :
    truncatedMixtureDensity μ f A G =ᵐ[μ]
      mixtureDensity (truncatedKernel μ f A) (truncatedPrior μ f A G) := by
  let Z : Set Θ := {θ | acceptProb μ f A θ = 0}
  have hZ_meas : MeasurableSet Z := measurable_acceptProb μ A hf (measurableSet_singleton 0)
  have hf' : Measurable (Function.uncurry fun θ y ↦ ENNReal.ofReal (f θ y)) := hf.ennreal_ofReal
  have hswap : ∫⁻ y in A, (∫⁻ θ in Z, ENNReal.ofReal (f θ y) ∂G) ∂μ = 0 := by
    rw [(lintegral_lintegral_swap (μ := G.restrict Z) (ν := μ.restrict A) hf'.aemeasurable).symm]
    refine setLIntegral_eq_zero hZ_meas fun θ hθ ↦ ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hf_intA θ) (ae_of_all _ (hf_nn θ)),
      ← acceptProb_apply, show acceptProb μ f A θ = 0 from hθ, ENNReal.ofReal_zero]; rfl
  have hae_A : ∀ᵐ y ∂(μ.restrict A), ∫⁻ θ in Z, ENNReal.ofReal (f θ y) ∂G = 0 :=
    (lintegral_eq_zero_iff hf'.lintegral_prod_left').mp hswap
  rw [ae_restrict_iff' hA] at hae_A
  filter_upwards [hae_A] with y hy
  refine truncatedMixtureDensity_eq_mixtureDensity_truncatedPrior
    (ae_of_all G fun θ ↦ acceptProb_nonneg_of_nonneg (hf_nn θ)) h_int h_pos ?_
  by_cases hyA : y ∈ A
  · have hZ0 : ∀ᵐ θ ∂(G.restrict Z), ENNReal.ofReal (f θ y) = 0 :=
      (lintegral_eq_zero_iff hf.of_uncurry_right.ennreal_ofReal).mp (hy hyA)
    rw [ae_restrict_iff' hZ_meas] at hZ0
    filter_upwards [hZ0] with θ hθ hp
    rw [Set.indicator_of_mem hyA]
    exact le_antisymm (ENNReal.ofReal_eq_zero.mp (hθ hp)) (hf_nn θ y)
  · exact ae_of_all G fun _ _ ↦ Set.indicator_of_notMem hyA _

/-- Target class `{H : Measure Θ | IsProbabilityMeasure H ∧ ∫⁻ θ, ENNReal.ofReal (P_θ(A))⁻¹ ∂H < ⊤}`
characterizing the image of probability measures under `truncatedPrior`. -/
def truncatedPriorTarget (μ : Measure 𝒴) (f : Θ → 𝒴 → ℝ) (A : Set 𝒴) : Set (Measure Θ) :=
  {H : Measure Θ |
    IsProbabilityMeasure H ∧ (∫⁻ θ, ENNReal.ofReal (acceptProb μ f A θ)⁻¹ ∂H) < ⊤}

lemma truncatedPriorTarget_def (μ : Measure 𝒴) (f : Θ → 𝒴 → ℝ) (A : Set 𝒴) :
    truncatedPriorTarget μ f A =
      {H : Measure Θ |
        IsProbabilityMeasure H ∧ (∫⁻ θ, ENNReal.ofReal (acceptProb μ f A θ)⁻¹ ∂H) < ⊤} := rfl

@[simp, grind =]
lemma mem_truncatedPriorTarget_iff (μ : Measure 𝒴) (f : Θ → 𝒴 → ℝ) (A : Set 𝒴) (H : Measure Θ) :
    H ∈ truncatedPriorTarget μ f A ↔
      IsProbabilityMeasure H ∧ (∫⁻ θ, ENNReal.ofReal (acceptProb μ f A θ)⁻¹ ∂H) < ⊤ := Iff.rfl

/-- Measure-convexity of `truncatedPriorTarget μ f A`. -/
theorem isMeasureConvex_truncatedPriorTarget (μ : Measure 𝒴) (f : Θ → 𝒴 → ℝ) (A : Set 𝒴) :
    IsMeasureConvex (truncatedPriorTarget μ f A) := by
  rw [isMeasureConvex_iff]; intro H₀ H₁ hH₀ hH₁ a b hab
  rw [mem_truncatedPriorTarget_iff] at hH₀ hH₁ ⊢
  refine ⟨isMeasureConvex_setOf_isProbabilityMeasure hH₀.1 hH₁.1 hab, ?_⟩
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure]
  exact ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top ENNReal.coe_lt_top hH₀.2, ENNReal.mul_lt_top ENNReal.coe_lt_top hH₁.2⟩

/-- Exact characterization of the image of `{G | IsProbabilityMeasure G ∧ Integrable (P_θ(A)) G}`
under `truncatedPrior μ f A` when `acceptProb μ f A` is measurable and everywhere strictly
positive: it equals `truncatedPriorTarget μ f A`. -/
theorem image_truncatedPrior_eq {μ : Measure 𝒴} {f : Θ → 𝒴 → ℝ} {A : Set 𝒴}
    (h_meas : Measurable (acceptProb μ f A)) (h_pos : ∀ θ, 0 < acceptProb μ f A θ) :
    truncatedPrior μ f A '' {G : Measure Θ |
        IsProbabilityMeasure G ∧ Integrable (acceptProb μ f A) G} =
      truncatedPriorTarget μ f A := by
  let w : Θ → ℝ≥0 := fun θ ↦ Real.toNNReal (acceptProb μ f A θ)
  let v : Θ → ℝ≥0 := fun θ ↦ Real.toNNReal (acceptProb μ f A θ)⁻¹
  have hw_meas : Measurable w := measurable_real_toNNReal.comp h_meas
  have hv_meas : Measurable v := measurable_real_toNNReal.comp h_meas.inv
  have hwv : (fun θ ↦ w θ * v θ) = 1 := by
    ext θ; simp only [w, v, Pi.one_apply, NNReal.coe_mul, NNReal.coe_one,
      Real.coe_toNNReal _ (h_pos θ).le, Real.coe_toNNReal _ (inv_nonneg.mpr (h_pos θ).le),
      mul_inv_cancel₀ (h_pos θ).ne']
  have hvw : (fun θ ↦ v θ * w θ) = 1 := funext fun θ ↦ (mul_comm (v θ) (w θ)).trans (congrFun hwv θ)
  ext H; constructor
  · rintro ⟨G, ⟨hG_prob, hG_int⟩, rfl⟩
    have : IsProbabilityMeasure G := hG_prob
    have h_mpos : 0 < mixAcceptProb μ f A G :=
      mixAcceptProb_pos_of_ae_pos (ae_of_all G h_pos) hG_int
    rw [mem_truncatedPriorTarget_iff]
    refine ⟨isProbabilityMeasure_truncatedPrior (ae_of_all G fun θ ↦ (h_pos θ).le) hG_int h_mpos,
      ?_⟩
    have hv_coe : (fun θ ↦ ENNReal.ofReal (acceptProb μ f A θ)⁻¹) = fun θ ↦ (v θ : ℝ≥0∞) := rfl
    rw [truncatedPrior_apply, hv_coe, Measure.lintegral_weighted hw_meas.aemeasurable]
    have hprod : (fun θ ↦ (w θ : ℝ≥0∞) * (v θ : ℝ≥0∞)) = fun _ ↦ 1 := funext fun θ ↦ by
      rw [← ENNReal.coe_mul]; exact congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (congrFun hwv θ)
    rw [hprod, lintegral_const, measure_univ, mul_one, mul_one,
      lintegral_toNNReal_acceptProb (ae_of_all G fun θ ↦ (h_pos θ).le) hG_int, ENNReal.inv_lt_top]
    exact ENNReal.ofReal_pos.mpr h_mpos
  · intro hH
    rw [mem_truncatedPriorTarget_iff] at hH; rcases hH with ⟨hH_prob, hH_lt⟩
    have : IsProbabilityMeasure H := hH_prob
    have hZ_pos : 0 < ∫⁻ θ, (v θ : ℝ≥0∞) ∂H :=
      pos_lintegral_toNNReal_of_forall_pos (fun θ ↦ inv_pos.mpr (h_pos θ)) h_meas.inv
    have hZ_fin : ∫⁻ θ, (v θ : ℝ≥0∞) ∂H ≠ ∞ := hH_lt.ne
    let G : Measure Θ := H.weighted v
    have hG_prob : IsProbabilityMeasure G := Measure.isProbabilityMeasure_weighted hZ_pos hZ_fin
    have hG_lint : ∫⁻ θ, (w θ : ℝ≥0∞) ∂G = (∫⁻ θ, (v θ : ℝ≥0∞) ∂H)⁻¹ := by
      rw [Measure.lintegral_weighted hv_meas.aemeasurable]
      have hprod : (fun θ ↦ (v θ : ℝ≥0∞) * (w θ : ℝ≥0∞)) = fun _ ↦ 1 := funext fun θ ↦ by
        rw [← ENNReal.coe_mul]; exact congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (congrFun hvw θ)
      rw [hprod, lintegral_const, measure_univ, mul_one, mul_one]
    have hG_int : Integrable (acceptProb μ f A) G := by
      refine ⟨h_meas.aestronglyMeasurable, ?_⟩; rw [HasFiniteIntegral]
      have henorm : (fun θ ↦ ‖acceptProb μ f A θ‖ₑ) = fun θ ↦ (w θ : ℝ≥0∞) := funext fun θ ↦ by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (h_pos θ)]; rfl
      rw [henorm, hG_lint, ENNReal.inv_lt_top]; exact hZ_pos
    refine ⟨G, ⟨hG_prob, hG_int⟩, ?_⟩
    rw [truncatedPrior_apply, Measure.weighted_weighted hv_meas.aemeasurable hZ_pos hZ_fin,
      hvw, Measure.weighted_one]

/-- When `acceptProb μ f A` is measurable, strictly positive everywhere, and bounded above by `1`
(as for any family of probability densities), the image of all probability measures on `Θ` under
`truncatedPrior μ f A` equals `truncatedPriorTarget μ f A`, and is therefore measure-convex. -/
theorem image_truncatedPrior_prob_eq {μ : Measure 𝒴} {f : Θ → 𝒴 → ℝ} {A : Set 𝒴}
    (h_meas : Measurable (acceptProb μ f A)) (h_pos : ∀ θ, 0 < acceptProb μ f A θ)
    (h_le : ∀ θ, acceptProb μ f A θ ≤ 1) :
    truncatedPrior μ f A '' {G : Measure Θ | IsProbabilityMeasure G} =
      truncatedPriorTarget μ f A := by
  have hset : {G : Measure Θ | IsProbabilityMeasure G} =
      {G : Measure Θ | IsProbabilityMeasure G ∧ Integrable (acceptProb μ f A) G} := by
    ext G; refine ⟨fun hG ↦ ⟨hG, ?_⟩, fun hG ↦ hG.1⟩
    have : IsProbabilityMeasure G := hG
    refine Integrable.of_bound h_meas.aestronglyMeasurable 1 (ae_of_all G fun θ ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (h_pos θ)]; exact h_le θ
  rw [hset, image_truncatedPrior_eq h_meas h_pos]

/-- Under `0 < acceptProb μ f A θ` everywhere and `acceptProb μ f A θ ≤ 1`, `IsTruncatedSPMLE`
over `{G | IsProbabilityMeasure G}` is equivalent to `IsSPMLE` with `truncatedKernel μ f A`
and strictly positive likelihood for `truncatedPrior μ f A Ghat` over the measure-convex target
class `truncatedPriorTarget μ f A`. -/
theorem isTruncatedSPMLE_iff_isSPMLE_truncatedPrior {n : ℕ} {μ : Measure 𝒴} {f : Θ → 𝒴 → ℝ}
    {A : Set 𝒴} {Y : Fin n → 𝒴} {Ghat : Measure Θ}
    (h_meas : Measurable (acceptProb μ f A)) (h_pos : ∀ θ, 0 < acceptProb μ f A θ)
    (h_le : ∀ θ, acceptProb μ f A θ ≤ 1) :
    IsTruncatedSPMLE {G : Measure Θ | IsProbabilityMeasure G} μ f A Y Ghat ↔
      IsProbabilityMeasure Ghat ∧
        IsSPMLE (truncatedPriorTarget μ f A) (truncatedKernel μ f A) Y
          (truncatedPrior μ f A Ghat) ∧
        0 < sampleLik (truncatedKernel μ f A) Y (truncatedPrior μ f A Ghat) := by
  have hint_of_prob : ∀ G : Measure Θ, IsProbabilityMeasure G →
      Integrable (acceptProb μ f A) G := fun G hG ↦ by
    have : IsProbabilityMeasure G := hG
    refine Integrable.of_bound h_meas.aestronglyMeasurable 1 (ae_of_all G fun θ ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (h_pos θ)]; exact h_le θ
  have hd_eq : ∀ G : Measure Θ, IsProbabilityMeasure G → ∀ y,
      truncatedMixtureDensity μ f A G y =
        mixtureDensity (truncatedKernel μ f A) (truncatedPrior μ f A G) y := fun G hG y ↦ by
    have : IsProbabilityMeasure G := hG
    exact truncatedMixtureDensity_eq_mixtureDensity_truncatedPrior_of_ae_pos
      (ae_of_all G h_pos) (hint_of_prob G hG) y
  have hlik_eq : ∀ G : Measure Θ, IsProbabilityMeasure G →
      truncatedSampleLik μ f A Y G =
        sampleLik (truncatedKernel μ f A) Y (truncatedPrior μ f A G) := fun G hG ↦ by
    rw [truncatedSampleLik_apply, sampleLik_apply]
    exact Finset.prod_congr rfl fun i _ ↦ hd_eq G hG (Y i)
  have himg := image_truncatedPrior_prob_eq h_meas h_pos h_le
  constructor
  · intro hT
    rcases (isTruncatedSPMLE_iff _ _ _ _ _ _).mp hT with ⟨hGhat, _, hnn, hlik_pos, hmax⟩
    have hH_mem : truncatedPrior μ f A Ghat ∈ truncatedPriorTarget μ f A :=
      himg ▸ ⟨Ghat, hGhat, rfl⟩
    refine ⟨hGhat, ?_, hlik_eq Ghat hGhat ▸ hlik_pos⟩
    rw [isSPMLE_iff]
    refine ⟨hH_mem, fun i ↦ hd_eq Ghat hGhat (Y i) ▸ hnn i, fun H hH hHnn ↦ ?_⟩
    rcases (himg.symm ▸ hH : H ∈ truncatedPrior μ f A '' _) with ⟨G, hG, rfl⟩
    have : IsProbabilityMeasure G := hG
    have hGacc : 0 < mixAcceptProb μ f A G :=
      mixAcceptProb_pos_of_ae_pos (ae_of_all G h_pos) (hint_of_prob G hG)
    rw [← hlik_eq G hG, ← hlik_eq Ghat hGhat]
    exact hmax G hG hGacc fun i ↦ (hd_eq G hG (Y i)).symm ▸ hHnn i
  · rintro ⟨hGhat, hS, hlik_pos⟩
    have : IsProbabilityMeasure Ghat := hGhat
    rcases (isSPMLE_iff _ _ _ _).mp hS with ⟨_, hnn, hmax⟩
    rw [isTruncatedSPMLE_iff]
    refine ⟨hGhat, mixAcceptProb_pos_of_ae_pos (ae_of_all Ghat h_pos) (hint_of_prob Ghat hGhat),
      fun i ↦ (hd_eq Ghat hGhat (Y i)).symm ▸ hnn i,
      (hlik_eq Ghat hGhat).symm ▸ hlik_pos, fun G hG _ hGnn ↦ ?_⟩
    have hHG : truncatedPrior μ f A G ∈ truncatedPriorTarget μ f A := himg ▸ ⟨G, hG, rfl⟩
    rw [hlik_eq G hG, hlik_eq Ghat hGhat]
    exact hmax (truncatedPrior μ f A G) hHG fun i ↦ hd_eq G hG (Y i) ▸ hGnn i

/-- Linear-fractional convex-combination identity for `truncatedMixtureDensity` over an arbitrary
measure-convex class `𝒢`: for `G₁, G₂ ∈ 𝒢` with `0 < mixAcceptProb μ f A G₁` and
`0 < mixAcceptProb μ f A G₂` and any `t ∈ [0, 1]`, setting
`α = t * mixAcceptProb μ f A G₁ / ((1 - t) * mixAcceptProb μ f A G₂ + t * mixAcceptProb μ f A G₁)`
yields `G_α = (1 - α) G₁ + α G₂ ∈ 𝒢` with positive mixture acceptance probability and
`truncatedMixtureDensity μ f A G_α y =
(1 - t) * truncatedMixtureDensity μ f A G₁ y + t * truncatedMixtureDensity μ f A G₂ y`. -/
theorem truncatedMixtureDensity_linearFractional_convexComb {𝒢 : Set (Measure Θ)}
    {μ : Measure 𝒴} {f : Θ → 𝒴 → ℝ} {A : Set 𝒴} {G₁ G₂ : Measure Θ}
    (h𝒢 : IsMeasureConvex 𝒢) (hG₁ : G₁ ∈ 𝒢) (hG₂ : G₂ ∈ 𝒢)
    (hp₁ : 0 < mixAcceptProb μ f A G₁) (hp₂ : 0 < mixAcceptProb μ f A G₂)
    (hA₁ : Integrable (acceptProb μ f A) G₁) (hA₂ : Integrable (acceptProb μ f A) G₂)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    let α := t * mixAcceptProb μ f A G₁ /
      ((1 - t) * mixAcceptProb μ f A G₂ + t * mixAcceptProb μ f A G₁)
    let Gα := ENNReal.ofReal (1 - α) • G₁ + ENNReal.ofReal α • G₂
    Gα ∈ 𝒢 ∧ 0 < mixAcceptProb μ f A Gα ∧
      ∀ y : 𝒴,
        (y ∈ A → Integrable (fun θ ↦ f θ y) G₁) →
        (y ∈ A → Integrable (fun θ ↦ f θ y) G₂) →
        truncatedMixtureDensity μ f A Gα y =
          (1 - t) * truncatedMixtureDensity μ f A G₁ y +
            t * truncatedMixtureDensity μ f A G₂ y := by
  let p₁ := mixAcceptProb μ f A G₁
  let p₂ := mixAcceptProb μ f A G₂
  let D := (1 - t) * p₂ + t * p₁
  have hD_pos : 0 < D := by
    by_cases ht_eq : t = 0
    · dsimp only [D]; rw [ht_eq]; linarith
    · linarith [mul_nonneg (sub_nonneg.mpr ht₁) hp₂.le,
        mul_pos (lt_of_le_of_ne ht₀ (Ne.symm ht_eq)) hp₁]
  let α := t * p₁ / D
  have hα₀ : 0 ≤ α := div_nonneg (mul_nonneg ht₀ hp₁.le) hD_pos.le
  have h1_sub_α : 1 - α = (1 - t) * p₂ / D := by
    rw [eq_div_iff hD_pos.ne']; dsimp only [α]
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hD_pos.ne']; dsimp only [D]; ring
  have hα₁ : α ≤ 1 := by
    have : 0 ≤ 1 - α := h1_sub_α ▸ div_nonneg (mul_nonneg (sub_nonneg.mpr ht₁) hp₂.le) hD_pos.le
    linarith
  let Gα := ENNReal.ofReal (1 - α) • G₁ + ENNReal.ofReal α • G₂
  have hGα_mem : Gα ∈ 𝒢 := h𝒢.ofReal_convexComb_mem hG₁ hG₂ hα₀ hα₁
  have hGα_acc : mixAcceptProb μ f A Gα = p₁ * p₂ / D := by
    rw [mixAcceptProb_convex_comb hα₀ hα₁ hA₁ hA₂, h1_sub_α, eq_div_iff hD_pos.ne']
    change ((1 - t) * p₂ / D * p₁ + t * p₁ / D * p₂) * D = p₁ * p₂
    rw [add_mul, mul_right_comm _ p₁ D, div_mul_cancel₀ _ hD_pos.ne',
      mul_right_comm _ p₂ D, div_mul_cancel₀ _ hD_pos.ne']
    ring
  have hGα_pos : 0 < mixAcceptProb μ f A Gα := hGα_acc ▸ div_pos (mul_pos hp₁ hp₂) hD_pos
  refine ⟨hGα_mem, hGα_pos, fun y hf₁ hf₂ ↦ ?_⟩
  by_cases hy : y ∈ A
  · rw [truncatedMixtureDensity_of_mem Gα hy, truncatedMixtureDensity_of_mem G₁ hy,
      truncatedMixtureDensity_of_mem G₂ hy, hGα_acc,
      mixtureDensity_convex_comb hα₀ hα₁ (hf₁ hy) (hf₂ hy), h1_sub_α]
    have hD_ne : D ≠ 0 := hD_pos.ne'
    have hp₁_ne : mixAcceptProb μ f A G₁ ≠ 0 := hp₁.ne'
    have hp₂_ne : mixAcceptProb μ f A G₂ ≠ 0 := hp₂.ne'
    dsimp only [α, p₁, p₂]
    field_simp [hD_ne, hp₁_ne, hp₂_ne]
  · simp [hy]

/-- Uniqueness of the fitted truncated marginal density `truncatedMixtureDensity` at every sample
point for any two truncated SPMLEs over a measure-convex class `𝒢`. -/
theorem truncatedMixtureDensity_apply_eq_of_isTruncatedSPMLE {n : ℕ} {𝒢 : Set (Measure Θ)}
    {μ : Measure 𝒴} {f : Θ → 𝒴 → ℝ} {A : Set 𝒴} {Y : Fin n → 𝒴} {G₁ G₂ : Measure Θ}
    (h𝒢 : IsMeasureConvex 𝒢) (hG₁ : IsTruncatedSPMLE 𝒢 μ f A Y G₁)
    (hG₂ : IsTruncatedSPMLE 𝒢 μ f A Y G₂)
    (hA₁ : Integrable (acceptProb μ f A) G₁) (hA₂ : Integrable (acceptProb μ f A) G₂)
    (hf₁ : ∀ j, Integrable (fun θ ↦ f θ (Y j)) G₁)
    (hf₂ : ∀ j, Integrable (fun θ ↦ f θ (Y j)) G₂) (i : Fin n) :
    truncatedMixtureDensity μ f A G₁ (Y i) = truncatedMixtureDensity μ f A G₂ (Y i) := by
  rcases isTruncatedSPMLE_iff_truncatedSampleLogLik.mp hG₁ with ⟨hmem₁, hp₁, hpos₁, hmax₁⟩
  rcases isTruncatedSPMLE_iff_truncatedSampleLogLik.mp hG₂ with ⟨hmem₂, hp₂, hpos₂, hmax₂⟩
  have hlog_eq : truncatedSampleLogLik μ f A Y G₁ = truncatedSampleLogLik μ f A Y G₂ :=
    le_antisymm (hmax₂ G₁ hmem₁ hp₁ hpos₁) (hmax₁ G₂ hmem₂ hp₂ hpos₂)
  have hcomb := truncatedMixtureDensity_linearFractional_convexComb h𝒢 hmem₁ hmem₂ hp₁ hp₂
    hA₁ hA₂ (t := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  dsimp only at hcomb; rcases hcomb with ⟨hGmid_mem, hGmid_acc, hGmid_dens⟩
  set Gmid := ENNReal.ofReal
      (1 - (1 / 2 : ℝ) * mixAcceptProb μ f A G₁ /
        ((1 - 1 / 2) * mixAcceptProb μ f A G₂ + (1 / 2 : ℝ) * mixAcceptProb μ f A G₁)) • G₁ +
    ENNReal.ofReal
      ((1 / 2 : ℝ) * mixAcceptProb μ f A G₁ /
        ((1 - 1 / 2) * mixAcceptProb μ f A G₂ + (1 / 2 : ℝ) * mixAcceptProb μ f A G₁)) • G₂
  have hdens_mid : ∀ j, truncatedMixtureDensity μ f A Gmid (Y j) =
      (1 / 2 : ℝ) * truncatedMixtureDensity μ f A G₁ (Y j) +
        (1 / 2 : ℝ) * truncatedMixtureDensity μ f A G₂ (Y j) := fun j ↦ by
    convert hGmid_dens (Y j) (fun _ ↦ hf₁ j) (fun _ ↦ hf₂ j) using 2; norm_num
  have hpos_mid : ∀ j, 0 < truncatedMixtureDensity μ f A Gmid (Y j) := fun j ↦ by
    rw [hdens_mid j]; linarith [hpos₁ j, hpos₂ j]
  have hmax_mid : truncatedSampleLogLik μ f A Y Gmid ≤ truncatedSampleLogLik μ f A Y G₁ :=
    hmax₁ Gmid hGmid_mem hGmid_acc hpos_mid
  have hconc : ∀ j,
      (1 / 2 : ℝ) * Real.log (truncatedMixtureDensity μ f A G₁ (Y j)) +
        (1 / 2 : ℝ) * Real.log (truncatedMixtureDensity μ f A G₂ (Y j)) ≤
      Real.log (truncatedMixtureDensity μ f A Gmid (Y j)) := fun j ↦ by
    rw [hdens_mid j]
    exact strictConcaveOn_log_Ioi.concaveOn.2 (hpos₁ j) (hpos₂ j)
      (by norm_num) (by norm_num) (by norm_num)
  by_contra hne
  have hstrict :
      (1 / 2 : ℝ) * Real.log (truncatedMixtureDensity μ f A G₁ (Y i)) +
        (1 / 2 : ℝ) * Real.log (truncatedMixtureDensity μ f A G₂ (Y i)) <
      Real.log (truncatedMixtureDensity μ f A Gmid (Y i)) := by
    rw [hdens_mid i]
    exact strictConcaveOn_log_Ioi.2 (hpos₁ i) (hpos₂ i) hne
      (by norm_num) (by norm_num) (by norm_num)
  have hsum_lt :
      (1 / 2 : ℝ) * truncatedSampleLogLik μ f A Y G₁ +
        (1 / 2 : ℝ) * truncatedSampleLogLik μ f A Y G₂ <
      truncatedSampleLogLik μ f A Y Gmid := by
    have hsum : ∑ j : Fin n,
        ((1 / 2 : ℝ) * Real.log (truncatedMixtureDensity μ f A G₁ (Y j)) +
          (1 / 2 : ℝ) * Real.log (truncatedMixtureDensity μ f A G₂ (Y j))) <
        ∑ j : Fin n, Real.log (truncatedMixtureDensity μ f A Gmid (Y j)) :=
      Finset.sum_lt_sum (fun j _ ↦ hconc j) ⟨i, Finset.mem_univ i, hstrict⟩
    simpa only [truncatedSampleLogLik_apply, Finset.sum_add_distrib, ← Finset.mul_sum] using hsum
  linarith

/-- Uniqueness of the normalized marginal density ratio $f_{\hat G_1}(Y_i) / P_{\hat G_1}(A) =
f_{\hat G_2}(Y_i) / P_{\hat G_2}(A)$ at every sample point for any two truncated SPMLEs over a
measure-convex class `𝒢`. -/
theorem truncatedMixtureDensity_eq_of_isTruncatedSPMLE {n : ℕ} {𝒢 : Set (Measure Θ)}
    {μ : Measure 𝒴} {f : Θ → 𝒴 → ℝ} {A : Set 𝒴} {Y : Fin n → 𝒴} {G₁ G₂ : Measure Θ}
    (h𝒢 : IsMeasureConvex 𝒢) (hG₁ : IsTruncatedSPMLE 𝒢 μ f A Y G₁)
    (hG₂ : IsTruncatedSPMLE 𝒢 μ f A Y G₂)
    (hA₁ : Integrable (acceptProb μ f A) G₁) (hA₂ : Integrable (acceptProb μ f A) G₂)
    (hf₁ : ∀ j, Integrable (fun θ ↦ f θ (Y j)) G₁)
    (hf₂ : ∀ j, Integrable (fun θ ↦ f θ (Y j)) G₂) (i : Fin n) :
    mixtureDensity f G₁ (Y i) / mixAcceptProb μ f A G₁ =
      mixtureDensity f G₂ (Y i) / mixAcceptProb μ f A G₂ := by
  have hy : Y i ∈ A := mem_of_isTruncatedSPMLE hG₁ i
  have heq := truncatedMixtureDensity_apply_eq_of_isTruncatedSPMLE h𝒢 hG₁ hG₂ hA₁ hA₂ hf₁ hf₂ i
  rwa [truncatedMixtureDensity_of_mem G₁ hy, truncatedMixtureDensity_of_mem G₂ hy] at heq

end TruncatedMixture

/-! ### Inverse-probability recovery of latent functional means from `G^A` -/

section TruncatedRecovery

variable {Θ 𝒴 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝒴]

private lemma acceptProb_weight_spec {μ : Measure 𝒴} {f : Θ → 𝒴 → ℝ} {A : Set 𝒴}
    {G : Measure Θ} [IsProbabilityMeasure G] (h_pos : ∀ᵐ θ ∂G, 0 < acceptProb μ f A θ)
    (h_int : Integrable (acceptProb μ f A) G) :
    AEMeasurable (fun θ ↦ Real.toNNReal (acceptProb μ f A θ)) G ∧
      (0 < ∫⁻ θ, ((Real.toNNReal (acceptProb μ f A θ) : ℝ≥0) : ℝ≥0∞) ∂G) ∧
      ∫⁻ θ, ((Real.toNNReal (acceptProb μ f A θ) : ℝ≥0) : ℝ≥0∞) ∂G ≠ ∞ := by
  have h_nn : 0 ≤ᵐ[G] acceptProb μ f A := h_pos.mono fun _ h ↦ h.le
  have h_mpos : 0 < mixAcceptProb μ f A G := mixAcceptProb_pos_of_ae_pos h_pos h_int
  refine ⟨measurable_real_toNNReal.comp_aemeasurable h_int.aemeasurable, ?_, ?_⟩
  · rw [lintegral_toNNReal_acceptProb h_nn h_int]; exact ENNReal.ofReal_pos.mpr h_mpos
  · rw [lintegral_toNNReal_acceptProb h_nn h_int]; exact ENNReal.ofReal_ne_top

/-- Reweighting `truncatedPrior μ f A G` by inverse acceptance probability
`θ ↦ Real.toNNReal (acceptProb μ f A θ)⁻¹` recovers the original probability measure `G`
whenever `∀ᵐ θ ∂G, 0 < acceptProb μ f A θ` and `Integrable (acceptProb μ f A) G`. -/
theorem weighted_truncatedPrior_inv {μ : Measure 𝒴} {f : Θ → 𝒴 → ℝ} {A : Set 𝒴}
    {G : Measure Θ} [IsProbabilityMeasure G]
    (h_pos : ∀ᵐ θ ∂G, 0 < acceptProb μ f A θ) (h_int : Integrable (acceptProb μ f A) G) :
    (truncatedPrior μ f A G).weighted (fun θ ↦ Real.toNNReal (acceptProb μ f A θ)⁻¹) = G := by
  rcases acceptProb_weight_spec h_pos h_int with ⟨hw, hW_pos, hW_fin⟩
  rw [truncatedPrior_apply, Measure.weighted_weighted hw hW_pos hW_fin]
  have hwv : (fun θ ↦ Real.toNNReal (acceptProb μ f A θ) *
      Real.toNNReal (acceptProb μ f A θ)⁻¹) =ᵐ[G] (1 : Θ → ℝ≥0) := by
    filter_upwards [h_pos] with θ hθ
    rw [← Real.toNNReal_mul hθ.le, mul_inv_cancel₀ hθ.ne', Real.toNNReal_one]; rfl
  rw [Measure.weighted_congr hwv, Measure.weighted_one]

/-- Integrability of `θ ↦ 1 / acceptProb μ f A θ` under `truncatedPrior μ f A G` when `G` is a
probability measure with `∀ᵐ θ ∂G, 0 < acceptProb μ f A θ` and `Integrable (acceptProb μ f A) G`. -/
theorem integrable_inv_acceptProb_truncatedPrior {μ : Measure 𝒴} {f : Θ → 𝒴 → ℝ} {A : Set 𝒴}
    {G : Measure Θ} [IsProbabilityMeasure G]
    (h_pos : ∀ᵐ θ ∂G, 0 < acceptProb μ f A θ) (h_int : Integrable (acceptProb μ f A) G) :
    Integrable (fun θ ↦ 1 / acceptProb μ f A θ) (truncatedPrior μ f A G) := by
  rcases acceptProb_weight_spec h_pos h_int with ⟨hw, hW_pos, hW_fin⟩
  rw [truncatedPrior_apply, Measure.integrable_weighted_iff hw hW_pos hW_fin]
  refine (integrable_const (1 : ℝ)).congr ?_
  filter_upwards [h_pos] with θ hθ
  change 1 = (Real.toNNReal (acceptProb μ f A θ) : ℝ) * (1 / acceptProb μ f A θ)
  rw [Real.coe_toNNReal _ hθ.le, mul_one_div_cancel hθ.ne']

/-- Exact characterization of integrability of `θ ↦ η θ / acceptProb μ f A θ` under
`truncatedPrior μ f A G`: it is equivalent to `Integrable η G`. -/
theorem integrable_div_acceptProb_truncatedPrior_iff {μ : Measure 𝒴} {f : Θ → 𝒴 → ℝ}
    {A : Set 𝒴} {G : Measure Θ} [IsProbabilityMeasure G] {η : Θ → ℝ}
    (h_pos : ∀ᵐ θ ∂G, 0 < acceptProb μ f A θ) (h_int : Integrable (acceptProb μ f A) G) :
    Integrable (fun θ ↦ η θ / acceptProb μ f A θ) (truncatedPrior μ f A G) ↔ Integrable η G := by
  rcases acceptProb_weight_spec h_pos h_int with ⟨hw, hW_pos, hW_fin⟩
  rw [truncatedPrior_apply, Measure.integrable_weighted_iff hw hW_pos hW_fin]
  refine integrable_congr ?_
  filter_upwards [h_pos] with θ hθ
  change (Real.toNNReal (acceptProb μ f A θ) : ℝ) * (η θ / acceptProb μ f A θ) = η θ
  rw [Real.coe_toNNReal _ hθ.le, mul_div_cancel₀ _ hθ.ne']

/-- The integral of `θ ↦ 1 / acceptProb μ f A θ` under `truncatedPrior μ f A G` equals
`(mixAcceptProb μ f A G)⁻¹` and is strictly positive. -/
theorem integral_inv_acceptProb_truncatedPrior {μ : Measure 𝒴} {f : Θ → 𝒴 → ℝ} {A : Set 𝒴}
    {G : Measure Θ} [IsProbabilityMeasure G]
    (h_pos : ∀ᵐ θ ∂G, 0 < acceptProb μ f A θ) (h_int : Integrable (acceptProb μ f A) G) :
    ∫ θ, 1 / acceptProb μ f A θ ∂(truncatedPrior μ f A G) = (mixAcceptProb μ f A G)⁻¹ ∧
      0 < ∫ θ, 1 / acceptProb μ f A θ ∂(truncatedPrior μ f A G) := by
  have h_mpos : 0 < mixAcceptProb μ f A G := mixAcceptProb_pos_of_ae_pos h_pos h_int
  have heq : ∫ θ, 1 / acceptProb μ f A θ ∂(truncatedPrior μ f A G) =
      (mixAcceptProb μ f A G)⁻¹ := by
    rw [integral_truncatedPrior (h_pos.mono fun _ h ↦ h.le) h_int h_mpos, smul_eq_mul]
    have h1 : ∫ θ, acceptProb μ f A θ • (1 / acceptProb μ f A θ) ∂G = 1 := by
      calc ∫ θ, acceptProb μ f A θ • (1 / acceptProb μ f A θ) ∂G
          = ∫ _ : Θ, (1 : ℝ) ∂G := integral_congr_ae <| by
              filter_upwards [h_pos] with θ hθ; rw [smul_eq_mul, mul_one_div_cancel hθ.ne']
        _ = 1 := by simp
    rw [h1, mul_one]
  exact ⟨heq, heq ▸ inv_pos.mpr h_mpos⟩

/-- Numerator identity for inverse-probability weighting under `truncatedPrior μ f A G`:
`∫ θ, η θ / acceptProb μ f A θ ∂(truncatedPrior μ f A G) = latentMean η G / mixAcceptProb μ f A G`.
-/
theorem integral_div_acceptProb_truncatedPrior {μ : Measure 𝒴} {f : Θ → 𝒴 → ℝ} {A : Set 𝒴}
    {G : Measure Θ} [IsProbabilityMeasure G] (η : Θ → ℝ)
    (h_pos : ∀ᵐ θ ∂G, 0 < acceptProb μ f A θ) (h_int : Integrable (acceptProb μ f A) G) :
    ∫ θ, η θ / acceptProb μ f A θ ∂(truncatedPrior μ f A G) =
      latentMean η G / mixAcceptProb μ f A G := by
  have h_mpos : 0 < mixAcceptProb μ f A G := mixAcceptProb_pos_of_ae_pos h_pos h_int
  rw [integral_truncatedPrior (h_pos.mono fun _ h ↦ h.le) h_int h_mpos, smul_eq_mul,
    div_eq_inv_mul, latentMean_apply]
  congr 1; refine integral_congr_ae ?_
  filter_upwards [h_pos] with θ hθ; rw [smul_eq_mul, mul_div_cancel₀ _ hθ.ne']

/-- Inverse-probability recovery identity for the latent functional mean $\eta_G$ from the
acceptance-weighted mixing measure $G^A$:
$$\eta_G = \frac{\int_\Theta (\eta(\theta) / P_\theta(A))\, dG^A(\theta)}
{\int_\Theta (1 / P_\theta(A))\, dG^A(\theta)}.$$ -/
theorem latentMean_eq_div_integral_truncatedPrior {μ : Measure 𝒴} {f : Θ → 𝒴 → ℝ} {A : Set 𝒴}
    {G : Measure Θ} [IsProbabilityMeasure G] (η : Θ → ℝ)
    (h_pos : ∀ᵐ θ ∂G, 0 < acceptProb μ f A θ) (h_int : Integrable (acceptProb μ f A) G) :
    latentMean η G =
      (∫ θ, η θ / acceptProb μ f A θ ∂(truncatedPrior μ f A G)) /
        (∫ θ, 1 / acceptProb μ f A θ ∂(truncatedPrior μ f A G)) := by
  have h_mpos : 0 < mixAcceptProb μ f A G := mixAcceptProb_pos_of_ae_pos h_pos h_int
  rw [integral_div_acceptProb_truncatedPrior η h_pos h_int,
    (integral_inv_acceptProb_truncatedPrior h_pos h_int).1, div_inv_eq_mul,
    div_mul_cancel₀ _ h_mpos.ne']

/-- Bounded-acceptance specialization of `latentMean_eq_div_integral_truncatedPrior` under
`∀ᵐ θ ∂G, 0 < acceptProb μ f A θ` and `∀ᵐ θ ∂G, acceptProb μ f A θ ≤ 1`. -/
theorem latentMean_eq_div_integral_truncatedPrior_of_le_one {μ : Measure 𝒴} {f : Θ → 𝒴 → ℝ}
    {A : Set 𝒴} {G : Measure Θ} [IsProbabilityMeasure G] (η : Θ → ℝ)
    (h_aem : AEMeasurable (acceptProb μ f A) G)
    (h_pos : ∀ᵐ θ ∂G, 0 < acceptProb μ f A θ) (h_le : ∀ᵐ θ ∂G, acceptProb μ f A θ ≤ 1) :
    latentMean η G =
      (∫ θ, η θ / acceptProb μ f A θ ∂(truncatedPrior μ f A G)) /
        (∫ θ, 1 / acceptProb μ f A θ ∂(truncatedPrior μ f A G)) := by
  have h_int : Integrable (acceptProb μ f A) G := by
    refine Integrable.of_bound h_aem.aestronglyMeasurable 1 ?_
    filter_upwards [h_pos, h_le] with θ hθ_pos hθ_le
    rw [Real.norm_eq_abs, abs_of_pos hθ_pos]; exact hθ_le
  exact latentMean_eq_div_integral_truncatedPrior η h_pos h_int

/-- Vector-valued inverse-probability recovery identity for `η : Θ → E` from `truncatedPrior`:
`latentMean η G = (∫ θ, 1 / acceptProb μ f A θ ∂G^A)⁻¹ • ∫ θ, (acceptProb μ f A θ)⁻¹ • η θ ∂G^A`.
-/
theorem latentMean_vec_eq_smul_integral_truncatedPrior {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure 𝒴} {f : Θ → 𝒴 → ℝ} {A : Set 𝒴}
    {G : Measure Θ} [IsProbabilityMeasure G] (η : Θ → E)
    (h_pos : ∀ᵐ θ ∂G, 0 < acceptProb μ f A θ) (h_int : Integrable (acceptProb μ f A) G) :
    latentMean η G =
      (∫ θ, 1 / acceptProb μ f A θ ∂(truncatedPrior μ f A G))⁻¹ •
        ∫ θ, (acceptProb μ f A θ)⁻¹ • η θ ∂(truncatedPrior μ f A G) := by
  have h_mpos : 0 < mixAcceptProb μ f A G := mixAcceptProb_pos_of_ae_pos h_pos h_int
  rw [(integral_inv_acceptProb_truncatedPrior h_pos h_int).1, inv_inv,
    integral_truncatedPrior (h_pos.mono fun _ h ↦ h.le) h_int h_mpos, smul_smul,
    mul_inv_cancel₀ h_mpos.ne', one_smul, latentMean_apply]
  refine integral_congr_ae ?_
  filter_upwards [h_pos] with θ hθ; rw [smul_smul, mul_inv_cancel₀ hθ.ne', one_smul]

end TruncatedRecovery

end Papers.arxiv_2607_07516
