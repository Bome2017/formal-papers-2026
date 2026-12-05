module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Blechschmidt, Oliver G. Ernst, Moritz
   Poguntke, Björn Sprungk, "Flow Matching for Fast Posterior Sampling in Bayesian Inverse
   Problems", arXiv:2610.02377, https://arxiv.org/abs/2610.02377. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.MonteCarlo.MetropolisHastings
public import PaperLib.Probability.StatisticalMechanics.LocalSpecification
public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import Mathlib.Probability.Distributions.Gaussian.Real
import PaperLib.Probability.StatisticalMechanics.DobrushinRetraction
import PaperLib.InformationTheory.KullbackLeibler.ChiSqMoments
import TauCeti.InformationTheory.KullbackLeibler.Pinsker

/-!
# Flow-Based Independent Metropolis–Hastings and Divergence Diagnostics

This module formalizes the total-variation density identities, flow-based independent
Metropolis–Hastings (IMH) transition kernel and log-acceptance formula, the stationary mean
acceptance rate sandwich bounds, and the combined Pinsker–$\chi^2$ KL divergence diagnostic
sandwich from Blechschmidt, Ernst, Poguntke, and Sprungk (`arXiv:2610.02377`), verified under
standard Lean axioms.

## Main declarations

* `probTvDist_withDensity_eq_setIntegral_sub`: Scheffé / Hahn-set representation of
  `ProbabilityTheory.probTvDist` for probability densities.
* `imhAcceptProb`, `imhKernel`, `isMarkovKernel_imhKernel`, `isReversible_imhKernel`,
  `invariant_imhKernel`, `log_toReal_imhAcceptProb_eq_min`, `log_toReal_imhAcceptProb_eq_min_sub`:
  flow-based independent Metropolis–Hastings acceptance probability, kernel, and log-acceptance
  identities.
* `imhMeanAcceptRate`, `imhMeanAcceptRate_eq_integral_min`,
  `imhMeanAcceptRate_eq_one_sub_half_double_integral`, `imh_acceptance_tv_sandwich`,
  `tv_sandwich_from_imh_acceptance`: stationary IMH acceptance rate and two-sided total-variation
  sandwich inequalities.
* `half_sq_one_sub_imhMeanAcceptRate_le_klDiv`,
  `half_sq_one_sub_imhMeanAcceptRate_le_toReal_klDiv`, `klDiv_sandwich_imh_chiSq`:
  Pinsker lower bound and $\chi^2$-divergence upper bound on the KL divergence.
* `gaussian_imh_kl_sandwich_witness`, `bool_imh_acceptance_upper_sharp`: intended-domain Gaussian
  non-vacuity witness and sharp discrete witness.

## Source correspondence

* `paper.tex` (`arXiv:2610.02377`):
  * `\label{eq:TVdist}` (lines 336–341): `probTvDist_withDensity_eq_setIntegral_sub` (together
    with `ProbabilityTheory.probTvDist_withDensity_eq_half_integral_abs_sub`).
  * `\label{subsubsec:imh}` (lines 670–688): `imhAcceptProb`, `imhKernel`,
    `isReversible_imhKernel`, `invariant_imhKernel`, `log_toReal_imhAcceptProb_eq_min`.
  * `\label{prop:imh_tv}`, `\label{app:imh_tv_proof}` (lines 700–714,
    1517–1552): `imhMeanAcceptRate_eq_one_sub_half_double_integral`, `imh_acceptance_tv_sandwich`.
  * `\label{eq:tv_from_acceptance}` (lines 725–729): `tv_sandwich_from_imh_acceptance`.
  * `\label{eq:kl_bounds}` (lines 730–786): `half_sq_one_sub_imhMeanAcceptRate_le_klDiv`,
    `klDiv_sandwich_imh_chiSq`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2610_02377

private lemma isProbabilityMeasure_withDensity_ofReal {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} {f : 𝒳 → ℝ} (hf_nn : ∀ x, 0 ≤ f x) (hf_int : Integrable f μ)
    (hf1 : ∫ x, f x ∂μ = 1) :
    IsProbabilityMeasure (μ.withDensity (ENNReal.ofReal ∘ f)) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  change ∫⁻ x, ENNReal.ofReal (f x) ∂μ = 1
  rw [← ofReal_integral_eq_lintegral_ofReal hf_int (Filter.Eventually.of_forall hf_nn),
    hf1, ENNReal.ofReal_one]

/-! ### Total-variation Hahn-set identity -/

/-- Scheffé / Hahn-set identity for the normalized total-variation distance between two
probability densities `f` and `g` with respect to `μ`:
$d_{\mathrm{TV}}(f\mu, g\mu) = \int_{\{g < f\}} (f(x) - g(x)) \, \mathrm{d}\mu(x)$. -/
theorem probTvDist_withDensity_eq_setIntegral_sub {𝒳 : Type*} [MeasurableSpace 𝒳]
    (μ : Measure 𝒳) {f g : 𝒳 → ℝ}
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hf_int : Integrable f μ) (hg_int : Integrable g μ)
    (hf1 : ∫ x, f x ∂μ = 1) (hg1 : ∫ x, g x ∂μ = 1) :
    probTvDist (μ.withDensity (ENNReal.ofReal ∘ f))
        (μ.withDensity (ENNReal.ofReal ∘ g)) =
      ∫ x in {x | g x < f x}, (f x - g x) ∂μ := by
  change probTvDist (μ.withDensity fun x ↦ ENNReal.ofReal (f x))
      (μ.withDensity fun x ↦ ENNReal.ofReal (g x)) = _
  rw [ProbabilityTheory.probTvDist_withDensity_eq_integral_posPart μ
    hf_meas hg_meas hf_nn hg_nn hf_int hg_int hf1 hg1]
  have hA : MeasurableSet {x | g x < f x} := measurableSet_lt hg_meas hf_meas
  rw [← integral_indicator hA]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  by_cases hx : g x < f x
  · rw [indicator_of_mem hx, max_eq_left (sub_nonneg.mpr hx.le)]
  · rw [indicator_of_notMem hx, max_eq_right (sub_nonpos.mpr (not_lt.mp hx))]

/-! ### Independent Metropolis–Hastings kernel and log-acceptance formula -/

/-- Acceptance probability of independent Metropolis–Hastings (IMH) with target density `f` and
state-independent proposal density `g`. -/
noncomputable def imhAcceptProb {𝒳 : Type*} (f g : 𝒳 → ℝ≥0∞) (x x' : 𝒳) : ℝ≥0∞ :=
  mhAcceptProb f (fun _ y ↦ g y) x x'

/-- Definitional unfolding of `imhAcceptProb`. -/
theorem imhAcceptProb_def {𝒳 : Type*} (f g : 𝒳 → ℝ≥0∞) :
    imhAcceptProb f g = fun x x' ↦ mhAcceptProb f (fun _ y ↦ g y) x x' := by rfl

/-- Pointwise evaluation of `imhAcceptProb`. -/
@[simp]
theorem imhAcceptProb_apply {𝒳 : Type*} (f g : 𝒳 → ℝ≥0∞) (x x' : 𝒳) :
    imhAcceptProb f g x x' = mhAcceptProb f (fun _ y ↦ g y) x x' := by rfl

/-- Transition kernel of independent Metropolis–Hastings (IMH) on `(𝒳, μ)` with target density `f`
and state-independent proposal density `g`. -/
noncomputable def imhKernel {𝒳 : Type*} [MeasurableSpace 𝒳] (μ : Measure 𝒳) [SFinite μ]
    (f g : 𝒳 → ℝ≥0∞) : Kernel 𝒳 𝒳 :=
  mhKernel μ f (fun _ y ↦ g y)

/-- Definitional unfolding of `imhKernel`. -/
theorem imhKernel_def {𝒳 : Type*} [MeasurableSpace 𝒳] (μ : Measure 𝒳) [SFinite μ]
    (f g : 𝒳 → ℝ≥0∞) :
    imhKernel μ f g = mhKernel μ f (fun _ y ↦ g y) := by rfl

/-- The IMH kernel is a Markov kernel whenever the target density `f` and normalized proposal
density `g` are measurable. -/
theorem isMarkovKernel_imhKernel {𝒳 : Type*} [MeasurableSpace 𝒳] (μ : Measure 𝒳) [SFinite μ]
    {f g : 𝒳 → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (hg1 : ∫⁻ y, g y ∂μ = 1) :
    IsMarkovKernel (imhKernel μ f g) := by
  rw [imhKernel_def]
  exact isMarkovKernel_mhKernel μ hf (hg.comp measurable_snd) (fun _ ↦ hg1)

/-- Detailed balance (reversibility) of `imhKernel` with respect to the target density measure
`μ.withDensity f`. -/
theorem isReversible_imhKernel {𝒳 : Type*} [MeasurableSpace 𝒳] (μ : Measure 𝒳) [SigmaFinite μ]
    {f g : 𝒳 → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (hf_top : ∀ x, f x ≠ ⊤) (hg_top : ∀ x, g x ≠ ⊤) :
    (imhKernel μ f g).IsReversible (μ.withDensity f) := by
  rw [imhKernel_def]
  exact isReversible_mhKernel μ hf (hg.comp measurable_snd) hf_top (fun _ y ↦ hg_top y)

/-- Invariance of the target density measure `μ.withDensity f` under `imhKernel`. -/
theorem invariant_imhKernel {𝒳 : Type*} [MeasurableSpace 𝒳] (μ : Measure 𝒳) [SigmaFinite μ]
    {f g : 𝒳 → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (hf_top : ∀ x, f x ≠ ⊤) (hg_top : ∀ x, g x ≠ ⊤) (hg1 : ∫⁻ y, g y ∂μ = 1) :
    (imhKernel μ f g).Invariant (μ.withDensity f) := by
  rw [imhKernel_def]
  exact invariant_mhKernel μ hf (hg.comp measurable_snd) hf_top (fun _ y ↦ hg_top y) (fun _ ↦ hg1)

/-- Log-acceptance probability identity for IMH in terms of the importance weight ratio
$w(z) = f(z) / g(z)$ at strictly positive density evaluations:
$\log \alpha(x, x') = \min(0, \log w(x') - \log w(x))$. -/
theorem log_toReal_imhAcceptProb_eq_min {𝒳 : Type*} {f g : 𝒳 → ℝ} {x x' : 𝒳}
    (hfx : 0 < f x) (hfx' : 0 < f x') (hgx : 0 < g x) (hgx' : 0 < g x') :
    Real.log (imhAcceptProb (ENNReal.ofReal ∘ f) (ENNReal.ofReal ∘ g) x x').toReal =
      min 0 (Real.log (f x' / g x') - Real.log (f x / g x)) := by
  have hmul_pos : 0 < f x * g x' := mul_pos hfx hgx'
  have hratio_pos : 0 < (f x' * g x) / (f x * g x') :=
    div_pos (mul_pos hfx' hgx) hmul_pos
  have hval : (imhAcceptProb (ENNReal.ofReal ∘ f) (ENNReal.ofReal ∘ g) x x').toReal =
      min 1 ((f x' * g x) / (f x * g x')) := by
    rw [imhAcceptProb_apply]
    change (mhAcceptProb (fun z ↦ ENNReal.ofReal (f z))
      (fun _ y ↦ ENNReal.ofReal (g y)) x x').toReal = _
    have h := mhAcceptProb_ofReal_toReal (π := f) (q := fun _ y ↦ g y)
      hfx.le hfx'.le hgx'.le hgx.le
    simpa [hmul_pos.ne'] using h
  have hratio_eq : (f x' * g x) / (f x * g x') = (f x' / g x') / (f x / g x) := by
    field_simp [hfx.ne', hgx.ne', hgx'.ne']
  rw [hval]
  rcases le_total 1 ((f x' * g x) / (f x * g x')) with hle | hle
  · have hlog_nonneg : 0 ≤ Real.log (f x' / g x') - Real.log (f x / g x) := by
      rw [← Real.log_div (div_pos hfx' hgx').ne' (div_pos hfx hgx).ne', ← hratio_eq]
      exact Real.log_nonneg hle
    rw [min_eq_left hle, Real.log_one, min_eq_left hlog_nonneg]
  · have hlog_nonpos : Real.log (f x' / g x') - Real.log (f x / g x) ≤ 0 := by
      rw [← Real.log_div (div_pos hfx' hgx').ne' (div_pos hfx hgx).ne', ← hratio_eq]
      exact Real.log_nonpos hratio_pos.le hle
    rw [min_eq_right hle, hratio_eq,
      Real.log_div (div_pos hfx' hgx').ne' (div_pos hfx hgx).ne', min_eq_right hlog_nonpos]

/-- Expanded log-acceptance probability identity for IMH at strictly positive density evaluations:
$\log \alpha(x, x') = \min(0, \log f(x') - \log f(x) + \log g(x) - \log g(x'))$. -/
theorem log_toReal_imhAcceptProb_eq_min_sub {𝒳 : Type*} {f g : 𝒳 → ℝ} {x x' : 𝒳}
    (hfx : 0 < f x) (hfx' : 0 < f x') (hgx : 0 < g x) (hgx' : 0 < g x') :
    Real.log (imhAcceptProb (ENNReal.ofReal ∘ f) (ENNReal.ofReal ∘ g) x x').toReal =
      min 0 (Real.log (f x') - Real.log (f x) + Real.log (g x) - Real.log (g x')) := by
  rw [log_toReal_imhAcceptProb_eq_min hfx hfx' hgx hgx',
    Real.log_div hfx'.ne' hgx'.ne', Real.log_div hfx.ne' hgx.ne']
  congr 1
  ring

/-! ### Stationary IMH mean acceptance rate and TV sandwich -/

/-- Mean acceptance rate
$\bar{\alpha} = \mathbb{E}_{X \sim f\mu,\,\widetilde{X} \sim g\mu}[\alpha(X, \widetilde{X})]$
of the stationary independent Metropolis–Hastings Markov chain. -/
noncomputable def imhMeanAcceptRate {𝒳 : Type*} [MeasurableSpace 𝒳]
    (μ : Measure 𝒳) (f g : 𝒳 → ℝ) : ℝ :=
  ∫ p : 𝒳 × 𝒳,
    (imhAcceptProb (fun x ↦ ENNReal.ofReal (f x))
      (fun x ↦ ENNReal.ofReal (g x)) p.1 p.2).toReal
    ∂((μ.withDensity (fun x ↦ ENNReal.ofReal (f x))).prod
      (μ.withDensity (fun x ↦ ENNReal.ofReal (g x))))

/-- Definitional unfolding of `imhMeanAcceptRate`. -/
theorem imhMeanAcceptRate_def {𝒳 : Type*} [MeasurableSpace 𝒳]
    (μ : Measure 𝒳) (f g : 𝒳 → ℝ) :
    imhMeanAcceptRate μ f g =
      ∫ p : 𝒳 × 𝒳,
        (imhAcceptProb (fun x ↦ ENNReal.ofReal (f x))
          (fun x ↦ ENNReal.ofReal (g x)) p.1 p.2).toReal
        ∂((μ.withDensity (fun x ↦ ENNReal.ofReal (f x))).prod
          (μ.withDensity (fun x ↦ ENNReal.ofReal (g x)))) := by rfl

private lemma mul_toReal_imhAcceptProb_eq_min {𝒳 : Type*} {f g : 𝒳 → ℝ}
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x) (x y : 𝒳) :
    f x * g y *
        (imhAcceptProb (fun z ↦ ENNReal.ofReal (f z))
          (fun z ↦ ENNReal.ofReal (g z)) x y).toReal =
      min (f x * g y) (f y * g x) := by
  rw [imhAcceptProb_apply,
    mhAcceptProb_ofReal_toReal (π := f) (q := fun _ z ↦ g z)
      (hf_nn x) (hf_nn y) (hg_nn y) (hg_nn x)]
  split_ifs with h0
  · rw [h0, mul_one, min_eq_left (mul_nonneg (hf_nn y) (hg_nn x))]
  · have hpos : 0 < f x * g y := lt_of_le_of_ne (mul_nonneg (hf_nn x) (hg_nn y)) (Ne.symm h0)
    rw [mul_min_of_nonneg _ _ hpos.le, mul_one, mul_div_cancel₀ _ h0]

/-- Representation of the stationary IMH mean acceptance rate as the double integral of
$\min(f(x)g(x'), f(x')g(x))$ against $\mu \otimes \mu$. -/
theorem imhMeanAcceptRate_eq_integral_min {𝒳 : Type*} [MeasurableSpace 𝒳]
    (μ : Measure 𝒳) [SFinite μ] {f g : 𝒳 → ℝ}
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hf_int : Integrable f μ) (hg_int : Integrable g μ)
    (hf1 : ∫ x, f x ∂μ = 1) (hg1 : ∫ x, g x ∂μ = 1) :
    imhMeanAcceptRate μ f g =
      ∫ p : 𝒳 × 𝒳, min (f p.1 * g p.2) (f p.2 * g p.1) ∂(μ.prod μ) := by
  let πf : Measure 𝒳 := μ.withDensity (fun x ↦ ENNReal.ofReal (f x))
  let πg : Measure 𝒳 := μ.withDensity (fun x ↦ ENNReal.ofReal (g x))
  have : IsProbabilityMeasure πf := isProbabilityMeasure_withDensity_ofReal hf_nn hf_int hf1
  have : IsProbabilityMeasure πg := isProbabilityMeasure_withDensity_ofReal hg_nn hg_int hg1
  have hα_meas : Measurable (fun p : 𝒳 × 𝒳 ↦
      (imhAcceptProb (fun x ↦ ENNReal.ofReal (f x))
        (fun x ↦ ENNReal.ofReal (g x)) p.1 p.2).toReal) := by
    have hqg : Measurable (Function.uncurry fun (_ : 𝒳) (y : 𝒳) ↦ ENNReal.ofReal (g y)) :=
      hg_meas.ennreal_ofReal.comp measurable_snd
    exact (measurable_uncurry_mhAcceptProb hf_meas.ennreal_ofReal hqg).ennreal_toReal
  have hα_int : Integrable (fun p : 𝒳 × 𝒳 ↦
      (imhAcceptProb (fun x ↦ ENNReal.ofReal (f x))
        (fun x ↦ ENNReal.ofReal (g x)) p.1 p.2).toReal) (πf.prod πg) := by
    refine Integrable.of_bound hα_meas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by simpa using mhAcceptProb_le_one _ _ p.1 p.2)
  have hmin_int : Integrable (fun p : 𝒳 × 𝒳 ↦ min (f p.1 * g p.2) (f p.2 * g p.1)) (μ.prod μ) :=
    (hf_int.mul_prod hg_int).inf ((hg_int.mul_prod hf_int).congr
      (Filter.Eventually.of_forall fun p ↦ mul_comm (g p.1) (f p.2)))
  rw [imhMeanAcceptRate_def, integral_prod _ hα_int]
  have hinner : ∀ x : 𝒳,
      (∫ y, (imhAcceptProb (fun z ↦ ENNReal.ofReal (f z))
        (fun z ↦ ENNReal.ofReal (g z)) x y).toReal ∂πg) =
      ∫ y, g y * (imhAcceptProb (fun z ↦ ENNReal.ofReal (f z))
        (fun z ↦ ENNReal.ofReal (g z)) x y).toReal ∂μ := fun x ↦ by
    rw [integral_withDensity_eq_integral_toReal_smul hg_meas.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [smul_eq_mul, ENNReal.toReal_ofReal (hg_nn y)]
  simp_rw [hinner]
  rw [integral_withDensity_eq_integral_toReal_smul hf_meas.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have houter : (∫ x, (ENNReal.ofReal (f x)).toReal •
        (∫ y, g y * (imhAcceptProb (fun z ↦ ENNReal.ofReal (f z))
          (fun z ↦ ENNReal.ofReal (g z)) x y).toReal ∂μ) ∂μ) =
      ∫ x, ∫ y, min (f x * g y) (f y * g x) ∂μ ∂μ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [smul_eq_mul, ENNReal.toReal_ofReal (hf_nn x), ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [← mul_assoc, mul_toReal_imhAcceptProb_eq_min hf_nn hg_nn x y]
  rw [houter, ← integral_prod _ hmin_int]

/-- Identity expressing the stationary IMH mean acceptance rate as one minus half the
antisymmetric product $L^1$ defect:
$\bar{\alpha} = 1 - \frac{1}{2} \iint |f(x) g(x') - f(x') g(x)| \, \mathrm{d}\mu(x)
\,\mathrm{d}\mu(x')$. -/
theorem imhMeanAcceptRate_eq_one_sub_half_double_integral {𝒳 : Type*} [MeasurableSpace 𝒳]
    (μ : Measure 𝒳) [SFinite μ] {f g : 𝒳 → ℝ}
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hf_int : Integrable f μ) (hg_int : Integrable g μ)
    (hf1 : ∫ x, f x ∂μ = 1) (hg1 : ∫ x, g x ∂μ = 1) :
    imhMeanAcceptRate μ f g =
      1 - (1 / 2 : ℝ) * ∫ p : 𝒳 × 𝒳, |f p.1 * g p.2 - f p.2 * g p.1| ∂(μ.prod μ) := by
  rw [imhMeanAcceptRate_eq_integral_min μ hf_meas hg_meas hf_nn hg_nn hf_int hg_int hf1 hg1]
  have hfg : Integrable (fun p : 𝒳 × 𝒳 ↦ f p.1 * g p.2) (μ.prod μ) := hf_int.mul_prod hg_int
  have hgf : Integrable (fun p : 𝒳 × 𝒳 ↦ f p.2 * g p.1) (μ.prod μ) :=
    (hg_int.mul_prod hf_int).congr (Filter.Eventually.of_forall fun p ↦ mul_comm (g p.1) (f p.2))
  have hsum : Integrable (fun p : 𝒳 × 𝒳 ↦ (1 / 2 : ℝ) * (f p.1 * g p.2 + f p.2 * g p.1))
      (μ.prod μ) := (hfg.add hgf).const_mul (1 / 2 : ℝ)
  have hdiff : Integrable (fun p : 𝒳 × 𝒳 ↦ (1 / 2 : ℝ) * |f p.1 * g p.2 - f p.2 * g p.1|)
      (μ.prod μ) := (hfg.sub hgf).abs.const_mul (1 / 2 : ℝ)
  have hpw : ∀ p : 𝒳 × 𝒳, min (f p.1 * g p.2) (f p.2 * g p.1) =
      (1 / 2 : ℝ) * (f p.1 * g p.2 + f p.2 * g p.1) -
        (1 / 2 : ℝ) * |f p.1 * g p.2 - f p.2 * g p.1| := fun p ↦ by
    rcases le_total (f p.1 * g p.2) (f p.2 * g p.1) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  have h1 : ∫ p : 𝒳 × 𝒳, f p.1 * g p.2 ∂(μ.prod μ) = 1 := by
    rw [integral_prod_mul, hf1, hg1, mul_one]
  have h2 : ∫ p : 𝒳 × 𝒳, f p.2 * g p.1 ∂(μ.prod μ) = 1 := by
    have hcomm : (∫ p : 𝒳 × 𝒳, f p.2 * g p.1 ∂(μ.prod μ)) =
        ∫ p : 𝒳 × 𝒳, g p.1 * f p.2 ∂(μ.prod μ) :=
      integral_congr_ae (Filter.Eventually.of_forall fun p ↦ mul_comm (f p.2) (g p.1))
    rw [hcomm, integral_prod_mul, hg1, hf1, mul_one]
  calc ∫ p : 𝒳 × 𝒳, min (f p.1 * g p.2) (f p.2 * g p.1) ∂(μ.prod μ)
      = ∫ p : 𝒳 × 𝒳, ((1 / 2 : ℝ) * (f p.1 * g p.2 + f p.2 * g p.1) -
          (1 / 2 : ℝ) * |f p.1 * g p.2 - f p.2 * g p.1|) ∂(μ.prod μ) :=
        integral_congr_ae (Filter.Eventually.of_forall hpw)
    _ = (1 / 2 : ℝ) * ((∫ p : 𝒳 × 𝒳, f p.1 * g p.2 ∂(μ.prod μ)) +
          (∫ p : 𝒳 × 𝒳, f p.2 * g p.1 ∂(μ.prod μ))) -
        (1 / 2 : ℝ) * ∫ p : 𝒳 × 𝒳, |f p.1 * g p.2 - f p.2 * g p.1| ∂(μ.prod μ) := by
        rw [integral_sub hsum hdiff, integral_const_mul, integral_const_mul, integral_add hfg hgf]
    _ = 1 - (1 / 2 : ℝ) * ∫ p : 𝒳 × 𝒳, |f p.1 * g p.2 - f p.2 * g p.1| ∂(μ.prod μ) := by
        rw [h1, h2]; ring

/-- The stationary IMH mean acceptance rate is nonnegative. -/
theorem imhMeanAcceptRate_nonneg {𝒳 : Type*} [MeasurableSpace 𝒳]
    (μ : Measure 𝒳) [SFinite μ] {f g : 𝒳 → ℝ}
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hf_int : Integrable f μ) (hg_int : Integrable g μ)
    (hf1 : ∫ x, f x ∂μ = 1) (hg1 : ∫ x, g x ∂μ = 1) :
    0 ≤ imhMeanAcceptRate μ f g := by
  rw [imhMeanAcceptRate_eq_integral_min μ hf_meas hg_meas hf_nn hg_nn hf_int hg_int hf1 hg1]
  exact integral_nonneg fun p ↦ le_min (mul_nonneg (hf_nn p.1) (hg_nn p.2))
    (mul_nonneg (hf_nn p.2) (hg_nn p.1))

/-- The stationary IMH mean acceptance rate is at most `1`. -/
theorem imhMeanAcceptRate_le_one {𝒳 : Type*} [MeasurableSpace 𝒳]
    (μ : Measure 𝒳) [SFinite μ] {f g : 𝒳 → ℝ}
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hf_int : Integrable f μ) (hg_int : Integrable g μ)
    (hf1 : ∫ x, f x ∂μ = 1) (hg1 : ∫ x, g x ∂μ = 1) :
    imhMeanAcceptRate μ f g ≤ 1 := by
  rw [imhMeanAcceptRate_eq_one_sub_half_double_integral μ hf_meas hg_meas hf_nn hg_nn
    hf_int hg_int hf1 hg1]
  have hnn : 0 ≤ ∫ p : 𝒳 × 𝒳, |f p.1 * g p.2 - f p.2 * g p.1| ∂(μ.prod μ) :=
    integral_nonneg fun _ ↦ abs_nonneg _
  linarith

/-- Two-sided total-variation sandwich for the stationary IMH mean acceptance rate:
$1 - 2\, d_{\mathrm{TV}}(g\mu, f\mu) \le \bar{\alpha} \le 1 - d_{\mathrm{TV}}(g\mu, f\mu)$. -/
theorem imh_acceptance_tv_sandwich {𝒳 : Type*} [MeasurableSpace 𝒳]
    (μ : Measure 𝒳) [SFinite μ] {f g : 𝒳 → ℝ}
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hf_int : Integrable f μ) (hg_int : Integrable g μ)
    (hf1 : ∫ x, f x ∂μ = 1) (hg1 : ∫ x, g x ∂μ = 1) :
    1 - 2 * probTvDist (μ.withDensity (ENNReal.ofReal ∘ g))
        (μ.withDensity (ENNReal.ofReal ∘ f)) ≤ imhMeanAcceptRate μ f g ∧
      imhMeanAcceptRate μ f g ≤
        1 - probTvDist (μ.withDensity (ENNReal.ofReal ∘ g))
          (μ.withDensity (ENNReal.ofReal ∘ f)) := by
  have hα := imhMeanAcceptRate_eq_one_sub_half_double_integral μ hf_meas hg_meas hf_nn hg_nn
    hf_int hg_int hf1 hg1
  have hfg : Integrable (fun p : 𝒳 × 𝒳 ↦ f p.1 * g p.2) (μ.prod μ) := hf_int.mul_prod hg_int
  have hgf : Integrable (fun p : 𝒳 × 𝒳 ↦ f p.2 * g p.1) (μ.prod μ) :=
    (hg_int.mul_prod hf_int).congr (Filter.Eventually.of_forall fun p ↦ mul_comm (g p.1) (f p.2))
  have habs_int : Integrable (fun p : 𝒳 × 𝒳 ↦ |f p.1 * g p.2 - f p.2 * g p.1|) (μ.prod μ) :=
    (hfg.sub hgf).abs
  have htv_l1 : probTvDist (μ.withDensity (ENNReal.ofReal ∘ g))
        (μ.withDensity (ENNReal.ofReal ∘ f)) =
      (1 / 2 : ℝ) * ∫ x, |f x - g x| ∂μ := by
    rw [probTvDist_comm]
    exact probTvDist_withDensity_eq_half_integral_abs_sub μ hf_meas hg_meas hf_nn hg_nn
      hf_int hg_int hf1 hg1
  constructor
  · -- Lower bound via triangle inequality with ± g(x) g(x')
    have hrhs1 : Integrable (fun p : 𝒳 × 𝒳 ↦ |f p.1 - g p.1| * g p.2) (μ.prod μ) :=
      (hf_int.sub hg_int).abs.mul_prod hg_int
    have hrhs2 : Integrable (fun p : 𝒳 × 𝒳 ↦ g p.1 * |f p.2 - g p.2|) (μ.prod μ) :=
      hg_int.mul_prod (hf_int.sub hg_int).abs
    have htri : ∀ p : 𝒳 × 𝒳, |f p.1 * g p.2 - f p.2 * g p.1| ≤
        |f p.1 - g p.1| * g p.2 + g p.1 * |f p.2 - g p.2| := fun p ↦ by
      have hsplit : f p.1 * g p.2 - f p.2 * g p.1 =
          (f p.1 - g p.1) * g p.2 + g p.1 * (g p.2 - f p.2) := by ring
      calc |f p.1 * g p.2 - f p.2 * g p.1|
          = |(f p.1 - g p.1) * g p.2 + g p.1 * (g p.2 - f p.2)| := by rw [hsplit]
        _ ≤ |(f p.1 - g p.1) * g p.2| + |g p.1 * (g p.2 - f p.2)| := abs_add_le _ _
        _ = |f p.1 - g p.1| * g p.2 + g p.1 * |f p.2 - g p.2| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (hg_nn p.2), abs_of_nonneg (hg_nn p.1),
              abs_sub_comm (g p.2) (f p.2)]
    have hle : ∫ p : 𝒳 × 𝒳, |f p.1 * g p.2 - f p.2 * g p.1| ∂(μ.prod μ) ≤
        2 * ∫ x, |f x - g x| ∂μ := by
      calc ∫ p : 𝒳 × 𝒳, |f p.1 * g p.2 - f p.2 * g p.1| ∂(μ.prod μ)
          ≤ ∫ p : 𝒳 × 𝒳, (|f p.1 - g p.1| * g p.2 + g p.1 * |f p.2 - g p.2|) ∂(μ.prod μ) :=
            integral_mono habs_int (hrhs1.add hrhs2) htri
        _ = (∫ p : 𝒳 × 𝒳, |f p.1 - g p.1| * g p.2 ∂(μ.prod μ)) +
            (∫ p : 𝒳 × 𝒳, g p.1 * |f p.2 - g p.2| ∂(μ.prod μ)) := integral_add hrhs1 hrhs2
        _ = (∫ x, |f x - g x| ∂μ) * (∫ y, g y ∂μ) +
            (∫ x, g x ∂μ) * (∫ y, |f y - g y| ∂μ) := by
            rw [integral_prod_mul (f := fun x ↦ |f x - g x|) (g := g),
              integral_prod_mul (f := g) (g := fun y ↦ |f y - g y|)]
        _ = 2 * ∫ x, |f x - g x| ∂μ := by rw [hg1]; ring
    linarith
  · -- Upper bound via test function φ(x, x') = 1_A(x') - 1_A(x) on A = {g < f}
    let A : Set 𝒳 := {x | g x < f x}
    have hA : MeasurableSet A := measurableSet_lt hg_meas hf_meas
    let φ : 𝒳 × 𝒳 → ℝ := fun p ↦ A.indicator (fun _ ↦ (1 : ℝ)) p.2 - A.indicator (fun _ ↦ 1) p.1
    have hφ_le : ∀ p : 𝒳 × 𝒳, |φ p| ≤ 1 := fun p ↦ by
      dsimp only [φ]
      by_cases h1 : p.1 ∈ A <;> by_cases h2 : p.2 ∈ A <;>
        simp [indicator_of_mem, indicator_of_notMem, h1, h2]
    have ht1 : Integrable (fun p : 𝒳 × 𝒳 ↦ f p.1 * A.indicator g p.2) (μ.prod μ) :=
      hf_int.mul_prod (hg_int.indicator hA)
    have ht2 : Integrable (fun p : 𝒳 × 𝒳 ↦ A.indicator f p.1 * g p.2) (μ.prod μ) :=
      (hf_int.indicator hA).mul_prod hg_int
    have ht3 : Integrable (fun p : 𝒳 × 𝒳 ↦ g p.1 * A.indicator f p.2) (μ.prod μ) :=
      hg_int.mul_prod (hf_int.indicator hA)
    have ht4 : Integrable (fun p : 𝒳 × 𝒳 ↦ A.indicator g p.1 * f p.2) (μ.prod μ) :=
      (hg_int.indicator hA).mul_prod hf_int
    have ht12 : Integrable (fun p : 𝒳 × 𝒳 ↦
        f p.1 * A.indicator g p.2 - A.indicator f p.1 * g p.2) (μ.prod μ) := ht1.sub ht2
    have ht123 : Integrable (fun p : 𝒳 × 𝒳 ↦
        f p.1 * A.indicator g p.2 - A.indicator f p.1 * g p.2 -
          g p.1 * A.indicator f p.2) (μ.prod μ) := ht12.sub ht3
    have hexpand : ∀ p : 𝒳 × 𝒳, (f p.1 * g p.2 - f p.2 * g p.1) * φ p =
        f p.1 * A.indicator g p.2 - A.indicator f p.1 * g p.2 -
          g p.1 * A.indicator f p.2 + A.indicator g p.1 * f p.2 := fun p ↦ by
      dsimp only [φ]
      by_cases h1 : p.1 ∈ A <;> by_cases h2 : p.2 ∈ A <;>
        simp [indicator_of_mem, indicator_of_notMem, h1, h2] <;> ring
    have hprod_int : Integrable (fun p : 𝒳 × 𝒳 ↦ (f p.1 * g p.2 - f p.2 * g p.1) * φ p)
        (μ.prod μ) :=
      (ht123.add ht4).congr (Filter.Eventually.of_forall fun p ↦ (hexpand p).symm)
    have heval : (∫ p : 𝒳 × 𝒳, (f p.1 * g p.2 - f p.2 * g p.1) * φ p ∂(μ.prod μ)) =
        -2 * probTvDist (μ.withDensity (ENNReal.ofReal ∘ g))
          (μ.withDensity (ENNReal.ofReal ∘ f)) := by
      have h1 := integral_congr_ae (μ := μ.prod μ) (Filter.Eventually.of_forall hexpand)
      rw [h1, integral_add ht123 ht4, integral_sub ht12 ht3, integral_sub ht1 ht2,
        integral_prod_mul (f := f) (g := A.indicator g),
        integral_prod_mul (f := A.indicator f) (g := g),
        integral_prod_mul (f := g) (g := A.indicator f),
        integral_prod_mul (f := A.indicator g) (g := f),
        hf1, hg1, one_mul, mul_one, mul_one, one_mul,
        integral_indicator hA, integral_indicator hA]
      have htv_set : probTvDist (μ.withDensity (ENNReal.ofReal ∘ g))
            (μ.withDensity (ENNReal.ofReal ∘ f)) =
          (∫ x in A, f x ∂μ) - ∫ x in A, g x ∂μ := by
        rw [probTvDist_comm,
          probTvDist_withDensity_eq_setIntegral_sub μ hf_meas hg_meas hf_nn hg_nn
            hf_int hg_int hf1 hg1,
          integral_sub hf_int.integrableOn hg_int.integrableOn]
      rw [htv_set]
      ring
    have hbound : -(∫ p : 𝒳 × 𝒳, (f p.1 * g p.2 - f p.2 * g p.1) * φ p ∂(μ.prod μ)) ≤
        ∫ p : 𝒳 × 𝒳, |f p.1 * g p.2 - f p.2 * g p.1| ∂(μ.prod μ) := by
      rw [← integral_neg]
      refine integral_mono hprod_int.neg habs_int fun p ↦ ?_
      calc -((f p.1 * g p.2 - f p.2 * g p.1) * φ p)
          ≤ |(f p.1 * g p.2 - f p.2 * g p.1) * φ p| := neg_le_abs _
        _ = |f p.1 * g p.2 - f p.2 * g p.1| * |φ p| := abs_mul _ _
        _ ≤ |f p.1 * g p.2 - f p.2 * g p.1| * 1 :=
            mul_le_mul_of_nonneg_left (hφ_le p) (abs_nonneg _)
        _ = |f p.1 * g p.2 - f p.2 * g p.1| := mul_one _
    rw [heval] at hbound
    linarith

/-- Reverse reading of the IMH–TV sandwich: two-sided total-variation bounds in terms of the
stationary IMH mean acceptance rate $\bar{\alpha}$:
$\frac{1 - \bar{\alpha}}{2} \le d_{\mathrm{TV}}(g\mu, f\mu) \le 1 - \bar{\alpha}$. -/
theorem tv_sandwich_from_imh_acceptance {𝒳 : Type*} [MeasurableSpace 𝒳]
    (μ : Measure 𝒳) [SFinite μ] {f g : 𝒳 → ℝ}
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hf_int : Integrable f μ) (hg_int : Integrable g μ)
    (hf1 : ∫ x, f x ∂μ = 1) (hg1 : ∫ x, g x ∂μ = 1) :
    (1 - imhMeanAcceptRate μ f g) / 2 ≤
        probTvDist (μ.withDensity (ENNReal.ofReal ∘ g))
          (μ.withDensity (ENNReal.ofReal ∘ f)) ∧
      probTvDist (μ.withDensity (ENNReal.ofReal ∘ g))
          (μ.withDensity (ENNReal.ofReal ∘ f)) ≤
        1 - imhMeanAcceptRate μ f g := by
  have ⟨hlo, hhi⟩ := imh_acceptance_tv_sandwich μ hf_meas hg_meas hf_nn hg_nn
    hf_int hg_int hf1 hg1
  constructor <;> linarith

/-! ### Pinsker and $\chi^2$ KL divergence diagnostic bounds -/

/-- Extended-real lower bound on KL divergence from the stationary IMH mean acceptance rate,
combining Pinsker's inequality with the IMH–TV sandwich without assuming finite KL divergence:
$\frac{1}{2}(1 - \bar{\alpha})^2 \le D_{\mathrm{KL}}(f\mu \,\Vert\, g\mu)$. -/
theorem half_sq_one_sub_imhMeanAcceptRate_le_klDiv {𝒳 : Type*} [MeasurableSpace 𝒳]
    (μ : Measure 𝒳) [SFinite μ] {f g : 𝒳 → ℝ}
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hf_int : Integrable f μ) (hg_int : Integrable g μ)
    (hf1 : ∫ x, f x ∂μ = 1) (hg1 : ∫ x, g x ∂μ = 1) :
    ENNReal.ofReal ((1 / 2 : ℝ) * (1 - imhMeanAcceptRate μ f g) ^ 2) ≤
      klDiv (μ.withDensity (ENNReal.ofReal ∘ f))
        (μ.withDensity (ENNReal.ofReal ∘ g)) := by
  let πt := μ.withDensity (ENNReal.ofReal ∘ f)
  let πq := μ.withDensity (ENNReal.ofReal ∘ g)
  have : IsProbabilityMeasure πt := isProbabilityMeasure_withDensity_ofReal hf_nn hf_int hf1
  have : IsProbabilityMeasure πq := isProbabilityMeasure_withDensity_ofReal hg_nn hg_int hg1
  have hle1 : imhMeanAcceptRate μ f g ≤ 1 :=
    imhMeanAcceptRate_le_one μ hf_meas hg_meas hf_nn hg_nn hf_int hg_int hf1 hg1
  have htv : (1 - imhMeanAcceptRate μ f g) / 2 ≤ probTvDist πt πq := by
    rw [probTvDist_comm]
    exact (tv_sandwich_from_imh_acceptance μ hf_meas hg_meas hf_nn hg_nn hf_int hg_int hf1 hg1).1
  have htv_dist : 1 - imhMeanAcceptRate μ f g ≤ tvDist πt πq := by
    rw [probTvDist_def] at htv
    linarith
  have hsq : (1 - imhMeanAcceptRate μ f g) ^ 2 ≤ tvDist πt πq ^ 2 := by
    have hnn : 0 ≤ 1 - imhMeanAcceptRate μ f g := sub_nonneg.mpr hle1
    nlinarith
  have hpinsker : etvDist πt πq ^ 2 ≤ 2 * klDiv πt πq :=
    TauCeti.etvDist_sq_le_two_mul_klDiv (μ := πt) (ν := πq)
  have hsq_enn : ENNReal.ofReal ((1 - imhMeanAcceptRate μ f g) ^ 2) ≤ 2 * klDiv πt πq := by
    calc ENNReal.ofReal ((1 - imhMeanAcceptRate μ f g) ^ 2)
        ≤ ENNReal.ofReal (tvDist πt πq ^ 2) := ENNReal.ofReal_le_ofReal hsq
      _ = ENNReal.ofReal (tvDist πt πq) ^ 2 := ENNReal.ofReal_pow tvDist_nonneg 2
      _ = etvDist πt πq ^ 2 := by rw [ofReal_tvDist]
      _ ≤ 2 * klDiv πt πq := hpinsker
  calc ENNReal.ofReal ((1 / 2 : ℝ) * (1 - imhMeanAcceptRate μ f g) ^ 2)
      = (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal ((1 - imhMeanAcceptRate μ f g) ^ 2) := by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2), one_div,
          ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat]
    _ ≤ (2 : ℝ≥0∞)⁻¹ * (2 * klDiv πt πq) := mul_le_mul_right hsq_enn _
    _ = klDiv πt πq := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

/-- Real-valued lower bound on finite KL divergence from the stationary IMH mean acceptance rate:
$\frac{1}{2}(1 - \bar{\alpha})^2 \le D_{\mathrm{KL}}(f\mu \,\Vert\, g\mu)$. -/
theorem half_sq_one_sub_imhMeanAcceptRate_le_toReal_klDiv {𝒳 : Type*} [MeasurableSpace 𝒳]
    (μ : Measure 𝒳) [SFinite μ] {f g : 𝒳 → ℝ}
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hf_int : Integrable f μ) (hg_int : Integrable g μ)
    (hf1 : ∫ x, f x ∂μ = 1) (hg1 : ∫ x, g x ∂μ = 1)
    (hkl : klDiv (μ.withDensity (ENNReal.ofReal ∘ f))
      (μ.withDensity (ENNReal.ofReal ∘ g)) ≠ ∞) :
    (1 / 2 : ℝ) * (1 - imhMeanAcceptRate μ f g) ^ 2 ≤
      (klDiv (μ.withDensity (ENNReal.ofReal ∘ f))
        (μ.withDensity (ENNReal.ofReal ∘ g))).toReal := by
  have h := half_sq_one_sub_imhMeanAcceptRate_le_klDiv μ hf_meas hg_meas hf_nn hg_nn
    hf_int hg_int hf1 hg1
  have hnn : 0 ≤ (1 / 2 : ℝ) * (1 - imhMeanAcceptRate μ f g) ^ 2 := by positivity
  have hmono := ENNReal.toReal_mono hkl h
  rwa [ENNReal.toReal_ofReal hnn] at hmono

/-- Two-sided KL divergence diagnostic sandwich combining the IMH–Pinsker lower bound and the
second-moment $\chi^2$ upper bound: when $D_{\chi^2}(\pi_t \,\Vert\, \pi_q) < \infty$ and
$\rho = \mathbb{E}_{\pi_q}[(\mathrm{d}\pi_t / \mathrm{d}\pi_q)^2]$, we have
$\rho = 1 + D_{\chi^2}(\pi_t \,\Vert\, \pi_q)$ and
$\frac{1}{2}(1 - \bar{\alpha})^2 \le D_{\mathrm{KL}}(\pi_t \,\Vert\, \pi_q) \le \log \rho$. -/
theorem klDiv_sandwich_imh_chiSq {𝒳 : Type*} [MeasurableSpace 𝒳]
    (μ : Measure 𝒳) [SFinite μ] {f g : 𝒳 → ℝ}
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hf_int : Integrable f μ) (hg_int : Integrable g μ)
    (hf1 : ∫ x, f x ∂μ = 1) (hg1 : ∫ x, g x ∂μ = 1)
    (hχ : chiSqDiv (μ.withDensity (ENNReal.ofReal ∘ f))
      (μ.withDensity (ENNReal.ofReal ∘ g)) ≠ ∞) :
    let πt := μ.withDensity (ENNReal.ofReal ∘ f)
    let πq := μ.withDensity (ENNReal.ofReal ∘ g)
    let ρ := ∫ x, (πt.rnDeriv πq x).toReal ^ 2 ∂πq
    ρ = 1 + (chiSqDiv πt πq).toReal ∧
      (1 / 2 : ℝ) * (1 - imhMeanAcceptRate μ f g) ^ 2 ≤ (klDiv πt πq).toReal ∧
      (klDiv πt πq).toReal ≤ Real.log ρ := by
  let πt := μ.withDensity (ENNReal.ofReal ∘ f)
  let πq := μ.withDensity (ENNReal.ofReal ∘ g)
  have : IsProbabilityMeasure πt := isProbabilityMeasure_withDensity_ofReal hf_nn hf_int hf1
  have : IsProbabilityMeasure πq := isProbabilityMeasure_withDensity_ofReal hg_nn hg_int hg1
  have hρ : ∫ x, (πt.rnDeriv πq x).toReal ^ 2 ∂πq = 1 + (chiSqDiv πt πq).toReal := by
    rw [InformationTheory.integral_sq_rnDeriv_eq_toReal_chiSqDiv_add_one hχ, add_comm]
  have hup_enn : klDiv πt πq ≤ ENNReal.ofReal (Real.log (1 + (chiSqDiv πt πq).toReal)) :=
    InformationTheory.klDiv_le_ofReal_log_one_add_toReal_chiSqDiv hχ
  have hkl_ne_top : klDiv πt πq ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hup_enn
  have hlo : (1 / 2 : ℝ) * (1 - imhMeanAcceptRate μ f g) ^ 2 ≤ (klDiv πt πq).toReal :=
    half_sq_one_sub_imhMeanAcceptRate_le_toReal_klDiv μ hf_meas hg_meas hf_nn hg_nn
      hf_int hg_int hf1 hg1 hkl_ne_top
  have hlog_nn : 0 ≤ Real.log (1 + (chiSqDiv πt πq).toReal) :=
    Real.log_nonneg (by linarith [ENNReal.toReal_nonneg (a := chiSqDiv πt πq)])
  have hup : (klDiv πt πq).toReal ≤ Real.log (∫ x, (πt.rnDeriv πq x).toReal ^ 2 ∂πq) := by
    rw [hρ]
    have hmono := ENNReal.toReal_mono ENNReal.ofReal_ne_top hup_enn
    rwa [ENNReal.toReal_ofReal hlog_nn] at hmono
  exact ⟨hρ, hlo, hup⟩

/-! ### Intended-domain non-vacuity and sharpness witnesses -/

/-- Continuous Lebesgue-density non-vacuity witness on `ℝ`: for shifted unit-variance Gaussian
densities `f = gaussianPDFReal 1 1` and `g = gaussianPDFReal 0 1`, all hypotheses of the
IMH–TV sandwich and the IMH–$\chi^2$ KL sandwich hold jointly with strictly positive TV and KL
divergences, finite $\chi^2$ divergence, and `imhMeanAcceptRate volume f g < 1`. -/
theorem gaussian_imh_kl_sandwich_witness :
    let f := gaussianPDFReal 1 1
    let g := gaussianPDFReal 0 1
    let πt := (volume : Measure ℝ).withDensity (ENNReal.ofReal ∘ f)
    let πq := (volume : Measure ℝ).withDensity (ENNReal.ofReal ∘ g)
    Measurable f ∧ Measurable g ∧ (∀ x, 0 < f x) ∧ (∀ x, 0 < g x) ∧
      Integrable f volume ∧ Integrable g volume ∧
      (∫ x, f x ∂volume = 1) ∧ (∫ x, g x ∂volume = 1) ∧
      chiSqDiv πt πq ≠ ∞ ∧ 0 < probTvDist πq πt ∧ 0 < klDiv πt πq ∧
      imhMeanAcceptRate volume f g < 1 := by
  let f := gaussianPDFReal 1 1
  let g := gaussianPDFReal 0 1
  let πt : Measure ℝ := volume.withDensity (ENNReal.ofReal ∘ f)
  let πq : Measure ℝ := volume.withDensity (ENNReal.ofReal ∘ g)
  have hv : (1 : ℝ≥0) ≠ 0 := one_ne_zero
  have hf_meas : Measurable f := measurable_gaussianPDFReal 1 1
  have hg_meas : Measurable g := measurable_gaussianPDFReal 0 1
  have hf_pos : ∀ x, 0 < f x := fun x ↦ gaussianPDFReal_pos 1 1 x hv
  have hg_pos : ∀ x, 0 < g x := fun x ↦ gaussianPDFReal_pos 0 1 x hv
  have hf_int : Integrable f volume := integrable_gaussianPDFReal 1 1
  have hg_int : Integrable g volume := integrable_gaussianPDFReal 0 1
  have hf1 : ∫ x, f x ∂volume = 1 := integral_gaussianPDFReal_eq_one 1 hv
  have hg1 : ∫ x, g x ∂volume = 1 := integral_gaussianPDFReal_eq_one 0 hv
  have hπt_eq : πt = gaussianReal 1 1 := (gaussianReal_of_var_ne_zero 1 hv).symm
  have hπq_eq : πq = gaussianReal 0 1 := (gaussianReal_of_var_ne_zero 0 hv).symm
  have : IsProbabilityMeasure πt :=
    isProbabilityMeasure_withDensity_ofReal (fun x ↦ (hf_pos x).le) hf_int hf1
  have : IsProbabilityMeasure πq :=
    isProbabilityMeasure_withDensity_ofReal (fun x ↦ (hg_pos x).le) hg_int hg1
  have hac : πt ≪ πq := by
    rw [hπt_eq, hπq_eq]
    exact (gaussianReal_absolutelyContinuous 1 hv).trans (gaussianReal_absolutelyContinuous' 0 hv)
  -- Express `πt = πq.withDensity (f / g)` to evaluate `πt.rnDeriv πq` and prove finite χ²
  let r : ℝ → ℝ := fun x ↦ f x / g x
  have hr_meas : Measurable r := hf_meas.div hg_meas
  have hr_pos : ∀ x, 0 < r x := fun x ↦ div_pos (hf_pos x) (hg_pos x)
  have hgm : Measurable (ENNReal.ofReal ∘ g) := hg_meas.ennreal_ofReal
  have hrm0 : Measurable (ENNReal.ofReal ∘ r) := hr_meas.ennreal_ofReal
  have hπt_wd : πt = πq.withDensity (ENNReal.ofReal ∘ r) := by
    dsimp only [πt, πq]
    rw [← withDensity_mul volume hgm hrm0]
    congr 1; funext x
    simp only [Pi.mul_apply, Function.comp_apply, r]
    rw [← ENNReal.ofReal_mul (hg_pos x).le, mul_div_cancel₀ _ (hg_pos x).ne']
  have hrn : πt.rnDeriv πq =ᵐ[πq] ENNReal.ofReal ∘ r := by
    rw [hπt_wd]
    exact Measure.rnDeriv_withDensity πq hrm0
  have hr_sq_mul : ∀ x : ℝ, r x ^ 2 * g x = Real.exp 1 * gaussianPDFReal 2 1 x := fun x ↦ by
    simp only [r, f, g, gaussianPDFReal_def, NNReal.coe_one, mul_one]
    have hdiv : ((√(2 * Real.pi))⁻¹ * Real.exp (-(x - 1) ^ 2 / 2)) /
        ((√(2 * Real.pi))⁻¹ * Real.exp (-(x - 0) ^ 2 / 2)) = Real.exp (x - 1 / 2) := by
      rw [mul_div_mul_left _ _ (by positivity), ← Real.exp_sub]
      congr 1; ring
    rw [hdiv, ← Real.exp_nat_mul]
    calc Real.exp (↑(2 : ℕ) * (x - 1 / 2)) * ((√(2 * Real.pi))⁻¹ * Real.exp (-(x - 0) ^ 2 / 2))
        = (√(2 * Real.pi))⁻¹ * (Real.exp (2 * (x - 1 / 2)) * Real.exp (-(x - 0) ^ 2 / 2)) := by
          push_cast; ring
      _ = (√(2 * Real.pi))⁻¹ * Real.exp (1 + -(x - 2) ^ 2 / 2) := by
          rw [← Real.exp_add]; congr 2; ring
      _ = Real.exp 1 * ((√(2 * Real.pi))⁻¹ * Real.exp (-(x - 2) ^ 2 / 2)) := by
          rw [Real.exp_add]; ring
  have hχ_ne_top : chiSqDiv πt πq ≠ ∞ := by
    rw [InformationTheory.chiSqDiv_of_ac hac]
    have hcongr : (∫⁻ x, ENNReal.ofReal (((πt.rnDeriv πq x).toReal - 1) ^ 2) ∂πq) =
        ∫⁻ x, ENNReal.ofReal ((r x - 1) ^ 2) ∂πq := by
      refine lintegral_congr_ae (hrn.mono fun x hx ↦ ?_)
      simp only [hx, Function.comp_apply, ENNReal.toReal_ofReal (hr_pos x).le]
    rw [hcongr]
    have hrm : Measurable (fun x : ℝ ↦ ENNReal.ofReal ((r x - 1) ^ 2)) :=
      ((hr_meas.sub measurable_const).pow_const 2).ennreal_ofReal
    have hlint : (∫⁻ x, ENNReal.ofReal ((r x - 1) ^ 2) ∂πq) =
        ∫⁻ x, ENNReal.ofReal ((r x - 1) ^ 2 * g x) ∂volume := by
      dsimp only [πq]
      rw [lintegral_withDensity_eq_lintegral_mul volume hgm hrm]
      refine lintegral_congr fun x ↦ ?_
      simp only [Pi.mul_apply, Function.comp_apply]
      rw [mul_comm, ← ENNReal.ofReal_mul (sq_nonneg _)]
    rw [hlint]
    have hint_sq : Integrable (fun x ↦ (r x - 1) ^ 2 * g x) volume := by
      have hexp : (fun x ↦ (r x - 1) ^ 2 * g x) =
          fun x ↦ Real.exp 1 * gaussianPDFReal 2 1 x - 2 * f x + g x := by
        funext x
        have hr1 : r x * g x = f x := div_mul_cancel₀ _ (hg_pos x).ne'
        calc (r x - 1) ^ 2 * g x
            = r x ^ 2 * g x - 2 * (r x * g x) + g x := by ring
          _ = Real.exp 1 * gaussianPDFReal 2 1 x - 2 * f x + g x := by rw [hr_sq_mul x, hr1]
      rw [hexp]
      exact (((integrable_gaussianPDFReal 2 1).const_mul (Real.exp 1)).sub
        (hf_int.const_mul 2)).add hg_int
    rw [← ofReal_integral_eq_lintegral_ofReal hint_sq
      (Filter.Eventually.of_forall fun x ↦ mul_nonneg (sq_nonneg _) (hg_pos x).le)]
    exact ENNReal.ofReal_ne_top
  have hne : πq ≠ πt := by
    intro heq
    have h1 := congrArg (fun m : Measure ℝ ↦ ∫ x, x ∂m) heq
    rw [hπq_eq, hπt_eq, integral_id_gaussianReal, integral_id_gaussianReal] at h1
    norm_num at h1
  have htv_pos : 0 < probTvDist πq πt := by
    refine lt_of_le_of_ne (probTvDist_nonneg πq πt) fun h0 ↦ hne ?_
    rw [probTvDist_def] at h0
    have htv0 : tvDist πq πt = 0 := by linarith
    exact (tvDist_eq_zero_iff (μ := πq) (ν := πt)).mp htv0
  have hα_lt_one : imhMeanAcceptRate volume f g < 1 := by
    have hhi := (imh_acceptance_tv_sandwich volume hf_meas hg_meas (fun x ↦ (hf_pos x).le)
      (fun x ↦ (hg_pos x).le) hf_int hg_int hf1 hg1).2
    linarith
  have hkl_pos : 0 < klDiv πt πq := by
    have hlb := half_sq_one_sub_imhMeanAcceptRate_le_klDiv volume hf_meas hg_meas
      (fun x ↦ (hf_pos x).le) (fun x ↦ (hg_pos x).le) hf_int hg_int hf1 hg1
    have hpos_r : 0 < (1 / 2 : ℝ) * (1 - imhMeanAcceptRate volume f g) ^ 2 := by
      have : 0 < 1 - imhMeanAcceptRate volume f g := sub_pos.mpr hα_lt_one
      positivity
    exact (ENNReal.ofReal_pos.mpr hpos_r).trans_le hlb
  exact ⟨hf_meas, hg_meas, hf_pos, hg_pos, hf_int, hg_int, hf1, hg1,
    hχ_ne_top, htv_pos, hkl_pos, hα_lt_one⟩

/-- Sharpness witness on `Bool` under counting measure: putting target mass `1` on `true` and
proposal mass `1 / 2` on each element achieves exact equality in the upper IMH–TV bound
$\bar{\alpha} = 1 / 2 = 1 - d_{\mathrm{TV}}(g\mu, f\mu)$. -/
theorem bool_imh_acceptance_upper_sharp :
    let f : Bool → ℝ := fun b ↦ if b then 1 else 0
    let g : Bool → ℝ := fun _ ↦ (1 / 2 : ℝ)
    imhMeanAcceptRate Measure.count f g = 1 / 2 ∧
      imhMeanAcceptRate Measure.count f g =
        1 - probTvDist (Measure.count.withDensity (ENNReal.ofReal ∘ g))
          (Measure.count.withDensity (ENNReal.ofReal ∘ f)) := by
  let f : Bool → ℝ := fun b ↦ if b then 1 else 0
  let g : Bool → ℝ := fun _ ↦ (1 / 2 : ℝ)
  have hf_meas : Measurable f := measurable_of_finite f
  have hg_meas : Measurable g := measurable_const
  have hf_nn : ∀ b, 0 ≤ f b := fun b ↦ by cases b <;> norm_num [f]
  have hg_nn : ∀ b, 0 ≤ g b := fun _ ↦ by norm_num [g]
  have hf_int : Integrable f Measure.count := Integrable.of_finite
  have hg_int : Integrable g Measure.count := Integrable.of_finite
  have hf1 : ∫ b, f b ∂Measure.count = 1 := by
    rw [integral_fintype hf_int]
    simp [f]
  have hg1 : ∫ b, g b ∂Measure.count = 1 := by
    rw [integral_fintype hg_int]
    norm_num [g]
  have hα : imhMeanAcceptRate Measure.count f g = 1 / 2 := by
    rw [imhMeanAcceptRate_eq_integral_min Measure.count hf_meas hg_meas hf_nn hg_nn
      hf_int hg_int hf1 hg1]
    have hprod_int : Integrable (fun p : Bool × Bool ↦ min (f p.1 * g p.2) (f p.2 * g p.1))
        (Measure.count.prod Measure.count) := Integrable.of_finite
    rw [integral_prod _ hprod_int, integral_fintype Integrable.of_finite]
    simp_rw [integral_fintype Integrable.of_finite]
    simp [f, g]
  have htv : probTvDist (Measure.count.withDensity (ENNReal.ofReal ∘ g))
        (Measure.count.withDensity (ENNReal.ofReal ∘ f)) = 1 / 2 := by
    change probTvDist (Measure.count.withDensity fun x ↦ ENNReal.ofReal (g x))
        (Measure.count.withDensity fun x ↦ ENNReal.ofReal (f x)) = 1 / 2
    rw [ProbabilityTheory.probTvDist_withDensity_eq_half_integral_abs_sub Measure.count
      hg_meas hf_meas hg_nn hf_nn hg_int hf_int hg1 hf1, integral_fintype Integrable.of_finite]
    simp [f, g]
    norm_num
  exact ⟨hα, by rw [hα, htv]; norm_num⟩

end Papers.arxiv_2610_02377
