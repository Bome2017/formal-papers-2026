module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Reiter Sørensen, Heidi Søgaard
   Christensen, Rasmus Rask Kragh Jørgensen, Martin Bøgsted, "Bounds on the Posterior-to-Prior
   Ratios for Inclusion Belief under Bounded Differential Privacy", arXiv:2608.30473,
   https://arxiv.org/abs/2608.30473. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.DifferentialPrivacy.GaussianMechanismExt
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2608_30473.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.StrongLaw
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Empirical Calibration, Simulation Bayes Update, and Monte Carlo Estimator Theory

Formalization of the Gaussian noise calibration objective, the finite-population Bayesian
inclusion-belief simulation update, and the theoretical properties of the two-stage Monte Carlo
failure-probability estimators from `empirical.tex`
(`arXiv:2608.30473`), proved under standard Lean axioms:

1. **Gaussian noise calibration objective (`\label{eq:lagrange}`, `empirical.tex` L3–12)**:
   `calibrationBadMass`, `calibrationObjective`, exact agreement with the Gaussian bad-region
   probability, differentiability and strict antitonicity on $(0, \infty)$ for $\varepsilon > 0$
   and $\Delta > 0$, boundary limits $\lim_{\sigma \to 0^+} = 1$ and $\lim_{\sigma \to \infty} = 0$,
   unique positive root $\mathcal{L}(\sigma) = 0$ for $\delta \in (0, 1)$, and infimum zero
   without positive attainment at $\delta = 1$.
2. **Simulation Bayesian posterior-to-prior ratio (`\label{eq:stemsfrom}`, `\label{eq:sim_ratio}`,
   `empirical.tex` L18, L52–66, L136–140, L159)**:
   `candidateSet`, `uniformDatasetPrior`, uniform candidate prior $\mathbb{P}(I_i \mid \mathcal{A})
   = 1 / |\mathcal{C}| = 1 / (n - m + 1)$, `orderedAttributeVec`, `orderedAttributeQuery`,
   `simLikelihoodWeight`, `volume`-almost-everywhere conditional density proportionality,
   normalized posterior formula, posterior-to-prior ratio $\mathscr{R}(t) =
   \frac{\gamma(i)}{\sum_{q \in \mathcal{C}} \gamma(q)} |\mathcal{C}|$, degenerate $m = n$
   collapse $\mathscr{R}(t) = 1$, and asymptotic interval expansion as $\varepsilon \to \infty$.
3. **Two-stage Monte Carlo estimator theory (`empirical.tex` L68–103)**:
   `mcTrueFailureProb`, `mcInnerEstimator`, `mcOverallEstimator`, `mcTheoreticalMeanEstimator`,
   tower-property conditional and unconditional unbiasedness, single-realization strong law of
   large numbers, inconsistency of the single-outer-loop estimator when $\mathrm{Var}[\rho(Z_j)]
   > 0$, outer-loop variance decay $\mathrm{Var}[\overline{F}] = \mathrm{Var}[\overline{F}_0] /
   N_1 \to 0$, consistency in probability of $\overline{F}$, and a concrete infinite-product
   probability space witnessing all hypotheses simultaneously.
-/

public section

namespace Papers.arxiv_2608_30473

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-! ## 1. Gaussian Noise Calibration Objective -/

/-- Exact probability mass of the pairwise Gaussian $\varepsilon$-bad region at separation
$\Delta$ and noise scale $\sigma$:
$\Phi(-\varepsilon\sigma / \Delta + \Delta / (2\sigma)) +
\Phi(-\varepsilon\sigma / \Delta - \Delta / (2\sigma))$. -/
noncomputable def calibrationBadMass (ε Δ σ : ℝ) : ℝ :=
  cdf (gaussianReal 0 1) (-(ε * σ / Δ) + Δ / (2 * σ)) +
    cdf (gaussianReal 0 1) (-(ε * σ / Δ) - Δ / (2 * σ))

/-- Unapplied unfolding formula for `calibrationBadMass`. -/
theorem calibrationBadMass_def (ε Δ : ℝ) :
    calibrationBadMass ε Δ = fun σ ↦
      cdf (gaussianReal 0 1) (-(ε * σ / Δ) + Δ / (2 * σ)) +
        cdf (gaussianReal 0 1) (-(ε * σ / Δ) - Δ / (2 * σ)) := by rfl

/-- Pointwise evaluation of `calibrationBadMass`. -/
@[simp, grind =] theorem calibrationBadMass_apply (ε Δ σ : ℝ) :
    calibrationBadMass ε Δ σ =
      cdf (gaussianReal 0 1) (-(ε * σ / Δ) + Δ / (2 * σ)) +
        cdf (gaussianReal 0 1) (-(ε * σ / Δ) - Δ / (2 * σ)) := by rfl

/-- Agreement of `calibrationBadMass` with `InformationTheory.gaussianBadRegionProb`. -/
theorem calibrationBadMass_eq_gaussianBadRegionProb (ε Δ σ : ℝ) :
    calibrationBadMass ε Δ σ = InformationTheory.gaussianBadRegionProb ε Δ σ := by
  rw [calibrationBadMass_apply, InformationTheory.gaussianBadRegionProb_apply]

/-- When $\|f(x) - f(x')\|_2 = \Delta > 0$, $\varepsilon \ge 0$, and $\sigma > 0$, the output law
of `gaussianMechanism f σ` assigns exact mass `calibrationBadMass ε Δ σ` to the pairwise bad
region. -/
theorem law_gaussianMechanism_badRegion_eq_calibrationBadMass {X : Type*} {q : ℕ}
    (f : X → EuclideanSpace ℝ (Fin q)) {ε Δ σ : ℝ} (hε : 0 ≤ ε) (hΔ : 0 < Δ) (hσ : 0 < σ)
    {x x' : X} (hdist : ‖f x - f x'‖ = Δ) :
    ((gaussianMechanism f σ).law x).real
        (InformationTheory.gaussianBadRegion ε (f x) (f x') σ) =
      calibrationBadMass ε Δ σ := by
  have hne : f x ≠ f x' := fun h ↦ by simp [h] at hdist; linarith
  rw [law_gaussianMechanism, ← InformationTheory.isotropicGaussian_def,
    InformationTheory.measureReal_gaussianBadRegion hε hσ hne, hdist,
    ← calibrationBadMass_eq_gaussianBadRegionProb]

/-- Absolute-deviation calibration objective
$\mathcal{L}(\sigma) = |\Phi(-\varepsilon\sigma / \Delta + \Delta / (2\sigma)) +
\Phi(-\varepsilon\sigma / \Delta - \Delta / (2\sigma)) - \delta|$. -/
noncomputable def calibrationObjective (ε Δ δ σ : ℝ) : ℝ :=
  |calibrationBadMass ε Δ σ - δ|

/-- Unapplied unfolding formula for `calibrationObjective`. -/
theorem calibrationObjective_def (ε Δ δ : ℝ) :
    calibrationObjective ε Δ δ = fun σ ↦ |calibrationBadMass ε Δ σ - δ| := by rfl

/-- Pointwise evaluation of `calibrationObjective`. -/
@[simp, grind =] theorem calibrationObjective_apply (ε Δ δ σ : ℝ) :
    calibrationObjective ε Δ δ σ = |calibrationBadMass ε Δ σ - δ| := by rfl

/-- Non-negativity of the calibration objective $\mathcal{L}(\sigma) \ge 0$. -/
theorem calibrationObjective_nonneg (ε Δ δ σ : ℝ) :
    0 ≤ calibrationObjective ε Δ δ σ :=
  abs_nonneg _

/-- The calibration objective vanishes at $\sigma$ iff `calibrationBadMass ε Δ σ = δ`. -/
theorem calibrationObjective_eq_zero_iff (ε Δ δ σ : ℝ) :
    calibrationObjective ε Δ δ σ = 0 ↔ calibrationBadMass ε Δ σ = δ := by
  rw [calibrationObjective_apply, abs_eq_zero, sub_eq_zero]

/-- At $\varepsilon = 0$, symmetry of the standard normal CDF collapses
`calibrationBadMass 0 Δ σ` to $1$. -/
theorem calibrationBadMass_zero_left (Δ σ : ℝ) :
    calibrationBadMass 0 Δ σ = 1 := by
  rw [calibrationBadMass_apply]
  have h1 : -(0 * σ / Δ) + Δ / (2 * σ) = Δ / (2 * σ) := by ring
  have h2 : -(0 * σ / Δ) - Δ / (2 * σ) = -(Δ / (2 * σ)) := by ring
  rw [h1, h2, TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
  ring

private lemma gaussianPDFReal_lower_eq_exp_neg_mul (ε : ℝ) {Δ σ : ℝ} (hΔ : Δ ≠ 0) (hσ : σ ≠ 0) :
    gaussianPDFReal 0 1 (-(ε * σ / Δ) - Δ / (2 * σ)) =
      Real.exp (-ε) * gaussianPDFReal 0 1 (-(ε * σ / Δ) + Δ / (2 * σ)) := by
  rw [gaussianPDFReal_def]
  simp only [NNReal.coe_one, sub_zero, mul_one]
  have hexp :
      -(-(ε * σ / Δ) - Δ / (2 * σ)) ^ 2 / 2 =
        -ε + (-( -(ε * σ / Δ) + Δ / (2 * σ)) ^ 2 / 2) := by
    field_simp [hΔ, hσ]
    ring
  rw [hexp, Real.exp_add]
  ring

/-- Explicit derivative of `calibrationBadMass ε Δ` at every $\sigma \ne 0$ when $\Delta \ne 0$. -/
theorem hasDerivAt_calibrationBadMass (ε : ℝ) {Δ σ : ℝ} (hΔ : Δ ≠ 0) (hσ : σ ≠ 0) :
    HasDerivAt (calibrationBadMass ε Δ)
      (gaussianPDFReal 0 1 (-(ε * σ / Δ) + Δ / (2 * σ)) *
        (-(ε / Δ) * (1 + Real.exp (-ε)) - Δ * (1 - Real.exp (-ε)) / (2 * σ ^ 2))) σ := by
  have hlin : HasDerivAt (fun x : ℝ ↦ -(ε * x / Δ)) (-(ε / Δ)) σ := by
    refine (((hasDerivAt_id σ).const_mul (ε / Δ)).neg.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ by simp only [Pi.neg_apply, id_eq]; ring)).congr_deriv
      (by ring)
  have hinv : HasDerivAt (fun x : ℝ ↦ Δ / (2 * x)) (-(Δ / (2 * σ ^ 2))) σ := by
    have hmul : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 σ :=
      ((hasDerivAt_id σ).const_mul 2).congr_deriv (mul_one 2)
    have hdiv := (hasDerivAt_const σ Δ).div hmul (mul_ne_zero two_ne_zero hσ)
    exact hdiv.congr_deriv (by field_simp [hσ]; ring)
  have hu₁ : HasDerivAt (fun x : ℝ ↦ -(ε * x / Δ) + Δ / (2 * x))
      (-(ε / Δ) + -(Δ / (2 * σ ^ 2))) σ :=
    (hlin.add hinv).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hu₂ : HasDerivAt (fun x : ℝ ↦ -(ε * x / Δ) - Δ / (2 * x))
      (-(ε / Δ) - -(Δ / (2 * σ ^ 2))) σ :=
    (hlin.sub hinv).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hcdf₁ := (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero
    (-(ε * σ / Δ) + Δ / (2 * σ))).comp σ hu₁
  have hcdf₂ := (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero
    (-(ε * σ / Δ) - Δ / (2 * σ))).comp σ hu₂
  have hsum := hcdf₁.add hcdf₂
  rw [gaussianPDFReal_lower_eq_exp_neg_mul ε hΔ hσ] at hsum
  exact (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv
    (by ring)

/-- Continuity of `calibrationBadMass ε Δ` on $(0, \infty)$. -/
theorem continuousOn_calibrationBadMass (ε Δ : ℝ) :
    ContinuousOn (calibrationBadMass ε Δ) (Set.Ioi 0) := by
  have hcdf_cont : Continuous (cdf (gaussianReal 0 1)) :=
    continuous_iff_continuousAt.mpr fun x ↦
      (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).continuousAt
  rw [calibrationBadMass_def]
  have h1 : ContinuousOn (fun σ : ℝ ↦ -(ε * σ / Δ)) (Set.Ioi 0) :=
    ((continuous_const.mul continuous_id).div_const Δ).neg.continuousOn
  have h2 : ContinuousOn (fun σ : ℝ ↦ Δ / (2 * σ)) (Set.Ioi 0) :=
    continuousOn_const.div (continuous_const.mul continuous_id).continuousOn
      fun x hx ↦ mul_ne_zero two_ne_zero (Set.mem_Ioi.mp hx).ne'
  exact (hcdf_cont.comp_continuousOn (h1.add h2)).add (hcdf_cont.comp_continuousOn (h1.sub h2))

/-- Continuity of `calibrationObjective ε Δ δ` on $(0, \infty)$. -/
theorem continuousOn_calibrationObjective (ε Δ δ : ℝ) :
    ContinuousOn (calibrationObjective ε Δ δ) (Set.Ioi 0) := by
  rw [calibrationObjective_def]
  exact ((continuousOn_calibrationBadMass ε Δ).sub continuousOn_const).abs

/-- For $\varepsilon > 0$ and $\Delta > 0$, `calibrationBadMass ε Δ` is strictly decreasing on
$(0, \infty)$. -/
theorem strictAntiOn_calibrationBadMass {ε Δ : ℝ} (hε : 0 < ε) (hΔ : 0 < Δ) :
    StrictAntiOn (calibrationBadMass ε Δ) (Set.Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) (continuousOn_calibrationBadMass ε Δ) ?_
  intro σ hσ_int
  rw [interior_Ioi, Set.mem_Ioi] at hσ_int
  rw [(hasDerivAt_calibrationBadMass ε hΔ.ne' hσ_int.ne').deriv]
  have hpdf : 0 < gaussianPDFReal 0 1 (-(ε * σ / Δ) + Δ / (2 * σ)) :=
    gaussianPDFReal_pos 0 1 _ one_ne_zero
  have hsub : 0 < 1 - Real.exp (-ε) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hε))
  have h1 : 0 < (ε / Δ) * (1 + Real.exp (-ε)) := by positivity
  have h2 : 0 < Δ * (1 - Real.exp (-ε)) / (2 * σ ^ 2) := by positivity
  exact mul_neg_of_pos_of_neg hpdf (by linarith)

/-- As $\sigma \to 0^+$, `calibrationBadMass ε Δ σ` converges to $1$ whenever $\Delta > 0$. -/
theorem tendsto_calibrationBadMass_nhdsGT_zero (ε : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) :
    Tendsto (calibrationBadMass ε Δ) (𝓝[>] 0) (𝓝 1) := by
  have hlin : Tendsto (fun σ : ℝ ↦ -(ε * σ / Δ)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun σ : ℝ ↦ -(ε * σ / Δ)) := by fun_prop
    have h1 := (hc.tendsto 0).mono_left (@nhdsWithin_le_nhds ℝ _ 0 (Set.Ioi 0))
    simpa using h1
  have hinv_top : Tendsto (fun σ : ℝ ↦ Δ / (2 * σ)) (𝓝[>] 0) atTop := by
    have hm : Tendsto (fun σ : ℝ ↦ 2 * σ) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc2 : Continuous (fun σ : ℝ ↦ 2 * σ) := by fun_prop
        have h20 := (hc2.tendsto 0).mono_left (@nhdsWithin_le_nhds ℝ _ 0 (Set.Ioi 0))
        simpa using h20
      · filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
        exact Set.mem_Ioi.mpr (by positivity)
    simpa [div_eq_mul_inv] using
      Filter.Tendsto.const_mul_atTop hΔ (tendsto_inv_nhdsGT_zero.comp hm)
  have hu₁ : Tendsto (fun σ : ℝ ↦ -(ε * σ / Δ) + Δ / (2 * σ)) (𝓝[>] 0) atTop :=
    Filter.Tendsto.add_atTop hlin hinv_top
  have hu₂ : Tendsto (fun σ : ℝ ↦ -(ε * σ / Δ) - Δ / (2 * σ)) (𝓝[>] 0) atBot := by
    simpa [sub_eq_add_neg] using
      Filter.Tendsto.add_atBot hlin (tendsto_neg_atTop_atBot.comp hinv_top)
  simpa [calibrationBadMass_def] using
    ((tendsto_cdf_atTop (μ := gaussianReal 0 1)).comp hu₁).add
      ((tendsto_cdf_atBot (μ := gaussianReal 0 1)).comp hu₂)

/-- As $\sigma \to \infty$, `calibrationBadMass ε Δ σ` converges to $0$ when $\varepsilon > 0$ and
$\Delta > 0$. -/
theorem tendsto_calibrationBadMass_atTop {ε Δ : ℝ} (hε : 0 < ε) (hΔ : 0 < Δ) :
    Tendsto (calibrationBadMass ε Δ) atTop (𝓝 0) := by
  have hlin : Tendsto (fun σ : ℝ ↦ -(ε * σ / Δ)) atTop atBot :=
    (tendsto_neg_atTop_atBot.comp
      (Filter.Tendsto.const_mul_atTop (div_pos hε hΔ) tendsto_id)).congr fun _ ↦ by
      simp only [Function.comp_apply, id_eq]; ring
  have hinv_zero : Tendsto (fun σ : ℝ ↦ Δ / (2 * σ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul
      (tendsto_inv_atTop_zero.comp (Filter.Tendsto.const_mul_atTop (zero_lt_two' ℝ) tendsto_id))
  have hu₁ : Tendsto (fun σ : ℝ ↦ -(ε * σ / Δ) + Δ / (2 * σ)) atTop atBot :=
    Filter.Tendsto.atBot_add hlin hinv_zero
  have hu₂ : Tendsto (fun σ : ℝ ↦ -(ε * σ / Δ) - Δ / (2 * σ)) atTop atBot := by
    simpa [sub_eq_add_neg] using Filter.Tendsto.atBot_add hlin hinv_zero.neg
  simpa [calibrationBadMass_def] using
    ((tendsto_cdf_atBot (μ := gaussianReal 0 1)).comp hu₁).add
      ((tendsto_cdf_atBot (μ := gaussianReal 0 1)).comp hu₂)

/-- For $\varepsilon > 0$, $\Delta > 0$, and $\sigma > 0$, `calibrationBadMass ε Δ σ ∈ (0, 1)`. -/
theorem calibrationBadMass_mem_Ioo {ε Δ σ : ℝ} (hε : 0 < ε) (hΔ : 0 < Δ) (hσ : 0 < σ) :
    calibrationBadMass ε Δ σ ∈ Set.Ioo 0 1 := by
  refine ⟨?_, ?_⟩
  · rw [calibrationBadMass_apply]
    linarith [TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero (-(ε * σ / Δ) + Δ / (2 * σ)),
      TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero (-(ε * σ / Δ) - Δ / (2 * σ))]
  · have hhalf_pos : 0 < σ / 2 := half_pos hσ
    have hlt := strictAntiOn_calibrationBadMass hε hΔ hhalf_pos hσ (half_lt_self hσ)
    have hle : calibrationBadMass ε Δ (σ / 2) ≤ 1 := by
      by_contra hgt
      push Not at hgt
      have hev1 : ∀ᶠ x in 𝓝[>] (0 : ℝ), x < σ / 2 :=
        eventually_nhdsWithin_iff.mpr ((eventually_lt_nhds hhalf_pos).mono fun _ hx _ ↦ hx)
      have hev2 : ∀ᶠ x in 𝓝[>] (0 : ℝ),
          calibrationBadMass ε Δ x < (1 + calibrationBadMass ε Δ (σ / 2)) / 2 :=
        (tendsto_calibrationBadMass_nhdsGT_zero ε hΔ).eventually (gt_mem_nhds (by linarith))
      rcases (hev1.and (hev2.and self_mem_nhdsWithin)).exists with ⟨x, hx_lt, hx_ub, hx_pos⟩
      linarith [strictAntiOn_calibrationBadMass hε hΔ hx_pos hhalf_pos hx_lt]
    exact hlt.trans_le hle

/-- For $\varepsilon > 0$, $\Delta > 0$, and $\delta \in (0, 1)$, there exists a unique noise scale
$\sigma > 0$ solving `calibrationObjective ε Δ δ σ = 0`. -/
theorem existsUnique_pos_calibrationObjective_eq_zero {ε Δ δ : ℝ} (hε : 0 < ε) (hΔ : 0 < Δ)
    (hδ : δ ∈ Set.Ioo 0 1) :
    ∃! σ : ℝ, 0 < σ ∧ calibrationObjective ε Δ δ σ = 0 := by
  rcases hδ with ⟨hδ0, hδ1⟩
  have hev_lo := ((tendsto_calibrationBadMass_nhdsGT_zero ε hΔ).eventually
    (lt_mem_nhds hδ1)).and self_mem_nhdsWithin
  rcases hev_lo.exists with ⟨a, ha_gt, (ha_pos : 0 < a)⟩
  have hev_hi := ((tendsto_calibrationBadMass_atTop hε hΔ).eventually
    (gt_mem_nhds hδ0)).and (eventually_ge_atTop a)
  rcases hev_hi.exists with ⟨b, hb_lt, hab⟩
  have hcont_ab : ContinuousOn (calibrationBadMass ε Δ) (Set.Icc a b) :=
    (continuousOn_calibrationBadMass ε Δ).mono fun _ hx ↦ Set.mem_Ioi.mpr (ha_pos.trans_le hx.1)
  rcases intermediate_value_Icc' hab hcont_ab ⟨hb_lt.le, ha_gt.le⟩ with ⟨σ, hσ_ab, hσ_eq⟩
  have hσ_pos : 0 < σ := ha_pos.trans_le hσ_ab.1
  refine ⟨σ, ⟨hσ_pos, (calibrationObjective_eq_zero_iff ε Δ δ σ).mpr hσ_eq⟩, ?_⟩
  rintro σ' ⟨hσ'_pos, hσ'_zero⟩
  rw [calibrationObjective_eq_zero_iff] at hσ'_zero
  exact (strictAntiOn_calibrationBadMass hε hΔ).injOn hσ'_pos hσ_pos (hσ'_zero.trans hσ_eq.symm)

/-- At the boundary $\delta = 1$ with $\varepsilon > 0$ and $\Delta > 0$, `calibrationObjective`
is strictly positive for all $\sigma > 0$ while its infimum over $\sigma > 0$ is $0$. -/
theorem calibrationObjective_one_pos_and_iInf_eq_zero {ε Δ : ℝ} (hε : 0 < ε) (hΔ : 0 < Δ) :
    (∀ σ : ℝ, 0 < σ → 0 < calibrationObjective ε Δ 1 σ) ∧
      (⨅ σ : Set.Ioi (0 : ℝ), calibrationObjective ε Δ 1 σ) = 0 := by
  refine ⟨fun σ hσ ↦ ?_, ?_⟩
  · have hlt := (calibrationBadMass_mem_Ioo hε hΔ hσ).2
    rw [calibrationObjective_apply, abs_pos]
    linarith
  · have : Nonempty (Set.Ioi (0 : ℝ)) := ⟨⟨1, zero_lt_one⟩⟩
    refine le_antisymm ?_ (le_ciInf fun σ ↦ calibrationObjective_nonneg ε Δ 1 σ.1)
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    rw [zero_add]
    have hcont : Tendsto (calibrationObjective ε Δ 1) (𝓝[>] 0) (𝓝 0) := by
      simpa [calibrationObjective_def] using
        ((tendsto_calibrationBadMass_nhdsGT_zero ε hΔ).sub_const 1).abs
    rcases ((hcont.eventually (gt_mem_nhds hη)).and self_mem_nhdsWithin).exists with
      ⟨σ, hσ_lt, hσ_pos⟩
    have hbdd : BddBelow (Set.range fun z : Set.Ioi (0 : ℝ) ↦ calibrationObjective ε Δ 1 z.1) :=
      ⟨0, Set.forall_mem_range.mpr fun z ↦ calibrationObjective_nonneg ε Δ 1 z.1⟩
    exact (@ciInf_le ℝ (Set.Ioi (0 : ℝ)) _
      (fun z ↦ calibrationObjective ε Δ 1 z.1) hbdd ⟨σ, hσ_pos⟩).trans hσ_lt.le

/-! ## 2. Simulation Bayesian Posterior-to-Prior Ratio -/

/-- Adversary's candidate set $\mathcal{C} = P \setminus x^-$ of population members outside the
known auxiliary subset `xminus`. -/
def candidateSet {n : ℕ} (xminus : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ \ xminus

/-- Unapplied unfolding formula for `candidateSet`. -/
theorem candidateSet_def {n : ℕ} :
    candidateSet (n := n) = fun xminus ↦ Finset.univ \ xminus := by rfl

/-- Membership characterization for `candidateSet`. -/
@[simp, grind =] theorem mem_candidateSet_iff {n : ℕ} (xminus : Finset (Fin n)) (q : Fin n) :
    q ∈ candidateSet xminus ↔ q ∉ xminus := by
  simp [candidateSet]

/-- When $|x^-| = m - 1$ with $1 \le m \le n$, the candidate set has cardinality $n - m + 1$. -/
theorem card_candidateSet {n m : ℕ} {xminus : Finset (Fin n)} (hcard : xminus.card = m - 1)
    (hm : 1 ≤ m) (hmn : m ≤ n) :
    (candidateSet xminus).card = n - m + 1 := by
  rw [candidateSet, Finset.card_sdiff_of_subset (Finset.subset_univ xminus), Finset.card_univ,
    Fintype.card_fin, hcard]
  omega

/-- Every population of size $n \ge m$ admits at least one dataset of size $m$. -/
theorem nonempty_populationDataset {n m : ℕ} (hmn : m ≤ n) :
    Nonempty (PopulationDataset n m) := by
  have hle : m ≤ (Finset.univ : Finset (Fin n)).card := by simpa using hmn
  rcases Finset.exists_subset_card_eq hle with ⟨s, _, hs⟩
  exact ⟨⟨s, hs⟩⟩

private noncomputable def toFinsetOf {α : Type*} [Fintype α] (S : Set α) : Finset α :=
  @Finset.filter α (fun a ↦ a ∈ S) (fun a ↦ Classical.propDecidable (a ∈ S)) Finset.univ

@[simp] private theorem mem_toFinsetOf {α : Type*} [Fintype α] (S : Set α) (x : α) :
    x ∈ toFinsetOf S ↔ x ∈ S := by
  rw [toFinsetOf, @Finset.mem_filter]; simp

@[simp] private theorem toFinsetOf_univ {α : Type*} [Fintype α] :
    toFinsetOf (Set.univ : Set α) = Finset.univ := by
  ext x; simp

private theorem count_apply_toFinsetOf {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (S : Set α) :
    Measure.count S = ((toFinsetOf S).card : ℝ≥0∞) := by
  rw [Measure.count_apply_finite S S.toFinite]
  congr 2
  ext x
  simp

/-- Uniform probability prior on `PopulationDataset n m` corresponding to sampling a dataset
$x \subseteq P$ of size $m$ uniformly without replacement. -/
noncomputable def uniformDatasetPrior (n m : ℕ) : Measure (PopulationDataset n m) :=
  (Fintype.card (PopulationDataset n m) : ℝ≥0∞)⁻¹ • Measure.count

/-- Unfolding formula for `uniformDatasetPrior`. -/
theorem uniformDatasetPrior_def (n m : ℕ) :
    uniformDatasetPrior n m =
      (Fintype.card (PopulationDataset n m) : ℝ≥0∞)⁻¹ • Measure.count := by rfl

/-- `uniformDatasetPrior n m` is always a finite measure. -/
instance instIsFiniteMeasureUniformDatasetPrior (n m : ℕ) :
    IsFiniteMeasure (uniformDatasetPrior n m) where
  measure_univ_lt_top := by
    rw [uniformDatasetPrior_def, smul_apply, smul_eq_mul, count_apply_toFinsetOf, toFinsetOf_univ,
      Finset.card_univ]
    by_cases h0 : Fintype.card (PopulationDataset n m) = 0
    · simp [h0]
    · rw [ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr h0) (ENNReal.natCast_ne_top _)]
      exact ENNReal.one_lt_top

/-- When `PopulationDataset n m` is nonempty, `uniformDatasetPrior n m` is a probability
measure. -/
instance instIsProbabilityMeasureUniformDatasetPrior (n m : ℕ)
    [Nonempty (PopulationDataset n m)] :
    IsProbabilityMeasure (uniformDatasetPrior n m) where
  measure_univ := by
    rw [uniformDatasetPrior_def, smul_apply, smul_eq_mul, count_apply_toFinsetOf, toFinsetOf_univ,
      Finset.card_univ]
    exact ENNReal.inv_mul_cancel
      (Nat.cast_ne_zero.mpr (@Fintype.card_ne_zero (PopulationDataset n m) _ _))
      (ENNReal.natCast_ne_top _)

private theorem uniformDatasetPrior_real_eq_card {n m : ℕ} (S : Set (PopulationDataset n m)) :
    (uniformDatasetPrior n m).real S =
      ((toFinsetOf S).card : ℝ) / (Fintype.card (PopulationDataset n m) : ℝ) := by
  rw [Measure.real, uniformDatasetPrior_def, smul_apply, smul_eq_mul, count_apply_toFinsetOf,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    inv_mul_eq_div]

/-- Dataset $x^- \cup \{q\} \in 2^P|_m$ formed by adjoining candidate $q \in \mathcal{C}$ to
auxiliary set `xminus` of size $m - 1$. -/
def candidateDataset {n m : ℕ} {xminus : Finset (Fin n)} (hcard : xminus.card = m - 1)
    (hm : 1 ≤ m) {q : Fin n} (hq : q ∈ candidateSet xminus) : PopulationDataset n m :=
  ⟨insert q xminus, by
    rw [Finset.card_insert_of_notMem ((mem_candidateSet_iff xminus q).mp hq), hcard]
    omega⟩

/-- Underlying finset of `candidateDataset`. -/
@[simp] theorem coe_candidateDataset {n m : ℕ} {xminus : Finset (Fin n)}
    (hcard : xminus.card = m - 1) (hm : 1 ≤ m) {q : Fin n} (hq : q ∈ candidateSet xminus) :
    (candidateDataset hcard hm hq).1 = insert q xminus := by rfl

private theorem candidateDataset_injective {n m : ℕ} {xminus : Finset (Fin n)}
    (hcard : xminus.card = m - 1) (hm : 1 ≤ m) {q₁ q₂ : Fin n}
    (hq₁ : q₁ ∈ candidateSet xminus) (hq₂ : q₂ ∈ candidateSet xminus)
    (heq : candidateDataset hcard hm hq₁ = candidateDataset hcard hm hq₂) :
    q₁ = q₂ := by
  have hset : insert q₁ xminus = insert q₂ xminus := by
    simpa only [coe_candidateDataset] using congrArg Subtype.val heq
  have hmem : q₁ ∈ insert q₂ xminus := hset ▸ Finset.mem_insert_self q₁ xminus
  exact (Finset.mem_insert.mp hmem).resolve_right ((mem_candidateSet_iff xminus q₁).mp hq₁)

private theorem exists_candidate_of_subset {n m : ℕ} {xminus : Finset (Fin n)}
    (hcard : xminus.card = m - 1) (hm : 1 ≤ m) {x : PopulationDataset n m}
    (hx : xminus ⊆ x.1) :
    ∃ q : Fin n, ∃ hq : q ∈ candidateSet xminus, x = candidateDataset hcard hm hq := by
  have hdiff_card : (x.1 \ xminus).card = 1 := by
    rw [Finset.card_sdiff_of_subset hx, x.2, hcard]; omega
  rcases Finset.card_eq_one.mp hdiff_card with ⟨q, hq_eq⟩
  have hq_mem : q ∈ x.1 ∧ q ∉ xminus :=
    Finset.mem_sdiff.mp (hq_eq ▸ Finset.mem_singleton_self q)
  refine ⟨q, (mem_candidateSet_iff xminus q).mpr hq_mem.2, Subtype.ext ?_⟩
  ext z
  simp only [coe_candidateDataset, Finset.mem_insert]
  refine ⟨fun hzx ↦ ?_, fun h ↦ h.elim (fun hzq ↦ hzq ▸ hq_mem.1) fun hzm ↦ hx hzm⟩
  by_cases hzm : z ∈ xminus
  · exact Or.inr hzm
  · exact Or.inl (by simpa [hq_eq] using (Finset.mem_sdiff.mpr ⟨hzx, hzm⟩ : z ∈ x.1 \ xminus))

private theorem sum_aux_eq_sum_candidateSet {n m : ℕ} {xminus : Finset (Fin n)}
    (hcard : xminus.card = m - 1) (hm : 1 ≤ m) (g : PopulationDataset n m → ℝ) :
    ∑ x ∈ toFinsetOf (auxEvent id xminus : Set (PopulationDataset n m)), g x =
      ∑ q ∈ (candidateSet xminus).attach, g (candidateDataset hcard hm q.2) := by
  symm
  refine Finset.sum_bij (fun q _ ↦ candidateDataset hcard hm q.2) ?_ ?_ ?_ fun _ _ ↦ rfl
  · intro q _; simp [Finset.subset_insert]
  · intro q₁ _ q₂ _ heq; exact Subtype.ext (candidateDataset_injective hcard hm q₁.2 q₂.2 heq)
  · intro x hx
    rw [mem_toFinsetOf, mem_auxEvent, id_eq] at hx
    rcases exists_candidate_of_subset hcard hm hx with ⟨q, hq, rfl⟩
    exact ⟨⟨q, hq⟩, Finset.mem_attach _ _, rfl⟩

private theorem toFinsetOf_inclusion_inter_aux {n m : ℕ} {xminus : Finset (Fin n)}
    (hcard : xminus.card = m - 1) (hm : 1 ≤ m) {i : Fin n} (hi : i ∈ candidateSet xminus) :
    toFinsetOf (inclusionEvent id i ∩ auxEvent id xminus : Set (PopulationDataset n m)) =
      {candidateDataset hcard hm hi} := by
  ext x
  simp only [mem_toFinsetOf, Set.mem_inter_iff, mem_inclusionEvent, mem_auxEvent, id_eq,
    Finset.mem_singleton]
  refine ⟨fun ⟨hix, hsub⟩ ↦ ?_, fun h ↦ h ▸ ⟨Finset.mem_insert_self i xminus,
    Finset.subset_insert i xminus⟩⟩
  rcases exists_candidate_of_subset hcard hm hsub with ⟨q, hq, rfl⟩
  rcases Finset.mem_insert.mp hix with rfl | him
  · rfl
  · exact absurd him ((mem_candidateSet_iff xminus i).mp hi)

/-- Under `uniformDatasetPrior n m` with $1 \le m \le n$ and $|x^-| = m - 1$, the prior
conditional inclusion probability of every candidate $i \in \mathcal{C}$ is uniform:
$\mathbb{P}(I_i \mid \mathcal{A}) = 1 / |\mathcal{C}|$. -/
theorem priorInclusionProb_uniformDatasetPrior {n m : ℕ} {xminus : Finset (Fin n)}
    (hcard : xminus.card = m - 1) (hm : 1 ≤ m) (hmn : m ≤ n) {i : Fin n}
    (hi : i ∈ candidateSet xminus) :
    priorInclusionProb (uniformDatasetPrior n m) id i xminus =
      1 / ((candidateSet xminus).card : ℝ) := by
  have : Nonempty (PopulationDataset n m) := nonempty_populationDataset hmn
  have hF_ne : (Fintype.card (PopulationDataset n m) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (@Fintype.card_ne_zero (PopulationDataset n m) _ _)
  have hC_ne : ((candidateSet xminus).card : ℝ) ≠ 0 := by
    rw [card_candidateSet hcard hm hmn]
    exact Nat.cast_ne_zero.mpr (by omega)
  have h_den : (toFinsetOf (auxEvent id xminus : Set (PopulationDataset n m))).card =
      (candidateSet xminus).card := by
    have hsum := sum_aux_eq_sum_candidateSet hcard hm (fun _ ↦ (1 : ℝ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_attach] at hsum
    exact_mod_cast hsum
  rw [priorInclusionProb_def, uniformDatasetPrior_real_eq_card, uniformDatasetPrior_real_eq_card,
    toFinsetOf_inclusion_inter_aux hcard hm hi, Finset.card_singleton, h_den, Nat.cast_one]
  field_simp [hF_ne, hC_ne]

/-- Explicit population-size form $\mathbb{P}(I_i \mid \mathcal{A}) = 1 / (n - m + 1)$ of the
uniform candidate prior. -/
theorem priorInclusionProb_uniformDatasetPrior_eq {n m : ℕ} {xminus : Finset (Fin n)}
    (hcard : xminus.card = m - 1) (hm : 1 ≤ m) (hmn : m ≤ n) {i : Fin n}
    (hi : i ∈ candidateSet xminus) :
    priorInclusionProb (uniformDatasetPrior n m) id i xminus = 1 / ((n - m + 1 : ℕ) : ℝ) := by
  rw [priorInclusionProb_uniformDatasetPrior hcard hm hmn hi, card_candidateSet hcard hm hmn]

/-- Ordered attribute vector $(\phi_{x_1}, \dots, \phi_{x_{m-1}}, \phi_q) \in \mathbb{R}^m$
associated with ordered auxiliary individuals `x_aux` and candidate `q`. -/
def orderedAttributeVec {n m : ℕ} (φ : Fin n → ℝ) (x_aux : Fin (m - 1) → Fin n) (q : Fin n) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun idx : Fin m ↦
    if h : idx.1 < m - 1 then φ (x_aux ⟨idx.1, h⟩) else φ q

/-- Coordinate evaluation of `orderedAttributeVec`. -/
@[simp] theorem orderedAttributeVec_apply {n m : ℕ} (φ : Fin n → ℝ)
    (x_aux : Fin (m - 1) → Fin n) (q : Fin n) (idx : Fin m) :
    orderedAttributeVec φ x_aux q idx =
      if h : idx.1 < m - 1 then φ (x_aux ⟨idx.1, h⟩) else φ q := by rfl

/-- Ordered attribute query $f : 2^P|_m \to \mathbb{R}^m$ mapping any dataset $x$ extending
`xminus` by a single candidate $q \notin x^-$ to `orderedAttributeVec φ x_aux q`. -/
def orderedAttributeQuery {n m : ℕ} (φ : Fin n → ℝ) (xminus : Finset (Fin n))
    (x_aux : Fin (m - 1) → Fin n) (x : PopulationDataset n m) :
    EuclideanSpace ℝ (Fin m) :=
  if h : (x.1 \ xminus).Nonempty then
    orderedAttributeVec φ x_aux ((x.1 \ xminus).min' h)
  else 0

/-- Unfolding formula for `orderedAttributeQuery`. -/
theorem orderedAttributeQuery_def {n m : ℕ} (φ : Fin n → ℝ) (xminus : Finset (Fin n))
    (x_aux : Fin (m - 1) → Fin n) :
    orderedAttributeQuery φ xminus x_aux = fun x ↦
      if h : (x.1 \ xminus).Nonempty then
        orderedAttributeVec φ x_aux ((x.1 \ xminus).min' h)
      else 0 := by rfl

/-- On `candidateDataset hcard hm hq`, `orderedAttributeQuery` evaluates to
`orderedAttributeVec φ x_aux q`. -/
@[simp] theorem orderedAttributeQuery_candidateDataset {n m : ℕ} (φ : Fin n → ℝ)
    {xminus : Finset (Fin n)} (x_aux : Fin (m - 1) → Fin n) (hcard : xminus.card = m - 1)
    (hm : 1 ≤ m) {q : Fin n} (hq : q ∈ candidateSet xminus) :
    orderedAttributeQuery φ xminus x_aux (candidateDataset hcard hm hq) =
      orderedAttributeVec φ x_aux q := by
  have hsdiff : ((candidateDataset hcard hm hq).1 \ xminus) = {q} := by
    ext z
    simp only [coe_candidateDataset, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨h1, h2⟩ ↦ h1.resolve_right h2, ?_⟩
    rintro rfl
    exact ⟨Or.inl rfl, (mem_candidateSet_iff xminus z).mp hq⟩
  rw [orderedAttributeQuery_def]
  dsimp only
  split_ifs with hne
  · congr 1
    exact le_antisymm (Finset.min'_le _ q (hsdiff ▸ Finset.mem_singleton_self q))
      (Finset.le_min' _ hne q fun z hz ↦ (Finset.mem_singleton.mp (hsdiff ▸ hz)).symm.le)
  · exact absurd (hsdiff ▸ Finset.singleton_nonempty q) hne

/-- Unnormalized Gaussian likelihood weight
$\gamma(q) = \exp\left(-\frac{1}{2\sigma^2}\left((t_m - \phi_q)^2 +
\sum_{\ell=1}^{m-1} (t_\ell - \phi_{x_\ell})^2\right)\right)$ for candidate $q \in P$. -/
noncomputable def simLikelihoodWeight {n m : ℕ} (φ : Fin n → ℝ) (σ : ℝ)
    (x_aux : Fin (m - 1) → Fin n) (hm : 1 ≤ m) (t : EuclideanSpace ℝ (Fin m)) (q : Fin n) : ℝ :=
  Real.exp (-((t ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ - φ q) ^ 2 +
    ∑ ℓ : Fin (m - 1), (t ⟨ℓ.1, by omega⟩ - φ (x_aux ℓ)) ^ 2) / (2 * σ ^ 2))

/-- Unapplied unfolding formula for `simLikelihoodWeight`. -/
theorem simLikelihoodWeight_def {n m : ℕ} (φ : Fin n → ℝ) (σ : ℝ)
    (x_aux : Fin (m - 1) → Fin n) (hm : 1 ≤ m) (t : EuclideanSpace ℝ (Fin m)) :
    simLikelihoodWeight φ σ x_aux hm t = fun q ↦
      Real.exp (-((t ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ - φ q) ^ 2 +
        ∑ ℓ : Fin (m - 1), (t ⟨ℓ.1, by omega⟩ - φ (x_aux ℓ)) ^ 2) / (2 * σ ^ 2)) := by rfl

/-- Pointwise evaluation of `simLikelihoodWeight`. -/
@[simp, grind =] theorem simLikelihoodWeight_apply {n m : ℕ} (φ : Fin n → ℝ) (σ : ℝ)
    (x_aux : Fin (m - 1) → Fin n) (hm : 1 ≤ m) (t : EuclideanSpace ℝ (Fin m)) (q : Fin n) :
    simLikelihoodWeight φ σ x_aux hm t q =
      Real.exp (-((t ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ - φ q) ^ 2 +
        ∑ ℓ : Fin (m - 1), (t ⟨ℓ.1, by omega⟩ - φ (x_aux ℓ)) ^ 2) / (2 * σ ^ 2)) := by rfl

/-- Strict positivity $\gamma(q) > 0$ of every candidate likelihood weight. -/
theorem simLikelihoodWeight_pos {n m : ℕ} (φ : Fin n → ℝ) (σ : ℝ)
    (x_aux : Fin (m - 1) → Fin n) (hm : 1 ≤ m) (t : EuclideanSpace ℝ (Fin m)) (q : Fin n) :
    0 < simLikelihoodWeight φ σ x_aux hm t q :=
  Real.exp_pos _

private theorem norm_sq_sub_orderedAttributeVec {n m : ℕ} (φ : Fin n → ℝ)
    (x_aux : Fin (m - 1) → Fin n) (hm : 1 ≤ m) (t : EuclideanSpace ℝ (Fin m)) (q : Fin n) :
    ‖t - orderedAttributeVec φ x_aux q‖ ^ 2 =
      (t ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ - φ q) ^ 2 +
        ∑ ℓ : Fin (m - 1), (t ⟨ℓ.1, by omega⟩ - φ (x_aux ℓ)) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  let idxLast : Fin m := ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ idxLast)]
  congr 1
  · simp [idxLast, Real.norm_eq_abs, sq_abs]
  · symm
    refine Finset.sum_bij (fun (ℓ : Fin (m - 1)) _ ↦ (⟨ℓ.1, by omega⟩ : Fin m))
      (fun ℓ _ ↦ Finset.mem_erase.mpr ⟨fun h ↦ by have := Fin.mk.inj h; omega, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h)) ?_ fun ℓ _ ↦ by simp [ℓ.2, Real.norm_eq_abs, sq_abs]
    intro idx hidx
    have hne : idx.1 ≠ m - 1 := fun h ↦ (Finset.mem_erase.mp hidx).1 (Fin.ext h)
    exact ⟨⟨idx.1, by omega⟩, Finset.mem_univ _, rfl⟩

/-- For $\sigma > 0$, the Radon–Nikodym mechanism density of `gaussianMechanism f σ` against
Lebesgue `volume` agrees `volume`-almost everywhere with `isotropicGaussianPDFReal (f x) σ`. -/
theorem ae_mechDensity_gaussianMechanism {X : Type*} [Finite X] {q : ℕ}
    (f : X → EuclideanSpace ℝ (Fin q)) {σ : ℝ} (hσ : 0 < σ) :
    ∀ᵐ t ∂(volume : Measure (EuclideanSpace ℝ (Fin q))),
      ∀ x : X, mechDensity (gaussianMechanism f σ) volume x t =
        InformationTheory.isotropicGaussianPDFReal (f x) σ t := by
  rw [Filter.eventually_all]
  intro x
  have hlaw : (gaussianMechanism f σ).law x = volume.withDensity
      (fun t ↦ ENNReal.ofReal (InformationTheory.isotropicGaussianPDFReal (f x) σ t)) := by
    rw [law_gaussianMechanism, ← InformationTheory.isotropicGaussian_def,
      InformationTheory.isotropicGaussian_eq_withDensity hσ (f x)]
  filter_upwards [Measure.rnDeriv_withDensity (ν := (volume : Measure (EuclideanSpace ℝ (Fin q))))
    (InformationTheory.measurable_isotropicGaussianPDFReal (f x) σ).ennreal_ofReal] with t ht
  rw [mechDensity_def, hlaw, ht,
    ENNReal.toReal_ofReal (InformationTheory.isotropicGaussianPDFReal_nonneg (f x) σ t)]

private theorem intensityMeasure_uniformDatasetPrior_aux {n m : ℕ} {T : Type*}
    [MeasurableSpace T] {xminus : Finset (Fin n)} (hcard : xminus.card = m - 1) (hm : 1 ≤ m)
    (M : DataReleaseMechanism (PopulationDataset n m) T) (ν : Measure T) (t : T) :
    intensityMeasure (uniformDatasetPrior n m) id M ν t (auxEvent id xminus) =
      (Fintype.card (PopulationDataset n m) : ℝ)⁻¹ *
        ∑ q ∈ (candidateSet xminus).attach, mechDensity M ν (candidateDataset hcard hm q.2) t ∧
    ∀ (i : Fin n) (hi : i ∈ candidateSet xminus),
      intensityMeasure (uniformDatasetPrior n m) id M ν t
          (inclusionEvent id i ∩ auxEvent id xminus) =
        (Fintype.card (PopulationDataset n m) : ℝ)⁻¹ *
          mechDensity M ν (candidateDataset hcard hm hi) t := by
  have hgen : ∀ E : Set (PopulationDataset n m),
      intensityMeasure (uniformDatasetPrior n m) id M ν t E =
        ∑ x ∈ toFinsetOf E,
          (Fintype.card (PopulationDataset n m) : ℝ)⁻¹ * mechDensity M ν x t := fun E ↦ by
    have hsingle : ∀ x : PopulationDataset n m,
        (uniformDatasetPrior n m).real (E ∩ id ⁻¹' {x}) =
          if x ∈ toFinsetOf E then (Fintype.card (PopulationDataset n m) : ℝ)⁻¹ else 0 := fun x ↦ by
      rw [uniformDatasetPrior_real_eq_card]
      split_ifs with hx
      · have hf : toFinsetOf (E ∩ id ⁻¹' {x}) = {x} := by
          ext z; simp only [mem_toFinsetOf, Set.mem_inter_iff, Set.mem_preimage, id_eq,
            Set.mem_singleton_iff, Finset.mem_singleton]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ (mem_toFinsetOf E x).mp hx, h⟩⟩
        rw [hf, Finset.card_singleton, Nat.cast_one, one_div]
      · have hf : toFinsetOf (E ∩ id ⁻¹' {x}) = ∅ := by
          ext z; simp only [mem_toFinsetOf, Set.mem_inter_iff, Set.mem_preimage, id_eq,
            Set.mem_singleton_iff, Finset.notMem_empty, iff_false]
          rintro ⟨hzE, rfl⟩; exact hx ((mem_toFinsetOf E z).mpr hzE)
        rw [hf, Finset.card_empty, Nat.cast_zero, zero_div]
    rw [intensityMeasure_eq_sum (uniformDatasetPrior n m) measurable_id M ν t]
    simp_rw [hsingle, mul_ite, mul_zero, mul_comm]
    rw [← Finset.sum_filter, Finset.filter_univ_mem]
  refine ⟨?_, fun i hi ↦ ?_⟩
  · rw [hgen, ← Finset.mul_sum, sum_aux_eq_sum_candidateSet hcard hm]
  · rw [hgen, toFinsetOf_inclusion_inter_aux hcard hm hi, Finset.sum_singleton]

/-- Conditional density proportionality: for `volume`-almost every output $t \in \mathbb{R}^m$,
the conditional density $P_{M \mid X}(t \mid I_i \cap \mathcal{A})$ equals
$(2\pi\sigma^2)^{-m/2} \gamma(i)$. -/
theorem ae_condMechDensity_gaussianMechanism_eq {n m : ℕ} (φ : Fin n → ℝ)
    {xminus : Finset (Fin n)} (x_aux : Fin (m - 1) → Fin n) (hcard : xminus.card = m - 1)
    (hm : 1 ≤ m) (hmn : m ≤ n) {σ : ℝ} (hσ : 0 < σ) :
    ∀ᵐ t ∂(volume : Measure (EuclideanSpace ℝ (Fin m))),
      ∀ i ∈ candidateSet xminus,
        condMechDensity (uniformDatasetPrior n m) id
            (gaussianMechanism (orderedAttributeQuery φ xminus x_aux) σ) volume t
            (inclusionEvent id i ∩ auxEvent id xminus) =
          (2 * Real.pi * σ ^ 2) ^ (-(m : ℝ) / 2) * simLikelihoodWeight φ σ x_aux hm t i := by
  have : Nonempty (PopulationDataset n m) := nonempty_populationDataset hmn
  have hF_ne : (Fintype.card (PopulationDataset n m) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (@Fintype.card_ne_zero (PopulationDataset n m) _ _)
  filter_upwards [ae_mechDensity_gaussianMechanism (orderedAttributeQuery φ xminus x_aux) hσ]
    with t ht i hi
  have hint := (intensityMeasure_uniformDatasetPrior_aux hcard hm
    (gaussianMechanism (orderedAttributeQuery φ xminus x_aux) σ) volume t).2 i hi
  have hprob : (uniformDatasetPrior n m).real (inclusionEvent id i ∩ auxEvent id xminus) =
      1 / (Fintype.card (PopulationDataset n m) : ℝ) := by
    rw [uniformDatasetPrior_real_eq_card, toFinsetOf_inclusion_inter_aux hcard hm hi,
      Finset.card_singleton, Nat.cast_one]
  rw [condMechDensity_def, hint, hprob, ht (candidateDataset hcard hm hi),
    orderedAttributeQuery_candidateDataset φ x_aux hcard hm hi,
    InformationTheory.isotropicGaussianPDFReal_apply, Fintype.card_fin,
    norm_sq_sub_orderedAttributeVec φ x_aux hm t i, ← simLikelihoodWeight_apply φ σ x_aux hm t i]
  field_simp [hF_ne]

/-- Normalized Bayes posterior and posterior-to-prior ratio formulas under the Gaussian mechanism
and uniform dataset prior. -/
theorem ae_posterior_and_ratio_gaussianMechanism {n m : ℕ} (φ : Fin n → ℝ)
    {xminus : Finset (Fin n)} (x_aux : Fin (m - 1) → Fin n) (hcard : xminus.card = m - 1)
    (hm : 1 ≤ m) (hmn : m ≤ n) {σ : ℝ} (hσ : 0 < σ) :
    ∀ᵐ t ∂(volume : Measure (EuclideanSpace ℝ (Fin m))),
      ∀ i ∈ candidateSet xminus,
        posteriorMeasure (uniformDatasetPrior n m) id
            (gaussianMechanism (orderedAttributeQuery φ xminus x_aux) σ) volume
            (inclusionEvent id i) t (auxEvent id xminus) =
          simLikelihoodWeight φ σ x_aux hm t i /
            ∑ q ∈ candidateSet xminus, simLikelihoodWeight φ σ x_aux hm t q ∧
        posteriorToPriorRatio (uniformDatasetPrior n m) id
            (gaussianMechanism (orderedAttributeQuery φ xminus x_aux) σ) volume i xminus t =
          (simLikelihoodWeight φ σ x_aux hm t i /
            ∑ q ∈ candidateSet xminus, simLikelihoodWeight φ σ x_aux hm t q) *
              ((candidateSet xminus).card : ℝ) := by
  have : Nonempty (PopulationDataset n m) := nonempty_populationDataset hmn
  have hF_ne : (Fintype.card (PopulationDataset n m) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (@Fintype.card_ne_zero (PopulationDataset n m) _ _)
  have hC_pos : 0 < (candidateSet xminus).card := by rw [card_candidateSet hcard hm hmn]; omega
  have hC_ne : ((candidateSet xminus).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hC_pos.ne'
  have hc_ne : (2 * Real.pi * σ ^ 2) ^ (-(m : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos (by positivity) _).ne'
  filter_upwards [ae_mechDensity_gaussianMechanism (orderedAttributeQuery φ xminus x_aux) hσ]
    with t ht i hi
  have hint := intensityMeasure_uniformDatasetPrior_aux hcard hm
    (gaussianMechanism (orderedAttributeQuery φ xminus x_aux) σ) volume t
  have h_eval : ∀ (q : Fin n) (hq : q ∈ candidateSet xminus),
      mechDensity (gaussianMechanism (orderedAttributeQuery φ xminus x_aux) σ) volume
          (candidateDataset hcard hm hq) t =
        (2 * Real.pi * σ ^ 2) ^ (-(m : ℝ) / 2) * simLikelihoodWeight φ σ x_aux hm t q :=
    fun q hq ↦ by
      rw [ht (candidateDataset hcard hm hq),
        orderedAttributeQuery_candidateDataset φ x_aux hcard hm hq,
        InformationTheory.isotropicGaussianPDFReal_apply, Fintype.card_fin,
        norm_sq_sub_orderedAttributeVec φ x_aux hm t q,
        ← simLikelihoodWeight_apply φ σ x_aux hm t q]
  have hsum_eq :
      ∑ q ∈ (candidateSet xminus).attach,
          mechDensity (gaussianMechanism (orderedAttributeQuery φ xminus x_aux) σ) volume
            (candidateDataset hcard hm q.2) t =
        (2 * Real.pi * σ ^ 2) ^ (-(m : ℝ) / 2) *
          ∑ q ∈ candidateSet xminus, simLikelihoodWeight φ σ x_aux hm t q := by
    rw [Finset.sum_congr rfl fun q _ ↦ h_eval q.1 q.2, Finset.sum_attach (candidateSet xminus)
      fun q ↦ (2 * Real.pi * σ ^ 2) ^ (-(m : ℝ) / 2) * simLikelihoodWeight φ σ x_aux hm t q,
      Finset.mul_sum]
  have hsum_pos : 0 < ∑ q ∈ candidateSet xminus, simLikelihoodWeight φ σ x_aux hm t q :=
    Finset.sum_pos (fun q _ ↦ simLikelihoodWeight_pos φ σ x_aux hm t q) (Finset.card_pos.mp hC_pos)
  have hpost :
      posteriorMeasure (uniformDatasetPrior n m) id
          (gaussianMechanism (orderedAttributeQuery φ xminus x_aux) σ) volume
          (inclusionEvent id i) t (auxEvent id xminus) =
        simLikelihoodWeight φ σ x_aux hm t i /
          ∑ q ∈ candidateSet xminus, simLikelihoodWeight φ σ x_aux hm t q := by
    rw [posteriorMeasure_def, hint.2 i hi, hint.1, h_eval i hi, hsum_eq]
    field_simp [hF_ne, hc_ne, hsum_pos.ne']
  refine ⟨hpost, ?_⟩
  rw [posteriorToPriorRatio_def, hpost, priorInclusionProb_uniformDatasetPrior hcard hm hmn hi]
  field_simp [hC_ne]

/-- Degenerate full-population case $m = n$: the candidate set is $\{i\}$, the prior inclusion
probability is $1$, and for `volume`-almost every output $t$ of any Gaussian mechanism with
$\sigma > 0$, both the posterior probability and the posterior-to-prior ratio equal $1$. -/
theorem ae_degenerate_full_population_ratio_eq_one {n : ℕ} (hn : 1 ≤ n)
    {xminus : Finset (Fin n)} (hcard : xminus.card = n - 1) {i : Fin n}
    (hi : i ∈ candidateSet xminus) (f : PopulationDataset n n → EuclideanSpace ℝ (Fin n))
    {σ : ℝ} (hσ : 0 < σ) :
    candidateSet xminus = {i} ∧
      priorInclusionProb (uniformDatasetPrior n n) id i xminus = 1 ∧
      ∀ᵐ t ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
        posteriorMeasure (uniformDatasetPrior n n) id (gaussianMechanism f σ) volume
            (inclusionEvent id i) t (auxEvent id xminus) = 1 ∧
          posteriorToPriorRatio (uniformDatasetPrior n n) id (gaussianMechanism f σ) volume
            i xminus t = 1 := by
  have hc_card : (candidateSet xminus).card = 1 := by simpa using card_candidateSet hcard hn le_rfl
  have hc_eq : candidateSet xminus = {i} := by
    rcases Finset.card_eq_one.mp hc_card with ⟨q, hq⟩
    exact (Finset.mem_singleton.mp (hq ▸ hi)) ▸ hq
  have hprior : priorInclusionProb (uniformDatasetPrior n n) id i xminus = 1 := by
    rw [priorInclusionProb_uniformDatasetPrior hcard hn le_rfl hi, hc_card, Nat.cast_one, div_one]
  refine ⟨hc_eq, hprior, ?_⟩
  have : Nonempty (PopulationDataset n n) := nonempty_populationDataset le_rfl
  have hF_ne : (Fintype.card (PopulationDataset n n) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (@Fintype.card_ne_zero (PopulationDataset n n) _ _)
  filter_upwards [ae_mechDensity_gaussianMechanism f hσ] with t ht
  have hint := intensityMeasure_uniformDatasetPrior_aux hcard hn (gaussianMechanism f σ) volume t
  have hatt : (candidateSet xminus).attach = {⟨i, hi⟩} := by
    ext z
    simp only [Finset.mem_attach, Finset.mem_singleton, true_iff]
    exact Subtype.ext (Finset.mem_singleton.mp (hc_eq ▸ z.2))
  have hp_pos : 0 < mechDensity (gaussianMechanism f σ) volume (candidateDataset hcard hn hi) t :=
    ht _ ▸ InformationTheory.isotropicGaussianPDFReal_pos hσ _ t
  have hpost :
      posteriorMeasure (uniformDatasetPrior n n) id (gaussianMechanism f σ) volume
          (inclusionEvent id i) t (auxEvent id xminus) = 1 := by
    rw [posteriorMeasure_def, hint.2 i hi, hint.1, hatt, Finset.sum_singleton]
    exact div_self (mul_ne_zero (inv_ne_zero hF_ne) hp_pos.ne')
  exact ⟨hpost, by rw [posteriorToPriorRatio_def, hpost, hprior, div_one]⟩

/-- Asymptotic behavior of the posterior-to-prior ratio bounds as $\varepsilon \to \infty$: for
$p \in (0, 1)$, the lower bound decreases strictly to $0$ and the upper bound increases strictly
to $1 / p$. -/
theorem tendsto_pdpRatioBounds_atTop {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    StrictAnti (fun ε : ℝ ↦ 1 / (p + (1 - p) * Real.exp ε)) ∧
      StrictMono (fun ε : ℝ ↦ 1 / (p + (1 - p) * Real.exp (-ε))) ∧
      Tendsto (fun ε : ℝ ↦ 1 / (p + (1 - p) * Real.exp ε)) atTop (𝓝 0) ∧
      Tendsto (fun ε : ℝ ↦ 1 / (p + (1 - p) * Real.exp (-ε))) atTop (𝓝 (1 / p)) := by
  rcases hp with ⟨hp0, hp1⟩
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  refine ⟨fun ε₁ ε₂ hlt ↦ one_div_lt_one_div_of_lt (by positivity) (by gcongr),
    fun ε₁ ε₂ hlt ↦ ?_, ?_, ?_⟩
  · have hexp : Real.exp (-ε₂) < Real.exp (-ε₁) := Real.exp_lt_exp.mpr (neg_lt_neg hlt)
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith [mul_lt_mul_of_pos_left hexp h1p])
  · have hden : Tendsto (fun ε : ℝ ↦ p + (1 - p) * Real.exp ε) atTop atTop :=
      tendsto_const_nhds.add_atTop (Filter.Tendsto.const_mul_atTop h1p Real.tendsto_exp_atTop)
    exact (tendsto_inv_atTop_zero.comp hden).congr fun _ ↦ (one_div _).symm
  · have hexp0 : Tendsto (fun ε : ℝ ↦ Real.exp (-ε)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    have hden : Tendsto (fun ε : ℝ ↦ p + (1 - p) * Real.exp (-ε)) atTop (𝓝 p) := by
      simpa using (tendsto_const_nhds.mul hexp0).const_add p
    exact tendsto_const_nhds.div hden hp0.ne'

/-! ## 3. Theoretical Properties of the Two-Stage Monte Carlo Estimators -/

/-- Unconditional failure probability $\rho = \mathbb{E}[\rho_0(Z_0)]$. -/
noncomputable def mcTrueFailureProb {Ω α : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : ℕ → Ω → α) (ρ₀ : α → ℝ) : ℝ :=
  ∫ ω, ρ₀ (Z 0 ω) ∂P

/-- Unapplied unfolding formula for `mcTrueFailureProb`. -/
theorem mcTrueFailureProb_def {Ω α : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : ℕ → Ω → α) :
    mcTrueFailureProb P Z = fun ρ₀ ↦ ∫ ω, ρ₀ (Z 0 ω) ∂P := by rfl

/-- Pointwise evaluation of `mcTrueFailureProb`. -/
@[simp, grind =] theorem mcTrueFailureProb_apply {Ω α : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : ℕ → Ω → α) (ρ₀ : α → ℝ) :
    mcTrueFailureProb P Z ρ₀ = ∫ ω, ρ₀ (Z 0 ω) ∂P := by rfl

/-- Realization-specific inner-loop Monte Carlo estimator
$\overline{F}_j = \frac{1}{N_2} \sum_{k=0}^{N_2 - 1} F_{j, k}$. -/
noncomputable def mcInnerEstimator {Ω : Type*} (F : ℕ → ℕ → Ω → ℝ) (N₂ j : ℕ) (ω : Ω) : ℝ :=
  (N₂ : ℝ)⁻¹ * ∑ k ∈ Finset.range N₂, F j k ω

/-- Unapplied unfolding formula for `mcInnerEstimator`. -/
theorem mcInnerEstimator_def {Ω : Type*} (F : ℕ → ℕ → Ω → ℝ) (N₂ j : ℕ) :
    mcInnerEstimator F N₂ j = fun ω ↦ (N₂ : ℝ)⁻¹ * ∑ k ∈ Finset.range N₂, F j k ω := by rfl

/-- Pointwise evaluation of `mcInnerEstimator`. -/
@[simp, grind =] theorem mcInnerEstimator_apply {Ω : Type*} (F : ℕ → ℕ → Ω → ℝ) (N₂ j : ℕ)
    (ω : Ω) :
    mcInnerEstimator F N₂ j ω = (N₂ : ℝ)⁻¹ * ∑ k ∈ Finset.range N₂, F j k ω := by rfl

/-- Two-stage overall Monte Carlo failure-probability estimator
$\overline{F} = \frac{1}{N_1} \sum_{j=0}^{N_1 - 1} \overline{F}_j$. -/
noncomputable def mcOverallEstimator {Ω : Type*} (F : ℕ → ℕ → Ω → ℝ) (N₁ N₂ : ℕ) (ω : Ω) : ℝ :=
  (N₁ : ℝ)⁻¹ * ∑ j ∈ Finset.range N₁, mcInnerEstimator F N₂ j ω

/-- Unapplied unfolding formula for `mcOverallEstimator`. -/
theorem mcOverallEstimator_def {Ω : Type*} (F : ℕ → ℕ → Ω → ℝ) (N₁ N₂ : ℕ) :
    mcOverallEstimator F N₁ N₂ =
      fun ω ↦ (N₁ : ℝ)⁻¹ * ∑ j ∈ Finset.range N₁, mcInnerEstimator F N₂ j ω := by rfl

/-- Pointwise evaluation of `mcOverallEstimator`. -/
@[simp, grind =] theorem mcOverallEstimator_apply {Ω : Type*} (F : ℕ → ℕ → Ω → ℝ) (N₁ N₂ : ℕ)
    (ω : Ω) :
    mcOverallEstimator F N₁ N₂ ω =
      (N₁ : ℝ)⁻¹ * ∑ j ∈ Finset.range N₁, mcInnerEstimator F N₂ j ω := by rfl

/-- Equivalence between the nested average $\frac{1}{N_1}\sum_j \overline{F}_j$ and the pooled
double sum $\frac{1}{N_1 N_2}\sum_j \sum_k F_{j, k}$ of the simulation procedure. -/
theorem mcOverallEstimator_eq_double_sum {Ω : Type*} (F : ℕ → ℕ → Ω → ℝ) (N₁ N₂ : ℕ) (ω : Ω) :
    mcOverallEstimator F N₁ N₂ ω =
      ((N₁ * N₂ : ℕ) : ℝ)⁻¹ * ∑ j ∈ Finset.range N₁, ∑ k ∈ Finset.range N₂, F j k ω := by
  simp only [mcOverallEstimator_apply, mcInnerEstimator_apply, ← Finset.mul_sum,
    Nat.cast_mul, mul_inv]
  ring

/-- Empirical mean $\overline{T} = \frac{1}{N_1} \sum_{j=0}^{N_1 - 1} T_j$ of the dataset-level
theoretical upper bounds across the $N_1$ outer-loop datasets. -/
noncomputable def mcTheoreticalMeanEstimator {Ω : Type*} (T_upper : ℕ → Ω → ℝ) (N₁ : ℕ)
    (ω : Ω) : ℝ :=
  (N₁ : ℝ)⁻¹ * ∑ j ∈ Finset.range N₁, T_upper j ω

/-- Unapplied unfolding formula for `mcTheoreticalMeanEstimator`. -/
theorem mcTheoreticalMeanEstimator_def {Ω : Type*} (T_upper : ℕ → Ω → ℝ) (N₁ : ℕ) :
    mcTheoreticalMeanEstimator T_upper N₁ =
      fun ω ↦ (N₁ : ℝ)⁻¹ * ∑ j ∈ Finset.range N₁, T_upper j ω := by rfl

/-- Pointwise evaluation of `mcTheoreticalMeanEstimator`. -/
@[simp, grind =] theorem mcTheoreticalMeanEstimator_apply {Ω : Type*} (T_upper : ℕ → Ω → ℝ)
    (N₁ : ℕ) (ω : Ω) :
    mcTheoreticalMeanEstimator T_upper N₁ ω =
      (N₁ : ℝ)⁻¹ * ∑ j ∈ Finset.range N₁, T_upper j ω := by rfl

/-- Unbiasedness of the empirical mean theoretical upper bound $\overline{T}$ for identically
distributed integrable outer-loop bounds $T_j$. -/
theorem integral_mcTheoreticalMeanEstimator {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {T_upper : ℕ → Ω → ℝ} {N₁ : ℕ} (hN₁ : 1 ≤ N₁) (hint : Integrable (T_upper 0) P)
    (hident : ∀ j, IdentDistrib (T_upper j) (T_upper 0) P P) :
    ∫ ω, mcTheoreticalMeanEstimator T_upper N₁ ω ∂P = ∫ ω, T_upper 0 ω ∂P := by
  have hint_all : ∀ j ∈ Finset.range N₁, Integrable (T_upper j) P :=
    fun j _ ↦ (hident j).symm.integrable_snd hint
  rw [mcTheoreticalMeanEstimator_def, integral_const_mul, integral_finsetSum _ hint_all]
  have hsum : ∑ j ∈ Finset.range N₁, ∫ ω, T_upper j ω ∂P = (N₁ : ℝ) * ∫ ω, T_upper 0 ω ∂P := by
    calc ∑ j ∈ Finset.range N₁, ∫ ω, T_upper j ω ∂P
        = ∑ _j ∈ Finset.range N₁, ∫ ω, T_upper 0 ω ∂P :=
          Finset.sum_congr rfl fun j _ ↦ (hident j).integral_eq
      _ = (N₁ : ℝ) * ∫ ω, T_upper 0 ω ∂P := by simp
  rw [hsum, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (by omega))]

/-- Every $\{0, 1\}$-valued measurable indicator has `MemLp 2` on a finite measure space. -/
theorem memLp_two_of_binary {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    {X : Ω → ℝ} (hX : Measurable X) (hbin : ∀ ω, X ω = 0 ∨ X ω = 1) :
    MemLp X 2 P := by
  refine MemLp.of_bound hX.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω ↦ ?_)
  rcases hbin ω with h | h <;> simp [h]

/-- `MemLp 2` of `mcInnerEstimator` for $\{0, 1\}$-valued measurable indicators. -/
theorem memLp_two_mcInnerEstimator {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {F : ℕ → ℕ → Ω → ℝ} {j : ℕ} (hF_meas : ∀ k, Measurable (F j k))
    (hF_bin : ∀ k ω, F j k ω = 0 ∨ F j k ω = 1) (N₂ : ℕ) :
    MemLp (mcInnerEstimator F N₂ j) 2 P := by
  rw [mcInnerEstimator_def]
  exact (memLp_finsetSum (Finset.range N₂) fun k _ ↦
    memLp_two_of_binary P (hF_meas k) (hF_bin k)).const_mul _

private theorem condExp_finset_sum_ae {Ω : Type*} {m₀ : MeasurableSpace Ω} (P : Measure Ω)
    (m : MeasurableSpace Ω) {s : Finset ℕ} {g : ℕ → Ω → ℝ}
    (hg : ∀ k ∈ s, Integrable (g k) P) :
    P[fun ω ↦ ∑ k ∈ s, g k ω | m] =ᵐ[P] fun ω ↦ ∑ k ∈ s, P[g k | m] ω := by
  induction s using Finset.induction_on with
  | empty =>
      simp
  | @insert a s has ih =>
      have ha : Integrable (g a) P := hg a (Finset.mem_insert_self a s)
      have hs_int : ∀ k ∈ s, Integrable (g k) P :=
        fun k hk ↦ hg k (Finset.mem_insert_of_mem hk)
      have hsum_int : Integrable (fun ω ↦ ∑ k ∈ s, g k ω) P :=
        integrable_finsetSum s hs_int
      have hfn : (fun ω ↦ ∑ k ∈ insert a s, g k ω) = g a + (fun ω ↦ ∑ k ∈ s, g k ω) := by
        ext ω; exact Finset.sum_insert has
      rw [hfn]
      filter_upwards [condExp_add ha hsum_int m, ih hs_int] with ω hadd hih
      rw [Pi.add_apply] at hadd
      rw [hadd, hih, Finset.sum_insert has]

/-- Conditional expectation of the inner estimator given the outer-loop randomness $Z_j$:
$\mathbb{E}[\overline{F}_j \mid Z_j] = \rho_0(Z_j)$ almost surely. -/
theorem condExp_mcInnerEstimator {Ω α : Type*} {mΩ : MeasurableSpace Ω}
    [mα : MeasurableSpace α] (P : Measure Ω) {Z : ℕ → Ω → α} {ρ₀ : α → ℝ}
    {F : ℕ → ℕ → Ω → ℝ} {N₂ j : ℕ} (hN₂ : 1 ≤ N₂)
    (hF_int : ∀ k < N₂, Integrable (F j k) P)
    (hcond : ∀ k < N₂,
      P[F j k | MeasurableSpace.comap (Z j) mα] =ᵐ[P] fun ω ↦ ρ₀ (Z j ω)) :
    P[mcInnerEstimator F N₂ j | MeasurableSpace.comap (Z j) mα] =ᵐ[P]
      fun ω ↦ ρ₀ (Z j ω) := by
  let mZ := MeasurableSpace.comap (Z j) mα
  have hF_range : ∀ k ∈ Finset.range N₂, Integrable (F j k) P :=
    fun k hk ↦ hF_int k (Finset.mem_range.mp hk)
  have hsmul : P[mcInnerEstimator F N₂ j | mZ] =ᵐ[P]
      (N₂ : ℝ)⁻¹ • P[fun ω ↦ ∑ k ∈ Finset.range N₂, F j k ω | mZ] := by
    rw [mcInnerEstimator_def]
    exact condExp_smul (N₂ : ℝ)⁻¹ (fun ω ↦ ∑ k ∈ Finset.range N₂, F j k ω) mZ
  have hsum := condExp_finset_sum_ae P mZ hF_range
  have hall : ∀ᵐ ω ∂P, ∀ k ∈ Finset.range N₂, P[F j k | mZ] ω = ρ₀ (Z j ω) := by
    rw [Filter.eventually_all_finset]
    exact fun k hk ↦ hcond k (Finset.mem_range.mp hk)
  filter_upwards [hsmul, hsum, hall] with ω h1 h2 h3
  rw [h1, Pi.smul_apply, smul_eq_mul, h2, Finset.sum_congr rfl h3, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (by omega))]

/-- Law-of-total-expectation unbiasedness of $\overline{F}_j$:
$\mathbb{E}[\overline{F}_j] = \mathbb{E}[\mathbb{E}[\overline{F}_j \mid Z_j]] = \rho$. -/
theorem integral_mcInnerEstimator {Ω α : Type*} {mΩ : MeasurableSpace Ω}
    [mα : MeasurableSpace α] (P : Measure Ω) [IsProbabilityMeasure P]
    {Z : ℕ → Ω → α} {ρ₀ : α → ℝ} {F : ℕ → ℕ → Ω → ℝ} {N₂ j : ℕ}
    (hN₂ : 1 ≤ N₂) (hZ : Measurable (Z j)) (hρ_meas : Measurable ρ₀)
    (hZ_id : IdentDistrib (Z j) (Z 0) P P)
    (hF_int : ∀ k < N₂, Integrable (F j k) P)
    (hcond : ∀ k < N₂,
      P[F j k | MeasurableSpace.comap (Z j) mα] =ᵐ[P] fun ω ↦ ρ₀ (Z j ω)) :
    ∫ ω, mcInnerEstimator F N₂ j ω ∂P = mcTrueFailureProb P Z ρ₀ := by
  have hm : MeasurableSpace.comap (Z j) mα ≤ mΩ := hZ.comap_le
  have : IsFiniteMeasure (P.trim hm) := isFiniteMeasure_trim hm
  have hid_eq : ∫ ω, ρ₀ (Z j ω) ∂P = ∫ ω, ρ₀ (Z 0 ω) ∂P := (hZ_id.comp hρ_meas).integral_eq
  rw [← integral_condExp hm, integral_congr_ae (condExp_mcInnerEstimator P hN₂ hF_int hcond),
    hid_eq, mcTrueFailureProb_apply]

/-- Unbiasedness of the two-stage overall Monte Carlo estimator $\overline{F}$:
$\mathbb{E}[\overline{F}] = \rho$ for all $N_1 \ge 1$ and $N_2 \ge 1$. -/
theorem integral_mcOverallEstimator {Ω α : Type*} {mΩ : MeasurableSpace Ω}
    [mα : MeasurableSpace α] (P : Measure Ω) [IsProbabilityMeasure P]
    {Z : ℕ → Ω → α} {ρ₀ : α → ℝ} {F : ℕ → ℕ → Ω → ℝ} {N₁ N₂ : ℕ}
    (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂) (hZ : ∀ j < N₁, Measurable (Z j))
    (hρ_meas : Measurable ρ₀) (hZ_id : ∀ j < N₁, IdentDistrib (Z j) (Z 0) P P)
    (hF_int : ∀ j < N₁, ∀ k < N₂, Integrable (F j k) P)
    (hcond : ∀ j < N₁, ∀ k < N₂,
      P[F j k | MeasurableSpace.comap (Z j) mα] =ᵐ[P] fun ω ↦ ρ₀ (Z j ω)) :
    ∫ ω, mcOverallEstimator F N₁ N₂ ω ∂P = mcTrueFailureProb P Z ρ₀ := by
  have hint_inner : ∀ j ∈ Finset.range N₁, Integrable (mcInnerEstimator F N₂ j) P := fun j hj ↦ by
    rw [mcInnerEstimator_def]
    exact (integrable_finsetSum (Finset.range N₂) fun k hk ↦
      hF_int j (Finset.mem_range.mp hj) k (Finset.mem_range.mp hk)).const_mul _
  rw [mcOverallEstimator_def, integral_const_mul, integral_finsetSum _ hint_inner]
  have hsum : ∑ j ∈ Finset.range N₁, ∫ ω, mcInnerEstimator F N₂ j ω ∂P =
      (N₁ : ℝ) * mcTrueFailureProb P Z ρ₀ := by
    calc ∑ j ∈ Finset.range N₁, ∫ ω, mcInnerEstimator F N₂ j ω ∂P
        = ∑ _j ∈ Finset.range N₁, mcTrueFailureProb P Z ρ₀ :=
          Finset.sum_congr rfl fun j hj ↦
            integral_mcInnerEstimator P hN₂ (hZ j (Finset.mem_range.mp hj)) hρ_meas
              (hZ_id j (Finset.mem_range.mp hj)) (hF_int j (Finset.mem_range.mp hj))
              (hcond j (Finset.mem_range.mp hj))
      _ = (N₁ : ℝ) * mcTrueFailureProb P Z ρ₀ := by simp
  rw [hsum, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (by omega))]

/-- Strong law of large numbers for a fixed outer-loop realization $z \in \alpha$: pairwise
independent identically distributed $\{0, 1\}$ Bernoulli trials with mean $\rho_0(z)$ have
empirical average converging almost surely to $\rho_0(z)$. -/
theorem ae_tendsto_inner_bernoulli {Ω α : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} {ρ₀ : α → ℝ} (z : α)
    (hY_meas : Measurable (Y 0)) (hY_bin : ∀ ω, Y 0 ω = 0 ∨ Y 0 ω = 1)
    (hY_indep : Pairwise fun k₁ k₂ ↦ IndepFun (Y k₁) (Y k₂) P)
    (hY_ident : ∀ k, IdentDistrib (Y k) (Y 0) P P)
    (hmean : ∫ ω, Y 0 ω ∂P = ρ₀ z) :
    ∀ᵐ ω ∂P,
      Tendsto (fun N₂ : ℕ ↦ (N₂ : ℝ)⁻¹ * ∑ k ∈ Finset.range N₂, Y k ω) atTop (𝓝 (ρ₀ z)) := by
  have hint : Integrable (Y 0) P := (memLp_two_of_binary P hY_meas hY_bin).integrable one_le_two
  have hslln := strong_law_ae_real Y hint hY_indep hY_ident
  rw [hmean] at hslln
  filter_upwards [hslln] with ω hω
  exact hω.congr fun n ↦ by ring

/-- Non-consistency of the single-outer-loop estimator $\overline{F}_j$ for the unconditional
failure probability $\rho$ whenever $\mathrm{Var}[\rho_0(Z_j)] > 0$. -/
theorem not_tendstoInMeasure_mcInnerEstimator {Ω α : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {Z : ℕ → Ω → α} {ρ₀ : α → ℝ} {F : ℕ → ℕ → Ω → ℝ} {j : ℕ}
    (hF_meas : ∀ k, Measurable (F j k))
    (has_lim : ∀ᵐ ω ∂P, Tendsto (fun N₂ : ℕ ↦ mcInnerEstimator F N₂ j ω) atTop (𝓝 (ρ₀ (Z j ω))))
    (hvar_pos : 0 < variance (fun ω ↦ ρ₀ (Z j ω)) P) :
    ¬ TendstoInMeasure P (fun N₂ : ℕ ↦ mcInnerEstimator F N₂ j) atTop
        (fun _ ↦ mcTrueFailureProb P Z ρ₀) := by
  intro h_uncond
  have h_asm : ∀ N₂ : ℕ, AEStronglyMeasurable (mcInnerEstimator F N₂ j) P := fun N₂ ↦ by
    rw [mcInnerEstimator_def]
    exact ((Finset.measurable_sum (Finset.range N₂) fun k _ ↦ hF_meas k).const_mul
      _).aestronglyMeasurable
  have hae : (fun ω ↦ ρ₀ (Z j ω)) =ᵐ[P] (fun _ ↦ mcTrueFailureProb P Z ρ₀) :=
    tendstoInMeasure_ae_unique (tendstoInMeasure_of_tendsto_ae h_asm has_lim) h_uncond
  have hvar_zero : variance (fun ω ↦ ρ₀ (Z j ω)) P = 0 := by
    rw [variance_congr hae]
    have hconst : (fun _ : Ω ↦ mcTrueFailureProb P Z ρ₀) =
        fun ω : Ω ↦ (fun _ : Ω ↦ (0 : ℝ)) ω + mcTrueFailureProb P Z ρ₀ := by ext; simp
    rw [hconst, variance_add_const measurable_const.aestronglyMeasurable]
    exact variance_zero P
  linarith

/-- Exact outer-loop variance identity $\mathrm{Var}[\overline{F}] =
\mathrm{Var}[\overline{F}_0] / N_1$ for pairwise independent identically distributed outer-loop
replicates. -/
theorem variance_mcOverallEstimator {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {F : ℕ → ℕ → Ω → ℝ} {N₁ N₂ : ℕ} (hN₁ : 1 ≤ N₁)
    (hlp : MemLp (mcInnerEstimator F N₂ 0) 2 P)
    (hindep : Pairwise fun j₁ j₂ ↦ IndepFun (mcInnerEstimator F N₂ j₁) (mcInnerEstimator F N₂ j₂) P)
    (hident : ∀ j, IdentDistrib (mcInnerEstimator F N₂ j) (mcInnerEstimator F N₂ 0) P P) :
    variance (mcOverallEstimator F N₁ N₂) P = variance (mcInnerEstimator F N₂ 0) P / (N₁ : ℝ) := by
  have hlp_all : ∀ j, MemLp (mcInnerEstimator F N₂ j) 2 P :=
    fun j ↦ (hident j).symm.memLp_snd hlp
  rw [mcOverallEstimator_def, variance_const_mul, variance_fun_sum' fun j _ ↦ hlp_all j]
  have hrow : ∀ i ∈ Finset.range N₁,
      ∑ j ∈ Finset.range N₁, cov[mcInnerEstimator F N₂ i, mcInnerEstimator F N₂ j; P] =
        variance (mcInnerEstimator F N₂ 0) P := fun i hi ↦ by
    rw [Finset.sum_eq_single i]
    · rw [covariance_self (hlp_all i).aemeasurable, (hident i).variance_eq]
    · exact fun j _ hji ↦ (hindep hji.symm).covariance_eq_zero (hlp_all i) (hlp_all j)
    · exact fun hnot ↦ absurd hi hnot
  have hN₁_ne : (N₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Finset.sum_congr rfl hrow, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp [hN₁_ne]

/-- Decay of the outer-loop variance $\mathrm{Var}[\overline{F}] \to 0$ as $N_1 \to \infty$. -/
theorem tendsto_variance_mcOverallEstimator {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {F : ℕ → ℕ → Ω → ℝ} {N₂ : ℕ}
    (hlp : MemLp (mcInnerEstimator F N₂ 0) 2 P)
    (hindep : Pairwise fun j₁ j₂ ↦ IndepFun (mcInnerEstimator F N₂ j₁) (mcInnerEstimator F N₂ j₂) P)
    (hident : ∀ j, IdentDistrib (mcInnerEstimator F N₂ j) (mcInnerEstimator F N₂ 0) P P) :
    Tendsto (fun N₁ : ℕ ↦ variance (mcOverallEstimator F N₁ N₂) P) atTop (𝓝 0) := by
  have hdiv : Tendsto (fun N₁ : ℕ ↦ variance (mcInnerEstimator F N₂ 0) P / (N₁ : ℝ))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N₁ hN₁
  exact (variance_mcOverallEstimator P hN₁ hlp hindep hident).symm

/-- Consistency in probability of the two-stage Monte Carlo estimator $\overline{F}
\xrightarrow{\mathbb{P}} \rho$ as $N_1 \to \infty$. -/
theorem tendstoInMeasure_mcOverallEstimator {Ω α : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {Z : ℕ → Ω → α} {ρ₀ : α → ℝ} {F : ℕ → ℕ → Ω → ℝ} {N₂ : ℕ}
    (hlp : MemLp (mcInnerEstimator F N₂ 0) 2 P)
    (hindep : Pairwise fun j₁ j₂ ↦ IndepFun (mcInnerEstimator F N₂ j₁) (mcInnerEstimator F N₂ j₂) P)
    (hident : ∀ j, IdentDistrib (mcInnerEstimator F N₂ j) (mcInnerEstimator F N₂ 0) P P)
    (hunbiased : ∫ ω, mcInnerEstimator F N₂ 0 ω ∂P = mcTrueFailureProb P Z ρ₀) :
    TendstoInMeasure P (fun N₁ : ℕ ↦ mcOverallEstimator F N₁ N₂) atTop
      (fun _ ↦ mcTrueFailureProb P Z ρ₀) := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hreal : Tendsto (fun N₁ : ℕ ↦ variance (mcOverallEstimator F N₁ N₂) P / ε ^ 2)
      atTop (𝓝 0) := by
    simpa using (tendsto_variance_mcOverallEstimator P hlp hindep hident).div_const (ε ^ 2)
  have hbound_lim : Tendsto
      (fun N₁ : ℕ ↦ ENNReal.ofReal (variance (mcOverallEstimator F N₁ N₂) P / ε ^ 2))
      atTop (𝓝 0) :=
    ENNReal.ofReal_zero ▸ (ENNReal.continuous_ofReal.tendsto 0).comp hreal
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_lim
    (Filter.Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_ge_atTop 1] with N₁ hN₁
  have hlp_N₁ : MemLp (mcOverallEstimator F N₁ N₂) 2 P := by
    rw [mcOverallEstimator_def]
    exact (memLp_finsetSum (Finset.range N₁) fun j _ ↦
      (hident j).symm.memLp_snd hlp).const_mul _
  have hmean_N₁ : P[mcOverallEstimator F N₁ N₂] = mcTrueFailureProb P Z ρ₀ := by
    have hint_all : ∀ j ∈ Finset.range N₁, Integrable (mcInnerEstimator F N₂ j) P :=
      fun j _ ↦ ((hident j).symm.memLp_snd hlp).integrable one_le_two
    rw [mcOverallEstimator_def, integral_const_mul, integral_finsetSum _ hint_all]
    have hsum : ∑ j ∈ Finset.range N₁, ∫ ω, mcInnerEstimator F N₂ j ω ∂P =
        (N₁ : ℝ) * mcTrueFailureProb P Z ρ₀ := by
      calc ∑ j ∈ Finset.range N₁, ∫ ω, mcInnerEstimator F N₂ j ω ∂P
          = ∑ _j ∈ Finset.range N₁, mcTrueFailureProb P Z ρ₀ :=
            Finset.sum_congr rfl fun j _ ↦ (hident j).integral_eq.trans hunbiased
        _ = (N₁ : ℝ) * mcTrueFailureProb P Z ρ₀ := by simp
    rw [hsum, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (by omega))]
  simpa only [Real.norm_eq_abs, hmean_N₁] using meas_ge_le_variance_div_sq hlp_N₁ hε

/-! ### Concrete Non-Vacuity Witness for the Two-Stage Monte Carlo Framework -/

/-- Uniform fair-coin probability measure on `Bool`. -/
noncomputable def fairCoinMeasure : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • Measure.count

/-- Unfolding formula for `fairCoinMeasure`. -/
theorem fairCoinMeasure_def : fairCoinMeasure = (2 : ℝ≥0∞)⁻¹ • Measure.count := by rfl

/-- `fairCoinMeasure` is a probability measure on `Bool`. -/
instance instIsProbabilityMeasureFairCoinMeasure : IsProbabilityMeasure fairCoinMeasure where
  measure_univ := by
    rw [fairCoinMeasure_def, smul_apply, smul_eq_mul, count_apply_toFinsetOf, toFinsetOf_univ,
      Finset.card_univ, Fintype.card_bool, Nat.cast_two]
    exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top

@[simp] private theorem fairCoinMeasure_singleton (b : Bool) :
    fairCoinMeasure {b} = (2 : ℝ≥0∞)⁻¹ := by
  rw [fairCoinMeasure_def, smul_apply, smul_eq_mul, Measure.count_singleton, mul_one]

/-- Sample space $\Omega = \mathbb{N} \to (\mathbb{N} \to \mathrm{Bool})$ of independent outer-loop
and inner-loop fair coin flips. -/
abbrev MCWitnessSpace : Type := ℕ → ℕ → Bool

/-- Infinite-product probability measure on `MCWitnessSpace`. -/
noncomputable def mcWitnessMeasure : Measure MCWitnessSpace :=
  Measure.infinitePi fun _ : ℕ ↦ Measure.infinitePi fun _ : ℕ ↦ fairCoinMeasure

/-- Unfolding formula for `mcWitnessMeasure`. -/
theorem mcWitnessMeasure_def :
    mcWitnessMeasure =
      Measure.infinitePi fun _ : ℕ ↦ Measure.infinitePi fun _ : ℕ ↦ fairCoinMeasure := by rfl

/-- `mcWitnessMeasure` is a probability measure. -/
instance instIsProbabilityMeasureMCWitnessMeasure : IsProbabilityMeasure mcWitnessMeasure := by
  rw [mcWitnessMeasure_def]; infer_instance

/-- Concrete outer-loop random variable $Z_j(\omega) = \omega(j, 0) \in \mathrm{Bool}$. -/
def mcWitnessZ (j : ℕ) (ω : MCWitnessSpace) : Bool := ω j 0

/-- Unapplied unfolding formula for `mcWitnessZ`. -/
theorem mcWitnessZ_def (j : ℕ) : mcWitnessZ j = fun ω ↦ ω j 0 := by rfl

/-- Pointwise evaluation of `mcWitnessZ`. -/
@[simp, grind =] theorem mcWitnessZ_apply (j : ℕ) (ω : MCWitnessSpace) :
    mcWitnessZ j ω = ω j 0 := by rfl

/-- Concrete realization-specific failure probability $\rho_0(\mathrm{true}) = 1/2$,
$\rho_0(\mathrm{false}) = 0$. -/
noncomputable def mcWitnessRho (b : Bool) : ℝ := if b then (1 / 2 : ℝ) else 0

/-- Unapplied unfolding formula for `mcWitnessRho`. -/
theorem mcWitnessRho_def : mcWitnessRho = fun b ↦ if b then (1 / 2 : ℝ) else 0 := by rfl

/-- Pointwise evaluation of `mcWitnessRho`. -/
@[simp, grind =] theorem mcWitnessRho_apply (b : Bool) :
    mcWitnessRho b = if b then (1 / 2 : ℝ) else 0 := by rfl

/-- Concrete conditional Bernoulli failure indicator
$F_{j, k}(\omega) = \mathbf{1}_{\omega(j, 0) \wedge \omega(j, k + 1)}$. -/
def mcWitnessF (j k : ℕ) (ω : MCWitnessSpace) : ℝ :=
  if ω j 0 && ω j (k + 1) then 1 else 0

/-- Unapplied unfolding formula for `mcWitnessF`. -/
theorem mcWitnessF_def (j k : ℕ) :
    mcWitnessF j k = fun ω ↦ if ω j 0 && ω j (k + 1) then 1 else 0 := by rfl

/-- Pointwise evaluation of `mcWitnessF`. -/
@[simp, grind =] theorem mcWitnessF_apply (j k : ℕ) (ω : MCWitnessSpace) :
    mcWitnessF j k ω = if ω j 0 && ω j (k + 1) then 1 else 0 := by rfl

private theorem measurable_mcWitnessZ (j : ℕ) : Measurable (mcWitnessZ j) := by
  rw [mcWitnessZ_def]; fun_prop

private theorem measurable_mcWitness_row (j : ℕ) :
    Measurable (fun ω : MCWitnessSpace ↦ ω j) := by fun_prop

private theorem measurable_mcWitness_entry (j m : ℕ) :
    Measurable (fun ω : MCWitnessSpace ↦ ω j m) := by fun_prop

private theorem measurable_mcWitnessF (j k : ℕ) : Measurable (mcWitnessF j k) := by
  have hp : Measurable (fun ω : MCWitnessSpace ↦ (ω j 0, ω j (k + 1))) :=
    (measurable_mcWitness_entry j 0).prodMk (measurable_mcWitness_entry j (k + 1))
  exact (Measurable.of_discrete (f := fun p : Bool × Bool ↦ if p.1 && p.2 then (1 : ℝ) else 0)).comp
    hp

private theorem mcWitnessF_binary (j k : ℕ) (ω : MCWitnessSpace) :
    mcWitnessF j k ω = 0 ∨ mcWitnessF j k ω = 1 := by
  rw [mcWitnessF_apply]; split_ifs <;> simp

private theorem measurePreserving_mcWitness_row (j : ℕ) :
    MeasurePreserving (fun ω : MCWitnessSpace ↦ ω j) mcWitnessMeasure
      (Measure.infinitePi fun _ : ℕ ↦ fairCoinMeasure) :=
  measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Measure.infinitePi fun _ : ℕ ↦ fairCoinMeasure) j

private theorem measurePreserving_mcWitness_entry (j m : ℕ) :
    MeasurePreserving (fun ω : MCWitnessSpace ↦ ω j m) mcWitnessMeasure fairCoinMeasure :=
  (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ fairCoinMeasure) m).comp
    (measurePreserving_mcWitness_row j)

private theorem identDistrib_mcWitnessZ (j : ℕ) :
    IdentDistrib (mcWitnessZ j) (mcWitnessZ 0) mcWitnessMeasure mcWitnessMeasure := by
  refine ⟨(measurable_mcWitnessZ j).aemeasurable, (measurable_mcWitnessZ 0).aemeasurable, ?_⟩
  change mcWitnessMeasure.map (fun ω ↦ ω j 0) = mcWitnessMeasure.map (fun ω ↦ ω 0 0)
  rw [(measurePreserving_mcWitness_entry j 0).map_eq,
    (measurePreserving_mcWitness_entry 0 0).map_eq]

private theorem integral_comp_measurePreserving {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {f : α → β}
    (hf : MeasurePreserving f μ ν) {g : β → ℝ} (hg : Measurable g) :
    ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  rw [← hf.map_eq, integral_map_of_stronglyMeasurable hf.measurable hg.stronglyMeasurable]

private theorem integral_fairCoinMeasure (g : Bool → ℝ) :
    ∫ b, g b ∂fairCoinMeasure = (g true + g false) / 2 := by
  rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
  simp only [Measure.real, fairCoinMeasure_singleton, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    smul_eq_mul]
  ring

private theorem mcTrueFailureProb_mcWitness :
    mcTrueFailureProb mcWitnessMeasure mcWitnessZ mcWitnessRho = 1 / 4 := by
  rw [mcTrueFailureProb_apply]
  change ∫ ω, mcWitnessRho (ω 0 0) ∂mcWitnessMeasure = 1 / 4
  rw [integral_comp_measurePreserving (measurePreserving_mcWitness_entry 0 0)
    Measurable.of_discrete, integral_fairCoinMeasure]
  simp; norm_num

private theorem norm_mcWitnessRho_le_one (b : Bool) : ‖mcWitnessRho b‖ ≤ 1 := by
  cases b
  · simp
  · simp; norm_num

private theorem variance_mcWitnessRho (j : ℕ) :
    variance (fun ω ↦ mcWitnessRho (mcWitnessZ j ω)) mcWitnessMeasure = 1 / 16 := by
  change variance (fun ω ↦ mcWitnessRho (ω j 0)) mcWitnessMeasure = 1 / 16
  rw [(measurePreserving_mcWitness_entry j 0).variance_fun_comp
    (Measurable.of_discrete (f := mcWitnessRho)).aemeasurable,
    variance_eq_sub (MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 1
      (Filter.Eventually.of_forall norm_mcWitnessRho_le_one))]
  change ∫ b, mcWitnessRho b ^ 2 ∂fairCoinMeasure -
    (∫ b, mcWitnessRho b ∂fairCoinMeasure) ^ 2 = 1 / 16
  rw [integral_fairCoinMeasure, integral_fairCoinMeasure]
  simp; norm_num

private theorem condExp_mcWitnessF (j k : ℕ) :
    mcWitnessMeasure[mcWitnessF j k |
        MeasurableSpace.comap (mcWitnessZ j) inferInstance] =ᵐ[mcWitnessMeasure]
      fun ω ↦ mcWitnessRho (mcWitnessZ j ω) := by
  have hmZ_le := (measurable_mcWitnessZ j).comap_le
  have : IsFiniteMeasure (mcWitnessMeasure.trim hmZ_le) := isFiniteMeasure_trim hmZ_le
  have hF_int : Integrable (mcWitnessF j k) mcWitnessMeasure :=
    (memLp_two_of_binary mcWitnessMeasure (measurable_mcWitnessF j k)
      (mcWitnessF_binary j k)).integrable one_le_two
  have hsm : StronglyMeasurable[MeasurableSpace.comap (mcWitnessZ j) inferInstance]
      (fun ω ↦ mcWitnessRho (mcWitnessZ j ω)) :=
    (Measurable.of_discrete (f := mcWitnessRho)).stronglyMeasurable.comp_measurable
      (comap_measurable (mcWitnessZ j))
  have h_int_g : Integrable (fun ω ↦ mcWitnessRho (mcWitnessZ j ω)) mcWitnessMeasure :=
    (MemLp.of_bound ((Measurable.of_discrete (f := mcWitnessRho)).comp
      (measurable_mcWitnessZ j)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ norm_mcWitnessRho_le_one _)).integrable one_le_two
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hmZ_le hF_int
    (fun _ _ _ ↦ h_int_g.integrableOn) ?_ hsm.aestronglyMeasurable
  intro s hs _
  rcases hs with ⟨B, _, rfl⟩
  classical
  have hmp_pair : MeasurePreserving (fun ω : MCWitnessSpace ↦ (ω j 0, ω j (k + 1)))
      mcWitnessMeasure (fairCoinMeasure.prod fairCoinMeasure) := by
    refine ⟨(measurable_mcWitness_entry j 0).prodMk (measurable_mcWitness_entry j (k + 1)), ?_⟩
    have hp0 : Measurable (fun r : ℕ → Bool ↦ r 0) := by fun_prop
    have hpk : Measurable (fun r : ℕ → Bool ↦ r (k + 1)) := by fun_prop
    change mcWitnessMeasure.map (((fun r : ℕ → Bool ↦ (r 0, r (k + 1))) ∘
      fun ω : MCWitnessSpace ↦ ω j)) = fairCoinMeasure.prod fairCoinMeasure
    rw [← Measure.map_map (hp0.prodMk hpk) (measurable_mcWitness_row j),
      (measurePreserving_mcWitness_row j).map_eq,
      Measure.infinitePi_map_eval_prod (P := fun _ : ℕ ↦ fairCoinMeasure)
        (Nat.zero_ne_add_one k)]
  have hLHS : ∫ ω in mcWitnessZ j ⁻¹' B, mcWitnessRho (mcWitnessZ j ω) ∂mcWitnessMeasure =
      ∫ p : Bool × Bool, (if p.1 ∈ B then mcWitnessRho p.1 else 0)
        ∂(fairCoinMeasure.prod fairCoinMeasure) := by
    rw [← integral_indicator ((measurable_mcWitnessZ j) MeasurableSet.of_discrete),
      ← integral_comp_measurePreserving hmp_pair Measurable.of_discrete]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    by_cases hb : ω j 0 ∈ B <;> simp [hb]
  have hRHS : ∫ ω in mcWitnessZ j ⁻¹' B, mcWitnessF j k ω ∂mcWitnessMeasure =
      ∫ p : Bool × Bool, (if p.1 ∈ B then (if p.1 && p.2 then (1 : ℝ) else 0) else 0)
        ∂(fairCoinMeasure.prod fairCoinMeasure) := by
    rw [← integral_indicator ((measurable_mcWitnessZ j) MeasurableSet.of_discrete),
      ← integral_comp_measurePreserving hmp_pair Measurable.of_discrete]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    by_cases hb : ω j 0 ∈ B <;> simp [hb]
  rw [hLHS, hRHS, integral_prod _ Integrable.of_finite, integral_prod _ Integrable.of_finite]
  simp only [integral_fairCoinMeasure]
  by_cases ht : true ∈ B <;> by_cases hf : false ∈ B <;> simp [ht, hf]

private theorem ae_tendsto_mcInnerEstimator_mcWitness (j : ℕ) :
    ∀ᵐ ω ∂mcWitnessMeasure,
      Tendsto (fun N₂ : ℕ ↦ mcInnerEstimator mcWitnessF N₂ j ω) atTop
        (𝓝 (mcWitnessRho (mcWitnessZ j ω))) := by
  let rowMeas : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ ↦ fairCoinMeasure
  let bitToReal : Bool → ℝ := fun b ↦ if b then 1 else 0
  let W : ℕ → MCWitnessSpace → ℝ := fun k ω ↦ bitToReal (ω j (k + 1))
  have hW_meas : ∀ k : ℕ, Measurable (W k) :=
    fun k ↦ (Measurable.of_discrete (f := bitToReal)).comp (measurable_mcWitness_entry j (k + 1))
  have hW_bin : ∀ ω : MCWitnessSpace, W 0 ω = 0 ∨ W 0 ω = 1 := fun ω ↦ by
    dsimp [W, bitToReal]; split_ifs <;> simp
  have hshift_mp : MeasurePreserving (fun ω : MCWitnessSpace ↦ fun k : ℕ ↦ ω j (k + 1))
      mcWitnessMeasure rowMeas := by
    have hm1 : Measurable (fun ω : MCWitnessSpace ↦ fun k : ℕ ↦ ω j (k + 1)) :=
      Measurable.of_eval fun k ↦ measurable_mcWitness_entry j (k + 1)
    have hm2 : Measurable (fun r : ℕ → Bool ↦ fun k : ℕ ↦ r (k + 1)) :=
      Measurable.of_eval fun k ↦ by fun_prop
    refine ⟨hm1, ?_⟩
    change mcWitnessMeasure.map
      ((fun r : ℕ → Bool ↦ fun k : ℕ ↦ r (k + 1)) ∘ fun ω : MCWitnessSpace ↦ ω j) = rowMeas
    rw [← Measure.map_map hm2 (measurable_mcWitness_row j),
      (measurePreserving_mcWitness_row j).map_eq,
      Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ ↦ fairCoinMeasure)
        Nat.succ_injective]
  have hW_iindep : iIndepFun W mcWitnessMeasure := by
    let rowBit : ℕ → (ℕ → Bool) → ℝ := fun k r ↦ bitToReal (r k)
    have hrowBit_meas : ∀ k : ℕ, Measurable (rowBit k) :=
      fun k ↦ (Measurable.of_discrete (f := bitToReal)).comp (by fun_prop)
    have hi : iIndepFun rowBit rowMeas :=
      iIndepFun_infinitePi (P := fun _ : ℕ ↦ fairCoinMeasure)
        (X := fun _ ↦ bitToReal) (fun _ ↦ Measurable.of_discrete)
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map hW_meas]
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map hrowBit_meas] at hi
    have hmap_lhs : mcWitnessMeasure.map (fun ω k ↦ W k ω) =
        rowMeas.map (fun r k ↦ rowBit k r) := by
      change mcWitnessMeasure.map
        ((fun r : ℕ → Bool ↦ fun k ↦ rowBit k r) ∘
          fun ω : MCWitnessSpace ↦ fun k : ℕ ↦ ω j (k + 1)) = _
      rw [← hshift_mp.map_eq,
        Measure.map_map (Measurable.of_eval hrowBit_meas) hshift_mp.measurable]
    rw [hmap_lhs, hi]
    congr 1; funext k
    rw [← hshift_mp.map_eq, Measure.map_map (hrowBit_meas k) hshift_mp.measurable]
    rfl
  have hW_ident : ∀ k : ℕ, IdentDistrib (W k) (W 0) mcWitnessMeasure mcWitnessMeasure := fun k ↦ by
    refine ⟨(hW_meas k).aemeasurable, (hW_meas 0).aemeasurable, ?_⟩
    change mcWitnessMeasure.map (bitToReal ∘ fun ω ↦ ω j (k + 1)) =
      mcWitnessMeasure.map (bitToReal ∘ fun ω ↦ ω j 1)
    rw [← Measure.map_map (Measurable.of_discrete (f := bitToReal))
        (measurable_mcWitness_entry j (k + 1)),
      ← Measure.map_map (Measurable.of_discrete (f := bitToReal))
        (measurable_mcWitness_entry j 1),
      (measurePreserving_mcWitness_entry j (k + 1)).map_eq,
      (measurePreserving_mcWitness_entry j 1).map_eq]
  have hW_mean : ∫ ω, W 0 ω ∂mcWitnessMeasure = 1 / 2 := by
    change ∫ ω, bitToReal (ω j 1) ∂mcWitnessMeasure = 1 / 2
    rw [integral_comp_measurePreserving (measurePreserving_mcWitness_entry j 1)
      Measurable.of_discrete, integral_fairCoinMeasure]
    simp [bitToReal]
  filter_upwards [ae_tendsto_inner_bernoulli mcWitnessMeasure (ρ₀ := fun _ : Unit ↦ (1 / 2 : ℝ))
    () (hW_meas 0) hW_bin (fun _ _ hne ↦ hW_iindep.indepFun hne) hW_ident hW_mean] with ω hω
  have hfac : ∀ N₂ : ℕ, mcInnerEstimator mcWitnessF N₂ j ω =
      (if mcWitnessZ j ω then (1 : ℝ) else 0) *
        ((N₂ : ℝ)⁻¹ * ∑ k ∈ Finset.range N₂, W k ω) := fun N₂ ↦ by
    have hterm : ∑ k ∈ Finset.range N₂, mcWitnessF j k ω =
        ∑ k ∈ Finset.range N₂, (if mcWitnessZ j ω then (1 : ℝ) else 0) * W k ω := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp [W, bitToReal]
      rw [mcWitnessF_apply, mcWitnessZ_apply]
      cases ω j 0 <;> cases ω j (k + 1) <;> simp
    rw [mcInnerEstimator_apply, hterm, ← Finset.mul_sum]
    ring
  simp_rw [hfac]
  convert hω.const_mul (if mcWitnessZ j ω then (1 : ℝ) else 0) using 2
  cases mcWitnessZ j ω <;> simp

private theorem tendstoInMeasure_mcOverallEstimator_mcWitness {N₂ : ℕ} (hN₂ : 1 ≤ N₂) :
    TendstoInMeasure mcWitnessMeasure (fun N₁ : ℕ ↦ mcOverallEstimator mcWitnessF N₁ N₂)
      atTop (fun _ ↦ mcTrueFailureProb mcWitnessMeasure mcWitnessZ mcWitnessRho) := by
  let rowMeas : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ ↦ fairCoinMeasure
  let pairFn : Bool × Bool → ℝ := fun p ↦ if p.1 && p.2 then 1 else 0
  let rowFn : (ℕ → Bool) → ℝ := fun r ↦
    (N₂ : ℝ)⁻¹ * ∑ k ∈ Finset.range N₂, pairFn (r 0, r (k + 1))
  have hrowFn_meas : Measurable rowFn := by
    refine (Finset.measurable_sum (Finset.range N₂) fun k _ ↦ ?_).const_mul (N₂ : ℝ)⁻¹
    have hp0 : Measurable (fun r : ℕ → Bool ↦ r 0) := by fun_prop
    have hpk : Measurable (fun r : ℕ → Bool ↦ r (k + 1)) := by fun_prop
    exact (Measurable.of_discrete (f := pairFn)).comp (hp0.prodMk hpk)
  have hinner_eq : ∀ j : ℕ, mcInnerEstimator mcWitnessF N₂ j = fun ω ↦ rowFn (ω j) := by
    intro j; ext ω; rfl
  have hiindep : iIndepFun (mcInnerEstimator mcWitnessF N₂) mcWitnessMeasure := by
    rw [mcWitnessMeasure_def, funext hinner_eq]
    exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ rowMeas) (X := fun _ ↦ rowFn) fun _ ↦ hrowFn_meas
  have hident_inner : ∀ j : ℕ, IdentDistrib (mcInnerEstimator mcWitnessF N₂ j)
      (mcInnerEstimator mcWitnessF N₂ 0) mcWitnessMeasure mcWitnessMeasure := fun j ↦ by
    rw [hinner_eq j, hinner_eq 0]
    refine ⟨(hrowFn_meas.comp (measurable_mcWitness_row j)).aemeasurable,
      (hrowFn_meas.comp (measurable_mcWitness_row 0)).aemeasurable, ?_⟩
    change mcWitnessMeasure.map (rowFn ∘ fun ω : MCWitnessSpace ↦ ω j) =
      mcWitnessMeasure.map (rowFn ∘ fun ω : MCWitnessSpace ↦ ω 0)
    rw [← Measure.map_map hrowFn_meas (measurable_mcWitness_row j),
      ← Measure.map_map hrowFn_meas (measurable_mcWitness_row 0),
      (measurePreserving_mcWitness_row j).map_eq, (measurePreserving_mcWitness_row 0).map_eq]
  have hunb0 : ∫ ω, mcInnerEstimator mcWitnessF N₂ 0 ω ∂mcWitnessMeasure =
      mcTrueFailureProb mcWitnessMeasure mcWitnessZ mcWitnessRho :=
    integral_mcInnerEstimator mcWitnessMeasure hN₂ (measurable_mcWitnessZ 0)
      Measurable.of_discrete (identDistrib_mcWitnessZ 0)
      (fun k _ ↦ (memLp_two_of_binary mcWitnessMeasure (measurable_mcWitnessF 0 k)
        (mcWitnessF_binary 0 k)).integrable one_le_two)
      fun k _ ↦ condExp_mcWitnessF 0 k
  exact tendstoInMeasure_mcOverallEstimator mcWitnessMeasure
    (memLp_two_mcInnerEstimator mcWitnessMeasure (measurable_mcWitnessF 0)
      (mcWitnessF_binary 0) N₂)
    (fun _ _ hne ↦ hiindep.indepFun hne) hident_inner hunb0

/-- Complete non-vacuity theorem simultaneously instantiating every hypothesis and conclusion of
the two-stage Monte Carlo theory on `(MCWitnessSpace, mcWitnessMeasure)`. -/
theorem mcWitness_satisfies_twoStage_theory :
    mcTrueFailureProb mcWitnessMeasure mcWitnessZ mcWitnessRho = 1 / 4 ∧
      (∀ j : ℕ, variance (fun ω ↦ mcWitnessRho (mcWitnessZ j ω)) mcWitnessMeasure = 1 / 16) ∧
      (∀ j k : ℕ,
        mcWitnessMeasure[mcWitnessF j k |
            MeasurableSpace.comap (mcWitnessZ j) inferInstance] =ᵐ[mcWitnessMeasure]
          fun ω ↦ mcWitnessRho (mcWitnessZ j ω)) ∧
      (∀ N₁ N₂ : ℕ, 1 ≤ N₁ → 1 ≤ N₂ →
        ∫ ω, mcOverallEstimator mcWitnessF N₁ N₂ ω ∂mcWitnessMeasure = 1 / 4) ∧
      (∀ j : ℕ, ∀ᵐ ω ∂mcWitnessMeasure,
        Tendsto (fun N₂ : ℕ ↦ mcInnerEstimator mcWitnessF N₂ j ω) atTop
          (𝓝 (mcWitnessRho (mcWitnessZ j ω)))) ∧
      (∀ j : ℕ,
        ¬ TendstoInMeasure mcWitnessMeasure (fun N₂ : ℕ ↦ mcInnerEstimator mcWitnessF N₂ j)
            atTop (fun _ ↦ mcTrueFailureProb mcWitnessMeasure mcWitnessZ mcWitnessRho)) ∧
      (∀ N₂ : ℕ, 1 ≤ N₂ →
        TendstoInMeasure mcWitnessMeasure (fun N₁ : ℕ ↦ mcOverallEstimator mcWitnessF N₁ N₂)
          atTop (fun _ ↦ mcTrueFailureProb mcWitnessMeasure mcWitnessZ mcWitnessRho)) := by
  refine ⟨mcTrueFailureProb_mcWitness, variance_mcWitnessRho, condExp_mcWitnessF, ?_,
    ae_tendsto_mcInnerEstimator_mcWitness, ?_,
    fun _ hN₂ ↦ tendstoInMeasure_mcOverallEstimator_mcWitness hN₂⟩
  · intro N₁ N₂ hN₁ hN₂
    rw [integral_mcOverallEstimator mcWitnessMeasure hN₁ hN₂
      (fun j _ ↦ measurable_mcWitnessZ j) Measurable.of_discrete
      (fun j _ ↦ identDistrib_mcWitnessZ j)
      (fun j _ k _ ↦ (memLp_two_of_binary mcWitnessMeasure (measurable_mcWitnessF j k)
        (mcWitnessF_binary j k)).integrable one_le_two)
      (fun j _ k _ ↦ condExp_mcWitnessF j k), mcTrueFailureProb_mcWitness]
  · intro j
    refine not_tendstoInMeasure_mcInnerEstimator mcWitnessMeasure (measurable_mcWitnessF j)
      (ae_tendsto_mcInnerEstimator_mcWitness j) ?_
    rw [variance_mcWitnessRho j]
    norm_num

end Papers.arxiv_2608_30473

end
