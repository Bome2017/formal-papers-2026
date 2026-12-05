module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keyi Wang, Robert Mieth, Ahmed Aziz Ezzat,
   "From Market Signals to Maintenance Decisions: Grid-Informed Maintenance Optimization in
   Offshore Wind Farms", arXiv:2610.28167 (v1), https://arxiv.org/abs/2610.28167v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Coupling.StochasticOrder
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2610_28167.StylizedModel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Economic Value of Grid Information in Maintenance Scheduling

This module formalizes the stochastic comparison between grid-informed and grid-blind maintenance
scheduling strategies from Section 2.1 (`S:analytical_property`, Proposition 1
`prop:aware_vs_blind`, Eq. `eq:aware_vs_blind`) and Appendix A (`app:proof_aware_blind`) of Wang,
Mieth, and Ezzat (`arXiv:2610.28167v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_28167.isLikelihoodRatioDominated_condPDF_of_revMLR`,
  `Papers.arxiv_2610_28167.isStochasticallyDominated_condPDF_of_revMLR`,
  `Papers.arxiv_2610_28167.condDensityCDF_mono_of_revMLR`: Bayes' rule likelihood-ratio reversal
  for $f_{C \mid V}(\cdot \mid v)$ and conditional first-order stochastic shift of curtailment
  toward lower values at higher revenue.
* `Papers.arxiv_2610_28167.integral_lossFraction_condPDF_mono`,
  `Papers.arxiv_2610_28167.condExpectedLoss_monoOn`: monotonicity of conditional expected loss
  fraction $\mathbb{E}[q(C) \mid V = v]$ and conditional expected maintenance loss
  $h(v) = v\,\mathbb{E}[q(C) \mid V = v]$ on nonnegative revenues.
* `Papers.arxiv_2610_28167.expected_loss_blind_eq_single_day`,
  `Papers.arxiv_2610_28167.condExp_maintenanceLoss_single_ae_eq`,
  `Papers.arxiv_2610_28167.condExp_maintenanceLoss_informed_ae_eq`,
  `Papers.arxiv_2610_28167.expected_loss_informed_eq_integral_orderStatistic`,
  `Papers.arxiv_2610_28167.expected_loss_single_eq_integral_condExpectedLoss`: conditioning
  identities for grid-blind and grid-informed expected maintenance losses.
* `Papers.arxiv_2610_28167.expected_loss_informed_le_blind`,
  `Papers.arxiv_2610_28167.expected_loss_informed_le_blind_of_antitoneOn_div`,
  `Papers.arxiv_2610_28167.expected_loss_minRevenueDay_le_fixedDay`: economic value of grid
  information ($\mathbb{E}[\Delta V^{\mathrm{I}}] \le \mathbb{E}[\Delta V^{\mathrm{B}}]$) under
  reverse monotone likelihood ratio and common-support ratio monotonicity.
* `Papers.arxiv_2610_28167.exists_nontrivial_gridInfo_witness`: non-degenerate two-day
  linear-tilt joint satisfiability witness on a genuine product probability space.

## Source correspondence

* `IISE_Transactions_Latex_Template.tex` (`arXiv:2610.28167v1`):
  - `\label{prop:aware_vs_blind}`, `\label{eq:aware_vs_blind}`:
    `expected_loss_informed_le_blind`, `expected_loss_informed_le_blind_of_antitoneOn_div`,
    `expected_loss_minRevenueDay_le_fixedDay`, `exists_nontrivial_gridInfo_witness`.
  - `\label{app:proof_aware_blind}`: `isLikelihoodRatioDominated_condPDF_of_revMLR`,
    `isStochasticallyDominated_condPDF_of_revMLR`, `condDensityCDF_mono_of_revMLR`,
    `integral_lossFraction_condPDF_mono`, `condExpectedLoss_monoOn`,
    `expected_loss_blind_eq_single_day`, `condExp_maintenanceLoss_single_ae_eq`,
    `condExp_maintenanceLoss_informed_ae_eq`, `expected_loss_informed_eq_integral_orderStatistic`,
    `expected_loss_single_eq_integral_condExpectedLoss`.

## Formalization Notes

See `README.md#formalization-notes` for the support-domain repair in Proposition 1
(`prop:aware_vs_blind`): restricting monotonicity of $f_{V \mid C}(v \mid c_2) / f_{V \mid C}(v \mid
c_1)$ solely to the support of $f_{V \mid C}(\cdot \mid c_1)$ permits $f_{V \mid C}(\cdot \mid c_2)$
to place mass strictly above that support; `expected_loss_informed_le_blind` states the sharp
cross-product (`IsLikelihoodRatioDominated`) condition, and
`expected_loss_informed_le_blind_of_antitoneOn_div` gives the common-support ratio corollary.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter TauCeti
open scoped ENNReal Topology BigOperators

namespace Papers.arxiv_2610_28167

/-! ### Bayes' Rule Likelihood-Ratio Reversal and Conditional Stochastic Dominance -/

section BayesMLRReversal

private lemma jointDensity_nonneg_of_revMLR {fC : ℝ → ℝ} {fVC : ℝ → ℝ → ℝ}
    (hfC_nn : ∀ c, 0 ≤ fC c) (hfC_supp : ∀ c ∉ Icc (0 : ℝ) 1, fC c = 0)
    (hMLR : ∀ ⦃c₁ c₂ : ℝ⦄, c₁ ∈ Icc (0 : ℝ) 1 → c₂ ∈ Icc (0 : ℝ) 1 → c₁ ≤ c₂ →
      IsLikelihoodRatioDominated (fun v ↦ fVC v c₂) (fun v ↦ fVC v c₁))
    (c v : ℝ) : 0 ≤ jointDensity fC fVC c v := by
  rw [jointDensity_def]
  by_cases hc : c ∈ Icc (0 : ℝ) 1
  · exact mul_nonneg (hfC_nn c) ((hMLR hc hc le_rfl).nonneg_left v)
  · rw [hfC_supp c hc, zero_mul]

private lemma measurable_condPDF_of_measurable {g : ℝ → ℝ → ℝ} {v : ℝ}
    (hmeas : Measurable (g v)) (hint : Integrable (g v) volume) (hpos : 0 < ∫ c, g v c) :
    Measurable (condPDF g v) := by
  have heq : condPDF g v = fun c ↦ g v c / ∫ t, g v t :=
    funext (condPDF_of_integrable_of_integral_ne_zero hint hpos.ne')
  rw [heq]
  exact hmeas.div_const _

private lemma isProbabilityMeasure_withDensity_condPDF {g : ℝ → ℝ → ℝ} {v : ℝ}
    (hnn : ∀ c, 0 ≤ g v c) (hint : Integrable (g v) volume) (hpos : 0 < ∫ c, g v c) :
    IsProbabilityMeasure (volume.withDensity fun c ↦ ENNReal.ofReal (condPDF g v c)) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hpdf_int : Integrable (condPDF g v) volume := integrable_condPDF hint
  have hpdf_nn : ∀ c, 0 ≤ condPDF g v c := condPDF_nonneg hnn
  rw [← ofReal_integral_eq_lintegral_ofReal hpdf_int (Filter.Eventually.of_forall hpdf_nn),
    integral_condPDF_eq_one hint hpos, ENNReal.ofReal_one]

/-- Under a nonnegative curtailment marginal density supported on $[0, 1]$ and reverse likelihood-
ratio ordering of $f_{V \mid C}(\cdot \mid c)$ across $c \in [0, 1]$, Bayes' rule reverses the
ordering so that for $v_1 \le v_2$, the conditional curtailment density $f_{C \mid V}(\cdot \mid
v_2)$ is likelihood-ratio dominated by $f_{C \mid V}(\cdot \mid v_1)$. -/
theorem isLikelihoodRatioDominated_condPDF_of_revMLR {fC : ℝ → ℝ} {fVC : ℝ → ℝ → ℝ}
    (hfC_nn : ∀ c, 0 ≤ fC c) (hfC_supp : ∀ c ∉ Icc (0 : ℝ) 1, fC c = 0)
    (hMLR : ∀ ⦃c₁ c₂ : ℝ⦄, c₁ ∈ Icc (0 : ℝ) 1 → c₂ ∈ Icc (0 : ℝ) 1 → c₁ ≤ c₂ →
      IsLikelihoodRatioDominated (fun v ↦ fVC v c₂) (fun v ↦ fVC v c₁))
    {v₁ v₂ : ℝ} (hv : v₁ ≤ v₂)
    (hint₁ : Integrable (fun c ↦ jointDensity fC fVC c v₁) volume)
    (hpos₁ : 0 < ∫ c, jointDensity fC fVC c v₁)
    (hint₂ : Integrable (fun c ↦ jointDensity fC fVC c v₂) volume)
    (hpos₂ : 0 < ∫ c, jointDensity fC fVC c v₂) :
    IsLikelihoodRatioDominated
      (condPDF (fun v c ↦ jointDensity fC fVC c v) v₂)
      (condPDF (fun v c ↦ jointDensity fC fVC c v) v₁) := by
  have hnn : ∀ c v, 0 ≤ jointDensity fC fVC c v :=
    jointDensity_nonneg_of_revMLR hfC_nn hfC_supp hMLR
  refine isLikelihoodRatioDominated_iff.2
    ⟨condPDF_nonneg (fun c ↦ hnn c v₂), condPDF_nonneg (fun c ↦ hnn c v₁), fun c₁ c₂ hc ↦ ?_⟩
  rw [condPDF_of_integrable_of_integral_ne_zero hint₂ hpos₂.ne' c₂,
    condPDF_of_integrable_of_integral_ne_zero hint₁ hpos₁.ne' c₁,
    condPDF_of_integrable_of_integral_ne_zero hint₂ hpos₂.ne' c₁,
    condPDF_of_integrable_of_integral_ne_zero hint₁ hpos₁.ne' c₂,
    jointDensity_def fC fVC c₂ v₂, jointDensity_def fC fVC c₁ v₁,
    jointDensity_def fC fVC c₁ v₂, jointDensity_def fC fVC c₂ v₁,
    div_mul_div_comm, div_mul_div_comm]
  refine div_le_div_of_nonneg_right ?_ (mul_pos hpos₂ hpos₁).le
  by_cases hc₁ : c₁ ∈ Icc (0 : ℝ) 1
  · by_cases hc₂ : c₂ ∈ Icc (0 : ℝ) 1
    · have hcross := (hMLR hc₁ hc₂ hc).mul_le_mul hv
      have hfc : 0 ≤ fC c₁ * fC c₂ := mul_nonneg (hfC_nn c₁) (hfC_nn c₂)
      have hmul := mul_le_mul_of_nonneg_left hcross hfc
      linarith
    · simp [hfC_supp c₂ hc₂]
  · simp [hfC_supp c₁ hc₁]

/-- Under reverse likelihood-ratio ordering of $f_{V \mid C}(\cdot \mid c)$ on $[0, 1]$, increasing
revenue from $v_1$ to $v_2$ shifts the conditional curtailment distribution downward in first-order
stochastic dominance. -/
theorem isStochasticallyDominated_condPDF_of_revMLR {fC : ℝ → ℝ} {fVC : ℝ → ℝ → ℝ}
    (hfC_nn : ∀ c, 0 ≤ fC c) (hfC_supp : ∀ c ∉ Icc (0 : ℝ) 1, fC c = 0)
    (hMLR : ∀ ⦃c₁ c₂ : ℝ⦄, c₁ ∈ Icc (0 : ℝ) 1 → c₂ ∈ Icc (0 : ℝ) 1 → c₁ ≤ c₂ →
      IsLikelihoodRatioDominated (fun v ↦ fVC v c₂) (fun v ↦ fVC v c₁))
    {v₁ v₂ : ℝ} (hv : v₁ ≤ v₂)
    (hmeas₁ : Measurable fun c ↦ jointDensity fC fVC c v₁)
    (hint₁ : Integrable (fun c ↦ jointDensity fC fVC c v₁) volume)
    (hpos₁ : 0 < ∫ c, jointDensity fC fVC c v₁)
    (hmeas₂ : Measurable fun c ↦ jointDensity fC fVC c v₂)
    (hint₂ : Integrable (fun c ↦ jointDensity fC fVC c v₂) volume)
    (hpos₂ : 0 < ∫ c, jointDensity fC fVC c v₂) :
    IsStochasticallyDominated
      (volume.withDensity fun c ↦
        ENNReal.ofReal (condPDF (fun v c' ↦ jointDensity fC fVC c' v) v₂ c))
      (volume.withDensity fun c ↦
        ENNReal.ofReal (condPDF (fun v c' ↦ jointDensity fC fVC c' v) v₁ c)) := by
  have hnn : ∀ c v, 0 ≤ jointDensity fC fVC c v :=
    jointDensity_nonneg_of_revMLR hfC_nn hfC_supp hMLR
  let _ : IsProbabilityMeasure (volume.withDensity fun c ↦
      ENNReal.ofReal (condPDF (fun v c' ↦ jointDensity fC fVC c' v) v₂ c)) :=
    isProbabilityMeasure_withDensity_condPDF (fun c ↦ hnn c v₂) hint₂ hpos₂
  let _ : IsProbabilityMeasure (volume.withDensity fun c ↦
      ENNReal.ofReal (condPDF (fun v c' ↦ jointDensity fC fVC c' v) v₁ c)) :=
    isProbabilityMeasure_withDensity_condPDF (fun c ↦ hnn c v₁) hint₁ hpos₁
  exact (isLikelihoodRatioDominated_condPDF_of_revMLR hfC_nn hfC_supp hMLR hv
    hint₁ hpos₁ hint₂ hpos₂).isStochasticallyDominated_volume_withDensity
      (measurable_condPDF_of_measurable hmeas₂ hint₂ hpos₂)
      (measurable_condPDF_of_measurable hmeas₁ hint₁ hpos₁)

/-- Under reverse likelihood-ratio ordering of $f_{V \mid C}(\cdot \mid c)$ on $[0, 1]$, the
conditional cumulative distribution function of curtailment satisfies
$\Pr(C \le c \mid V = v_1) \le \Pr(C \le c \mid V = v_2)$ whenever $v_1 \le v_2$. -/
theorem condDensityCDF_mono_of_revMLR {fC : ℝ → ℝ} {fVC : ℝ → ℝ → ℝ}
    (hfC_nn : ∀ c, 0 ≤ fC c) (hfC_supp : ∀ c ∉ Icc (0 : ℝ) 1, fC c = 0)
    (hMLR : ∀ ⦃c₁ c₂ : ℝ⦄, c₁ ∈ Icc (0 : ℝ) 1 → c₂ ∈ Icc (0 : ℝ) 1 → c₁ ≤ c₂ →
      IsLikelihoodRatioDominated (fun v ↦ fVC v c₂) (fun v ↦ fVC v c₁))
    {v₁ v₂ : ℝ} (hv : v₁ ≤ v₂)
    (hmeas₁ : Measurable fun c ↦ jointDensity fC fVC c v₁)
    (hint₁ : Integrable (fun c ↦ jointDensity fC fVC c v₁) volume)
    (hpos₁ : 0 < ∫ c, jointDensity fC fVC c v₁)
    (hmeas₂ : Measurable fun c ↦ jointDensity fC fVC c v₂)
    (hint₂ : Integrable (fun c ↦ jointDensity fC fVC c v₂) volume)
    (hpos₂ : 0 < ∫ c, jointDensity fC fVC c v₂) (c : ℝ) :
    condDensityCDF (fun v c' ↦ jointDensity fC fVC c' v) v₁ c ≤
      condDensityCDF (fun v c' ↦ jointDensity fC fVC c' v) v₂ c := by
  have hnn : ∀ c' v, 0 ≤ jointDensity fC fVC c' v :=
    jointDensity_nonneg_of_revMLR hfC_nn hfC_supp hMLR
  set gSwap : ℝ → ℝ → ℝ := fun v c' ↦ jointDensity fC fVC c' v
  set μ₁ : Measure ℝ := volume.withDensity fun c' ↦ ENNReal.ofReal (condPDF gSwap v₁ c')
  set μ₂ : Measure ℝ := volume.withDensity fun c' ↦ ENNReal.ofReal (condPDF gSwap v₂ c')
  let _ : IsProbabilityMeasure μ₁ :=
    isProbabilityMeasure_withDensity_condPDF (fun c' ↦ hnn c' v₁) hint₁ hpos₁
  let _ : IsProbabilityMeasure μ₂ :=
    isProbabilityMeasure_withDensity_condPDF (fun c' ↦ hnn c' v₂) hint₂ hpos₂
  have hdom : IsStochasticallyDominated μ₂ μ₁ :=
    isStochasticallyDominated_condPDF_of_revMLR hfC_nn hfC_supp hMLR hv
      hmeas₁ hint₁ hpos₁ hmeas₂ hint₂ hpos₂
  have hcdf_le : cdf μ₁ c ≤ cdf μ₂ c := (isStochasticallyDominated_iff_cdf_le μ₂ μ₁).1 hdom c
  have hcdf_eq : ∀ (v : ℝ) (hnn_v : ∀ c', 0 ≤ gSwap v c') (hint_v : Integrable (gSwap v) volume)
      (hpos_v : 0 < ∫ c', gSwap v c'),
      cdf (volume.withDensity fun c' ↦ ENNReal.ofReal (condPDF gSwap v c')) c =
        condDensityCDF gSwap v c := by
    intro v hnn_v hint_v hpos_v
    have hpdf_int : Integrable (condPDF gSwap v) volume := integrable_condPDF hint_v
    have hpdf_nn : ∀ c', 0 ≤ condPDF gSwap v c' := condPDF_nonneg hnn_v
    let _ : IsProbabilityMeasure
        (volume.withDensity fun c' ↦ ENNReal.ofReal (condPDF gSwap v c')) :=
      isProbabilityMeasure_withDensity_condPDF hnn_v hint_v hpos_v
    rw [cdf_eq_real, measureReal_def, withDensity_apply _ measurableSet_Iic,
      ← ofReal_integral_eq_lintegral_ofReal hpdf_int.integrableOn
        (Filter.Eventually.of_forall hpdf_nn),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic fun x _ ↦ hpdf_nn x),
      condDensityCDF_apply]
  rwa [hcdf_eq v₁ (fun c' ↦ hnn c' v₁) hint₁ hpos₁,
    hcdf_eq v₂ (fun c' ↦ hnn c' v₂) hint₂ hpos₂] at hcdf_le

/-- Because the curtailment loss fraction $q(c)$ is nonincreasing and bounded in $[0, 1]$,
conditional stochastic shift of curtailment toward lower values at higher revenue implies that
$\int q(c)\,f_{C \mid V}(c \mid v)\,dc$ is nondecreasing in $v$. -/
theorem integral_lossFraction_condPDF_mono {pNom deltaG : ℝ} (hp : 0 < pNom) (hG : deltaG ≤ pNom)
    {fC : ℝ → ℝ} {fVC : ℝ → ℝ → ℝ}
    (hfC_nn : ∀ c, 0 ≤ fC c) (hfC_supp : ∀ c ∉ Icc (0 : ℝ) 1, fC c = 0)
    (hMLR : ∀ ⦃c₁ c₂ : ℝ⦄, c₁ ∈ Icc (0 : ℝ) 1 → c₂ ∈ Icc (0 : ℝ) 1 → c₁ ≤ c₂ →
      IsLikelihoodRatioDominated (fun v ↦ fVC v c₂) (fun v ↦ fVC v c₁))
    {v₁ v₂ : ℝ} (hv : v₁ ≤ v₂)
    (hmeas₁ : Measurable fun c ↦ jointDensity fC fVC c v₁)
    (hint₁ : Integrable (fun c ↦ jointDensity fC fVC c v₁) volume)
    (hpos₁ : 0 < ∫ c, jointDensity fC fVC c v₁)
    (hmeas₂ : Measurable fun c ↦ jointDensity fC fVC c v₂)
    (hint₂ : Integrable (fun c ↦ jointDensity fC fVC c v₂) volume)
    (hpos₂ : 0 < ∫ c, jointDensity fC fVC c v₂) :
    ∫ c, lossFraction pNom deltaG c * condPDF (fun v c' ↦ jointDensity fC fVC c' v) v₁ c ≤
      ∫ c, lossFraction pNom deltaG c * condPDF (fun v c' ↦ jointDensity fC fVC c' v) v₂ c := by
  have hnn : ∀ c v, 0 ≤ jointDensity fC fVC c v :=
    jointDensity_nonneg_of_revMLR hfC_nn hfC_supp hMLR
  set gSwap : ℝ → ℝ → ℝ := fun v c' ↦ jointDensity fC fVC c' v
  set μ₁ : Measure ℝ := volume.withDensity fun c' ↦ ENNReal.ofReal (condPDF gSwap v₁ c')
  set μ₂ : Measure ℝ := volume.withDensity fun c' ↦ ENNReal.ofReal (condPDF gSwap v₂ c')
  let _ : IsProbabilityMeasure μ₁ :=
    isProbabilityMeasure_withDensity_condPDF (fun c' ↦ hnn c' v₁) hint₁ hpos₁
  let _ : IsProbabilityMeasure μ₂ :=
    isProbabilityMeasure_withDensity_condPDF (fun c' ↦ hnn c' v₂) hint₂ hpos₂
  have hdom : IsStochasticallyDominated μ₂ μ₁ :=
    isStochasticallyDominated_condPDF_of_revMLR hfC_nn hfC_supp hMLR hv
      hmeas₁ hint₁ hpos₁ hmeas₂ hint₂ hpos₂
  have hq_meas : Measurable (lossFraction pNom deltaG) := measurable_lossFraction pNom deltaG
  have hq_int : ∀ m : Measure ℝ, IsProbabilityMeasure m →
      Integrable (lossFraction pNom deltaG) m := fun m _ ↦ by
    refine (integrable_const (1 : ℝ)).mono' hq_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun c ↦ ?_)
    rw [Real.norm_of_nonneg (lossFraction_nonneg pNom deltaG c)]
    exact lossFraction_le_one hp hG c
  have hle := hdom.integral_le_of_antitone (antitone_lossFraction hp hG) hq_meas
    (hq_int μ₂ inferInstance) (hq_int μ₁ inferInstance)
  have hint_eq : ∀ (v : ℝ) (hmeas_v : Measurable (gSwap v)) (hnn_v : ∀ c', 0 ≤ gSwap v c')
      (hint_v : Integrable (gSwap v) volume) (hpos_v : 0 < ∫ c', gSwap v c'),
      (∫ c, lossFraction pNom deltaG c
        ∂(volume.withDensity fun c' ↦ ENNReal.ofReal (condPDF gSwap v c'))) =
        ∫ c, lossFraction pNom deltaG c * condPDF gSwap v c := by
    intro v hmeas_v hnn_v hint_v hpos_v
    have hpdf_meas := measurable_condPDF_of_measurable hmeas_v hint_v hpos_v
    rw [integral_withDensity_eq_integral_toReal_smul hpdf_meas.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun c ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (condPDF_nonneg hnn_v c), smul_eq_mul, mul_comm]
  rwa [hint_eq v₁ hmeas₁ (fun c' ↦ hnn c' v₁) hint₁ hpos₁,
    hint_eq v₂ hmeas₂ (fun c' ↦ hnn c' v₂) hint₂ hpos₂] at hle

/-- On nonnegative revenues $0 \le v_1 \le v_2$ with positive marginal densities, the conditional
expected maintenance loss $h(v) = v\,\mathbb{E}[q(C) \mid V = v]$ is nondecreasing. -/
theorem condExpectedLoss_monoOn {pNom deltaG : ℝ} (hp : 0 < pNom) (hG : deltaG ≤ pNom)
    {fC : ℝ → ℝ} {fVC : ℝ → ℝ → ℝ}
    (hfC_nn : ∀ c, 0 ≤ fC c) (hfC_supp : ∀ c ∉ Icc (0 : ℝ) 1, fC c = 0)
    (hMLR : ∀ ⦃c₁ c₂ : ℝ⦄, c₁ ∈ Icc (0 : ℝ) 1 → c₂ ∈ Icc (0 : ℝ) 1 → c₁ ≤ c₂ →
      IsLikelihoodRatioDominated (fun v ↦ fVC v c₂) (fun v ↦ fVC v c₁))
    {v₁ v₂ : ℝ} (hv₁ : 0 ≤ v₁) (hv : v₁ ≤ v₂)
    (hmeas₁ : Measurable fun c ↦ jointDensity fC fVC c v₁)
    (hint₁ : Integrable (fun c ↦ jointDensity fC fVC c v₁) volume)
    (hpos₁ : 0 < ∫ c, jointDensity fC fVC c v₁)
    (hmeas₂ : Measurable fun c ↦ jointDensity fC fVC c v₂)
    (hint₂ : Integrable (fun c ↦ jointDensity fC fVC c v₂) volume)
    (hpos₂ : 0 < ∫ c, jointDensity fC fVC c v₂) :
    condExpectedLoss pNom deltaG (jointDensity fC fVC) v₁ ≤
      condExpectedLoss pNom deltaG (jointDensity fC fVC) v₂ := by
  rw [condExpectedLoss_def, condExpectedLoss_def]
  have hnn : ∀ c v, 0 ≤ jointDensity fC fVC c v :=
    jointDensity_nonneg_of_revMLR hfC_nn hfC_supp hMLR
  have hI_nn : 0 ≤ ∫ c, lossFraction pNom deltaG c *
      condPDF (fun v c' ↦ jointDensity fC fVC c' v) v₁ c :=
    integral_nonneg fun c ↦ mul_nonneg (lossFraction_nonneg pNom deltaG c)
      (condPDF_nonneg (fun c' ↦ hnn c' v₁) c)
  have hI_le := integral_lossFraction_condPDF_mono hp hG hfC_nn hfC_supp hMLR hv
    hmeas₁ hint₁ hpos₁ hmeas₂ hint₂ hpos₂
  exact mul_le_mul hv hI_le hI_nn (hv₁.trans hv)

end BayesMLRReversal

/-! ### Conditioning Identities for Grid-Blind and Grid-Informed Strategies -/

section ConditioningIdentities

private lemma measurable_uncurry_maintenanceLoss (pNom deltaG : ℝ) :
    Measurable fun p : ℝ × ℝ ↦ maintenanceLoss pNom deltaG p.1 p.2 := by
  have heq : (fun p : ℝ × ℝ ↦ maintenanceLoss pNom deltaG p.1 p.2) =
      fun p : ℝ × ℝ ↦ p.2 * max (deltaG - p.1 * pNom) 0 :=
    funext fun p ↦ maintenanceLoss_eq_posPart pNom deltaG p.1 p.2
  rw [heq]
  exact measurable_snd.mul
    ((measurable_const.sub (measurable_fst.mul measurable_const)).max measurable_const)

/-- Under identically distributed daily curtailment-price pairs and an independent grid-blind day
selector $d^{\mathrm{B}}$, the expected maintenance-induced revenue loss equals that of day $0$. -/
theorem expected_loss_blind_eq_single_day {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℕ} [NeZero N] {pNom deltaG : ℝ}
    {C K : Fin N → Ω → ℝ} {dB : Ω → Fin N}
    (hC_meas : ∀ d, Measurable (C d)) (hK_meas : ∀ d, Measurable (K d))
    (hId : ∀ d, IdentDistrib (fun ω ↦ (C d ω, K d ω)) (fun ω ↦ (C 0 ω, K 0 ω)) P P)
    (hdB_meas : Measurable dB)
    (hdB_indep : IndepFun dB (fun ω d ↦ (C d ω, K d ω)) P)
    (hInt : Integrable (fun ω ↦ maintenanceLoss pNom deltaG (C 0 ω) (K 0 ω)) P) :
    ∫ ω, maintenanceLoss pNom deltaG (C (dB ω) ω) (K (dB ω) ω) ∂P =
      ∫ ω, maintenanceLoss pNom deltaG (C 0 ω) (K 0 ω) ∂P := by
  let L : Fin N → Ω → ℝ := fun d ω ↦ maintenanceLoss pNom deltaG (C d ω) (K d ω)
  have hψ : Measurable fun p : ℝ × ℝ ↦ maintenanceLoss pNom deltaG p.1 p.2 :=
    measurable_uncurry_maintenanceLoss pNom deltaG
  have hL_id : ∀ d, IdentDistrib (L d) (L 0) P P := fun d ↦ (hId d).comp hψ
  have hL_int : ∀ d, Integrable (L d) P := fun d ↦ (hL_id d).integrable_iff.2 hInt
  have hL_meas : ∀ d, Measurable (L d) := fun d ↦ hψ.comp ((hC_meas d).prodMk (hK_meas d))
  have hsum_eq : (fun ω ↦ maintenanceLoss pNom deltaG (C (dB ω) ω) (K (dB ω) ω)) =
      fun ω ↦ ∑ d : Fin N, (dB ⁻¹' {d}).indicator (L d) ω := by
    ext ω
    rw [Finset.sum_eq_single (dB ω)]
    · simp [L]
    · intro d _ hd
      exact indicator_of_notMem (by simp [Ne.symm hd]) _
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  rw [hsum_eq, integral_finsetSum _ fun d _ ↦
    (hL_int d).indicator (hdB_meas (measurableSet_singleton d))]
  have hterm : ∀ d : Fin N,
      ∫ ω, (dB ⁻¹' {d}).indicator (L d) ω ∂P = P.real (dB ⁻¹' {d}) * ∫ ω, L 0 ω ∂P := by
    intro d
    have hmul : ∀ ω, (dB ⁻¹' {d}).indicator (L d) ω =
        (({d} : Set (Fin N)).indicator (1 : Fin N → ℝ) ∘ dB) ω * L d ω := fun ω ↦ by
      by_cases h : dB ω = d <;> simp [h]
    have hind : IndepFun (({d} : Set (Fin N)).indicator (1 : Fin N → ℝ) ∘ dB) (L d) P :=
      hdB_indep.comp (measurable_one.indicator (measurableSet_singleton d))
        (hψ.comp (measurable_pi_apply d))
    simp_rw [hmul]
    rw [hind.integral_fun_mul_eq_mul_integral
      ((measurable_one.indicator (measurableSet_singleton d)).comp hdB_meas).aestronglyMeasurable
      (hL_meas d).aestronglyMeasurable, (hL_id d).integral_eq]
    congr 1
    have hind_pre : (({d} : Set (Fin N)).indicator (1 : Fin N → ℝ) ∘ dB) =
        (dB ⁻¹' {d}).indicator (1 : Ω → ℝ) := rfl
    rw [hind_pre, integral_indicator_one (hdB_meas (measurableSet_singleton d))]
  simp_rw [hterm, ← Finset.sum_mul]
  have hprob_sum : ∑ d : Fin N, P.real (dB ⁻¹' {d}) = 1 := by
    rw [← measureReal_biUnion_finset
      (fun i _ j _ hij ↦ Disjoint.preimage dB (disjoint_singleton.2 hij))
      (fun d _ ↦ hdB_meas (measurableSet_singleton d))]
    have hunion : (⋃ d ∈ (Finset.univ : Finset (Fin N)), dB ⁻¹' {d}) = univ := by
      ext ω; simp
    rw [hunion, probReal_univ]
  rw [hprob_sum, one_mul]

/-- Conditioning $\Delta V_d = V_d q(C_d)$ on daily revenue $V_d$ yields
$P[\Delta V_d \mid \sigma(V_d)] =^{\mathrm{ae}} h(V_d)$. -/
theorem condExp_maintenanceLoss_single_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℕ} {pNom deltaG : ℝ} (hp : 0 < pNom) (hG : deltaG ≤ pNom)
    {C K : Fin N → Ω → ℝ} {g : ℝ → ℝ → ℝ} (d : Fin N)
    (hPDF : HasBivariatePDF (C d) (fun ω ↦ dailyRevenue pNom (C d ω) (K d ω)) P g)
    (hInt : Integrable (fun ω ↦ maintenanceLoss pNom deltaG (C d ω) (K d ω)) P) :
    P[fun ω ↦ maintenanceLoss pNom deltaG (C d ω) (K d ω) |
        MeasurableSpace.comap (fun ω ↦ dailyRevenue pNom (C d ω) (K d ω)) inferInstance]
      =ᵐ[P] fun ω ↦ condExpectedLoss pNom deltaG g (dailyRevenue pNom (C d ω) (K d ω)) := by
  let Vd : Ω → ℝ := fun ω ↦ dailyRevenue pNom (C d ω) (K d ω)
  let Qd : Ω → ℝ := lossFraction pNom deltaG ∘ C d
  have hQd_meas : Measurable Qd := (measurable_lossFraction pNom deltaG).comp hPDF.measurable_left
  have hQd_int : Integrable Qd P := by
    refine (integrable_const (1 : ℝ)).mono' hQd_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Qd, Function.comp_apply]
    rw [Real.norm_of_nonneg (lossFraction_nonneg pNom deltaG (C d ω))]
    exact lossFraction_le_one hp hG (C d ω)
  have hfac : (fun ω ↦ maintenanceLoss pNom deltaG (C d ω) (K d ω)) = Vd * Qd :=
    funext fun ω ↦ maintenanceLoss_eq_dailyRevenue_mul_lossFraction hp hG (C d ω) (K d ω)
  have hVd_sm : StronglyMeasurable[MeasurableSpace.comap Vd inferInstance] Vd :=
    (@Measurable.of_comap_le Ω ℝ (MeasurableSpace.comap Vd inferInstance) _ Vd
      le_rfl).stronglyMeasurable
  have hpull : P[Vd * Qd | MeasurableSpace.comap Vd inferInstance] =ᵐ[P]
      Vd * P[Qd | MeasurableSpace.comap Vd inferInstance] :=
    condExp_mul_of_stronglyMeasurable_left hVd_sm (hfac ▸ hInt) hQd_int
  have hce_Q := hPDF.swap.condExp_comp_ae_eq_integral_condPDF
    (measurable_lossFraction pNom deltaG) hQd_int
  rw [hfac]
  filter_upwards [hpull, hce_Q] with ω h1 h2
  simp only [Pi.mul_apply, Vd] at h1
  rw [h1, h2, condExpectedLoss_def]

/-- Expected single-day maintenance loss equals $\mathbb{E}[h(V_d)]$ by the law of total
expectation. -/
theorem expected_loss_single_eq_integral_condExpectedLoss {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ} {pNom deltaG : ℝ}
    (hp : 0 < pNom) (hG : deltaG ≤ pNom) {C K : Fin N → Ω → ℝ} {g : ℝ → ℝ → ℝ} (d : Fin N)
    (hPDF : HasBivariatePDF (C d) (fun ω ↦ dailyRevenue pNom (C d ω) (K d ω)) P g)
    (hInt : Integrable (fun ω ↦ maintenanceLoss pNom deltaG (C d ω) (K d ω)) P) :
    ∫ ω, maintenanceLoss pNom deltaG (C d ω) (K d ω) ∂P =
      ∫ ω, condExpectedLoss pNom deltaG g (dailyRevenue pNom (C d ω) (K d ω)) ∂P := by
  have hm : MeasurableSpace.comap (fun ω ↦ dailyRevenue pNom (C d ω) (K d ω)) inferInstance ≤
      ‹MeasurableSpace Ω› := hPDF.measurable_right.comap_le
  rw [← integral_condExp hm]
  exact integral_congr_ae (condExp_maintenanceLoss_single_ae_eq hp hG d hPDF hInt)

private lemma condExp_comap_prod_indep_ae_eq {Ω γ : Type*} [mΩ : MeasurableSpace Ω]
    [mγ : MeasurableSpace γ] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} {Z : Ω → γ} {f : ℝ × ℝ → ℝ}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z) (hf : Measurable f)
    (hind : IndepFun (fun ω ↦ (X ω, Y ω)) Z P)
    (hInt : Integrable (fun ω ↦ f (X ω, Y ω)) P) :
    P[fun ω ↦ f (X ω, Y ω) | MeasurableSpace.comap (fun ω ↦ (Y ω, Z ω)) inferInstance] =ᵐ[P]
      P[fun ω ↦ f (X ω, Y ω) | MeasurableSpace.comap Y inferInstance] := by
  let F : Ω → ℝ := fun ω ↦ f (X ω, Y ω)
  let YZ : Ω → ℝ × γ := fun ω ↦ (Y ω, Z ω)
  let XY : Ω → ℝ × ℝ := fun ω ↦ (X ω, Y ω)
  have hmY_le_YZ : MeasurableSpace.comap Y inferInstance ≤
      MeasurableSpace.comap YZ inferInstance := by
    rintro s ⟨A, hA, rfl⟩
    exact ⟨A ×ˢ univ, hA.prod MeasurableSet.univ, by ext ω; simp [YZ]⟩
  have hmY_le_XY : MeasurableSpace.comap Y inferInstance ≤
      MeasurableSpace.comap XY inferInstance := by
    rintro s ⟨A, hA, rfl⟩
    exact ⟨univ ×ˢ A, MeasurableSet.univ.prod hA, by ext ω; simp [XY]⟩
  have hmYZ_le : MeasurableSpace.comap YZ inferInstance ≤ mΩ := (hY.prodMk hZ).comap_le
  have hmY_le : MeasurableSpace.comap Y inferInstance ≤ mΩ := hY.comap_le
  have hmXY_le : MeasurableSpace.comap XY inferInstance ≤ mΩ := (hX.prodMk hY).comap_le
  have hmZ_le : MeasurableSpace.comap Z mγ ≤ mΩ := hZ.comap_le
  have hind_m : Indep (MeasurableSpace.comap XY inferInstance) (MeasurableSpace.comap Z mγ) P :=
    (IndepFun_iff_Indep XY Z P).1 hind
  let g : Ω → ℝ := P[F | MeasurableSpace.comap Y inferInstance]
  have hg_meas_mY : Measurable[MeasurableSpace.comap Y inferInstance] g :=
    (stronglyMeasurable_condExp (m := MeasurableSpace.comap Y inferInstance)).measurable
  have hg_meas_mXY : Measurable[MeasurableSpace.comap XY inferInstance] g :=
    hg_meas_mY.mono hmY_le_XY le_rfl
  have hF_meas_mXY : Measurable[MeasurableSpace.comap XY inferInstance] F :=
    hf.comp (@Measurable.of_comap_le Ω (ℝ × ℝ) (MeasurableSpace.comap XY inferInstance) _ XY le_rfl)
  have hg_int : Integrable g P := integrable_condExp
  have hrect_mul : ∀ {H : Ω → ℝ},
      Measurable[MeasurableSpace.comap XY inferInstance] H → ∀ {A : Set ℝ} {B : Set γ},
      MeasurableSet A → MeasurableSet B →
      ∫ ω in YZ ⁻¹' (A ×ˢ B), H ω ∂P = (∫ ω in Y ⁻¹' A, H ω ∂P) * P.real (Z ⁻¹' B) := by
    intro H hH A B hA hB
    have hsA_mY : MeasurableSet[MeasurableSpace.comap Y inferInstance] (Y ⁻¹' A) := ⟨A, hA, rfl⟩
    have hsA_mXY : MeasurableSet[MeasurableSpace.comap XY inferInstance] (Y ⁻¹' A) :=
      hmY_le_XY _ hsA_mY
    have hsB_mZ : MeasurableSet[MeasurableSpace.comap Z mγ] (Z ⁻¹' B) := ⟨B, hB, rfl⟩
    have hpre : YZ ⁻¹' (A ×ˢ B) = (Y ⁻¹' A) ∩ (Z ⁻¹' B) := rfl
    have h1_mXY : Measurable[MeasurableSpace.comap XY inferInstance] ((Y ⁻¹' A).indicator H) :=
      Measurable.indicator hH hsA_mXY
    have h2_mZ : Measurable[MeasurableSpace.comap Z mγ] ((Z ⁻¹' B).indicator (1 : Ω → ℝ)) := by
      have hcomp : (Z ⁻¹' B).indicator (1 : Ω → ℝ) = B.indicator (1 : γ → ℝ) ∘ Z := rfl
      rw [hcomp]
      exact (measurable_one.indicator hB).comp
        (@Measurable.of_comap_le Ω γ (MeasurableSpace.comap Z mγ) mγ Z le_rfl)
    have hind_H : IndepFun ((Y ⁻¹' A).indicator H) ((Z ⁻¹' B).indicator (1 : Ω → ℝ)) P := by
      rw [IndepFun_iff_Indep]
      exact indep_of_indep_of_le_right
        (indep_of_indep_of_le_left hind_m h1_mXY.comap_le) h2_mZ.comap_le
    have hind_eq : ((Y ⁻¹' A) ∩ (Z ⁻¹' B)).indicator H =
        fun ω ↦ (Y ⁻¹' A).indicator H ω * (Z ⁻¹' B).indicator (1 : Ω → ℝ) ω := by
      ext ω
      by_cases h1 : ω ∈ Y ⁻¹' A <;> by_cases h2 : ω ∈ Z ⁻¹' B <;> simp [h1, h2]
    rw [hpre, ← integral_indicator ((hY hA).inter (hZ hB)), hind_eq,
      hind_H.integral_fun_mul_eq_mul_integral
        (h1_mXY.mono hmXY_le le_rfl).aestronglyMeasurable
        (h2_mZ.mono hmZ_le le_rfl).aestronglyMeasurable,
      integral_indicator (hY hA), integral_indicator_one (hZ hB)]
  have hR : ∀ (R : Set (ℝ × γ)), MeasurableSet R →
      ∫ ω in YZ ⁻¹' R, g ω ∂P = ∫ ω in YZ ⁻¹' R, F ω ∂P := by
    intro R hR_meas
    refine MeasurableSpace.induction_on_inter
      (C := fun t _ ↦ ∫ ω in YZ ⁻¹' t, g ω ∂P = ∫ ω in YZ ⁻¹' t, F ω ∂P)
      generateFrom_prod.symm isPiSystem_prod ?_ ?_ ?_ ?_ R hR_meas
    · simp
    · rintro _ ⟨A, hA, B, hB, rfl⟩
      rw [hrect_mul hg_meas_mXY hA hB, hrect_mul hF_meas_mXY hA hB,
        setIntegral_condExp hmY_le hInt ⟨A, hA, rfl⟩]
    · intro t ht h_eq
      have hpre_meas : MeasurableSet (YZ ⁻¹' t) := (hY.prodMk hZ) ht
      have hpre_compl : YZ ⁻¹' tᶜ = (YZ ⁻¹' t)ᶜ := rfl
      rw [hpre_compl]
      have hadd_g := integral_add_compl hpre_meas hg_int
      have hadd_F := integral_add_compl hpre_meas hInt
      have hall : ∫ ω, g ω ∂P = ∫ ω, F ω ∂P := integral_condExp hmY_le
      linarith
    · intro f_seq hdisj hf_meas h_eq
      have hpre_union : YZ ⁻¹' (⋃ i, f_seq i) = ⋃ i, YZ ⁻¹' f_seq i := preimage_iUnion
      have hdisj' : Pairwise (Function.onFun Disjoint fun i ↦ YZ ⁻¹' f_seq i) :=
        fun i j hij ↦ (hdisj hij).preimage YZ
      have hmeas' : ∀ i, MeasurableSet (YZ ⁻¹' f_seq i) := fun i ↦ (hY.prodMk hZ) (hf_meas i)
      rw [hpre_union, integral_iUnion hmeas' hdisj' hg_int.integrableOn,
        integral_iUnion hmeas' hdisj' hInt.integrableOn]
      exact tsum_congr h_eq
  refine (ae_eq_condExp_of_forall_setIntegral_eq hmYZ_le hInt
    (fun _ _ _ ↦ hg_int.integrableOn) (fun s hs _ ↦ ?_)
    ((stronglyMeasurable_condExp
      (m := MeasurableSpace.comap Y inferInstance)).mono hmY_le_YZ).aestronglyMeasurable).symm
  rcases hs with ⟨R, hR_meas, rfl⟩
  exact hR R hR_meas

private lemma comap_pi_eq_comap_split {Ω : Type*} {N : ℕ} (V : Fin N → Ω → ℝ) (j : Fin N) :
    MeasurableSpace.comap (fun ω d ↦ V d ω) inferInstance =
      MeasurableSpace.comap
        (fun ω ↦ (V j ω, fun k : {k : Fin N // k ≠ j} ↦ V k.1 ω)) inferInstance := by
  let splitF : (Fin N → ℝ) → ℝ × ({k : Fin N // k ≠ j} → ℝ) :=
    fun v ↦ (v j, fun k ↦ v k.1)
  let unsplitF : ℝ × ({k : Fin N // k ≠ j} → ℝ) → (Fin N → ℝ) :=
    fun p d ↦ if h : d = j then p.1 else p.2 ⟨d, h⟩
  have hsplit : Measurable splitF :=
    (measurable_pi_apply j).prodMk (measurable_pi_iff.2 fun k ↦ measurable_pi_apply k.1)
  have hunsplit : Measurable unsplitF := by
    refine measurable_pi_iff.2 fun d ↦ ?_
    by_cases h : d = j
    · have heq : (fun p : ℝ × ({k : Fin N // k ≠ j} → ℝ) ↦ unsplitF p d) = Prod.fst := by
        ext p; simp [unsplitF, h]
      rw [heq]
      exact measurable_fst
    · have heq : (fun p : ℝ × ({k : Fin N // k ≠ j} → ℝ) ↦ unsplitF p d) =
          (fun f : {k : Fin N // k ≠ j} → ℝ ↦ f ⟨d, h⟩) ∘ Prod.snd := by
        ext p; simp [unsplitF, h]
      rw [heq]
      exact (measurable_pi_apply (⟨d, h⟩ : {k : Fin N // k ≠ j})).comp measurable_snd
  refine le_antisymm ?_ ?_
  · rintro s ⟨A, hA, rfl⟩
    refine ⟨unsplitF ⁻¹' A, hunsplit hA, ?_⟩
    ext ω
    simp only [mem_preimage]
    have heq : unsplitF (V j ω, fun k : {k : Fin N // k ≠ j} ↦ V k.1 ω) = fun d ↦ V d ω := by
      ext d; by_cases h : d = j <;> simp [unsplitF, h]
    rw [heq]
  · rintro s ⟨B, hB, rfl⟩
    exact ⟨splitF ⁻¹' B, hsplit hB, rfl⟩

/-- Under independent daily curtailment-price realizations with common $(C_d, V_d)$ bivariate
density $g$, conditioning the grid-informed maintenance loss $\Delta V_{d^{\mathrm{I}}}$ on the
entire revenue vector $(V_1, \ldots, V_N)$ yields $h(V_{(1)})$ almost everywhere. -/
theorem condExp_maintenanceLoss_informed_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℕ} [NeZero N] {pNom deltaG : ℝ}
    (hp : 0 < pNom) (hG : deltaG ≤ pNom) {C K : Fin N → Ω → ℝ} {g : ℝ → ℝ → ℝ}
    {dI : (Fin N → ℝ) → Fin N}
    (hIndep : iIndepFun (fun d ω ↦ (C d ω, K d ω)) P)
    (hPDF : ∀ d, HasBivariatePDF (C d) (fun ω ↦ dailyRevenue pNom (C d ω) (K d ω)) P g)
    (hInt0 : Integrable (fun ω ↦ maintenanceLoss pNom deltaG (C 0 ω) (K 0 ω)) P)
    (hdI_meas : Measurable dI)
    (hdI_min : ∀ v, v (dI v) = orderStatistic 0 v) :
    P[fun ω ↦ maintenanceLoss pNom deltaG (C (dI (fun d ↦ dailyRevenue pNom (C d ω) (K d ω))) ω)
        (K (dI (fun d ↦ dailyRevenue pNom (C d ω) (K d ω))) ω) |
        MeasurableSpace.comap (fun ω d ↦ dailyRevenue pNom (C d ω) (K d ω)) inferInstance]
      =ᵐ[P] fun ω ↦
        condExpectedLoss pNom deltaG g
          (orderStatistic 0 (fun d ↦ dailyRevenue pNom (C d ω) (K d ω))) := by
  let V : Fin N → Ω → ℝ := fun d ω ↦ dailyRevenue pNom (C d ω) (K d ω)
  let Vvec : Ω → Fin N → ℝ := fun ω d ↦ V d ω
  let L : Fin N → Ω → ℝ := fun d ω ↦ maintenanceLoss pNom deltaG (C d ω) (K d ω)
  have hCV_meas : ∀ d, Measurable fun ω ↦ (C d ω, V d ω) :=
    fun d ↦ (hPDF d).measurable_left.prodMk (hPDF d).measurable_right
  have hL_eq : ∀ d ω, L d ω = V d ω * lossFraction pNom deltaG (C d ω) :=
    fun d ω ↦ maintenanceLoss_eq_dailyRevenue_mul_lossFraction hp hG (C d ω) (K d ω)
  have hL_int : ∀ d, Integrable (L d) P := by
    intro d
    have hId_CV : IdentDistrib (fun ω ↦ (C d ω, V d ω)) (fun ω ↦ (C 0 ω, V 0 ω)) P P :=
      { aemeasurable_fst := (hCV_meas d).aemeasurable
        aemeasurable_snd := (hCV_meas 0).aemeasurable
        map_eq := (hPDF d).map_eq_withDensity.trans (hPDF 0).map_eq_withDensity.symm }
    have hφ_meas : Measurable fun p : ℝ × ℝ ↦ p.2 * lossFraction pNom deltaG p.1 :=
      measurable_snd.mul ((measurable_lossFraction pNom deltaG).comp measurable_fst)
    have hId_L := hId_CV.comp hφ_meas
    have h0_eq : ((fun p : ℝ × ℝ ↦ p.2 * lossFraction pNom deltaG p.1) ∘
        fun ω ↦ (C 0 ω, V 0 ω)) = L 0 := funext fun ω ↦ (hL_eq 0 ω).symm
    have hd_eq : ((fun p : ℝ × ℝ ↦ p.2 * lossFraction pNom deltaG p.1) ∘
        fun ω ↦ (C d ω, V d ω)) = L d := funext fun ω ↦ (hL_eq d ω).symm
    exact hd_eq ▸ hId_L.integrable_iff.2 (h0_eq.symm ▸ hInt0)
  have hCV_indep : iIndepFun (fun d ω ↦ (C d ω, V d ω)) P := by
    have htr : Measurable fun p : ℝ × ℝ ↦ (p.1, dailyRevenue pNom p.1 p.2) := by
      have heq : (fun p : ℝ × ℝ ↦ (p.1, dailyRevenue pNom p.1 p.2)) =
          fun p : ℝ × ℝ ↦ (p.1, p.2 * ((1 - p.1) * pNom)) :=
        funext fun p ↦ Prod.ext rfl (dailyRevenue_def pNom p.1 p.2)
      rw [heq]
      exact measurable_fst.prodMk
        (measurable_snd.mul ((measurable_const.sub measurable_fst).mul measurable_const))
    exact hIndep.comp (fun _ ↦ _) (fun _ ↦ htr)
  have hstep_j : ∀ j : Fin N, P[L j | MeasurableSpace.comap Vvec inferInstance] =ᵐ[P]
      fun ω ↦ condExpectedLoss pNom deltaG g (V j ω) := by
    intro j
    let Z : Ω → ({k : Fin N // k ≠ j} → ℝ) := fun ω k ↦ V k.1 ω
    have hZ_meas : Measurable Z := measurable_pi_iff.2 fun k ↦ (hPDF k.1).measurable_right
    have hind_set := hCV_indep.indepFun_set (S := ({j} : Set (Fin N)))
      (T := ({j} : Set (Fin N))ᶜ) disjoint_compl_right hCV_meas
    have hind_jZ : IndepFun (fun ω ↦ (C j ω, V j ω)) Z P := by
      have h1 : Measurable fun x : ({j} : Set (Fin N)) → ℝ × ℝ ↦ x ⟨j, mem_singleton j⟩ :=
        measurable_pi_apply (⟨j, mem_singleton j⟩ : ({j} : Set (Fin N)))
      have h2 : Measurable fun y : (({j} : Set (Fin N))ᶜ : Set (Fin N)) → ℝ × ℝ ↦
          fun k : {k : Fin N // k ≠ j} ↦ (y ⟨k.1, k.2⟩).2 :=
        measurable_pi_iff.2 fun k ↦ measurable_snd.comp
          (measurable_pi_apply (⟨k.1, k.2⟩ : (({j} : Set (Fin N))ᶜ : Set (Fin N))))
      exact hind_set.comp h1 h2
    have hL_f : L j = fun ω ↦
        (fun p : ℝ × ℝ ↦ p.2 * lossFraction pNom deltaG p.1) (C j ω, V j ω) :=
      funext (hL_eq j)
    have hcomap : MeasurableSpace.comap Vvec inferInstance =
        MeasurableSpace.comap (fun ω ↦ (V j ω, Z ω)) inferInstance :=
      comap_pi_eq_comap_split V j
    have hce_drop : P[L j | MeasurableSpace.comap Vvec inferInstance] =ᵐ[P]
        P[L j | MeasurableSpace.comap (V j) inferInstance] := by
      rw [hcomap, hL_f]
      exact condExp_comap_prod_indep_ae_eq (hPDF j).measurable_left (hPDF j).measurable_right
        hZ_meas (measurable_snd.mul ((measurable_lossFraction pNom deltaG).comp measurable_fst))
        hind_jZ (hL_f ▸ hL_int j)
    exact hce_drop.trans (condExp_maintenanceLoss_single_ae_eq hp hG j (hPDF j) (hL_int j))
  let E : Fin N → Set Ω := fun j ↦ Vvec ⁻¹' (dI ⁻¹' {j})
  have hE_mV : ∀ j, MeasurableSet[MeasurableSpace.comap Vvec inferInstance] (E j) :=
    fun j ↦ ⟨dI ⁻¹' {j}, hdI_meas (measurableSet_singleton j), rfl⟩
  have hE_mΩ : ∀ j, MeasurableSet (E j) :=
    fun j ↦ (measurable_pi_iff.2 fun d ↦ (hPDF d).measurable_right).comap_le _ (hE_mV j)
  have hLI_sum : (fun ω ↦ L (dI (Vvec ω)) ω) = ∑ j : Fin N, (E j).indicator (L j) := by
    ext ω
    rw [Finset.sum_apply, Finset.sum_eq_single (dI (Vvec ω))]
    · simp [E]
    · intro j _ hj
      exact indicator_of_notMem (by simp [E, Ne.symm hj]) _
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  have hce_sum :
      P[fun ω ↦ L (dI (Vvec ω)) ω | MeasurableSpace.comap Vvec inferInstance] =ᵐ[P]
        ∑ j : Fin N, P[(E j).indicator (L j) | MeasurableSpace.comap Vvec inferInstance] := by
    rw [hLI_sum]
    exact condExp_finsetSum (fun j _ ↦ (hL_int j).indicator (hE_mΩ j))
      (MeasurableSpace.comap Vvec inferInstance)
  have hce_ind : ∀ j : Fin N,
      P[(E j).indicator (L j) | MeasurableSpace.comap Vvec inferInstance] =ᵐ[P]
        (E j).indicator (fun ω ↦ condExpectedLoss pNom deltaG g (V j ω)) := by
    intro j
    refine (condExp_indicator (hL_int j) (hE_mV j)).trans ?_
    filter_upwards [hstep_j j] with ω hω
    by_cases hmem : ω ∈ E j <;> simp [hmem, hω]
  refine hce_sum.trans ?_
  filter_upwards [ae_all_iff.2 hce_ind] with ω hω
  rw [Finset.sum_apply]
  simp_rw [hω]
  rw [Finset.sum_eq_single (dI (Vvec ω))]
  · have hmem : ω ∈ E (dI (Vvec ω)) := rfl
    rw [indicator_of_mem hmem]
    change condExpectedLoss pNom deltaG g (Vvec ω (dI (Vvec ω))) = _
    rw [hdI_min (Vvec ω)]
  · intro j _ hj
    exact indicator_of_notMem (by simp [E, Ne.symm hj]) _
  · intro hmem
    exact (hmem (Finset.mem_univ _)).elim

/-- Expected maintenance loss under the grid-informed strategy equals $\mathbb{E}[h(V_{(1)})]$. -/
theorem expected_loss_informed_eq_integral_orderStatistic {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ} [NeZero N] {pNom deltaG : ℝ}
    (hp : 0 < pNom) (hG : deltaG ≤ pNom) {C K : Fin N → Ω → ℝ} {g : ℝ → ℝ → ℝ}
    {dI : (Fin N → ℝ) → Fin N}
    (hIndep : iIndepFun (fun d ω ↦ (C d ω, K d ω)) P)
    (hPDF : ∀ d, HasBivariatePDF (C d) (fun ω ↦ dailyRevenue pNom (C d ω) (K d ω)) P g)
    (hInt0 : Integrable (fun ω ↦ maintenanceLoss pNom deltaG (C 0 ω) (K 0 ω)) P)
    (hdI_meas : Measurable dI)
    (hdI_min : ∀ v, v (dI v) = orderStatistic 0 v) :
    ∫ ω, maintenanceLoss pNom deltaG (C (dI (fun d ↦ dailyRevenue pNom (C d ω) (K d ω))) ω)
        (K (dI (fun d ↦ dailyRevenue pNom (C d ω) (K d ω))) ω) ∂P =
      ∫ ω, condExpectedLoss pNom deltaG g
        (orderStatistic 0 (fun d ↦ dailyRevenue pNom (C d ω) (K d ω))) ∂P := by
  have hm : MeasurableSpace.comap (fun ω d ↦ dailyRevenue pNom (C d ω) (K d ω)) inferInstance ≤
      ‹MeasurableSpace Ω› :=
    (measurable_pi_iff.2 fun d ↦ (hPDF d).measurable_right).comap_le
  rw [← integral_condExp hm]
  exact integral_congr_ae
    (condExp_maintenanceLoss_informed_ae_eq hp hG hIndep hPDF hInt0 hdI_meas hdI_min)

end ConditioningIdentities

/-! ### Economic Value of Grid Information in Maintenance Scheduling -/

section GridInformationValue

/-- Under independent and identically distributed daily curtailment-price pairs with $C_d \in [0,
1]$, $K_d \ge 0$, joint $(C_0, V_0)$ density $f_C(c) f_{V \mid C}(v \mid c)$, and reverse
likelihood-ratio ordering of $f_{V \mid C}(\cdot \mid c)$ across $c \in [0, 1]$, any measurable
grid-informed minimum-revenue day selector $d^{\mathrm{I}}$ achieves expected maintenance-induced
revenue loss no greater than any measurable grid-blind day selector $d^{\mathrm{B}}$ independent of
the grid realizations: $\mathbb{E}[\Delta V^{\mathrm{I}}] \le \mathbb{E}[\Delta V^{\mathrm{B}}]$. -/
theorem expected_loss_informed_le_blind {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℕ} [NeZero N] {pNom deltaG : ℝ}
    (hp : 0 < pNom) (hG : deltaG ≤ pNom)
    {C K : Fin N → Ω → ℝ} {fC : ℝ → ℝ} {fVC : ℝ → ℝ → ℝ}
    {dI : (Fin N → ℝ) → Fin N} {dB : Ω → Fin N}
    (hC_meas : ∀ d, Measurable (C d)) (hK_meas : ∀ d, Measurable (K d))
    (hC : ∀ d ω, C d ω ∈ Icc (0 : ℝ) 1) (hK : ∀ d ω, 0 ≤ K d ω)
    (hIndep : iIndepFun (fun d ω ↦ (C d ω, K d ω)) P)
    (hId : ∀ d, IdentDistrib (fun ω ↦ (C d ω, K d ω)) (fun ω ↦ (C 0 ω, K 0 ω)) P P)
    (hPDF : HasBivariatePDF (C 0) (fun ω ↦ dailyRevenue pNom (C 0 ω) (K 0 ω)) P
      (jointDensity fC fVC))
    (hfC_nn : ∀ c, 0 ≤ fC c) (hfC_supp : ∀ c ∉ Icc (0 : ℝ) 1, fC c = 0)
    (hInt : Integrable (fun ω ↦ maintenanceLoss pNom deltaG (C 0 ω) (K 0 ω)) P)
    (hMLR : ∀ ⦃c₁ c₂ : ℝ⦄, c₁ ∈ Icc (0 : ℝ) 1 → c₂ ∈ Icc (0 : ℝ) 1 → c₁ ≤ c₂ →
      IsLikelihoodRatioDominated (fun v ↦ fVC v c₂) (fun v ↦ fVC v c₁))
    (hdI_meas : Measurable dI) (hdI_min : ∀ v, v (dI v) = orderStatistic 0 v)
    (hdB_meas : Measurable dB) (hdB_indep : IndepFun dB (fun ω d ↦ (C d ω, K d ω)) P) :
    ∫ ω, maintenanceLoss pNom deltaG (C (dI (fun d ↦ dailyRevenue pNom (C d ω) (K d ω))) ω)
        (K (dI (fun d ↦ dailyRevenue pNom (C d ω) (K d ω))) ω) ∂P ≤
      ∫ ω, maintenanceLoss pNom deltaG (C (dB ω) ω) (K (dB ω) ω) ∂P := by
  let V : Fin N → Ω → ℝ := fun d ω ↦ dailyRevenue pNom (C d ω) (K d ω)
  have hV_meas : ∀ d, Measurable (V d) := fun d ↦ by
    have heq : V d = fun ω ↦ K d ω * ((1 - C d ω) * pNom) :=
      funext fun ω ↦ dailyRevenue_def pNom (C d ω) (K d ω)
    rw [heq]
    exact (hK_meas d).mul (((measurable_const.sub (hC_meas d)).mul measurable_const))
  have htr_meas : Measurable fun p : ℝ × ℝ ↦ (p.1, dailyRevenue pNom p.1 p.2) := by
    have heq : (fun p : ℝ × ℝ ↦ (p.1, dailyRevenue pNom p.1 p.2)) =
        fun p : ℝ × ℝ ↦ (p.1, p.2 * ((1 - p.1) * pNom)) :=
      funext fun p ↦ Prod.ext rfl (dailyRevenue_def pNom p.1 p.2)
    rw [heq]
    exact measurable_fst.prodMk
      (measurable_snd.mul ((measurable_const.sub measurable_fst).mul measurable_const))
  have hPDF_all : ∀ d, HasBivariatePDF (C d) (V d) P (jointDensity fC fVC) := fun d ↦ by
    refine hasBivariatePDF_iff.2 ⟨hC_meas d, hV_meas d, hPDF.measurable_uncurry, hPDF.nonneg, ?_⟩
    have hmap := ((hId d).comp htr_meas).map_eq
    exact hmap.trans hPDF.map_eq_withDensity
  have hgood_d : ∀ d : Fin N, ∀ᵐ ω ∂P,
      Integrable (fun c ↦ jointDensity fC fVC c (V d ω)) volume ∧
        0 < ∫ c, jointDensity fC fVC c (V d ω) :=
    fun d ↦ ae_of_ae_map (hV_meas d).aemeasurable
      (hPDF_all d).swap.ae_map_integrable_and_integral_pos
  have hmeas_slice : ∀ v : ℝ, Measurable fun c ↦ jointDensity fC fVC c v :=
    fun v ↦ hPDF.measurable_uncurry.comp (measurable_id.prodMk measurable_const)
  have hae_le : ∀ᵐ ω ∂P,
      condExpectedLoss pNom deltaG (jointDensity fC fVC) (orderStatistic 0 (fun d ↦ V d ω)) ≤
        condExpectedLoss pNom deltaG (jointDensity fC fVC) (V 0 ω) := by
    filter_upwards [ae_all_iff.2 hgood_d] with ω hω
    let dStar : Fin N := dI (fun d ↦ V d ω)
    have hmin_eq : orderStatistic 0 (fun d ↦ V d ω) = V dStar ω :=
      (hdI_min (fun d ↦ V d ω)).symm
    have hv₁_nn : 0 ≤ orderStatistic 0 (fun d ↦ V d ω) := by
      rw [hmin_eq]
      exact dailyRevenue_nonneg hp.le (hC dStar ω).2 (hK dStar ω)
    have hv_le : orderStatistic 0 (fun d ↦ V d ω) ≤ V 0 ω := by
      rw [orderStatistic_zero]
      exact Finset.inf'_le (fun d ↦ V d ω) (Finset.mem_univ 0)
    have hg₁ := hmin_eq ▸ hω dStar
    have hg₂ := hω 0
    exact condExpectedLoss_monoOn hp hG hfC_nn hfC_supp hMLR hv₁_nn hv_le
      (hmeas_slice _) hg₁.1 hg₁.2 (hmeas_slice _) hg₂.1 hg₂.2
  have hint_lhs : Integrable
      (fun ω ↦ condExpectedLoss pNom deltaG (jointDensity fC fVC)
        (orderStatistic 0 (fun d ↦ V d ω))) P :=
    integrable_condExp.congr
      (condExp_maintenanceLoss_informed_ae_eq hp hG hIndep hPDF_all hInt hdI_meas hdI_min)
  have hint_rhs : Integrable
      (fun ω ↦ condExpectedLoss pNom deltaG (jointDensity fC fVC) (V 0 ω)) P :=
    integrable_condExp.congr
      (condExp_maintenanceLoss_single_ae_eq hp hG 0 hPDF hInt)
  rw [expected_loss_informed_eq_integral_orderStatistic hp hG hIndep hPDF_all hInt hdI_meas hdI_min,
    expected_loss_blind_eq_single_day hC_meas hK_meas hId hdB_meas hdB_indep hInt,
    expected_loss_single_eq_integral_condExpectedLoss hp hG 0 hPDF hInt]
  exact integral_mono_ae hint_lhs hint_rhs hae_le

/-- Common-support likelihood-ratio corollary: when all conditional revenue densities $f_{V \mid
C}(\cdot \mid c)$ ($c \in [0, 1]$) are strictly positive on a common support set $S \subseteq
\mathbb{R}$ and vanish outside $S$, with $v \mapsto f_{V \mid C}(v \mid c_2) / f_{V \mid C}(v \mid
c_1)$ nonincreasing on $S$ whenever $c_1 \le c_2$ in $[0, 1]$, the grid-informed strategy achieves
expected maintenance loss no greater than the grid-blind strategy. -/
theorem expected_loss_informed_le_blind_of_antitoneOn_div {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ} [NeZero N] {pNom deltaG : ℝ}
    (hp : 0 < pNom) (hG : deltaG ≤ pNom)
    {C K : Fin N → Ω → ℝ} {fC : ℝ → ℝ} {fVC : ℝ → ℝ → ℝ} {S : Set ℝ}
    {dI : (Fin N → ℝ) → Fin N} {dB : Ω → Fin N}
    (hC_meas : ∀ d, Measurable (C d)) (hK_meas : ∀ d, Measurable (K d))
    (hC : ∀ d ω, C d ω ∈ Icc (0 : ℝ) 1) (hK : ∀ d ω, 0 ≤ K d ω)
    (hIndep : iIndepFun (fun d ω ↦ (C d ω, K d ω)) P)
    (hId : ∀ d, IdentDistrib (fun ω ↦ (C d ω, K d ω)) (fun ω ↦ (C 0 ω, K 0 ω)) P P)
    (hPDF : HasBivariatePDF (C 0) (fun ω ↦ dailyRevenue pNom (C 0 ω) (K 0 ω)) P
      (jointDensity fC fVC))
    (hfC_nn : ∀ c, 0 ≤ fC c) (hfC_supp : ∀ c ∉ Icc (0 : ℝ) 1, fC c = 0)
    (hInt : Integrable (fun ω ↦ maintenanceLoss pNom deltaG (C 0 ω) (K 0 ω)) P)
    (hS_pos : ∀ c ∈ Icc (0 : ℝ) 1, ∀ v ∈ S, 0 < fVC v c)
    (hS_zero : ∀ c ∈ Icc (0 : ℝ) 1, ∀ v ∉ S, fVC v c = 0)
    (hAnti : ∀ ⦃c₁ c₂ : ℝ⦄, c₁ ∈ Icc (0 : ℝ) 1 → c₂ ∈ Icc (0 : ℝ) 1 → c₁ ≤ c₂ →
      AntitoneOn (fun v ↦ fVC v c₂ / fVC v c₁) S)
    (hdI_meas : Measurable dI) (hdI_min : ∀ v, v (dI v) = orderStatistic 0 v)
    (hdB_meas : Measurable dB) (hdB_indep : IndepFun dB (fun ω d ↦ (C d ω, K d ω)) P) :
    ∫ ω, maintenanceLoss pNom deltaG (C (dI (fun d ↦ dailyRevenue pNom (C d ω) (K d ω))) ω)
        (K (dI (fun d ↦ dailyRevenue pNom (C d ω) (K d ω))) ω) ∂P ≤
      ∫ ω, maintenanceLoss pNom deltaG (C (dB ω) ω) (K (dB ω) ω) ∂P := by
  have hMLR : ∀ ⦃c₁ c₂ : ℝ⦄, c₁ ∈ Icc (0 : ℝ) 1 → c₂ ∈ Icc (0 : ℝ) 1 → c₁ ≤ c₂ →
      IsLikelihoodRatioDominated (fun v ↦ fVC v c₂) (fun v ↦ fVC v c₁) := by
    intro c₁ c₂ hc₁ hc₂ hc
    have hf_nn : ∀ c ∈ Icc (0 : ℝ) 1, ∀ v, 0 ≤ fVC v c := fun c hc_mem v ↦ by
      by_cases hv : v ∈ S
      · exact (hS_pos c hc_mem v hv).le
      · rw [hS_zero c hc_mem v hv]
    refine isLikelihoodRatioDominated_of_monotoneOn_div (S := S)
      (hf_nn c₂ hc₂) (hf_nn c₁ hc₁) (hS_zero c₂ hc₂) (hS_zero c₁ hc₁) (hS_pos c₂ hc₂) ?_
    intro x hx y hy hxy
    have hanti := hAnti hc₁ hc₂ hc hx hy hxy
    have hmul := (div_le_div_iff₀ (hS_pos c₁ hc₁ y hy) (hS_pos c₁ hc₁ x hx)).1 hanti
    exact (div_le_div_iff₀ (hS_pos c₂ hc₂ x hx) (hS_pos c₂ hc₂ y hy)).2 (by linarith)
  exact expected_loss_informed_le_blind hp hG hC_meas hK_meas hC hK hIndep hId hPDF
    hfC_nn hfC_supp hInt hMLR hdI_meas hdI_min hdB_meas hdB_indep

/-- Specialization to the canonical first-index minimum-revenue selector `minRevenueDay` against
deterministic day-$0$ scheduling. -/
theorem expected_loss_minRevenueDay_le_fixedDay {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℕ} [NeZero N] {pNom deltaG : ℝ}
    (hp : 0 < pNom) (hG : deltaG ≤ pNom)
    {C K : Fin N → Ω → ℝ} {fC : ℝ → ℝ} {fVC : ℝ → ℝ → ℝ}
    (hC_meas : ∀ d, Measurable (C d)) (hK_meas : ∀ d, Measurable (K d))
    (hC : ∀ d ω, C d ω ∈ Icc (0 : ℝ) 1) (hK : ∀ d ω, 0 ≤ K d ω)
    (hIndep : iIndepFun (fun d ω ↦ (C d ω, K d ω)) P)
    (hId : ∀ d, IdentDistrib (fun ω ↦ (C d ω, K d ω)) (fun ω ↦ (C 0 ω, K 0 ω)) P P)
    (hPDF : HasBivariatePDF (C 0) (fun ω ↦ dailyRevenue pNom (C 0 ω) (K 0 ω)) P
      (jointDensity fC fVC))
    (hfC_nn : ∀ c, 0 ≤ fC c) (hfC_supp : ∀ c ∉ Icc (0 : ℝ) 1, fC c = 0)
    (hInt : Integrable (fun ω ↦ maintenanceLoss pNom deltaG (C 0 ω) (K 0 ω)) P)
    (hMLR : ∀ ⦃c₁ c₂ : ℝ⦄, c₁ ∈ Icc (0 : ℝ) 1 → c₂ ∈ Icc (0 : ℝ) 1 → c₁ ≤ c₂ →
      IsLikelihoodRatioDominated (fun v ↦ fVC v c₂) (fun v ↦ fVC v c₁)) :
    ∫ ω, maintenanceLoss pNom deltaG
        (C (minRevenueDay (fun d ↦ dailyRevenue pNom (C d ω) (K d ω))) ω)
        (K (minRevenueDay (fun d ↦ dailyRevenue pNom (C d ω) (K d ω))) ω) ∂P ≤
      ∫ ω, maintenanceLoss pNom deltaG (C 0 ω) (K 0 ω) ∂P :=
  expected_loss_informed_le_blind hp hG hC_meas hK_meas hC hK hIndep hId hPDF hfC_nn hfC_supp hInt
    hMLR measurable_minRevenueDay apply_minRevenueDay_eq_orderStatistic measurable_const
    (indepFun_const_left (0 : Fin N) _)

end GridInformationValue

/-! ### Non-Degenerate Intended-Domain Joint Satisfiability Witness -/

section NonVacuityWitness

/-- Concrete two-day ($N = 2$) non-independent linear-tilt probability model jointly inhabiting
all hypotheses of `expected_loss_informed_le_blind_of_antitoneOn_div` (and hence
`expected_loss_informed_le_blind`) with $f_{V \mid C}(v \mid c) = (1 + c - 2cv)\mathbf{1}_{(0,
1)}(v)$ genuinely depending on curtailment $c$. -/
theorem exists_nontrivial_gridInfo_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (pNom deltaG : ℝ) (C K : Fin 2 → Ω → ℝ) (fC : ℝ → ℝ) (fVC : ℝ → ℝ → ℝ) (S : Set ℝ)
      (dI : (Fin 2 → ℝ) → Fin 2) (dB : Ω → Fin 2),
      0 < pNom ∧ 0 < deltaG ∧ deltaG ≤ pNom ∧
      (∀ d, Measurable (C d)) ∧ (∀ d, Measurable (K d)) ∧
      (∀ d ω, C d ω ∈ Icc (0 : ℝ) 1) ∧ (∀ d ω, 0 ≤ K d ω) ∧
      iIndepFun (fun d ω ↦ (C d ω, K d ω)) P ∧
      (∀ d, IdentDistrib (fun ω ↦ (C d ω, K d ω)) (fun ω ↦ (C 0 ω, K 0 ω)) P P) ∧
      HasBivariatePDF (C 0) (fun ω ↦ dailyRevenue pNom (C 0 ω) (K 0 ω)) P
        (jointDensity fC fVC) ∧
      (∀ c, 0 ≤ fC c) ∧ (∀ c ∉ Icc (0 : ℝ) 1, fC c = 0) ∧
      Integrable (fun ω ↦ maintenanceLoss pNom deltaG (C 0 ω) (K 0 ω)) P ∧
      (∀ c ∈ Icc (0 : ℝ) 1, ∀ v ∈ S, 0 < fVC v c) ∧
      (∀ c ∈ Icc (0 : ℝ) 1, ∀ v ∉ S, fVC v c = 0) ∧
      (∀ ⦃c₁ c₂ : ℝ⦄, c₁ ∈ Icc (0 : ℝ) 1 → c₂ ∈ Icc (0 : ℝ) 1 → c₁ ≤ c₂ →
        AntitoneOn (fun v ↦ fVC v c₂ / fVC v c₁) S) ∧
      Measurable dI ∧ (∀ v, v (dI v) = orderStatistic 0 v) ∧
      Measurable dB ∧ IndepFun dB (fun ω d ↦ (C d ω, K d ω)) P ∧
      fVC (1 / 4) (1 / 2) ≠ fVC (1 / 4) 0 := by
  let fC : ℝ → ℝ := (Icc (0 : ℝ) (1 / 2)).indicator fun _ ↦ 2
  let fVC : ℝ → ℝ → ℝ := fun v c ↦ (Ioo (0 : ℝ) 1).indicator (fun u ↦ 1 + c - 2 * c * u) v
  let S : Set ℝ := Ioo (0 : ℝ) 1
  have hfC_nn : ∀ c, 0 ≤ fC c := fun c ↦ indicator_nonneg (fun _ _ ↦ by norm_num) c
  have hfC_supp : ∀ c ∉ Icc (0 : ℝ) 1, fC c = 0 := fun c hc ↦
    indicator_of_notMem (fun hm : c ∈ Icc (0 : ℝ) (1 / 2) ↦ hc ⟨hm.1, by linarith [hm.2]⟩) _
  have hS_pos : ∀ c ∈ Icc (0 : ℝ) 1, ∀ v ∈ S, 0 < fVC v c := fun c hc v hv ↦ by
    dsimp only [fVC]
    rw [indicator_of_mem hv]
    nlinarith [hc.1, hc.2, hv.1, hv.2]
  have hS_zero : ∀ c ∈ Icc (0 : ℝ) 1, ∀ v ∉ S, fVC v c = 0 := fun c _ v hv ↦ by
    dsimp only [fVC]
    exact indicator_of_notMem hv _
  have hAnti : ∀ ⦃c₁ c₂ : ℝ⦄, c₁ ∈ Icc (0 : ℝ) 1 → c₂ ∈ Icc (0 : ℝ) 1 → c₁ ≤ c₂ →
      AntitoneOn (fun v ↦ fVC v c₂ / fVC v c₁) S := by
    intro c₁ c₂ hc₁ hc₂ hc v₁ hv₁ v₂ hv₂ hv
    have hp₁₁ : 0 < 1 + c₁ - 2 * c₁ * v₁ := by nlinarith [hc₁.1, hc₁.2, hv₁.1, hv₁.2]
    have hp₁₂ : 0 < 1 + c₁ - 2 * c₁ * v₂ := by nlinarith [hc₁.1, hc₁.2, hv₂.1, hv₂.2]
    dsimp only [fVC]
    rw [indicator_of_mem hv₁, indicator_of_mem hv₂, indicator_of_mem hv₁, indicator_of_mem hv₂,
      div_le_div_iff₀ hp₁₂ hp₁₁]
    nlinarith
  have hg_meas : Measurable (Function.uncurry (jointDensity fC fVC)) := by
    have heq : Function.uncurry (jointDensity fC fVC) = fun p : ℝ × ℝ ↦
        ((Icc (0 : ℝ) (1 / 2)).indicator (fun _ ↦ (2 : ℝ)) p.1) *
          ((Ioo (0 : ℝ) 1).indicator (fun u ↦ 1 + u * 0) p.2 * (1 + p.1 - 2 * p.1 * p.2)) := by
      ext ⟨c, v⟩
      rw [Function.uncurry_apply_pair, jointDensity_def]
      dsimp only [fC, fVC]
      by_cases hv : v ∈ Ioo (0 : ℝ) 1 <;> simp [hv]
    rw [heq]
    have hm1 : Measurable fun p : ℝ × ℝ ↦
        (Icc (0 : ℝ) (1 / 2)).indicator (fun _ ↦ (2 : ℝ)) p.1 :=
      (measurable_const.indicator measurableSet_Icc).comp measurable_fst
    have hm2 : Measurable fun p : ℝ × ℝ ↦
        (Ioo (0 : ℝ) 1).indicator (fun u : ℝ ↦ 1 + u * 0) p.2 :=
      ((measurable_const.add (measurable_id.mul measurable_const)).indicator
        measurableSet_Ioo).comp measurable_snd
    have hm3 : Measurable fun p : ℝ × ℝ ↦ 1 + p.1 - 2 * p.1 * p.2 :=
      ((measurable_const.add measurable_fst).sub
        ((measurable_const.mul measurable_fst).mul measurable_snd))
    exact hm1.mul (hm2.mul hm3)
  have hg_nn : ∀ c v, 0 ≤ jointDensity fC fVC c v := fun c v ↦ by
    rw [jointDensity_def]
    by_cases hc : c ∈ Icc (0 : ℝ) (1 / 2)
    · have hc01 : c ∈ Icc (0 : ℝ) 1 := ⟨hc.1, by linarith [hc.2]⟩
      by_cases hv : v ∈ S
      · exact mul_nonneg (hfC_nn c) (hS_pos c hc01 v hv).le
      · rw [hS_zero c hc01 v hv, mul_zero]
    · dsimp only [fC]
      rw [indicator_of_notMem hc, zero_mul]
  let μ₀ : Measure (ℝ × ℝ) :=
    volume.withDensity fun p : ℝ × ℝ ↦ ENNReal.ofReal (jointDensity fC fVC p.1 p.2)
  have hμ₀_prob : IsProbabilityMeasure μ₀ := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, Measure.volume_eq_prod,
      lintegral_prod (fun p : ℝ × ℝ ↦ ENNReal.ofReal (jointDensity fC fVC p.1 p.2))
        (hg_meas.ennreal_ofReal :
          Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (jointDensity fC fVC p.1 p.2)).aemeasurable]
    have hinner : (fun c : ℝ ↦ ∫⁻ v : ℝ, ENNReal.ofReal (jointDensity fC fVC c v)) =
        (Icc (0 : ℝ) (1 / 2)).indicator fun _ ↦ ENNReal.ofReal 2 := by
      ext c
      by_cases hc : c ∈ Icc (0 : ℝ) (1 / 2)
      · rw [indicator_of_mem hc]
        have hfun : (fun v : ℝ ↦ ENNReal.ofReal (jointDensity fC fVC c v)) =
            (Ioo (0 : ℝ) 1).indicator fun v ↦ ENNReal.ofReal (2 * (1 + c - 2 * c * v)) := by
          ext v
          rw [jointDensity_def]
          dsimp only [fC, fVC]
          rw [indicator_of_mem hc]
          by_cases hv : v ∈ Ioo (0 : ℝ) 1
          · rw [indicator_of_mem hv, indicator_of_mem hv]
          · rw [indicator_of_notMem hv, indicator_of_notMem hv, mul_zero, ENNReal.ofReal_zero]
        rw [hfun, lintegral_indicator measurableSet_Ioo]
        have hcont : Continuous fun v : ℝ ↦ 2 * (1 + c - 2 * c * v) := by fun_prop
        have hint_on : IntegrableOn (fun v : ℝ ↦ 2 * (1 + c - 2 * c * v)) (Ioo 0 1) volume :=
          hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
        have hnn_v : ∀ v : ℝ, v ∈ Ioo (0 : ℝ) 1 → 0 ≤ 2 * (1 + c - 2 * c * v) :=
          fun v hv ↦ by nlinarith [hc.1, hc.2, hv.1, hv.2]
        rw [← setLIntegral_congr_fun measurableSet_Ioo (fun v hv ↦ rfl),
          ← ofReal_integral_eq_lintegral_ofReal hint_on
            (ae_restrict_iff' measurableSet_Ioo |>.2 (Filter.Eventually.of_forall hnn_v)),
          ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
        have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1,
            HasDerivAt (fun u : ℝ ↦ 2 * (1 + c) * u - 2 * c * (u * u))
              (2 * (1 + c - 2 * c * x)) x := fun x _ ↦ by
          have h1 : HasDerivAt (fun u : ℝ ↦ 2 * (1 + c) * u) (2 * (1 + c) * 1) x :=
            HasDerivAt.const_mul (2 * (1 + c)) (hasDerivAt_id x)
          have h2 : HasDerivAt (fun u : ℝ ↦ 2 * c * (u * u)) (2 * c * (1 * x + x * 1)) x :=
            HasDerivAt.const_mul (2 * c) ((hasDerivAt_id x).mul (hasDerivAt_id x))
          convert h1.sub h2 using 1
          ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          (hcont.intervalIntegrable 0 1)]
        congr 1
        ring
      · rw [indicator_of_notMem hc]
        have hzero : ∀ v : ℝ, ENNReal.ofReal (jointDensity fC fVC c v) = 0 := fun v ↦ by
          rw [jointDensity_def]
          dsimp only [fC]
          rw [indicator_of_notMem hc, zero_mul, ENNReal.ofReal_zero]
        simp_rw [hzero, lintegral_zero]
    rw [hinner, lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc,
      sub_zero, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  let P : Measure (Fin 2 → ℝ × ℝ) := Measure.pi fun _ : Fin 2 ↦ μ₀
  let C : Fin 2 → (Fin 2 → ℝ × ℝ) → ℝ := fun d ω ↦ max 0 (min (1 / 2) (ω d).1)
  let Vraw : Fin 2 → (Fin 2 → ℝ × ℝ) → ℝ := fun d ω ↦ max 0 (ω d).2
  let K : Fin 2 → (Fin 2 → ℝ × ℝ) → ℝ := fun d ω ↦ Vraw d ω / (1 - C d ω)
  have hC_bounds : ∀ d ω, 0 ≤ C d ω ∧ C d ω ≤ 1 / 2 := fun d ω ↦
    ⟨le_max_left 0 _, max_le (by norm_num) (min_le_left _ _)⟩
  have hC_mem : ∀ d ω, C d ω ∈ Icc (0 : ℝ) 1 := fun d ω ↦
    ⟨(hC_bounds d ω).1, by linarith [(hC_bounds d ω).2]⟩
  have hK_nn : ∀ d ω, 0 ≤ K d ω := fun d ω ↦
    div_nonneg (le_max_left 0 _) (by linarith [(hC_bounds d ω).2])
  have hC_meas : ∀ d, Measurable (C d) := fun d ↦
    measurable_const.max (measurable_const.min (measurable_fst.comp (measurable_pi_apply d)))
  have hVraw_meas : ∀ d, Measurable (Vraw d) := fun d ↦
    measurable_const.max (measurable_snd.comp (measurable_pi_apply d))
  have hK_meas : ∀ d, Measurable (K d) := fun d ↦
    (hVraw_meas d).div (measurable_const.sub (hC_meas d))
  have hrev_eq : ∀ d ω, dailyRevenue 1 (C d ω) (K d ω) = Vraw d ω := fun d ω ↦ by
    have h1 : 1 - C d ω ≠ 0 := by linarith [(hC_bounds d ω).2]
    rw [dailyRevenue_def, mul_one]
    exact div_mul_cancel₀ (Vraw d ω) h1
  let Φ : ℝ × ℝ → ℝ × ℝ := fun p ↦
    (max 0 (min (1 / 2) p.1), max 0 p.2 / (1 - max 0 (min (1 / 2) p.1)))
  have hΦ_meas : Measurable Φ :=
    (measurable_const.max (measurable_const.min measurable_fst)).prodMk
      ((measurable_const.max measurable_snd).div
        (measurable_const.sub (measurable_const.max (measurable_const.min measurable_fst))))
  have hCK_Indep : iIndepFun (fun d ω ↦ (C d ω, K d ω)) P :=
    (iIndepFun_pi (μ := fun _ : Fin 2 ↦ μ₀) (fun _ ↦ aemeasurable_id)).comp
      (fun _ ↦ Φ) (fun _ ↦ hΦ_meas)
  have hCK_Id : ∀ d, IdentDistrib (fun ω ↦ (C d ω, K d ω)) (fun ω ↦ (C 0 ω, K 0 ω)) P P := by
    intro d
    have hemp_d := measurePreserving_eval (fun _ : Fin 2 ↦ μ₀) d
    have hemp_0 := measurePreserving_eval (fun _ : Fin 2 ↦ μ₀) 0
    have hid_base : IdentDistrib (Function.eval d) (Function.eval 0) P P :=
      { aemeasurable_fst := (measurable_pi_apply d).aemeasurable
        aemeasurable_snd := (measurable_pi_apply 0).aemeasurable
        map_eq := hemp_d.map_eq.trans hemp_0.map_eq.symm }
    exact hid_base.comp hΦ_meas
  let Ψ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (max 0 (min (1 / 2) p.1), max 0 p.2)
  have hΨ_meas : Measurable Ψ :=
    (measurable_const.max (measurable_const.min measurable_fst)).prodMk
      (measurable_const.max measurable_snd)
  have hμ₀_compl : μ₀ ((Icc (0 : ℝ) (1 / 2) ×ˢ Ioo (0 : ℝ) 1)ᶜ) = 0 := by
    have hD_meas : MeasurableSet (Icc (0 : ℝ) (1 / 2) ×ˢ Ioo (0 : ℝ) 1) :=
      measurableSet_Icc.prod measurableSet_Ioo
    rw [withDensity_apply _ hD_meas.compl]
    have hzero : ∀ p ∈ (Icc (0 : ℝ) (1 / 2) ×ˢ Ioo (0 : ℝ) 1)ᶜ,
        ENNReal.ofReal (jointDensity fC fVC p.1 p.2) = 0 := by
      rintro ⟨c, v⟩ hp
      rw [jointDensity_def]
      by_cases hc : c ∈ Icc (0 : ℝ) (1 / 2)
      · have hv : v ∉ Ioo (0 : ℝ) 1 := fun hv_mem ↦ hp ⟨hc, hv_mem⟩
        dsimp only [fVC]
        rw [indicator_of_notMem hv, mul_zero, ENNReal.ofReal_zero]
      · dsimp only [fC]
        rw [indicator_of_notMem hc, zero_mul, ENNReal.ofReal_zero]
    rw [setLIntegral_congr_fun hD_meas.compl hzero, lintegral_zero]
  have hΨ_ae : Ψ =ᵐ[μ₀] id := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun p hp ↦ ?_) hμ₀_compl
    intro hp_mem
    apply hp
    rcases p with ⟨c, v⟩
    simp only [Ψ, id_eq, Prod.mk.injEq]
    exact ⟨by rw [min_eq_right hp_mem.1.2, max_eq_right hp_mem.1.1],
      max_eq_right hp_mem.2.1.le⟩
  have hPDF0 : HasBivariatePDF (C 0) (fun ω ↦ dailyRevenue 1 (C 0 ω) (K 0 ω)) P
      (jointDensity fC fVC) := by
    have hV0_eq : (fun ω ↦ dailyRevenue 1 (C 0 ω) (K 0 ω)) = Vraw 0 := funext (hrev_eq 0)
    refine hasBivariatePDF_iff.2 ⟨hC_meas 0, hV0_eq.symm ▸ hVraw_meas 0, hg_meas, hg_nn, ?_⟩
    have hpair_eq : (fun ω ↦ (C 0 ω, dailyRevenue 1 (C 0 ω) (K 0 ω))) = Ψ ∘ Function.eval 0 :=
      funext fun ω ↦ Prod.ext rfl (hrev_eq 0 ω)
    rw [hpair_eq, ← Measure.map_map hΨ_meas (measurable_pi_apply 0),
      (measurePreserving_eval (fun _ : Fin 2 ↦ μ₀) 0).map_eq,
      Measure.map_congr hΨ_ae, Measure.map_id]
  have hInt0 : Integrable (fun ω ↦ maintenanceLoss 1 (1 / 2) (C 0 ω) (K 0 ω)) P := by
    have hfac : (fun ω ↦ maintenanceLoss 1 (1 / 2) (C 0 ω) (K 0 ω)) =
        fun ω ↦ Vraw 0 ω * lossFraction 1 (1 / 2) (C 0 ω) := by
      ext ω
      rw [maintenanceLoss_eq_dailyRevenue_mul_lossFraction zero_lt_one (by norm_num), hrev_eq 0]
    rw [hfac]
    have hae_le1 : ∀ᵐ ω ∂P, Vraw 0 ω ≤ 1 := by
      have hμ_le1 : ∀ᵐ p ∂μ₀, max (0 : ℝ) p.2 ≤ 1 := by
        have hcompl' : μ₀ {p : ℝ × ℝ | ¬ p ∈ Icc (0 : ℝ) (1 / 2) ×ˢ Ioo (0 : ℝ) 1} = 0 :=
          hμ₀_compl
        filter_upwards [ae_iff.2 hcompl'] with p hp
        exact max_le zero_le_one hp.2.2.le
      have hmap_le1 : ∀ᵐ p ∂Measure.map (Function.eval (0 : Fin 2)) P, max (0 : ℝ) p.2 ≤ 1 := by
        rw [(measurePreserving_eval (fun _ : Fin 2 ↦ μ₀) 0).map_eq]
        exact hμ_le1
      exact ae_of_ae_map (measurable_pi_apply (0 : Fin 2)).aemeasurable hmap_le1
    have hprod_meas : Measurable fun ω ↦ Vraw 0 ω * lossFraction 1 (1 / 2) (C 0 ω) :=
      (hVraw_meas 0).mul ((measurable_lossFraction 1 (1 / 2)).comp (hC_meas 0))
    refine (integrable_const (1 : ℝ)).mono' hprod_meas.aestronglyMeasurable ?_
    filter_upwards [hae_le1] with ω hω
    have hnn_prod : 0 ≤ Vraw 0 ω * lossFraction 1 (1 / 2) (C 0 ω) :=
      mul_nonneg (le_max_left 0 _) (lossFraction_nonneg 1 (1 / 2) (C 0 ω))
    rw [Real.norm_of_nonneg hnn_prod]
    calc Vraw 0 ω * lossFraction 1 (1 / 2) (C 0 ω)
        ≤ 1 * 1 := mul_le_mul hω
          (lossFraction_le_one zero_lt_one (by norm_num) (C 0 ω))
          (lossFraction_nonneg 1 (1 / 2) (C 0 ω)) zero_le_one
      _ = 1 := one_mul 1
  have hne : fVC (1 / 4) (1 / 2) ≠ fVC (1 / 4) 0 := by
    have hmem : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
    dsimp only [fVC]
    rw [indicator_of_mem hmem, indicator_of_mem hmem]
    norm_num
  exact ⟨Fin 2 → ℝ × ℝ, inferInstance, P, inferInstance, 1, 1 / 2, C, K, fC, fVC, S,
    minRevenueDay, fun _ ↦ 0, by norm_num, by norm_num, by norm_num, hC_meas, hK_meas,
    hC_mem, hK_nn, hCK_Indep, hCK_Id, hPDF0, hfC_nn, hfC_supp, hInt0, hS_pos, hS_zero, hAnti,
    measurable_minRevenueDay, apply_minRevenueDay_eq_orderStatistic, measurable_const,
    indepFun_const_left (0 : Fin 2) _, hne⟩

end NonVacuityWitness

end Papers.arxiv_2610_28167
