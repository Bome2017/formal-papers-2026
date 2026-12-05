module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shinji Kataoka, Kaoru Teranishi, Yasumasa
   Fujisaki, "Equivalence Between Continuous-Time Risk-Sensitive Control and Rényi Divergence
   Minimization", arXiv:2609.07045, https://arxiv.org/abs/2609.07045. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Renyi.Divergence
public import PaperLib.InformationTheory.Renyi.Gaussian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Moments.Variance
public import TauCeti.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import TauCeti.MeasureTheory.Measure.NNReal

import PaperLib.InformationTheory.Renyi.Monotonicity
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Moments.Tilted
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.InformationTheory.KullbackLeibler.Tilted
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous

/-!
# Entropic Risk-Sensitive Objectives, Rényi Divergences, and Gibbs Reference Path Measures

This module formalizes the probabilistic divergence objectives, risk-sensitive cumulant
asymptotics, Gaussian benchmark comparisons, Gibbs reference path measures, and symmetry
properties from Sections II–III of Kataoka, Teranishi, and Fujisaki (`arXiv:2609.07045`).

## Main declarations

* `entropicRiskENNReal`, `entropicRiskReal`: extended-nonnegative and real-valued entropic
  risk-sensitive objectives, their exact agreement on finite-MGF domains, risk-neutral limit
  `θ → 0`, and second-order mean–variance Taylor asymptotic.
* `hellingerIntegral_eq_lintegral_rpow_sub_one`, `toReal_renyiDiv_ofReal_eq`,
  `tendsto_renyiDiv_ofReal_nhds_one`: expectation formula for Rényi divergences in terms of
  Radon–Nikodym derivatives and two-sided convergence to Kullback–Leibler divergence at `α = 1`.
* `gaussianMeasureP`, `gaussianMeasureQ`, `gaussianMeasureR`: exact Gaussian Rényi divergence
  evaluations across orders `α ∈ {1/10, 1/2, 1, 2, 3}` and strict monotonicity of their gap.
* `pathStateCost`, `processStateCost`, `partitionFunction`, `gibbsReferenceMeasure`: cumulative
  state cost, partition function, Gibbs tilted reference path measure, pushforward compatibility,
  Radon–Nikodym chain-rule Rényi decomposition, and KL free-energy optimality.
* `toReal_renyiDiv_half_eq_neg_two_mul_log`, `renyiDiv_half_comm`,
  `forall_renyiDiv_comm_iff_eq_half`: squared Hellinger formula at `α = 1/2` and uniqueness of
  `α = 1/2` as the symmetric Rényi divergence order.

## Source correspondence

* `manuscript.tex`:
  - Section `\label{sec:problem_formulation}` (lines 194–331):
    - `\label{prob:risk_sensitive}`, `\label{eq:risk_sensitive_objective}` (lines 202–225) ->
      `entropicRiskENNReal`, `entropicRiskReal`, `continuousAt_entropicRiskReal_zero`,
      `hasDerivAt_entropicRiskReal_zero`, `tendsto_entropicRiskReal_taylor`
    - `\label{def:renyi_divergence}`, `\label{tab:renyi_values}` (lines 234–286) ->
      `hellingerIntegral_eq_lintegral_rpow_sub_one`, `toReal_renyiDiv_ofReal_eq`,
      `tendsto_renyiDiv_ofReal_nhds_one`, `gaussianMeasureP`, `gaussianMeasureQ`,
      `gaussianMeasureR`, and associated evaluations
    - `\label{eq:total_cost}`,
      `\label{eq:renyi_objective}` (lines 295–325) ->
      `pathStateCost`, `processStateCost`, `partitionFunction`, `gibbsReferenceMeasure`,
      `hellingerIntegral_gibbsReferenceMeasure_eq`, `renyiDiv_gibbsReferenceMeasure_eq`,
      `klDiv_gibbsReferenceMeasure_add_ofReal_neg_log`, `freeEnergy_eq_gibbsFreeEnergy_iff`
  - Section `\label{sec:main_result}` (lines 469–505):
    - KL control limit (lines 469–480) -> `klDiv_gibbsReferenceMeasure_add_ofReal_neg_log`
    - Order `\alpha = 0.5` Hellinger identity and symmetry uniqueness (lines 496–505) ->
      `toReal_renyiDiv_half_eq_neg_two_mul_log`, `renyiDiv_half_comm`,
      `forall_renyiDiv_comm_iff_eq_half`

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Set Topology TauCeti
open scoped ENNReal NNReal

namespace Papers.arxiv_2609_07045

/-! ### Section 1: Entropic risk-sensitive objective and risk-neutral asymptotics -/

section EntropicRisk

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Extended-nonnegative entropic risk-sensitive objective:
$\frac{1}{\theta} \log \int e^{\theta J(\omega)} \, dP(\omega)$ for $\theta \ne 0$, and
$\int J(\omega) \, dP(\omega)$ for $\theta = 0$, evaluated in $\mathbb{R}_{\ge 0}^\infty$. -/
noncomputable def entropicRiskENNReal (θ : ℝ) (P : Measure Ω) (J : Ω → ℝ) : ℝ≥0∞ :=
  if θ = 0 then ∫⁻ ω, ENNReal.ofReal (J ω) ∂P
  else ((θ⁻¹ : ℝ) * ENNReal.log (∫⁻ ω, ENNReal.ofReal (Real.exp (θ * J ω)) ∂P)).toENNReal

/-- Real-valued entropic risk-sensitive objective:
$\frac{1}{\theta} \log \mathbb{E}^P[\exp(\theta J)]$ for $\theta \ne 0$, and
$\mathbb{E}^P[J]$ for $\theta = 0$. -/
noncomputable def entropicRiskReal (θ : ℝ) (P : Measure Ω) (J : Ω → ℝ) : ℝ :=
  if θ = 0 then ∫ ω, J ω ∂P
  else (1 / θ) * Real.log (∫ ω, Real.exp (θ * J ω) ∂P)

/-- Defining formula for `entropicRiskENNReal`. -/
theorem entropicRiskENNReal_def (θ : ℝ) (P : Measure Ω) (J : Ω → ℝ) :
    entropicRiskENNReal θ P J =
      if θ = 0 then ∫⁻ ω, ENNReal.ofReal (J ω) ∂P
      else ((θ⁻¹ : ℝ) *
        ENNReal.log (∫⁻ ω, ENNReal.ofReal (Real.exp (θ * J ω)) ∂P)).toENNReal :=
  (rfl)

/-- At `θ = 0`, `entropicRiskENNReal` reduces to the Lebesgue integral of `J`. -/
@[simp, grind =]
theorem entropicRiskENNReal_zero (P : Measure Ω) (J : Ω → ℝ) :
    entropicRiskENNReal 0 P J = ∫⁻ ω, ENNReal.ofReal (J ω) ∂P := by
  rw [entropicRiskENNReal_def, ite_eq_left rfl]

/-- For `θ ≠ 0`, `entropicRiskENNReal` equals the scaled `ENNReal.log` exponential integral. -/
theorem entropicRiskENNReal_of_ne_zero {θ : ℝ} (hθ : θ ≠ 0) (P : Measure Ω) (J : Ω → ℝ) :
    entropicRiskENNReal θ P J =
      ((θ⁻¹ : ℝ) * ENNReal.log (∫⁻ ω, ENNReal.ofReal (Real.exp (θ * J ω)) ∂P)).toENNReal := by
  rw [entropicRiskENNReal_def, ite_eq_right hθ]

/-- Defining formula for `entropicRiskReal`. -/
theorem entropicRiskReal_def (θ : ℝ) (P : Measure Ω) (J : Ω → ℝ) :
    entropicRiskReal θ P J =
      if θ = 0 then ∫ ω, J ω ∂P
      else (1 / θ) * Real.log (∫ ω, Real.exp (θ * J ω) ∂P) :=
  (rfl)

/-- At `θ = 0`, `entropicRiskReal` reduces to the expectation `∫ ω, J ω ∂P`. -/
@[simp, grind =]
theorem entropicRiskReal_zero (P : Measure Ω) (J : Ω → ℝ) :
    entropicRiskReal 0 P J = ∫ ω, J ω ∂P := by
  rw [entropicRiskReal_def, ite_eq_left rfl]

/-- For `θ ≠ 0`, `entropicRiskReal` equals `(1 / θ) * Real.log (∫ ω, Real.exp (θ * J ω) ∂P)`. -/
theorem entropicRiskReal_of_ne_zero {θ : ℝ} (hθ : θ ≠ 0) (P : Measure Ω) (J : Ω → ℝ) :
    entropicRiskReal θ P J = (1 / θ) * Real.log (∫ ω, Real.exp (θ * J ω) ∂P) := by
  rw [entropicRiskReal_def, ite_eq_right hθ]

/-- For `θ ≠ 0`, `entropicRiskReal` equals `cgf J P θ / θ`. -/
theorem entropicRiskReal_eq_cgf_div {θ : ℝ} (hθ : θ ≠ 0) (P : Measure Ω) (J : Ω → ℝ) :
    entropicRiskReal θ P J = cgf J P θ / θ := by
  rw [entropicRiskReal_of_ne_zero hθ, cgf, mgf]
  ring

/-- At `θ = 0`, `entropicRiskENNReal` equals `ENNReal.ofReal (entropicRiskReal 0 P J)` whenever
`J` is nonnegative a.e. and `P`-integrable. -/
theorem entropicRiskENNReal_zero_eq_ofReal {J : Ω → ℝ}
    (hJ0 : 0 ≤ᵐ[P] J) (hJint : Integrable J P) :
    entropicRiskENNReal 0 P J = ENNReal.ofReal (entropicRiskReal 0 P J) ∧
      0 ≤ entropicRiskReal 0 P J := by
  rw [entropicRiskENNReal_zero, entropicRiskReal_zero,
    ofReal_integral_eq_lintegral_ofReal hJint hJ0]
  exact ⟨rfl, integral_nonneg_of_ae hJ0⟩

/-- For any probability measure `P`, nonnegative a.e. measurable `J`, and `θ ≤ 0`, the tilted
weight `ω ↦ Real.exp (θ * J ω)` is bounded a.e. by `1` and therefore `P`-integrable. -/
theorem integrable_exp_mul_of_nonpos [IsProbabilityMeasure P] {J : Ω → ℝ}
    (hJm : AEMeasurable J P) (hJ0 : 0 ≤ᵐ[P] J) {θ : ℝ} (hθ : θ ≤ 0) :
    Integrable (fun ω ↦ Real.exp (θ * J ω)) P := by
  refine (integrable_const (1 : ℝ)).mono'
    (Real.measurable_exp.comp_aemeasurable (hJm.const_mul θ)).aestronglyMeasurable ?_
  filter_upwards [hJ0] with ω hω
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg hθ hω

private lemma entropicRisk_bridge_of_integrable [IsProbabilityMeasure P] {J : Ω → ℝ}
    {θ : ℝ} (hθ : θ ≠ 0) (hint : Integrable (fun ω ↦ Real.exp (θ * J ω)) P) :
    entropicRiskENNReal θ P J = ENNReal.ofReal (entropicRiskReal θ P J) := by
  have hpos : 0 < ∫ ω, Real.exp (θ * J ω) ∂P := mgf_pos hint
  have hlint : ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * J ω)) ∂P =
      ENNReal.ofReal (∫ ω, Real.exp (θ * J ω) ∂P) :=
    (ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun ω ↦ (Real.exp_pos _).le)).symm
  rw [entropicRiskENNReal_of_ne_zero hθ, entropicRiskReal_of_ne_zero hθ, hlint,
    ENNReal.log_ofReal_of_pos hpos, ← EReal.coe_mul, EReal.real_coe_toENNReal, one_div]

/-- In the risk-seeking regime `θ < 0` on a probability space with `0 ≤ᵐ[P] J`,
`entropicRiskReal θ P J` is nonnegative. -/
theorem entropicRiskReal_nonneg_of_neg [IsProbabilityMeasure P] {J : Ω → ℝ}
    (hJm : AEMeasurable J P) (hJ0 : 0 ≤ᵐ[P] J) {θ : ℝ} (hθ : θ < 0) :
    0 ≤ entropicRiskReal θ P J := by
  have hint := integrable_exp_mul_of_nonpos hJm hJ0 hθ.le
  have hpos : 0 < ∫ ω, Real.exp (θ * J ω) ∂P := mgf_pos hint
  have hle1 : ∫ ω, Real.exp (θ * J ω) ∂P ≤ 1 := by
    refine (integral_mono_ae hint (integrable_const (1 : ℝ)) ?_).trans_eq (by simp)
    filter_upwards [hJ0] with ω hω
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hθ.le hω)
  rw [entropicRiskReal_of_ne_zero hθ.ne]
  exact mul_nonneg_of_nonpos_of_nonpos (div_nonpos_of_nonneg_of_nonpos zero_le_one hθ.le)
    (Real.log_nonpos hpos.le hle1)

/-- In the risk-seeking regime `θ < 0` with `0 ≤ᵐ[P] J`, `entropicRiskENNReal` agrees with
`ENNReal.ofReal (entropicRiskReal θ P J)`. -/
theorem entropicRiskENNReal_eq_ofReal_of_neg [IsProbabilityMeasure P] {J : Ω → ℝ}
    (hJm : AEMeasurable J P) (hJ0 : 0 ≤ᵐ[P] J) {θ : ℝ} (hθ : θ < 0) :
    entropicRiskENNReal θ P J = ENNReal.ofReal (entropicRiskReal θ P J) :=
  entropicRisk_bridge_of_integrable hθ.ne (integrable_exp_mul_of_nonpos hJm hJ0 hθ.le)

/-- In the risk-seeking regime `θ < 0` with `0 ≤ᵐ[P] J`, `entropicRiskENNReal` is finite. -/
theorem entropicRiskENNReal_ne_top_of_neg [IsProbabilityMeasure P] {J : Ω → ℝ}
    (hJm : AEMeasurable J P) (hJ0 : 0 ≤ᵐ[P] J) {θ : ℝ} (hθ : θ < 0) :
    entropicRiskENNReal θ P J ≠ ∞ := by
  rw [entropicRiskENNReal_eq_ofReal_of_neg hJm hJ0 hθ]
  exact ENNReal.ofReal_ne_top

/-- In the risk-averse regime `0 < θ` with `0 ≤ᵐ[P] J`, `entropicRiskReal θ P J ≥ 0` whenever
`Real.exp (θ * J)` is integrable. -/
theorem entropicRiskReal_nonneg_of_pos [IsProbabilityMeasure P] {J : Ω → ℝ}
    (hJ0 : 0 ≤ᵐ[P] J) {θ : ℝ} (hθ : 0 < θ)
    (hint : Integrable (fun ω ↦ Real.exp (θ * J ω)) P) :
    0 ≤ entropicRiskReal θ P J := by
  have hge1 : 1 ≤ ∫ ω, Real.exp (θ * J ω) ∂P := by
    refine (by simp : (1 : ℝ) = ∫ _, (1 : ℝ) ∂P).trans_le
      (integral_mono_ae (integrable_const (1 : ℝ)) hint ?_)
    filter_upwards [hJ0] with ω hω
    exact Real.one_le_exp (mul_nonneg hθ.le hω)
  rw [entropicRiskReal_of_ne_zero hθ.ne']
  exact mul_nonneg (by positivity) (Real.log_nonneg hge1)

/-- In the risk-averse regime `0 < θ`, `entropicRiskENNReal` agrees with
`ENNReal.ofReal (entropicRiskReal θ P J)` whenever `Real.exp (θ * J)` is integrable. -/
theorem entropicRiskENNReal_eq_ofReal_of_pos [IsProbabilityMeasure P] {J : Ω → ℝ}
    {θ : ℝ} (hθ : 0 < θ) (hint : Integrable (fun ω ↦ Real.exp (θ * J ω)) P) :
    entropicRiskENNReal θ P J = ENNReal.ofReal (entropicRiskReal θ P J) :=
  entropicRisk_bridge_of_integrable hθ.ne' hint

/-- In the risk-averse regime `0 < θ`, if `Real.exp (θ * J)` is not integrable then
`entropicRiskENNReal θ P J = ∞`. -/
theorem entropicRiskENNReal_eq_top_of_not_integrable {J : Ω → ℝ}
    (hJm : AEMeasurable J P) {θ : ℝ} (hθ : 0 < θ)
    (hnint : ¬ Integrable (fun ω ↦ Real.exp (θ * J ω)) P) :
    entropicRiskENNReal θ P J = ∞ := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ Real.exp (θ * J ω)) P :=
    (Real.measurable_exp.comp_aemeasurable (hJm.const_mul θ)).aestronglyMeasurable
  have htop : ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * J ω)) ∂P = ∞ := by
    by_contra hne
    exact hnint ((lintegral_ofReal_ne_top_iff_integrable hmeas
      (ae_of_all _ fun ω ↦ (Real.exp_pos _).le)).1 hne)
  rw [entropicRiskENNReal_of_ne_zero hθ.ne', htop, ENNReal.log_top,
    EReal.coe_mul_top_of_pos (inv_pos.2 hθ)]
  exact EReal.toENNReal_top

/-- In the risk-averse regime `0 < θ`, `entropicRiskENNReal θ P J` is finite if and only if
`ω ↦ Real.exp (θ * J ω)` is `P`-integrable. -/
theorem entropicRiskENNReal_ne_top_iff_of_pos [IsProbabilityMeasure P] {J : Ω → ℝ}
    (hJm : AEMeasurable J P) {θ : ℝ} (hθ : 0 < θ) :
    entropicRiskENNReal θ P J ≠ ∞ ↔ Integrable (fun ω ↦ Real.exp (θ * J ω)) P := by
  refine ⟨fun hne ↦ ?_, fun hint ↦ ?_⟩
  · by_contra hnint
    exact hne (entropicRiskENNReal_eq_top_of_not_integrable hJm hθ hnint)
  · rw [entropicRiskENNReal_eq_ofReal_of_pos hθ hint]
    exact ENNReal.ofReal_ne_top

private lemma zero_mem_interior_integrableExpSet_of_abs {J : Ω → ℝ}
    (hJm : AEMeasurable J P) (hδ : ∃ δ > 0, Integrable (fun ω ↦ Real.exp (δ * |J ω|)) P) :
    (0 : ℝ) ∈ interior (integrableExpSet J P) := by
  obtain ⟨δ, hδ_pos, hδ_int⟩ := hδ
  have hint_pos : Integrable (fun ω ↦ Real.exp (δ * J ω)) P := by
    refine hδ_int.mono'
      (Real.measurable_exp.comp_aemeasurable (hJm.const_mul δ)).aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_abs_self _) hδ_pos.le)
  have hint_neg : Integrable (fun ω ↦ Real.exp (-δ * J ω)) P := by
    refine hδ_int.mono'
      (Real.measurable_exp.comp_aemeasurable (hJm.const_mul (-δ))).aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.mpr ?_
    rw [neg_mul, ← mul_neg]
    exact mul_le_mul_of_nonneg_left (neg_le_abs _) hδ_pos.le
  rw [mem_interior_iff_mem_nhds, mem_nhds_iff_exists_Ioo_subset]
  refine ⟨-δ, δ, ⟨neg_lt_zero.2 hδ_pos, hδ_pos⟩, fun t ht ↦ ?_⟩
  refine integrable_exp_mul_of_abs_le hint_pos hint_neg ?_
  rw [abs_of_pos hδ_pos]
  exact (abs_lt.2 ht).le

private lemma zero_mem_interior_of_nonneg {J : Ω → ℝ}
    (hJ0 : 0 ≤ᵐ[P] J) (hδ : ∃ δ > 0, Integrable (fun ω ↦ Real.exp (δ * J ω)) P) :
    (0 : ℝ) ∈ interior (integrableExpSet J P) := by
  obtain ⟨δ, hδ_pos, hδ_int⟩ := hδ
  have hJm : AEMeasurable J P :=
    Real.aemeasurable_of_aemeasurable_exp_mul hδ_pos.ne' hδ_int.1.aemeasurable
  have hδ_abs : Integrable (fun ω ↦ Real.exp (δ * |J ω|)) P := by
    refine hδ_int.congr ?_
    filter_upwards [hJ0] with ω hω
    rw [abs_of_nonneg hω]
  exact zero_mem_interior_integrableExpSet_of_abs hJm ⟨δ, hδ_pos, hδ_abs⟩

private lemma entropicRiskReal_eq_dslope_cgf [IsProbabilityMeasure P] {J : Ω → ℝ}
    (h0 : (0 : ℝ) ∈ interior (integrableExpSet J P)) :
    (fun θ ↦ entropicRiskReal θ P J) = dslope (cgf J P) 0 := by
  ext θ
  by_cases hθ : θ = 0
  · subst hθ
    rw [entropicRiskReal_zero, dslope_same, deriv_cgf_zero h0, probReal_univ, div_one]
  · rw [entropicRiskReal_eq_cgf_div hθ, dslope_of_ne _ hθ, slope_def_field, sub_zero, cgf_zero,
      sub_zero]

private lemma continuousAt_entropicRiskReal_zero_of_mem_interior [IsProbabilityMeasure P]
    {J : Ω → ℝ} (h0 : (0 : ℝ) ∈ interior (integrableExpSet J P)) :
    ContinuousAt (fun θ ↦ entropicRiskReal θ P J) 0 := by
  rw [entropicRiskReal_eq_dslope_cgf h0, continuousAt_dslope_same]
  exact (analyticAt_cgf h0).differentiableAt

private lemma hasDerivAt_entropicRiskReal_zero_of_mem_interior [IsProbabilityMeasure P]
    {J : Ω → ℝ} (h0 : (0 : ℝ) ∈ interior (integrableExpSet J P)) :
    HasDerivAt (fun θ ↦ entropicRiskReal θ P J) ((1 / 2) * variance J P) 0 := by
  obtain ⟨r, hr, hs_sub⟩ := Metric.isOpen_iff.1 isOpen_interior 0 h0
  let s : Set ℝ := Metric.ball (0 : ℝ) r
  have hs_open : IsOpen s := Metric.isOpen_ball
  have h0s : (0 : ℝ) ∈ s := Metric.mem_ball_self hr
  have h_an : AnalyticOn ℝ (cgf J P) s := analyticOn_cgf.mono hs_sub
  have h_cd : ContDiffOn ℝ 2 (cgf J P) s := h_an.contDiffOn hs_open.uniqueDiffOn
  have h_tay0 := Real.taylor_tendsto (convex_ball 0 r) h0s h_cd
  rw [nhdsWithin_eq_nhds.2 (hs_open.mem_nhds h0s)] at h_tay0
  have h_tay := h_tay0.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
  have h_id0 : iteratedDerivWithin 0 (cgf J P) s 0 = 0 := by
    rw [iteratedDerivWithin_of_isOpen hs_open h0s, iteratedDeriv_zero, cgf_zero]
  have h_id1 : iteratedDerivWithin 1 (cgf J P) s 0 = ∫ ω, J ω ∂P := by
    rw [iteratedDerivWithin_of_isOpen hs_open h0s, iteratedDeriv_one, deriv_cgf_zero h0,
      probReal_univ, div_one]
  have h_id2 : iteratedDerivWithin 2 (cgf J P) s 0 = variance J P := by
    rw [iteratedDerivWithin_of_isOpen hs_open h0s, ← variance_tilted_mul (X := J) (μ := P) h0]
    congr 1
    have h0_eq : (fun ω : Ω ↦ (0 : ℝ) * J ω) = 0 := by ext; simp
    rw [h0_eq, tilted_zero P]
  have h_eval : ∀ θ : ℝ, taylorWithinEval (cgf J P) 2 s 0 θ =
      θ * (∫ ω, J ω ∂P) + (θ ^ 2 / 2) * variance J P := by
    intro θ
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one, h_id0,
      smul_eq_mul, mul_zero, zero_add, Nat.factorial_one, sub_zero, pow_one, one_mul, h_id1,
      Nat.factorial_two, Nat.cast_ofNat, h_id2]
    ring
  rw [hasDerivAt_iff_tendsto_slope, ← tendsto_sub_nhds_zero_iff]
  refine h_tay.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with θ hθ
  have hθ0 : θ ≠ 0 := hθ
  rw [h_eval θ, slope_def_field, sub_zero, entropicRiskReal_zero, entropicRiskReal_eq_cgf_div hθ0]
  field_simp
  ring

private lemma tendsto_nhdsNE_zero_of_continuousAt {J : Ω → ℝ}
    (hc : ContinuousAt (fun θ ↦ entropicRiskReal θ P J) 0) :
    Tendsto (fun θ ↦ (1 / θ) * Real.log (∫ ω, Real.exp (θ * J ω) ∂P))
      (𝓝[≠] 0) (𝓝 (∫ ω, J ω ∂P)) := by
  have h := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
  rw [entropicRiskReal_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with θ hθ
  exact entropicRiskReal_of_ne_zero hθ P J

private lemma tendsto_taylor_of_hasDerivAt {J : Ω → ℝ}
    (hd : HasDerivAt (fun θ ↦ entropicRiskReal θ P J) ((1 / 2) * variance J P) 0) :
    Tendsto (fun θ ↦ (entropicRiskReal θ P J - (∫ ω, J ω ∂P + (θ / 2) * variance J P)) / θ)
      (𝓝[≠] 0) (𝓝 0) := by
  have h := hd.tendsto_slope
  rw [← tendsto_sub_nhds_zero_iff] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with θ hθ
  have hθ0 : θ ≠ 0 := hθ
  rw [slope_def_field, sub_zero, entropicRiskReal_zero]
  field_simp
  ring

/-- **Risk-neutral continuity at `θ = 0`**: when `J` has a two-sided exponential moment around
`0`, `θ ↦ entropicRiskReal θ P J` is continuous at `0`. -/
theorem continuousAt_entropicRiskReal_zero [IsProbabilityMeasure P] {J : Ω → ℝ}
    (hJm : AEMeasurable J P) (hδ : ∃ δ > 0, Integrable (fun ω ↦ Real.exp (δ * |J ω|)) P) :
    ContinuousAt (fun θ ↦ entropicRiskReal θ P J) 0 :=
  continuousAt_entropicRiskReal_zero_of_mem_interior
    (zero_mem_interior_integrableExpSet_of_abs hJm hδ)

/-- **Risk-neutral limit (`θ → 0`)**:
$\lim_{\theta \to 0} \frac{1}{\theta} \log \mathbb{E}^P[\exp(\theta J)] = \mathbb{E}^P[J]$. -/
theorem tendsto_entropicRiskReal_nhdsNE_zero [IsProbabilityMeasure P] {J : Ω → ℝ}
    (hJm : AEMeasurable J P) (hδ : ∃ δ > 0, Integrable (fun ω ↦ Real.exp (δ * |J ω|)) P) :
    Tendsto (fun θ ↦ (1 / θ) * Real.log (∫ ω, Real.exp (θ * J ω) ∂P))
      (𝓝[≠] 0) (𝓝 (∫ ω, J ω ∂P)) :=
  tendsto_nhdsNE_zero_of_continuousAt (continuousAt_entropicRiskReal_zero hJm hδ)

/-- **First derivative at `θ = 0`**: the derivative of `θ ↦ entropicRiskReal θ P J` at `θ = 0`
equals $\frac{1}{2} \mathrm{Var}_P(J)$. -/
theorem hasDerivAt_entropicRiskReal_zero [IsProbabilityMeasure P] {J : Ω → ℝ}
    (hJm : AEMeasurable J P) (hδ : ∃ δ > 0, Integrable (fun ω ↦ Real.exp (δ * |J ω|)) P) :
    HasDerivAt (fun θ ↦ entropicRiskReal θ P J) ((1 / 2) * variance J P) 0 :=
  hasDerivAt_entropicRiskReal_zero_of_mem_interior
    (zero_mem_interior_integrableExpSet_of_abs hJm hδ)

/-- **Second-order mean–variance Taylor asymptotic at `θ = 0`**:
$\frac{1}{\theta} \log \mathbb{E}^P[\exp(\theta J)]
  = \mathbb{E}^P[J] + \frac{\theta}{2} \mathrm{Var}_P(J) + o(\theta)$ as $\theta \to 0$. -/
theorem tendsto_entropicRiskReal_taylor [IsProbabilityMeasure P] {J : Ω → ℝ}
    (hJm : AEMeasurable J P) (hδ : ∃ δ > 0, Integrable (fun ω ↦ Real.exp (δ * |J ω|)) P) :
    Tendsto (fun θ ↦ (entropicRiskReal θ P J - (∫ ω, J ω ∂P + (θ / 2) * variance J P)) / θ)
      (𝓝[≠] 0) (𝓝 0) :=
  tendsto_taylor_of_hasDerivAt (hasDerivAt_entropicRiskReal_zero hJm hδ)

/-- Risk-neutral continuity at `θ = 0` for nonnegative a.e. cost `J` with an exponential
moment at some `δ > 0`. -/
theorem continuousAt_entropicRiskReal_zero_of_nonneg [IsProbabilityMeasure P] {J : Ω → ℝ}
    (hJ0 : 0 ≤ᵐ[P] J) (hδ : ∃ δ > 0, Integrable (fun ω ↦ Real.exp (δ * J ω)) P) :
    ContinuousAt (fun θ ↦ entropicRiskReal θ P J) 0 :=
  continuousAt_entropicRiskReal_zero_of_mem_interior (zero_mem_interior_of_nonneg hJ0 hδ)

/-- Risk-neutral limit `θ → 0` for nonnegative a.e. cost `J` with an exponential moment at some
`δ > 0`. -/
theorem tendsto_entropicRiskReal_nhdsNE_zero_of_nonneg [IsProbabilityMeasure P] {J : Ω → ℝ}
    (hJ0 : 0 ≤ᵐ[P] J) (hδ : ∃ δ > 0, Integrable (fun ω ↦ Real.exp (δ * J ω)) P) :
    Tendsto (fun θ ↦ (1 / θ) * Real.log (∫ ω, Real.exp (θ * J ω) ∂P))
      (𝓝[≠] 0) (𝓝 (∫ ω, J ω ∂P)) :=
  tendsto_nhdsNE_zero_of_continuousAt (continuousAt_entropicRiskReal_zero_of_nonneg hJ0 hδ)

/-- First derivative `(1 / 2) * Var_P(J)` at `θ = 0` for nonnegative a.e. cost `J`. -/
theorem hasDerivAt_entropicRiskReal_zero_of_nonneg [IsProbabilityMeasure P] {J : Ω → ℝ}
    (hJ0 : 0 ≤ᵐ[P] J) (hδ : ∃ δ > 0, Integrable (fun ω ↦ Real.exp (δ * J ω)) P) :
    HasDerivAt (fun θ ↦ entropicRiskReal θ P J) ((1 / 2) * variance J P) 0 :=
  hasDerivAt_entropicRiskReal_zero_of_mem_interior (zero_mem_interior_of_nonneg hJ0 hδ)

/-- Second-order mean–variance Taylor asymptotic at `θ = 0` for nonnegative a.e. cost `J`. -/
theorem tendsto_entropicRiskReal_taylor_of_nonneg [IsProbabilityMeasure P] {J : Ω → ℝ}
    (hJ0 : 0 ≤ᵐ[P] J) (hδ : ∃ δ > 0, Integrable (fun ω ↦ Real.exp (δ * J ω)) P) :
    Tendsto (fun θ ↦ (entropicRiskReal θ P J - (∫ ω, J ω ∂P + (θ / 2) * variance J P)) / θ)
      (𝓝[≠] 0) (𝓝 0) :=
  tendsto_taylor_of_hasDerivAt (hasDerivAt_entropicRiskReal_zero_of_nonneg hJ0 hδ)

end EntropicRisk

/-! ### Section 2: Rényi divergence expectation formula, `α → 1` limit, and Gaussian benchmark -/

section RenyiExpectationAndGaussian

variable {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω}

/-- **Expectation representation of the Hellinger integral**: when `P ≪ Q` and `α > 0`,
$H_\alpha(P \Vert Q) = \int (dP/dQ)^{\alpha - 1} \, dP$. -/
theorem hellingerIntegral_eq_lintegral_rpow_sub_one [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hPQ : P ≪ Q) {α : ℝ} (hα : 0 < α) :
    hellingerIntegral α P Q = ∫⁻ ω, P.rnDeriv Q ω ^ (α - 1) ∂P := by
  rw [hellingerIntegral_of_pos_of_ac hα hPQ]
  conv_rhs =>
    arg 1
    rw [← Measure.withDensity_rnDeriv_eq P Q hPQ]
  rw [lintegral_withDensity_eq_lintegral_mul₀ (Measure.measurable_rnDeriv P Q).aemeasurable
    ((Measure.measurable_rnDeriv P Q).pow_const (α - 1)).aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.rnDeriv_ne_top P Q] with ω hω_top
  rcases eq_or_ne (P.rnDeriv Q ω) 0 with hω0 | hω0
  · simp [hω0, ENNReal.zero_rpow_of_pos hα]
  · calc P.rnDeriv Q ω ^ α
        = P.rnDeriv Q ω ^ ((1 : ℝ) + (α - 1)) := by congr 1; ring
      _ = P.rnDeriv Q ω ^ (1 : ℝ) * P.rnDeriv Q ω ^ (α - 1) :=
        ENNReal.rpow_add _ _ hω0 hω_top
      _ = P.rnDeriv Q ω * P.rnDeriv Q ω ^ (α - 1) := by rw [ENNReal.rpow_one]

/-- Extended-nonnegative Rényi divergence expressed via the `P`-expectation of
$(dP/dQ)^{\alpha - 1}$ when `P ≪ Q`, `α > 0`, and `α ≠ 1`. -/
theorem renyiDiv_ofReal_eq_lintegral_rpow_sub_one [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hPQ : P ≪ Q) {α : ℝ} (hα : 0 < α) (hα1 : α ≠ 1) :
    renyiDiv (ENNReal.ofReal α) P Q =
      (((α - 1)⁻¹ : ℝ) * ENNReal.log (∫⁻ ω, P.rnDeriv Q ω ^ (α - 1) ∂P)).toENNReal := by
  rw [renyiDiv_ofReal hα hα1, hellingerIntegral_eq_lintegral_rpow_sub_one hPQ hα]

private lemma hellingerIntegral_ne_zero_of_ac [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hPQ : P ≪ Q) {α : ℝ} (hα : 0 < α) : hellingerIntegral α P Q ≠ 0 := by
  rcases le_or_gt α 1 with hα1 | hα1
  · rw [ne_eq, hellingerIntegral_eq_zero_iff hα.le hα1]
    intro ⟨s, hs, hPs, hQsc⟩
    have h1 : P Set.univ = 0 := by
      rw [← Set.union_compl_self s, measure_union disjoint_compl_right hs.compl, hPs,
        hPQ hQsc, add_zero]
    simp at h1
  · exact (zero_lt_one.trans_le (one_le_hellingerIntegral hα1)).ne'

private lemma hellingerIntegral_ne_top_of_renyiDiv_ne_top [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {α : ℝ} (hα : 0 < α) (hα1 : α ≠ 1)
    (hfin : renyiDiv (ENNReal.ofReal α) P Q ≠ ∞) : hellingerIntegral α P Q ≠ ∞ := by
  rcases lt_or_gt_of_ne hα1 with hlt | hgt
  · exact ((hellingerIntegral_le_one hlt.le).trans_lt ENNReal.one_lt_top).ne
  · intro htop
    apply hfin
    rw [renyiDiv_ofReal hα hα1, htop, ENNReal.log_top,
      EReal.coe_mul_top_of_pos (inv_pos.2 (sub_pos.2 hgt)), EReal.toENNReal_top]

private lemma ae_rnDeriv_rpow_sub_one_eq_ofReal [SigmaFinite P] [SigmaFinite Q] (hPQ : P ≪ Q)
    (α : ℝ) :
    (fun ω ↦ P.rnDeriv Q ω ^ (α - 1)) =ᵐ[P]
      fun ω ↦ ENNReal.ofReal ((P.rnDeriv Q ω).toReal ^ (α - 1)) := by
  filter_upwards [Measure.rnDeriv_pos hPQ, hPQ.ae_le (Measure.rnDeriv_lt_top P Q)] with ω h0 ht
  conv_lhs => rw [← ENNReal.ofReal_toReal ht.ne]
  rw [← ENNReal.ofReal_rpow_of_pos (ENNReal.toReal_pos h0.ne' ht.ne)]

/-- Whenever `P ≪ Q` and $D_\alpha(P \Vert Q) < \infty$ for `α > 0`, `α ≠ 1`, the function
$\omega \mapsto (dP/dQ)(\omega)^{\alpha - 1}$ is `P`-integrable. -/
theorem integrable_toReal_rnDeriv_rpow_sub_one_of_renyiDiv_ne_top [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hPQ : P ≪ Q) {α : ℝ} (hα : 0 < α) (hα1 : α ≠ 1)
    (hfin : renyiDiv (ENNReal.ofReal α) P Q ≠ ∞) :
    Integrable (fun ω ↦ (P.rnDeriv Q ω).toReal ^ (α - 1)) P := by
  have hH_top := hellingerIntegral_ne_top_of_renyiDiv_ne_top hα hα1 hfin
  have hlint : ∫⁻ ω, ENNReal.ofReal ((P.rnDeriv Q ω).toReal ^ (α - 1)) ∂P ≠ ∞ := by
    rwa [← lintegral_congr_ae (ae_rnDeriv_rpow_sub_one_eq_ofReal hPQ α),
      ← hellingerIntegral_eq_lintegral_rpow_sub_one hPQ hα]
  refine (lintegral_ofReal_ne_top_iff_integrable ?_
    (ae_of_all _ fun _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _)).1 hlint
  exact ((Measure.measurable_rnDeriv P Q).ennreal_toReal.pow_const (α - 1)).aestronglyMeasurable

/-- Whenever `P ≪ Q` and $D_\alpha(P \Vert Q) < \infty$ (`α > 0`, `α ≠ 1`), the `P`-expectation
of $(dP/dQ)^{\alpha - 1}$ is strictly positive. -/
theorem integral_toReal_rnDeriv_rpow_sub_one_pos [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hPQ : P ≪ Q) {α : ℝ} (hα : 0 < α) (hα1 : α ≠ 1)
    (hfin : renyiDiv (ENNReal.ofReal α) P Q ≠ ∞) :
    0 < ∫ ω, (P.rnDeriv Q ω).toReal ^ (α - 1) ∂P := by
  have hint := integrable_toReal_rnDeriv_rpow_sub_one_of_renyiDiv_ne_top hPQ hα hα1 hfin
  have hH_ne0 := hellingerIntegral_ne_zero_of_ac hPQ hα
  rw [hellingerIntegral_eq_lintegral_rpow_sub_one hPQ hα,
    lintegral_congr_ae (ae_rnDeriv_rpow_sub_one_eq_ofReal hPQ α),
    ← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _)] at hH_ne0
  simpa only [ne_eq, ENNReal.ofReal_eq_zero, not_le] using hH_ne0

/-- **Real-valued expectation formula for Rényi divergence**: when `P ≪ Q` and
$D_\alpha(P \Vert Q) < \infty$ (`α > 0`, `α ≠ 1`),
$D_\alpha(P \Vert Q) = \frac{1}{\alpha - 1} \log \mathbb{E}^P[(dP/dQ)^{\alpha - 1}]$. -/
theorem toReal_renyiDiv_ofReal_eq [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hPQ : P ≪ Q) {α : ℝ} (hα : 0 < α) (hα1 : α ≠ 1)
    (hfin : renyiDiv (ENNReal.ofReal α) P Q ≠ ∞) :
    (renyiDiv (ENNReal.ofReal α) P Q).toReal =
      (1 / (α - 1)) * Real.log (∫ ω, (P.rnDeriv Q ω).toReal ^ (α - 1) ∂P) := by
  have hint := integrable_toReal_rnDeriv_rpow_sub_one_of_renyiDiv_ne_top hPQ hα hα1 hfin
  have hpos := integral_toReal_rnDeriv_rpow_sub_one_pos hPQ hα hα1 hfin
  have hH_eq : hellingerIntegral α P Q = ENNReal.ofReal (∫ ω, (P.rnDeriv Q ω).toReal ^ (α - 1) ∂P)
      := by
    rw [hellingerIntegral_eq_lintegral_rpow_sub_one hPQ hα,
      lintegral_congr_ae (ae_rnDeriv_rpow_sub_one_eq_ofReal hPQ α),
      ← ofReal_integral_eq_lintegral_ofReal hint
        (ae_of_all _ fun _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _)]
  have hnn : 0 ≤ (α - 1)⁻¹ * Real.log (∫ ω, (P.rnDeriv Q ω).toReal ^ (α - 1) ∂P) := by
    rcases lt_or_gt_of_ne hα1 with hlt | hgt
    · have hH_le : ENNReal.ofReal (∫ ω, (P.rnDeriv Q ω).toReal ^ (α - 1) ∂P) ≤ 1 :=
        hH_eq ▸ hellingerIntegral_le_one hlt.le
      have hr_le : ∫ ω, (P.rnDeriv Q ω).toReal ^ (α - 1) ∂P ≤ 1 := by
        simpa [ENNReal.ofReal_le_one] using hH_le
      exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.2 (sub_nonpos.2 hlt.le))
        (Real.log_nonpos hpos.le hr_le)
    · have hH_ge : 1 ≤ ENNReal.ofReal (∫ ω, (P.rnDeriv Q ω).toReal ^ (α - 1) ∂P) :=
        hH_eq ▸ one_le_hellingerIntegral hgt
      have hr_ge : 1 ≤ ∫ ω, (P.rnDeriv Q ω).toReal ^ (α - 1) ∂P := by
        simpa [ENNReal.one_le_ofReal] using hH_ge
      exact mul_nonneg (inv_nonneg.2 (sub_nonneg.2 hgt.le)) (Real.log_nonneg hr_ge)
  rw [renyiDiv_ofReal hα hα1, hH_eq, ENNReal.log_ofReal_of_pos hpos, ← EReal.coe_mul,
    EReal.real_coe_toENNReal, ENNReal.toReal_ofReal hnn, one_div]

/-- **Two-sided KL limit at `α = 1`**: if $D_{\alpha_0}(P \Vert Q) < \infty$ for some
$\alpha_0 > 1$, then $\lim_{\alpha \to 1} D_\alpha(P \Vert Q) = D_{\mathrm{KL}}(P \Vert Q)$. -/
theorem tendsto_renyiDiv_ofReal_nhds_one [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {α₀ : ℝ} (hα₀ : 1 < α₀) (hfin : renyiDiv (ENNReal.ofReal α₀) P Q ≠ ∞) :
    Tendsto (fun α : ℝ ↦ renyiDiv (ENNReal.ofReal α) P Q) (𝓝 1) (𝓝 (klDiv P Q)) := by
  have hlt : Tendsto (fun α : ℝ ↦ renyiDiv (ENNReal.ofReal α) P Q) (𝓝[<] 1) (𝓝 (klDiv P Q)) :=
    tendsto_renyiDiv_ofReal_nhdsLT_one
  have hgt : Tendsto (fun α : ℝ ↦ renyiDiv (ENNReal.ofReal α) P Q) (𝓝[>] 1) (𝓝 (klDiv P Q)) :=
    tendsto_renyiDiv_ofReal_nhdsGT_one hα₀ hfin
  have hne : ContinuousWithinAt (fun α : ℝ ↦ renyiDiv (ENNReal.ofReal α) P Q) {1}ᶜ 1 := by
    change Tendsto (fun α : ℝ ↦ renyiDiv (ENNReal.ofReal α) P Q) (𝓝[≠] 1)
      (𝓝 (renyiDiv (ENNReal.ofReal 1) P Q))
    rw [ENNReal.ofReal_one, renyiDiv_one, ← Set.Iio_union_Ioi, nhdsWithin_union]
    exact hlt.sup hgt
  simpa only [ENNReal.ofReal_one, renyiDiv_one] using (continuousWithinAt_compl_self.1 hne).tendsto

/-- Standard normal distribution $\mathcal{N}(0, 1)$ used in the Gaussian benchmark comparison. -/
noncomputable def gaussianMeasureP : Measure ℝ := gaussianReal 0 1

/-- Normal distribution $\mathcal{N}(2, 1)$ used in the Gaussian benchmark comparison. -/
noncomputable def gaussianMeasureQ : Measure ℝ := gaussianReal 2 1

/-- Normal distribution $\mathcal{N}(3, 1)$ used in the Gaussian benchmark comparison. -/
noncomputable def gaussianMeasureR : Measure ℝ := gaussianReal 3 1

/-- Defining identity for `gaussianMeasureP`. -/
theorem gaussianMeasureP_def : gaussianMeasureP = gaussianReal 0 1 := (rfl)

/-- Defining identity for `gaussianMeasureQ`. -/
theorem gaussianMeasureQ_def : gaussianMeasureQ = gaussianReal 2 1 := (rfl)

/-- Defining identity for `gaussianMeasureR`. -/
theorem gaussianMeasureR_def : gaussianMeasureR = gaussianReal 3 1 := (rfl)

instance : IsProbabilityMeasure gaussianMeasureP := by
  rw [gaussianMeasureP_def]; infer_instance

instance : IsProbabilityMeasure gaussianMeasureQ := by
  rw [gaussianMeasureQ_def]; infer_instance

instance : IsProbabilityMeasure gaussianMeasureR := by
  rw [gaussianMeasureR_def]; infer_instance

/-- Closed-form Rényi divergence $D_\alpha(\mathcal{N}(0, 1) \Vert \mathcal{N}(2, 1)) = 2\alpha$
for all $\alpha > 0$. -/
theorem renyiDiv_gaussianMeasureP_gaussianMeasureQ {α : ℝ} (hα : 0 < α) :
    renyiDiv (ENNReal.ofReal α) gaussianMeasureP gaussianMeasureQ = ENNReal.ofReal (2 * α) := by
  rw [gaussianMeasureP_def, gaussianMeasureQ_def,
    renyiDiv_gaussianReal_same_var (0 : ℝ) (2 : ℝ) one_ne_zero hα]
  congr 1
  simp only [NNReal.coe_one]
  ring

/-- Closed-form Rényi divergence
$D_\alpha(\mathcal{N}(0, 1) \Vert \mathcal{N}(3, 1)) = \frac{9}{2}\alpha$ for all $\alpha > 0$. -/
theorem renyiDiv_gaussianMeasureP_gaussianMeasureR {α : ℝ} (hα : 0 < α) :
    renyiDiv (ENNReal.ofReal α) gaussianMeasureP gaussianMeasureR =
      ENNReal.ofReal ((9 / 2) * α) := by
  rw [gaussianMeasureP_def, gaussianMeasureR_def,
    renyiDiv_gaussianReal_same_var (0 : ℝ) (3 : ℝ) one_ne_zero hα]
  congr 1
  simp only [NNReal.coe_one]
  ring

/-- Kullback–Leibler divergence $D_{\mathrm{KL}}(\mathcal{N}(0, 1) \Vert \mathcal{N}(2, 1)) = 2$. -/
theorem klDiv_gaussianMeasureP_gaussianMeasureQ :
    klDiv gaussianMeasureP gaussianMeasureQ = ENNReal.ofReal 2 := by
  simpa [ENNReal.ofReal_one, renyiDiv_one] using
    renyiDiv_gaussianMeasureP_gaussianMeasureQ zero_lt_one

/-- Kullback–Leibler divergence
$D_{\mathrm{KL}}(\mathcal{N}(0, 1) \Vert \mathcal{N}(3, 1)) = \frac{9}{2}$. -/
theorem klDiv_gaussianMeasureP_gaussianMeasureR :
    klDiv gaussianMeasureP gaussianMeasureR = ENNReal.ofReal (9 / 2) := by
  simpa [ENNReal.ofReal_one, renyiDiv_one] using
    renyiDiv_gaussianMeasureP_gaussianMeasureR zero_lt_one

private lemma renyiDiv_gaussian_pair {α a b : ℝ} (hα : 0 < α) (ha : 2 * α = a)
    (hb : (9 / 2) * α = b) :
    renyiDiv (ENNReal.ofReal α) gaussianMeasureP gaussianMeasureQ = ENNReal.ofReal a ∧
      renyiDiv (ENNReal.ofReal α) gaussianMeasureP gaussianMeasureR = ENNReal.ofReal b := by
  rw [renyiDiv_gaussianMeasureP_gaussianMeasureQ hα, renyiDiv_gaussianMeasureP_gaussianMeasureR hα,
    ha, hb]
  exact ⟨rfl, rfl⟩

/-- Gaussian benchmark values at order `α = 1/10`:
$D_{0.1}(P \Vert Q) = 0.20$ and $D_{0.1}(P \Vert R) = 0.45$. -/
theorem renyiDiv_gaussian_one_tenth :
    renyiDiv (ENNReal.ofReal (1 / 10)) gaussianMeasureP gaussianMeasureQ =
        ENNReal.ofReal (1 / 5) ∧
      renyiDiv (ENNReal.ofReal (1 / 10)) gaussianMeasureP gaussianMeasureR =
        ENNReal.ofReal (9 / 20) :=
  renyiDiv_gaussian_pair (by norm_num) (by norm_num) (by norm_num)

/-- Gaussian benchmark values at order `α = 1/2`:
$D_{0.5}(P \Vert Q) = 1.00$ and $D_{0.5}(P \Vert R) = 2.25$. -/
theorem renyiDiv_gaussian_half :
    renyiDiv (ENNReal.ofReal (1 / 2)) gaussianMeasureP gaussianMeasureQ = ENNReal.ofReal 1 ∧
      renyiDiv (ENNReal.ofReal (1 / 2)) gaussianMeasureP gaussianMeasureR =
        ENNReal.ofReal (9 / 4) :=
  renyiDiv_gaussian_pair (by norm_num) (by norm_num) (by norm_num)

/-- Gaussian benchmark values at order `α = 1`:
$D_1(P \Vert Q) = 2.00$ and $D_1(P \Vert R) = 4.50$. -/
theorem renyiDiv_gaussian_one :
    renyiDiv (ENNReal.ofReal 1) gaussianMeasureP gaussianMeasureQ = ENNReal.ofReal 2 ∧
      renyiDiv (ENNReal.ofReal 1) gaussianMeasureP gaussianMeasureR = ENNReal.ofReal (9 / 2) :=
  renyiDiv_gaussian_pair (by norm_num) (by norm_num) (by norm_num)

/-- Gaussian benchmark values at order `α = 2`:
$D_2(P \Vert Q) = 4.00$ and $D_2(P \Vert R) = 9.00$. -/
theorem renyiDiv_gaussian_two :
    renyiDiv (ENNReal.ofReal 2) gaussianMeasureP gaussianMeasureQ = ENNReal.ofReal 4 ∧
      renyiDiv (ENNReal.ofReal 2) gaussianMeasureP gaussianMeasureR = ENNReal.ofReal 9 :=
  renyiDiv_gaussian_pair (by norm_num) (by norm_num) (by norm_num)

/-- Gaussian benchmark values at order `α = 3`:
$D_3(P \Vert Q) = 6.00$ and $D_3(P \Vert R) = 13.50$. -/
theorem renyiDiv_gaussian_three :
    renyiDiv (ENNReal.ofReal 3) gaussianMeasureP gaussianMeasureQ = ENNReal.ofReal 6 ∧
      renyiDiv (ENNReal.ofReal 3) gaussianMeasureP gaussianMeasureR =
        ENNReal.ofReal (27 / 2) :=
  renyiDiv_gaussian_pair (by norm_num) (by norm_num) (by norm_num)

/-- For every order `α > 0`, $D_\alpha(P \Vert Q) < D_\alpha(P \Vert R)$ on the Gaussian
benchmark distributions. -/
theorem renyiDiv_gaussianMeasureP_gaussianMeasureQ_lt_gaussianMeasureR {α : ℝ} (hα : 0 < α) :
    renyiDiv (ENNReal.ofReal α) gaussianMeasureP gaussianMeasureQ <
      renyiDiv (ENNReal.ofReal α) gaussianMeasureP gaussianMeasureR := by
  rw [renyiDiv_gaussianMeasureP_gaussianMeasureQ hα,
    renyiDiv_gaussianMeasureP_gaussianMeasureR hα]
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)

/-- On `(0, ∞)`, the divergence gap $D_\alpha(P \Vert R) - D_\alpha(P \Vert Q)$ strictly
increases with `α`, reflecting the stronger discrimination of larger Rényi orders. -/
theorem strictMonoOn_gaussianMeasureR_sub_gaussianMeasureQ_renyiDiv :
    StrictMonoOn
      (fun α : ℝ ↦ (renyiDiv (ENNReal.ofReal α) gaussianMeasureP gaussianMeasureR).toReal -
        (renyiDiv (ENNReal.ofReal α) gaussianMeasureP gaussianMeasureQ).toReal)
      (Set.Ioi 0) := by
  intro a ha b hb hab
  have ha0 : 0 < a := mem_Ioi.1 ha
  have hb0 : 0 < b := mem_Ioi.1 hb
  dsimp only
  rw [renyiDiv_gaussianMeasureP_gaussianMeasureR ha0,
    renyiDiv_gaussianMeasureP_gaussianMeasureQ ha0,
    renyiDiv_gaussianMeasureP_gaussianMeasureR hb0,
    renyiDiv_gaussianMeasureP_gaussianMeasureQ hb0,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
  linarith

end RenyiExpectationAndGaussian

/-! ### Section 3: State cost, Gibbs reference path measure, and Rényi / KL decompositions -/

section GibbsReference

/-- Cumulative state cost on the canonical continuous-path space `C([0, T], ℝⁿ)`:
$C(x_{0:T}) = \int_0^T \ell(t, x_t) \, dt$. -/
noncomputable def pathStateCost {n : ℕ} (T : ℝ≥0)
    (ℓ : ℝ≥0 → EuclideanSpace ℝ (Fin n) → ℝ)
    (γ : C(Set.Icc (0 : ℝ≥0) T, EuclideanSpace ℝ (Fin n))) : ℝ :=
  ∫ t in Set.Ioc 0 T,
    (if ht : t ≤ T then ℓ t (γ ⟨t, bot_le, ht⟩) else 0) ∂nnvolume

/-- Cumulative state cost on an abstract probability space `(Ω, P)` for a process `X`:
$C(\omega) = \int_0^T \ell(t, X_t(\omega)) \, dt$. -/
noncomputable def processStateCost {n : ℕ} {Ω : Type*} (T : ℝ≥0)
    (ℓ : ℝ≥0 → EuclideanSpace ℝ (Fin n) → ℝ)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (ω : Ω) : ℝ :=
  ∫ t in Set.Ioc 0 T, ℓ t (X t ω) ∂nnvolume

/-- Defining formula for `pathStateCost`. -/
theorem pathStateCost_def {n : ℕ} (T : ℝ≥0) (ℓ : ℝ≥0 → EuclideanSpace ℝ (Fin n) → ℝ)
    (γ : C(Set.Icc (0 : ℝ≥0) T, EuclideanSpace ℝ (Fin n))) :
    pathStateCost T ℓ γ = ∫ t in Set.Ioc 0 T,
      (if ht : t ≤ T then ℓ t (γ ⟨t, bot_le, ht⟩) else 0) ∂nnvolume :=
  (rfl)

/-- Defining formula for `processStateCost`. -/
theorem processStateCost_def {n : ℕ} {Ω : Type*} (T : ℝ≥0)
    (ℓ : ℝ≥0 → EuclideanSpace ℝ (Fin n) → ℝ)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (ω : Ω) :
    processStateCost T ℓ X ω = ∫ t in Set.Ioc 0 T, ℓ t (X t ω) ∂nnvolume :=
  (rfl)

/-- Compatibility between `pathStateCost` and `processStateCost` when `γ` represents the sample
path `t ↦ X t ω` on `[0, T]`. -/
theorem pathStateCost_eq_processStateCost {n : ℕ} {Ω : Type*} (T : ℝ≥0)
    (ℓ : ℝ≥0 → EuclideanSpace ℝ (Fin n) → ℝ)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (ω : Ω)
    (γ : C(Set.Icc (0 : ℝ≥0) T, EuclideanSpace ℝ (Fin n)))
    (hγ : ∀ t (ht : t ∈ Set.Icc (0 : ℝ≥0) T), γ ⟨t, ht⟩ = X t ω) :
    pathStateCost T ℓ γ = processStateCost T ℓ X ω := by
  rw [pathStateCost_def, processStateCost_def]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
  rw [dite_eq_left ht.2, hγ t ⟨bot_le, ht.2⟩]

/-- Nonnegativity of `pathStateCost` when the running state cost `ℓ` is nonnegative. -/
theorem pathStateCost_nonneg {n : ℕ} (T : ℝ≥0) (ℓ : ℝ≥0 → EuclideanSpace ℝ (Fin n) → ℝ)
    (hℓ : ∀ t x, 0 ≤ ℓ t x) (γ : C(Set.Icc (0 : ℝ≥0) T, EuclideanSpace ℝ (Fin n))) :
    0 ≤ pathStateCost T ℓ γ := by
  rw [pathStateCost_def]
  refine setIntegral_nonneg measurableSet_Ioc fun t _ ↦ ?_
  split_ifs
  · exact hℓ _ _
  · exact le_rfl

/-- Nonnegativity of `processStateCost` when the running state cost `ℓ` is nonnegative. -/
theorem processStateCost_nonneg {n : ℕ} {Ω : Type*} (T : ℝ≥0)
    (ℓ : ℝ≥0 → EuclideanSpace ℝ (Fin n) → ℝ) (hℓ : ∀ t x, 0 ≤ ℓ t x)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (ω : Ω) :
    0 ≤ processStateCost T ℓ X ω := by
  rw [processStateCost_def]
  exact setIntegral_nonneg measurableSet_Ioc fun t _ ↦ hℓ t (X t ω)

/-- Borel measurability of `pathStateCost T ℓ` on `C([0, T], ℝⁿ)` whenever `Function.uncurry ℓ`
is jointly measurable. -/
theorem measurable_pathStateCost {n : ℕ} (T : ℝ≥0)
    {ℓ : ℝ≥0 → EuclideanSpace ℝ (Fin n) → ℝ} (hℓ : Measurable (Function.uncurry ℓ)) :
    Measurable (pathStateCost T ℓ) := by
  have h_eq : pathStateCost T ℓ = fun γ ↦
      ∫ t in Set.Ioc 0 T, ℓ t (γ (Set.projIcc (0 : ℝ≥0) T bot_le t)) ∂nnvolume := by
    ext γ
    rw [pathStateCost_def]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    rw [dite_eq_left ht.2]
    congr 2
    exact (Set.projIcc_of_mem bot_le ⟨bot_le, ht.2⟩).symm
  rw [h_eq]
  have hfin : nnvolume.restrict (Set.Ioc 0 T) Set.univ < ∞ := by simp [nnvolume_Ioc]
  have : IsFiniteMeasure (nnvolume.restrict (Set.Ioc 0 T)) := ⟨hfin⟩
  have h_eval : Continuous (fun p :
      C(Set.Icc (0 : ℝ≥0) T, EuclideanSpace ℝ (Fin n)) × ℝ≥0 ↦
      (p.2, p.1 (Set.projIcc (0 : ℝ≥0) T bot_le p.2))) := by
    refine Continuous.prodMk continuous_snd ?_
    exact continuous_eval.comp
      (continuous_fst.prodMk ((continuous_projIcc (h := bot_le)).comp continuous_snd))
  have hsm : StronglyMeasurable (Function.uncurry fun
      (γ : C(Set.Icc (0 : ℝ≥0) T, EuclideanSpace ℝ (Fin n))) (t : ℝ≥0) ↦
      ℓ t (γ (Set.projIcc (0 : ℝ≥0) T bot_le t))) :=
    (hℓ.comp h_eval.measurable).stronglyMeasurable
  exact hsm.integral_prod_right.measurable

variable {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω}

/-- Partition function $Z = \mathbb{E}^Q[\exp(-\frac{1}{\lambda} C)]$. -/
noncomputable def partitionFunction (lam : ℝ) (Q : Measure Ω) (C : Ω → ℝ) : ℝ :=
  ∫ ω, Real.exp (-(1 / lam) * C ω) ∂Q

/-- Gibbs reference path measure $Q^\ast$ defined by $dQ^\ast = Z^{-1} \exp(-C / \lambda) \, dQ$. -/
noncomputable def gibbsReferenceMeasure (lam : ℝ) (Q : Measure Ω) (C : Ω → ℝ) : Measure Ω :=
  Q.withDensity (fun ω ↦
    ENNReal.ofReal ((partitionFunction lam Q C)⁻¹ * Real.exp (-(1 / lam) * C ω)))

/-- Defining formula for `partitionFunction`. -/
theorem partitionFunction_def (lam : ℝ) (Q : Measure Ω) (C : Ω → ℝ) :
    partitionFunction lam Q C = ∫ ω, Real.exp (-(1 / lam) * C ω) ∂Q :=
  (rfl)

/-- Defining formula for `gibbsReferenceMeasure`. -/
theorem gibbsReferenceMeasure_def (lam : ℝ) (Q : Measure Ω) (C : Ω → ℝ) :
    gibbsReferenceMeasure lam Q C = Q.withDensity (fun ω ↦
      ENNReal.ofReal ((partitionFunction lam Q C)⁻¹ * Real.exp (-(1 / lam) * C ω))) :=
  (rfl)

/-- `gibbsReferenceMeasure lam Q C` equals Mathlib's exponential tilt
`Q.tilted (fun ω ↦ -(1 / lam) * C ω)`. -/
theorem gibbsReferenceMeasure_eq_tilted (lam : ℝ) (Q : Measure Ω) (C : Ω → ℝ) :
    gibbsReferenceMeasure lam Q C = Q.tilted (fun ω ↦ -(1 / lam) * C ω) := by
  rw [gibbsReferenceMeasure_def, Measure.tilted, partitionFunction_def]
  congr with ω
  congr 1
  ring

/-- Integrability of `ω ↦ Real.exp (-(1 / lam) * C ω)` under a probability measure `Q` when
`0 < lam` and `0 ≤ᵐ[Q] C`. -/
theorem integrable_exp_neg_div_lam [IsProbabilityMeasure Q] {lam : ℝ} (hlam : 0 < lam)
    {C : Ω → ℝ} (hCm : AEMeasurable C Q) (hC0 : 0 ≤ᵐ[Q] C) :
    Integrable (fun ω ↦ Real.exp (-(1 / lam) * C ω)) Q := by
  refine (integrable_const (1 : ℝ)).mono'
    (Real.measurable_exp.comp_aemeasurable (hCm.const_mul (-(1 / lam)))).aestronglyMeasurable ?_
  filter_upwards [hC0] with ω hω
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (by positivity)) hω

/-- Bounds `0 < Z ≤ 1` on the partition function for `0 < lam` and `0 ≤ᵐ[Q] C`. -/
theorem partitionFunction_pos_and_le_one [IsProbabilityMeasure Q] {lam : ℝ} (hlam : 0 < lam)
    {C : Ω → ℝ} (hCm : AEMeasurable C Q) (hC0 : 0 ≤ᵐ[Q] C) :
    0 < partitionFunction lam Q C ∧ partitionFunction lam Q C ≤ 1 := by
  have hint := integrable_exp_neg_div_lam hlam hCm hC0
  refine ⟨integral_exp_pos hint, ?_⟩
  refine (integral_mono_ae hint (integrable_const (1 : ℝ)) ?_).trans_eq (by simp)
  filter_upwards [hC0] with ω hω
  exact Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (by positivity)) hω)

/-- `gibbsReferenceMeasure lam Q C` is a probability measure whenever `Q` is a probability
measure, `0 < lam`, and `0 ≤ᵐ[Q] C`. -/
theorem isProbabilityMeasure_gibbsReferenceMeasure [IsProbabilityMeasure Q] {lam : ℝ}
    (hlam : 0 < lam) {C : Ω → ℝ} (hCm : AEMeasurable C Q) (hC0 : 0 ≤ᵐ[Q] C) :
    IsProbabilityMeasure (gibbsReferenceMeasure lam Q C) := by
  rw [gibbsReferenceMeasure_eq_tilted]
  exact isProbabilityMeasure_tilted (integrable_exp_neg_div_lam hlam hCm hC0)

/-- `gibbsReferenceMeasure lam Q C` is absolutely continuous with respect to `Q`. -/
theorem gibbsReferenceMeasure_absolutelyContinuous (lam : ℝ) (Q : Measure Ω) (C : Ω → ℝ) :
    gibbsReferenceMeasure lam Q C ≪ Q :=
  withDensity_absolutelyContinuous _ _

/-- `Q` is absolutely continuous with respect to `gibbsReferenceMeasure lam Q C` when `Q` is a
probability measure, `0 < lam`, and `0 ≤ᵐ[Q] C`. -/
theorem absolutelyContinuous_gibbsReferenceMeasure [IsProbabilityMeasure Q] {lam : ℝ}
    (hlam : 0 < lam) {C : Ω → ℝ} (hCm : AEMeasurable C Q) (hC0 : 0 ≤ᵐ[Q] C) :
    Q ≪ gibbsReferenceMeasure lam Q C := by
  rw [gibbsReferenceMeasure_eq_tilted]
  exact absolutelyContinuous_tilted (integrable_exp_neg_div_lam hlam hCm hC0)

/-- Radon–Nikodym derivative of `gibbsReferenceMeasure lam Q C` with respect to `Q`. -/
theorem rnDeriv_gibbsReferenceMeasure (lam : ℝ) (Q : Measure Ω) [SigmaFinite Q] {C : Ω → ℝ}
    (hCm : AEMeasurable C Q) :
    (gibbsReferenceMeasure lam Q C).rnDeriv Q =ᵐ[Q]
      fun ω ↦ ENNReal.ofReal ((partitionFunction lam Q C)⁻¹ * Real.exp (-(1 / lam) * C ω)) := by
  rw [gibbsReferenceMeasure_def]
  refine Measure.rnDeriv_withDensity₀ Q ?_
  exact ((Real.measurable_exp.comp_aemeasurable (hCm.const_mul _)).const_mul _).ennreal_ofReal

/-- Radon–Nikodym derivative of `Q` with respect to `gibbsReferenceMeasure lam Q C` (`Q`-a.e.). -/
theorem rnDeriv_self_gibbsReferenceMeasure [IsProbabilityMeasure Q] {lam : ℝ} (hlam : 0 < lam)
    {C : Ω → ℝ} (hCm : AEMeasurable C Q) (hC0 : 0 ≤ᵐ[Q] C) :
    Q.rnDeriv (gibbsReferenceMeasure lam Q C) =ᵐ[Q]
      fun ω ↦ ENNReal.ofReal (partitionFunction lam Q C * Real.exp ((1 / lam) * C ω)) := by
  rw [gibbsReferenceMeasure_eq_tilted]
  have hint := integrable_exp_neg_div_lam hlam hCm hC0
  filter_upwards [rnDeriv_tilted_right Q Q hint, Measure.rnDeriv_self Q] with ω h1 h2
  rw [h1, h2, mul_one, partitionFunction_def]
  congr 1
  simp only [neg_mul, neg_neg]
  ring

/-- Radon–Nikodym derivative of `Q` with respect to `gibbsReferenceMeasure lam Q C`,
`gibbsReferenceMeasure`-a.e. -/
theorem rnDeriv_self_gibbsReferenceMeasure_ae [IsProbabilityMeasure Q] {lam : ℝ} (hlam : 0 < lam)
    {C : Ω → ℝ} (hCm : AEMeasurable C Q) (hC0 : 0 ≤ᵐ[Q] C) :
    Q.rnDeriv (gibbsReferenceMeasure lam Q C) =ᵐ[gibbsReferenceMeasure lam Q C]
      fun ω ↦ ENNReal.ofReal (partitionFunction lam Q C * Real.exp ((1 / lam) * C ω)) :=
  (gibbsReferenceMeasure_absolutelyContinuous lam Q C).ae_le
    (rnDeriv_self_gibbsReferenceMeasure hlam hCm hC0)

/-- Pushforward invariance of `partitionFunction` along a measurable map `φ` when
`C = C_path ∘ φ`. -/
theorem partitionFunction_map {Ξ : Type*} [MeasurableSpace Ξ] (lam : ℝ) (Q : Measure Ω)
    {φ : Ω → Ξ} (hφ : Measurable φ) {C_path : Ξ → ℝ}
    (hC : AEMeasurable C_path (Q.map φ)) :
    partitionFunction lam (Q.map φ) C_path = partitionFunction lam Q (C_path ∘ φ) := by
  rw [partitionFunction_def, partitionFunction_def]
  exact integral_map hφ.aemeasurable
    (Real.measurable_exp.comp_aemeasurable (hC.const_mul _)).aestronglyMeasurable

/-- Pushforward compatibility of `gibbsReferenceMeasure` along a measurable map `φ` when
`C = C_path ∘ φ`. -/
theorem gibbsReferenceMeasure_map {Ξ : Type*} [MeasurableSpace Ξ] (lam : ℝ) (Q : Measure Ω)
    {φ : Ω → Ξ} (hφ : Measurable φ) {C_path : Ξ → ℝ}
    (hC : AEMeasurable C_path (Q.map φ)) :
    (gibbsReferenceMeasure lam Q (C_path ∘ φ)).map φ =
      gibbsReferenceMeasure lam (Q.map φ) C_path := by
  ext s hs
  rw [Measure.map_apply hφ hs, gibbsReferenceMeasure_def, gibbsReferenceMeasure_def,
    withDensity_apply _ (hs.preimage hφ), withDensity_apply _ hs,
    partitionFunction_map lam Q hφ hC]
  have hf : AEMeasurable (fun ξ ↦ ENNReal.ofReal
      ((partitionFunction lam Q (C_path ∘ φ))⁻¹ * Real.exp (-(1 / lam) * C_path ξ)))
      (Q.map φ) :=
    ((Real.measurable_exp.comp_aemeasurable (hC.const_mul _)).const_mul _).ennreal_ofReal
  rw [← lintegral_indicator hs, ← lintegral_indicator (hs.preimage hφ),
    lintegral_map' (hf.indicator hs) hφ.aemeasurable]
  refine lintegral_congr fun ω ↦ ?_
  by_cases hω : φ ω ∈ s
  · simp [hω]
  · simp [hω]

/-- **Chain-rule Hellinger integral identity against the Gibbs reference measure**: for `P ≪ Q`,
`0 < lam`, `0 ≤ᵐ[Q] C`, and `α > 0`,
$H_\alpha(P \Vert Q^\ast) = Z^{\alpha - 1} \int (dP/dQ)^{\alpha - 1}
e^{\frac{\alpha - 1}{\lambda} C} \, dP$. -/
theorem hellingerIntegral_gibbsReferenceMeasure_eq [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hPQ : P ≪ Q) {lam : ℝ} (hlam : 0 < lam) {C : Ω → ℝ}
    (hCm : AEMeasurable C Q) (hC0 : 0 ≤ᵐ[Q] C) {α : ℝ} (hα : 0 < α) :
    hellingerIntegral α P (gibbsReferenceMeasure lam Q C) =
      ENNReal.ofReal (partitionFunction lam Q C ^ (α - 1)) *
        ∫⁻ ω, P.rnDeriv Q ω ^ (α - 1) *
          ENNReal.ofReal (Real.exp (((α - 1) / lam) * C ω)) ∂P := by
  have hPQstar : P ≪ gibbsReferenceMeasure lam Q C :=
    hPQ.trans (absolutelyContinuous_gibbsReferenceMeasure hlam hCm hC0)
  have : IsProbabilityMeasure (gibbsReferenceMeasure lam Q C) :=
    isProbabilityMeasure_gibbsReferenceMeasure hlam hCm hC0
  have hZpos : 0 < partitionFunction lam Q C :=
    (partitionFunction_pos_and_le_one hlam hCm hC0).1
  rw [hellingerIntegral_eq_lintegral_rpow_sub_one hPQstar hα]
  have hchain : P.rnDeriv (gibbsReferenceMeasure lam Q C) =ᵐ[P]
      fun ω ↦ P.rnDeriv Q ω *
        ENNReal.ofReal (partitionFunction lam Q C * Real.exp ((1 / lam) * C ω)) := by
    filter_upwards [hPQstar.ae_le (Measure.rnDeriv_mul_rnDeriv (κ := gibbsReferenceMeasure lam Q C)
      hPQ), hPQ.ae_le (rnDeriv_self_gibbsReferenceMeasure hlam hCm hC0)] with ω h1 h2
    rw [← h1, Pi.mul_apply, h2]
  have hae : (fun ω ↦ P.rnDeriv (gibbsReferenceMeasure lam Q C) ω ^ (α - 1)) =ᵐ[P]
      fun ω ↦ ENNReal.ofReal (partitionFunction lam Q C ^ (α - 1)) *
        (P.rnDeriv Q ω ^ (α - 1) *
          ENNReal.ofReal (Real.exp (((α - 1) / lam) * C ω))) := by
    filter_upwards [hchain, hPQ.ae_le (Measure.rnDeriv_lt_top P Q)] with ω hc htop
    rw [hc, ENNReal.mul_rpow_of_ne_top htop.ne ENNReal.ofReal_ne_top,
      ENNReal.ofReal_rpow_of_pos (mul_pos hZpos (Real.exp_pos _)),
      Real.mul_rpow hZpos.le (Real.exp_pos _).le, ENNReal.ofReal_mul (Real.rpow_nonneg hZpos.le _),
      ← Real.exp_mul, show ((1 / lam) * C ω) * (α - 1) = ((α - 1) / lam) * C ω by ring]
    ring
  rw [lintegral_congr_ae hae, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- **Chain-rule Rényi divergence formula against the Gibbs reference measure**: for `P ≪ Q`,
`0 < lam`, `0 ≤ᵐ[Q] C`, `α > 0`, and `α ≠ 1`, expressing $D_\alpha(P \Vert Q^\ast)$ via
$(dP/dQ)^{\alpha - 1} \exp(\frac{\alpha - 1}{\lambda} C)$. -/
theorem renyiDiv_gibbsReferenceMeasure_eq [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hPQ : P ≪ Q) {lam : ℝ} (hlam : 0 < lam) {C : Ω → ℝ}
    (hCm : AEMeasurable C Q) (hC0 : 0 ≤ᵐ[Q] C) {α : ℝ} (hα : 0 < α) (hα1 : α ≠ 1) :
    renyiDiv (ENNReal.ofReal α) P (gibbsReferenceMeasure lam Q C) =
      (((α - 1)⁻¹ : ℝ) * ENNReal.log
        (ENNReal.ofReal (partitionFunction lam Q C ^ (α - 1)) *
          ∫⁻ ω, P.rnDeriv Q ω ^ (α - 1) *
            ENNReal.ofReal (Real.exp (((α - 1) / lam) * C ω)) ∂P)).toENNReal := by
  rw [renyiDiv_ofReal hα hα1, hellingerIntegral_gibbsReferenceMeasure_eq hPQ hlam hCm hC0 hα]

/-- **Real-valued Gibbs chain-rule Rényi identity**: when `P ≪ Q` and
$D_\alpha(P \Vert Q^\ast) < \infty$ (`α > 0`, `α ≠ 1`),
$D_\alpha(P \Vert Q^\ast) = \log Z + \frac{1}{\alpha - 1} \log \mathbb{E}^P[(dP/dQ)^{\alpha - 1}
\exp(\frac{\alpha - 1}{\lambda} C)]$. -/
theorem toReal_renyiDiv_gibbsReferenceMeasure_eq [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hPQ : P ≪ Q) {lam : ℝ} (hlam : 0 < lam) {C : Ω → ℝ}
    (hCm : AEMeasurable C Q) (hC0 : 0 ≤ᵐ[Q] C) {α : ℝ} (hα : 0 < α) (hα1 : α ≠ 1)
    (hfin : renyiDiv (ENNReal.ofReal α) P (gibbsReferenceMeasure lam Q C) ≠ ∞) :
    (renyiDiv (ENNReal.ofReal α) P (gibbsReferenceMeasure lam Q C)).toReal =
      Real.log (partitionFunction lam Q C) +
        (1 / (α - 1)) * Real.log
          (∫ ω, (P.rnDeriv Q ω).toReal ^ (α - 1) *
            Real.exp (((α - 1) / lam) * C ω) ∂P) := by
  have : IsProbabilityMeasure (gibbsReferenceMeasure lam Q C) :=
    isProbabilityMeasure_gibbsReferenceMeasure hlam hCm hC0
  have hPQstar : P ≪ gibbsReferenceMeasure lam Q C :=
    hPQ.trans (absolutelyContinuous_gibbsReferenceMeasure hlam hCm hC0)
  have hH_top := hellingerIntegral_ne_top_of_renyiDiv_ne_top hα hα1 hfin
  have hH_ne0 := hellingerIntegral_ne_zero_of_ac hPQstar hα
  have hZpos : 0 < partitionFunction lam Q C :=
    (partitionFunction_pos_and_le_one hlam hCm hC0).1
  have hZpow_pos : 0 < partitionFunction lam Q C ^ (α - 1) := Real.rpow_pos_of_pos hZpos _
  have hZpow_ne0 : ENNReal.ofReal (partitionFunction lam Q C ^ (α - 1)) ≠ 0 :=
    (ENNReal.ofReal_pos.2 hZpow_pos).ne'
  have hH_eq := hellingerIntegral_gibbsReferenceMeasure_eq hPQ hlam hCm hC0 hα
  have hI_top : ∫⁻ ω, P.rnDeriv Q ω ^ (α - 1) *
      ENNReal.ofReal (Real.exp (((α - 1) / lam) * C ω)) ∂P ≠ ∞ :=
    fun ht ↦ hH_top (by rw [hH_eq, ht, ENNReal.mul_top hZpow_ne0])
  have hI_ne0 : ∫⁻ ω, P.rnDeriv Q ω ^ (α - 1) *
      ENNReal.ofReal (Real.exp (((α - 1) / lam) * C ω)) ∂P ≠ 0 :=
    fun h0 ↦ hH_ne0 (by rw [hH_eq, h0, mul_zero])
  have hae_I : (fun ω ↦ P.rnDeriv Q ω ^ (α - 1) *
      ENNReal.ofReal (Real.exp (((α - 1) / lam) * C ω))) =ᵐ[P]
      fun ω ↦ ENNReal.ofReal ((P.rnDeriv Q ω).toReal ^ (α - 1) *
        Real.exp (((α - 1) / lam) * C ω)) := by
    filter_upwards [ae_rnDeriv_rpow_sub_one_eq_ofReal hPQ α] with ω hω
    rw [hω, ENNReal.ofReal_mul (Real.rpow_nonneg ENNReal.toReal_nonneg _)]
  have hCmP : AEMeasurable C P := hCm.mono_ac hPQ
  have hint_I : Integrable (fun ω ↦ (P.rnDeriv Q ω).toReal ^ (α - 1) *
      Real.exp (((α - 1) / lam) * C ω)) P := by
    refine (lintegral_ofReal_ne_top_iff_integrable ?_
      (ae_of_all _ fun _ ↦ mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)
        (Real.exp_pos _).le)).1 ?_
    · exact (((Measure.measurable_rnDeriv P Q).ennreal_toReal.pow_const _).aemeasurable.mul
        (Real.measurable_exp.comp_aemeasurable (hCmP.const_mul _))).aestronglyMeasurable
    · rwa [← lintegral_congr_ae hae_I]
  have hI_real : ∫⁻ ω, P.rnDeriv Q ω ^ (α - 1) *
      ENNReal.ofReal (Real.exp (((α - 1) / lam) * C ω)) ∂P =
      ENNReal.ofReal (∫ ω, (P.rnDeriv Q ω).toReal ^ (α - 1) *
        Real.exp (((α - 1) / lam) * C ω) ∂P) := by
    rw [lintegral_congr_ae hae_I, ← ofReal_integral_eq_lintegral_ofReal hint_I
      (ae_of_all _ fun _ ↦ mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)
        (Real.exp_pos _).le)]
  have hIr_pos : 0 < ∫ ω, (P.rnDeriv Q ω).toReal ^ (α - 1) *
      Real.exp (((α - 1) / lam) * C ω) ∂P := by
    by_contra hle
    push Not at hle
    exact hI_ne0 (by rw [hI_real, ENNReal.ofReal_eq_zero.2 hle])
  have hH_ofReal : hellingerIntegral α P (gibbsReferenceMeasure lam Q C) =
      ENNReal.ofReal (partitionFunction lam Q C ^ (α - 1) *
        ∫ ω, (P.rnDeriv Q ω).toReal ^ (α - 1) * Real.exp (((α - 1) / lam) * C ω) ∂P) := by
    rw [hH_eq, hI_real, ← ENNReal.ofReal_mul hZpow_pos.le]
  have hprod_pos : 0 < partitionFunction lam Q C ^ (α - 1) *
      ∫ ω, (P.rnDeriv Q ω).toReal ^ (α - 1) * Real.exp (((α - 1) / lam) * C ω) ∂P :=
    mul_pos hZpow_pos hIr_pos
  have hnn : 0 ≤ (α - 1)⁻¹ * Real.log (partitionFunction lam Q C ^ (α - 1) *
      ∫ ω, (P.rnDeriv Q ω).toReal ^ (α - 1) * Real.exp (((α - 1) / lam) * C ω) ∂P) := by
    rcases lt_or_gt_of_ne hα1 with hlt | hgt
    · have hle1 : partitionFunction lam Q C ^ (α - 1) *
          ∫ ω, (P.rnDeriv Q ω).toReal ^ (α - 1) * Real.exp (((α - 1) / lam) * C ω) ∂P ≤ 1 :=
        ENNReal.ofReal_le_one.1 (hH_ofReal ▸ hellingerIntegral_le_one hlt.le)
      exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.2 (sub_nonpos.2 hlt.le))
        (Real.log_nonpos hprod_pos.le hle1)
    · have hge1 : 1 ≤ partitionFunction lam Q C ^ (α - 1) *
          ∫ ω, (P.rnDeriv Q ω).toReal ^ (α - 1) * Real.exp (((α - 1) / lam) * C ω) ∂P :=
        ENNReal.one_le_ofReal.1 (hH_ofReal ▸ one_le_hellingerIntegral hgt)
      exact mul_nonneg (inv_nonneg.2 (sub_nonneg.2 hgt.le)) (Real.log_nonneg hge1)
  have hrenyi_real : (renyiDiv (ENNReal.ofReal α) P (gibbsReferenceMeasure lam Q C)).toReal =
      (α - 1)⁻¹ * Real.log (partitionFunction lam Q C ^ (α - 1) *
        ∫ ω, (P.rnDeriv Q ω).toReal ^ (α - 1) * Real.exp (((α - 1) / lam) * C ω) ∂P) := by
    rw [renyiDiv_ofReal hα hα1, hH_ofReal, ENNReal.log_ofReal_of_pos hprod_pos, ← EReal.coe_mul,
      EReal.real_coe_toENNReal, ENNReal.toReal_ofReal hnn]
  rw [hrenyi_real, Real.log_mul hZpow_pos.ne' hIr_pos.ne', Real.log_rpow hZpos, mul_add,
    ← mul_assoc, inv_mul_cancel₀ (sub_ne_zero.2 hα1), one_mul, one_div]

/-- **Uniqueness of the Rényi-optimal path measure**: for every `α > 0`,
$D_\alpha(P \Vert Q^\ast) = 0$ if and only if $P = Q^\ast$. -/
theorem renyiDiv_gibbsReferenceMeasure_eq_zero_iff [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {lam : ℝ} (hlam : 0 < lam) {C : Ω → ℝ}
    (hCm : AEMeasurable C Q) (hC0 : 0 ≤ᵐ[Q] C) {α : ℝ} (hα : 0 < α) :
    renyiDiv (ENNReal.ofReal α) P (gibbsReferenceMeasure lam Q C) = 0 ↔
      P = gibbsReferenceMeasure lam Q C := by
  have : IsProbabilityMeasure (gibbsReferenceMeasure lam Q C) :=
    isProbabilityMeasure_gibbsReferenceMeasure hlam hCm hC0
  exact renyiDiv_eq_zero_iff (ENNReal.ofReal_pos.2 hα).ne'

/-- **Extended-nonnegative KL free-energy identity**: for every probability measure `P` with
`Integrable C P`,
$D_{\mathrm{KL}}(P \Vert Q^\ast) + (-\log Z) =
D_{\mathrm{KL}}(P \Vert Q) + \frac{1}{\lambda} \mathbb{E}^P[C]$. -/
theorem klDiv_gibbsReferenceMeasure_add_ofReal_neg_log [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {lam : ℝ} (hlam : 0 < lam) {C : Ω → ℝ}
    (hCm : AEMeasurable C Q) (hC0 : 0 ≤ᵐ[Q] C) (hCP : Integrable C P) :
    klDiv P (gibbsReferenceMeasure lam Q C) +
        ENNReal.ofReal (-Real.log (partitionFunction lam Q C)) =
      klDiv P Q + ENNReal.ofReal ((1 / lam) * ∫ ω, C ω ∂P) := by
  have hf_eq : ∀ ω, -(1 / lam * C ω) = -(1 / lam) * C ω := fun ω ↦ by ring
  have htilted := klDiv_tilted_neg_add_ofReal_neg_log (μ := P) (ν := Q)
    (f := fun ω ↦ (1 / lam) * C ω) (hCm.const_mul _)
    (hC0.mono fun _ hω ↦ mul_nonneg (by positivity) hω)
  simp_rw [hf_eq] at htilted
  rw [← gibbsReferenceMeasure_eq_tilted, ← partitionFunction_def] at htilted
  by_cases hPQ : P ≪ Q
  · have hC0P : 0 ≤ᵐ[P] C := hPQ.ae_le hC0
    have h_int : ∫⁻ ω, ENNReal.ofReal ((1 / lam) * C ω) ∂P =
        ENNReal.ofReal ((1 / lam) * ∫ ω, C ω ∂P) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hCP.const_mul _)
        (hC0P.mono fun _ hω ↦ mul_nonneg (by positivity) hω), integral_const_mul]
    rw [h_int] at htilted
    rwa [add_comm (klDiv P Q)]
  · have hPQstar : ¬ P ≪ gibbsReferenceMeasure lam Q C :=
      fun h ↦ hPQ (h.trans (gibbsReferenceMeasure_absolutelyContinuous lam Q C))
    rw [klDiv_of_not_ac hPQstar, klDiv_of_not_ac hPQ, top_add, top_add]

/-- **Real-valued KL free-energy identity**: whenever $D_{\mathrm{KL}}(P \Vert Q) < \infty$ and
`Integrable C P`,
$\mathbb{E}^P[C] + \lambda D_{\mathrm{KL}}(P \Vert Q) =
-\lambda \log Z + \lambda D_{\mathrm{KL}}(P \Vert Q^\ast)$. -/
theorem freeEnergy_eq_gibbsFreeEnergy_add_klDiv [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {lam : ℝ} (hlam : 0 < lam) {C : Ω → ℝ}
    (hCm : AEMeasurable C Q) (hC0 : 0 ≤ᵐ[Q] C) (hCP : Integrable C P)
    (hfin : klDiv P Q ≠ ∞) :
    ∫ ω, C ω ∂P + lam * (klDiv P Q).toReal =
      -lam * Real.log (partitionFunction lam Q C) +
        lam * (klDiv P (gibbsReferenceMeasure lam Q C)).toReal := by
  have h_enn := klDiv_gibbsReferenceMeasure_add_ofReal_neg_log hlam hCm hC0 hCP
  have hr_top : klDiv P Q + ENNReal.ofReal ((1 / lam) * ∫ ω, C ω ∂P) ≠ ∞ :=
    ENNReal.add_ne_top.2 ⟨hfin, ENNReal.ofReal_ne_top⟩
  have hQstar_fin : klDiv P (gibbsReferenceMeasure lam Q C) ≠ ∞ :=
    (ENNReal.add_ne_top.1 (h_enn ▸ hr_top)).1
  have hZ := partitionFunction_pos_and_le_one hlam hCm hC0
  have hlogZ_nn : 0 ≤ -Real.log (partitionFunction lam Q C) :=
    neg_nonneg.2 (Real.log_nonpos hZ.1.le hZ.2)
  have hPQ : P ≪ Q := by
    by_contra hnac
    exact hfin (klDiv_of_not_ac hnac)
  have hCint_nn : 0 ≤ (1 / lam) * ∫ ω, C ω ∂P :=
    mul_nonneg (by positivity) (integral_nonneg_of_ae (hPQ.ae_le hC0))
  have htr := congrArg ENNReal.toReal h_enn
  rw [ENNReal.toReal_add hQstar_fin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hlogZ_nn,
    ENNReal.toReal_add hfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hCint_nn] at htr
  have hmul := congrArg (lam * ·) htr
  rw [mul_add, mul_add, show lam * ((1 / lam) * ∫ ω, C ω ∂P) = ∫ ω, C ω ∂P by
    field_simp] at hmul
  linarith

/-- **Gibbs free-energy lower bound**: for every probability measure `P` with
`Integrable C P` and $D_{\mathrm{KL}}(P \Vert Q) < \infty$,
$-\lambda \log Z \le \mathbb{E}^P[C] + \lambda D_{\mathrm{KL}}(P \Vert Q)$. -/
theorem gibbsFreeEnergy_le_freeEnergy [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {lam : ℝ} (hlam : 0 < lam) {C : Ω → ℝ} (hCm : AEMeasurable C Q)
    (hC0 : 0 ≤ᵐ[Q] C) (hCP : Integrable C P) (hfin : klDiv P Q ≠ ∞) :
    -lam * Real.log (partitionFunction lam Q C) ≤
      ∫ ω, C ω ∂P + lam * (klDiv P Q).toReal := by
  rw [freeEnergy_eq_gibbsFreeEnergy_add_klDiv hlam hCm hC0 hCP hfin]
  exact le_add_of_nonneg_right (mul_nonneg hlam.le ENNReal.toReal_nonneg)

/-- The nonnegative cost `C` is automatically integrable under the Gibbs reference measure
`gibbsReferenceMeasure lam Q C`, since $x e^{-x} \le 1$ for $x \ge 0$. -/
theorem integrable_cost_gibbsReferenceMeasure [IsProbabilityMeasure Q] {lam : ℝ} (hlam : 0 < lam)
    {C : Ω → ℝ} (hCm : AEMeasurable C Q) (hC0 : 0 ≤ᵐ[Q] C) :
    Integrable C (gibbsReferenceMeasure lam Q C) := by
  rw [gibbsReferenceMeasure_eq_tilted,
    integrable_tilted_iff (integrable_exp_neg_div_lam hlam hCm hC0)]
  refine (integrable_const lam).mono'
    ((Real.measurable_exp.comp_aemeasurable (hCm.const_mul _)).mul hCm).aestronglyMeasurable ?_
  filter_upwards [hC0] with ω hω
  rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hω]
  have hu : (1 / lam) * C ω ≤ Real.exp ((1 / lam) * C ω) := by
    linarith [Real.add_one_le_exp ((1 / lam) * C ω)]
  have hprod : ((1 / lam) * C ω) * Real.exp (-((1 / lam) * C ω)) ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_right hu (Real.exp_pos (-((1 / lam) * C ω))).le
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h1
  calc Real.exp (-(1 / lam) * C ω) * C ω
      = lam * (((1 / lam) * C ω) * Real.exp (-((1 / lam) * C ω))) := by
        rw [neg_mul]; field_simp
    _ ≤ lam * 1 := mul_le_mul_of_nonneg_left hprod hlam.le
    _ = lam := mul_one lam

/-- Relative entropy $D_{\mathrm{KL}}(Q^\ast \Vert Q)$ is always finite when `0 < lam` and
`0 ≤ᵐ[Q] C`. -/
theorem klDiv_gibbsReferenceMeasure_ne_top [IsProbabilityMeasure Q] {lam : ℝ} (hlam : 0 < lam)
    {C : Ω → ℝ} (hCm : AEMeasurable C Q) (hC0 : 0 ≤ᵐ[Q] C) :
    klDiv (gibbsReferenceMeasure lam Q C) Q ≠ ∞ := by
  have : IsProbabilityMeasure (gibbsReferenceMeasure lam Q C) :=
    isProbabilityMeasure_gibbsReferenceMeasure hlam hCm hC0
  have hQstar_ac : gibbsReferenceMeasure lam Q C ≪ Q :=
    gibbsReferenceMeasure_absolutelyContinuous lam Q C
  have h_int_exp := integrable_exp_neg_div_lam hlam hCm hC0
  have hllr : llr (gibbsReferenceMeasure lam Q C) Q =ᵐ[gibbsReferenceMeasure lam Q C]
      fun ω ↦ -(1 / lam) * C ω - Real.log (partitionFunction lam Q C) := by
    rw [gibbsReferenceMeasure_eq_tilted]
    exact (gibbsReferenceMeasure_eq_tilted lam Q C ▸ hQstar_ac).ae_le
      (log_rnDeriv_tilted_left_self h_int_exp)
  refine klDiv_ne_top hQstar_ac ?_
  rw [integrable_congr hllr]
  exact ((integrable_cost_gibbsReferenceMeasure hlam hCm hC0).const_mul _).sub
    (integrable_const _)

/-- Exact attainment of the Gibbs free energy `-lam * Real.log Z` at `gibbsReferenceMeasure`. -/
theorem freeEnergy_gibbsReferenceMeasure [IsProbabilityMeasure Q] {lam : ℝ} (hlam : 0 < lam)
    {C : Ω → ℝ} (hCm : AEMeasurable C Q) (hC0 : 0 ≤ᵐ[Q] C) :
    ∫ ω, C ω ∂(gibbsReferenceMeasure lam Q C) +
        lam * (klDiv (gibbsReferenceMeasure lam Q C) Q).toReal =
      -lam * Real.log (partitionFunction lam Q C) := by
  have : IsProbabilityMeasure (gibbsReferenceMeasure lam Q C) :=
    isProbabilityMeasure_gibbsReferenceMeasure hlam hCm hC0
  rw [freeEnergy_eq_gibbsFreeEnergy_add_klDiv hlam hCm hC0
    (integrable_cost_gibbsReferenceMeasure hlam hCm hC0)
    (klDiv_gibbsReferenceMeasure_ne_top hlam hCm hC0),
    klDiv_self, ENNReal.toReal_zero, mul_zero, add_zero]

/-- **Unique minimizer of the KL-regularized control objective**: among probability measures `P`
with `Integrable C P` and $D_{\mathrm{KL}}(P \Vert Q) < \infty$, the free energy equals
$-\lambda \log Z$ if and only if $P = Q^\ast$. -/
theorem freeEnergy_eq_gibbsFreeEnergy_iff [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {lam : ℝ} (hlam : 0 < lam) {C : Ω → ℝ} (hCm : AEMeasurable C Q) (hC0 : 0 ≤ᵐ[Q] C)
    (hCP : Integrable C P) (hfin : klDiv P Q ≠ ∞) :
    ∫ ω, C ω ∂P + lam * (klDiv P Q).toReal = -lam * Real.log (partitionFunction lam Q C) ↔
      P = gibbsReferenceMeasure lam Q C := by
  have : IsProbabilityMeasure (gibbsReferenceMeasure lam Q C) :=
    isProbabilityMeasure_gibbsReferenceMeasure hlam hCm hC0
  rw [freeEnergy_eq_gibbsFreeEnergy_add_klDiv hlam hCm hC0 hCP hfin]
  have hQstar_fin : klDiv P (gibbsReferenceMeasure lam Q C) ≠ ∞ := by
    have h_enn := klDiv_gibbsReferenceMeasure_add_ofReal_neg_log hlam hCm hC0 hCP
    have hr_top : klDiv P Q + ENNReal.ofReal ((1 / lam) * ∫ ω, C ω ∂P) ≠ ∞ :=
      ENNReal.add_ne_top.2 ⟨hfin, ENNReal.ofReal_ne_top⟩
    exact (ENNReal.add_ne_top.1 (h_enn ▸ hr_top)).1
  constructor
  · intro h
    have h0 : (klDiv P (gibbsReferenceMeasure lam Q C)).toReal = 0 := by nlinarith
    have hkl0 : klDiv P (gibbsReferenceMeasure lam Q C) = 0 := by
      rw [← ENNReal.ofReal_toReal hQstar_fin, h0, ENNReal.ofReal_zero]
    exact klDiv_eq_zero_iff.1 hkl0
  · rintro rfl
    simp

end GibbsReference

/-! ### Section 4: Order `α = 0.5`, squared Hellinger distance, and unique symmetry order -/

section HalfOrderAndSymmetry

variable {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω}

private lemma ofReal_half : ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ℝ≥0∞) := by
  rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat, one_div]

/-- If `P ≪ Q` are probability measures, then their squared Hellinger distance is strictly less
than `2`. -/
theorem hellingerSq_lt_two_of_ac [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hPQ : P ≪ Q) : hellingerSq P Q < 2 := by
  have h_ne0 : ehellingerAffinity P Q ≠ 0 := by
    rw [ehellingerAffinity_def]
    exact hellingerIntegral_ne_zero_of_ac hPQ (by norm_num)
  have h_aff_pos : 0 < hellingerAffinity P Q := by
    by_contra hle
    push Not at hle
    exact h_ne0 (by
      rw [ehellingerAffinity_eq_ofReal_hellingerAffinity, ENNReal.ofReal_eq_zero.2 hle])
  rw [hellingerSq_eq_two_mul_one_sub_hellingerAffinity]
  linarith

/-- **Extended-nonnegative Hellinger identity at `α = 1/2`**: when `hellingerSq P Q < 2`,
$D_{1/2}(P \Vert Q) = -2 \log(1 - H^2(P \Vert Q) / 2)$. -/
theorem renyiDiv_half_eq_ofReal_neg_two_mul_log [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hH : hellingerSq P Q < 2) :
    renyiDiv (ENNReal.ofReal (1 / 2)) P Q =
      ENNReal.ofReal (-2 * Real.log (1 - hellingerSq P Q / 2)) := by
  have h_aff : hellingerAffinity P Q = 1 - hellingerSq P Q / 2 := by
    rw [hellingerSq_eq_two_mul_one_sub_hellingerAffinity]; ring
  have h_aff_pos : 0 < hellingerAffinity P Q := by linarith
  have h_aff_le : hellingerAffinity P Q ≤ 1 := hellingerAffinity_le_one P Q
  rw [ofReal_half, renyiDiv_half, ehellingerAffinity_eq_ofReal_hellingerAffinity,
    ENNReal.log_ofReal_of_pos h_aff_pos, ← EReal.coe_neg, EReal.real_coe_toENNReal,
    ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two, ← h_aff]
  congr 1
  ring

/-- **Real-valued Hellinger identity at `α = 1/2`**: when `hellingerSq P Q < 2`,
$D_{1/2}(P \Vert Q) = -2 \log(1 - H^2(P \Vert Q) / 2)$. -/
theorem toReal_renyiDiv_half_eq_neg_two_mul_log [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hH : hellingerSq P Q < 2) :
    (renyiDiv (ENNReal.ofReal (1 / 2)) P Q).toReal =
      -2 * Real.log (1 - hellingerSq P Q / 2) := by
  have h_pos : 0 < 1 - hellingerSq P Q / 2 := by linarith
  have h_le : 1 - hellingerSq P Q / 2 ≤ 1 := by linarith [hellingerSq_nonneg P Q]
  have h_nn : 0 ≤ -2 * Real.log (1 - hellingerSq P Q / 2) :=
    mul_nonneg_of_nonpos_of_nonpos (by norm_num) (Real.log_nonpos h_pos.le h_le)
  rw [renyiDiv_half_eq_ofReal_neg_two_mul_log hH, ENNReal.toReal_ofReal h_nn]

/-- Squared Hellinger formula at `α = 1/2` for mutually dominating (`P ≪ Q`) probability
measures. -/
theorem toReal_renyiDiv_half_eq_neg_two_mul_log_of_ac [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hPQ : P ≪ Q) :
    (renyiDiv (ENNReal.ofReal (1 / 2)) P Q).toReal =
      -2 * Real.log (1 - hellingerSq P Q / 2) :=
  toReal_renyiDiv_half_eq_neg_two_mul_log (hellingerSq_lt_two_of_ac hPQ)

/-- **Symmetry of `D_{1/2}`**: on any measurable space, $D_{1/2}(P \Vert Q) = D_{1/2}(Q \Vert P)$
for all $\sigma$-finite measures $P, Q$. -/
theorem renyiDiv_half_comm (P Q : Measure Ω) [SigmaFinite P] [SigmaFinite Q] :
    renyiDiv (ENNReal.ofReal (1 / 2)) P Q = renyiDiv (ENNReal.ofReal (1 / 2)) Q P := by
  rw [ofReal_half]
  exact InformationTheory.renyiDiv_half_comm

private lemma bernoulliBool_pos (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ∀ x : Bool, bernoulliMeasure true false p {x} ≠ 0 := by
  rintro (_ | _)
  · rw [bernoulliMeasure_apply_of_notMem_of_mem _ (MeasurableSet.singleton false) (by simp)
      (by simp), ENNReal.coe_ne_zero, ← NNReal.coe_ne_zero]
    change (1 - (p : ℝ)) ≠ 0; linarith
  · rw [bernoulliMeasure_apply_of_mem_of_notMem _ (MeasurableSet.singleton true) (by simp)
      (by simp), ENNReal.coe_ne_zero, ← NNReal.coe_ne_zero]
    exact hp0.ne'

private lemma bernoulliBool_true (p : unitInterval) :
    bernoulliMeasure true false p {true} = ENNReal.ofReal (p : ℝ) := by
  rw [bernoulliMeasure_apply_of_mem_of_notMem _ (MeasurableSet.singleton true) (by simp)
    (by simp), ← ENNReal.ofReal_coe_nnreal]; simp

private lemma bernoulliBool_false (p : unitInterval) :
    bernoulliMeasure true false p {false} = ENNReal.ofReal (1 - (p : ℝ)) := by
  rw [bernoulliMeasure_apply_of_notMem_of_mem _ (MeasurableSet.singleton false) (by simp)
    (by simp), ← ENNReal.ofReal_coe_nnreal]; simp

private lemma hellingerIntegral_bernoulliBool {p q : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) {α : ℝ} (hα : 0 < α) :
    hellingerIntegral α (bernoulliMeasure true false p) (bernoulliMeasure true false q) =
      ENNReal.ofReal ((p : ℝ) ^ α * (q : ℝ) ^ (1 - α) +
        (1 - (p : ℝ)) ^ α * (1 - (q : ℝ)) ^ (1 - α)) := by
  have hac : bernoulliMeasure true false p ≪ bernoulliMeasure true false q :=
    absolutelyContinuous_of_forall_singleton_ne_zero (bernoulliBool_pos q hq0 hq1)
  rw [hellingerIntegral_of_pos_of_ac hα hac, lintegral_fintype, Fintype.sum_bool,
    Measure.rnDeriv_eq_measure_singleton_div
      (bernoulliBool_pos q hq0 hq1 true) (measure_ne_top _ _),
    Measure.rnDeriv_eq_measure_singleton_div
      (bernoulliBool_pos q hq0 hq1 false) (measure_ne_top _ _),
    bernoulliBool_true p, bernoulliBool_false p, bernoulliBool_true q, bernoulliBool_false q,
    ← ENNReal.ofReal_div_of_pos hq0, ← ENNReal.ofReal_div_of_pos (sub_pos.2 hq1),
    ENNReal.ofReal_rpow_of_pos (div_pos hp0 hq0),
    ENNReal.ofReal_rpow_of_pos (div_pos (sub_pos.2 hp1) (sub_pos.2 hq1)),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  rw [Real.div_rpow hp0.le hq0.le, Real.div_rpow (sub_nonneg.2 hp1.le) (sub_nonneg.2 hq1.le)]
  have h1 : ((p : ℝ) ^ α / (q : ℝ) ^ α) * (q : ℝ) = (p : ℝ) ^ α * (q : ℝ) ^ (1 - α) := by
    rw [Real.rpow_sub hq0 1 α, Real.rpow_one]; ring
  have h2 : ((1 - (p : ℝ)) ^ α / (1 - (q : ℝ)) ^ α) * (1 - (q : ℝ)) =
      (1 - (p : ℝ)) ^ α * (1 - (q : ℝ)) ^ (1 - α) := by
    rw [Real.rpow_sub (sub_pos.2 hq1) 1 α, Real.rpow_one]; ring
  rw [h1, h2]

private lemma renyiDiv_one_not_comm_bool :
    ∃ (P Q : Measure Bool), IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
      P ≪ Q ∧ Q ≪ P ∧ renyiDiv (ENNReal.ofReal 1) P Q ≠ renyiDiv (ENNReal.ofReal 1) Q P := by
  let p : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  let q : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let P : Measure Bool := bernoulliMeasure true false p
  let Q : Measure Bool := bernoulliMeasure true false q
  have hPpos : ∀ x : Bool, P {x} ≠ 0 := bernoulliBool_pos p (by norm_num [p]) (by norm_num [p])
  have hQpos : ∀ x : Bool, Q {x} ≠ 0 := bernoulliBool_pos q (by norm_num [q]) (by norm_num [q])
  refine ⟨P, Q, inferInstance, inferInstance,
    absolutelyContinuous_of_forall_singleton_ne_zero hQpos,
    absolutelyContinuous_of_forall_singleton_ne_zero hPpos, fun heq ↦ ?_⟩
  rw [ENNReal.ofReal_one, renyiDiv_one, renyiDiv_one, klDiv_eq_ofReal_sum_log_singleton hQpos,
    klDiv_eq_ofReal_sum_log_singleton hPpos] at heq
  simp only [probReal_univ, add_sub_cancel_right] at heq
  have hvals : P.real {true} = 1 / 4 ∧ P.real {false} = 3 / 4 ∧
      Q.real {true} = 1 / 2 ∧ Q.real {false} = 1 / 2 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [P, Q, p, q] <;> norm_num
  have hPQ_real : ∑ x : Bool, P.real {x} * Real.log (P.real {x} / Q.real {x}) =
      (1 / 4 : ℝ) * Real.log (1 / 2) + (3 / 4 : ℝ) * Real.log (3 / 2) := by
    rw [Fintype.sum_bool, hvals.1, hvals.2.1, hvals.2.2.1, hvals.2.2.2]; norm_num
  have hQP_real : ∑ x : Bool, Q.real {x} * Real.log (Q.real {x} / P.real {x}) =
      (1 / 2 : ℝ) * Real.log 2 + (1 / 2 : ℝ) * Real.log (2 / 3) := by
    rw [Fintype.sum_bool, hvals.1, hvals.2.1, hvals.2.2.1, hvals.2.2.2]; norm_num
  rw [hPQ_real, hQP_real] at heq
  have hB_pos : 0 < (1 / 2 : ℝ) * Real.log 2 + (1 / 2 : ℝ) * Real.log (2 / 3) := by
    have hB_eq : (1 / 2 : ℝ) * Real.log 2 + (1 / 2 : ℝ) * Real.log (2 / 3) =
        (1 / 2 : ℝ) * Real.log (4 / 3) := by
      rw [← mul_add, ← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    rw [hB_eq]
    exact mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have hA_pos : 0 < (1 / 4 : ℝ) * Real.log (1 / 2) + (3 / 4 : ℝ) * Real.log (3 / 2) := by
    by_contra! hle
    exact (ENNReal.ofReal_pos.2 hB_pos).ne' (by rw [← heq, ENNReal.ofReal_eq_zero.2 hle])
  have heq_real := (ENNReal.ofReal_eq_ofReal_iff hA_pos.le hB_pos.le).1 heq
  have hdiff : (1 / 4 : ℝ) * Real.log (1 / 2) + (3 / 4 : ℝ) * Real.log (3 / 2) -
      ((1 / 2 : ℝ) * Real.log 2 + (1 / 2 : ℝ) * Real.log (2 / 3)) =
      (1 / 4 : ℝ) * Real.log (243 / 256) := by
    rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv,
      Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num),
      show (243 : ℝ) = 3 ^ 5 by norm_num, show (256 : ℝ) = 2 ^ 8 by norm_num,
      Real.log_pow, Real.log_pow]
    ring
  have hlog_neg : Real.log (243 / 256) < 0 := Real.log_neg (by norm_num) (by norm_num)
  linarith

private lemma tendsto_pow_add_one_sub_pow {r : ℝ} (hr : 0 < r) :
    Tendsto (fun p : ℝ ↦ p ^ r + (1 - p) ^ r) (𝓝[>] 0) (𝓝 1) := by
  have hp1 : Tendsto (fun p : ℝ ↦ p ^ r) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow hr.ne'] using
      ((Real.continuous_rpow_const hr.le).tendsto 0).mono_left nhdsWithin_le_nhds
  have hp2 : Tendsto (fun p : ℝ ↦ (1 - p) ^ r) (𝓝[>] 0) (𝓝 1) := by
    have h_one_sub : Continuous (fun p : ℝ ↦ 1 - p) :=
      (continuous_const : Continuous fun _ : ℝ ↦ (1 : ℝ)).sub continuous_id
    simpa [Function.comp_def, Real.one_rpow] using
      (((Real.continuous_rpow_const hr.le).comp h_one_sub).tendsto 0).mono_left nhdsWithin_le_nhds
  simpa using hp1.add hp2

/-- **Uniqueness of `α = 1/2` as the symmetric Rényi divergence order**: for `α > 0`,
$D_\alpha(P \Vert Q) = D_\alpha(Q \Vert P)$ holds for all mutually absolutely continuous
probability measures on `Bool` if and only if $\alpha = 1/2$. -/
theorem forall_renyiDiv_comm_iff_eq_half {α : ℝ} (hα : 0 < α) :
    (∀ (P Q : Measure Bool) [IsProbabilityMeasure P] [IsProbabilityMeasure Q],
      P ≪ Q → Q ≪ P → renyiDiv (ENNReal.ofReal α) P Q = renyiDiv (ENNReal.ofReal α) Q P) ↔
      α = 1 / 2 := by
  refine ⟨fun hsymm ↦ ?_, fun h_half P Q _ _ _ _ ↦ by rw [h_half]; exact renyiDiv_half_comm P Q⟩
  by_cases hα1 : α = 1
  · subst hα1
    obtain ⟨P, Q, _, _, hPQ, hQP, hne⟩ := renyiDiv_one_not_comm_bool
    exact False.elim (hne (hsymm P Q hPQ hQP))
  let q : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have ha0 : ENNReal.ofReal α ≠ 0 := (ENNReal.ofReal_pos.2 hα).ne'
  have ha1 : ENNReal.ofReal α ≠ 1 := fun h ↦
    hα1 (by simpa [hα.le] using congrArg ENNReal.toReal h)
  have h_eq_for_p : ∀ {p : ℝ}, 0 < p → p < 1 →
      (p ^ α + (1 - p) ^ α) * (1 / 2 : ℝ) ^ (1 - α) =
        (1 / 2 : ℝ) ^ α * (p ^ (1 - α) + (1 - p) ^ (1 - α)) := by
    intro p hp0 hp1
    let pu : unitInterval := ⟨p, hp0.le, hp1.le⟩
    let P : Measure Bool := bernoulliMeasure true false pu
    let Q : Measure Bool := bernoulliMeasure true false q
    have hPpos : ∀ x : Bool, P {x} ≠ 0 := bernoulliBool_pos pu hp0 hp1
    have hQpos : ∀ x : Bool, Q {x} ≠ 0 := bernoulliBool_pos q (by norm_num [q]) (by norm_num [q])
    have hH : hellingerIntegral α P Q = hellingerIntegral α Q P := by
      have hPQ_exp := exp_mul_renyiDiv (μ := P) (ν := Q) ha0 ha1 ENNReal.ofReal_ne_top
      have hQP_exp := exp_mul_renyiDiv (μ := Q) (ν := P) ha0 ha1 ENNReal.ofReal_ne_top
      rw [ENNReal.toReal_ofReal hα.le] at hPQ_exp hQP_exp
      rw [← hPQ_exp, ← hQP_exp,
        hsymm P Q (absolutelyContinuous_of_forall_singleton_ne_zero hQpos)
          (absolutelyContinuous_of_forall_singleton_ne_zero hPpos)]
    rw [hellingerIntegral_bernoulliBool hp0 hp1 (by norm_num [q]) (by norm_num [q]) hα,
      hellingerIntegral_bernoulliBool (by norm_num [q]) (by norm_num [q]) hp0 hp1 hα] at hH
    have hH_real := (ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)).1 hH
    change p ^ α * (1 / 2 : ℝ) ^ (1 - α) + (1 - p) ^ α * (1 - 1 / 2 : ℝ) ^ (1 - α) =
      (1 / 2 : ℝ) ^ α * p ^ (1 - α) + (1 - 1 / 2 : ℝ) ^ α * (1 - p) ^ (1 - α) at hH_real
    norm_num at hH_real
    linarith
  have h_ev : ∀ᶠ p : ℝ in 𝓝[>] 0,
      (p ^ α + (1 - p) ^ α) * (1 / 2 : ℝ) ^ (1 - α) =
        (1 / 2 : ℝ) ^ α * (p ^ (1 - α) + (1 - p) ^ (1 - α)) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with p hp
    exact h_eq_for_p hp.1 hp.2
  have h_lhs : Tendsto (fun p : ℝ ↦ (p ^ α + (1 - p) ^ α) * (1 / 2 : ℝ) ^ (1 - α))
      (𝓝[>] 0) (𝓝 ((1 / 2 : ℝ) ^ (1 - α))) := by
    simpa using (tendsto_pow_add_one_sub_pow hα).mul_const ((1 / 2 : ℝ) ^ (1 - α))
  rcases lt_or_gt_of_ne hα1 with hlt | hgt
  · have h_rhs : Tendsto (fun p : ℝ ↦ (1 / 2 : ℝ) ^ α * (p ^ (1 - α) + (1 - p) ^ (1 - α)))
        (𝓝[>] 0) (𝓝 ((1 / 2 : ℝ) ^ α)) := by
      simpa using (tendsto_pow_add_one_sub_pow (sub_pos.2 hlt)).const_mul ((1 / 2 : ℝ) ^ α)
    have h_pow_eq : (1 / 2 : ℝ) ^ (1 - α) = (1 / 2 : ℝ) ^ α :=
      tendsto_nhds_unique (h_lhs.congr' h_ev) h_rhs
    have hlog := congrArg Real.log h_pow_eq
    rw [Real.log_rpow (by norm_num), Real.log_rpow (by norm_num)] at hlog
    have hlog_ne : Real.log (1 / 2 : ℝ) ≠ 0 := by
      rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv]
      exact neg_ne_zero.2 (Real.log_pos one_lt_two).ne'
    have h_inj : 1 - α = α := mul_right_cancel₀ hlog_ne hlog
    linarith
  · have h_rhs : Tendsto (fun p : ℝ ↦ (1 / 2 : ℝ) ^ α * (p ^ (1 - α) + (1 - p) ^ (1 - α)))
        (𝓝[>] 0) atTop := by
      have hp1 : Tendsto (fun p : ℝ ↦ p ^ (1 - α)) (𝓝[>] 0) atTop :=
        tendsto_rpow_neg_nhdsGT_zero (sub_neg.2 hgt)
      have h_ge : ∀ᶠ p : ℝ in 𝓝[>] 0,
          (1 / 2 : ℝ) ^ α * p ^ (1 - α) ≤
            (1 / 2 : ℝ) ^ α * (p ^ (1 - α) + (1 - p) ^ (1 - α)) := by
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with p hp
        exact mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right (Real.rpow_nonneg (sub_nonneg.2 hp.2.le) _)) (by positivity)
      exact tendsto_atTop_mono' _ h_ge (Tendsto.const_mul_atTop (by positivity) hp1)
    exact False.elim (not_tendsto_atTop_of_tendsto_nhds (h_lhs.congr' h_ev) h_rhs)

/-- Specialization of the risk-sensitivity exponent $(\alpha - 1) / \lambda$ at $\alpha = 1/2$. -/
theorem half_sub_one_div_eq {lam : ℝ} (hlam : 0 < lam) :
    ((1 / 2 : ℝ) - 1) / lam = -1 / (2 * lam) ∧ -1 / (2 * lam) < 0 := by
  refine ⟨by ring, ?_⟩
  rw [neg_div]
  exact neg_neg_iff_pos.2 (by positivity)

end HalfOrderAndSymmetry

end Papers.arxiv_2609_07045
