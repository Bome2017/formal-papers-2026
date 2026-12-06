module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasios Papazafeiropoulos, "MISO
   Downlink with Fluid Antenna Multiple Access", arXiv:2605.23260 (v1),
   https://arxiv.org/abs/2605.23260. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2605_23260.OutageBounds
public import Papers.arxiv_2605_23260.SystemModel
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
public import TauCeti.Probability.Distributions.Gamma.Cdf

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.Basic

/-!
# Small-Threshold, Large-Array, Diversity, and Large-SIR Asymptotics

This module formalizes the small-threshold ($\gamma \to 0^+$) per-port SIR cumulative
distribution function asymptotics, large-array ($M \to \infty$) scaling laws, effective
diversity orders under FAMA port selection, large-SIR ($\gamma \to \infty$) complementary tail
asymptotics, and concrete multiuser FAMA probability-space benchmarks from Section IV.E.2,
Section IV.E.3, Section V, Appendix G, and Appendix H of Papazafeiropoulos, *"MISO Downlink
with Fluid Antenna Multiple Access"* (`arXiv:2605.23260v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_23260.isEquivalent_lowerIncompleteGamma_nhdsGT_zero`,
  `Papers.arxiv_2605_23260.isEquivalent_regularizedGamma_nhdsGT_zero`,
  `Papers.arxiv_2605_23260.isEquivalent_gammaMeasure_Iio_nhdsGT_zero`,
  `Papers.arxiv_2605_23260.singlePortOutage_eq_integral_regularizedGamma`,
  `Papers.arxiv_2605_23260.integral_rpow_gammaMeasure_unit`:
  small-argument Gamma CDF asymptotics and conditioning integral representation
  $F_X(\gamma) = \mathbb{E}_V[F_U(\gamma V)]$.
* `Papers.arxiv_2605_23260.isEquivalent_regularizedIncompleteBeta_nhdsGT_zero`,
  `Papers.arxiv_2605_23260.isEquivalent_singlePortOutage_nhdsGT_zero`,
  `Papers.arxiv_2605_23260.isEquivalent_mrtSirCdf_nhdsGT_zero`,
  `Papers.arxiv_2605_23260.isEquivalent_zfSirCdf_nhdsGT_zero`:
  small-threshold asymptotics of the regularized incomplete Beta function and per-port SIR CDFs
  under MRT and ZF precoding.
* `Papers.arxiv_2605_23260.isEquivalent_gamma_add_div_gamma_add_one`,
  `Papers.arxiv_2605_23260.mrtSmallGammaTerm`,
  `Papers.arxiv_2605_23260.zfSmallGammaTerm`,
  `Papers.arxiv_2605_23260.isEquivalent_mrtSirCdf_atTop`,
  `Papers.arxiv_2605_23260.isEquivalent_zfSirCdf_atTop`,
  `Papers.arxiv_2605_23260.isEquivalent_mrtSirCdf_of_mul_tendsto_zero`,
  `Papers.arxiv_2605_23260.isEquivalent_zfSirCdf_of_mul_tendsto_zero`,
  `Papers.arxiv_2605_23260.not_isEquivalent_mrtSirCdf_unrepaired`,
  `Papers.arxiv_2605_23260.not_isEquivalent_zfSirCdf_unrepaired`,
  `Papers.arxiv_2605_23260.counterexample_largeM_fixed_gamma_U4_L3`:
  Stirling Gamma-ratio scaling, exact fixed-$\gamma$ large-$M$ SIR CDF asymptotics, joint
  $M \gamma_M \to 0$ recovery, and disproof of the un-repaired fixed-$\gamma$ formulas.
* `Papers.arxiv_2605_23260.tendsto_log_div_log_of_isEquivalent_rpow`,
  `Papers.arxiv_2605_23260.tendsto_diversitySlope_mrtSirCdf`,
  `Papers.arxiv_2605_23260.tendsto_diversitySlope_zfSirCdf`,
  `Papers.arxiv_2605_23260.isEquivalent_famaOutageProb_mrt_indep_nhdsGT_zero`,
  `Papers.arxiv_2605_23260.tendsto_diversitySlope_famaOutageProb_mrt_indep`,
  `Papers.arxiv_2605_23260.isEquivalent_famaOutageProb_zf_indep_nhdsGT_zero`,
  `Papers.arxiv_2605_23260.tendsto_diversitySlope_famaOutageProb_zf_indep`,
  `Papers.arxiv_2605_23260.diversityOrder_loss_per_port`,
  `Papers.arxiv_2605_23260.diversityOrder_loss_fama`:
  exact small-$\gamma$ log-slope diversity orders ($M$, $M - U + 1$, $M N$, $(M - U + 1) N$)
  and diversity-order loss from ZF interference nulling.
* `Papers.arxiv_2605_23260.one_sub_singlePortOutage_eq_inv`,
  `Papers.arxiv_2605_23260.one_sub_singlePortOutage_eq_integral_Ioi`,
  `Papers.arxiv_2605_23260.isEquivalent_betaPrimePDFReal_atTop`,
  `Papers.arxiv_2605_23260.isEquivalent_one_sub_singlePortOutage_atTop`,
  `Papers.arxiv_2605_23260.isEquivalent_prob_gt_scheme_atTop`,
  `Papers.arxiv_2605_23260.tendsto_tailSlope_prob_gt_scheme_atTop`:
  large-SIR complementary CDF asymptotics $(b B(a, b))^{-1} \gamma^{-b}$ and universal
  interference-limited tail exponent $-L$ across MRT and ZF precoding.
* `Papers.arxiv_2605_23260.benchmarkChannelMeasure`,
  `Papers.arxiv_2605_23260.benchmarkSirMeasure`,
  `Papers.arxiv_2605_23260.benchmarkSirVec`,
  `Papers.arxiv_2605_23260.benchmark_M8_U4_L3_N8_W4_nonvacuity`:
  explicit product-measure benchmark instantiating the default simulation configuration
  ($M = 8, U = 4, L = 3, N = 8, W = 4, \lambda = 1$).

## Source correspondence

* Section IV.E.2, Remark 4 & Appendix G, Eqs. (109)–(113):
  `isEquivalent_lowerIncompleteGamma_nhdsGT_zero`,
  `isEquivalent_regularizedGamma_nhdsGT_zero`, `isEquivalent_gammaMeasure_Iio_nhdsGT_zero`,
  `singlePortOutage_eq_integral_regularizedGamma`, `integral_rpow_gammaMeasure_unit`.
* Section IV.E.2, Proposition 2 (`lem2`) Part 1, Proposition 3 Part 1, Eqs. (53) & (55):
  `isEquivalent_regularizedIncompleteBeta_nhdsGT_zero`,
  `isEquivalent_singlePortOutage_nhdsGT_zero`, `isEquivalent_mrtSirCdf_nhdsGT_zero`,
  `isEquivalent_zfSirCdf_nhdsGT_zero`.
* Section IV.E.2, Proposition 2 (`lem2`) Part 2, Proposition 3 Part 2, Eqs. (54), (56) &
  Appendix G, Eqs. (114)–(115): `isEquivalent_gamma_add_div_gamma_add_one`,
  `mrtSmallGammaTerm`, `isEquivalent_mrtSmallGammaTerm_atTop`, `zfSmallGammaTerm`,
  `isEquivalent_zfSmallGammaTerm_atTop`, `isEquivalent_mrtSirCdf_atTop`,
  `isEquivalent_zfSirCdf_atTop`, `isEquivalent_mrtSirCdf_of_mul_tendsto_zero`,
  `isEquivalent_zfSirCdf_of_mul_tendsto_zero`, `tendsto_mrtSirCdf_div_unrepaired_zero`,
  `not_isEquivalent_mrtSirCdf_unrepaired`, `not_isEquivalent_zfSirCdf_unrepaired`,
  `counterexample_largeM_fixed_gamma_U4_L3`.
* Section IV.E.2, Remark 5 & Corollary 4, Eqs. (57)–(59):
  `tendsto_log_div_log_of_isEquivalent_rpow`, `tendsto_diversitySlope_mrtSirCdf`,
  `tendsto_diversitySlope_zfSirCdf`, `isEquivalent_famaOutageProb_mrt_indep_nhdsGT_zero`,
  `tendsto_diversitySlope_famaOutageProb_mrt_indep`,
  `isEquivalent_famaOutageProb_zf_indep_nhdsGT_zero`,
  `tendsto_diversitySlope_famaOutageProb_zf_indep`, `diversityOrder_loss_per_port`,
  `diversityOrder_loss_fama`.
* Section IV.E.3, Proposition 4 (`prop3`), Eqs. (60)–(61) & Appendix H, Eqs. (116)–(118):
  `one_sub_singlePortOutage_eq_inv`, `one_sub_singlePortOutage_eq_integral_Ioi`,
  `isEquivalent_betaPrimePDFReal_atTop`, `isEquivalent_one_sub_singlePortOutage_atTop`,
  `isEquivalent_prob_gt_scheme_atTop`, `tendsto_tailSlope_prob_gt_scheme_atTop`.
* Section V, Simulation Setup ($M = 8, U = 4, L = 3, N = 8, W = 4, \lambda = 1$):
  `benchmarkChannelMeasure`, `benchmarkSirMeasure`, `benchmarkSirVec`,
  `benchmark_M8_U4_L3_N8_W4_nonvacuity`.
-/

public section

noncomputable section

open Asymptotics Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2605_23260

/-! ### 1. Small-Argument Gamma CDF and Conditioning Identities -/

private lemma integral_zero_to_rpow {s : ℝ} (hs : 0 < s) (a : ℝ) :
    (∫ t in (0 : ℝ)..a, t ^ (s - 1)) = a ^ s / s := by
  rw [integral_rpow (Or.inl (by linarith : -1 < s - 1))]
  have hs1 : s - 1 + 1 = s := by ring
  rw [hs1, Real.zero_rpow hs.ne', sub_zero]

/-- Small-argument asymptotic equivalence of the lower incomplete Gamma function:
for $s > 0$, $\gamma(s, a) \sim a^s / s$ as $a \to 0^+$. -/
theorem isEquivalent_lowerIncompleteGamma_nhdsGT_zero {s : ℝ} (hs : 0 < s) :
    TauCeti.lowerIncompleteGamma s ~[𝓝[>] 0] fun a : ℝ ↦ a ^ s / s := by
  have hne : ∀ᶠ a : ℝ in 𝓝[>] 0, a ^ s / s ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
    exact div_ne_zero (Real.rpow_pos_of_pos ha s).ne' hs.ne'
  rw [Asymptotics.isEquivalent_iff_tendsto_one hne]
  have hlo : ∀ᶠ a : ℝ in 𝓝[>] 0,
      Real.exp (-a) ≤ TauCeti.lowerIncompleteGamma s a / (a ^ s / s) := by
    filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
    have hpos : 0 < a ^ s / s := div_pos (Real.rpow_pos_of_pos ha s) hs
    rw [le_div_iff₀ hpos, TauCeti.lowerIncompleteGamma_eq_integral ha.le,
      ← integral_zero_to_rpow hs a, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on ha.le
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < s - 1)).const_mul _)
      (TauCeti.intervalIntegrable_rpow_mul_exp_neg (by linarith : -1 < s - 1) 0 a) fun t ht ↦ ?_
    have ht_nonneg : 0 ≤ t ^ (s - 1) := Real.rpow_nonneg ht.1 (s - 1)
    have hexp : Real.exp (-a) ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by linarith [ht.2])
    simpa [mul_comm] using mul_le_mul_of_nonneg_left hexp ht_nonneg
  have hhi : ∀ᶠ a : ℝ in 𝓝[>] 0,
      TauCeti.lowerIncompleteGamma s a / (a ^ s / s) ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
    have hpos : 0 < a ^ s / s := div_pos (Real.rpow_pos_of_pos ha s) hs
    rw [div_le_one hpos, TauCeti.lowerIncompleteGamma_eq_integral ha.le,
      ← integral_zero_to_rpow hs a]
    refine intervalIntegral.integral_mono_on ha.le
      (TauCeti.intervalIntegrable_rpow_mul_exp_neg (by linarith : -1 < s - 1) 0 a)
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < s - 1)) fun t ht ↦ ?_
    have ht_nonneg : 0 ≤ t ^ (s - 1) := Real.rpow_nonneg ht.1 (s - 1)
    have hexp : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
    exact mul_le_of_le_one_right ht_nonneg hexp
  have hlim_lo : Tendsto (fun a : ℝ ↦ Real.exp (-a)) (𝓝[>] 0) (𝓝 1) := by
    have hcont : Continuous fun a : ℝ ↦ Real.exp (-a) := Real.continuous_exp.comp continuous_neg
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (hcont.tendsto 0)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lo tendsto_const_nhds hlo hhi

/-- Small-argument asymptotic equivalence of the regularized lower incomplete Gamma function:
for $s > 0$, $P(s, a) = \gamma(s, a) / \Gamma(s) \sim a^s / \Gamma(s + 1)$ as $a \to 0^+$. -/
theorem isEquivalent_regularizedGamma_nhdsGT_zero {s : ℝ} (hs : 0 < s) :
    TauCeti.regularizedGamma s ~[𝓝[>] 0] fun a : ℝ ↦ a ^ s / Real.Gamma (s + 1) := by
  have heq : TauCeti.regularizedGamma s =
      fun a : ℝ ↦ TauCeti.lowerIncompleteGamma s a / Real.Gamma s :=
    funext (TauCeti.regularizedGamma_eq_div s)
  rw [heq]
  refine ((isEquivalent_lowerIncompleteGamma_nhdsGT_zero hs).div
    (Asymptotics.IsEquivalent.refl (u := fun _ : ℝ ↦ Real.Gamma s))).trans_eventuallyEq ?_
  filter_upwards with a
  change (a ^ s / s) / Real.Gamma s = a ^ s / Real.Gamma (s + 1)
  rw [div_div, Real.Gamma_add_one hs.ne']

/-- Small-argument asymptotic equivalence of the unit-rate Gamma cumulative distribution
function: for $s > 0$, $\Pr\{U < a\} \sim a^s / \Gamma(s + 1)$ as $a \to 0^+$ when
$U \sim \Gamma(s, 1)$. -/
theorem isEquivalent_gammaMeasure_Iio_nhdsGT_zero {s : ℝ} (hs : 0 < s) :
    (fun a : ℝ ↦ (gammaMeasure s 1).real (Iio a)) ~[𝓝[>] 0]
      fun a : ℝ ↦ a ^ s / Real.Gamma (s + 1) := by
  have heq : (fun a : ℝ ↦ (gammaMeasure s 1).real (Iio a)) = TauCeti.regularizedGamma s := by
    ext a
    rw [measureReal_congr Iio_ae_eq_Iic,
      TauCeti.Probability.measureReal_Iic_gammaMeasure hs one_pos a, one_mul]
  rw [heq]
  exact isEquivalent_regularizedGamma_nhdsGT_zero hs

/-- Conditioning representation of the Beta-prime single-port outage probability over the
unit-rate Gamma interference power $V \sim \Gamma(b, 1)$: for $a, b, \gamma > 0$,
$F_X(\gamma) = \int \mathrm{regularizedGamma}(a, \gamma v)\,d\Gamma(b, 1)(v)$. -/
theorem singlePortOutage_eq_integral_regularizedGamma {a b gamma : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hgamma : 0 < gamma) :
    singlePortOutage a b gamma =
      ∫ v : ℝ, TauCeti.regularizedGamma a (gamma * v) ∂gammaMeasure b 1 := by
  let μ₁ : Measure ℝ := gammaMeasure a 1
  let μ₂ : Measure ℝ := gammaMeasure b 1
  let _ : IsProbabilityMeasure μ₁ := isProbabilityMeasure_gammaMeasure ha one_pos
  let _ : IsProbabilityMeasure μ₂ := isProbabilityMeasure_gammaMeasure hb one_pos
  let μ : Measure (ℝ × ℝ) := μ₁.prod μ₂
  have hlaw : HasLaw (fun z : ℝ × ℝ ↦ z.1 / z.2)
      (TauCeti.Probability.betaPrimeMeasure a b) μ :=
    ⟨(measurable_fst.div measurable_snd).aemeasurable,
      TauCeti.Probability.map_div_gammaMeasure ha hb one_pos⟩
  rw [← prob_lt_eq_singlePortOutage ha hb hgamma hlaw]
  let S : Set (ℝ × ℝ) := {z | z.1 < gamma * z.2}
  have hS_meas : MeasurableSet S :=
    measurableSet_lt measurable_fst (measurable_const.mul measurable_snd)
  have hae : ({z : ℝ × ℝ | z.1 / z.2 < gamma} : Set (ℝ × ℝ)) =ᵐ[μ] S := by
    filter_upwards [TauCeti.Probability.ae_mem_prod_Ioi_gammaMeasure
      (a := a) (r := 1) (b := b) (s := 1)] with z hz
    exact div_lt_iff₀ hz.2
  rw [measureReal_congr hae, measureReal_def, Measure.prod_apply_symm hS_meas]
  have hslice (v : ℝ) : μ₁ ((fun u : ℝ ↦ (u, v)) ⁻¹' S) =
      ENNReal.ofReal (TauCeti.regularizedGamma a (gamma * v)) := by
    have hpre : (fun u : ℝ ↦ (u, v)) ⁻¹' S = Iio (gamma * v) := rfl
    rw [hpre, ← ENNReal.ofReal_toReal (measure_ne_top μ₁ (Iio (gamma * v))), ← measureReal_def,
      measureReal_congr Iio_ae_eq_Iic,
      TauCeti.Probability.measureReal_Iic_gammaMeasure ha one_pos (gamma * v), one_mul]
  simp_rw [hslice]
  have hmeas : AEStronglyMeasurable (fun v : ℝ ↦ TauCeti.regularizedGamma a (gamma * v)) μ₂ :=
    (TauCeti.continuous_regularizedGamma a |>.comp
      (continuous_const.mul continuous_id)).aestronglyMeasurable
  have hnonneg : 0 ≤ᵐ[μ₂] fun v : ℝ ↦ TauCeti.regularizedGamma a (gamma * v) :=
    Filter.Eventually.of_forall fun v ↦ TauCeti.regularizedGamma_nonneg a (gamma * v)
  rw [← integral_eq_lintegral_of_nonneg_ae hnonneg hmeas]

/-- Fractional positive moment of a unit-rate Gamma law $\Gamma(b, 1)$: for $a, b > 0$,
$\int v^a\,d\Gamma(b, 1)(v) = \Gamma(b + a) / \Gamma(b)$. -/
theorem integral_rpow_gammaMeasure_unit {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ v : ℝ, v ^ a ∂gammaMeasure b 1 = Real.Gamma (b + a) / Real.Gamma b := by
  rw [TauCeti.Probability.integral_rpow_gammaMeasure hb one_pos (by linarith : -b < a),
    Real.one_rpow, one_mul]

/-! ### 2. Small-Threshold Asymptotics of Beta-Prime, MRT, and ZF SIR CDFs -/

private lemma beta_eq_Gamma_mul_div (a b : ℝ) :
    ProbabilityTheory.beta a b = Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) := rfl

private lemma one_div_mul_beta_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    1 / (a * ProbabilityTheory.beta a b) =
      Real.Gamma (b + a) / (Real.Gamma b * Real.Gamma (a + 1)) := by
  have hGa : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hGb : Real.Gamma b ≠ 0 := (Real.Gamma_pos_of_pos hb).ne'
  have hGab : Real.Gamma (a + b) ≠ 0 := (Real.Gamma_pos_of_pos (add_pos ha hb)).ne'
  rw [beta_eq_Gamma_mul_div, Real.Gamma_add_one ha.ne', add_comm b a]
  have ha' : a ≠ 0 := ha.ne'
  field_simp [ha', hGa, hGb, hGab]

private lemma min_le_one_sub_rpow_le_max (c : ℝ) {y t : ℝ} (hy1 : y < 1)
    (ht0 : 0 ≤ t) (hty : t ≤ y) :
    min 1 ((1 - y) ^ c) ≤ (1 - t) ^ c ∧ (1 - t) ^ c ≤ max 1 ((1 - y) ^ c) := by
  have h1y : 0 < 1 - y := by linarith
  have h1t : 0 < 1 - t := by linarith
  rcases le_or_gt 0 c with hc | hc
  · have hlo : (1 - y) ^ c ≤ (1 - t) ^ c := Real.rpow_le_rpow h1y.le (by linarith) hc
    have hhi : (1 - t) ^ c ≤ 1 := by
      simpa using Real.rpow_le_rpow h1t.le (by linarith : 1 - t ≤ 1) hc
    exact ⟨(min_le_right 1 _).trans hlo, hhi.trans (le_max_left 1 _)⟩
  · have hc' : 0 ≤ -c := by linarith
    have hlo' : (1 - t) ^ (-c) ≤ 1 := by
      simpa using Real.rpow_le_rpow h1t.le (by linarith : 1 - t ≤ 1) hc'
    have hhi' : (1 - y) ^ (-c) ≤ (1 - t) ^ (-c) := Real.rpow_le_rpow h1y.le (by linarith) hc'
    have hlo : 1 ≤ (1 - t) ^ c := by
      rw [show c = -(-c) by ring, Real.rpow_neg h1t.le]
      exact one_le_inv₀ (Real.rpow_pos_of_pos h1t (-c)) |>.mpr hlo'
    have hhi : (1 - t) ^ c ≤ (1 - y) ^ c := by
      rw [show c = -(-c) by ring, Real.rpow_neg h1t.le, Real.rpow_neg h1y.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos h1y (-c)) hhi'
    exact ⟨(min_le_left 1 _).trans hlo, hhi.trans (le_max_right 1 _)⟩

/-- Small-argument asymptotic equivalence of the regularized incomplete Beta function:
for $a, b > 0$, $I_y(a, b) \sim y^a / (a B(a, b))$ as $y \to 0^+$. -/
theorem isEquivalent_regularizedIncompleteBeta_nhdsGT_zero {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    TauCeti.regularizedIncompleteBeta a b ~[𝓝[>] 0]
      fun y : ℝ ↦ y ^ a / (a * ProbabilityTheory.beta a b) := by
  have hbeta : 0 < ProbabilityTheory.beta a b := ProbabilityTheory.beta_pos ha hb
  have hIoo : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
  have hne : ∀ᶠ y : ℝ in 𝓝[>] 0, y ^ a / (a * ProbabilityTheory.beta a b) ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    exact div_ne_zero (Real.rpow_pos_of_pos hy a).ne' (mul_pos ha hbeta).ne'
  rw [Asymptotics.isEquivalent_iff_tendsto_one hne]
  have hbounds : ∀ᶠ y : ℝ in 𝓝[>] 0,
      min 1 ((1 - y) ^ (b - 1)) ≤
        TauCeti.regularizedIncompleteBeta a b y / (y ^ a / (a * ProbabilityTheory.beta a b)) ∧
      TauCeti.regularizedIncompleteBeta a b y / (y ^ a / (a * ProbabilityTheory.beta a b)) ≤
        max 1 ((1 - y) ^ (b - 1)) := by
    filter_upwards [hIoo] with y hy
    have hden_pos : 0 < y ^ a / a := div_pos (Real.rpow_pos_of_pos hy.1 a) ha
    have hratio : TauCeti.regularizedIncompleteBeta a b y /
          (y ^ a / (a * ProbabilityTheory.beta a b)) =
        (∫ t in (0 : ℝ)..y, t ^ (a - 1) * (1 - t) ^ (b - 1)) / (y ^ a / a) := by
      rw [TauCeti.regularizedIncompleteBeta_def_of_mem_Icc ha hb ⟨hy.1.le, hy.2.le⟩]
      have ha' : a ≠ 0 := ha.ne'
      have hb' : ProbabilityTheory.beta a b ≠ 0 := hbeta.ne'
      field_simp [ha', hb']
    rw [hratio]
    have hint_mid : IntervalIntegrable (fun t : ℝ ↦ t ^ (a - 1) * (1 - t) ^ (b - 1))
        volume 0 y :=
      TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow ha hb
        ⟨le_rfl, zero_le_one⟩ ⟨hy.1.le, hy.2.le⟩
    have hint_base : IntervalIntegrable (fun t : ℝ ↦ t ^ (a - 1)) volume 0 y :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < a - 1)
    refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ hden_pos, ← integral_zero_to_rpow ha y,
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hy.1.le (hint_base.const_mul _) hint_mid
        fun t ht ↦ ?_
      have hmin := (min_le_one_sub_rpow_le_max (b - 1) hy.2 ht.1 ht.2).1
      simpa [mul_comm] using mul_le_mul_of_nonneg_left hmin (Real.rpow_nonneg ht.1 (a - 1))
    · rw [div_le_iff₀ hden_pos, ← integral_zero_to_rpow ha y,
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hy.1.le hint_mid (hint_base.const_mul _)
        fun t ht ↦ ?_
      have hmax := (min_le_one_sub_rpow_le_max (b - 1) hy.2 ht.1 ht.2).2
      simpa [mul_comm] using mul_le_mul_of_nonneg_left hmax (Real.rpow_nonneg ht.1 (a - 1))
  have h1y : Tendsto (fun y : ℝ ↦ (1 - y) ^ (b - 1)) (𝓝[>] 0) (𝓝 1) := by
    have hcont : ContinuousAt (fun y : ℝ ↦ (1 - y) ^ (b - 1)) 0 := by
      have hsub : ContinuousAt (fun y : ℝ ↦ 1 - y) 0 :=
        (continuous_const.sub continuous_id).continuousAt
      exact ContinuousAt.rpow hsub continuousAt_const (Or.inl (by norm_num))
    simpa using tendsto_nhdsWithin_of_tendsto_nhds hcont.tendsto
  have hlim_lo : Tendsto (fun y : ℝ ↦ min 1 ((1 - y) ^ (b - 1))) (𝓝[>] 0) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).min h1y
  have hlim_hi : Tendsto (fun y : ℝ ↦ max 1 ((1 - y) ^ (b - 1))) (𝓝[>] 0) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).max h1y
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lo hlim_hi
    (hbounds.mono fun _ h ↦ h.1) (hbounds.mono fun _ h ↦ h.2)

/-- Small-threshold asymptotic equivalence of the Beta-prime single-port outage probability:
for $a, b > 0$,
$F_X(\gamma) = I_{\gamma / (1 + \gamma)}(a, b) \sim
\gamma^a \frac{\Gamma(b + a)}{\Gamma(b)\,\Gamma(a + 1)}$ as $\gamma \to 0^+$. -/
theorem isEquivalent_singlePortOutage_nhdsGT_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    singlePortOutage a b ~[𝓝[>] 0]
      fun gamma : ℝ ↦
        gamma ^ a * (Real.Gamma (b + a) / (Real.Gamma b * Real.Gamma (a + 1))) := by
  have hmap : Tendsto (fun gamma : ℝ ↦ gamma / (1 + gamma)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : ContinuousAt (fun gamma : ℝ ↦ gamma / (1 + gamma)) 0 :=
        continuousAt_id.div (continuousAt_const.add continuousAt_id) (by norm_num)
      simpa using tendsto_nhdsWithin_of_tendsto_nhds hcont.tendsto
    · filter_upwards [self_mem_nhdsWithin] with gamma (hgamma : 0 < gamma)
      exact div_pos hgamma (by linarith)
  have hcomp := (isEquivalent_regularizedIncompleteBeta_nhdsGT_zero ha hb).comp_tendsto hmap
  have hrpow : (fun gamma : ℝ ↦ (gamma / (1 + gamma)) ^ a) ~[𝓝[>] 0]
      (fun gamma : ℝ ↦ gamma ^ a) := by
    have hne : ∀ᶠ gamma : ℝ in 𝓝[>] 0, gamma ^ a ≠ 0 := by
      filter_upwards [self_mem_nhdsWithin] with gamma (hgamma : 0 < gamma)
      exact (Real.rpow_pos_of_pos hgamma a).ne'
    rw [Asymptotics.isEquivalent_iff_tendsto_one hne]
    have heq : (fun gamma : ℝ ↦ (gamma / (1 + gamma)) ^ a / gamma ^ a) =ᶠ[𝓝[>] 0]
        (fun gamma : ℝ ↦ (1 + gamma) ^ (-a)) := by
      filter_upwards [self_mem_nhdsWithin] with gamma (hgamma : 0 < gamma)
      have h1g : 0 < 1 + gamma := by linarith
      have hgp : gamma ^ a ≠ 0 := (Real.rpow_pos_of_pos hgamma a).ne'
      have h1gp : (1 + gamma) ^ a ≠ 0 := (Real.rpow_pos_of_pos h1g a).ne'
      rw [Real.div_rpow hgamma.le h1g.le, Real.rpow_neg h1g.le]
      field_simp [hgp, h1gp]
    refine Filter.Tendsto.congr' heq.symm ?_
    have hcont : ContinuousAt (fun gamma : ℝ ↦ (1 + gamma) ^ (-a)) 0 :=
      ContinuousAt.rpow (continuousAt_const.add continuousAt_id) continuousAt_const
        (Or.inl (by norm_num))
    simpa using tendsto_nhdsWithin_of_tendsto_nhds hcont.tendsto
  have h1 : singlePortOutage a b =
      (TauCeti.regularizedIncompleteBeta a b ∘ fun gamma : ℝ ↦ gamma / (1 + gamma)) := rfl
  rw [h1]
  refine hcomp.trans ?_
  have hdiv := hrpow.div
    (Asymptotics.IsEquivalent.refl (u := fun _ : ℝ ↦ a * ProbabilityTheory.beta a b))
  refine hdiv.trans_eventuallyEq ?_
  filter_upwards with gamma
  change gamma ^ a / (a * ProbabilityTheory.beta a b) =
    gamma ^ a * (Real.Gamma (b + a) / (Real.Gamma b * Real.Gamma (a + 1)))
  rw [div_eq_mul_one_div, one_div_mul_beta_eq ha hb]

/-- Small-threshold asymptotic equivalence of the per-port SIR CDF under MRT precoding:
for $M, L \ge 1$,
$F_X^{\mathrm{MRT}}(\gamma) \sim \gamma^M \frac{\Gamma(L + M)}{\Gamma(L)\,\Gamma(M + 1)}$
as $\gamma \to 0^+$. -/
theorem isEquivalent_mrtSirCdf_nhdsGT_zero {M L : ℕ} (hM : 1 ≤ M) (hL : 1 ≤ L) :
    mrtSirCdf M L ~[𝓝[>] 0]
      fun gamma : ℝ ↦
        gamma ^ M *
          (Real.Gamma ((L : ℝ) + (M : ℝ)) /
            (Real.Gamma (L : ℝ) * Real.Gamma ((M : ℝ) + 1))) := by
  have ha : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hb : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have h := isEquivalent_singlePortOutage_nhdsGT_zero ha hb
  refine (Filter.EventuallyEq.of_eq (funext (mrtSirCdf_def M L))).trans_isEquivalent
    (h.trans_eventuallyEq ?_)
  filter_upwards with gamma
  rw [Real.rpow_natCast]

/-- Small-threshold asymptotic equivalence of the per-port SIR CDF under ZF precoding:
for $1 \le U \le M$ and $L \ge 1$,
$F_X^{\mathrm{ZF}}(\gamma) \sim \gamma^{M - U + 1}
\frac{\Gamma(L + M - U + 1)}{\Gamma(L)\,\Gamma(M - U + 2)}$ as $\gamma \to 0^+$. -/
theorem isEquivalent_zfSirCdf_nhdsGT_zero {M U L : ℕ}
    (hU : 1 ≤ U) (hUM : U ≤ M) (hL : 1 ≤ L) :
    zfSirCdf M U L ~[𝓝[>] 0]
      fun gamma : ℝ ↦
        gamma ^ (M - U + 1) *
          (Real.Gamma ((L : ℝ) + ((M - U + 1 : ℕ) : ℝ)) /
            (Real.Gamma (L : ℝ) * Real.Gamma (((M - U + 1 : ℕ) : ℝ) + 1))) := by
  have hMeff : 1 ≤ M - U + 1 := effectiveDim_pos .zf hU hUM
  have heq : zfSirCdf M U L = mrtSirCdf (M - U + 1) L :=
    funext fun g ↦ by rw [zfSirCdf_def, mrtSirCdf_def]
  rw [heq]
  exact isEquivalent_mrtSirCdf_nhdsGT_zero hMeff hL

/-! ### 3. Large-Array Scaling Laws, Exact Repair, and Fixed-Threshold Disproof -/

/-- Stirling asymptotic equivalence for the Gamma ratio: for any real $L$,
$\Gamma(L + M) / \Gamma(M + 1) \sim M^{L - 1}$ as $M \to \infty$ in $\mathbb{N}$. -/
theorem isEquivalent_gamma_add_div_gamma_add_one (L : ℝ) :
    (fun M : ℕ ↦ Real.Gamma (L + (M : ℝ)) / Real.Gamma ((M : ℝ) + 1)) ~[atTop]
      (fun M : ℕ ↦ (M : ℝ) ^ (L - 1)) := by
  have hG := Real.isEquivalent_Gamma_natCast_add_one_add (L - 1)
  have hlhs : (fun M : ℕ ↦ Real.Gamma (L + (M : ℝ)) / Real.Gamma ((M : ℝ) + 1)) =
      fun M : ℕ ↦ Real.Gamma ((M : ℝ) + 1 + (L - 1)) / (M.factorial : ℝ) := by
    ext M
    rw [show L + (M : ℝ) = (M : ℝ) + 1 + (L - 1) by ring, Real.Gamma_nat_eq_factorial]
  rw [hlhs]
  refine (hG.div (Asymptotics.IsEquivalent.refl
    (u := fun M : ℕ ↦ (M.factorial : ℝ)))).trans_eventuallyEq ?_
  filter_upwards with M
  have hfac : (M.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero M)
  exact mul_div_cancel_right₀ ((M : ℝ) ^ (L - 1)) hfac

/-- Leading small-$\gamma$ asymptotic term
$\gamma^M \frac{\Gamma(L + M)}{\Gamma(L)\,\Gamma(M + 1)}$ of the per-port MRT SIR CDF. -/
@[expose, nolint defsWithUnderscore]
def mrtSmallGammaTerm (M L : ℕ) (gamma : ℝ) : ℝ :=
  gamma ^ M *
    (Real.Gamma ((L : ℝ) + (M : ℝ)) / (Real.Gamma (L : ℝ) * Real.Gamma ((M : ℝ) + 1)))

/-- Definitional unfolding of `mrtSmallGammaTerm`. -/
theorem mrtSmallGammaTerm_def (M L : ℕ) (gamma : ℝ) :
    mrtSmallGammaTerm M L gamma =
      gamma ^ M *
        (Real.Gamma ((L : ℝ) + (M : ℝ)) /
          (Real.Gamma (L : ℝ) * Real.Gamma ((M : ℝ) + 1))) := rfl

/-- As $M \to \infty$ with $L > 0$ and $\gamma \neq 0$, the small-$\gamma$ MRT leading term
satisfies `mrtSmallGammaTerm M L gamma ~ (M ^ (L - 1) / Γ(L)) * gamma ^ M`. -/
theorem isEquivalent_mrtSmallGammaTerm_atTop {L : ℕ} (hL : 0 < L) {gamma : ℝ}
    (hgamma : gamma ≠ 0) :
    (fun M : ℕ ↦ mrtSmallGammaTerm M L gamma) ~[atTop]
      fun M : ℕ ↦ ((M : ℝ) ^ ((L : ℝ) - 1) / Real.Gamma (L : ℝ)) * gamma ^ M := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hGL_ne : Real.Gamma (L : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos hL_pos).ne'
  have hne : ∀ᶠ M : ℕ in atTop,
      ((M : ℝ) ^ ((L : ℝ) - 1) / Real.Gamma (L : ℝ)) * gamma ^ M ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with M hM
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    exact mul_ne_zero (div_ne_zero (Real.rpow_pos_of_pos hM_pos _).ne' hGL_ne)
      (pow_ne_zero M hgamma)
  have hne_stirling : ∀ᶠ M : ℕ in atTop, (M : ℝ) ^ ((L : ℝ) - 1) ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with M hM
    exact (Real.rpow_pos_of_pos (by exact_mod_cast hM : (0 : ℝ) < (M : ℝ)) _).ne'
  have hstirling := (Asymptotics.isEquivalent_iff_tendsto_one hne_stirling).mp
    (isEquivalent_gamma_add_div_gamma_add_one (L : ℝ))
  rw [Asymptotics.isEquivalent_iff_tendsto_one hne]
  refine hstirling.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with M hM
  have hM_ne : (M : ℝ) ^ ((L : ℝ) - 1) ≠ 0 :=
    (Real.rpow_pos_of_pos (by exact_mod_cast hM : (0 : ℝ) < (M : ℝ)) _).ne'
  have hgM : gamma ^ M ≠ 0 := pow_ne_zero M hgamma
  have hGM1 : Real.Gamma ((M : ℝ) + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  dsimp [mrtSmallGammaTerm]
  field_simp [hGL_ne, hM_ne, hgM, hGM1]

/-- Leading small-$\gamma$ asymptotic term
$\gamma^{M - U + 1} \frac{\Gamma(L + M - U + 1)}{\Gamma(L)\,\Gamma(M - U + 2)}$ of the per-port
ZF SIR CDF. -/
@[expose, nolint defsWithUnderscore]
def zfSmallGammaTerm (M U L : ℕ) (gamma : ℝ) : ℝ :=
  mrtSmallGammaTerm (M - U + 1) L gamma

/-- Definitional unfolding of `zfSmallGammaTerm`. -/
theorem zfSmallGammaTerm_def (M U L : ℕ) (gamma : ℝ) :
    zfSmallGammaTerm M U L gamma =
      gamma ^ (M - U + 1) *
        (Real.Gamma ((L : ℝ) + ((M - U + 1 : ℕ) : ℝ)) /
          (Real.Gamma (L : ℝ) * Real.Gamma (((M - U + 1 : ℕ) : ℝ) + 1))) := rfl

private lemma tendsto_sub_add_one_atTop (U : ℕ) :
    Tendsto (fun M : ℕ ↦ M - U + 1) atTop atTop := by
  rw [tendsto_atTop_atTop]
  exact fun b ↦ ⟨b + U, fun M hM ↦ by omega⟩

/-- As $M \to \infty$ with $U$, $L > 0$, and $\gamma \neq 0$ fixed, the small-$\gamma$ ZF
leading term satisfies
`zfSmallGammaTerm M U L gamma ~ ((M - U + 1) ^ (L - 1) / Γ(L)) * gamma ^ (M - U + 1)`. -/
theorem isEquivalent_zfSmallGammaTerm_atTop (U : ℕ) {L : ℕ} (hL : 0 < L) {gamma : ℝ}
    (hgamma : gamma ≠ 0) :
    (fun M : ℕ ↦ zfSmallGammaTerm M U L gamma) ~[atTop]
      fun M : ℕ ↦
        (((M - U + 1 : ℕ) : ℝ) ^ ((L : ℝ) - 1) / Real.Gamma (L : ℝ)) *
          gamma ^ (M - U + 1) :=
  (isEquivalent_mrtSmallGammaTerm_atTop hL hgamma).comp_tendsto (tendsto_sub_add_one_atTop U)

private lemma mrtSirCdf_eq_shifted_sum {M L : ℕ} (hM : 1 ≤ M) (hL : 1 ≤ L)
    {gamma : ℝ} (hgamma : 0 ≤ gamma) :
    mrtSirCdf M L gamma =
      (gamma ^ M / (1 + gamma) ^ (M + L - 1)) *
        ∑ k ∈ Finset.range L, ((M + L - 1).choose (L - 1 - k) : ℝ) * gamma ^ k := by
  have hden_pos : 0 < 1 + gamma := by linarith
  have hy : gamma / (1 + gamma) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hgamma hden_pos.le, (div_le_one hden_pos).mpr (by linarith)⟩
  rw [mrtSirCdf_def, singlePortOutage_def, regularizedIncompleteBeta_nat_eq_sum_Icc hM hL hy]
  have hIcc : Finset.Icc M (M + L - 1) = Finset.Ico M (M + L) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  have hsub_ML : M + L - M = L := by omega
  rw [hIcc, Finset.sum_Ico_eq_sum_range, hsub_ML, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_lt : k < L := Finset.mem_range.mp hk
  have hle : M + k ≤ M + L - 1 := by omega
  have hsub : M + L - 1 - (M + k) = L - 1 - k := by omega
  have hchoose : (M + L - 1).choose (M + k) = (M + L - 1).choose (L - 1 - k) := by
    rw [← Nat.choose_symm hle, hsub]
  have h1y : 1 - gamma / (1 + gamma) = 1 / (1 + gamma) := by
    field_simp [hden_pos.ne']
    ring
  have hpow_eq : (1 + gamma) ^ (M + L - 1) =
      (1 + gamma) ^ (M + k) * (1 + gamma) ^ (L - 1 - k) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hchoose, hsub, h1y, div_pow, div_pow, one_pow, pow_add gamma M k, hpow_eq]
  have hd1 : (1 + gamma) ^ (M + k) ≠ 0 := pow_ne_zero _ hden_pos.ne'
  have hd2 : (1 + gamma) ^ (L - 1 - k) ≠ 0 := pow_ne_zero _ hden_pos.ne'
  field_simp [hd1, hd2]

private lemma tendsto_choose_add_div_pow (r m : ℕ) :
    Tendsto (fun M : ℕ ↦ ((M + r).choose m : ℝ) / (M : ℝ) ^ m)
      atTop (𝓝 (1 / (m.factorial : ℝ))) := by
  have heq : (fun M : ℕ ↦ ((M + r).choose m : ℝ) / (M : ℝ) ^ m) =ᶠ[atTop]
      fun M : ℕ ↦ (1 / (m.factorial : ℝ)) *
        ∏ i ∈ Finset.range m, (1 + ((r : ℝ) - (i : ℝ)) / (M : ℝ)) := by
    filter_upwards [eventually_ge_atTop (max m 1)] with M hM
    have hM1 : 1 ≤ M := (le_max_right m 1).trans hM
    have hmM : m ≤ M := (le_max_left m 1).trans hM
    have hM_ne : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
    have hfac_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hdesc : (m.factorial : ℝ) * ((M + r).choose m : ℝ) =
        ∏ i ∈ Finset.range m, ((M : ℝ) + (r : ℝ) - (i : ℝ)) := by
      have hn := Nat.descFactorial_eq_factorial_mul_choose (M + r) m
      have hp := Nat.descFactorial_eq_prod_range (M + r) m
      have hcast : (((M + r).descFactorial m : ℕ) : ℝ) =
          ∏ i ∈ Finset.range m, ((M : ℝ) + (r : ℝ) - (i : ℝ)) := by
        rw [hp, Nat.cast_prod]
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hi_lt : i < m := Finset.mem_range.mp hi
        rw [Nat.cast_sub (by omega : i ≤ M + r), Nat.cast_add]
      rw [← hcast, hn, Nat.cast_mul]
    have hprod_div : (∏ i ∈ Finset.range m, ((M : ℝ) + (r : ℝ) - (i : ℝ))) / (M : ℝ) ^ m =
        ∏ i ∈ Finset.range m, (1 + ((r : ℝ) - (i : ℝ)) / (M : ℝ)) := by
      have hpow_prod : (M : ℝ) ^ m = ∏ _i ∈ Finset.range m, (M : ℝ) := by simp
      rw [hpow_prod, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      field_simp [hM_ne]
      ring
    rw [← hprod_div]
    field_simp [hfac_ne]
    linarith [hdesc]
  refine Filter.Tendsto.congr' heq.symm ?_
  have hprod : ∀ n : ℕ, Tendsto (fun M : ℕ ↦
      ∏ i ∈ Finset.range n, (1 + ((r : ℝ) - (i : ℝ)) / (M : ℝ))) atTop (𝓝 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      simp_rw [Finset.prod_range_succ]
      have hstep : Tendsto (fun M : ℕ ↦ 1 + ((r : ℝ) - (n : ℝ)) / (M : ℝ)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
          (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      simpa using ih.mul hstep
  simpa using tendsto_const_nhds.mul (hprod m)

private lemma isEquivalent_mrtSirCdf_seq_atTop {L : ℕ} (hL : 1 ≤ L) {g : ℕ → ℝ}
    (hg_pos : ∀ M, 0 < g M)
    (hg_div : Tendsto (fun M : ℕ ↦ g M / (M : ℝ)) atTop (𝓝 0)) :
    (fun M : ℕ ↦ mrtSirCdf M L (g M)) ~[atTop]
      fun M : ℕ ↦ ((M : ℝ) ^ ((L : ℝ) - 1) / Real.Gamma (L : ℝ)) *
        ((g M) ^ M / (1 + g M) ^ (M + L - 1)) := by
  let r : ℕ := L - 1
  have hrL : r + 1 = L := by omega
  have hGammaL : Real.Gamma (L : ℝ) = (r.factorial : ℝ) := by
    have hcast : (L : ℝ) = (r : ℝ) + 1 := by exact_mod_cast hrL.symm
    rw [hcast, Real.Gamma_nat_eq_factorial]
  have hexpL : (L : ℝ) - 1 = (r : ℝ) := by
    have hcast : (L : ℝ) = (r : ℝ) + 1 := by exact_mod_cast hrL.symm
    linarith
  have hne : ∀ᶠ M : ℕ in atTop,
      ((M : ℝ) ^ ((L : ℝ) - 1) / Real.Gamma (L : ℝ)) *
        ((g M) ^ M / (1 + g M) ^ (M + L - 1)) ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with M hM
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    have hgM : 0 < g M := hg_pos M
    exact mul_ne_zero
      (div_ne_zero (Real.rpow_pos_of_pos hM_pos _).ne'
        (Real.Gamma_pos_of_pos (by exact_mod_cast hL : (0 : ℝ) < (L : ℝ))).ne')
      (div_ne_zero (pow_pos hgM M).ne' (pow_pos (by linarith) _).ne')
  rw [Asymptotics.isEquivalent_iff_tendsto_one hne]
  have hratio : (fun M : ℕ ↦ mrtSirCdf M L (g M) /
        (((M : ℝ) ^ ((L : ℝ) - 1) / Real.Gamma (L : ℝ)) *
          ((g M) ^ M / (1 + g M) ^ (M + L - 1)))) =ᶠ[atTop]
      fun M : ℕ ↦ (r.factorial : ℝ) * (((M + r).choose r : ℝ) / (M : ℝ) ^ r) +
        ∑ j ∈ Finset.range r,
          (r.factorial : ℝ) * (((M + r).choose (r - (j + 1)) : ℝ) / (M : ℝ) ^ (r - (j + 1))) *
            (g M / (M : ℝ)) ^ (j + 1) := by
    filter_upwards [eventually_ge_atTop 1] with M hM
    have hgM : 0 < g M := hg_pos M
    have hML : M + L - 1 = M + r := by omega
    have hpow_ne : (g M) ^ M / (1 + g M) ^ (M + r) ≠ 0 :=
      div_ne_zero (pow_pos hgM M).ne' (pow_pos (by linarith) _).ne'
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    have hMr_ne : (M : ℝ) ^ r ≠ 0 := pow_ne_zero r hM_pos.ne'
    have hfac_ne : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    rw [mrtSirCdf_eq_shifted_sum hM hL hgM.le, hexpL, Real.rpow_natCast, hGammaL, hML, ← hrL,
      Finset.sum_range_succ']
    have h0 : r + 1 - 1 - 0 = r := by omega
    rw [h0, pow_zero, mul_one]
    have hsum_eq : (∑ j ∈ Finset.range r,
          ((M + r).choose (r + 1 - 1 - (j + 1)) : ℝ) * (g M) ^ (j + 1)) /
            ((M : ℝ) ^ r / (r.factorial : ℝ)) =
        ∑ j ∈ Finset.range r,
          (r.factorial : ℝ) * (((M + r).choose (r - (j + 1)) : ℝ) / (M : ℝ) ^ (r - (j + 1))) *
            (g M / (M : ℝ)) ^ (j + 1) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < r := Finset.mem_range.mp hj
      have hrj : r + 1 - 1 - (j + 1) = r - (j + 1) := by omega
      have hpow_split : (M : ℝ) ^ r = (M : ℝ) ^ (r - (j + 1)) * (M : ℝ) ^ (j + 1) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hrj, div_pow, div_div_eq_mul_div, hpow_split]
      have h1 : (M : ℝ) ^ (r - (j + 1)) ≠ 0 := pow_ne_zero _ hM_pos.ne'
      have h2 : (M : ℝ) ^ (j + 1) ≠ 0 := pow_ne_zero _ hM_pos.ne'
      field_simp [h1, h2]
    rw [← hsum_eq]
    field_simp [hpow_ne, hfac_ne, hMr_ne]
    ring
  refine Filter.Tendsto.congr' hratio.symm ?_
  have hlead : Tendsto (fun M : ℕ ↦ (r.factorial : ℝ) * (((M + r).choose r : ℝ) / (M : ℝ) ^ r))
      atTop (𝓝 1) := by
    have hfac_ne : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    have h := (tendsto_const_nhds (x := (r.factorial : ℝ))).mul (tendsto_choose_add_div_pow r r)
    simpa [mul_inv_cancel₀ hfac_ne] using h
  have hrest : ∀ n : ℕ, Tendsto (fun M : ℕ ↦ ∑ j ∈ Finset.range n,
      (r.factorial : ℝ) * (((M + r).choose (r - (j + 1)) : ℝ) / (M : ℝ) ^ (r - (j + 1))) *
        (g M / (M : ℝ)) ^ (j + 1)) atTop (𝓝 0) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      simp_rw [Finset.sum_range_succ]
      have h1 := (tendsto_const_nhds (x := (r.factorial : ℝ))).mul
        (tendsto_choose_add_div_pow r (r - (n + 1)))
      have h2 : Tendsto (fun M : ℕ ↦ (g M / (M : ℝ)) ^ (n + 1)) atTop (𝓝 0) := by
        simpa [zero_pow (Nat.succ_ne_zero n)] using hg_div.pow (n + 1)
      have hterm : Tendsto (fun M : ℕ ↦
          (r.factorial : ℝ) * (((M + r).choose (r - (n + 1)) : ℝ) / (M : ℝ) ^ (r - (n + 1))) *
            (g M / (M : ℝ)) ^ (n + 1)) atTop (𝓝 0) := by
        simpa using h1.mul h2
      simpa using ih.add hterm
  simpa using hlead.add (hrest r)

/-- Exact fixed-threshold large-$M$ asymptotic equivalence of the per-port MRT SIR CDF:
for $L \ge 1$ and $\gamma > 0$,
$F_X^{\mathrm{MRT}}(\gamma) \sim
\frac{M^{L - 1}}{\Gamma(L)} \frac{\gamma^M}{(1 + \gamma)^{M + L - 1}}$ as $M \to \infty$. -/
theorem isEquivalent_mrtSirCdf_atTop {L : ℕ} (hL : 1 ≤ L) {gamma : ℝ} (hgamma : 0 < gamma) :
    (fun M : ℕ ↦ mrtSirCdf M L gamma) ~[atTop]
      fun M : ℕ ↦
        ((M : ℝ) ^ ((L : ℝ) - 1) / Real.Gamma (L : ℝ)) *
          (gamma ^ M / (1 + gamma) ^ (M + L - 1)) :=
  isEquivalent_mrtSirCdf_seq_atTop hL (fun _ ↦ hgamma)
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)

/-- Exact fixed-threshold large-$M$ asymptotic equivalence of the per-port ZF SIR CDF:
for $U \ge 1$, $L \ge 1$, and $\gamma > 0$,
$F_X^{\mathrm{ZF}}(\gamma) \sim
\frac{(M - U + 1)^{L - 1}}{\Gamma(L)}
\frac{\gamma^{M - U + 1}}{(1 + \gamma)^{M - U + L}}$ as $M \to \infty$. -/
theorem isEquivalent_zfSirCdf_atTop {U L : ℕ} (hU : 1 ≤ U) (hL : 1 ≤ L) {gamma : ℝ}
    (hgamma : 0 < gamma) :
    (fun M : ℕ ↦ zfSirCdf M U L gamma) ~[atTop]
      fun M : ℕ ↦
        (((M - U + 1 : ℕ) : ℝ) ^ ((L : ℝ) - 1) / Real.Gamma (L : ℝ)) *
          (gamma ^ (M - U + 1) / (1 + gamma) ^ (M - U + L)) := by
  have hne : ∀ᶠ M : ℕ in atTop,
      (((M - U + 1 : ℕ) : ℝ) ^ ((L : ℝ) - 1) / Real.Gamma (L : ℝ)) *
        (gamma ^ (M - U + 1) / (1 + gamma) ^ (M - U + L)) ≠ 0 := by
    filter_upwards [eventually_ge_atTop U] with M hM
    have hMeff : (0 : ℝ) < ((M - U + 1 : ℕ) : ℝ) := by
      exact_mod_cast effectiveDim_pos .zf hU hM
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
    exact mul_ne_zero
      (div_ne_zero (Real.rpow_pos_of_pos hMeff _).ne' (Real.Gamma_pos_of_pos hL_pos).ne')
      (div_ne_zero (pow_pos hgamma _).ne' (pow_pos (by linarith) _).ne')
  have hcomp := (isEquivalent_mrtSirCdf_atTop hL hgamma).comp_tendsto
    (tendsto_sub_add_one_atTop U)
  have heq : (fun M : ℕ ↦ zfSirCdf M U L gamma) ~[atTop]
      fun M : ℕ ↦
        (((M - U + 1 : ℕ) : ℝ) ^ ((L : ℝ) - 1) / Real.Gamma (L : ℝ)) *
          (gamma ^ (M - U + 1) / (1 + gamma) ^ (M - U + 1 + L - 1)) := by
    refine (Filter.EventuallyEq.of_eq ?_).trans_isEquivalent hcomp
    ext M
    rw [Function.comp_apply, zfSirCdf_def, mrtSirCdf_def]
  rw [Asymptotics.isEquivalent_iff_tendsto_one hne]
  have hne' : ∀ᶠ M : ℕ in atTop,
      (((M - U + 1 : ℕ) : ℝ) ^ ((L : ℝ) - 1) / Real.Gamma (L : ℝ)) *
        (gamma ^ (M - U + 1) / (1 + gamma) ^ (M - U + 1 + L - 1)) ≠ 0 := by
    refine hne.mono fun M hneM ↦ ?_
    have hexp : M - U + 1 + L - 1 = M - U + L := by omega
    rwa [hexp]
  refine ((Asymptotics.isEquivalent_iff_tendsto_one hne').mp heq).congr' ?_
  filter_upwards [eventually_ge_atTop U] with M _
  have hexp : M - U + 1 + L - 1 = M - U + L := by omega
  simp only [Pi.div_apply, hexp]

/-- Joint large-$M$ and small-threshold asymptotic equivalence of the per-port MRT SIR CDF:
if $L \ge 1$, $\gamma_M > 0$ for all $M$, and $M \gamma_M \to 0$ as $M \to \infty$, then
$(1 + \gamma_M)^{M + L - 1} \to 1$ and
$F_X^{\mathrm{MRT}}(\gamma_M) \sim \frac{M^{L - 1}}{\Gamma(L)} \gamma_M^M$. -/
theorem isEquivalent_mrtSirCdf_of_mul_tendsto_zero {L : ℕ} (hL : 1 ≤ L) {gamma_M : ℕ → ℝ}
    (hg_pos : ∀ M, 0 < gamma_M M)
    (hg_lim : Tendsto (fun M : ℕ ↦ (M : ℝ) * gamma_M M) atTop (𝓝 0)) :
    (fun M : ℕ ↦ mrtSirCdf M L (gamma_M M)) ~[atTop]
      fun M : ℕ ↦ ((M : ℝ) ^ ((L : ℝ) - 1) / Real.Gamma (L : ℝ)) * (gamma_M M) ^ M := by
  have hg_zero : Tendsto gamma_M atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg_lim
      (Filter.Eventually.of_forall fun M ↦ (hg_pos M).le) ?_
    filter_upwards [eventually_ge_atTop 1] with M hM
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    nlinarith [hg_pos M]
  have hg_div : Tendsto (fun M : ℕ ↦ gamma_M M / (M : ℝ)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg_zero ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with M _
      exact div_nonneg (hg_pos M).le (by positivity)
    · filter_upwards [eventually_ge_atTop 1] with M hM
      exact div_le_self (hg_pos M).le (by exact_mod_cast hM)
  have hpow_one : Tendsto (fun M : ℕ ↦ (1 + gamma_M M) ^ (M + L - 1)) atTop (𝓝 1) := by
    have hexp_lim : Tendsto (fun M : ℕ ↦
        Real.exp (((M + L - 1 : ℕ) : ℝ) * gamma_M M)) atTop (𝓝 1) := by
      have harg : Tendsto (fun M : ℕ ↦ ((M + L - 1 : ℕ) : ℝ) * gamma_M M) atTop (𝓝 0) := by
        have heq : (fun M : ℕ ↦ ((M + L - 1 : ℕ) : ℝ) * gamma_M M) =ᶠ[atTop]
            fun M : ℕ ↦ (M : ℝ) * gamma_M M + ((L - 1 : ℕ) : ℝ) * gamma_M M := by
          filter_upwards [eventually_ge_atTop 1] with M _
          have hcast : ((M + L - 1 : ℕ) : ℝ) = (M : ℝ) + ((L - 1 : ℕ) : ℝ) := by
            rw [show M + L - 1 = M + (L - 1) by omega, Nat.cast_add]
          rw [hcast, add_mul]
        refine Filter.Tendsto.congr' heq.symm ?_
        simpa using hg_lim.add (tendsto_const_nhds.mul hg_zero)
      simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp harg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_lim ?_ ?_
    · filter_upwards with M
      exact one_le_pow₀ (by linarith [hg_pos M])
    · filter_upwards with M
      have hle : 1 + gamma_M M ≤ Real.exp (gamma_M M) := by
        linarith [Real.add_one_le_exp (gamma_M M)]
      exact (pow_le_pow_left₀ (by linarith [hg_pos M]) hle (M + L - 1)).trans_eq
        (Real.exp_nat_mul (gamma_M M) (M + L - 1)).symm
  have hbase := isEquivalent_mrtSirCdf_seq_atTop hL hg_pos hg_div
  have hone : (fun _ : ℕ ↦ (1 : ℝ)) ~[atTop] (fun M : ℕ ↦ (1 + gamma_M M) ^ (M + L - 1)) :=
    ((Asymptotics.isEquivalent_const_iff_tendsto one_ne_zero).mpr hpow_one).symm
  refine (Filter.EventuallyEq.of_eq ?_).trans_isEquivalent
    ((hbase.mul hone).trans_eventuallyEq ?_)
  · ext M
    simp
  · filter_upwards with M
    have hpos : (1 + gamma_M M) ^ (M + L - 1) ≠ 0 := pow_ne_zero _ (by linarith [hg_pos M])
    change ((M : ℝ) ^ ((L : ℝ) - 1) / Real.Gamma (L : ℝ)) *
        (gamma_M M ^ M / (1 + gamma_M M) ^ (M + L - 1)) *
        (1 + gamma_M M) ^ (M + L - 1) =
      ((M : ℝ) ^ ((L : ℝ) - 1) / Real.Gamma (L : ℝ)) * gamma_M M ^ M
    field_simp [hpos]

/-- Joint large-$M$ and small-threshold asymptotic equivalence of the per-port ZF SIR CDF:
if $U, L \ge 1$, $\gamma_M > 0$ for all $M$, and $M \gamma_M \to 0$ as $M \to \infty$, then
$F_X^{\mathrm{ZF}}(\gamma_M) \sim
\frac{(M - U + 1)^{L - 1}}{\Gamma(L)} \gamma_M^{M - U + 1}$. -/
theorem isEquivalent_zfSirCdf_of_mul_tendsto_zero {U L : ℕ} (hU : 1 ≤ U) (hL : 1 ≤ L)
    {gamma_M : ℕ → ℝ} (hg_pos : ∀ M, 0 < gamma_M M)
    (hg_lim : Tendsto (fun M : ℕ ↦ (M : ℝ) * gamma_M M) atTop (𝓝 0)) :
    (fun M : ℕ ↦ zfSirCdf M U L (gamma_M M)) ~[atTop]
      fun M : ℕ ↦
        (((M - U + 1 : ℕ) : ℝ) ^ ((L : ℝ) - 1) / Real.Gamma (L : ℝ)) *
          (gamma_M M) ^ (M - U + 1) := by
  have hg_shift : Tendsto (fun K : ℕ ↦ (K : ℝ) * gamma_M (K + U - 1)) atTop (𝓝 0) := by
    have hK_shift : Tendsto (fun K : ℕ ↦ K + U - 1) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun K hK ↦ by omega⟩
    have hlim' := hg_lim.comp hK_shift
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim'
      (Filter.Eventually.of_forall fun K ↦ mul_nonneg (Nat.cast_nonneg _) (hg_pos _).le) ?_
    filter_upwards [eventually_ge_atTop 1] with K _
    have hK_le : (K : ℝ) ≤ ((K + U - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : K ≤ K + U - 1)
    exact mul_le_mul_of_nonneg_right hK_le (hg_pos _).le
  have hbase := (isEquivalent_mrtSirCdf_of_mul_tendsto_zero hL
    (fun K ↦ hg_pos (K + U - 1)) hg_shift).comp_tendsto (tendsto_sub_add_one_atTop U)
  refine (Filter.EventuallyEq.trans_isEquivalent ?_ hbase).trans_eventuallyEq ?_
  · filter_upwards [eventually_ge_atTop U] with M hM
    have hM_eq : M - U + 1 + U - 1 = M := by omega
    simp [zfSirCdf_def, mrtSirCdf_def, hM_eq]
  · filter_upwards [eventually_ge_atTop U] with M hM
    have hM_eq : M - U + 1 + U - 1 = M := by omega
    simp [hM_eq]

/-- For any $L \ge 1$ and any fixed $\gamma > 0$ (including all $\gamma \in (0, 1)$), the ratio
of `mrtSirCdf M L gamma` to the un-repaired formula $(M^{L - 1} / \Gamma(L)) \gamma^M$ converges
to $0$ as $M \to \infty$ due to the omitted $(1 + \gamma)^{-(M + L - 1)}$ factor. -/
theorem tendsto_mrtSirCdf_div_unrepaired_zero {L : ℕ} (hL : 1 ≤ L) {gamma : ℝ}
    (hgamma : 0 < gamma) :
    Tendsto
      (fun M : ℕ ↦
        mrtSirCdf M L gamma /
          (((M : ℝ) ^ ((L : ℝ) - 1) / Real.Gamma (L : ℝ)) * gamma ^ M))
      atTop (𝓝 0) := by
  have heq := isEquivalent_mrtSirCdf_atTop hL hgamma
  have hne : ∀ᶠ M : ℕ in atTop,
      ((M : ℝ) ^ ((L : ℝ) - 1) / Real.Gamma (L : ℝ)) *
        (gamma ^ M / (1 + gamma) ^ (M + L - 1)) ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with M hM
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    exact mul_ne_zero
      (div_ne_zero (Real.rpow_pos_of_pos hM_pos _).ne'
        (Real.Gamma_pos_of_pos (by exact_mod_cast hL : (0 : ℝ) < (L : ℝ))).ne')
      (div_ne_zero (pow_pos hgamma M).ne' (pow_pos (by linarith) _).ne')
  have h1 := (Asymptotics.isEquivalent_iff_tendsto_one hne).mp heq
  have hdecay : Tendsto (fun M : ℕ ↦ ((1 + gamma)⁻¹) ^ (M + L - 1)) atTop (𝓝 0) := by
    have hinv0 : 0 ≤ (1 + gamma)⁻¹ := inv_nonneg.mpr (by linarith)
    have hinv1 : (1 + gamma)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    have hshift : Tendsto (fun M : ℕ ↦ M + L - 1) atTop atTop := by
      rw [tendsto_atTop_atTop]
      exact fun b ↦ ⟨b, fun M hM ↦ by omega⟩
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one hinv0 hinv1).comp hshift
  have hrew : (fun M : ℕ ↦ mrtSirCdf M L gamma /
        (((M : ℝ) ^ ((L : ℝ) - 1) / Real.Gamma (L : ℝ)) * gamma ^ M)) =ᶠ[atTop]
      fun M : ℕ ↦ (mrtSirCdf M L gamma /
        (((M : ℝ) ^ ((L : ℝ) - 1) / Real.Gamma (L : ℝ)) *
          (gamma ^ M / (1 + gamma) ^ (M + L - 1)))) *
        ((1 + gamma)⁻¹) ^ (M + L - 1) := by
    filter_upwards [eventually_ge_atTop 1] with M hM
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    have hc : (M : ℝ) ^ ((L : ℝ) - 1) / Real.Gamma (L : ℝ) ≠ 0 :=
      div_ne_zero (Real.rpow_pos_of_pos hM_pos _).ne'
        (Real.Gamma_pos_of_pos (by exact_mod_cast hL : (0 : ℝ) < (L : ℝ))).ne'
    have hg : gamma ^ M ≠ 0 := (pow_pos hgamma M).ne'
    have hd : (1 + gamma) ^ (M + L - 1) ≠ 0 := (pow_pos (by linarith) _).ne'
    rw [inv_pow]
    field_simp [hc, hg, hd]
  refine Filter.Tendsto.congr' hrew.symm ?_
  simpa using h1.mul hdecay

/-- Disproof of the un-repaired fixed-$\gamma$ large-$M$ MRT CDF asymptotic claim:
for every $L \ge 1$ and fixed $\gamma > 0$, `mrtSirCdf M L gamma` is not asymptotically
equivalent to $(M^{L - 1} / \Gamma(L)) \gamma^M$ as $M \to \infty$. -/
theorem not_isEquivalent_mrtSirCdf_unrepaired {L : ℕ} (hL : 1 ≤ L) {gamma : ℝ}
    (hgamma : 0 < gamma) :
    ¬ ((fun M : ℕ ↦ mrtSirCdf M L gamma) ~[atTop]
        fun M : ℕ ↦ ((M : ℝ) ^ ((L : ℝ) - 1) / Real.Gamma (L : ℝ)) * gamma ^ M) := by
  intro hEq
  have hne : ∀ᶠ M : ℕ in atTop,
      ((M : ℝ) ^ ((L : ℝ) - 1) / Real.Gamma (L : ℝ)) * gamma ^ M ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with M hM
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    exact mul_ne_zero
      (div_ne_zero (Real.rpow_pos_of_pos hM_pos _).ne'
        (Real.Gamma_pos_of_pos (by exact_mod_cast hL : (0 : ℝ) < (L : ℝ))).ne')
      (pow_pos hgamma M).ne'
  have h1 := (Asymptotics.isEquivalent_iff_tendsto_one hne).mp hEq
  have h0 := tendsto_mrtSirCdf_div_unrepaired_zero hL hgamma
  exact one_ne_zero (tendsto_nhds_unique h1 h0)

/-- Disproof of the un-repaired fixed-$\gamma$ large-$M$ ZF CDF asymptotic claim:
for every $U \ge 1$, $L \ge 1$, and fixed $\gamma > 0$, `zfSirCdf M U L gamma` is not
asymptotically equivalent to $((M - U + 1)^{L - 1} / \Gamma(L)) \gamma^{M - U + 1}$ as
$M \to \infty$. -/
theorem not_isEquivalent_zfSirCdf_unrepaired {U L : ℕ} (hU : 1 ≤ U) (hL : 1 ≤ L) {gamma : ℝ}
    (hgamma : 0 < gamma) :
    ¬ ((fun M : ℕ ↦ zfSirCdf M U L gamma) ~[atTop]
        fun M : ℕ ↦
          (((M - U + 1 : ℕ) : ℝ) ^ ((L : ℝ) - 1) / Real.Gamma (L : ℝ)) *
            gamma ^ (M - U + 1)) := by
  intro hEq
  have hshift : Tendsto (fun M : ℕ ↦ M + U - 1) atTop atTop := by
    rw [tendsto_atTop_atTop]
    exact fun b ↦ ⟨b + 1, fun M hM ↦ by omega⟩
  have hcomp := hEq.comp_tendsto hshift
  have hlhs : (fun M : ℕ ↦ mrtSirCdf M L gamma) =ᶠ[atTop]
      fun M : ℕ ↦ zfSirCdf (M + U - 1) U L gamma := by
    filter_upwards [eventually_ge_atTop 1] with M hM
    have hcancel : M + U - 1 - U + 1 = M := by omega
    rw [zfSirCdf_def, hcancel, ← mrtSirCdf_def]
  have hrhs : (fun M : ℕ ↦
        (((M + U - 1 - U + 1 : ℕ) : ℝ) ^ ((L : ℝ) - 1) / Real.Gamma (L : ℝ)) *
          gamma ^ (M + U - 1 - U + 1)) =ᶠ[atTop]
      fun M : ℕ ↦ ((M : ℝ) ^ ((L : ℝ) - 1) / Real.Gamma (L : ℝ)) * gamma ^ M := by
    filter_upwards [eventually_ge_atTop 1] with M hM
    have hcancel : M + U - 1 - U + 1 = M := by omega
    rw [hcancel]
  exact not_isEquivalent_mrtSirCdf_unrepaired hL hgamma
    (hlhs.trans_isEquivalent (hcomp.trans_eventuallyEq hrhs))

/-- Explicit multiuser counterexample at $U = 4$, $L = 3$, and $\gamma = 1/2 \in (0, 1)$:
both un-repaired fixed-$\gamma$ large-$M$ asymptotic claims fail, whereas the repaired
formulas with $(1 + \gamma)^{-(M + L - 1)}$ and $(1 + \gamma)^{-(M - U + L)}$ hold. -/
theorem counterexample_largeM_fixed_gamma_U4_L3 :
    (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 ∧
      ¬ ((fun M : ℕ ↦ mrtSirCdf M 3 (1 / 2)) ~[atTop]
          fun M : ℕ ↦ ((M : ℝ) ^ ((3 : ℝ) - 1) / Real.Gamma (3 : ℝ)) * (1 / 2 : ℝ) ^ M) ∧
      ¬ ((fun M : ℕ ↦ zfSirCdf M 4 3 (1 / 2)) ~[atTop]
          fun M : ℕ ↦
            (((M - 4 + 1 : ℕ) : ℝ) ^ ((3 : ℝ) - 1) / Real.Gamma (3 : ℝ)) *
              (1 / 2 : ℝ) ^ (M - 4 + 1)) ∧
      ((fun M : ℕ ↦ mrtSirCdf M 3 (1 / 2)) ~[atTop]
        fun M : ℕ ↦
          ((M : ℝ) ^ ((3 : ℝ) - 1) / Real.Gamma (3 : ℝ)) *
            ((1 / 2 : ℝ) ^ M / (1 + (1 / 2 : ℝ)) ^ (M + 2))) ∧
      ((fun M : ℕ ↦ zfSirCdf M 4 3 (1 / 2)) ~[atTop]
        fun M : ℕ ↦
          (((M - 4 + 1 : ℕ) : ℝ) ^ ((3 : ℝ) - 1) / Real.Gamma (3 : ℝ)) *
            ((1 / 2 : ℝ) ^ (M - 4 + 1) / (1 + (1 / 2 : ℝ)) ^ (M - 4 + 3))) := by
  have hg : (0 : ℝ) < 1 / 2 := by norm_num
  have hn1 := not_isEquivalent_mrtSirCdf_unrepaired (L := 3) (by decide) hg
  have hn2 := not_isEquivalent_zfSirCdf_unrepaired (U := 4) (L := 3) (by decide) (by decide) hg
  have hmrt := isEquivalent_mrtSirCdf_atTop (L := 3) (by decide) hg
  have hzf := isEquivalent_zfSirCdf_atTop (U := 4) (L := 3) (by decide) (by decide) hg
  refine ⟨⟨hg, by norm_num⟩, ?_, ?_, ?_, ?_⟩
  · simpa using hn1
  · simpa using hn2
  · refine hmrt.trans_eventuallyEq ?_
    filter_upwards with M
    have hadd : M + 3 - 1 = M + 2 := rfl
    rw [hadd]
    norm_num
  · refine hzf.trans_eventuallyEq ?_
    filter_upwards with M
    norm_num

/-! ### 4. Effective Diversity Orders Under MRT, ZF, and Independent FAMA Selection -/

/-- Logarithmic slope extraction at $0^+$: if $f(x) \sim C x^d$ as $x \to 0^+$ with $C > 0$,
then $\log(f(x)) / \log x \to d$ as $x \to 0^+$. -/
theorem tendsto_log_div_log_of_isEquivalent_rpow {f : ℝ → ℝ} {C d : ℝ} (hC : 0 < C)
    (hf : f ~[𝓝[>] 0] fun x : ℝ ↦ C * x ^ d) :
    Tendsto (fun x : ℝ ↦ Real.log (f x) / Real.log x) (𝓝[>] 0) (𝓝 d) := by
  have hpos_rhs : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < C * x ^ d := by
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    exact mul_pos hC (Real.rpow_pos_of_pos hx d)
  have hpos_f : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < f x := hf.eventually_pos hpos_rhs
  have hne_rhs : ∀ᶠ x : ℝ in 𝓝[>] 0, C * x ^ d ≠ 0 := hpos_rhs.mono fun _ h ↦ h.ne'
  have hratio_one : Tendsto (fun x : ℝ ↦ f x / (C * x ^ d)) (𝓝[>] 0) (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one hne_rhs).mp hf
  have hrew : (fun x : ℝ ↦ Real.log (f x) / Real.log x) =ᶠ[𝓝[>] 0]
      fun x : ℝ ↦ (Real.log (f x / (C * x ^ d)) + Real.log C) * (Real.log x)⁻¹ + d := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hpos_f] with x hx hfx
    have hCx : 0 < C * x ^ d := mul_pos hC (Real.rpow_pos_of_pos hx.1 d)
    have hlog_ne : Real.log x ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hx.1 hx.2.ne
    have hfeq : f x = (f x / (C * x ^ d)) * (C * x ^ d) := (div_mul_cancel₀ (f x) hCx.ne').symm
    rw [hfeq, Real.log_mul (div_pos hfx hCx).ne' hCx.ne',
      Real.log_mul hC.ne' (Real.rpow_pos_of_pos hx.1 d).ne', Real.log_rpow hx.1]
    field_simp [hlog_ne]
    ring
  refine Filter.Tendsto.congr' hrew.symm ?_
  have hlog_ratio : Tendsto (fun x : ℝ ↦ Real.log (f x / (C * x ^ d))) (𝓝[>] 0) (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp hratio_one
  have hlog_inv : Tendsto (fun x : ℝ ↦ (Real.log x)⁻¹) (𝓝[>] 0) (𝓝 0) :=
    tendsto_inv_atBot_zero.comp Real.tendsto_log_nhdsGT_zero
  simpa using ((hlog_ratio.add tendsto_const_nhds).mul hlog_inv).add tendsto_const_nhds

/-- Single-port MRT diversity order: for $M, L \ge 1$,
$\lim_{\gamma \to 0^+} \frac{\log F_X^{\mathrm{MRT}}(\gamma)}{\log \gamma} = M$. -/
theorem tendsto_diversitySlope_mrtSirCdf {M L : ℕ} (hM : 1 ≤ M) (hL : 1 ≤ L) :
    Tendsto (fun gamma : ℝ ↦ Real.log (mrtSirCdf M L gamma) / Real.log gamma)
      (𝓝[>] 0) (𝓝 (M : ℝ)) := by
  have hC : 0 < Real.Gamma ((L : ℝ) + (M : ℝ)) /
      (Real.Gamma (L : ℝ) * Real.Gamma ((M : ℝ) + 1)) := by
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
    exact div_pos (Real.Gamma_pos_of_pos (add_pos hL_pos hM_pos))
      (mul_pos (Real.Gamma_pos_of_pos hL_pos) (Real.Gamma_pos_of_pos (by linarith)))
  refine tendsto_log_div_log_of_isEquivalent_rpow hC ?_
  refine (isEquivalent_mrtSirCdf_nhdsGT_zero hM hL).trans_eventuallyEq ?_
  filter_upwards with gamma
  rw [Real.rpow_natCast, mul_comm]

/-- Single-port ZF diversity order: for $1 \le U \le M$ and $L \ge 1$,
$\lim_{\gamma \to 0^+} \frac{\log F_X^{\mathrm{ZF}}(\gamma)}{\log \gamma} = M - U + 1$. -/
theorem tendsto_diversitySlope_zfSirCdf {M U L : ℕ}
    (hU : 1 ≤ U) (hUM : U ≤ M) (hL : 1 ≤ L) :
    Tendsto (fun gamma : ℝ ↦ Real.log (zfSirCdf M U L gamma) / Real.log gamma)
      (𝓝[>] 0) (𝓝 ((M - U + 1 : ℕ) : ℝ)) := by
  have hMeff : 1 ≤ M - U + 1 := effectiveDim_pos .zf hU hUM
  simpa only [zfSirCdf_def, ← mrtSirCdf_def] using tendsto_diversitySlope_mrtSirCdf hMeff hL

/-- Small-threshold asymptotic equivalence of the $N$-port FAMA outage probability under MRT
precoding with independent Beta-prime per-port SIRs:
$P_{\mathrm{out}}^{\mathrm{MRT,ind}}(\gamma) \sim
\left(\frac{\Gamma(L + M)}{\Gamma(L)\,\Gamma(M + 1)}\right)^N \gamma^{M N}$ as
$\gamma \to 0^+$. -/
theorem isEquivalent_famaOutageProb_mrt_indep_nhdsGT_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M L N : ℕ} [NeZero N] (hM : 1 ≤ M) (hL : 1 ≤ L)
    {X : Fin N → Ω → ℝ} (hIndep : iIndepFun X P)
    (hX : ∀ k : Fin N,
      HasLaw (X k) (TauCeti.Probability.betaPrimeMeasure (M : ℝ) (L : ℝ)) P) :
    famaOutageProb P X ~[𝓝[>] 0]
      fun gamma : ℝ ↦
        (Real.Gamma ((L : ℝ) + (M : ℝ)) /
          (Real.Gamma (L : ℝ) * Real.Gamma ((M : ℝ) + 1))) ^ N * gamma ^ (M * N) := by
  have ha : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hb : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have heq : famaOutageProb P X =ᶠ[𝓝[>] 0] fun gamma : ℝ ↦ mrtSirCdf M L gamma ^ N := by
    filter_upwards [self_mem_nhdsWithin] with gamma (hgamma : 0 < gamma)
    exact famaOutageProb_eq_pow_singlePortOutage_of_iIndepFun P ha hb hgamma hIndep hX
  refine heq.trans_isEquivalent
    (((isEquivalent_mrtSirCdf_nhdsGT_zero hM hL).pow N).trans_eventuallyEq ?_)
  filter_upwards with gamma
  change (gamma ^ M * _) ^ N = _
  rw [mul_pow, ← pow_mul, mul_comm]

/-- Effective FAMA diversity order $M N$ under MRT precoding in the independent-port regime:
$\lim_{\gamma \to 0^+} \frac{\log P_{\mathrm{out}}(\gamma)}{\log \gamma} = M N$. -/
theorem tendsto_diversitySlope_famaOutageProb_mrt_indep {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M L N : ℕ} [NeZero N] (hM : 1 ≤ M) (hL : 1 ≤ L)
    {X : Fin N → Ω → ℝ} (hIndep : iIndepFun X P)
    (hX : ∀ k : Fin N,
      HasLaw (X k) (TauCeti.Probability.betaPrimeMeasure (M : ℝ) (L : ℝ)) P) :
    Tendsto (fun gamma : ℝ ↦ Real.log (famaOutageProb P X gamma) / Real.log gamma)
      (𝓝[>] 0) (𝓝 ((M * N : ℕ) : ℝ)) := by
  have hC : 0 < (Real.Gamma ((L : ℝ) + (M : ℝ)) /
      (Real.Gamma (L : ℝ) * Real.Gamma ((M : ℝ) + 1))) ^ N := by
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
    exact pow_pos (div_pos (Real.Gamma_pos_of_pos (add_pos hL_pos hM_pos))
      (mul_pos (Real.Gamma_pos_of_pos hL_pos) (Real.Gamma_pos_of_pos (by linarith)))) N
  refine tendsto_log_div_log_of_isEquivalent_rpow hC ?_
  refine (isEquivalent_famaOutageProb_mrt_indep_nhdsGT_zero
    hM hL hIndep hX).trans_eventuallyEq ?_
  filter_upwards with gamma
  rw [Real.rpow_natCast]

/-- Small-threshold asymptotic equivalence of the $N$-port FAMA outage probability under ZF
precoding with independent Beta-prime per-port SIRs:
$P_{\mathrm{out}}^{\mathrm{ZF,ind}}(\gamma) \sim
\left(\frac{\Gamma(L + M - U + 1)}{\Gamma(L)\,\Gamma(M - U + 2)}\right)^N
\gamma^{(M - U + 1) N}$ as $\gamma \to 0^+$. -/
theorem isEquivalent_famaOutageProb_zf_indep_nhdsGT_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M U L N : ℕ} [NeZero N] (hU : 1 ≤ U) (hUM : U ≤ M) (hL : 1 ≤ L)
    {X : Fin N → Ω → ℝ} (hIndep : iIndepFun X P)
    (hX : ∀ k : Fin N,
      HasLaw (X k)
        (TauCeti.Probability.betaPrimeMeasure ((M - U + 1 : ℕ) : ℝ) (L : ℝ)) P) :
    famaOutageProb P X ~[𝓝[>] 0]
      fun gamma : ℝ ↦
        (Real.Gamma ((L : ℝ) + ((M - U + 1 : ℕ) : ℝ)) /
          (Real.Gamma (L : ℝ) * Real.Gamma (((M - U + 1 : ℕ) : ℝ) + 1))) ^ N *
          gamma ^ ((M - U + 1) * N) :=
  isEquivalent_famaOutageProb_mrt_indep_nhdsGT_zero (effectiveDim_pos .zf hU hUM) hL hIndep hX

/-- Effective FAMA diversity order $(M - U + 1) N$ under ZF precoding in the independent-port
regime:
$\lim_{\gamma \to 0^+} \frac{\log P_{\mathrm{out}}(\gamma)}{\log \gamma} = (M - U + 1) N$. -/
theorem tendsto_diversitySlope_famaOutageProb_zf_indep {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M U L N : ℕ} [NeZero N] (hU : 1 ≤ U) (hUM : U ≤ M) (hL : 1 ≤ L)
    {X : Fin N → Ω → ℝ} (hIndep : iIndepFun X P)
    (hX : ∀ k : Fin N,
      HasLaw (X k)
        (TauCeti.Probability.betaPrimeMeasure ((M - U + 1 : ℕ) : ℝ) (L : ℝ)) P) :
    Tendsto (fun gamma : ℝ ↦ Real.log (famaOutageProb P X gamma) / Real.log gamma)
      (𝓝[>] 0) (𝓝 (((M - U + 1) * N : ℕ) : ℝ)) :=
  tendsto_diversitySlope_famaOutageProb_mrt_indep (effectiveDim_pos .zf hU hUM) hL hIndep hX

/-- Per-port diversity-order loss of ZF relative to MRT equals $U - 1$, matching the degrees of
freedom consumed by nulling co-channel user interference. -/
theorem diversityOrder_loss_per_port {M U : ℕ} (hU : 1 ≤ U) (hUM : U ≤ M) :
    M - (M - U + 1) = U - 1 := by omega

/-- Multi-port independent-selection diversity-order loss of ZF relative to MRT across $N$
fluid-antenna ports equals $(U - 1) N$. -/
theorem diversityOrder_loss_fama {M U N : ℕ} (hU : 1 ≤ U) (hUM : U ≤ M) :
    M * N - (M - U + 1) * N = (U - 1) * N := by
  rw [← Nat.sub_mul, diversityOrder_loss_per_port hU hUM]

/-! ### 5. Large-SIR Tail Asymptotics -/

/-- Reciprocal-threshold symmetry of the Beta-prime complementary CDF: for $a, b, \gamma > 0$,
$1 - F_X(\gamma) = 1 - I_{\gamma / (1 + \gamma)}(a, b) =
I_{\gamma^{-1} / (1 + \gamma^{-1})}(b, a)$. -/
theorem one_sub_singlePortOutage_eq_inv {a b gamma : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hgamma : 0 < gamma) :
    1 - singlePortOutage a b gamma = singlePortOutage b a gamma⁻¹ := by
  rw [singlePortOutage_def, singlePortOutage_def,
    TauCeti.regularizedIncompleteBeta_symm ha hb (gamma / (1 + gamma)), sub_sub_cancel]
  congr 1
  have hg : gamma ≠ 0 := hgamma.ne'
  have h1 : 1 + gamma ≠ 0 := by linarith
  have h2 : 1 + gamma⁻¹ ≠ 0 := by positivity
  field_simp [hg, h1, h2]
  ring

/-- Upper-tail density integral representation of the Beta-prime complementary CDF:
for $a, b, \gamma > 0$, $1 - F_X(\gamma) = \int_{\gamma}^{\infty} f_X(x)\,dx$. -/
theorem one_sub_singlePortOutage_eq_integral_Ioi {a b gamma : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hgamma : 0 < gamma) :
    1 - singlePortOutage a b gamma =
      ∫ x in Ioi gamma, TauCeti.Probability.betaPrimePDFReal a b x := by
  let u0 : ℝ := gamma / (1 + gamma)
  have hden : 0 < 1 + gamma := by linarith
  have hu00 : 0 ≤ u0 := div_nonneg hgamma.le hden.le
  have hu01 : u0 < 1 := (div_lt_one hden).mpr (by linarith)
  have hu0_ratio : u0 / (1 - u0) = gamma := by
    have h1 : 1 + gamma ≠ 0 := hden.ne'
    have h2 : 1 - u0 ≠ 0 := sub_ne_zero.mpr hu01.ne'
    dsimp [u0] at h2 ⊢
    field_simp [h1, h2]
    ring
  have htail := TauCeti.integral_Ioi_rpow_one_add_rpow_tail_eq (a := a) (b := b) ha hb hu00 hu01
  rw [hu0_ratio] at htail
  have hcongr : ∫ x in Ioi gamma, TauCeti.Probability.betaPrimePDFReal a b x =
      ∫ x in Ioi gamma, (x ^ (a - 1) * (1 + x) ^ (-(a + b))) / ProbabilityTheory.beta a b := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    exact betaPrimePDFReal_eq_div_beta ha hb (hgamma.trans hx)
  rw [hcongr, integral_div, htail,
    mul_div_cancel_left₀ _ (ProbabilityTheory.beta_pos ha hb).ne', singlePortOutage_def]

/-- Large-argument asymptotic equivalence of the Beta-prime probability density function:
for $a, b > 0$, $f_X(x) \sim B(a, b)^{-1} x^{-b - 1}$ as $x \to \infty$. -/
theorem isEquivalent_betaPrimePDFReal_atTop {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    TauCeti.Probability.betaPrimePDFReal a b ~[atTop]
      fun x : ℝ ↦ (1 / ProbabilityTheory.beta a b) * x ^ (-b - 1) := by
  have hbeta : 0 < ProbabilityTheory.beta a b := ProbabilityTheory.beta_pos ha hb
  have hne : ∀ᶠ x : ℝ in atTop, (1 / ProbabilityTheory.beta a b) * x ^ (-b - 1) ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact mul_ne_zero (one_div_ne_zero hbeta.ne') (Real.rpow_pos_of_pos hx _).ne'
  rw [Asymptotics.isEquivalent_iff_tendsto_one hne]
  have hrew : (fun x : ℝ ↦ TauCeti.Probability.betaPrimePDFReal a b x /
        ((1 / ProbabilityTheory.beta a b) * x ^ (-b - 1))) =ᶠ[atTop]
      fun x : ℝ ↦ (1 + x⁻¹) ^ (-a - b) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [TauCeti.Probability.betaPrimePDFReal_of_pos ha hb hx]
    have h1x : 1 + x = x * (1 + x⁻¹) := by
      have hx' : x ≠ 0 := hx.ne'
      field_simp [hx']
      ring
    have hmul : x ^ (a - 1) * (1 + x) ^ (-a - b) = x ^ (-b - 1) * (1 + x⁻¹) ^ (-a - b) := by
      rw [h1x, Real.mul_rpow hx.le (by positivity), ← mul_assoc, ← Real.rpow_add hx]
      congr 2
      ring
    rw [hmul]
    have hb' : ProbabilityTheory.beta a b ≠ 0 := hbeta.ne'
    have hxpow : x ^ (-b - 1) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
    field_simp [hb', hxpow]
  refine Filter.Tendsto.congr' hrew.symm ?_
  have hbase : Tendsto (fun x : ℝ ↦ 1 + x⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_inv_atTop_zero (𝕜 := ℝ))
  have hrpow : ContinuousAt (fun t : ℝ ↦ t ^ (-a - b)) 1 :=
    ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inl one_ne_zero)
  simpa [Function.comp_def] using hrpow.tendsto.comp hbase

/-- Large-SIR asymptotic equivalence of the Beta-prime complementary CDF: for $a, b > 0$,
$1 - F_X(\gamma) \sim \frac{1}{b B(a, b)} \gamma^{-b}$ as $\gamma \to \infty$. -/
theorem isEquivalent_one_sub_singlePortOutage_atTop {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (fun gamma : ℝ ↦ 1 - singlePortOutage a b gamma) ~[atTop]
      fun gamma : ℝ ↦ (1 / (b * ProbabilityTheory.beta a b)) * gamma ^ (-b) := by
  have heq : (fun gamma : ℝ ↦ 1 - singlePortOutage a b gamma) =ᶠ[atTop]
      fun gamma : ℝ ↦ singlePortOutage b a gamma⁻¹ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with gamma hgamma
    exact one_sub_singlePortOutage_eq_inv ha hb hgamma
  have hinv : Tendsto (fun gamma : ℝ ↦ gamma⁻¹) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_inv_atTop_zero
      (eventually_gt_atTop (0 : ℝ) |>.mono fun _ h ↦ inv_pos.mpr h)
  have hcomp := (isEquivalent_singlePortOutage_nhdsGT_zero hb ha).comp_tendsto hinv
  refine heq.trans_isEquivalent (hcomp.trans_eventuallyEq ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with gamma hgamma
  dsimp
  rw [← one_div_mul_beta_eq hb ha, ProbabilityTheory.beta_comm b a, Real.inv_rpow hgamma.le,
    ← Real.rpow_neg hgamma.le, mul_comm]

private lemma tendsto_log_div_log_atTop_of_isEquivalent_rpow {f : ℝ → ℝ} {C d : ℝ} (hC : 0 < C)
    (hf : f ~[atTop] fun x : ℝ ↦ C * x ^ d) :
    Tendsto (fun x : ℝ ↦ Real.log (f x) / Real.log x) atTop (𝓝 d) := by
  have hpos_rhs : ∀ᶠ x : ℝ in atTop, 0 < C * x ^ d := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact mul_pos hC (Real.rpow_pos_of_pos hx d)
  have hpos_f : ∀ᶠ x : ℝ in atTop, 0 < f x := hf.eventually_pos hpos_rhs
  have hne_rhs : ∀ᶠ x : ℝ in atTop, C * x ^ d ≠ 0 := hpos_rhs.mono fun _ h ↦ h.ne'
  have hratio_one : Tendsto (fun x : ℝ ↦ f x / (C * x ^ d)) atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one hne_rhs).mp hf
  have hrew : (fun x : ℝ ↦ Real.log (f x) / Real.log x) =ᶠ[atTop]
      fun x : ℝ ↦ (Real.log (f x / (C * x ^ d)) + Real.log C) * (Real.log x)⁻¹ + d := by
    filter_upwards [eventually_gt_atTop (1 : ℝ), hpos_f] with x hx1 hfx
    have hx0 : 0 < x := zero_lt_one.trans hx1
    have hCx : 0 < C * x ^ d := mul_pos hC (Real.rpow_pos_of_pos hx0 d)
    have hlog_ne : Real.log x ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hx0 hx1.ne'
    have hfeq : f x = (f x / (C * x ^ d)) * (C * x ^ d) := (div_mul_cancel₀ (f x) hCx.ne').symm
    rw [hfeq, Real.log_mul (div_pos hfx hCx).ne' hCx.ne',
      Real.log_mul hC.ne' (Real.rpow_pos_of_pos hx0 d).ne', Real.log_rpow hx0]
    field_simp [hlog_ne]
    ring
  refine Filter.Tendsto.congr' hrew.symm ?_
  have hlog_ratio : Tendsto (fun x : ℝ ↦ Real.log (f x / (C * x ^ d))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp hratio_one
  have hlog_inv : Tendsto (fun x : ℝ ↦ (Real.log x)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  simpa using ((hlog_ratio.add tendsto_const_nhds).mul hlog_inv).add tendsto_const_nhds

/-- Universal large-SIR tail scaling across MRT and ZF precoding: for $1 \le U \le M$,
$L \ge 1$, and $X_{u,k} \sim \beta'(M_{\mathrm{eff}}, L)$,
$\Pr\{X_{u,k} > \gamma\} \sim \frac{1}{L B(M_{\mathrm{eff}}, L)} \gamma^{-L}$ as
$\gamma \to \infty$. -/
theorem isEquivalent_prob_gt_scheme_atTop {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (scheme : PrecoderScheme) {M U L : ℕ} (hU : 1 ≤ U) (hUM : U ≤ M) (hL : 1 ≤ L)
    {X : Ω → ℝ}
    (hX : HasLaw X
      (TauCeti.Probability.betaPrimeMeasure (effectiveDim scheme M U : ℝ) (L : ℝ)) P) :
    (fun gamma : ℝ ↦ P.real {ω | gamma < X ω}) ~[atTop]
      fun gamma : ℝ ↦
        (1 / ((L : ℝ) * ProbabilityTheory.beta (effectiveDim scheme M U : ℝ) (L : ℝ))) *
          gamma ^ (-(L : ℝ)) := by
  have ha : (0 : ℝ) < (effectiveDim scheme M U : ℝ) := by
    exact_mod_cast effectiveDim_pos scheme hU hUM
  have hb : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have heq : (fun gamma : ℝ ↦ P.real {ω | gamma < X ω}) =ᶠ[atTop]
      fun gamma : ℝ ↦ 1 - singlePortOutage (effectiveDim scheme M U : ℝ) (L : ℝ) gamma := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with gamma hgamma
    exact prob_gt_eq_one_sub_singlePortOutage ha hb hgamma hX
  exact heq.trans_isEquivalent (isEquivalent_one_sub_singlePortOutage_atTop ha hb)

/-- Universal interference-limited high-SIR tail exponent $-L$: for both MRT and ZF precoding,
$\lim_{\gamma \to \infty} \frac{\log \Pr\{X_{u,k} > \gamma\}}{\log \gamma} = -L$, governed
solely by the number of interfering users $L$ regardless of `scheme`. -/
theorem tendsto_tailSlope_prob_gt_scheme_atTop {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (scheme : PrecoderScheme) {M U L : ℕ} (hU : 1 ≤ U) (hUM : U ≤ M) (hL : 1 ≤ L)
    {X : Ω → ℝ}
    (hX : HasLaw X
      (TauCeti.Probability.betaPrimeMeasure (effectiveDim scheme M U : ℝ) (L : ℝ)) P) :
    Tendsto (fun gamma : ℝ ↦ Real.log (P.real {ω | gamma < X ω}) / Real.log gamma)
      atTop (𝓝 (-(L : ℝ))) := by
  have ha : (0 : ℝ) < (effectiveDim scheme M U : ℝ) := by
    exact_mod_cast effectiveDim_pos scheme hU hUM
  have hb : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hC : 0 < 1 / ((L : ℝ) * ProbabilityTheory.beta (effectiveDim scheme M U : ℝ) (L : ℝ)) :=
    one_div_pos.mpr (mul_pos hb (ProbabilityTheory.beta_pos ha hb))
  exact tendsto_log_div_log_atTop_of_isEquivalent_rpow hC
    (isEquivalent_prob_gt_scheme_atTop scheme hU hUM hL hX)

/-! ### 6. Concrete Multiuser FAMA Downlink Benchmark -/

/-- Product probability measure on $(\mathbb{C}^8)^9$ carrying the reference Gaussian channel
vector (`0`) and $N = 8$ innovation Gaussian vectors (`k.succ`) for an $M = 8$ BS array. -/
@[expose, nolint defsWithUnderscore]
def benchmarkChannelMeasure : Measure (Fin 9 → Fin 8 → ℂ) :=
  Measure.pi fun _ : Fin 9 ↦ TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 8 → ℂ) 1

/-- Definitional unfolding of `benchmarkChannelMeasure`. -/
theorem benchmarkChannelMeasure_def :
    benchmarkChannelMeasure =
      Measure.pi fun _ : Fin 9 ↦
        TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 8 → ℂ) 1 := rfl

/-- Product probability measure on $\mathbb{R}^8$ carrying $N = 8$ independent Beta-prime
per-port SIRs $\beta'(M_{\mathrm{eff}}, 3)$ for the multiuser setup $M = 8, U = 4, L = 3$. -/
@[expose, nolint defsWithUnderscore]
def benchmarkSirMeasure (scheme : PrecoderScheme) : Measure (Fin 8 → ℝ) :=
  Measure.pi fun _ : Fin 8 ↦
    TauCeti.Probability.betaPrimeMeasure (effectiveDim scheme 8 4 : ℝ) 3

/-- Definitional unfolding of `benchmarkSirMeasure`. -/
theorem benchmarkSirMeasure_def (scheme : PrecoderScheme) :
    benchmarkSirMeasure scheme =
      Measure.pi fun _ : Fin 8 ↦
        TauCeti.Probability.betaPrimeMeasure (effectiveDim scheme 8 4 : ℝ) 3 := rfl

/-- Coordinate per-port SIR random variables on `Fin 8 → ℝ`. -/
@[expose, nolint defsWithUnderscore]
def benchmarkSirVec (k : Fin 8) (ω : Fin 8 → ℝ) : ℝ := ω k

/-- Definitional unfolding of `benchmarkSirVec`. -/
theorem benchmarkSirVec_def :
    benchmarkSirVec = fun (k : Fin 8) (ω : Fin 8 → ℝ) ↦ ω k := rfl

/-- Pointwise evaluation of `benchmarkSirVec`. -/
@[simp]
theorem benchmarkSirVec_apply (k : Fin 8) (ω : Fin 8 → ℝ) :
    benchmarkSirVec k ω = ω k := rfl

/-- Concrete multiuser FAMA downlink benchmark ($M = 8$ BS antennas, $U = 4$ users,
$L = 3$ interferers, $N = 8$ ports, $W = 4$, $\lambda = 1$, $\beta_u = 1$, $\gamma = 1/2$),
jointly establishing probability-measure validity, complex Gaussian channel laws across all
displaced fluid-antenna ports, strict MRT-over-ZF dominance, two-sided FAMA outage bounds,
and exact independent-port selection scaling. -/
theorem benchmark_M8_U4_L3_N8_W4_nonvacuity (scheme : PrecoderScheme) :
    IsProbabilityMeasure benchmarkChannelMeasure ∧
      (∀ k : Fin 8,
        HasLaw
          (fun ω : Fin 9 → Fin 8 → ℂ ↦
            portChannelVec 1 (portCorrelationMu 4 8 (k.val + 1)) (ω 0) (ω k.succ))
          (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 8 → ℂ) 1)
          benchmarkChannelMeasure) ∧
      IsProbabilityMeasure (benchmarkSirMeasure scheme) ∧
      iIndepFun benchmarkSirVec (benchmarkSirMeasure scheme) ∧
      (∀ k : Fin 8,
        HasLaw (benchmarkSirVec k)
          (TauCeti.Probability.betaPrimeMeasure (effectiveDim scheme 8 4 : ℝ) 3)
          (benchmarkSirMeasure scheme)) ∧
      mrtSirCdf 8 3 (1 / 2) < zfSirCdf 8 4 3 (1 / 2) ∧
      (1 - (8 : ℝ) * (1 - schemeSirCdf scheme 8 4 3 (1 / 2)) ≤
          famaOutageProb (benchmarkSirMeasure scheme) benchmarkSirVec (1 / 2) ∧
        famaOutageProb (benchmarkSirMeasure scheme) benchmarkSirVec (1 / 2) ≤
          schemeSirCdf scheme 8 4 3 (1 / 2)) ∧
      famaOutageProb (benchmarkSirMeasure scheme) benchmarkSirVec (1 / 2) =
        singlePortOutage (effectiveDim scheme 8 4 : ℝ) 3 (1 / 2) ^ 8 := by
  let μG0 : Measure (Fin 8 → ℂ) :=
    TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 8 → ℂ) 1
  have hprobG : IsProbabilityMeasure benchmarkChannelMeasure := by
    rw [benchmarkChannelMeasure_def]
    infer_instance
  have hindG : iIndepFun (fun (i : Fin 9) (ω : Fin 9 → Fin 8 → ℂ) ↦ ω i)
      benchmarkChannelMeasure := by
    rw [benchmarkChannelMeasure_def]
    exact iIndepFun_pi fun _ ↦ aemeasurable_id
  have hlawG_coord (i : Fin 9) :
      HasLaw (fun ω : Fin 9 → Fin 8 → ℂ ↦ ω i) μG0 benchmarkChannelMeasure := by
    rw [benchmarkChannelMeasure_def]
    exact ⟨(measurable_pi_apply i).aemeasurable,
      (measurePreserving_eval (μ := fun _ : Fin 9 ↦ μG0) i).map_eq⟩
  have hchan (k : Fin 8) :
      HasLaw
        (fun ω : Fin 9 → Fin 8 → ℂ ↦
          portChannelVec 1 (portCorrelationMu 4 8 (k.val + 1)) (ω 0) (ω k.succ))
        μG0 benchmarkChannelMeasure := by
    have hind0k : IndepFun (fun ω : Fin 9 → Fin 8 → ℂ ↦ ω 0)
        (fun ω : Fin 9 → Fin 8 → ℂ ↦ ω k.succ) benchmarkChannelMeasure :=
      hindG.indepFun (Fin.succ_ne_zero k).symm
    have hlaw := hasLaw_portChannelVec (by norm_num : (0 : ℝ) ≤ 1)
      (abs_portCorrelationMu_le_one 4 8 (k.val + 1))
      (hlawG_coord 0) (hlawG_coord k.succ) hind0k
    simpa only [Complex.ofReal_one, one_smul] using hlaw
  have ha : (0 : ℝ) < (effectiveDim scheme 8 4 : ℝ) := by
    exact_mod_cast effectiveDim_pos scheme (by decide) (by decide)
  have hb : (0 : ℝ) < (3 : ℝ) := by norm_num
  let _ : IsProbabilityMeasure
      (TauCeti.Probability.betaPrimeMeasure (effectiveDim scheme 8 4 : ℝ) 3) :=
    TauCeti.Probability.isProbabilityMeasure_betaPrimeMeasure ha hb
  have hprobS : IsProbabilityMeasure (benchmarkSirMeasure scheme) := by
    rw [benchmarkSirMeasure_def]
    infer_instance
  have hindS : iIndepFun benchmarkSirVec (benchmarkSirMeasure scheme) := by
    rw [benchmarkSirMeasure_def, benchmarkSirVec_def]
    exact iIndepFun_pi fun _ ↦ aemeasurable_id
  have hlawS (k : Fin 8) :
      HasLaw (benchmarkSirVec k)
        (TauCeti.Probability.betaPrimeMeasure (effectiveDim scheme 8 4 : ℝ) 3)
        (benchmarkSirMeasure scheme) := by
    rw [benchmarkSirMeasure_def]
    exact ⟨(measurable_pi_apply k).aemeasurable,
      (measurePreserving_eval
        (μ := fun _ : Fin 8 ↦
          TauCeti.Probability.betaPrimeMeasure (effectiveDim scheme 8 4 : ℝ) 3) k).map_eq⟩
  have hg : (0 : ℝ) < 1 / 2 := by norm_num
  refine ⟨hprobG, hchan, hprobS, hindS, hlawS,
    mrtSirCdf_lt_zfSirCdf (by decide) (by decide) (by decide) hg,
    famaOutageProb_bounds_scheme (benchmarkSirMeasure scheme) scheme
      (by decide) (by decide) (by decide) hg hlawS,
    famaOutageProb_eq_pow_singlePortOutage_of_iIndepFun (benchmarkSirMeasure scheme)
      ha hb hg hindS hlawS⟩

end Papers.arxiv_2605_23260
