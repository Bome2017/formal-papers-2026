module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Vila, Eduardo Nakano, Chang C. Y.
   Dorea, "Unified formulas for conditional quantities and transportation functionals",
   arXiv:2606.06346, https://arxiv.org/abs/2606.06346. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.ConditionalProbability
public import TauCeti.Probability.Density
public import TauCeti.Probability.Hazard

import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Unified Formulas for Conditional Quantities

Formalization of Section 3 (`\label{Unified formulas for statistical quantities}`, lines 432–1106)
of Vila, Nakano, and Dorea (*Unified formulas for conditional quantities and transportation
functionals*, `arXiv:2606.06346`).

## Main declarations

All declarations live in `namespace Papers.«arxiv-2606.06346»`:

- `tendsto_integral_div_mul_testFunction`: Theorem 1 (`\label{prop-2}`).
- `tendsto_integral_Ico_div_of_continuousAt_withDensity`,
  `ae_tendsto_integral_Ico_div_of_withDensity`: Prop. 3 (`\label{prop-cont-1}`).
- `tendsto_integral_Ico_of_countable`,
  `tendsto_integral_div_mul_testFunction_of_countable`: Prop. 4
  (`\label{prop-disc-1}`, repaired).
- `tendsto_measureReal_div_mul_testFunction`: Prop. 5 (`\label{prop-3}`).
- `tendsto_measureReal_Ico_div_of_continuousAt_withDensity`,
  `ae_tendsto_measureReal_Ico_div_of_withDensity`: Prop. 6
  (`\label{prop-cont-2}`).
- `tendsto_measureReal_Ico_of_countable`,
  `tendsto_measureReal_div_mul_testFunction_of_countable`: Prop. 7
  (`\label{prop-disc-2}`, repaired).
- `tendsto_cond_integral_Ico_of_continuousAt_withDensity`,
  `ae_tendsto_cond_integral_Ico_of_withDensity`,
  `tendsto_cond_integral_Ico_of_countable`: Subsec. 3.1
  (`\label{Substitution_principle}`).
- `tendsto_cond_real_Ico_of_continuousAt_withDensity`,
  `ae_tendsto_cond_real_Ico_of_withDensity`,
  `tendsto_cond_real_Ico_of_countable`: Subsec. 3.2
  (`\label{Substitution_principle_law}`).
- `tendsto_cond_integral_comp_fst_Ico_of_continuousAt_withDensity`,
  `ae_tendsto_cond_integral_comp_fst_Ico_of_withDensity`,
  `tendsto_cond_integral_comp_fst_Ico_of_countable`: Subsec. 3.3.
- `tendsto_hazard_Ico_div_of_continuousAt_withDensity`,
  `ae_tendsto_hazard_Ico_div_of_withDensity`,
  `one_sub_cdf_eq_exp_neg_integral_hazard_of_nonneg`,
  `tendsto_hazard_Ico_of_countable`: Subsec. 3.4 (`\label{The risk function}`).
- `cureMixtureTime`, `measureReal_cureMixtureTime_eq_top`,
  `measureReal_cureMixtureTime_le_coe`,
  `measureReal_cureMixtureTime_le`,
  `measureReal_lt_cureMixtureTime`,
  `measureReal_lt_cureMixtureTime_coe`,
  `tendsto_measureReal_cureMixtureTime_le_atTop`: Subsec. 3.5.
- `gaussian_conditional_witness`, `exponential_hazard_witness`,
  `bernoulli_discrete_witness`, `cureMixture_witness`:
  non-vacuity witnesses.

## Source correspondence

- `On_conditional_expectations.tex` (`arXiv:2606.06346`),
  Section 3 (`\label{Unified formulas for statistical quantities}`, lines 432–1106).
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped Distributions ENNReal Topology

namespace Papers.arxiv_2606_06346

/-! ### Internal factored helpers -/

section Helpers

private lemma integral_ite_one_eq_measureReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ℝ} (hY : Measurable Y) (t Δt : ℝ) :
    ∫ ω, (if t ≤ Y ω ∧ Y ω < t + Δt then (1 : ℝ) else 0) ∂P =
      P.real {ω | t ≤ Y ω ∧ Y ω < t + Δt} := by
  let s : Set Ω := {ω | t ≤ Y ω ∧ Y ω < t + Δt}
  have hs : MeasurableSet s :=
    (measurableSet_le measurable_const hY).inter (measurableSet_lt hY measurable_const)
  rw [← integral_indicator_one hs]
  exact integral_congr_ae (ae_of_all _ fun ω ↦ by
    by_cases hω : t ≤ Y ω ∧ Y ω < t + Δt <;> simp [s, hω])

private lemma cond_Ico_integral_eq_div {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : Measurable Y)
    (F : Ω → ℝ) {t Δt : ℝ} (hpos : 0 < P.real {ω | t ≤ Y ω ∧ Y ω < t + Δt}) :
    ∫ ω, F ω ∂(P[| {ω | t ≤ Y ω ∧ Y ω < t + Δt}]) =
      (∫ ω, (if t ≤ Y ω ∧ Y ω < t + Δt then F ω else 0) ∂P) /
        P.real {ω | t ≤ Y ω ∧ Y ω < t + Δt} := by
  let s : Set Ω := {ω | t ≤ Y ω ∧ Y ω < t + Δt}
  have hs : MeasurableSet s :=
    (measurableSet_le measurable_const hY).inter (measurableSet_lt hY measurable_const)
  have hsc : P.real s * ∫ ω, F ω ∂(P[| s]) = ∫ ω in s, F ω ∂P := by
    simpa [NNReal.smul_def, measureReal_def, ENNReal.coe_toNNReal_eq_toReal] using
      Measure.toNNReal_smul_integral_cond_eq_setIntegral P s F (measure_ne_top P s)
  rw [← integral_indicator hs] at hsc
  have hind : (fun ω ↦ s.indicator F ω) = fun ω ↦ if t ≤ Y ω ∧ Y ω < t + Δt then F ω else 0 :=
    funext fun ω ↦ by by_cases hω : t ≤ Y ω ∧ Y ω < t + Δt <;> simp [s, hω]
  rw [hind] at hsc
  exact (eq_div_iff hpos.ne').2 (by simpa [mul_comm] using hsc)

private lemma tendsto_cond_integral_of_div_tendsto {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : Measurable Y)
    {F : Ω → ℝ} {t a b : ℝ} (hb : 0 < b)
    (ha : Tendsto (fun Δt : ℝ ↦
      (∫ ω, (if t ≤ Y ω ∧ Y ω < t + Δt then F ω else 0) ∂P) / Δt) (𝓝[>] 0) (𝓝 a))
    (hb_lim : Tendsto (fun Δt : ℝ ↦ P.real {ω | t ≤ Y ω ∧ Y ω < t + Δt} / Δt)
      (𝓝[>] 0) (𝓝 b)) :
    Tendsto (fun Δt : ℝ ↦ ∫ ω, F ω ∂(P[| {ω | t ≤ Y ω ∧ Y ω < t + Δt}]))
      (𝓝[>] 0) (𝓝 (a / b)) := by
  refine (ha.div hb_lim hb.ne').congr' ?_
  filter_upwards [self_mem_nhdsWithin, hb_lim.eventually (eventually_gt_nhds hb)]
    with Δt hΔt hq_pos
  have hp_pos : 0 < P.real {ω | t ≤ Y ω ∧ Y ω < t + Δt} := by
    have := mul_pos hq_pos (mem_Ioi.1 hΔt)
    rwa [div_mul_cancel₀ _ (mem_Ioi.1 hΔt).ne'] at this
  simp only [Pi.div_apply]
  rw [cond_Ico_integral_eq_div hY F hp_pos, div_div_div_cancel_right₀ (mem_Ioi.1 hΔt).ne']

private lemma tendsto_cond_integral_of_tendsto {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : Measurable Y)
    {F : Ω → ℝ} {t a b : ℝ} (hb : 0 < b)
    (ha : Tendsto (fun Δt : ℝ ↦
      ∫ ω, (if t ≤ Y ω ∧ Y ω < t + Δt then F ω else 0) ∂P) (𝓝[>] 0) (𝓝 a))
    (hb_lim : Tendsto (fun Δt : ℝ ↦ P.real {ω | t ≤ Y ω ∧ Y ω < t + Δt})
      (𝓝[>] 0) (𝓝 b)) :
    Tendsto (fun Δt : ℝ ↦ ∫ ω, F ω ∂(P[| {ω | t ≤ Y ω ∧ Y ω < t + Δt}]))
      (𝓝[>] 0) (𝓝 (a / b)) := by
  refine (ha.div hb_lim hb.ne').congr' ?_
  filter_upwards [hb_lim.eventually (eventually_gt_nhds hb)] with Δt hp_pos
  exact (cond_Ico_integral_eq_div hY F hp_pos).symm

private lemma tendsto_div_of_hasDerivAt_integral {h : ℝ → ℝ} (hint : Integrable h volume)
    {t c : ℝ} (hd : HasDerivAt (fun u : ℝ ↦ ∫ y in (0 : ℝ)..u, h y) c t) :
    Tendsto (fun Δt : ℝ ↦ (∫ y in Ico t (t + Δt), h y) / Δt) (𝓝[>] 0) (𝓝 c) := by
  refine hd.tendsto_slope_zero_right.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with Δt hΔt
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [mem_Ioi.1 hΔt]),
    ← intervalIntegral.integral_interval_sub_left (a := (0 : ℝ)) (b := t + Δt) (c := t)
      hint.intervalIntegrable hint.intervalIntegrable, smul_eq_mul, inv_mul_eq_div]

private lemma tendsto_ite_Ico {Ω : Type*} (Y : Ω → ℝ) (F : Ω → ℝ) (t : ℝ) (ω : Ω) :
    Tendsto (fun Δt : ℝ ↦ if t ≤ Y ω ∧ Y ω < t + Δt then F ω else 0)
      (𝓝[>] 0) (𝓝 (if Y ω = t then F ω else 0)) := by
  rcases lt_trichotomy (Y ω) t with hlt | heq | hgt
  · have h0 : (fun Δt : ℝ ↦ if t ≤ Y ω ∧ Y ω < t + Δt then F ω else 0) = fun _ ↦ 0 := by
      ext Δt; simp [hlt.not_ge]
    simp [hlt.ne, h0]
  · rw [heq, ite_eq_left rfl]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with Δt hΔt
    simp [lt_add_of_pos_right t (mem_Ioi.1 hΔt)]
  · rw [ite_eq_right hgt.ne']
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hgt)] with Δt hΔt
    simp [show ¬ (Y ω < t + Δt) by linarith [hΔt.2]]

private lemma hasSum_setIntegral_of_partition {Ω K : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Countable K] {S : Set Ω} {A : K → Set Ω}
    (hAm : ∀ k, MeasurableSet (A k)) (hAd : Pairwise (Disjoint on A)) (hAsub : ∀ k, A k ⊆ S)
    (hAcov : ∀ᵐ ω ∂P, ω ∈ S → ∃ k, ω ∈ A k) {F : Ω → ℝ} (hF : Integrable F P)
    {c : K → ℝ} (hFc : ∀ k, ∀ ω ∈ A k, F ω = c k) :
    HasSum (fun k ↦ c k * P.real (A k)) (∫ ω in S, F ω ∂P) := by
  have hUeq : (⋃ k, A k) =ᵐ[P] S := Filter.eventuallyEqSet_iff.2
    (hAcov.mono fun _ hω ↦ ⟨fun h ↦ let ⟨k, hk⟩ := mem_iUnion.1 h; hAsub k hk,
      fun hS ↦ mem_iUnion.2 (hω hS)⟩)
  rw [← setIntegral_congr_set hUeq]
  refine (hasSum_integral_iUnion hAm hAd hF.integrableOn).congr_fun fun k ↦ ?_
  rw [setIntegral_congr_fun (hAm k) (hFc k), setIntegral_const, smul_eq_mul, mul_comm]

private lemma integrable_mul_of_map_eq_withDensity {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    {fXY : ℝ × ℝ → ℝ} (hfXYm : Measurable fXY) (hfXYnn : 0 ≤ᵐ[(volume : Measure (ℝ × ℝ))] fXY)
    (hjoint : P.map (fun ω ↦ (X ω, Y ω)) =
      (volume.prod volume).withDensity (fun p ↦ ENNReal.ofReal (fXY p)))
    {k : ℝ × ℝ → ℝ} (hk : Measurable k) (hk_int : Integrable (fun ω ↦ k (X ω, Y ω)) P) :
    Integrable (fun p : ℝ × ℝ ↦ k p * fXY p) (volume.prod volume) ∧
      ∫ ω, k (X ω, Y ω) ∂P = ∫ p : ℝ × ℝ, k p * fXY p ∂(volume.prod volume) := by
  have hnn : 0 ≤ᵐ[(volume : Measure ℝ).prod (volume : Measure ℝ)] fXY :=
    Measure.volume_eq_prod ℝ ℝ ▸ hfXYnn
  have hpair : Measurable (fun ω ↦ (X ω, Y ω)) := hX.prodMk hY
  have hk_map : Integrable k (P.map (fun ω ↦ (X ω, Y ω))) :=
    (integrable_map_measure hk.aestronglyMeasurable hpair.aemeasurable).2 hk_int
  rw [hjoint] at hk_map
  have hint : Integrable (fun p : ℝ × ℝ ↦ fXY p * k p) (volume.prod volume) :=
    (TauCeti.Probability.integrable_withDensity_ofReal_iff hfXYm.aemeasurable hnn).1 hk_map
  refine ⟨by simpa only [mul_comm] using hint, ?_⟩
  rw [← integral_map hpair.aemeasurable hk.aestronglyMeasurable, hjoint,
    TauCeti.Probability.integral_withDensity_ofReal hfXYm.aemeasurable hnn]
  simp only [smul_eq_mul, mul_comm]

private lemma integrable_section_and_integral_Ico_withDensity {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    {g fXY : ℝ × ℝ → ℝ} (hg : Measurable g) (hg_int : Integrable (fun ω ↦ g (X ω, Y ω)) P)
    (hfXYm : Measurable fXY) (hfXYnn : 0 ≤ᵐ[(volume : Measure (ℝ × ℝ))] fXY)
    (hjoint : P.map (fun ω ↦ (X ω, Y ω)) =
      (volume.prod volume).withDensity (fun p ↦ ENNReal.ofReal (fXY p))) :
    Integrable (fun y : ℝ ↦ ∫ x : ℝ, g (x, y) * fXY (x, y)) volume ∧
      ∀ t Δt : ℝ, ∫ ω, (if t ≤ Y ω ∧ Y ω < t + Δt then g (X ω, Y ω) else 0) ∂P =
        ∫ y in Ico t (t + Δt), ∫ x : ℝ, g (x, y) * fXY (x, y) := by
  refine ⟨(integrable_mul_of_map_eq_withDensity hX hY hfXYm hfXYnn hjoint hg hg_int).1
    |>.integral_prod_right, fun t Δt ↦ ?_⟩
  let k : ℝ × ℝ → ℝ := fun p ↦ if t ≤ p.2 ∧ p.2 < t + Δt then g p else 0
  have hk : Measurable k := Measurable.ite
    ((measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_const)) hg measurable_const
  have hk_int : Integrable (fun ω ↦ k (X ω, Y ω)) P :=
    hg_int.norm.mono' (hk.comp (hX.prodMk hY)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by by_cases hω : t ≤ Y ω ∧ Y ω < t + Δt <;> simp [k, hω])
  obtain ⟨hk_prod, heq⟩ :=
    integrable_mul_of_map_eq_withDensity hX hY hfXYm hfXYnn hjoint hk hk_int
  change ∫ ω, k (X ω, Y ω) ∂P = _
  rw [heq, integral_prod_symm _ hk_prod, ← integral_indicator measurableSet_Ico]
  exact integral_congr_ae (ae_of_all _ fun y ↦ by
    by_cases hy : y ∈ Ico t (t + Δt)
    · rw [indicator_of_mem hy]; simp [k, hy.1, hy.2]
    · rw [indicator_of_notMem hy]
      simp [k, show ¬ (t ≤ y ∧ y < t + Δt) from fun h ↦ hy ⟨h.1, h.2⟩])

private lemma tendsto_measureReal_Ico_div_of_hasDerivAt_cdf {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : Measurable Y)
    {fY : ℝ → ℝ} (hYmap : P.map Y = volume.withDensity (fun t ↦ ENNReal.ofReal (fY t)))
    {t : ℝ} (hd : HasDerivAt (cdf (P.map Y)) (fY t) t) :
    Tendsto (fun Δt : ℝ ↦ P.real {ω | t ≤ Y ω ∧ Y ω < t + Δt} / Δt)
      (𝓝[>] 0) (𝓝 (fY t)) := by
  have : NullSingletonClass (P.map Y) := by rw [hYmap]; infer_instance
  refine hd.tendsto_slope_zero_right.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with Δt hΔt
  have hpre : {ω | t ≤ Y ω ∧ Y ω < t + Δt} = Y ⁻¹' Ico t (t + Δt) := rfl
  rw [hpre, ← map_measureReal_apply hY measurableSet_Ico,
    measureReal_congr (Ico_ae_eq_Ioc' (measure_singleton t) (measure_singleton (t + Δt))),
    Measure.measureReal_Ioc_eq_cdf_sub _ (by linarith [mem_Ioi.1 hΔt]), smul_eq_mul, inv_mul_eq_div]

private lemma measureReal_Ici_eq_add_one_sub_cdf {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : Measurable Y) (t : ℝ) :
    P.real {ω | t ≤ Y ω} = P.real {ω | Y ω = t} + (1 - cdf (P.map Y) t) := by
  have hsplit : {ω | t ≤ Y ω} = {ω | Y ω = t} ∪ {ω | t < Y ω} := by
    ext ω; simp [le_iff_eq_or_lt, eq_comm]
  have hdisj : Disjoint {ω | Y ω = t} {ω | t < Y ω} :=
    disjoint_left.2 fun _ h1 h2 ↦ h1.symm.not_lt h2
  rw [hsplit, measureReal_union hdisj (measurableSet_lt measurable_const hY)]
  change _ = P.real {ω | Y ω = t} + (1 - cdf (P.map Y) t)
  have htail : P.real (Y ⁻¹' Ioi t) = 1 - cdf (P.map Y) t := by
    rw [← map_measureReal_apply hY measurableSet_Ioi, Measure.measureReal_Ioi_eq_one_sub_cdf]
  exact congrArg (P.real {ω | Y ω = t} + ·) htail

private lemma cond_Ici_real_Ico_eq_div {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ℝ} (hY : Measurable Y) (t Δt : ℝ) :
    (P[| {ω | t ≤ Y ω}]).real {ω | t ≤ Y ω ∧ Y ω < t + Δt} =
      P.real {ω | t ≤ Y ω ∧ Y ω < t + Δt} / P.real {ω | t ≤ Y ω} :=
  cond_real_of_subset
    ((measurableSet_le measurable_const hY).inter (measurableSet_lt hY measurable_const))
    fun _ h ↦ h.1

private lemma tendsto_hazard_Ico_div_of_tendsto {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : Measurable Y)
    {fY : ℝ → ℝ} (hYmap : P.map Y = volume.withDensity (fun t ↦ ENNReal.ofReal (fY t)))
    {t d : ℝ} (hS_pos : 0 < 1 - cdf (P.map Y) t)
    (ht : Tendsto (fun Δt : ℝ ↦ P.real {ω | t ≤ Y ω ∧ Y ω < t + Δt} / Δt)
      (𝓝[>] 0) (𝓝 d)) :
    Tendsto (fun Δt : ℝ ↦
      ((P[| {ω | t ≤ Y ω}]).real {ω | t ≤ Y ω ∧ Y ω < t + Δt}) / Δt)
      (𝓝[>] 0) (𝓝 (d / (1 - cdf (P.map Y) t))) := by
  have : NullSingletonClass (P.map Y) := by rw [hYmap]; infer_instance
  have hsing : P.real {ω | Y ω = t} = 0 := by
    change P.real (Y ⁻¹' {t}) = 0
    rw [← map_measureReal_apply hY (measurableSet_singleton t), measureReal_def,
      measure_singleton t, ENNReal.toReal_zero]
  have hIci : P.real {ω | t ≤ Y ω} = 1 - cdf (P.map Y) t := by
    rw [measureReal_Ici_eq_add_one_sub_cdf hY t, hsing, zero_add]
  refine (ht.div tendsto_const_nhds hS_pos.ne').congr' ?_
  filter_upwards [self_mem_nhdsWithin] with Δt _
  rw [Pi.div_apply, cond_Ici_real_Ico_eq_div hY t Δt, hIci, div_div, div_div, mul_comm Δt]

end Helpers

/-! ### Theorem 1 (`\label{prop-2}`) -/

section DistributionalLocalization

private lemma fubini_testFunction_Ico_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    {g : ℝ × ℝ → ℝ} (hg : Measurable g) (hg_int : Integrable (fun ω ↦ g (X ω, Y ω)) P)
    (φ : 𝓓((⊤ : Opens ℝ), ℝ)) {C : ℝ} (hC : ∀ t : ℝ, |φ t| ≤ C) {Δt : ℝ} (hΔt : 0 < Δt) :
    ((∫ t, (∫ ω, (if t ≤ Y ω ∧ Y ω < t + Δt then g (X ω, Y ω) else 0) ∂P) / Δt * φ t) =
      ∫ ω, g (X ω, Y ω) * ((∫ t in (Y ω - Δt)..(Y ω), φ t) / Δt) ∂P) ∧
    AEStronglyMeasurable
      (fun ω ↦ g (X ω, Y ω) * ((∫ t in (Y ω - Δt)..(Y ω), φ t) / Δt)) P := by
  let F : ℝ × Ω → ℝ := fun p ↦
    if p.1 ≤ Y p.2 ∧ Y p.2 < p.1 + Δt then g (X p.2, Y p.2) * φ p.1 / Δt else 0
  let G : Ω → ℝ := fun ω ↦ g (X ω, Y ω) * ((∫ t in (Y ω - Δt)..(Y ω), φ t) / Δt)
  have hF_meas : Measurable F := Measurable.ite
    ((measurableSet_le measurable_fst (hY.comp measurable_snd)).inter
      (measurableSet_lt (hY.comp measurable_snd) (measurable_fst.add measurable_const)))
    (((hg.comp (hX.prodMk hY)).comp measurable_snd).mul
      (φ.continuous.measurable.comp measurable_fst) |>.div_const Δt)
    measurable_const
  have hIoc_eq : ∀ ω (t : ℝ), (t ≤ Y ω ∧ Y ω < t + Δt) ↔ t ∈ Ioc (Y ω - Δt) (Y ω) :=
    fun ω t ↦ ⟨fun h ↦ ⟨by linarith [h.2], h.1⟩, fun h ↦ ⟨h.2, by linarith [h.1]⟩⟩
  have hslice_eq : ∀ ω, (fun t ↦ F (t, ω)) =
      (Ioc (Y ω - Δt) (Y ω)).indicator (fun t ↦ g (X ω, Y ω) * φ t / Δt) := by
    intro ω; ext t
    by_cases ht : t ∈ Ioc (Y ω - Δt) (Y ω)
    · rw [indicator_of_mem ht]; simp [F, (hIoc_eq ω t).2 ht]
    · rw [indicator_of_notMem ht]; simp [F, show ¬ (t ≤ Y ω ∧ Y ω < t + Δt) from
        fun h ↦ ht ((hIoc_eq ω t).1 h)]
  have hF_slice : ∀ ω, Integrable (fun t ↦ F (t, ω)) volume ∧
      ∫ t, ‖F (t, ω)‖ ≤ |g (X ω, Y ω)| * C := fun ω ↦ by
    have hInt : Integrable (fun t ↦ F (t, ω)) volume := by
      rw [hslice_eq ω, integrable_indicator_iff measurableSet_Ioc]
      refine (integrableOn_const (C := |g (X ω, Y ω)| * C / Δt)
        (hs := measure_Ioc_lt_top.ne)).mono'
        ((continuous_const.mul φ.continuous).div_const Δt).aestronglyMeasurable
        (ae_of_all _ fun t ↦ ?_)
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hΔt]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hC t) (abs_nonneg _)) hΔt.le
    have hle : ∫ t, ‖F (t, ω)‖ ≤
        ∫ t, (Ioc (Y ω - Δt) (Y ω)).indicator (fun _ ↦ |g (X ω, Y ω)| * C / Δt) t := by
      refine integral_mono hInt.norm ((integrableOn_const
        (hs := measure_Ioc_lt_top.ne)).integrable_indicator measurableSet_Ioc) fun t ↦ ?_
      by_cases ht : t ∈ Ioc (Y ω - Δt) (Y ω)
      · have hFt : F (t, ω) = g (X ω, Y ω) * φ t / Δt := ite_eq_left ((hIoc_eq ω t).2 ht)
        rw [indicator_of_mem ht, hFt, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hΔt]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hC t) (abs_nonneg _)) hΔt.le
      · rw [indicator_of_notMem ht]; simp [F, show ¬ (t ≤ Y ω ∧ Y ω < t + Δt) from
          fun h ↦ ht ((hIoc_eq ω t).1 h)]
    refine ⟨hInt, hle.trans_eq ?_⟩
    rw [integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul,
      Real.volume_real_Ioc_of_le (by linarith), sub_sub_cancel]
    field_simp [hΔt.ne']
  have hF_int : Integrable F (volume.prod P) := by
    rw [integrable_prod_iff' hF_meas.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun ω ↦ (hF_slice ω).1, (hg_int.norm.mul_const C).mono'
      hF_meas.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)⟩
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    exact (hF_slice ω).2
  have hlhs : (∫ t, (∫ ω, (if t ≤ Y ω ∧ Y ω < t + Δt then g (X ω, Y ω) else 0) ∂P) / Δt * φ t) =
      ∫ t, ∫ ω, F (t, ω) ∂P := by
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    dsimp only; rw [← integral_div, ← integral_mul_const]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ by
      by_cases hω : t ≤ Y ω ∧ Y ω < t + Δt <;> simp [F, hω, div_mul_eq_mul_div])
  have hG_eq : ∀ ω, (∫ t, F (t, ω)) = G ω := fun ω ↦ by
    rw [hslice_eq ω, integral_indicator measurableSet_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : Y ω - Δt ≤ Y ω)]
    simp only [G, div_eq_mul_inv, mul_assoc, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_mul_const]
  refine ⟨?_, hF_int.integral_prod_right.aestronglyMeasurable.congr (ae_of_all _ hG_eq)⟩
  rw [hlhs, ← integral_prod _ hF_int, integral_prod_symm _ hF_int]
  exact integral_congr_ae (ae_of_all _ hG_eq)

/-- **Theorem 1** (`\label{prop-2}`): For any probability space `(Ω, P)`, measurable real random
variables `X, Y : Ω → ℝ`, Borel measurable `g : ℝ × ℝ → ℝ` with `g(X, Y) ∈ L¹(P)`, and test
function `φ : 𝓓((⊤ : Opens ℝ), ℝ)`, the `1/Δt`-normalized localized expectation integrated against
`φ` converges as `Δt → 0⁺` to `∫ ω, g (X ω, Y ω) * φ (Y ω) ∂P`. -/
theorem tendsto_integral_div_mul_testFunction {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    {g : ℝ × ℝ → ℝ} (hg : Measurable g) (hg_int : Integrable (fun ω ↦ g (X ω, Y ω)) P)
    (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    Tendsto (fun Δt : ℝ ↦
      ∫ t, (∫ ω, (if t ≤ Y ω ∧ Y ω < t + Δt then g (X ω, Y ω) else 0) ∂P) / Δt * φ t)
      (𝓝[>] 0) (𝓝 (∫ ω, g (X ω, Y ω) * φ (Y ω) ∂P)) := by
  obtain ⟨C₀, hC₀⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  let C : ℝ := max C₀ 0
  have hC : ∀ t : ℝ, |φ t| ≤ C := fun t ↦ (hC₀ t).trans (le_max_left C₀ 0)
  have hG : Tendsto (fun Δt : ℝ ↦
      ∫ ω, g (X ω, Y ω) * ((∫ t in (Y ω - Δt)..(Y ω), φ t) / Δt) ∂P)
      (𝓝[>] 0) (𝓝 (∫ ω, g (X ω, Y ω) * φ (Y ω) ∂P)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun ω ↦ |g (X ω, Y ω)| * C)
      (by filter_upwards [self_mem_nhdsWithin] with Δt hΔt
          exact (fubini_testFunction_Ico_eq hX hY hg hg_int φ hC hΔt).2)
      ?_ (hg_int.norm.mul_const C) ?_
    · filter_upwards [self_mem_nhdsWithin] with Δt hΔt
      filter_upwards with ω
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [abs_div, abs_of_pos (mem_Ioi.1 hΔt), div_le_iff₀ (mem_Ioi.1 hΔt),
        intervalIntegral.integral_of_le (by linarith [mem_Ioi.1 hΔt]), ← Real.norm_eq_abs]
      calc ‖∫ t in Ioc (Y ω - Δt) (Y ω), φ t‖
          ≤ ∫ t in Ioc (Y ω - Δt) (Y ω), ‖φ t‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ _ in Ioc (Y ω - Δt) (Y ω), C := setIntegral_mono_on
            φ.continuous.integrableOn_Ioc.norm (integrableOn_const (hs := measure_Ioc_lt_top.ne))
            measurableSet_Ioc fun t _ ↦ hC t
        _ = C * Δt := by rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le
            (by linarith [mem_Ioi.1 hΔt]), sub_sub_cancel, mul_comm]
    · filter_upwards with ω
      have hd : HasDerivAt (fun u : ℝ ↦ ∫ t in (Y ω)..u, φ t) (φ (Y ω)) (Y ω) :=
        intervalIntegral.integral_hasDerivAt_right (φ.continuous.intervalIntegrable _ _)
          (φ.continuous.stronglyMeasurableAtFilter _ _) φ.continuous.continuousAt
      have hc : HasDerivAt (fun u : ℝ ↦ Y ω - u) (-1) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_sub (Y ω)
      have hd' : HasDerivAt (fun u : ℝ ↦ -∫ t in (Y ω)..(Y ω - u), φ t) (φ (Y ω)) 0 := by
        simpa only [Function.comp_apply, mul_neg_one, neg_neg] using
          (hd.comp_of_eq (0 : ℝ) hc (sub_zero (Y ω)).symm).fun_neg
      refine tendsto_const_nhds.mul (hd'.tendsto_slope_zero_right.congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with Δt _
      simp [intervalIntegral.integral_symm (Y ω) (Y ω - Δt), smul_eq_mul, inv_mul_eq_div, neg_div]
  exact hG.congr' (by filter_upwards [self_mem_nhdsWithin] with Δt hΔt
                      exact (fubini_testFunction_Ico_eq hX hY hg hg_int φ hC hΔt).1.symm)

end DistributionalLocalization

/-! ### Proposition 3 (`\label{prop-cont-1}`) -/

section ContinuousJoint

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ℝ} {g fXY : ℝ × ℝ → ℝ}

/-- **Proposition 3 (continuity points)** (`\label{prop-cont-1}`): Pointwise `1/Δt`-normalized
localized expectation limit at a continuity point of `y ↦ ∫ x, g (x, y) * fXY (x, y)`. -/
theorem tendsto_integral_Ico_div_of_continuousAt_withDensity (hX : Measurable X) (hY : Measurable Y)
    (hg : Measurable g) (hg_int : Integrable (fun ω ↦ g (X ω, Y ω)) P)
    (hfXYm : Measurable fXY) (hfXYnn : 0 ≤ᵐ[(volume : Measure (ℝ × ℝ))] fXY)
    (hjoint : P.map (fun ω ↦ (X ω, Y ω)) =
      (volume.prod volume).withDensity (fun p ↦ ENNReal.ofReal (fXY p)))
    {t : ℝ} (hcont : ContinuousAt (fun y : ℝ ↦ ∫ x : ℝ, g (x, y) * fXY (x, y)) t) :
    Tendsto (fun Δt : ℝ ↦
      (∫ ω, (if t ≤ Y ω ∧ Y ω < t + Δt then g (X ω, Y ω) else 0) ∂P) / Δt)
      (𝓝[>] 0) (𝓝 (∫ x : ℝ, g (x, t) * fXY (x, t))) := by
  obtain ⟨hh_int, hIco⟩ :=
    integrable_section_and_integral_Ico_withDensity hX hY hg hg_int hfXYm hfXYnn hjoint
  have hd : HasDerivAt (fun u : ℝ ↦ ∫ y in (0 : ℝ)..u, ∫ x : ℝ, g (x, y) * fXY (x, y))
      (∫ x : ℝ, g (x, t) * fXY (x, t)) t :=
    intervalIntegral.integral_hasDerivAt_right hh_int.intervalIntegrable
      hh_int.aestronglyMeasurable.stronglyMeasurableAtFilter hcont
  simpa only [hIco] using tendsto_div_of_hasDerivAt_integral hh_int hd

/-- **Proposition 3 (almost everywhere)** (`\label{prop-cont-1}`): Lebesgue-a.e. `1/Δt`-normalized
localized expectation limit under joint density `fXY`. -/
theorem ae_tendsto_integral_Ico_div_of_withDensity (hX : Measurable X) (hY : Measurable Y)
    (hg : Measurable g) (hg_int : Integrable (fun ω ↦ g (X ω, Y ω)) P)
    (hfXYm : Measurable fXY) (hfXYnn : 0 ≤ᵐ[(volume : Measure (ℝ × ℝ))] fXY)
    (hjoint : P.map (fun ω ↦ (X ω, Y ω)) =
      (volume.prod volume).withDensity (fun p ↦ ENNReal.ofReal (fXY p))) :
    ∀ᵐ t ∂volume, Tendsto (fun Δt : ℝ ↦
      (∫ ω, (if t ≤ Y ω ∧ Y ω < t + Δt then g (X ω, Y ω) else 0) ∂P) / Δt)
      (𝓝[>] 0) (𝓝 (∫ x : ℝ, g (x, t) * fXY (x, t))) := by
  obtain ⟨hh_int, hIco⟩ :=
    integrable_section_and_integral_Ico_withDensity hX hY hg hg_int hfXYm hfXYnn hjoint
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hh_int.locallyIntegrable] with t ht
  simpa only [hIco] using tendsto_div_of_hasDerivAt_integral hh_int (ht 0)

end ContinuousJoint

/-! ### Proposition 4 (`\label{prop-disc-1}`, repaired) -/

section DiscreteJoint

variable {Ω I J : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [Countable I] {X Y : Ω → ℝ} {g : ℝ × ℝ → ℝ}

/-- **Proposition 4(a)** (`\label{prop-disc-1}`, repaired pointwise discrete limit without `1/Δt`):
For a countable discrete pair `(X, Y)` taking values in `{x i} × {y j}` almost surely, the
localized expectation converges as `Δt → 0⁺` to
`∑' i : I, g (x i, t) * P.real {ω | X ω = x i ∧ Y ω = t}` if `t ∈ range y` and `0` otherwise. -/
theorem tendsto_integral_Ico_of_countable (hX : Measurable X) (hY : Measurable Y)
    (hg_int : Integrable (fun ω ↦ g (X ω, Y ω)) P) {x : I → ℝ} (hx_inj : Injective x)
    (y : J → ℝ) (hsupp : ∀ᵐ ω ∂P, ∃ i j, X ω = x i ∧ Y ω = y j) (t : ℝ) :
    Tendsto (fun Δt : ℝ ↦
      ∫ ω, (if t ≤ Y ω ∧ Y ω < t + Δt then g (X ω, Y ω) else 0) ∂P)
      (𝓝[>] 0) (𝓝 (@ite _ (∃ j, y j = t) (Classical.propDecidable _)
        (∑' i : I, g (x i, t) * P.real {ω | X ω = x i ∧ Y ω = t}) 0)) := by
  classical
  have hdct : Tendsto (fun Δt : ℝ ↦
      ∫ ω, (if t ≤ Y ω ∧ Y ω < t + Δt then g (X ω, Y ω) else 0) ∂P)
      (𝓝[>] 0) (𝓝 (∫ ω, (if Y ω = t then g (X ω, Y ω) else 0) ∂P)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun ω ↦ ‖g (X ω, Y ω)‖)
      (Eventually.of_forall fun Δt ↦ by
        let s : Set Ω := {ω | t ≤ Y ω ∧ Y ω < t + Δt}
        have hs : MeasurableSet s :=
          (measurableSet_le measurable_const hY).inter (measurableSet_lt hY measurable_const)
        exact (hg_int.aestronglyMeasurable.indicator hs).congr (ae_of_all _ fun ω ↦ by
          by_cases hω : t ≤ Y ω ∧ Y ω < t + Δt <;> simp [s, hω]))
      (Eventually.of_forall fun Δt ↦ Eventually.of_forall fun ω ↦
        by by_cases hω : t ≤ Y ω ∧ Y ω < t + Δt <;> simp [hω])
      hg_int.norm (ae_of_all _ fun ω ↦ tendsto_ite_Ico Y (fun ω ↦ g (X ω, Y ω)) t ω)
  have hlim_eq : ∫ ω, (if Y ω = t then g (X ω, Y ω) else 0) ∂P =
      if ∃ j, y j = t then
        ∑' i : I, g (x i, t) * P.real {ω | X ω = x i ∧ Y ω = t} else 0 := by
    by_cases ht : ∃ j, y j = t
    · rw [ite_eq_left ht]
      let S : Set Ω := {ω | Y ω = t}
      have hS : MeasurableSet S := hY (measurableSet_singleton t)
      let F : Ω → ℝ := fun ω ↦ if Y ω = t then g (X ω, t) else 0
      have hF_eq : (fun ω ↦ if Y ω = t then g (X ω, Y ω) else 0) = F :=
        funext fun ω ↦ by by_cases hω : Y ω = t <;> simp [F, hω]
      have hF_int : Integrable F P := by
        refine hg_int.norm.mono' ?_ (ae_of_all _ fun ω ↦ by by_cases hω : Y ω = t <;> simp [F, hω])
        rw [← hF_eq]
        exact (hg_int.aestronglyMeasurable.indicator hS).congr
          (ae_of_all _ fun ω ↦ by by_cases hω : Y ω = t <;> simp [S, hω])
      have hS_int : ∫ ω, F ω ∂P = ∫ ω in S, F ω ∂P := by
        rw [← integral_indicator hS]
        exact integral_congr_ae (ae_of_all _ fun ω ↦ by by_cases hω : Y ω = t <;> simp [S, F, hω])
      rw [hF_eq, hS_int]
      let A : I → Set Ω := fun i ↦ {ω | X ω = x i ∧ Y ω = t}
      exact (hasSum_setIntegral_of_partition (A := A)
        (fun i ↦ (hX (measurableSet_singleton (x i))).inter hS)
        (fun i₁ i₂ hne ↦ disjoint_left.2 fun _ h1 h2 ↦ hne (hx_inj (h1.1.symm.trans h2.1)))
        (fun _ _ h ↦ h.2) (hsupp.mono fun _ ⟨i, _, hi, _⟩ hω ↦ ⟨i, hi, hω⟩)
        hF_int (fun i ω hω ↦ by simp [F, hω.1, hω.2])).tsum_eq.symm
    · rw [ite_eq_right ht]
      exact integral_eq_zero_of_ae (hsupp.mono fun ω ⟨_, j, _, hj⟩ ↦ by
        simp [show Y ω ≠ t from fun h ↦ ht ⟨j, hj.symm.trans h⟩])
  rwa [hlim_eq] at hdct

/-- **Proposition 4(b)** (`\label{prop-disc-1}`, distributional `1/Δt` limit): For a countable
discrete pair `(X, Y)` and test function `φ : 𝓓((⊤ : Opens ℝ), ℝ)`, the `1/Δt`-normalized
localized expectation against `φ` converges to
`∑' (p : I × J), g (x p.1, y p.2) * P.real {ω | X ω = x p.1 ∧ Y ω = y p.2} * φ (y p.2)`. -/
theorem tendsto_integral_div_mul_testFunction_of_countable [IsProbabilityMeasure P] [Countable J]
    (hX : Measurable X) (hY : Measurable Y) (hg : Measurable g)
    (hg_int : Integrable (fun ω ↦ g (X ω, Y ω)) P) {x : I → ℝ} (hx_inj : Injective x)
    {y : J → ℝ} (hy_inj : Injective y) (hsupp : ∀ᵐ ω ∂P, ∃ i j, X ω = x i ∧ Y ω = y j)
    (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    Tendsto (fun Δt : ℝ ↦
      ∫ t, (∫ ω, (if t ≤ Y ω ∧ Y ω < t + Δt then g (X ω, Y ω) else 0) ∂P) / Δt * φ t)
      (𝓝[>] 0) (𝓝 (∑' p : I × J,
        g (x p.1, y p.2) * P.real {ω | X ω = x p.1 ∧ Y ω = y p.2} * φ (y p.2))) := by
  have h1 := tendsto_integral_div_mul_testFunction hX hY hg hg_int φ
  obtain ⟨C, hC⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  have hprod_int : Integrable (fun ω ↦ g (X ω, Y ω) * φ (Y ω)) P :=
    (hg_int.norm.mul_const (max C 0)).mono'
      ((hg.comp (hX.prodMk hY)).mul (φ.continuous.measurable.comp hY)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left ((hC (Y ω)).trans (le_max_left C 0)) (abs_nonneg _))
  let A : I × J → Set Ω := fun p ↦ {ω | X ω = x p.1 ∧ Y ω = y p.2}
  have hsum := hasSum_setIntegral_of_partition (A := A)
    (fun p ↦ (hX (measurableSet_singleton (x p.1))).inter (hY (measurableSet_singleton (y p.2))))
    (fun p₁ p₂ hne ↦ disjoint_left.2 fun _ h1 h2 ↦
      hne (Prod.ext (hx_inj (h1.1.symm.trans h2.1)) (hy_inj (h1.2.symm.trans h2.2))))
    (fun _ ↦ subset_univ _) (hsupp.mono fun _ ⟨i, j, hi, hj⟩ _ ↦ ⟨(i, j), hi, hj⟩)
    hprod_int (c := fun p ↦ g (x p.1, y p.2) * φ (y p.2))
    (fun p ω hω ↦ by simp [hω.1, hω.2])
  rw [setIntegral_univ] at hsum
  have htsum : ∫ ω, g (X ω, Y ω) * φ (Y ω) ∂P =
      ∑' p : I × J, g (x p.1, y p.2) * P.real {ω | X ω = x p.1 ∧ Y ω = y p.2} * φ (y p.2) := by
    rw [← hsum.tsum_eq]; exact tsum_congr fun p ↦ by ring
  rwa [htsum] at h1

end DiscreteJoint

/-! ### Propositions 5 (`\label{prop-3}`), 6 (`\label{prop-cont-2}`), 7 (`\label{prop-disc-2}`) -/

section MarginalLocalization

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ}

/-- **Proposition 5** (`\label{prop-3}`): Specialization `g = 1` of Theorem 1. -/
theorem tendsto_measureReal_div_mul_testFunction (hY : Measurable Y)
    (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    Tendsto (fun Δt : ℝ ↦ ∫ t, P.real {ω | t ≤ Y ω ∧ Y ω < t + Δt} / Δt * φ t)
      (𝓝[>] 0) (𝓝 (∫ ω, φ (Y ω) ∂P)) := by
  have h1 := tendsto_integral_div_mul_testFunction (P := P) hY hY (g := fun _ ↦ (1 : ℝ))
    measurable_const (integrable_const (1 : ℝ)) φ
  simpa only [one_mul, integral_ite_one_eq_measureReal hY] using h1

/-- **Proposition 6 (continuity points)** (`\label{prop-cont-2}`): Pointwise `1/Δt`-normalized
interval probability limit at a continuity point `t` of the density `fY`. -/
theorem tendsto_measureReal_Ico_div_of_continuousAt_withDensity (hY : Measurable Y)
    {fY : ℝ → ℝ} (hfYm : Measurable fY) (hfYnn : 0 ≤ᵐ[volume] fY)
    (hYmap : P.map Y = volume.withDensity (fun t ↦ ENNReal.ofReal (fY t)))
    {t : ℝ} (hcont : ContinuousAt fY t) :
    Tendsto (fun Δt : ℝ ↦ P.real {ω | t ≤ Y ω ∧ Y ω < t + Δt} / Δt)
      (𝓝[>] 0) (𝓝 (fY t)) :=
  tendsto_measureReal_Ico_div_of_hasDerivAt_cdf hY hYmap
    (TauCeti.Probability.hasDerivAt_cdf_of_eq_withDensity hYmap hfYm.aemeasurable hfYnn hcont)

/-- **Proposition 6 (almost everywhere)** (`\label{prop-cont-2}`): Lebesgue-a.e. `1/Δt`-normalized
interval probability limit under density `fY`. -/
theorem ae_tendsto_measureReal_Ico_div_of_withDensity (hY : Measurable Y)
    {fY : ℝ → ℝ} (hfYm : Measurable fY) (hfYnn : 0 ≤ᵐ[volume] fY)
    (hYmap : P.map Y = volume.withDensity (fun t ↦ ENNReal.ofReal (fY t))) :
    ∀ᵐ t ∂volume, Tendsto (fun Δt : ℝ ↦ P.real {ω | t ≤ Y ω ∧ Y ω < t + Δt} / Δt)
      (𝓝[>] 0) (𝓝 (fY t)) := by
  filter_upwards [TauCeti.Probability.ae_hasDerivAt_cdf_of_eq_withDensity
    hYmap hfYm.aemeasurable hfYnn] with t ht
  exact tendsto_measureReal_Ico_div_of_hasDerivAt_cdf hY hYmap ht

/-- **Proposition 7(a)** (`\label{prop-disc-2}`, repaired pointwise discrete limit without `1/Δt`):
`P.real {ω | t ≤ Y ω ∧ Y ω < t + Δt}` converges as `Δt → 0⁺` to `P.real {ω | Y ω = t}` if
`t ∈ range y`, and `0` otherwise. -/
theorem tendsto_measureReal_Ico_of_countable {J : Type*}
    (hY : Measurable Y) (y : J → ℝ) (hsupp : ∀ᵐ ω ∂P, ∃ j, Y ω = y j) (t : ℝ) :
    Tendsto (fun Δt : ℝ ↦ P.real {ω | t ≤ Y ω ∧ Y ω < t + Δt}) (𝓝[>] 0)
      (𝓝 (@ite _ (∃ j, y j = t) (Classical.propDecidable _) (P.real {ω | Y ω = t}) 0)) := by
  classical
  have hdct : Tendsto (fun Δt : ℝ ↦ P.real {ω | t ≤ Y ω ∧ Y ω < t + Δt})
      (𝓝[>] 0) (𝓝 (P.real {ω | Y ω = t})) := by
    have h0 := tendsto_integral_filter_of_dominated_convergence (μ := P) (fun _ : Ω ↦ (1 : ℝ))
      (Eventually.of_forall fun Δt ↦ by
        let s : Set Ω := {ω | t ≤ Y ω ∧ Y ω < t + Δt}
        have hs : MeasurableSet s :=
          (measurableSet_le measurable_const hY).inter (measurableSet_lt hY measurable_const)
        exact ((integrable_const (1 : ℝ)).aestronglyMeasurable.indicator hs).congr
          (ae_of_all _ fun ω ↦ by by_cases hω : t ≤ Y ω ∧ Y ω < t + Δt <;> simp [s, hω]))
      (Eventually.of_forall fun Δt ↦ Eventually.of_forall fun ω ↦ by
        by_cases hω : t ≤ Y ω ∧ Y ω < t + Δt <;> simp [hω])
      (integrable_const (1 : ℝ)) (ae_of_all _ fun ω ↦ tendsto_ite_Ico Y (fun _ ↦ (1 : ℝ)) t ω)
    simp only [integral_ite_one_eq_measureReal hY] at h0
    have hS : MeasurableSet {ω | Y ω = t} := hY (measurableSet_singleton t)
    have hlim2 : ∫ ω, (if Y ω = t then (1 : ℝ) else 0) ∂P = P.real {ω | Y ω = t} := by
      rw [← integral_indicator_one hS]
      exact integral_congr_ae (ae_of_all _ fun ω ↦ by by_cases hω : Y ω = t <;> simp [hω])
    rwa [hlim2] at h0
  by_cases ht : ∃ j, y j = t
  · simpa only [ite_eq_left ht] using hdct
  · have hnull : P {ω | Y ω = t} = 0 := measure_eq_zero_iff_ae_notMem.2
      (hsupp.mono fun _ ⟨j, hj⟩ hω ↦ ht ⟨j, hj.symm.trans hω⟩)
    have hnullr : P.real {ω | Y ω = t} = 0 := by rw [measureReal_def, hnull, ENNReal.toReal_zero]
    simpa only [ite_eq_right ht, hnullr] using hdct

/-- **Proposition 7(b)** (`\label{prop-disc-2}`, distributional `1/Δt` limit): For countable
discrete `Y` (with `Injective y`) and `φ : 𝓓((⊤ : Opens ℝ), ℝ)`, the `1/Δt`-normalized interval
probabilities against `φ` converge to `∑' j : J, P.real {ω | Y ω = y j} * φ (y j)`. -/
theorem tendsto_measureReal_div_mul_testFunction_of_countable {J : Type*} [Countable J]
    (hY : Measurable Y) {y : J → ℝ} (hy_inj : Injective y)
    (hsupp : ∀ᵐ ω ∂P, ∃ j, Y ω = y j) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    Tendsto (fun Δt : ℝ ↦ ∫ t, P.real {ω | t ≤ Y ω ∧ Y ω < t + Δt} / Δt * φ t)
      (𝓝[>] 0) (𝓝 (∑' j : J, P.real {ω | Y ω = y j} * φ (y j))) := by
  have h1 := tendsto_measureReal_div_mul_testFunction (P := P) (Y := Y) hY φ
  obtain ⟨C, hC⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  have hφ_int : Integrable (fun ω ↦ φ (Y ω)) P :=
    Integrable.of_bound (φ.continuous.measurable.comp hY).aestronglyMeasurable (max C 0)
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact (hC (Y ω)).trans (le_max_left C 0))
  have hsum := hasSum_setIntegral_of_partition (A := fun j ↦ {ω | Y ω = y j})
    (fun j ↦ hY (measurableSet_singleton (y j)))
    (fun j₁ j₂ hne ↦ disjoint_left.2 fun _ h1 h2 ↦ hne (hy_inj (h1.symm.trans h2)))
    (fun _ ↦ subset_univ _) (hsupp.mono fun _ ⟨j, hj⟩ _ ↦ ⟨j, hj⟩) hφ_int
    (c := fun j ↦ φ (y j)) (fun j ω (hyω : Y ω = y j) ↦ by simp [hyω])
  rw [setIntegral_univ] at hsum
  have htsum : ∫ ω, φ (Y ω) ∂P = ∑' j : J, P.real {ω | Y ω = y j} * φ (y j) := by
    rw [← hsum.tsum_eq]; exact tsum_congr fun j ↦ mul_comm _ _
  rwa [htsum] at h1

end MarginalLocalization

/-! ### Subsections 3.1, 3.2, 3.3: Substitution principles -/

section SubstitutionPrinciples

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ}

private lemma integral_mul_div_eq (g fXY : ℝ × ℝ → ℝ) (t c : ℝ) :
    (∫ x : ℝ, g (x, t) * fXY (x, t)) / c = ∫ x : ℝ, g (x, t) * (fXY (x, t) / c) := by
  rw [← integral_div]; exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)

/-- **Subsection 3.1 (continuous, continuity points)** (`\label{Substitution_principle}`):
Conditional expectation limit of `g(X, Y)` given `t ≤ Y < t + Δt` at continuity points. -/
theorem tendsto_cond_integral_Ico_of_continuousAt_withDensity
    (hX : Measurable X) (hY : Measurable Y)
    {g fXY : ℝ × ℝ → ℝ} (hg : Measurable g) (hg_int : Integrable (fun ω ↦ g (X ω, Y ω)) P)
    (hfXYm : Measurable fXY) (hfXYnn : 0 ≤ᵐ[(volume : Measure (ℝ × ℝ))] fXY)
    (hjoint : P.map (fun ω ↦ (X ω, Y ω)) =
      (volume.prod volume).withDensity (fun p ↦ ENNReal.ofReal (fXY p)))
    {fY : ℝ → ℝ} (hfYm : Measurable fY) (hfYnn : 0 ≤ᵐ[volume] fY)
    (hYmap : P.map Y = volume.withDensity (fun t ↦ ENNReal.ofReal (fY t)))
    {t : ℝ} (hcont_num : ContinuousAt (fun y : ℝ ↦ ∫ x : ℝ, g (x, y) * fXY (x, y)) t)
    (hcont_den : ContinuousAt fY t) (hfY_pos : 0 < fY t) :
    Tendsto (fun Δt : ℝ ↦ ∫ ω, g (X ω, Y ω) ∂(P[| {ω | t ≤ Y ω ∧ Y ω < t + Δt}]))
      (𝓝[>] 0) (𝓝 (∫ x : ℝ, g (x, t) * (fXY (x, t) / fY t))) := by
  rw [← integral_mul_div_eq g fXY t (fY t)]
  exact tendsto_cond_integral_of_div_tendsto hY hfY_pos
    (tendsto_integral_Ico_div_of_continuousAt_withDensity
      hX hY hg hg_int hfXYm hfXYnn hjoint hcont_num)
    (tendsto_measureReal_Ico_div_of_continuousAt_withDensity hY hfYm hfYnn hYmap hcont_den)

/-- **Subsection 3.1 (continuous, almost everywhere)** (`\label{Substitution_principle}`):
Lebesgue-a.e. conditional expectation limit of `g(X, Y)` given `t ≤ Y < t + Δt` for `0 < fY t`. -/
theorem ae_tendsto_cond_integral_Ico_of_withDensity (hX : Measurable X) (hY : Measurable Y)
    {g fXY : ℝ × ℝ → ℝ} (hg : Measurable g) (hg_int : Integrable (fun ω ↦ g (X ω, Y ω)) P)
    (hfXYm : Measurable fXY) (hfXYnn : 0 ≤ᵐ[(volume : Measure (ℝ × ℝ))] fXY)
    (hjoint : P.map (fun ω ↦ (X ω, Y ω)) =
      (volume.prod volume).withDensity (fun p ↦ ENNReal.ofReal (fXY p)))
    {fY : ℝ → ℝ} (hfYm : Measurable fY) (hfYnn : 0 ≤ᵐ[volume] fY)
    (hYmap : P.map Y = volume.withDensity (fun t ↦ ENNReal.ofReal (fY t))) :
    ∀ᵐ t ∂volume, 0 < fY t →
      Tendsto (fun Δt : ℝ ↦ ∫ ω, g (X ω, Y ω) ∂(P[| {ω | t ≤ Y ω ∧ Y ω < t + Δt}]))
        (𝓝[>] 0) (𝓝 (∫ x : ℝ, g (x, t) * (fXY (x, t) / fY t))) := by
  filter_upwards [ae_tendsto_integral_Ico_div_of_withDensity hX hY hg hg_int hfXYm hfXYnn hjoint,
    ae_tendsto_measureReal_Ico_div_of_withDensity hY hfYm hfYnn hYmap] with t ht_num ht_den hfY_pos
  rw [← integral_mul_div_eq g fXY t (fY t)]
  exact tendsto_cond_integral_of_div_tendsto hY hfY_pos ht_num ht_den

/-- **Subsection 3.1 (discrete)** (`\label{Substitution_principle}`): Discrete conditional
expectation limit of `g(X, Y)` given `t ≤ Y < t + Δt` when `0 < P.real {ω | Y ω = t}`. -/
theorem tendsto_cond_integral_Ico_of_countable {I J : Type*} [Countable I]
    (hX : Measurable X) (hY : Measurable Y)
    {g : ℝ × ℝ → ℝ} (hg_int : Integrable (fun ω ↦ g (X ω, Y ω)) P)
    {x : I → ℝ} (hx_inj : Injective x) (y : J → ℝ)
    (hsupp : ∀ᵐ ω ∂P, ∃ i j, X ω = x i ∧ Y ω = y j)
    {t : ℝ} (hY_pos : 0 < P.real {ω | Y ω = t}) :
    Tendsto (fun Δt : ℝ ↦ ∫ ω, g (X ω, Y ω) ∂(P[| {ω | t ≤ Y ω ∧ Y ω < t + Δt}]))
      (𝓝[>] 0) (𝓝 (∑' i : I,
        g (x i, t) * (P.real {ω | X ω = x i ∧ Y ω = t} / P.real {ω | Y ω = t}))) := by
  classical
  have hy_exists : ∃ j, y j = t := by
    by_contra hno
    have hnull : P {ω | Y ω = t} = 0 := measure_eq_zero_iff_ae_notMem.2
      (hsupp.mono fun _ ⟨_, j, _, hj⟩ hω ↦ hno ⟨j, hj.symm.trans hω⟩)
    exact hY_pos.ne' (by rw [measureReal_def, hnull, ENNReal.toReal_zero])
  have hnum := tendsto_integral_Ico_of_countable hX hY hg_int hx_inj y hsupp t
  have hden := tendsto_measureReal_Ico_of_countable (P := P) (Y := Y) hY y
    (hsupp.mono fun _ ⟨_, j, _, hj⟩ ↦ ⟨j, hj⟩) t
  rw [ite_eq_left hy_exists] at hnum hden
  have hlim_eq : (∑' i : I, g (x i, t) * P.real {ω | X ω = x i ∧ Y ω = t}) /
      P.real {ω | Y ω = t} =
      ∑' i : I, g (x i, t) * (P.real {ω | X ω = x i ∧ Y ω = t} / P.real {ω | Y ω = t}) := by
    rw [← tsum_div_const]; exact tsum_congr fun i ↦ mul_div_assoc _ _ _
  rw [← hlim_eq]
  exact tendsto_cond_integral_of_tendsto hY hY_pos hnum hden

private lemma integrable_pair_indicator (hX : Measurable X) (hY : Measurable Y)
    {B : Set (ℝ × ℝ)} (hB : MeasurableSet B) :
    Measurable (B.indicator (1 : ℝ × ℝ → ℝ)) ∧
      Integrable (fun ω ↦ B.indicator (1 : ℝ × ℝ → ℝ) (X ω, Y ω)) P :=
  ⟨measurable_const.indicator hB,
    Integrable.of_bound ((measurable_const.indicator hB).comp (hX.prodMk hY)).aestronglyMeasurable
      1 (ae_of_all _ fun ω ↦ by by_cases hω : (X ω, Y ω) ∈ B <;> simp [hω])⟩

omit [IsProbabilityMeasure P] in
private lemma cond_real_pair_mem_eq_integral (hX : Measurable X) (hY : Measurable Y)
    {B : Set (ℝ × ℝ)} (hB : MeasurableSet B) (s : Set Ω) :
    (P[| s]).real {ω | (X ω, Y ω) ∈ B} =
      ∫ ω, B.indicator (1 : ℝ × ℝ → ℝ) (X ω, Y ω) ∂(P[| s]) := by
  have hm : MeasurableSet {ω | (X ω, Y ω) ∈ B} := hB.preimage (hX.prodMk hY)
  rw [← integral_indicator_one hm]
  exact integral_congr_ae (ae_of_all _ fun ω ↦ by by_cases hω : (X ω, Y ω) ∈ B <;> simp [hω])

private lemma integral_indicator_mul_eq_setIntegral {fXY : ℝ × ℝ → ℝ}
    {B : Set (ℝ × ℝ)} (hB : MeasurableSet B) (t c : ℝ) :
    (∫ x : ℝ, B.indicator (1 : ℝ × ℝ → ℝ) (x, t) * (fXY (x, t) / c)) =
      ∫ x in {x : ℝ | (x, t) ∈ B}, fXY (x, t) / c := by
  have hBt : MeasurableSet {x : ℝ | (x, t) ∈ B} := hB.preimage measurable_prodMk_right
  rw [← integral_indicator hBt]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by by_cases hx : (x, t) ∈ B <;> simp [hx])

/-- **Subsection 3.2 (continuous, continuity points)** (`\label{Substitution_principle_law}`):
Conditional law limit for `(X, Y) ∈ B` at continuity points. -/
theorem tendsto_cond_real_Ico_of_continuousAt_withDensity (hX : Measurable X) (hY : Measurable Y)
    {fXY : ℝ × ℝ → ℝ} (hfXYm : Measurable fXY) (hfXYnn : 0 ≤ᵐ[(volume : Measure (ℝ × ℝ))] fXY)
    (hjoint : P.map (fun ω ↦ (X ω, Y ω)) =
      (volume.prod volume).withDensity (fun p ↦ ENNReal.ofReal (fXY p)))
    {fY : ℝ → ℝ} (hfYm : Measurable fY) (hfYnn : 0 ≤ᵐ[volume] fY)
    (hYmap : P.map Y = volume.withDensity (fun t ↦ ENNReal.ofReal (fY t)))
    {B : Set (ℝ × ℝ)} (hB : MeasurableSet B) {t : ℝ}
    (hcont_num : ContinuousAt
      (fun y : ℝ ↦ ∫ x : ℝ, B.indicator (1 : ℝ × ℝ → ℝ) (x, y) * fXY (x, y)) t)
    (hcont_den : ContinuousAt fY t) (hfY_pos : 0 < fY t) :
    Tendsto (fun Δt : ℝ ↦ (P[| {ω | t ≤ Y ω ∧ Y ω < t + Δt}]).real {ω | (X ω, Y ω) ∈ B})
      (𝓝[>] 0) (𝓝 (∫ x in {x : ℝ | (x, t) ∈ B}, fXY (x, t) / fY t)) := by
  obtain ⟨hg, hg_int⟩ := integrable_pair_indicator (P := P) hX hY hB
  have h1 := tendsto_cond_integral_Ico_of_continuousAt_withDensity hX hY hg hg_int
    hfXYm hfXYnn hjoint hfYm hfYnn hYmap hcont_num hcont_den hfY_pos
  simp_rw [← cond_real_pair_mem_eq_integral hX hY hB] at h1
  rwa [integral_indicator_mul_eq_setIntegral hB] at h1

/-- **Subsection 3.2 (continuous, almost everywhere)** (`\label{Substitution_principle_law}`):
Lebesgue-a.e. conditional law limit for `(X, Y) ∈ B` where `0 < fY t`. -/
theorem ae_tendsto_cond_real_Ico_of_withDensity (hX : Measurable X) (hY : Measurable Y)
    {fXY : ℝ × ℝ → ℝ} (hfXYm : Measurable fXY) (hfXYnn : 0 ≤ᵐ[(volume : Measure (ℝ × ℝ))] fXY)
    (hjoint : P.map (fun ω ↦ (X ω, Y ω)) =
      (volume.prod volume).withDensity (fun p ↦ ENNReal.ofReal (fXY p)))
    {fY : ℝ → ℝ} (hfYm : Measurable fY) (hfYnn : 0 ≤ᵐ[volume] fY)
    (hYmap : P.map Y = volume.withDensity (fun t ↦ ENNReal.ofReal (fY t)))
    {B : Set (ℝ × ℝ)} (hB : MeasurableSet B) :
    ∀ᵐ t ∂volume, 0 < fY t →
      Tendsto (fun Δt : ℝ ↦ (P[| {ω | t ≤ Y ω ∧ Y ω < t + Δt}]).real {ω | (X ω, Y ω) ∈ B})
        (𝓝[>] 0) (𝓝 (∫ x in {x : ℝ | (x, t) ∈ B}, fXY (x, t) / fY t)) := by
  obtain ⟨hg, hg_int⟩ := integrable_pair_indicator (P := P) hX hY hB
  filter_upwards [ae_tendsto_cond_integral_Ico_of_withDensity hX hY hg hg_int
    hfXYm hfXYnn hjoint hfYm hfYnn hYmap] with t ht hfY_pos
  have h1 := ht hfY_pos
  simp_rw [← cond_real_pair_mem_eq_integral hX hY hB] at h1
  rwa [integral_indicator_mul_eq_setIntegral hB] at h1

/-- **Subsection 3.2 (discrete)** (`\label{Substitution_principle_law}`): Discrete conditional
law limit for `(X, Y) ∈ B` when `0 < P.real {ω | Y ω = t}`. -/
theorem tendsto_cond_real_Ico_of_countable {I J : Type*} [Countable I]
    (hX : Measurable X) (hY : Measurable Y) {x : I → ℝ} (hx_inj : Injective x) (y : J → ℝ)
    (hsupp : ∀ᵐ ω ∂P, ∃ i j, X ω = x i ∧ Y ω = y j)
    {B : Set (ℝ × ℝ)} (hB : MeasurableSet B) {t : ℝ} (hY_pos : 0 < P.real {ω | Y ω = t}) :
    Tendsto (fun Δt : ℝ ↦ (P[| {ω | t ≤ Y ω ∧ Y ω < t + Δt}]).real {ω | (X ω, Y ω) ∈ B})
      (𝓝[>] 0) (𝓝 (∑' i : I,
        @ite _ (x i ∈ {x : ℝ | (x, t) ∈ B}) (Classical.propDecidable _)
          (P.real {ω | X ω = x i ∧ Y ω = t} / P.real {ω | Y ω = t}) 0)) := by
  classical
  obtain ⟨_, hg_int⟩ := integrable_pair_indicator (P := P) hX hY hB
  have h1 := tendsto_cond_integral_Ico_of_countable hX hY hg_int hx_inj y hsupp hY_pos
  simp_rw [← cond_real_pair_mem_eq_integral hX hY hB] at h1
  have hsum_eq : (∑' i : I, B.indicator (1 : ℝ × ℝ → ℝ) (x i, t) *
      (P.real {ω | X ω = x i ∧ Y ω = t} / P.real {ω | Y ω = t})) =
      ∑' i : I, if x i ∈ {x : ℝ | (x, t) ∈ B} then
        P.real {ω | X ω = x i ∧ Y ω = t} / P.real {ω | Y ω = t} else 0 :=
    tsum_congr fun i ↦ by by_cases hi : (x i, t) ∈ B <;> simp [hi]
  rwa [hsum_eq] at h1

/-- **Subsection 3.3 (continuous, continuity points)**: Univariate specialization to `g (X ω)`. -/
theorem tendsto_cond_integral_comp_fst_Ico_of_continuousAt_withDensity
    (hX : Measurable X) (hY : Measurable Y) {g : ℝ → ℝ} (hg : Measurable g)
    (hg_int : Integrable (fun ω ↦ g (X ω)) P)
    {fXY : ℝ × ℝ → ℝ} (hfXYm : Measurable fXY) (hfXYnn : 0 ≤ᵐ[(volume : Measure (ℝ × ℝ))] fXY)
    (hjoint : P.map (fun ω ↦ (X ω, Y ω)) =
      (volume.prod volume).withDensity (fun p ↦ ENNReal.ofReal (fXY p)))
    {fY : ℝ → ℝ} (hfYm : Measurable fY) (hfYnn : 0 ≤ᵐ[volume] fY)
    (hYmap : P.map Y = volume.withDensity (fun t ↦ ENNReal.ofReal (fY t)))
    {t : ℝ} (hcont_num : ContinuousAt (fun y : ℝ ↦ ∫ x : ℝ, g x * fXY (x, y)) t)
    (hcont_den : ContinuousAt fY t) (hfY_pos : 0 < fY t) :
    Tendsto (fun Δt : ℝ ↦ ∫ ω, g (X ω) ∂(P[| {ω | t ≤ Y ω ∧ Y ω < t + Δt}]))
      (𝓝[>] 0) (𝓝 (∫ x : ℝ, g x * (fXY (x, t) / fY t))) :=
  tendsto_cond_integral_Ico_of_continuousAt_withDensity hX hY (hg.comp measurable_fst) hg_int
    hfXYm hfXYnn hjoint hfYm hfYnn hYmap hcont_num hcont_den hfY_pos

/-- **Subsection 3.3 (continuous, almost everywhere)**: A.e. univariate specialization to
`g (X ω)`. -/
theorem ae_tendsto_cond_integral_comp_fst_Ico_of_withDensity
    (hX : Measurable X) (hY : Measurable Y) {g : ℝ → ℝ} (hg : Measurable g)
    (hg_int : Integrable (fun ω ↦ g (X ω)) P)
    {fXY : ℝ × ℝ → ℝ} (hfXYm : Measurable fXY) (hfXYnn : 0 ≤ᵐ[(volume : Measure (ℝ × ℝ))] fXY)
    (hjoint : P.map (fun ω ↦ (X ω, Y ω)) =
      (volume.prod volume).withDensity (fun p ↦ ENNReal.ofReal (fXY p)))
    {fY : ℝ → ℝ} (hfYm : Measurable fY) (hfYnn : 0 ≤ᵐ[volume] fY)
    (hYmap : P.map Y = volume.withDensity (fun t ↦ ENNReal.ofReal (fY t))) :
    ∀ᵐ t ∂volume, 0 < fY t →
      Tendsto (fun Δt : ℝ ↦ ∫ ω, g (X ω) ∂(P[| {ω | t ≤ Y ω ∧ Y ω < t + Δt}]))
        (𝓝[>] 0) (𝓝 (∫ x : ℝ, g x * (fXY (x, t) / fY t))) :=
  ae_tendsto_cond_integral_Ico_of_withDensity hX hY (hg.comp measurable_fst) hg_int
    hfXYm hfXYnn hjoint hfYm hfYnn hYmap

/-- **Subsection 3.3 (discrete)**: Discrete univariate specialization to `g (X ω)`. -/
theorem tendsto_cond_integral_comp_fst_Ico_of_countable {I J : Type*} [Countable I]
    (hX : Measurable X) (hY : Measurable Y)
    {g : ℝ → ℝ} (hg_int : Integrable (fun ω ↦ g (X ω)) P)
    {x : I → ℝ} (hx_inj : Injective x) (y : J → ℝ)
    (hsupp : ∀ᵐ ω ∂P, ∃ i j, X ω = x i ∧ Y ω = y j)
    {t : ℝ} (hY_pos : 0 < P.real {ω | Y ω = t}) :
    Tendsto (fun Δt : ℝ ↦ ∫ ω, g (X ω) ∂(P[| {ω | t ≤ Y ω ∧ Y ω < t + Δt}]))
      (𝓝[>] 0) (𝓝 (∑' i : I,
        g (x i) * (P.real {ω | X ω = x i ∧ Y ω = t} / P.real {ω | Y ω = t}))) :=
  tendsto_cond_integral_Ico_of_countable hX hY (g := fun p : ℝ × ℝ ↦ g p.1)
    hg_int hx_inj y hsupp hY_pos

end SubstitutionPrinciples

/-! ### Subsection 3.4 (`\label{The risk function}`): Hazard function -/

section HazardRate

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ}

/-- **Subsection 3.4 (continuous hazard rate, continuity points)** (`\label{The risk function}`):
Conditional hazard quotient limit at continuity points of `fY` where `0 < 1 - cdf (P.map Y) t`. -/
theorem tendsto_hazard_Ico_div_of_continuousAt_withDensity (hY : Measurable Y)
    {fY : ℝ → ℝ} (hfYm : Measurable fY) (hfYnn : 0 ≤ᵐ[volume] fY)
    (hYmap : P.map Y = volume.withDensity (fun t ↦ ENNReal.ofReal (fY t)))
    {t : ℝ} (hcont : ContinuousAt fY t) (hS_pos : 0 < 1 - cdf (P.map Y) t) :
    Tendsto (fun Δt : ℝ ↦
      ((P[| {ω | t ≤ Y ω}]).real {ω | t ≤ Y ω ∧ Y ω < t + Δt}) / Δt)
      (𝓝[>] 0) (𝓝 (fY t / (1 - cdf (P.map Y) t))) :=
  tendsto_hazard_Ico_div_of_tendsto hY hYmap hS_pos
    (tendsto_measureReal_Ico_div_of_continuousAt_withDensity hY hfYm hfYnn hYmap hcont)

/-- **Subsection 3.4 (continuous hazard rate, almost everywhere)** (`\label{The risk function}`):
Lebesgue-a.e. conditional hazard quotient limit where `0 < 1 - cdf (P.map Y) t`. -/
theorem ae_tendsto_hazard_Ico_div_of_withDensity (hY : Measurable Y)
    {fY : ℝ → ℝ} (hfYm : Measurable fY) (hfYnn : 0 ≤ᵐ[volume] fY)
    (hYmap : P.map Y = volume.withDensity (fun t ↦ ENNReal.ofReal (fY t))) :
    ∀ᵐ t ∂volume, 0 < 1 - cdf (P.map Y) t →
      Tendsto (fun Δt : ℝ ↦
        ((P[| {ω | t ≤ Y ω}]).real {ω | t ≤ Y ω ∧ Y ω < t + Δt}) / Δt)
        (𝓝[>] 0) (𝓝 (fY t / (1 - cdf (P.map Y) t))) := by
  filter_upwards [ae_tendsto_measureReal_Ico_div_of_withDensity hY hfYm hfYnn hYmap]
    with t ht hS_pos
  exact tendsto_hazard_Ico_div_of_tendsto hY hYmap hS_pos ht

/-- **Nonnegative-lifetime survival reconstruction from the hazard rate**: When `0 ≤ᵐ[P] Y` and
`P.map Y` has density `fY`, `1 - cdf (P.map Y) t = exp (-∫ s in 0..t, fY s / (1 - cdf (P.map Y) s))`
whenever `cdf (P.map Y) t < 1`. -/
theorem one_sub_cdf_eq_exp_neg_integral_hazard_of_nonneg (hY : Measurable Y)
    (hY_nonneg : 0 ≤ᵐ[P] Y) {fY : ℝ → ℝ} (hfYm : Measurable fY) (hfYnn : 0 ≤ᵐ[volume] fY)
    (hYmap : P.map Y = volume.withDensity (fun t ↦ ENNReal.ofReal (fY t)))
    {t : ℝ} (hSt : cdf (P.map Y) t < 1) :
    1 - cdf (P.map Y) t =
      Real.exp (-∫ s in (0 : ℝ)..t, fY s / (1 - cdf (P.map Y) s)) := by
  have h0 : (P.map Y) (Iio 0) = 0 := by
    rw [Measure.map_apply hY measurableSet_Iio]
    exact measure_eq_zero_iff_ae_notMem.2 (hY_nonneg.mono fun _ h ↦ not_lt.2 h)
  exact TauCeti.Probability.one_sub_cdf_eq_exp_neg_integral_of_eq_withDensity
    hYmap hfYm.aemeasurable hfYnn h0 hSt

/-- **Subsection 3.4 (discrete hazard rate, repaired without `1/Δt`)**
(`\label{The risk function}`): Repaired discrete hazard probability limit when
`0 < P.real {ω | t ≤ Y ω}`. -/
theorem tendsto_hazard_Ico_of_countable {J : Type*} (hY : Measurable Y) (y : J → ℝ)
    (hsupp : ∀ᵐ ω ∂P, ∃ j, Y ω = y j) {t : ℝ} (hsurv_pos : 0 < P.real {ω | t ≤ Y ω}) :
    Tendsto (fun Δt : ℝ ↦ (P[| {ω | t ≤ Y ω}]).real {ω | t ≤ Y ω ∧ Y ω < t + Δt})
      (𝓝[>] 0) (𝓝 ((@ite _ (∃ j, y j = t) (Classical.propDecidable _)
        (P.real {ω | Y ω = t}) 0) / (P.real {ω | Y ω = t} + (1 - cdf (P.map Y) t)))) := by
  have hIci := measureReal_Ici_eq_add_one_sub_cdf (P := P) hY t
  have hpos : P.real {ω | Y ω = t} + (1 - cdf (P.map Y) t) ≠ 0 := (hIci ▸ hsurv_pos).ne'
  refine ((tendsto_measureReal_Ico_of_countable (P := P) (Y := Y) hY y hsupp t).div
    tendsto_const_nhds hpos).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with Δt _
  rw [Pi.div_apply, cond_Ici_real_Ico_eq_div hY t Δt, hIci]

end HazardRate

/-! ### Subsection 3.5: Improper distributions and cure-rate mixture times -/

section ImproperDistribution

/-- **Berkson–Gage cure-rate mixture lifetime** (Subsection 3.5): Equals `⊤` when `B ω = 1`
and `(Z ω : EReal)` otherwise. -/
def cureMixtureTime {Ω : Type*} (B : Ω → ℕ) (Z : Ω → ℝ) (ω : Ω) : EReal :=
  if B ω = 1 then ⊤ else (Z ω : EReal)

/-- Definitional unfolding of `ProbabilityTheory.cureMixtureTime`. -/
theorem cureMixtureTime_def {Ω : Type*} (B : Ω → ℕ) (Z : Ω → ℝ) (ω : Ω) :
    cureMixtureTime B Z ω = if B ω = 1 then ⊤ else (Z ω : EReal) := rfl

/-- Evaluation of `ProbabilityTheory.cureMixtureTime` when `B ω = 1`. -/
@[simp]
theorem cureMixtureTime_eq_top_of_eq_one {Ω : Type*} (B : Ω → ℕ) (Z : Ω → ℝ) {ω : Ω}
    (h : B ω = 1) : cureMixtureTime B Z ω = ⊤ := ite_eq_left h

/-- Evaluation of `ProbabilityTheory.cureMixtureTime` when `B ω ≠ 1`. -/
@[simp]
theorem cureMixtureTime_eq_coe_of_ne_one {Ω : Type*} (B : Ω → ℕ) (Z : Ω → ℝ) {ω : Ω}
    (h : B ω ≠ 1) : cureMixtureTime B Z ω = (Z ω : EReal) := ite_eq_right h

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : Ω → ℕ} {Z : Ω → ℝ}

/-- `ProbabilityTheory.cureMixtureTime` is a.e. measurable when `B` and `Z` are a.e. measurable. -/
theorem aemeasurable_cureMixtureTime (hB : AEMeasurable B P) (hZ : AEMeasurable Z P) :
    AEMeasurable (cureMixtureTime B Z) P := by
  let B' := hB.mk B
  let Z' := hZ.mk Z
  refine ⟨fun ω ↦ if B' ω = 1 then (⊤ : EReal) else (Z' ω : EReal),
    Measurable.ite (hB.measurable_mk (measurableSet_singleton 1)) measurable_const
      hZ.measurable_mk.coe_real_ereal, ?_⟩
  filter_upwards [hB.ae_eq_mk, hZ.ae_eq_mk] with ω hBω hZω
  simp [cureMixtureTime_def, B', Z', hBω, hZω]

/-- If `0 ≤ᵐ[P] Z`, then `0 ≤ᵐ[P] cureMixtureTime B Z`. -/
theorem cureMixtureTime_nonneg_ae (hZ : 0 ≤ᵐ[P] Z) :
    ∀ᵐ ω ∂P, (0 : EReal) ≤ cureMixtureTime B Z ω := by
  filter_upwards [hZ] with ω hω
  by_cases hBω : B ω = 1
  · simp [cureMixtureTime_eq_top_of_eq_one _ _ hBω]
  · rw [cureMixtureTime_eq_coe_of_ne_one _ _ hBω]; exact EReal.coe_nonneg.2 hω

/-- The cure fraction `P.real {ω | cureMixtureTime B Z ω = ⊤}` equals `p`. -/
theorem measureReal_cureMixtureTime_eq_top (Z : Ω → ℝ) {p : unitInterval}
    (hB : HasLaw B Ber((1 : ℕ), 0, p) P) :
    P.real {ω | cureMixtureTime B Z ω = ⊤} = (p : ℝ) := by
  have heq : {ω | cureMixtureTime B Z ω = ⊤} = B ⁻¹' {1} := by
    ext ω; by_cases hBω : B ω = 1 <;> simp [cureMixtureTime_def, hBω, EReal.coe_ne_top]
  rw [heq, ← map_measureReal_apply_of_aemeasurable hB.aemeasurable (measurableSet_singleton 1),
    hB.map_eq, bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton 1) rfl
      (by decide)]

private lemma bernoulli_eq_zero_or_one_ae {p : unitInterval} (hB : HasLaw B Ber((1 : ℕ), 0, p) P) :
    ∀ᵐ ω ∂P, B ω = 1 ∨ B ω = 0 := by
  have hS : MeasurableSet ({0, 1}ᶜ : Set ℕ) :=
    ((measurableSet_singleton 0).union (measurableSet_singleton 1)).compl
  have hnull : P (B ⁻¹' ({0, 1}ᶜ : Set ℕ)) = 0 := by
    rw [← Measure.map_apply_of_aemeasurable hB.aemeasurable hS, hB.map_eq,
      bernoulliMeasure_apply_of_notMem_of_notMem p hS (by simp) (by simp)]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with ω hω
  by_cases h0 : B ω = 0
  · exact Or.inr h0
  · exact Or.inl (by simpa [h0] using hω)

section ProperSpace

variable [IsProbabilityMeasure P]

/-- **Cure-rate CDF at `r : ℝ`** (Subsection 3.5):
`P.real {ω | cureMixtureTime B Z ω ≤ (r : EReal)} = (1 - (p : ℝ)) * cdf (P.map Z) r`. -/
theorem measureReal_cureMixtureTime_le_coe {p : unitInterval}
    (hB : HasLaw B Ber((1 : ℕ), 0, p) P) (hZ : AEMeasurable Z P) (hIndep : IndepFun B Z P)
    (r : ℝ) :
    P.real {ω | cureMixtureTime B Z ω ≤ (r : EReal)} = (1 - (p : ℝ)) * cdf (P.map Z) r := by
  have heq : {ω | cureMixtureTime B Z ω ≤ (r : EReal)} =ᵐ[P] B ⁻¹' {0} ∩ Z ⁻¹' Iic r := by
    refine Filter.eventuallyEqSet_iff.2 ?_
    filter_upwards [bernoulli_eq_zero_or_one_ae hB] with ω hω
    rcases hω with h1 | h0
    · simp [h1, EReal.coe_ne_top]
    · simp [h0]
  rw [measureReal_congr heq, measureReal_def,
    hIndep.measure_inter_preimage_eq_mul {0} (Iic r) (measurableSet_singleton 0) measurableSet_Iic,
    ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
    ← map_measureReal_apply_of_aemeasurable hB.aemeasurable (measurableSet_singleton 0), hB.map_eq,
    bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton 0) (by decide) rfl,
    ← map_measureReal_apply_of_aemeasurable hZ measurableSet_Iic, cdf_eq_real]

/-- Below zero, the CDF of `cureMixtureTime B Z` vanishes when `0 ≤ᵐ[P] Z`. -/
theorem measureReal_cureMixtureTime_le_coe_of_neg {p : unitInterval}
    (hB : HasLaw B Ber((1 : ℕ), 0, p) P) (hZ : AEMeasurable Z P) (hZ_nonneg : 0 ≤ᵐ[P] Z)
    (hIndep : IndepFun B Z P) {r : ℝ} (hr : r < 0) :
    P.real {ω | cureMixtureTime B Z ω ≤ (r : EReal)} = 0 := by
  rw [measureReal_cureMixtureTime_le_coe hB hZ hIndep r]
  have h0 : (P.map Z) (Iio 0) = 0 := by
    rw [Measure.map_apply_of_aemeasurable hZ measurableSet_Iio]
    exact measure_eq_zero_iff_ae_notMem.2 (hZ_nonneg.mono fun _ h ↦ not_lt.2 h)
  rw [Measure.cdf_eq_zero_of_lt_of_measure_Iio_eq_zero _ h0 hr, mul_zero]

/-- At `t = ⊤`, the CDF of `cureMixtureTime B Z` equals `1`. -/
theorem measureReal_cureMixtureTime_le_top (B : Ω → ℕ) (Z : Ω → ℝ) :
    P.real {ω | cureMixtureTime B Z ω ≤ (⊤ : EReal)} = 1 := by simp

/-- **Unified Heaviside representation of the extended CDF** (Subsection 3.5). -/
theorem measureReal_cureMixtureTime_le {p : unitInterval}
    (hB : HasLaw B Ber((1 : ℕ), 0, p) P) (hZ : AEMeasurable Z P) (hIndep : IndepFun B Z P)
    (t : EReal) :
    P.real {ω | cureMixtureTime B Z ω ≤ t} =
      (p : ℝ) * (if t = ⊤ then 1 else 0) + (1 - (p : ℝ)) * P.real {ω | (Z ω : EReal) ≤ t} := by
  induction t using EReal.rec with
  | bot =>
    have h1 : {ω | cureMixtureTime B Z ω ≤ (⊥ : EReal)} =ᵐ[P] ∅ :=
      Filter.eventuallyEqSet_iff.2 ((bernoulli_eq_zero_or_one_ae hB).mono fun _ hω ↦ by
        rcases hω with h | h <;> simp [h, EReal.coe_ne_bot])
    have h2 : {ω | (Z ω : EReal) ≤ ⊥} = ∅ := by ext ω; simp [EReal.coe_ne_bot]
    rw [measureReal_congr h1, h2, measureReal_empty]; simp
  | top => simp
  | coe r =>
    have hZpre : {ω | (Z ω : EReal) ≤ (r : EReal)} = Z ⁻¹' Iic r := by ext ω; simp
    rw [measureReal_cureMixtureTime_le_coe hB hZ hIndep r, hZpre,
      ← map_measureReal_apply_of_aemeasurable hZ measurableSet_Iic, cdf_eq_real]
    simp [EReal.coe_ne_top]

/-- **Survival function of `cureMixtureTime`** (Subsection 3.5). -/
theorem measureReal_lt_cureMixtureTime {p : unitInterval}
    (hB : HasLaw B Ber((1 : ℕ), 0, p) P) (hZ : AEMeasurable Z P) (hIndep : IndepFun B Z P)
    (t : EReal) :
    P.real {ω | t < cureMixtureTime B Z ω} =
      (p : ℝ) * (1 - if t = ⊤ then 1 else 0) + (1 - (p : ℝ)) * P.real {ω | t < (Z ω : EReal)} := by
  have hT_meas : NullMeasurableSet {ω | cureMixtureTime B Z ω ≤ t} P :=
    (aemeasurable_cureMixtureTime hB.aemeasurable hZ).nullMeasurableSet_preimage measurableSet_Iic
  have hZ_meas : NullMeasurableSet {ω | (Z ω : EReal) ≤ t} P :=
    hZ.coe_real_ereal.nullMeasurableSet_preimage measurableSet_Iic
  have hcT : {ω | t < cureMixtureTime B Z ω} = {ω | cureMixtureTime B Z ω ≤ t}ᶜ := by
    ext ω; simp [not_le]
  have hcZ : {ω | t < (Z ω : EReal)} = {ω | (Z ω : EReal) ≤ t}ᶜ := by ext ω; simp [not_le]
  rw [hcT, hcZ, measureReal_compl₀ hT_meas, measureReal_compl₀ hZ_meas, probReal_univ,
    measureReal_cureMixtureTime_le hB hZ hIndep t]
  ring

/-- **Survival function of `cureMixtureTime` at finite `r : ℝ`** (`p + (1 - p) * (1 - F_Z(r))`). -/
theorem measureReal_lt_cureMixtureTime_coe {p : unitInterval}
    (hB : HasLaw B Ber((1 : ℕ), 0, p) P) (hZ : AEMeasurable Z P) (hIndep : IndepFun B Z P)
    (r : ℝ) :
    P.real {ω | (r : EReal) < cureMixtureTime B Z ω} =
      (p : ℝ) + (1 - (p : ℝ)) * (1 - cdf (P.map Z) r) := by
  have h1 : {ω | (r : EReal) < (Z ω : EReal)} = Z ⁻¹' Ioi r := by ext ω; simp
  rw [measureReal_lt_cureMixtureTime hB hZ hIndep (r : EReal), ite_eq_right (EReal.coe_ne_top r),
    sub_zero, mul_one, h1, ← map_measureReal_apply_of_aemeasurable hZ measurableSet_Ioi,
    Measure.measureReal_Ioi_eq_one_sub_cdf]

/-- **Improperness on `[0, ∞)`** (Subsection 3.5):
`P.real {ω | cureMixtureTime B Z ω ≤ (r : EReal)}` converges as `r → +∞` to `1 - (p : ℝ) < 1`
when `0 < (p : ℝ)`. -/
theorem tendsto_measureReal_cureMixtureTime_le_atTop {p : unitInterval}
    (hB : HasLaw B Ber((1 : ℕ), 0, p) P) (hZ : AEMeasurable Z P) (hIndep : IndepFun B Z P)
    (hp0 : 0 < (p : ℝ)) :
    Tendsto (fun r : ℝ ↦ P.real {ω | cureMixtureTime B Z ω ≤ (r : EReal)})
      atTop (𝓝 (1 - (p : ℝ))) ∧ 1 - (p : ℝ) < 1 := by
  refine ⟨?_, sub_lt_self 1 hp0⟩
  have hlim : Tendsto (fun r : ℝ ↦ (1 - (p : ℝ)) * cdf (P.map Z) r) atTop
      (𝓝 ((1 - (p : ℝ)) * 1)) :=
    tendsto_const_nhds.mul (tendsto_cdf_atTop (P.map Z))
  rw [mul_one] at hlim
  exact hlim.congr fun r ↦ (measureReal_cureMixtureTime_le_coe hB hZ hIndep r).symm

end ProperSpace

end ImproperDistribution

/-! ### Non-vacuity witnesses on concrete models -/

section Witnesses

/-- **Continuous bivariate Gaussian witness**: Instantiates Theorem 1, Prop. 3, Prop. 5, Prop. 6,
and Subsec. 3.1 on independent standard normals `(X, Y) ~ N(0, 1) ⊗ N(0, 1)` with `g(x,y) = x + y`.
-/
theorem gaussian_conditional_witness (t : ℝ) :
    Tendsto (fun Δt : ℝ ↦
      ∫ ω : ℝ × ℝ, (ω.1 + ω.2)
        ∂(((gaussianReal 0 1).prod (gaussianReal 0 1))[| {ω | t ≤ ω.2 ∧ ω.2 < t + Δt}]))
      (𝓝[>] 0) (𝓝 t) := by
  let P : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
  let fXY : ℝ × ℝ → ℝ := fun p ↦ gaussianPDFReal 0 1 p.1 * gaussianPDFReal 0 1 p.2
  have hfXYm : Measurable fXY :=
    (measurable_gaussianPDFReal 0 1).comp measurable_fst |>.mul
      ((measurable_gaussianPDFReal 0 1).comp measurable_snd)
  have hfXYnn : 0 ≤ᵐ[(volume : Measure (ℝ × ℝ))] fXY :=
    ae_of_all _ fun p ↦ mul_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _)
  have hjoint : P.map (fun ω : ℝ × ℝ ↦ (ω.1, ω.2)) =
      (volume.prod volume).withDensity (fun p ↦ ENNReal.ofReal (fXY p)) := by
    rw [show (fun ω : ℝ × ℝ ↦ (ω.1, ω.2)) = id from rfl, Measure.map_id]
    simp only [P, gaussianReal_of_var_ne_zero 0 one_ne_zero, gaussianPDF_def]
    rw [prod_withDensity (measurable_gaussianPDFReal 0 1).ennreal_ofReal
      (measurable_gaussianPDFReal 0 1).ennreal_ofReal]
    exact withDensity_congr_ae (ae_of_all _ fun p ↦
      (ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 p.1)).symm)
  have hYmap : P.map Prod.snd =
      volume.withDensity (fun s ↦ ENNReal.ofReal (gaussianPDFReal 0 1 s)) := by
    rw [Measure.map_snd_prod, measure_univ, one_smul,
      gaussianReal_of_var_ne_zero 0 one_ne_zero, gaussianPDF_def]
  have hint_id : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have hg_int : Integrable (fun ω : ℝ × ℝ ↦ ω.1 + ω.2) P :=
    (hint_id.comp_fst (gaussianReal 0 1)).add (hint_id.comp_snd (gaussianReal 0 1))
  have hinner : ∀ y : ℝ, ∫ x : ℝ, (x + y) * fXY (x, y) = y * gaussianPDFReal 0 1 y := fun y ↦ by
    have hx_int : Integrable (fun x : ℝ ↦ x * gaussianPDFReal 0 1 x) volume := by
      have h1 : Integrable (fun x : ℝ ↦ x)
          (volume.withDensity fun x ↦ ENNReal.ofReal (gaussianPDFReal 0 1 x)) := by
        simpa only [← gaussianPDF_def, ← gaussianReal_of_var_ne_zero 0 one_ne_zero] using hint_id
      simpa only [smul_eq_mul, mul_comm] using
        (TauCeti.Probability.integrable_withDensity_ofReal_iff
          (measurable_gaussianPDFReal 0 1).aemeasurable
          (ae_of_all _ (gaussianPDFReal_nonneg 0 1))).1 h1
    have hmean0 : ∫ x : ℝ, x * gaussianPDFReal 0 1 x = 0 := by
      have h := integral_gaussianReal_eq_integral_smul (μ := 0) (v := 1) (f := id) one_ne_zero
      simpa only [integral_id_gaussianReal, id_eq, smul_eq_mul, mul_comm] using h.symm
    have h1 : ∫ x : ℝ, (x + y) * fXY (x, y) =
        ∫ x : ℝ, ((x * gaussianPDFReal 0 1 x) * gaussianPDFReal 0 1 y +
          (y * gaussianPDFReal 0 1 y) * gaussianPDFReal 0 1 x) :=
      integral_congr_ae (ae_of_all _ fun x ↦ by dsimp [fXY]; ring)
    rw [h1, integral_add (hx_int.mul_const _) ((integrable_gaussianPDFReal 0 1).const_mul _),
      integral_mul_const, hmean0, zero_mul, zero_add, integral_const_mul,
      integral_gaussianPDFReal_eq_one 0 one_ne_zero, mul_one]
  have hcont_den_all : Continuous (gaussianPDFReal 0 1) := by rw [gaussianPDFReal_def]; fun_prop
  have hlim := tendsto_cond_integral_Ico_of_continuousAt_withDensity
    measurable_fst measurable_snd (g := fun p : ℝ × ℝ ↦ p.1 + p.2)
    (measurable_fst.add measurable_snd) hg_int hfXYm hfXYnn hjoint
    (measurable_gaussianPDFReal 0 1) (ae_of_all _ (gaussianPDFReal_nonneg 0 1)) hYmap
    (by simp_rw [hinner]; exact (continuous_id.mul hcont_den_all).continuousAt)
    hcont_den_all.continuousAt (gaussianPDFReal_pos 0 1 t one_ne_zero)
  have heq : (∫ x : ℝ, (x + t) * (fXY (x, t) / gaussianPDFReal 0 1 t)) = t := by
    calc (∫ x : ℝ, (x + t) * (fXY (x, t) / gaussianPDFReal 0 1 t))
        = (∫ x : ℝ, (x + t) * fXY (x, t)) / gaussianPDFReal 0 1 t := by
            rw [← integral_div]; exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
      _ = (t * gaussianPDFReal 0 1 t) / gaussianPDFReal 0 1 t := by rw [hinner t]
      _ = t := mul_div_cancel_right₀ t (gaussianPDFReal_pos 0 1 t one_ne_zero).ne'
  rwa [heq] at hlim

/-- **Exponential hazard witness**: Instantiates Subsection 3.4 on `(ℝ, expMeasure 1)` at `t = 1`.
-/
theorem exponential_hazard_witness :
    (0 ≤ᵐ[expMeasure 1] id) ∧ 0 < 1 - cdf (expMeasure 1) 1 ∧
      Tendsto (fun Δt : ℝ ↦
        (((expMeasure 1)[| {y : ℝ | 1 ≤ y}]).real {y : ℝ | 1 ≤ y ∧ y < 1 + Δt}) / Δt)
        (𝓝[>] 0) (𝓝 (1 : ℝ)) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hnonneg : 0 ≤ᵐ[expMeasure 1] id :=
    (TauCeti.Probability.ae_pos_expMeasure 1).mono fun _ h ↦ h.le
  have hS_pos : 0 < 1 - cdf (expMeasure 1) 1 :=
    sub_pos.2 (TauCeti.Probability.cdf_expMeasure_lt_one one_pos 1)
  have hYmap : (expMeasure 1).map id =
      volume.withDensity (fun s ↦ ENNReal.ofReal (exponentialPDFReal 1 s)) := by
    rw [Measure.map_id, TauCeti.Probability.expMeasure_eq_withDensity]; rfl
  have hexp_eq : ∀ y : ℝ, 0 ≤ y → exponentialPDFReal 1 y = Real.exp (-y) := fun y hy ↦ by
    have h := exponentialPDF_of_nonneg (r := 1) hy
    rwa [exponentialPDF, ENNReal.ofReal_eq_ofReal_iff (exponentialPDFReal_nonneg one_pos y)
      (by positivity), one_mul, one_mul] at h
  have hcont : ContinuousAt (exponentialPDFReal 1) 1 := by
    have hev : exponentialPDFReal 1 =ᶠ[𝓝 (1 : ℝ)] fun y ↦ Real.exp (-y) := by
      filter_upwards [Ioi_mem_nhds (zero_lt_one' ℝ)] with y hy
      exact hexp_eq y (mem_Ioi.1 hy).le
    exact (Real.continuous_exp.comp continuous_neg).continuousAt.congr hev.symm
  have hlim := tendsto_hazard_Ico_div_of_continuousAt_withDensity measurable_id
    (measurable_exponentialPDFReal 1) (ae_of_all _ (exponentialPDFReal_nonneg one_pos))
    hYmap hcont (by simpa [Measure.map_id] using hS_pos)
  have hval : exponentialPDFReal 1 1 / (1 - cdf (expMeasure 1) 1) = 1 := by
    rw [hexp_eq 1 zero_le_one, cdf_expMeasure_eq one_pos 1]; simp [Real.exp_ne_zero]
  rw [Measure.map_id, hval] at hlim
  exact ⟨hnonneg, hS_pos, hlim⟩

/-- **Discrete bivariate Bernoulli witness**: Instantiates Propositions 4 and 7 and Subsections
3.1 and 3.4 on independent symmetric `Bernoulli(1/2)` variables at `t = 1`. -/
theorem bernoulli_discrete_witness :
    let p : unitInterval := ⟨1 / 2, by norm_num⟩
    let P : Measure (ℕ × ℕ) := Ber((1 : ℕ), 0, p).prod Ber((1 : ℕ), 0, p)
    let X : ℕ × ℕ → ℝ := fun ω ↦ (ω.1 : ℝ)
    let Y : ℕ × ℕ → ℝ := fun ω ↦ (ω.2 : ℝ)
    0 < P.real {ω | Y ω = 1} ∧ 0 < P.real {ω | 1 ≤ Y ω} ∧
      Tendsto (fun Δt : ℝ ↦ ∫ ω, (X ω + Y ω) ∂(P[| {ω | 1 ≤ Y ω ∧ Y ω < 1 + Δt}]))
        (𝓝[>] 0) (𝓝 ((3 : ℝ) / 2)) ∧
      Tendsto (fun Δt : ℝ ↦ (P[| {ω | 1 ≤ Y ω}]).real {ω | 1 ≤ Y ω ∧ Y ω < 1 + Δt})
        (𝓝[>] 0) (𝓝 (1 : ℝ)) := by
  intro p P X Y
  have hX : Measurable X := Measurable.of_discrete
  have hY : Measurable Y := Measurable.of_discrete
  have hY_sing : P.real {ω | Y ω = 1} = 1 / 2 := by
    rw [show {ω : ℕ × ℕ | Y ω = 1} = (univ : Set ℕ) ×ˢ ({1} : Set ℕ) from by ext ω; simp [Y],
      measureReal_prod_prod, probReal_univ, one_mul,
      bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton 1) rfl (by decide)]
  have hY_ge : P.real {ω | 1 ≤ Y ω} = 1 / 2 := by
    rw [show {ω : ℕ × ℕ | 1 ≤ Y ω} = (univ : Set ℕ) ×ˢ Ici (1 : ℕ) from by
        ext ω; simp [Y, Nat.one_le_cast],
      measureReal_prod_prod, probReal_univ, one_mul,
      bernoulliMeasure_real_apply_of_mem_of_notMem p measurableSet_Ici le_rfl (by decide)]
  have hY_pos : 0 < P.real {ω | Y ω = 1} := by rw [hY_sing]; norm_num
  have hsurv_pos : 0 < P.real {ω | 1 ≤ Y ω} := by rw [hY_ge]; norm_num
  have hsupp : ∀ᵐ ω ∂P, ∃ i j : ℕ, X ω = (i : ℝ) ∧ Y ω = (j : ℝ) :=
    ae_of_all _ fun ω ↦ ⟨ω.1, ω.2, rfl, rfl⟩
  have hg_int : Integrable (fun ω ↦ X ω + Y ω) P :=
    ((integrable_bernoulliMeasure 1 0 p Nat.cast).comp_fst Ber((1 : ℕ), 0, p)).add
      ((integrable_bernoulliMeasure 1 0 p Nat.cast).comp_snd Ber((1 : ℕ), 0, p))
  have hcond := tendsto_cond_integral_Ico_of_countable hX hY (g := fun q : ℝ × ℝ ↦ q.1 + q.2)
    hg_int Nat.cast_injective Nat.cast hsupp hY_pos
  have hsum_val : (∑' i : ℕ, ((i : ℝ) + 1) *
      (P.real {ω | X ω = (i : ℝ) ∧ Y ω = 1} / P.real {ω | Y ω = 1})) = 3 / 2 := by
    have hterm : ∀ i : ℕ, ((i : ℝ) + 1) *
        (P.real {ω | X ω = (i : ℝ) ∧ Y ω = 1} / P.real {ω | Y ω = 1}) =
        if i = 0 then 1 / 2 else if i = 1 then 1 else 0 := fun i ↦ by
      rw [show {ω : ℕ × ℕ | X ω = (i : ℝ) ∧ Y ω = 1} = ({i} : Set ℕ) ×ˢ ({1} : Set ℕ) from by
          ext ω; simp [X, Y, Prod.ext_iff], measureReal_prod_prod, hY_sing]
      rcases i with _ | _ | i
      · rw [bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton 0)
          (by decide) rfl, bernoulliMeasure_real_apply_of_mem_of_notMem p
          (measurableSet_singleton 1) rfl (by decide)]; norm_num
      · rw [bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton 1)
          rfl (by decide)]; norm_num
      · rw [bernoulliMeasure_real_apply_of_notMem_of_notMem p (measurableSet_singleton (i + 2))
          (by simp) (by simp)]; simp
    simp_rw [hterm]
    rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ)) fun i hi ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi; simp [hi.1, hi.2]]
    norm_num
  rw [hsum_val] at hcond
  have hhaz := tendsto_hazard_Ico_of_countable hY Nat.cast
    (hsupp.mono fun _ ⟨_, j, _, hj⟩ ↦ ⟨j, hj⟩) hsurv_pos
  have htail_zero : 1 - cdf (P.map Y) 1 = 0 := by
    have h1 : P.real {ω | 1 < Y ω} = 0 := by
      rw [show {ω : ℕ × ℕ | 1 < Y ω} = (univ : Set ℕ) ×ˢ Ioi (1 : ℕ) from by
          ext ω; simp [Y, Nat.one_lt_cast],
        measureReal_prod_prod, probReal_univ, one_mul,
        bernoulliMeasure_real_apply_of_notMem_of_notMem p measurableSet_Ioi (by decide) (by decide)]
    have h2 := measureReal_Ici_eq_add_one_sub_cdf (P := P) hY 1
    rw [hY_ge, hY_sing] at h2; linarith
  have hhaz_val : ((@ite _ (∃ j : ℕ, (j : ℝ) = 1) (Classical.propDecidable _)
      (P.real {ω | Y ω = 1}) 0) / (P.real {ω | Y ω = 1} + (1 - cdf (P.map Y) 1))) = 1 := by
    classical
    rw [ite_eq_left (⟨1, Nat.cast_one⟩ : ∃ j : ℕ, (j : ℝ) = 1), htail_zero, add_zero,
      div_self hY_pos.ne']
  rw [hhaz_val] at hhaz
  exact ⟨hY_pos, hsurv_pos, hcond, hhaz⟩

/-- **Cure-rate mixture witness**: Instantiates Subsection 3.5 on `Ber((1 : ℕ), 0, 1/2) ⊗ Exp(1)`.
-/
theorem cureMixture_witness :
    let p : unitInterval := ⟨1 / 2, by norm_num⟩
    let P : Measure (ℕ × ℝ) := Ber((1 : ℕ), 0, p).prod (expMeasure 1)
    let B : ℕ × ℝ → ℕ := Prod.fst
    let Z : ℕ × ℝ → ℝ := Prod.snd
    HasLaw B Ber((1 : ℕ), 0, p) P ∧ (0 ≤ᵐ[P] Z) ∧ IndepFun B Z P ∧
      P.real {ω | cureMixtureTime B Z ω = ⊤} = 1 / 2 ∧
      Tendsto (fun r : ℝ ↦ P.real {ω | cureMixtureTime B Z ω ≤ (r : EReal)})
        atTop (𝓝 (1 / 2)) := by
  intro p P B Z
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hB : HasLaw B Ber((1 : ℕ), 0, p) P := (measurePreserving_fst).hasLaw
  have hZ_nonneg : 0 ≤ᵐ[P] Z :=
    (measurePreserving_snd.quasiMeasurePreserving.ae (TauCeti.Probability.ae_pos_expMeasure 1)).mono
      fun _ h ↦ h.le
  have hIndep : IndepFun B Z P := indepFun_prod measurable_id measurable_id
  have hp0 : 0 < (p : ℝ) := by dsimp [p]; norm_num
  have htop := measureReal_cureMixtureTime_eq_top Z hB
  have hlim := (tendsto_measureReal_cureMixtureTime_le_atTop hB measurable_snd.aemeasurable
    hIndep hp0).1
  have hp_val : (p : ℝ) = 1 / 2 := rfl
  have hp_sub : 1 - (p : ℝ) = 1 / 2 := by rw [hp_val]; norm_num
  rw [hp_val] at htop; rw [hp_sub] at hlim
  exact ⟨hB, hZ_nonneg, hIndep, htop, hlim⟩

end Witnesses

end Papers.arxiv_2606_06346
