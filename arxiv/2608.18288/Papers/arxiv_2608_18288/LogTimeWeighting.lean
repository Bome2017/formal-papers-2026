module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Rascoussier, Romain Billot, Lina
   Fahed, and Christine Solnon, "Anytime Solver Evaluation with a Normalized Signed Primal
   Integral and Explicit Reference Policies - Extended Version", arXiv:2608.18288 (v3),
   https://arxiv.org/abs/2608.18288. Original paper copyright (c) 2026 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors or licensors is implied. See README.md.
-/

public import Papers.arxiv_2608_18288.PrimalIntegral

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Logarithmic Time Reweightings and Weighted Primal Integrals (`arXiv:2608.18288v3`)

Formalizes Appendix C (`\label{app:logtime}`) of Florian Rascoussier, Romain Billot, Lina Fahed,
and Christine Solnon, *Anytime Solver Evaluation with a Normalized Signed Primal Integral and
Explicit Reference Policies --- Extended Version* (`arXiv:2608.18288v3`,
`main.tex`).

## Main declarations

* General weighted normalized signed primal integral (`\label{eq:ascore-weighted}`):
  `Papers.arxiv_2608_18288.ascoreWeighted`,
  `Papers.arxiv_2608_18288.ascoreWeighted_le_one`,
  `Papers.arxiv_2608_18288.neg_one_lt_ascoreWeighted`,
  `Papers.arxiv_2608_18288.ascoreWeighted_mem_Ioc`,
  `Papers.arxiv_2608_18288.ascoreWeighted_empty`,
  `Papers.arxiv_2608_18288.ascoreWeighted_const_weight`,
  `Papers.arxiv_2608_18288.ascoreWeighted_one`,
  `Papers.arxiv_2608_18288.ascoreWeighted_mono_trajectory`.
* Probabilistic interruption-time interpretation (`\label{eq:ascore-interruption}`):
  `Papers.arxiv_2608_18288.interruptionMeasure`,
  `Papers.arxiv_2608_18288.isProbabilityMeasure_interruptionMeasure`,
  `Papers.arxiv_2608_18288.isProbabilityMeasure_interruptionMeasure_one`,
  `Papers.arxiv_2608_18288.integrable_extSqueezedGap_interruptionMeasure`,
  `Papers.arxiv_2608_18288.integral_interruptionMeasure_eq_ascoreWeighted`,
  `Papers.arxiv_2608_18288.integral_interruptionMeasure_one_eq_ascore`.
* Mandatory cutoff divergence of untruncated `1 / t` and `1 / (Γ - t)`:
  `Papers.arxiv_2608_18288.not_intervalIntegrable_inv_zero_horizon`,
  `Papers.arxiv_2608_18288.not_intervalIntegrable_inv_sub_horizon`.
* Early-weighted logarithmic primal integral (`\label{eq:ascore-log}`, `\label{fig:logtime-early}`):
  `Papers.arxiv_2608_18288.ascoreLog`, `Papers.arxiv_2608_18288.earlyLogWeight`,
  `Papers.arxiv_2608_18288.integral_inv_tMin_horizon`,
  `Papers.arxiv_2608_18288.integral_inv_mul_interval`,
  `Papers.arxiv_2608_18288.intervalIntegrable_earlyLogWeight`,
  `Papers.arxiv_2608_18288.integral_earlyLogWeight`,
  `Papers.arxiv_2608_18288.ascoreLog_eq_ascoreWeighted`,
  `Papers.arxiv_2608_18288.ascoreLog_le_one`,
  `Papers.arxiv_2608_18288.neg_one_lt_ascoreLog`,
  `Papers.arxiv_2608_18288.ascoreLog_mem_Ioc`,
  `Papers.arxiv_2608_18288.ascoreLog_mono_trajectory`,
  `Papers.arxiv_2608_18288.ascoreLog_eq_sum`,
  `Papers.arxiv_2608_18288.tendsto_ascoreLog_zero`,
  `Papers.arxiv_2608_18288.tendsto_ascoreLog_zero_of_delayed`,
  `Papers.arxiv_2608_18288.tendsto_ascoreLog_workedRun2`,
  `Papers.arxiv_2608_18288.tendsto_ascoreLog_workedRun3`,
  `Papers.arxiv_2608_18288.ascoreLog_workedRun3_one_pos`,
  `Papers.arxiv_2608_18288.ascore_workedRun3_neg_and_ascoreLog_pos`,
  `Papers.arxiv_2608_18288.ascoreLog_workedRun3_five_neg`.
* End-weighted logarithmic primal integral (`\label{eq:ascore-end}`, `\label{fig:logtime-end}`):
  `Papers.arxiv_2608_18288.ascoreEnd`, `Papers.arxiv_2608_18288.endLogWeight`,
  `Papers.arxiv_2608_18288.integral_inv_sub_horizon`,
  `Papers.arxiv_2608_18288.integral_inv_sub_mul_interval`,
  `Papers.arxiv_2608_18288.intervalIntegrable_endLogWeight`,
  `Papers.arxiv_2608_18288.integral_endLogWeight`,
  `Papers.arxiv_2608_18288.ascoreEnd_eq_ascoreWeighted`,
  `Papers.arxiv_2608_18288.ascoreEnd_le_one`,
  `Papers.arxiv_2608_18288.neg_one_lt_ascoreEnd`,
  `Papers.arxiv_2608_18288.ascoreEnd_mem_Ioc`,
  `Papers.arxiv_2608_18288.ascoreEnd_mono_trajectory`,
  `Papers.arxiv_2608_18288.ascoreEnd_eq_sum`,
  `Papers.arxiv_2608_18288.tendsto_ascoreEnd_of_const_near_horizon`,
  `Papers.arxiv_2608_18288.tendsto_ascoreEnd_of_events_lt_horizon`,
  `Papers.arxiv_2608_18288.tendsto_ascoreEnd_workedRun3`,
  `Papers.arxiv_2608_18288.exists_equal_ascore_separated_by_ascoreEnd`.

## Source correspondence

* `sections/1-appendices.tex` (Appendix C `\label{app:logtime}`,
  lines 181--234):
  * `\label{eq:ascore-weighted}`: `ascoreWeighted`, `ascoreWeighted_mem_Ioc`,
    `ascoreWeighted_empty`, `ascoreWeighted_const_weight`, `ascoreWeighted_one`,
    `ascoreWeighted_mono_trajectory`.
  * `\label{eq:ascore-interruption}`: `interruptionMeasure`,
    `isProbabilityMeasure_interruptionMeasure`, `integral_interruptionMeasure_eq_ascoreWeighted`,
    `integral_interruptionMeasure_one_eq_ascore`.
  * Mandatory cutoffs: `not_intervalIntegrable_inv_zero_horizon`,
    `not_intervalIntegrable_inv_sub_horizon`.
  * `\label{eq:ascore-log}` and `\label{fig:logtime-early}`: `ascoreLog`, `earlyLogWeight`,
    `integral_inv_tMin_horizon`, `integral_inv_mul_interval`, `ascoreLog_eq_ascoreWeighted`,
    `ascoreLog_mem_Ioc`, `ascoreLog_eq_sum`, `tendsto_ascoreLog_zero`,
    `tendsto_ascoreLog_zero_of_delayed`, `tendsto_ascoreLog_workedRun2`,
    `tendsto_ascoreLog_workedRun3`, `ascore_workedRun3_neg_and_ascoreLog_pos`,
    `ascoreLog_workedRun3_five_neg`.
  * `\label{eq:ascore-end}` and `\label{fig:logtime-end}`: `ascoreEnd`, `endLogWeight`,
    `integral_inv_sub_horizon`, `integral_inv_sub_mul_interval`, `ascoreEnd_eq_ascoreWeighted`,
    `ascoreEnd_mem_Ioc`, `ascoreEnd_eq_sum`, `tendsto_ascoreEnd_of_const_near_horizon`,
    `tendsto_ascoreEnd_of_events_lt_horizon`, `tendsto_ascoreEnd_workedRun3`,
    `exists_equal_ascore_separated_by_ascoreEnd`.
-/

@[expose] public section

namespace Papers.arxiv_2608_18288

open Filter Set
open scoped Topology

/-! ### Section 1: General Weighted Primal Integral (`\label{eq:ascore-weighted}`) -/

/-- General weighted normalized signed primal integral of an incumbent trace `tr` against
reference `zRef` under a time-weight function `w : ℝ → ℝ` over `[0, tr.horizon]`. -/
noncomputable def ascoreWeighted (w : ℝ → ℝ) (tr : IncumbentTrace) (zRef : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..tr.horizon, w t * extSqueezedGap (tr.trajectory t) zRef) /
    (∫ t in (0 : ℝ)..tr.horizon, w t)

theorem ascoreWeighted_def (w : ℝ → ℝ) (tr : IncumbentTrace) (zRef : ℝ) :
    ascoreWeighted w tr zRef =
      (∫ t in (0 : ℝ)..tr.horizon, w t * extSqueezedGap (tr.trajectory t) zRef) /
        (∫ t in (0 : ℝ)..tr.horizon, w t) := by
  rfl

/-- Upper bound `ascoreWeighted w tr zRef ≤ 1` for any positive reference `zRef` and admissible
(nonnegative, integrable, positive-integral) weight `w`. -/
theorem ascoreWeighted_le_one (w : ℝ → ℝ) (tr : IncumbentTrace) {zRef : ℝ} (hRef : 0 < zRef)
    (hw_int : IntervalIntegrable w MeasureTheory.volume 0 tr.horizon)
    (hw_nonneg : ∀ t ∈ Set.Icc 0 tr.horizon, 0 ≤ w t)
    (hw_pos : 0 < ∫ t in (0 : ℝ)..tr.horizon, w t) :
    ascoreWeighted w tr zRef ≤ 1 := by
  rw [ascoreWeighted_def, div_le_one hw_pos]
  refine intervalIntegral.integral_mono_on tr.horizon_pos.le
    (tr.intervalIntegrable_mul_comp (fun z ↦ extSqueezedGap z zRef) le_rfl tr.horizon_pos.le
      le_rfl hw_int)
    hw_int fun t ht ↦ ?_
  have hgap : extSqueezedGap (tr.trajectory t) zRef ≤ 1 :=
    extSqueezedGap_le_one (tr.trajectory_pos t) hRef
  nlinarith [hw_nonneg t ht]

/-- Strict lower bound `-1 < ascoreWeighted w tr zRef` for any positive reference `zRef` and
admissible weight `w`. -/
theorem neg_one_lt_ascoreWeighted (w : ℝ → ℝ) (tr : IncumbentTrace) {zRef : ℝ} (hRef : 0 < zRef)
    (hw_int : IntervalIntegrable w MeasureTheory.volume 0 tr.horizon)
    (hw_nonneg : ∀ t ∈ Set.Icc 0 tr.horizon, 0 ≤ w t)
    (hw_pos : 0 < ∫ t in (0 : ℝ)..tr.horizon, w t) :
    -1 < ascoreWeighted w tr zRef := by
  obtain ⟨zMin, hzMin, hle⟩ := tr.exists_pos_lower_bound
  have hMin_lt : -1 < squeezedGap zMin zRef := (squeezedGap_mem_Ioo hzMin hRef).1
  refine lt_of_lt_of_le hMin_lt ?_
  rw [ascoreWeighted_def, le_div_iff₀ hw_pos]
  have hmono :
      (∫ t in (0 : ℝ)..tr.horizon, squeezedGap zMin zRef * w t) ≤
        ∫ t in (0 : ℝ)..tr.horizon, w t * extSqueezedGap (tr.trajectory t) zRef := by
    refine intervalIntegral.integral_mono_on tr.horizon_pos.le
      (hw_int.const_mul (squeezedGap zMin zRef))
      (tr.intervalIntegrable_mul_comp (fun z ↦ extSqueezedGap z zRef) le_rfl tr.horizon_pos.le
        le_rfl hw_int)
      fun t ht ↦ ?_
    have hgap : squeezedGap zMin zRef ≤ extSqueezedGap (tr.trajectory t) zRef := by
      simpa [extSqueezedGap_coe] using
        extSqueezedGap_mono_left hRef (WithTop.coe_lt_coe.mpr hzMin) (hle t)
    rw [mul_comm (squeezedGap zMin zRef) (w t)]
    exact mul_le_mul_of_nonneg_left hgap (hw_nonneg t ht)
  simpa [intervalIntegral.integral_const_mul] using hmono

/-- Range of `ascoreWeighted`: `ascoreWeighted w tr zRef ∈ Set.Ioc (-1) 1` for any positive
reference `zRef` and admissible weight `w`. -/
theorem ascoreWeighted_mem_Ioc (w : ℝ → ℝ) (tr : IncumbentTrace) {zRef : ℝ} (hRef : 0 < zRef)
    (hw_int : IntervalIntegrable w MeasureTheory.volume 0 tr.horizon)
    (hw_nonneg : ∀ t ∈ Set.Icc 0 tr.horizon, 0 ≤ w t)
    (hw_pos : 0 < ∫ t in (0 : ℝ)..tr.horizon, w t) :
    ascoreWeighted w tr zRef ∈ Set.Ioc (-1) 1 :=
  ⟨neg_one_lt_ascoreWeighted w tr hRef hw_int hw_nonneg hw_pos,
    ascoreWeighted_le_one w tr hRef hw_int hw_nonneg hw_pos⟩

/-- For an empty trace `IncumbentTrace.empty Γ hΓ` and any weight `w` with positive normalizer
`0 < ∫ t in (0 : ℝ)..Γ, w t`, `ascoreWeighted w (IncumbentTrace.empty Γ hΓ) zRef = 1`. -/
theorem ascoreWeighted_empty (w : ℝ → ℝ) (Γ : ℝ) (hΓ : 0 < Γ) (zRef : ℝ)
    (hw_pos : 0 < ∫ t in (0 : ℝ)..Γ, w t) :
    ascoreWeighted w (IncumbentTrace.empty Γ hΓ) zRef = 1 := by
  rw [ascoreWeighted_def, IncumbentTrace.empty_horizon]
  have hnum :
      (∫ t in (0 : ℝ)..Γ,
        w t * extSqueezedGap ((IncumbentTrace.empty Γ hΓ).trajectory t) zRef) =
        ∫ t in (0 : ℝ)..Γ, w t := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [IncumbentTrace.trajectory_empty, extSqueezedGap_top, mul_one]
  rw [hnum, div_self hw_pos.ne']

/-- Constant positive weighting `w ≡ c` (`0 < c`) returns the uniform score `ascore` exactly. -/
theorem ascoreWeighted_const_weight {c : ℝ} (hc : 0 < c) (tr : IncumbentTrace) (zRef : ℝ) :
    ascoreWeighted (fun _ ↦ c) tr zRef = ascore tr zRef := by
  rw [ascoreWeighted_def, ascore_def, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm tr.horizon c]
  exact mul_div_mul_left _ _ hc.ne'

/-- Uniform weight `w ≡ 1` returns `ascore tr zRef` exactly. -/
theorem ascoreWeighted_one (tr : IncumbentTrace) (zRef : ℝ) :
    ascoreWeighted (fun _ ↦ 1) tr zRef = ascore tr zRef :=
  ascoreWeighted_const_weight zero_lt_one tr zRef

/-- Pointwise trajectory dominance monotonicity for `ascoreWeighted`: if `tr₁.horizon = tr₂.horizon`
and `tr₁.trajectory t ≤ tr₂.trajectory t` on `[0, tr₁.horizon]`, then
`ascoreWeighted w tr₁ zRef ≤ ascoreWeighted w tr₂ zRef` for any `0 < zRef` and admissible `w`. -/
theorem ascoreWeighted_mono_trajectory {w : ℝ → ℝ} {tr₁ tr₂ : IncumbentTrace} {zRef : ℝ}
    (hΓ : tr₁.horizon = tr₂.horizon) (hRef : 0 < zRef)
    (hw_int : IntervalIntegrable w MeasureTheory.volume 0 tr₁.horizon)
    (hw_nonneg : ∀ t ∈ Set.Icc 0 tr₁.horizon, 0 ≤ w t)
    (hw_pos : 0 < ∫ t in (0 : ℝ)..tr₁.horizon, w t)
    (hdom : ∀ t ∈ Set.Icc 0 tr₁.horizon, tr₁.trajectory t ≤ tr₂.trajectory t) :
    ascoreWeighted w tr₁ zRef ≤ ascoreWeighted w tr₂ zRef := by
  rw [ascoreWeighted_def, ascoreWeighted_def, ← hΓ]
  refine div_le_div_of_nonneg_right ?_ hw_pos.le
  refine intervalIntegral.integral_mono_on tr₁.horizon_pos.le
    (tr₁.intervalIntegrable_mul_comp (fun z ↦ extSqueezedGap z zRef) le_rfl
      tr₁.horizon_pos.le le_rfl hw_int) ?_ fun t ht ↦ ?_
  · have htr₂ :
        IntervalIntegrable (fun t ↦ w t * extSqueezedGap (tr₂.trajectory t) zRef)
          MeasureTheory.volume 0 tr₂.horizon :=
      tr₂.intervalIntegrable_mul_comp (fun z ↦ extSqueezedGap z zRef) le_rfl
        tr₂.horizon_pos.le le_rfl (hΓ ▸ hw_int)
    simpa only [hΓ] using htr₂
  · refine mul_le_mul_of_nonneg_left ?_ (hw_nonneg t ht)
    exact extSqueezedGap_mono_left hRef (tr₁.trajectory_pos t) (hdom t ht)

/-! ### Section 2: Probabilistic Interruption-Time Expectation (`\label{eq:ascore-interruption}`) -/

/-- Normalized interruption-time probability measure on `ℝ` supported on `(0, Γ]` with density
`t ↦ w t / ∫ u in (0 : ℝ)..Γ, w u` relative to Lebesgue measure. -/
noncomputable def interruptionMeasure (w : ℝ → ℝ) (Γ : ℝ) : MeasureTheory.Measure ℝ :=
  (MeasureTheory.volume.restrict (Set.Ioc 0 Γ)).withDensity
    (fun t ↦ ENNReal.ofReal (w t / ∫ u in (0 : ℝ)..Γ, w u))

theorem interruptionMeasure_def (w : ℝ → ℝ) (Γ : ℝ) :
    interruptionMeasure w Γ =
      (MeasureTheory.volume.restrict (Set.Ioc 0 Γ)).withDensity
        (fun t ↦ ENNReal.ofReal (w t / ∫ u in (0 : ℝ)..Γ, w u)) := by
  rfl

private lemma aemeasurable_density_interruption {w : ℝ → ℝ} {Γ : ℝ} (hΓ : 0 < Γ)
    (hw_int : IntervalIntegrable w MeasureTheory.volume 0 Γ) :
    AEMeasurable (fun t ↦ ENNReal.ofReal (w t / ∫ u in (0 : ℝ)..Γ, w u))
      (MeasureTheory.volume.restrict (Set.Ioc 0 Γ)) := by
  have hw_ioc :
      MeasureTheory.Integrable w (MeasureTheory.volume.restrict (Set.Ioc 0 Γ)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hΓ.le).mp hw_int
  have hdiv :
      AEMeasurable (fun t ↦ w t / ∫ u in (0 : ℝ)..Γ, w u)
        (MeasureTheory.volume.restrict (Set.Ioc 0 Γ)) :=
    (hw_ioc.div_const _).aestronglyMeasurable.aemeasurable
  exact ENNReal.continuous_ofReal.measurable.comp_aemeasurable hdiv

/-- For `0 < Γ` and any nonnegative integrable weight `w` with positive integral over `[0, Γ]`,
`interruptionMeasure w Γ` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_interruptionMeasure {w : ℝ → ℝ} {Γ : ℝ} (hΓ : 0 < Γ)
    (hw_int : IntervalIntegrable w MeasureTheory.volume 0 Γ)
    (hw_nonneg : ∀ t ∈ Set.Icc 0 Γ, 0 ≤ w t)
    (hw_pos : 0 < ∫ u in (0 : ℝ)..Γ, w u) :
    MeasureTheory.IsProbabilityMeasure (interruptionMeasure w Γ) := by
  refine ⟨?_⟩
  rw [interruptionMeasure_def, MeasureTheory.withDensity_apply _ MeasurableSet.univ,
    MeasureTheory.Measure.restrict_univ]
  let Z := ∫ u in (0 : ℝ)..Γ, w u
  have hw_ioc :
      MeasureTheory.Integrable (fun t ↦ w t / Z)
        (MeasureTheory.volume.restrict (Set.Ioc 0 Γ)) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hΓ.le).mp hw_int).div_const Z
  have hnn :
      0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioc 0 Γ)] (fun t ↦ w t / Z) := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
    exact div_nonneg (hw_nonneg t ⟨ht.1.le, ht.2⟩) hw_pos.le
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hw_ioc hnn]
  have hint_eq :
      (∫ t in Set.Ioc 0 Γ, w t / Z) = (∫ t in (0 : ℝ)..Γ, w t) / Z := by
    rw [← intervalIntegral.integral_of_le hΓ.le, intervalIntegral.integral_div]
  change ENNReal.ofReal (∫ t in Set.Ioc 0 Γ, w t / Z) = 1
  rw [hint_eq, div_self hw_pos.ne', ENNReal.ofReal_one]

/-- Integrability of `t ↦ extSqueezedGap (tr.trajectory t) zRef` with respect to
`interruptionMeasure w tr.horizon` for any admissible weight `w`. -/
theorem integrable_extSqueezedGap_interruptionMeasure {w : ℝ → ℝ} (tr : IncumbentTrace)
    (zRef : ℝ) (hw_int : IntervalIntegrable w MeasureTheory.volume 0 tr.horizon)
    (hw_nonneg : ∀ t ∈ Set.Icc 0 tr.horizon, 0 ≤ w t)
    (hw_pos : 0 < ∫ u in (0 : ℝ)..tr.horizon, w u) :
    MeasureTheory.Integrable (fun t ↦ extSqueezedGap (tr.trajectory t) zRef)
      (interruptionMeasure w tr.horizon) := by
  let μ := MeasureTheory.volume.restrict (Set.Ioc 0 tr.horizon)
  let Z := ∫ u in (0 : ℝ)..tr.horizon, w u
  rw [interruptionMeasure_def,
    MeasureTheory.integrable_withDensity_iff_integrable_smul₀'
      (aemeasurable_density_interruption tr.horizon_pos hw_int)
      (MeasureTheory.ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hmul_int :
      IntervalIntegrable (fun t ↦ w t * extSqueezedGap (tr.trajectory t) zRef)
        MeasureTheory.volume 0 tr.horizon :=
    tr.intervalIntegrable_mul_comp (fun z ↦ extSqueezedGap z zRef) le_rfl tr.horizon_pos.le
      le_rfl hw_int
  have hdiv_int :
      MeasureTheory.Integrable (fun t ↦ (w t * extSqueezedGap (tr.trajectory t) zRef) / Z) μ :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le tr.horizon_pos.le).mp hmul_int).div_const Z
  refine hdiv_int.congr ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
  have hnn : 0 ≤ w t / Z := div_nonneg (hw_nonneg t ⟨ht.1.le, ht.2⟩) hw_pos.le
  rw [smul_eq_mul, ENNReal.toReal_ofReal hnn]
  ring

/-- Probabilistic interruption-time expectation identity: for any admissible weight `w`,
`ascoreWeighted w tr zRef` equals the expectation of the instantaneous squeezed gap under
`interruptionMeasure w tr.horizon`. -/
theorem integral_interruptionMeasure_eq_ascoreWeighted {w : ℝ → ℝ} (tr : IncumbentTrace)
    (zRef : ℝ) (hw_int : IntervalIntegrable w MeasureTheory.volume 0 tr.horizon)
    (hw_nonneg : ∀ t ∈ Set.Icc 0 tr.horizon, 0 ≤ w t)
    (hw_pos : 0 < ∫ u in (0 : ℝ)..tr.horizon, w u) :
    (∫ t, extSqueezedGap (tr.trajectory t) zRef ∂(interruptionMeasure w tr.horizon)) =
      ascoreWeighted w tr zRef := by
  let μ := MeasureTheory.volume.restrict (Set.Ioc 0 tr.horizon)
  let Z := ∫ u in (0 : ℝ)..tr.horizon, w u
  rw [interruptionMeasure_def,
    integral_withDensity_eq_integral_toReal_smul₀
      (aemeasurable_density_interruption tr.horizon_pos hw_int)
      (MeasureTheory.ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hcongr :
      (∫ t, (ENNReal.ofReal (w t / Z)).toReal • extSqueezedGap (tr.trajectory t) zRef ∂μ) =
        ∫ t in Set.Ioc 0 tr.horizon, (w t * extSqueezedGap (tr.trajectory t) zRef) / Z := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
    have hnn : 0 ≤ w t / Z := div_nonneg (hw_nonneg t ⟨ht.1.le, ht.2⟩) hw_pos.le
    rw [smul_eq_mul, ENNReal.toReal_ofReal hnn]
    ring
  rw [hcongr, ← intervalIntegral.integral_of_le tr.horizon_pos.le, intervalIntegral.integral_div,
    ← ascoreWeighted_def]

/-- The uniform interruption-time measure `interruptionMeasure (fun _ ↦ 1) Γ` is a probability
measure for any `Γ > 0`. -/
theorem isProbabilityMeasure_interruptionMeasure_one {Γ : ℝ} (hΓ : 0 < Γ) :
    MeasureTheory.IsProbabilityMeasure (interruptionMeasure (fun _ ↦ 1) Γ) := by
  have hw_pos : 0 < ∫ _ in (0 : ℝ)..Γ, (1 : ℝ) := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
    exact hΓ
  exact isProbabilityMeasure_interruptionMeasure hΓ intervalIntegrable_const
    (fun _ _ ↦ zero_le_one) hw_pos

/-- Uniform interruption-time expectation identity: `ascore tr zRef` is the expectation of the
instantaneous squeezed gap under a uniform random interruption time on `(0, tr.horizon]`. -/
theorem integral_interruptionMeasure_one_eq_ascore (tr : IncumbentTrace) (zRef : ℝ) :
    (∫ t, extSqueezedGap (tr.trajectory t) zRef
      ∂(interruptionMeasure (fun _ ↦ 1) tr.horizon)) = ascore tr zRef := by
  have hw_pos : 0 < ∫ _ in (0 : ℝ)..tr.horizon, (1 : ℝ) := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
    exact tr.horizon_pos
  rw [integral_interruptionMeasure_eq_ascoreWeighted tr zRef intervalIntegrable_const
    (fun _ _ ↦ zero_le_one) hw_pos, ascoreWeighted_one]

/-! ### Section 3: Divergence of Untruncated `1 / t` and `1 / (Γ - t)` -/

/-- Divergence at the origin: `t ↦ 1 / t` is not interval-integrable on `[0, Γ]` for any
`Γ > 0`. -/
theorem not_intervalIntegrable_inv_zero_horizon {Γ : ℝ} (hΓ : 0 < Γ) :
    ¬ IntervalIntegrable (fun t : ℝ ↦ 1 / t) MeasureTheory.volume 0 Γ := by
  intro hint
  have hint' : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) MeasureTheory.volume 0 Γ := by
    simpa only [one_div] using hint
  rcases intervalIntegrable_inv_iff.mp hint' with h0 | hnot
  · exact hΓ.ne h0
  · exact hnot Set.left_mem_uIcc

/-- Divergence at the deadline: `t ↦ 1 / (Γ - t)` is not interval-integrable on `[0, Γ]` for any
`Γ > 0`. -/
theorem not_intervalIntegrable_inv_sub_horizon {Γ : ℝ} (hΓ : 0 < Γ) :
    ¬ IntervalIntegrable (fun t : ℝ ↦ 1 / (Γ - t)) MeasureTheory.volume 0 Γ := by
  intro hint
  have hint' : IntervalIntegrable (fun t : ℝ ↦ (t - Γ)⁻¹) MeasureTheory.volume 0 Γ := by
    have hneg : IntervalIntegrable (fun t : ℝ ↦ -(1 / (Γ - t))) MeasureTheory.volume 0 Γ :=
      hint.neg
    refine hneg.congr_ae (MeasureTheory.ae_of_all _ fun t ↦ ?_)
    dsimp only
    rw [one_div, ← inv_neg, neg_sub]
  rcases intervalIntegrable_sub_inv_iff.mp hint' with h0 | hnot
  · exact hΓ.ne h0
  · exact hnot Set.right_mem_uIcc

/-! ### Section 4: Early-Weighted Logarithmic Primal Integral (`\label{eq:ascore-log}`) -/

/-- Early-weighted logarithmic primal integral $\Lambda_{\log}$ with origin cutoff `tMin`. -/
noncomputable def ascoreLog (tr : IncumbentTrace) (zRef tMin : ℝ) : ℝ :=
  (∫ t in tMin..tr.horizon, extSqueezedGap (tr.trajectory t) zRef / t) /
    Real.log (tr.horizon / tMin)

theorem ascoreLog_def (tr : IncumbentTrace) (zRef tMin : ℝ) :
    ascoreLog tr zRef tMin =
      (∫ t in tMin..tr.horizon, extSqueezedGap (tr.trajectory t) zRef / t) /
        Real.log (tr.horizon / tMin) := by
  rfl

/-- Truncated early-logarithmic weight `w(t) = 1 / t` on `[tMin, ∞)` and `0` on `[0, tMin)`. -/
noncomputable def earlyLogWeight (tMin t : ℝ) : ℝ :=
  if tMin ≤ t then 1 / t else 0

theorem earlyLogWeight_def (tMin t : ℝ) :
    earlyLogWeight tMin t = if tMin ≤ t then 1 / t else 0 := by
  rfl

@[simp, grind =]
theorem earlyLogWeight_of_le {tMin t : ℝ} (h : tMin ≤ t) : earlyLogWeight tMin t = t⁻¹ := by
  simp [earlyLogWeight, h]

@[simp, grind =]
theorem earlyLogWeight_of_lt {tMin t : ℝ} (h : t < tMin) : earlyLogWeight tMin t = 0 := by
  simp [earlyLogWeight, h.not_ge]

/-- Normalizer of the early-weighted logarithmic integral:
`∫ t in tMin..Γ, 1 / t = Real.log (Γ / tMin)` for `0 < tMin ≤ Γ`. -/
theorem integral_inv_tMin_horizon {tMin Γ : ℝ} (htMin : 0 < tMin) (hΓ : tMin ≤ Γ) :
    (∫ t in tMin..Γ, (1 / t : ℝ)) = Real.log (Γ / tMin) :=
  integral_one_div_of_pos htMin (htMin.trans_le hΓ)

/-- Equal multiplicative elapsed-time intervals `[a, k * a]` receive equal logarithmic weight
`Real.log k`, independent of `a > 0` (`1 ≤ k`). -/
theorem integral_inv_mul_interval {a k : ℝ} (ha : 0 < a) (hk : 1 ≤ k) :
    (∫ t in a..(k * a), (1 / t : ℝ)) = Real.log k := by
  have hka : 0 < k * a := mul_pos (zero_lt_one.trans_le hk) ha
  rw [integral_one_div_of_pos ha hka, mul_div_cancel_right₀ k ha.ne']

private lemma earlyLogWeight_nonneg {tMin : ℝ} (htMin : 0 < tMin) (t : ℝ) :
    0 ≤ earlyLogWeight tMin t := by
  by_cases h : tMin ≤ t
  · rw [earlyLogWeight_of_le h]
    exact inv_nonneg.mpr (htMin.le.trans h)
  · rw [earlyLogWeight_of_lt (lt_of_not_ge h)]

/-- Interval integrability of the truncated early-logarithmic weight `earlyLogWeight tMin` on
`[0, Γ]` for `0 < tMin ≤ Γ`. -/
theorem intervalIntegrable_earlyLogWeight {tMin Γ : ℝ} (htMin : 0 < tMin) (hΓ : tMin ≤ Γ) :
    IntervalIntegrable (earlyLogWeight tMin) MeasureTheory.volume 0 Γ := by
  have h1 : IntervalIntegrable (earlyLogWeight tMin) MeasureTheory.volume 0 tMin := by
    have hc : IntervalIntegrable (fun _ : ℝ ↦ (0 : ℝ)) MeasureTheory.volume 0 tMin :=
      intervalIntegrable_const
    refine hc.congr_uIoo ?_
    rw [Set.uIoo_of_le htMin.le]
    intro t ht
    exact (earlyLogWeight_of_lt ht.2).symm
  have h2 : IntervalIntegrable (earlyLogWeight tMin) MeasureTheory.volume tMin Γ := by
    have hinv : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) MeasureTheory.volume tMin Γ :=
      intervalIntegrable_inv_iff.mpr
        (Or.inr (Set.notMem_uIcc_of_lt htMin (htMin.trans_le hΓ)))
    refine hinv.congr fun t ht ↦ ?_
    rw [Set.uIoc_of_le hΓ] at ht
    exact (earlyLogWeight_of_le ht.1.le).symm
  exact h1.trans h2

/-- Integral normalizer of `earlyLogWeight tMin` over `[0, Γ]` equals `Real.log (Γ / tMin)` for
`0 < tMin ≤ Γ`. -/
theorem integral_earlyLogWeight {tMin Γ : ℝ} (htMin : 0 < tMin) (hΓ : tMin ≤ Γ) :
    (∫ t in (0 : ℝ)..Γ, earlyLogWeight tMin t) = Real.log (Γ / tMin) := by
  have h1 : IntervalIntegrable (earlyLogWeight tMin) MeasureTheory.volume 0 tMin :=
    (intervalIntegrable_earlyLogWeight htMin hΓ).mono_set
      (by rw [Set.uIcc_of_le htMin.le, Set.uIcc_of_le (htMin.le.trans hΓ)];
          exact Set.Icc_subset_Icc_right hΓ)
  have h2 : IntervalIntegrable (earlyLogWeight tMin) MeasureTheory.volume tMin Γ :=
    (intervalIntegrable_earlyLogWeight htMin hΓ).mono_set
      (by rw [Set.uIcc_of_le hΓ, Set.uIcc_of_le (htMin.le.trans hΓ)];
          exact Set.Icc_subset_Icc_left htMin.le)
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hint1 : (∫ t in (0 : ℝ)..tMin, earlyLogWeight tMin t) = 0 := by
    have hcongr :
        (∫ t in (0 : ℝ)..tMin, earlyLogWeight tMin t) = ∫ _ in (0 : ℝ)..tMin, (0 : ℝ) :=
      intervalIntegral.integral_congr_Ioo_of_le htMin.le fun t ht ↦
        earlyLogWeight_of_lt ht.2
    rw [hcongr, intervalIntegral.integral_zero]
  have hint2 : (∫ t in tMin..Γ, earlyLogWeight tMin t) = Real.log (Γ / tMin) := by
    have hcongr :
        (∫ t in tMin..Γ, earlyLogWeight tMin t) = ∫ t in tMin..Γ, (1 / t : ℝ) :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [Set.uIcc_of_le hΓ] at ht
        rw [earlyLogWeight_of_le ht.1, one_div]
    rw [hcongr, integral_inv_tMin_horizon htMin hΓ]
  rw [hint1, zero_add, hint2]

private lemma log_div_pos_of_mem_Ioo {a b : ℝ} (h : a ∈ Set.Ioo 0 b) :
    0 < Real.log (b / a) :=
  Real.log_pos ((one_lt_div h.1).mpr h.2)

/-- `ascoreLog` belongs to the general weighted family `ascoreWeighted (earlyLogWeight tMin)`. -/
theorem ascoreLog_eq_ascoreWeighted (tr : IncumbentTrace) (zRef : ℝ) {tMin : ℝ}
    (htMin : tMin ∈ Set.Ioo 0 tr.horizon) :
    ascoreLog tr zRef tMin = ascoreWeighted (earlyLogWeight tMin) tr zRef := by
  rw [ascoreLog_def, ascoreWeighted_def, integral_earlyLogWeight htMin.1 htMin.2.le]
  congr 1
  have h1 :
      IntervalIntegrable (fun t ↦ earlyLogWeight tMin t * extSqueezedGap (tr.trajectory t) zRef)
        MeasureTheory.volume 0 tMin :=
    tr.intervalIntegrable_mul_comp (fun z ↦ extSqueezedGap z zRef) le_rfl htMin.1.le
      htMin.2.le ((intervalIntegrable_earlyLogWeight htMin.1 htMin.2.le).mono_set
        (by rw [Set.uIcc_of_le htMin.1.le, Set.uIcc_of_le tr.horizon_pos.le];
            exact Set.Icc_subset_Icc_right htMin.2.le))
  have h2 :
      IntervalIntegrable (fun t ↦ earlyLogWeight tMin t * extSqueezedGap (tr.trajectory t) zRef)
        MeasureTheory.volume tMin tr.horizon :=
    tr.intervalIntegrable_mul_comp (fun z ↦ extSqueezedGap z zRef) htMin.1.le (le_of_lt htMin.2)
      le_rfl ((intervalIntegrable_earlyLogWeight htMin.1 htMin.2.le).mono_set
        (by rw [Set.uIcc_of_le htMin.2.le, Set.uIcc_of_le tr.horizon_pos.le];
            exact Set.Icc_subset_Icc_left htMin.1.le))
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hint1 :
      (∫ t in (0 : ℝ)..tMin, earlyLogWeight tMin t * extSqueezedGap (tr.trajectory t) zRef) =
        0 := by
    have hcongr :
        (∫ t in (0 : ℝ)..tMin, earlyLogWeight tMin t * extSqueezedGap (tr.trajectory t) zRef) =
          ∫ _ in (0 : ℝ)..tMin, (0 : ℝ) :=
      intervalIntegral.integral_congr_Ioo_of_le htMin.1.le fun t ht ↦ by
        rw [earlyLogWeight_of_lt ht.2, zero_mul]
    rw [hcongr, intervalIntegral.integral_zero]
  have hint2 :
      (∫ t in tMin..tr.horizon, extSqueezedGap (tr.trajectory t) zRef / t) =
        ∫ t in tMin..tr.horizon,
          earlyLogWeight tMin t * extSqueezedGap (tr.trajectory t) zRef := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le htMin.2.le] at ht
    rw [earlyLogWeight_of_le ht.1, div_eq_inv_mul]
  rw [hint1, zero_add, hint2]

/-- Upper bound `ascoreLog tr zRef tMin ≤ 1` for `0 < zRef` and `tMin ∈ Set.Ioo 0 tr.horizon`. -/
theorem ascoreLog_le_one (tr : IncumbentTrace) {zRef tMin : ℝ} (hRef : 0 < zRef)
    (htMin : tMin ∈ Set.Ioo 0 tr.horizon) :
    ascoreLog tr zRef tMin ≤ 1 := by
  rw [ascoreLog_eq_ascoreWeighted tr zRef htMin]
  exact ascoreWeighted_le_one (earlyLogWeight tMin) tr hRef
    (intervalIntegrable_earlyLogWeight htMin.1 htMin.2.le)
    (fun t _ ↦ earlyLogWeight_nonneg htMin.1 t)
    (by rw [integral_earlyLogWeight htMin.1 htMin.2.le]; exact log_div_pos_of_mem_Ioo htMin)

/-- Strict lower bound `-1 < ascoreLog tr zRef tMin` for `0 < zRef` and
`tMin ∈ Set.Ioo 0 tr.horizon`. -/
theorem neg_one_lt_ascoreLog (tr : IncumbentTrace) {zRef tMin : ℝ} (hRef : 0 < zRef)
    (htMin : tMin ∈ Set.Ioo 0 tr.horizon) :
    -1 < ascoreLog tr zRef tMin := by
  rw [ascoreLog_eq_ascoreWeighted tr zRef htMin]
  exact neg_one_lt_ascoreWeighted (earlyLogWeight tMin) tr hRef
    (intervalIntegrable_earlyLogWeight htMin.1 htMin.2.le)
    (fun t _ ↦ earlyLogWeight_nonneg htMin.1 t)
    (by rw [integral_earlyLogWeight htMin.1 htMin.2.le]; exact log_div_pos_of_mem_Ioo htMin)

/-- Range of `ascoreLog`: `ascoreLog tr zRef tMin ∈ Set.Ioc (-1) 1` for `0 < zRef` and
`tMin ∈ Set.Ioo 0 tr.horizon`. -/
theorem ascoreLog_mem_Ioc (tr : IncumbentTrace) {zRef tMin : ℝ} (hRef : 0 < zRef)
    (htMin : tMin ∈ Set.Ioo 0 tr.horizon) :
    ascoreLog tr zRef tMin ∈ Set.Ioc (-1) 1 :=
  ⟨neg_one_lt_ascoreLog tr hRef htMin, ascoreLog_le_one tr hRef htMin⟩

/-- Pointwise trajectory dominance monotonicity for `ascoreLog`. -/
theorem ascoreLog_mono_trajectory {tr₁ tr₂ : IncumbentTrace} {zRef tMin : ℝ}
    (hΓ : tr₁.horizon = tr₂.horizon) (hRef : 0 < zRef) (htMin : tMin ∈ Set.Ioo 0 tr₁.horizon)
    (hdom : ∀ t ∈ Set.Icc 0 tr₁.horizon, tr₁.trajectory t ≤ tr₂.trajectory t) :
    ascoreLog tr₁ zRef tMin ≤ ascoreLog tr₂ zRef tMin := by
  have htMin2 : tMin ∈ Set.Ioo 0 tr₂.horizon := hΓ ▸ htMin
  rw [ascoreLog_eq_ascoreWeighted tr₁ zRef htMin, ascoreLog_eq_ascoreWeighted tr₂ zRef htMin2]
  exact ascoreWeighted_mono_trajectory hΓ hRef
    (intervalIntegrable_earlyLogWeight htMin.1 htMin.2.le)
    (fun t _ ↦ earlyLogWeight_nonneg htMin.1 t)
    (by rw [integral_earlyLogWeight htMin.1 htMin.2.le]; exact log_div_pos_of_mem_Ioo htMin) hdom

/-- Exact closed-form finite-sum evaluation of `ascoreLog tr zRef tMin` over the clamped
breakpoint intervals in `[tMin, tr.horizon]`. -/
theorem ascoreLog_eq_sum (tr : IncumbentTrace) (zRef : ℝ) {tMin : ℝ}
    (htMin : tMin ∈ Set.Ioo 0 tr.horizon) :
    ascoreLog tr zRef tMin =
      (∑ i ∈ Finset.range (tr.events.length + 1),
        extSqueezedGap (tr.stateAt i) zRef *
          Real.log
            (min (max (tr.timeAt (i + 1)) tMin) tr.horizon /
              min (max (tr.timeAt i) tMin) tr.horizon)) /
        Real.log (tr.horizon / tMin) := by
  rw [ascoreLog_def]
  congr 1
  have hw : IntervalIntegrable (fun t : ℝ ↦ 1 / t) MeasureTheory.volume tMin tr.horizon := by
    have hinv : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) MeasureTheory.volume tMin tr.horizon :=
      intervalIntegrable_inv_iff.mpr
        (Or.inr (Set.notMem_uIcc_of_lt htMin.1 (htMin.1.trans htMin.2)))
    simpa only [one_div] using hinv
  have hmul_eq :
      (∫ t in tMin..tr.horizon, extSqueezedGap (tr.trajectory t) zRef / t) =
        ∫ t in tMin..tr.horizon, (1 / t) * extSqueezedGap (tr.trajectory t) zRef := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    ring
  rw [hmul_eq,
    tr.integral_mul_comp_trajectory (fun z ↦ extSqueezedGap z zRef) htMin.1.le htMin.2.le le_rfl hw]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hc_pos : ∀ k : ℕ, 0 < min (max (tr.timeAt k) tMin) tr.horizon := fun k ↦
    lt_min (lt_of_lt_of_le htMin.1 (le_max_right _ _)) tr.horizon_pos
  rw [integral_one_div_of_pos (hc_pos i) (hc_pos (i + 1))]

private lemma tendsto_log_horizon_div_atTop {Γ : ℝ} (hΓ : 0 < Γ) :
    Filter.Tendsto (fun t : ℝ ↦ Real.log (Γ / t)) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  have hdiv : Filter.Tendsto (fun t : ℝ ↦ Γ / t) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
    simpa [div_eq_mul_inv] using tendsto_const_nhds.pos_mul_atTop hΓ tendsto_inv_nhdsGT_zero
  exact Real.tendsto_log_atTop.comp hdiv

/-- Pre-incumbent dominance as `tMin → 0⁺`: for every incumbent trace `tr`,
`ascoreLog tr zRef tMin` converges to the initial instantaneous gap
`extSqueezedGap (tr.trajectory 0) zRef`. -/
theorem tendsto_ascoreLog_zero (tr : IncumbentTrace) (zRef : ℝ) :
    Filter.Tendsto (fun tMin ↦ ascoreLog tr zRef tMin)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (extSqueezedGap (tr.trajectory 0) zRef)) := by
  obtain ⟨δ, hδ_pos, hconst⟩ := tr.eventually_const_right 0
  let t₁ := min δ tr.horizon
  have ht₁_pos : 0 < t₁ := lt_min hδ_pos tr.horizon_pos
  have ht₁_le_δ : t₁ ≤ δ := min_le_left _ _
  have ht₁_le_Γ : t₁ ≤ tr.horizon := min_le_right _ _
  let tail := ∫ t in t₁..tr.horizon, extSqueezedGap (tr.trajectory t) zRef / t
  let c0 := extSqueezedGap (tr.trajectory 0) zRef
  let C := tail - c0 * Real.log (tr.horizon / t₁)
  have htend_rhs :
      Filter.Tendsto (fun tMin : ℝ ↦ c0 + C / Real.log (tr.horizon / tMin))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds c0) := by
    have hzero :
        Filter.Tendsto (fun tMin : ℝ ↦ C / Real.log (tr.horizon / tMin))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_log_horizon_div_atTop tr.horizon_pos)
    simpa using tendsto_const_nhds.add hzero
  refine htend_rhs.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT ht₁_pos] with tMin htMin
  have htMin_lt_Γ : tMin < tr.horizon := htMin.2.trans_le ht₁_le_Γ
  have hw1 : IntervalIntegrable (fun t : ℝ ↦ 1 / t) MeasureTheory.volume tMin t₁ := by
    have hinv : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) MeasureTheory.volume tMin t₁ :=
      intervalIntegrable_inv_iff.mpr
        (Or.inr (Set.notMem_uIcc_of_lt htMin.1 (htMin.1.trans htMin.2)))
    simpa only [one_div] using hinv
  have hw2 : IntervalIntegrable (fun t : ℝ ↦ 1 / t) MeasureTheory.volume t₁ tr.horizon := by
    have hinv : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) MeasureTheory.volume t₁ tr.horizon :=
      intervalIntegrable_inv_iff.mpr
        (Or.inr (Set.notMem_uIcc_of_lt ht₁_pos tr.horizon_pos))
    simpa only [one_div] using hinv
  have hi1 :
      IntervalIntegrable (fun t ↦ extSqueezedGap (tr.trajectory t) zRef / t)
        MeasureTheory.volume tMin t₁ := by
    have hm :
        IntervalIntegrable (fun t ↦ (1 / t) * extSqueezedGap (tr.trajectory t) zRef)
          MeasureTheory.volume tMin t₁ :=
      tr.intervalIntegrable_mul_comp (fun z ↦ extSqueezedGap z zRef)
        htMin.1.le htMin.2.le ht₁_le_Γ hw1
    refine hm.congr_ae (MeasureTheory.ae_of_all _ fun t ↦ ?_)
    dsimp only
    ring
  have hi2 :
      IntervalIntegrable (fun t ↦ extSqueezedGap (tr.trajectory t) zRef / t)
        MeasureTheory.volume t₁ tr.horizon := by
    have hm :
        IntervalIntegrable (fun t ↦ (1 / t) * extSqueezedGap (tr.trajectory t) zRef)
          MeasureTheory.volume t₁ tr.horizon :=
      tr.intervalIntegrable_mul_comp (fun z ↦ extSqueezedGap z zRef)
        ht₁_pos.le ht₁_le_Γ le_rfl hw2
    refine hm.congr_ae (MeasureTheory.ae_of_all _ fun t ↦ ?_)
    dsimp only
    ring
  have hhead :
      (∫ t in tMin..t₁, extSqueezedGap (tr.trajectory t) zRef / t) =
        c0 * Real.log (t₁ / tMin) := by
    have hcongr :
        (∫ t in tMin..t₁, extSqueezedGap (tr.trajectory t) zRef / t) =
          ∫ t in tMin..t₁, c0 * (1 / t) := by
      refine intervalIntegral.integral_congr_Ioo_of_le htMin.2.le fun t ht ↦ ?_
      have hmem : t ∈ Set.Ico (0 : ℝ) (0 + δ) :=
        ⟨htMin.1.le.trans ht.1.le, by linarith [ht.2]⟩
      rw [hconst t hmem, mul_one_div]
    rw [hcongr, intervalIntegral.integral_const_mul, integral_inv_tMin_horizon htMin.1 htMin.2.le]
  have hlog_eq :
      Real.log (t₁ / tMin) = Real.log (tr.horizon / tMin) - Real.log (tr.horizon / t₁) := by
    rw [Real.log_div ht₁_pos.ne' htMin.1.ne',
      Real.log_div tr.horizon_pos.ne' htMin.1.ne',
      Real.log_div tr.horizon_pos.ne' ht₁_pos.ne']
    ring
  have hlog_pos : 0 < Real.log (tr.horizon / tMin) :=
    log_div_pos_of_mem_Ioo ⟨htMin.1, htMin_lt_Γ⟩
  rw [ascoreLog_def, ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, hhead, hlog_eq]
  dsimp only [tail, C]
  field_simp [hlog_pos.ne']
  ring

/-- Delayed-incumbent specialization: whenever every retained event occurs strictly after `t = 0`,
`ascoreLog tr zRef tMin → 1` as `tMin → 0⁺`. -/
theorem tendsto_ascoreLog_zero_of_delayed (tr : IncumbentTrace) (zRef : ℝ)
    (hdelayed : ∀ e ∈ tr.events, 0 < e.time) :
    Filter.Tendsto (fun tMin ↦ ascoreLog tr zRef tMin)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have htop : tr.trajectory 0 = ⊤ := (tr.trajectory_eq_top_iff 0).mpr hdelayed
  have hlim := tendsto_ascoreLog_zero tr zRef
  rwa [htop, extSqueezedGap_top] at hlim

/-- Since `workedRun2` has no incumbent before `t = 5`, `ascoreLog workedRun2 zRef tMin → 1` as
`tMin → 0⁺`. -/
theorem tendsto_ascoreLog_workedRun2 (zRef : ℝ) :
    Filter.Tendsto (fun tMin ↦ ascoreLog workedRun2 zRef tMin)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  refine tendsto_ascoreLog_zero_of_delayed workedRun2 zRef fun e he ↦ ?_
  rw [workedRun2_events] at he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- As `tMin → 0⁺`, `ascoreLog workedRun3 10 tMin` converges to `squeezedGap 14 10 = 1 / 6`. -/
theorem tendsto_ascoreLog_workedRun3 :
    Filter.Tendsto (fun tMin ↦ ascoreLog workedRun3 10 tMin)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 6)) := by
  have h0 : workedRun3.trajectory 0 = ((14 : ℝ) : WithTop ℝ) := by
    have hle : workedRun3.trajectory 0 ≤ ((14 : ℝ) : WithTop ℝ) :=
      workedRun3.trajectory_le_of_mem (e := ⟨0, 14⟩) (by simp [workedRun3_events]) le_rfl
    have hge : ((14 : ℝ) : WithTop ℝ) ≤ workedRun3.trajectory 0 := by
      rw [IncumbentTrace.le_trajectory_iff]
      intro e he het
      rw [workedRun3_events] at he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact le_rfl
      all_goals exfalso; linarith
    exact le_antisymm hle hge
  have hval : extSqueezedGap (workedRun3.trajectory 0) 10 = 1 / 6 := by
    rw [h0, extSqueezedGap_coe, squeezedGap_def]
    norm_num
  simpa only [hval] using tendsto_ascoreLog_zero workedRun3 10

private lemma log_div_lt_of_pos {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Real.log (b / a) ≤
      (∑ i ∈ Finset.range 3, (1 - a / b) ^ (i + 1) / (i + 1)) +
        (1 - a / b) ^ 4 / (1 - (1 - a / b)) := by
  let x := 1 - a / b
  have hx0 : 0 < x := sub_pos.mpr ((div_lt_one (ha.trans hab)).mpr hab)
  have hx1 : x < 1 := sub_lt_self 1 (div_pos ha (ha.trans hab))
  have h1x : 1 - x = a / b := by ring
  have hlog : Real.log (b / a) = -Real.log (1 - x) := by
    rw [h1x, Real.log_div (ha.trans hab).ne' ha.ne', Real.log_div ha.ne' (ha.trans hab).ne']
    ring
  have hbound := Real.abs_log_sub_add_sum_range_le (x := x)
    (by rw [abs_of_pos hx0]; exact hx1) 3
  rw [abs_of_pos hx0] at hbound
  have hle := (abs_le.mp hbound).1
  rw [hlog]
  linarith

/-- Sign reversal at cutoff `tMin = 1` on `workedRun3`: `0 < ascoreLog workedRun3 10 1`. -/
theorem ascoreLog_workedRun3_one_pos : 0 < ascoreLog workedRun3 10 1 := by
  have htMin : (1 : ℝ) ∈ Set.Ioo 0 workedRun3.horizon := by
    rw [workedRun3_horizon]
    exact ⟨zero_lt_one, by norm_num⟩
  have hden : 0 < Real.log (workedRun3.horizon / 1) := log_div_pos_of_mem_Ioo htMin
  rw [ascoreLog_def]
  refine div_pos ?_ hden
  have hw : IntervalIntegrable (fun t : ℝ ↦ 1 / t) MeasureTheory.volume 1 30 := by
    have hinv : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) MeasureTheory.volume 1 30 :=
      intervalIntegrable_inv_iff.mpr
        (Or.inr (Set.notMem_uIcc_of_lt zero_lt_one (by norm_num)))
    simpa only [one_div] using hinv
  have hmul :
      (∫ t in (1 : ℝ)..workedRun3.horizon, extSqueezedGap (workedRun3.trajectory t) 10 / t) =
        ∫ t in (1 : ℝ)..30, (1 / t) * extSqueezedGap (workedRun3.trajectory t) 10 := by
    rw [workedRun3_horizon]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    ring
  rw [hmul, integral_mul_comp_workedRun3 (fun z ↦ extSqueezedGap z 10)
    zero_le_one (by norm_num) le_rfl hw]
  simp only [extSqueezedGap_coe, squeezedGap_def]
  norm_num [integral_one_div_of_pos]
  have h2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have h3_hi : Real.log 3 < (1.0986122888 : ℝ) := Real.log_three_lt_d9
  have h5_lo : (1.6094379123 : ℝ) < Real.log 5 := Real.log_five_gt_d9
  have h23 :
      Real.log (23 / 18) ≤
        (∑ i ∈ Finset.range 3, (1 - (18 : ℝ) / 23) ^ (i + 1) / (i + 1)) +
          (1 - (18 : ℝ) / 23) ^ 4 / (1 - (1 - (18 : ℝ) / 23)) := by
    simpa using log_div_lt_of_pos (a := 18) (b := 23) (by norm_num) (by norm_num)
  have h26 :
      Real.log (26 / 23) ≤
        (∑ i ∈ Finset.range 3, (1 - (23 : ℝ) / 26) ^ (i + 1) / (i + 1)) +
          (1 - (23 : ℝ) / 26) ^ 4 / (1 - (1 - (23 : ℝ) / 26)) := by
    simpa using log_div_lt_of_pos (a := 23) (b := 26) (by norm_num) (by norm_num)
  have h30 :
      Real.log (15 / 13) ≤
        (∑ i ∈ Finset.range 3, (1 - (13 : ℝ) / 15) ^ (i + 1) / (i + 1)) +
          (1 - (13 : ℝ) / 15) ^ 4 / (1 - (1 - (13 : ℝ) / 15)) := by
    simpa using log_div_lt_of_pos (a := 13) (b := 15) (by norm_num) (by norm_num)
  norm_num [Finset.sum_range_succ] at h23 h26 h30
  have hlog32 : Real.log (3 / 2) = Real.log 3 - Real.log 2 :=
    Real.log_div (by norm_num) (by norm_num)
  have hlog53 : Real.log (5 / 3) = Real.log 5 - Real.log 3 :=
    Real.log_div (by norm_num) (by norm_num)
  have hlog158 : Real.log (15 / 8) = Real.log 3 + Real.log 5 - 3 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num),
      show (15 : ℝ) = 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    norm_num
  have hlog65 : Real.log (6 / 5) = Real.log 2 + Real.log 3 - Real.log 5 := by
    rw [Real.log_div (by norm_num) (by norm_num),
      show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  rw [hlog32, hlog53, hlog158, hlog65]
  linarith

/-- Sign reversal between uniform and early-weighted logarithmic primal integrals on `workedRun3`
at `zRef = 10`: `ascore workedRun3 10 < 0` while `0 < ascoreLog workedRun3 10 1`. -/
theorem ascore_workedRun3_neg_and_ascoreLog_pos :
    ascore workedRun3 10 < 0 ∧ 0 < ascoreLog workedRun3 10 1 :=
  ⟨ascore_workedRun3_neg, ascoreLog_workedRun3_one_pos⟩

/-- Cutoff sensitivity on `workedRun3`: at `tMin = 5` the early-weighted logarithmic score is
strictly negative, opposite in sign to `tMin = 1`. -/
theorem ascoreLog_workedRun3_five_neg : ascoreLog workedRun3 10 5 < 0 := by
  have htMin : (5 : ℝ) ∈ Set.Ioo 0 workedRun3.horizon := by
    rw [workedRun3_horizon]
    exact ⟨by norm_num, by norm_num⟩
  have hden : 0 < Real.log (workedRun3.horizon / 5) := log_div_pos_of_mem_Ioo htMin
  rw [ascoreLog_def]
  refine div_neg_of_neg_of_pos ?_ hden
  have hw : IntervalIntegrable (fun t : ℝ ↦ 1 / t) MeasureTheory.volume 5 30 := by
    have hinv : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) MeasureTheory.volume 5 30 :=
      intervalIntegrable_inv_iff.mpr
        (Or.inr (Set.notMem_uIcc_of_lt (by norm_num) (by norm_num)))
    simpa only [one_div] using hinv
  have hmul :
      (∫ t in (5 : ℝ)..workedRun3.horizon, extSqueezedGap (workedRun3.trajectory t) 10 / t) =
        ∫ t in (5 : ℝ)..30, (1 / t) * extSqueezedGap (workedRun3.trajectory t) 10 := by
    rw [workedRun3_horizon]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    ring
  rw [hmul, integral_mul_comp_workedRun3 (fun z ↦ extSqueezedGap z 10)
    (by norm_num) (by norm_num) le_rfl hw]
  simp only [extSqueezedGap_coe, squeezedGap_def]
  norm_num [integral_one_div_of_pos]
  have h1 : 0 < Real.log (15 / 8) := Real.log_pos (by norm_num)
  have h2 : 0 < Real.log (6 / 5) := Real.log_pos (by norm_num)
  have h3 : 0 < Real.log (23 / 18) := Real.log_pos (by norm_num)
  have h4 : 0 < Real.log (26 / 23) := Real.log_pos (by norm_num)
  have h5 : 0 < Real.log (15 / 13) := Real.log_pos (by norm_num)
  linarith

/-! ### Section 5: End-Weighted Logarithmic Primal Integral (`\label{eq:ascore-end}`) -/

/-- End-weighted logarithmic primal integral $\Lambda_{\mathrm{end}}$ with remaining-time cutoff
`tCut`. -/
noncomputable def ascoreEnd (tr : IncumbentTrace) (zRef tCut : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..(tr.horizon - tCut),
    extSqueezedGap (tr.trajectory t) zRef / (tr.horizon - t)) /
    Real.log (tr.horizon / tCut)

theorem ascoreEnd_def (tr : IncumbentTrace) (zRef tCut : ℝ) :
    ascoreEnd tr zRef tCut =
      (∫ t in (0 : ℝ)..(tr.horizon - tCut),
        extSqueezedGap (tr.trajectory t) zRef / (tr.horizon - t)) /
        Real.log (tr.horizon / tCut) := by
  rfl

/-- Truncated end-logarithmic weight `w(t) = 1 / (Γ - t)` on `[0, Γ - tCut]` and `0` on
`(Γ - tCut, Γ]`. -/
noncomputable def endLogWeight (Γ tCut t : ℝ) : ℝ :=
  if t ≤ Γ - tCut then 1 / (Γ - t) else 0

theorem endLogWeight_def (Γ tCut t : ℝ) :
    endLogWeight Γ tCut t = if t ≤ Γ - tCut then 1 / (Γ - t) else 0 := by
  rfl

@[simp, grind =]
theorem endLogWeight_of_le {Γ tCut t : ℝ} (h : t ≤ Γ - tCut) :
    endLogWeight Γ tCut t = (Γ - t)⁻¹ := by
  simp [endLogWeight, h]

@[simp, grind =]
theorem endLogWeight_of_lt {Γ tCut t : ℝ} (h : Γ - tCut < t) :
    endLogWeight Γ tCut t = 0 := by
  simp [endLogWeight, h.not_ge]

/-- Normalizer of the end-weighted logarithmic integral:
`∫ t in (0 : ℝ)..(Γ - tCut), 1 / (Γ - t) = Real.log (Γ / tCut)` for `0 < tCut ≤ Γ`. -/
theorem integral_inv_sub_horizon {tCut Γ : ℝ} (htCut : 0 < tCut) (hΓ : tCut ≤ Γ) :
    (∫ t in (0 : ℝ)..(Γ - tCut), (1 / (Γ - t) : ℝ)) = Real.log (Γ / tCut) := by
  rw [intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ 1 / u) Γ]
  have h1 : Γ - (Γ - tCut) = tCut := by ring
  have h2 : Γ - 0 = Γ := sub_zero Γ
  rw [h1, h2]
  exact integral_inv_tMin_horizon htCut hΓ

/-- Equal multiplicative remaining-time intervals `[Γ - k * u, Γ - u]` receive equal logarithmic
weight `Real.log k`, independent of `u > 0` (`1 ≤ k`). -/
theorem integral_inv_sub_mul_interval {Γ u k : ℝ} (hu : 0 < u) (hk : 1 ≤ k) :
    (∫ t in (Γ - k * u)..(Γ - u), (1 / (Γ - t) : ℝ)) = Real.log k := by
  rw [intervalIntegral.integral_comp_sub_left (fun s : ℝ ↦ 1 / s) Γ]
  have h1 : Γ - (Γ - u) = u := by ring
  have h2 : Γ - (Γ - k * u) = k * u := by ring
  rw [h1, h2]
  exact integral_inv_mul_interval hu hk

private lemma endLogWeight_nonneg {Γ tCut : ℝ} (htCut : 0 < tCut) (t : ℝ) :
    0 ≤ endLogWeight Γ tCut t := by
  by_cases h : t ≤ Γ - tCut
  · rw [endLogWeight_of_le h]
    exact inv_nonneg.mpr (by linarith)
  · rw [endLogWeight_of_lt (lt_of_not_ge h)]

/-- Interval integrability of the truncated end-logarithmic weight `endLogWeight Γ tCut` on
`[0, Γ]` for `0 < tCut ≤ Γ`. -/
theorem intervalIntegrable_endLogWeight {tCut Γ : ℝ} (htCut : 0 < tCut) (hΓ : tCut ≤ Γ) :
    IntervalIntegrable (endLogWeight Γ tCut) MeasureTheory.volume 0 Γ := by
  have h1 : IntervalIntegrable (endLogWeight Γ tCut) MeasureTheory.volume 0 (Γ - tCut) := by
    have hcont : ContinuousOn (fun t : ℝ ↦ (Γ - t)⁻¹) (Set.uIcc (0 : ℝ) (Γ - tCut)) := by
      refine (continuous_const.sub continuous_id).continuousOn.inv₀ fun t ht ↦ ?_
      rw [Set.uIcc_of_le (sub_nonneg.mpr hΓ)] at ht
      change Γ - t ≠ 0
      linarith [ht.2]
    have hci :
        IntervalIntegrable (fun t : ℝ ↦ (Γ - t)⁻¹) MeasureTheory.volume 0 (Γ - tCut) :=
      hcont.intervalIntegrable
    refine hci.congr fun t ht ↦ ?_
    rw [Set.uIoc_of_le (sub_nonneg.mpr hΓ)] at ht
    exact (endLogWeight_of_le ht.2).symm
  have h2 : IntervalIntegrable (endLogWeight Γ tCut) MeasureTheory.volume (Γ - tCut) Γ := by
    have hc : IntervalIntegrable (fun _ : ℝ ↦ (0 : ℝ)) MeasureTheory.volume (Γ - tCut) Γ :=
      intervalIntegrable_const
    refine hc.congr_uIoo ?_
    rw [Set.uIoo_of_le (sub_le_self Γ htCut.le)]
    intro t ht
    exact (endLogWeight_of_lt ht.1).symm
  exact h1.trans h2

/-- Integral normalizer of `endLogWeight Γ tCut` over `[0, Γ]` equals `Real.log (Γ / tCut)` for
`0 < tCut ≤ Γ`. -/
theorem integral_endLogWeight {tCut Γ : ℝ} (htCut : 0 < tCut) (hΓ : tCut ≤ Γ) :
    (∫ t in (0 : ℝ)..Γ, endLogWeight Γ tCut t) = Real.log (Γ / tCut) := by
  have h0_sub : 0 ≤ Γ - tCut := sub_nonneg.mpr hΓ
  have hsub_Γ : Γ - tCut ≤ Γ := sub_le_self Γ htCut.le
  have h0_Γ : 0 ≤ Γ := htCut.le.trans hΓ
  have h1 : IntervalIntegrable (endLogWeight Γ tCut) MeasureTheory.volume 0 (Γ - tCut) :=
    (intervalIntegrable_endLogWeight htCut hΓ).mono_set
      (by rw [Set.uIcc_of_le h0_sub, Set.uIcc_of_le h0_Γ]; exact Set.Icc_subset_Icc_right hsub_Γ)
  have h2 : IntervalIntegrable (endLogWeight Γ tCut) MeasureTheory.volume (Γ - tCut) Γ :=
    (intervalIntegrable_endLogWeight htCut hΓ).mono_set
      (by rw [Set.uIcc_of_le hsub_Γ, Set.uIcc_of_le h0_Γ]; exact Set.Icc_subset_Icc_left h0_sub)
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hint1 : (∫ t in (0 : ℝ)..(Γ - tCut), endLogWeight Γ tCut t) = Real.log (Γ / tCut) := by
    have hcongr :
        (∫ t in (0 : ℝ)..(Γ - tCut), endLogWeight Γ tCut t) =
          ∫ t in (0 : ℝ)..(Γ - tCut), (1 / (Γ - t) : ℝ) :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [Set.uIcc_of_le h0_sub] at ht
        rw [endLogWeight_of_le ht.2, one_div]
    rw [hcongr, integral_inv_sub_horizon htCut hΓ]
  have hint2 : (∫ t in (Γ - tCut)..Γ, endLogWeight Γ tCut t) = 0 := by
    have hcongr :
        (∫ t in (Γ - tCut)..Γ, endLogWeight Γ tCut t) = ∫ _ in (Γ - tCut)..Γ, (0 : ℝ) :=
      intervalIntegral.integral_congr_Ioo_of_le hsub_Γ fun t ht ↦ endLogWeight_of_lt ht.1
    rw [hcongr, intervalIntegral.integral_zero]
  rw [hint1, hint2, add_zero]

/-- `ascoreEnd` belongs to the general weighted family
`ascoreWeighted (endLogWeight tr.horizon tCut)`. -/
theorem ascoreEnd_eq_ascoreWeighted (tr : IncumbentTrace) (zRef : ℝ) {tCut : ℝ}
    (htCut : tCut ∈ Set.Ioo 0 tr.horizon) :
    ascoreEnd tr zRef tCut = ascoreWeighted (endLogWeight tr.horizon tCut) tr zRef := by
  rw [ascoreEnd_def, ascoreWeighted_def, integral_endLogWeight htCut.1 htCut.2.le]
  congr 1
  have h0_sub : 0 ≤ tr.horizon - tCut := sub_nonneg.mpr htCut.2.le
  have hsub_Γ : tr.horizon - tCut ≤ tr.horizon := sub_le_self tr.horizon htCut.1.le
  have h1 :
      IntervalIntegrable
        (fun t ↦ endLogWeight tr.horizon tCut t * extSqueezedGap (tr.trajectory t) zRef)
        MeasureTheory.volume 0 (tr.horizon - tCut) :=
    tr.intervalIntegrable_mul_comp (fun z ↦ extSqueezedGap z zRef) le_rfl h0_sub hsub_Γ
      ((intervalIntegrable_endLogWeight htCut.1 htCut.2.le).mono_set
        (by rw [Set.uIcc_of_le h0_sub, Set.uIcc_of_le tr.horizon_pos.le];
            exact Set.Icc_subset_Icc_right hsub_Γ))
  have h2 :
      IntervalIntegrable
        (fun t ↦ endLogWeight tr.horizon tCut t * extSqueezedGap (tr.trajectory t) zRef)
        MeasureTheory.volume (tr.horizon - tCut) tr.horizon :=
    tr.intervalIntegrable_mul_comp (fun z ↦ extSqueezedGap z zRef) h0_sub hsub_Γ le_rfl
      ((intervalIntegrable_endLogWeight htCut.1 htCut.2.le).mono_set
        (by rw [Set.uIcc_of_le hsub_Γ, Set.uIcc_of_le tr.horizon_pos.le];
            exact Set.Icc_subset_Icc_left h0_sub))
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hint1 :
      (∫ t in (0 : ℝ)..(tr.horizon - tCut),
        extSqueezedGap (tr.trajectory t) zRef / (tr.horizon - t)) =
        ∫ t in (0 : ℝ)..(tr.horizon - tCut),
          endLogWeight tr.horizon tCut t * extSqueezedGap (tr.trajectory t) zRef := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le h0_sub] at ht
    rw [endLogWeight_of_le ht.2, div_eq_inv_mul]
  have hint2 :
      (∫ t in (tr.horizon - tCut)..tr.horizon,
        endLogWeight tr.horizon tCut t * extSqueezedGap (tr.trajectory t) zRef) = 0 := by
    have hcongr :
        (∫ t in (tr.horizon - tCut)..tr.horizon,
          endLogWeight tr.horizon tCut t * extSqueezedGap (tr.trajectory t) zRef) =
          ∫ _ in (tr.horizon - tCut)..tr.horizon, (0 : ℝ) :=
      intervalIntegral.integral_congr_Ioo_of_le hsub_Γ fun t ht ↦ by
        rw [endLogWeight_of_lt ht.1, zero_mul]
    rw [hcongr, intervalIntegral.integral_zero]
  rw [hint1, hint2, add_zero]

/-- Upper bound `ascoreEnd tr zRef tCut ≤ 1` for `0 < zRef` and `tCut ∈ Set.Ioo 0 tr.horizon`. -/
theorem ascoreEnd_le_one (tr : IncumbentTrace) {zRef tCut : ℝ} (hRef : 0 < zRef)
    (htCut : tCut ∈ Set.Ioo 0 tr.horizon) :
    ascoreEnd tr zRef tCut ≤ 1 := by
  rw [ascoreEnd_eq_ascoreWeighted tr zRef htCut]
  exact ascoreWeighted_le_one (endLogWeight tr.horizon tCut) tr hRef
    (intervalIntegrable_endLogWeight htCut.1 htCut.2.le)
    (fun t _ ↦ endLogWeight_nonneg htCut.1 t)
    (by rw [integral_endLogWeight htCut.1 htCut.2.le]; exact log_div_pos_of_mem_Ioo htCut)

/-- Strict lower bound `-1 < ascoreEnd tr zRef tCut` for `0 < zRef` and
`tCut ∈ Set.Ioo 0 tr.horizon`. -/
theorem neg_one_lt_ascoreEnd (tr : IncumbentTrace) {zRef tCut : ℝ} (hRef : 0 < zRef)
    (htCut : tCut ∈ Set.Ioo 0 tr.horizon) :
    -1 < ascoreEnd tr zRef tCut := by
  rw [ascoreEnd_eq_ascoreWeighted tr zRef htCut]
  exact neg_one_lt_ascoreWeighted (endLogWeight tr.horizon tCut) tr hRef
    (intervalIntegrable_endLogWeight htCut.1 htCut.2.le)
    (fun t _ ↦ endLogWeight_nonneg htCut.1 t)
    (by rw [integral_endLogWeight htCut.1 htCut.2.le]; exact log_div_pos_of_mem_Ioo htCut)

/-- Range of `ascoreEnd`: `ascoreEnd tr zRef tCut ∈ Set.Ioc (-1) 1` for `0 < zRef` and
`tCut ∈ Set.Ioo 0 tr.horizon`. -/
theorem ascoreEnd_mem_Ioc (tr : IncumbentTrace) {zRef tCut : ℝ} (hRef : 0 < zRef)
    (htCut : tCut ∈ Set.Ioo 0 tr.horizon) :
    ascoreEnd tr zRef tCut ∈ Set.Ioc (-1) 1 :=
  ⟨neg_one_lt_ascoreEnd tr hRef htCut, ascoreEnd_le_one tr hRef htCut⟩

/-- Pointwise trajectory dominance monotonicity for `ascoreEnd`. -/
theorem ascoreEnd_mono_trajectory {tr₁ tr₂ : IncumbentTrace} {zRef tCut : ℝ}
    (hΓ : tr₁.horizon = tr₂.horizon) (hRef : 0 < zRef) (htCut : tCut ∈ Set.Ioo 0 tr₁.horizon)
    (hdom : ∀ t ∈ Set.Icc 0 tr₁.horizon, tr₁.trajectory t ≤ tr₂.trajectory t) :
    ascoreEnd tr₁ zRef tCut ≤ ascoreEnd tr₂ zRef tCut := by
  have htCut2 : tCut ∈ Set.Ioo 0 tr₂.horizon := hΓ ▸ htCut
  rw [ascoreEnd_eq_ascoreWeighted tr₁ zRef htCut, ascoreEnd_eq_ascoreWeighted tr₂ zRef htCut2,
    ← hΓ]
  exact ascoreWeighted_mono_trajectory hΓ hRef
    (intervalIntegrable_endLogWeight htCut.1 htCut.2.le)
    (fun t _ ↦ endLogWeight_nonneg htCut.1 t)
    (by rw [integral_endLogWeight htCut.1 htCut.2.le]; exact log_div_pos_of_mem_Ioo htCut) hdom

private lemma intervalIntegrable_one_div_sub {Γ a b : ℝ} (ha : a < Γ) (hb : b < Γ) :
    IntervalIntegrable (fun t : ℝ ↦ 1 / (Γ - t)) MeasureTheory.volume a b := by
  have hcont : ContinuousOn (fun t : ℝ ↦ (Γ - t)⁻¹) (Set.uIcc a b) := by
    refine (continuous_const.sub continuous_id).continuousOn.inv₀ fun t ht ↦ ?_
    have hlt : t < Γ := by
      rcases Set.mem_uIcc.mp ht with h | h
      · exact h.2.trans_lt hb
      · exact h.2.trans_lt ha
    change Γ - t ≠ 0
    exact sub_ne_zero.mpr hlt.ne'
  simpa only [one_div] using hcont.intervalIntegrable

private lemma integral_one_div_sub {Γ a b : ℝ} (ha : a < Γ) (hb : b < Γ) :
    (∫ t in a..b, (1 / (Γ - t) : ℝ)) = Real.log ((Γ - a) / (Γ - b)) := by
  rw [intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ 1 / u) Γ]
  exact integral_one_div_of_pos (sub_pos.mpr hb) (sub_pos.mpr ha)

/-- Exact closed-form finite-sum evaluation of `ascoreEnd tr zRef tCut` over the clamped
breakpoint intervals in `[0, tr.horizon - tCut]`. -/
theorem ascoreEnd_eq_sum (tr : IncumbentTrace) (zRef : ℝ) {tCut : ℝ}
    (htCut : tCut ∈ Set.Ioo 0 tr.horizon) :
    ascoreEnd tr zRef tCut =
      (∑ i ∈ Finset.range (tr.events.length + 1),
        extSqueezedGap (tr.stateAt i) zRef *
          Real.log
            ((tr.horizon - min (tr.timeAt i) (tr.horizon - tCut)) /
              (tr.horizon - min (tr.timeAt (i + 1)) (tr.horizon - tCut)))) /
        Real.log (tr.horizon / tCut) := by
  rw [ascoreEnd_def]
  congr 1
  have h0_sub : 0 ≤ tr.horizon - tCut := sub_nonneg.mpr htCut.2.le
  have hsub_Γ : tr.horizon - tCut ≤ tr.horizon := sub_le_self tr.horizon htCut.1.le
  have hw : IntervalIntegrable (fun t : ℝ ↦ 1 / (tr.horizon - t))
      MeasureTheory.volume 0 (tr.horizon - tCut) :=
    intervalIntegrable_one_div_sub tr.horizon_pos (sub_lt_self tr.horizon htCut.1)
  have hmul_eq :
      (∫ t in (0 : ℝ)..(tr.horizon - tCut),
        extSqueezedGap (tr.trajectory t) zRef / (tr.horizon - t)) =
        ∫ t in (0 : ℝ)..(tr.horizon - tCut),
          (1 / (tr.horizon - t)) * extSqueezedGap (tr.trajectory t) zRef := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    ring
  rw [hmul_eq, tr.integral_mul_comp_trajectory (fun z ↦ extSqueezedGap z zRef) le_rfl h0_sub
    hsub_Γ hw]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [max_eq_left (tr.timeAt_nonneg i), max_eq_left (tr.timeAt_nonneg (i + 1))]
  have hlt : ∀ k : ℕ, min (tr.timeAt k) (tr.horizon - tCut) < tr.horizon := fun k ↦
    lt_of_le_of_lt (min_le_right _ _) (sub_lt_self tr.horizon htCut.1)
  rw [integral_one_div_sub (hlt i) (hlt (i + 1))]

/-- Endpoint convergence as `tCut → 0⁺`: whenever `tr.trajectory` is constant on a neighborhood
`[tr.horizon - δ, tr.horizon]` of the deadline, `ascoreEnd tr zRef tCut` converges to the final
instantaneous gap `extSqueezedGap (tr.trajectory tr.horizon) zRef`. -/
theorem tendsto_ascoreEnd_of_const_near_horizon (tr : IncumbentTrace) (zRef : ℝ)
    (hconst : ∃ δ ∈ Set.Ioo 0 tr.horizon,
      ∀ t ∈ Set.Icc (tr.horizon - δ) tr.horizon, tr.trajectory t = tr.trajectory tr.horizon) :
    Filter.Tendsto (fun tCut ↦ ascoreEnd tr zRef tCut)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (extSqueezedGap (tr.trajectory tr.horizon) zRef)) := by
  obtain ⟨δ, hδ, hconst⟩ := hconst
  let t₀ := tr.horizon - δ
  have ht₀_pos : 0 < t₀ := sub_pos.mpr hδ.2
  have ht₀_lt : t₀ < tr.horizon := sub_lt_self tr.horizon hδ.1
  let head := ∫ t in (0 : ℝ)..t₀, extSqueezedGap (tr.trajectory t) zRef / (tr.horizon - t)
  let cEnd := extSqueezedGap (tr.trajectory tr.horizon) zRef
  let C := head - cEnd * Real.log (tr.horizon / δ)
  have htend_rhs :
      Filter.Tendsto (fun tCut : ℝ ↦ cEnd + C / Real.log (tr.horizon / tCut))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds cEnd) := by
    have hzero :
        Filter.Tendsto (fun tCut : ℝ ↦ C / Real.log (tr.horizon / tCut))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_log_horizon_div_atTop tr.horizon_pos)
    simpa using tendsto_const_nhds.add hzero
  refine htend_rhs.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hδ.1] with tCut htCut
  have htCut_lt_Γ : tCut < tr.horizon := htCut.2.trans hδ.2
  have ht₀_le_sub : t₀ ≤ tr.horizon - tCut := sub_le_sub_left htCut.2.le tr.horizon
  have hsub_lt_Γ : tr.horizon - tCut < tr.horizon := sub_lt_self tr.horizon htCut.1
  have hsub_le_Γ : tr.horizon - tCut ≤ tr.horizon := hsub_lt_Γ.le
  have hw1 : IntervalIntegrable (fun t : ℝ ↦ 1 / (tr.horizon - t)) MeasureTheory.volume 0 t₀ :=
    intervalIntegrable_one_div_sub tr.horizon_pos ht₀_lt
  have hw2 :
      IntervalIntegrable (fun t : ℝ ↦ 1 / (tr.horizon - t))
        MeasureTheory.volume t₀ (tr.horizon - tCut) :=
    intervalIntegrable_one_div_sub ht₀_lt hsub_lt_Γ
  have hi1 :
      IntervalIntegrable (fun t ↦ extSqueezedGap (tr.trajectory t) zRef / (tr.horizon - t))
        MeasureTheory.volume 0 t₀ := by
    have hm :
        IntervalIntegrable
          (fun t ↦ (1 / (tr.horizon - t)) * extSqueezedGap (tr.trajectory t) zRef)
          MeasureTheory.volume 0 t₀ :=
      tr.intervalIntegrable_mul_comp (fun z ↦ extSqueezedGap z zRef)
        le_rfl ht₀_pos.le ht₀_lt.le hw1
    refine hm.congr_ae (MeasureTheory.ae_of_all _ fun t ↦ ?_)
    dsimp only
    ring
  have hi2 :
      IntervalIntegrable (fun t ↦ extSqueezedGap (tr.trajectory t) zRef / (tr.horizon - t))
        MeasureTheory.volume t₀ (tr.horizon - tCut) := by
    have hm :
        IntervalIntegrable
          (fun t ↦ (1 / (tr.horizon - t)) * extSqueezedGap (tr.trajectory t) zRef)
          MeasureTheory.volume t₀ (tr.horizon - tCut) :=
      tr.intervalIntegrable_mul_comp (fun z ↦ extSqueezedGap z zRef)
        ht₀_pos.le ht₀_le_sub hsub_le_Γ hw2
    refine hm.congr_ae (MeasureTheory.ae_of_all _ fun t ↦ ?_)
    dsimp only
    ring
  have htail :
      (∫ t in t₀..(tr.horizon - tCut),
        extSqueezedGap (tr.trajectory t) zRef / (tr.horizon - t)) =
        cEnd * Real.log (δ / tCut) := by
    have hcongr :
        (∫ t in t₀..(tr.horizon - tCut),
          extSqueezedGap (tr.trajectory t) zRef / (tr.horizon - t)) =
          ∫ t in t₀..(tr.horizon - tCut), cEnd * (1 / (tr.horizon - t)) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le ht₀_le_sub] at ht
      have hmem : t ∈ Set.Icc (tr.horizon - δ) tr.horizon :=
        ⟨ht.1, ht.2.trans hsub_le_Γ⟩
      rw [hconst t hmem, mul_one_div]
    rw [hcongr, intervalIntegral.integral_const_mul, integral_one_div_sub ht₀_lt hsub_lt_Γ]
    have hnum : tr.horizon - t₀ = δ := by simp [t₀]
    have hden : tr.horizon - (tr.horizon - tCut) = tCut := by ring
    rw [hnum, hden]
  have hlog_eq :
      Real.log (δ / tCut) = Real.log (tr.horizon / tCut) - Real.log (tr.horizon / δ) := by
    rw [Real.log_div hδ.1.ne' htCut.1.ne',
      Real.log_div tr.horizon_pos.ne' htCut.1.ne',
      Real.log_div tr.horizon_pos.ne' hδ.1.ne']
    ring
  have hlog_pos : 0 < Real.log (tr.horizon / tCut) :=
    log_div_pos_of_mem_Ioo ⟨htCut.1, htCut_lt_Γ⟩
  rw [ascoreEnd_def, ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, htail, hlog_eq]
  dsimp only [head, C]
  field_simp [hlog_pos.ne']
  ring

/-- Endpoint convergence for traces whose retained events all occur strictly before `tr.horizon`. -/
theorem tendsto_ascoreEnd_of_events_lt_horizon (tr : IncumbentTrace) (zRef : ℝ)
    (hlt : ∀ e ∈ tr.events, e.time < tr.horizon) :
    Filter.Tendsto (fun tCut ↦ ascoreEnd tr zRef tCut)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (extSqueezedGap (tr.trajectory tr.horizon) zRef)) :=
  tendsto_ascoreEnd_of_const_near_horizon tr zRef (tr.eventually_const_near_horizon_of_lt hlt)

/-- As `tCut → 0⁺`, `ascoreEnd workedRun3 10 tCut` converges to `-1 / 3`. -/
theorem tendsto_ascoreEnd_workedRun3 :
    Filter.Tendsto (fun tCut ↦ ascoreEnd workedRun3 10 tCut)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-1 / 3)) := by
  have hlim := tendsto_ascoreEnd_of_events_lt_horizon workedRun3 10 workedRun3_events_lt_horizon
  have hval : extSqueezedGap (workedRun3.trajectory workedRun3.horizon) 10 = -1 / 3 := by
    rw [workedRun3_horizon, workedRun3_trajectory_thirty, extSqueezedGap_coe, squeezedGap_def]
    norm_num
  simpa only [hval] using hlim

/-- Equal-uniform-score separation: two trajectories can share the exact same horizon and uniform
`ascore`, while the late steep improver finishes strictly better and receives a strictly lower
(better) `ascoreEnd`. -/
theorem exists_equal_ascore_separated_by_ascoreEnd :
    ∃ (trEarly trLate : IncumbentTrace),
      trEarly.horizon = trLate.horizon ∧
        ascore trEarly 1 = ascore trLate 1 ∧
        trLate.trajectory trLate.horizon < trEarly.trajectory trEarly.horizon ∧
        ∃ tCut ∈ Set.Ioo 0 trLate.horizon, ascoreEnd trLate 1 tCut < ascoreEnd trEarly 1 tCut := by
  let trEarly := IncumbentTrace.const 2 (by norm_num) 1 (by norm_num)
  let trLate := IncumbentTrace.twoStep 2 0 2 1 (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨trEarly, trLate, ?_, ?_, ?_, 1 / 4, ?_, ?_⟩
  · rw [IncumbentTrace.const_horizon, IncumbentTrace.twoStep_horizon]
  · have hE : ascore trEarly 1 = 0 := ascore_const_self 2 (by norm_num) 1 (by norm_num)
    have hL : ascore trLate 1 = 0 := by
      rw [ascore_eq_sum]
      have hlen : trLate.events.length = 2 := by simp [trLate, IncumbentTrace.twoStep_events]
      rw [hlen]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        IncumbentTrace.stateAt_def, IncumbentTrace.timeAt_def, IncumbentTrace.twoStep_events,
        IncumbentTrace.twoStep_horizon, trLate]
      norm_num
      rw [show (2 : WithTop ℝ) = ((2 : ℝ) : WithTop ℝ) from rfl]
      simp only [extSqueezedGap_coe, squeezedGap_def]
      norm_num
    rw [hE, hL]
  · rw [IncumbentTrace.const_horizon, IncumbentTrace.twoStep_horizon,
      IncumbentTrace.trajectory_const, IncumbentTrace.trajectory_twoStep]
    norm_num
  · rw [IncumbentTrace.twoStep_horizon]
    exact ⟨by norm_num, by norm_num⟩
  · have hE_end : ascoreEnd trEarly 1 (1 / 4) = 0 := by
      rw [ascoreEnd_def]
      have hcongr :
          (∫ t in (0 : ℝ)..(trEarly.horizon - 1 / 4),
            extSqueezedGap (trEarly.trajectory t) 1 / (trEarly.horizon - t)) =
            ∫ _ in (0 : ℝ)..(trEarly.horizon - 1 / 4), (0 : ℝ) := by
        refine intervalIntegral.integral_congr_Ioo_of_le (by
          rw [IncumbentTrace.const_horizon]; norm_num) fun t ht ↦ ?_
        simp only [trEarly, IncumbentTrace.trajectory_const, ht.1.le, ↓reduceIte,
          extSqueezedGap_coe, squeezedGap_self, zero_div]
      rw [hcongr, intervalIntegral.integral_zero, zero_div]
    have hL_end : ascoreEnd trLate 1 (1 / 4) = -1 / 9 := by
      have htCut : (1 / 4 : ℝ) ∈ Set.Ioo 0 trLate.horizon := by
        rw [IncumbentTrace.twoStep_horizon]
        exact ⟨by norm_num, by norm_num⟩
      rw [ascoreEnd_eq_sum trLate 1 htCut]
      have hlen : trLate.events.length = 2 := by simp [trLate, IncumbentTrace.twoStep_events]
      rw [hlen]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        IncumbentTrace.stateAt_def, IncumbentTrace.timeAt_def, IncumbentTrace.twoStep_events,
        IncumbentTrace.twoStep_horizon, trLate]
      norm_num
      rw [show (2 : WithTop ℝ) = ((2 : ℝ) : WithTop ℝ) from rfl]
      simp only [extSqueezedGap_coe, squeezedGap_def]
      norm_num
      have hlog4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        norm_num
      have hlog8 : Real.log 8 = 3 * Real.log 2 := by
        rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
        norm_num
      have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
      rw [hlog4, hlog8]
      field_simp [hlog2_ne]
      ring
    rw [hE_end, hL_end]
    norm_num

end Papers.arxiv_2608_18288

end
