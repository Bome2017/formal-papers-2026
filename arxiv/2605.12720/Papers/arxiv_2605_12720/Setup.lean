module

/- Source paper attribution (adapted work):
   Authors: Ashwin Ram and Aaditya Ramdas.
   Title: "Optimal sequential tests yield log-optimal e-processes", arXiv:2605.12720 (v1),
   https://arxiv.org/abs/2605.12720v1. Copyright (c) 2026 Ashwin Ram and Aaditya Ramdas.
   Source paper license: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties per
   Section 5 (Disclaimer of Warranties and Limitation of Liability).
   Adaptation: This Lean 4 module is an AI-generated formalization adapted from the source
   preprint; no endorsement by the original authors is implied. -/

public import PaperLib.Statistics.Sequential.EProcess
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog

import TauCeti.Probability.Process.StoppedValue

/-!
# Problem Setup and WAIT Aggregation

This module formalizes the foundational objects and validity results for Weighted Aggregates of
Indicators of stopping Times (WAIT e-processes) over composite null hypotheses on discrete-time
filtered measurable spaces:

- **Level schedules and log-levels**: logarithmic thresholds `logLevel α k = log (1 / α k)` and
  decreasing level schedules `IsLevelSchedule α` converging to `0` in `(0, 1)`, with positivity,
  monotonicity, divergence to `+∞`, and level-set finiteness.
- **Sequential test families and pathwise rates**: `IsSequentialTestFamily` controlling worst-case
  Type-I error `⨆ P ∈ P₀, P {ω | τ k ω < ⊤} ≤ ENNReal.ofReal (α k)` across a composite null `P₀`,
  and `HasAlmostSureRate` capturing almost-sure stopping-time scaling under an alternative `Q`.
- **Composite e-processes and strict positivity shifts**: real-valued `IsCompositeEProcess` (with
  equivalence to expectation control at everywhere-finite stopping times via Fatou truncation),
  extended-nonnegative `IsCompositeENNRealEProcess` and its `toReal` bridge, and the strictly
  positive convex mixture `posShiftProcess η E` preserving validity and logarithmic growth.
- **WAIT aggregation, weight profiles, and log-growth modes**: subprobability weight sequences
  `IsSubprobWeightSeq`, WAIT processes `waitProcess` and `waitRealProcess`, cumulative weight
  profiles `weightProfileENNReal` and `weightProfile`, finite-sum and profile sandwich lemmas, and
  extended-logarithm growth predicates `HasProfileExponent`, `HasLogGrowthAE`, `HasLogGrowthInProb`.
- **Validity, consistency transfer, and universal profile upper bound**: composite e-process
  validity and monotonicity of WAIT aggregates, almost-sure divergence under divergent tail weights,
  and the universal bound `W(x) ≤ exp x` forcing any profile exponent to satisfy `ρ ≤ 1`.

## Main declarations

- `Papers.arxiv_2605_12720.logLevel`, `Papers.arxiv_2605_12720.IsLevelSchedule`
- `Papers.arxiv_2605_12720.IsSequentialTestFamily`, `Papers.arxiv_2605_12720.HasAlmostSureRate`
- `Papers.arxiv_2605_12720.IsCompositeEProcess`,
  `Papers.arxiv_2605_12720.IsCompositeENNRealEProcess`,
  `Papers.arxiv_2605_12720.posShiftProcess`
- `Papers.arxiv_2605_12720.IsSubprobWeightSeq`, `Papers.arxiv_2605_12720.waitProcess`,
  `Papers.arxiv_2605_12720.waitRealProcess`, `Papers.arxiv_2605_12720.weightProfileENNReal`,
  `Papers.arxiv_2605_12720.weightProfile`
- `Papers.arxiv_2605_12720.HasProfileExponent`, `Papers.arxiv_2605_12720.HasLogGrowthAE`,
  `Papers.arxiv_2605_12720.HasLogGrowthInProb`
- `Papers.arxiv_2605_12720.waitProcess_isCompositeENNRealEProcess`,
  `Papers.arxiv_2605_12720.waitRealProcess_isCompositeEProcess`,
  `Papers.arxiv_2605_12720.tendsto_waitProcess_atTop_ae`,
  `Papers.arxiv_2605_12720.weightProfileENNReal_le_exp`,
  `Papers.arxiv_2605_12720.weightProfile_le_exp`,
  `Papers.arxiv_2605_12720.profile_exponent_le_one`

## Source correspondence

From `neurips_2026.tex`:

- `\label{sec:warmup}`: problem setup, level schedules, composite e-processes, strict positivity
  shift, WAIT aggregation, and cumulative weight profiles.
- `\label{eq:V}`: `IsSequentialTestFamily`, `IsSequentialTestFamily.iSup_measure_lt_top_le`,
  `IsSequentialTestFamily.measure_lt_top_le`, `IsSequentialTestFamily.measureReal_lt_top_le`.
- `\label{eq:AO}`: `HasAlmostSureRate`, `hasAlmostSureRate_iff_eventually_lt_top_tendsto`,
  `HasAlmostSureRate.eventually_sandwich`.
- `\label{eq:W}`: `IsSubprobWeightSeq`, `isSubprobWeightSeq_iff_summable_tsum`.
- `\label{eq:aggregate}`: `waitProcess`, `waitRealProcess`, `monotone_waitProcess`,
  `adapted_waitProcess`, `stronglyAdapted_waitRealProcess`.
- `\label{eq:Wprofile}`: `weightProfileENNReal`, `weightProfile`,
  `weightProfileENNReal_eq_finset_sum`, `weightProfile_eq_finset_sum`.
- `\label{prop:eprocess-validity}`: `waitProcess_isCompositeENNRealEProcess`,
  `waitRealProcess_isCompositeEProcess`, `ae_monotone_waitRealProcess`,
  `waitRealProcess_isCompositeEProcess_and_ae_monotone`.
- `\label{prop:consistency-transfer}` and `\label{eq:C}`: `tendsto_waitProcess_atTop_ae`,
  `tendsto_waitProcess_atTop_ae_of_measure_eq_one`.
- `\label{lem:profile-upper-bound}`: `weightProfileENNReal_le_exp`, `weightProfile_le_exp`,
  `profile_exponent_le_one`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2605_12720

/-! ### Level schedules and logarithmic thresholds -/

section LevelSchedule

/-- The logarithmic threshold `b_k = log (1 / α_k)` associated with a level sequence `α : ℕ → ℝ`. -/
noncomputable def logLevel (α : ℕ → ℝ) (k : ℕ) : ℝ := Real.log (1 / α k)

lemma logLevel_def (α : ℕ → ℝ) : logLevel α = fun k ↦ Real.log (1 / α k) := rfl
@[simp, grind =] lemma logLevel_apply (α : ℕ → ℝ) (k : ℕ) : logLevel α k = Real.log (1 / α k) := rfl

/-- `logLevel α k` equals `-Real.log (α k)`. -/
lemma logLevel_eq_neg_log (α : ℕ → ℝ) (k : ℕ) : logLevel α k = -Real.log (α k) := by
  rw [logLevel_apply, one_div, Real.log_inv]

/-- For `0 < α k` and `α k ≤ 1`, `logLevel α k` is nonnegative. -/
lemma logLevel_nonneg {α : ℕ → ℝ} {k : ℕ} (h0 : 0 < α k) (h1 : α k ≤ 1) : 0 ≤ logLevel α k :=
  Real.log_nonneg (one_le_one_div h0 h1)

/-- For `0 < α k` and `α k < 1`, `logLevel α k` is strictly positive. -/
lemma logLevel_pos {α : ℕ → ℝ} {k : ℕ} (h0 : 0 < α k) (h1 : α k < 1) : 0 < logLevel α k :=
  Real.log_pos (one_lt_one_div h0 h1)

/-- For `0 < α k`, exponentiating `-logLevel α k` recovers `α k`. -/
lemma exp_neg_logLevel {α : ℕ → ℝ} {k : ℕ} (h0 : 0 < α k) : Real.exp (-logLevel α k) = α k := by
  rw [logLevel_eq_neg_log, neg_neg, Real.exp_log h0]

/-- For `0 < α k`, exponentiating `logLevel α k` recovers `1 / α k`. -/
lemma exp_logLevel {α : ℕ → ℝ} {k : ℕ} (h0 : 0 < α k) : Real.exp (logLevel α k) = 1 / α k := by
  rw [logLevel_apply, Real.exp_log (one_div_pos.mpr h0)]

/-- A *level schedule* is a sequence `α : ℕ → ℝ` taking values in `(0, 1)` for all `k ≥ 1`,
nonincreasing on `{k | 1 ≤ k}`, and converging to `0` as `k → ∞`. -/
def IsLevelSchedule (α : ℕ → ℝ) : Prop :=
  (∀ k, 1 ≤ k → α k ∈ Set.Ioo (0 : ℝ) 1) ∧ AntitoneOn α (Set.Ici 1) ∧ Tendsto α atTop (𝓝 0)

lemma isLevelSchedule_def (α : ℕ → ℝ) :
    IsLevelSchedule α = ((∀ k, 1 ≤ k → α k ∈ Set.Ioo (0 : ℝ) 1) ∧
      AntitoneOn α (Set.Ici 1) ∧ Tendsto α atTop (𝓝 0)) := rfl

@[grind =] lemma isLevelSchedule_iff {α : ℕ → ℝ} :
    IsLevelSchedule α ↔ (∀ k, 1 ≤ k → α k ∈ Set.Ioo (0 : ℝ) 1) ∧
      AntitoneOn α (Set.Ici 1) ∧ Tendsto α atTop (𝓝 0) := Iff.rfl

section IsLevelScheduleAPI

variable {α : ℕ → ℝ}

protected lemma IsLevelSchedule.mem_Ioo (h : IsLevelSchedule α) {k : ℕ} (hk : 1 ≤ k) :
    α k ∈ Set.Ioo (0 : ℝ) 1 := h.1 k hk
protected lemma IsLevelSchedule.pos (h : IsLevelSchedule α) {k : ℕ} (hk : 1 ≤ k) : 0 < α k :=
  (h.mem_Ioo hk).1
protected lemma IsLevelSchedule.nonneg (h : IsLevelSchedule α) {k : ℕ} (hk : 1 ≤ k) : 0 ≤ α k :=
  (h.pos hk).le
protected lemma IsLevelSchedule.lt_one (h : IsLevelSchedule α) {k : ℕ} (hk : 1 ≤ k) : α k < 1 :=
  (h.mem_Ioo hk).2
protected lemma IsLevelSchedule.le_one (h : IsLevelSchedule α) {k : ℕ} (hk : 1 ≤ k) : α k ≤ 1 :=
  (h.lt_one hk).le
protected lemma IsLevelSchedule.antitoneOn (h : IsLevelSchedule α) : AntitoneOn α (Set.Ici 1) :=
  h.2.1
protected lemma IsLevelSchedule.tendsto_zero (h : IsLevelSchedule α) : Tendsto α atTop (𝓝 0) :=
  h.2.2
lemma IsLevelSchedule.logLevel_pos (h : IsLevelSchedule α) {k : ℕ} (hk : 1 ≤ k) :
    0 < logLevel α k := Papers.arxiv_2605_12720.logLevel_pos (h.pos hk) (h.lt_one hk)
lemma IsLevelSchedule.logLevel_nonneg (h : IsLevelSchedule α) {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ logLevel α k := (h.logLevel_pos hk).le

/-- For a level schedule `α`, `logLevel α` is nondecreasing on `{k | 1 ≤ k}`. -/
theorem IsLevelSchedule.monotoneOn_logLevel (h : IsLevelSchedule α) :
    MonotoneOn (logLevel α) (Set.Ici 1) := fun _ hj _ hk hjk ↦
  Real.log_le_log (one_div_pos.mpr (h.pos hj))
    (one_div_le_one_div_of_le (h.pos hk) (h.antitoneOn hj hk hjk))

/-- For a level schedule `α`, `logLevel α k` tends to `+∞` as `k → ∞`. -/
theorem IsLevelSchedule.tendsto_logLevel_atTop (h : IsLevelSchedule α) :
    Tendsto (logLevel α) atTop atTop := by
  have hnhds : Tendsto α atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨h.tendsto_zero, (eventually_ge_atTop 1).mono fun _ hk ↦ h.pos hk⟩
  exact (Filter.tendsto_neg_atBot_atTop.comp
    (Real.tendsto_log_nhdsGT_zero.comp hnhds)).congr fun k ↦ (logLevel_eq_neg_log α k).symm

/-- For a level schedule `α` and any `x : ℝ`, `{k : ℕ | 1 ≤ k ∧ logLevel α k ≤ x}` is finite. -/
theorem IsLevelSchedule.finite_logLevel_le (h : IsLevelSchedule α) (x : ℝ) :
    {k : ℕ | 1 ≤ k ∧ logLevel α k ≤ x}.Finite := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h.tendsto_logLevel_atTop.eventually_gt_atTop x)
  exact (Set.finite_Iio N).subset fun k hk ↦ not_le.mp fun hkn ↦ (not_lt_of_ge hk.2) (hN k hkn)

end IsLevelScheduleAPI

end LevelSchedule

/-! ### Level-indexed sequential test families -/

section SequentialTestFamily

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- A sequence of random times `τ : ℕ → Ω → WithTop ℕ` is a *sequential test family* for a
composite null `P₀` at level sequence `α` with respect to filtration `ℱ` if for every `k ≥ 1`,
`τ k` is an `ℱ`-stopping time and `⨆ P ∈ P₀, P {ω | τ k ω < ⊤} ≤ ENNReal.ofReal (α k)`. -/
def IsSequentialTestFamily (ℱ : Filtration ℕ mΩ) (P₀ : Set (Measure Ω)) (α : ℕ → ℝ)
    (τ : ℕ → Ω → WithTop ℕ) : Prop :=
  (∀ k, 1 ≤ k → IsStoppingTime ℱ (τ k)) ∧
    ∀ k, 1 ≤ k → (⨆ P ∈ P₀, P {ω | τ k ω < ⊤}) ≤ ENNReal.ofReal (α k)

lemma isSequentialTestFamily_def (ℱ : Filtration ℕ mΩ) (P₀ : Set (Measure Ω)) (α : ℕ → ℝ)
    (τ : ℕ → Ω → WithTop ℕ) :
    IsSequentialTestFamily ℱ P₀ α τ = ((∀ k, 1 ≤ k → IsStoppingTime ℱ (τ k)) ∧
      ∀ k, 1 ≤ k → (⨆ P ∈ P₀, P {ω | τ k ω < ⊤}) ≤ ENNReal.ofReal (α k)) := rfl
@[grind =]
lemma isSequentialTestFamily_iff {ℱ : Filtration ℕ mΩ} {P₀ : Set (Measure Ω)} {α : ℕ → ℝ}
    {τ : ℕ → Ω → WithTop ℕ} :
    IsSequentialTestFamily ℱ P₀ α τ ↔ (∀ k, 1 ≤ k → IsStoppingTime ℱ (τ k)) ∧
      ∀ k, 1 ≤ k → (⨆ P ∈ P₀, P {ω | τ k ω < ⊤}) ≤ ENNReal.ofReal (α k) := Iff.rfl

section Projections
variable {ℱ : Filtration ℕ mΩ} {P₀ : Set (Measure Ω)} {α : ℕ → ℝ} {τ : ℕ → Ω → WithTop ℕ}

protected lemma IsSequentialTestFamily.isStoppingTime (h : IsSequentialTestFamily ℱ P₀ α τ)
    {k : ℕ} (hk : 1 ≤ k) : IsStoppingTime ℱ (τ k) := h.1 k hk
lemma IsSequentialTestFamily.iSup_measure_lt_top_le (h : IsSequentialTestFamily ℱ P₀ α τ)
    {k : ℕ} (hk : 1 ≤ k) : (⨆ P ∈ P₀, P {ω | τ k ω < ⊤}) ≤ ENNReal.ofReal (α k) := h.2 k hk

/-- For every null measure `P ∈ P₀` and `k ≥ 1`, `P {ω | τ k ω < ⊤} ≤ ENNReal.ofReal (α k)`. -/
theorem IsSequentialTestFamily.measure_lt_top_le (h : IsSequentialTestFamily ℱ P₀ α τ)
    {P : Measure Ω} (hP : P ∈ P₀) {k : ℕ} (hk : 1 ≤ k) :
    P {ω | τ k ω < ⊤} ≤ ENNReal.ofReal (α k) :=
  (le_iSup₂_of_le P hP le_rfl).trans (h.iSup_measure_lt_top_le hk)

/-- For every null measure `P ∈ P₀` and `k ≥ 1`, `P {ω | τ k ω ≠ ⊤} ≤ ENNReal.ofReal (α k)`. -/
theorem IsSequentialTestFamily.measure_ne_top_le (h : IsSequentialTestFamily ℱ P₀ α τ)
    {P : Measure Ω} (hP : P ∈ P₀) {k : ℕ} (hk : 1 ≤ k) :
    P {ω | τ k ω ≠ ⊤} ≤ ENNReal.ofReal (α k) := by
  have hset : {ω | τ k ω ≠ ⊤} = {ω | τ k ω < ⊤} := by ext ω; simp [lt_top_iff_ne_top]
  exact hset ▸ h.measure_lt_top_le hP hk

/-- Real-valued Type-I error bound `P.real {ω | τ k ω < ⊤} ≤ α k` for `P ∈ P₀`, `k ≥ 1`, and
`0 ≤ α k`. -/
theorem IsSequentialTestFamily.measureReal_lt_top_le (h : IsSequentialTestFamily ℱ P₀ α τ)
    {P : Measure Ω} (hP : P ∈ P₀) {k : ℕ} (hk : 1 ≤ k) (hα : 0 ≤ α k) :
    P.real {ω | τ k ω < ⊤} ≤ α k := by
  rw [measureReal_def, ← ENNReal.toReal_ofReal hα]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (h.measure_lt_top_le hP hk)

end Projections

end SequentialTestFamily

/-! ### Pathwise almost-sure stopping-time rate -/

section AlmostSureRate

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- A family of stopping times `τ : ℕ → Ω → WithTop ℕ` has *pathwise almost-sure rate* `I` at
scale `b : ℕ → ℝ` under `Q` if `ENat.toENNReal (τ k ω) / ENNReal.ofReal (b k)` converges to
`ENNReal.ofReal (1 / I)` `Q`-almost surely as `k → ∞`. -/
def HasAlmostSureRate (Q : Measure Ω) (b : ℕ → ℝ) (I : ℝ) (τ : ℕ → Ω → WithTop ℕ) : Prop :=
  ∀ᵐ ω ∂Q, Tendsto (fun k ↦ ENat.toENNReal (τ k ω) / ENNReal.ofReal (b k))
    atTop (𝓝 (ENNReal.ofReal (1 / I)))

lemma hasAlmostSureRate_def (Q : Measure Ω) (b : ℕ → ℝ) (I : ℝ) (τ : ℕ → Ω → WithTop ℕ) :
    HasAlmostSureRate Q b I τ =
      (∀ᵐ ω ∂Q, Tendsto (fun k ↦ ENat.toENNReal (τ k ω) / ENNReal.ofReal (b k))
        atTop (𝓝 (ENNReal.ofReal (1 / I)))) := rfl

@[grind =]
lemma hasAlmostSureRate_iff {Q : Measure Ω} {b : ℕ → ℝ} {I : ℝ} {τ : ℕ → Ω → WithTop ℕ} :
    HasAlmostSureRate Q b I τ ↔
      ∀ᵐ ω ∂Q, Tendsto (fun k ↦ ENat.toENNReal (τ k ω) / ENNReal.ofReal (b k))
        atTop (𝓝 (ENNReal.ofReal (1 / I))) := Iff.rfl

private lemma tendsto_toENNReal_div_ofReal_iff {b : ℕ → ℝ} {I : ℝ} {t : ℕ → WithTop ℕ}
    (hI : 0 < I) (hb : ∀ᶠ k in atTop, 0 < b k) :
    Tendsto (fun k ↦ ENat.toENNReal (t k) / ENNReal.ofReal (b k))
      atTop (𝓝 (ENNReal.ofReal (1 / I))) ↔
      (∀ᶠ k in atTop, t k < ⊤) ∧
        Tendsto (fun k ↦ (((t k).untopD 0 : ℕ) : ℝ) / b k) atTop (𝓝 (1 / I)) := by
  constructor
  · intro hlim
    have hlt_top : ∀ᶠ k in atTop, t k < ⊤ := by
      filter_upwards [hlim.eventually (isOpen_Iio.mem_nhds ENNReal.ofReal_lt_top)] with k hk
      cases h : t k with
      | top =>
        have hdiv_top : ENat.toENNReal (⊤ : WithTop ℕ) / ENNReal.ofReal (b k) = ⊤ :=
          ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top
        rw [h, hdiv_top] at hk
        exact absurd hk (lt_irrefl _)
      | coe n => exact WithTop.coe_lt_top n
    refine ⟨hlt_top, ?_⟩
    have hreal := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp hlim
    rw [ENNReal.toReal_ofReal (one_div_nonneg.mpr hI.le)] at hreal
    refine hreal.congr' ?_
    filter_upwards [hlt_top, hb] with k htk hbk
    cases h : t k with
    | top => exact absurd h htk.ne
    | coe n =>
      simp only [Function.comp_apply, h, WithTop.untopD_coe]
      change (ENat.toENNReal (n : ℕ∞) / ENNReal.ofReal (b k)).toReal = (n : ℝ) / b k
      rw [ENat.toENNReal_coe, ENNReal.toReal_div, ENNReal.toReal_natCast,
        ENNReal.toReal_ofReal hbk.le]
  · rintro ⟨hlt_top, hreal⟩
    refine (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal).congr' ?_
    filter_upwards [hlt_top, hb] with k htk hbk
    cases h : t k with
    | top => exact absurd h htk.ne
    | coe n =>
      simp only [Function.comp_apply, h, WithTop.untopD_coe]
      change ENNReal.ofReal ((n : ℝ) / b k) = ENat.toENNReal (n : ℕ∞) / ENNReal.ofReal (b k)
      rw [ENNReal.ofReal_div_of_pos hbk, ENNReal.ofReal_natCast, ENat.toENNReal_coe]

/-- When `0 < I` and `0 < b k` eventually, `HasAlmostSureRate Q b I τ` holds if and only if
`Q`-almost surely `τ k ω < ⊤` eventually and `(((τ k ω).untopD 0 : ℕ) : ℝ) / b k → 1 / I`. -/
theorem hasAlmostSureRate_iff_eventually_lt_top_tendsto {Q : Measure Ω} {b : ℕ → ℝ} {I : ℝ}
    {τ : ℕ → Ω → WithTop ℕ} (hI : 0 < I) (hb : ∀ᶠ k in atTop, 0 < b k) :
    HasAlmostSureRate Q b I τ ↔
      ∀ᵐ ω ∂Q, (∀ᶠ k in atTop, τ k ω < ⊤) ∧
        Tendsto (fun k ↦ (((τ k ω).untopD 0 : ℕ) : ℝ) / b k) atTop (𝓝 (1 / I)) :=
  eventually_congr (Eventually.of_forall fun _ ↦ tendsto_toENNReal_div_ofReal_iff hI hb)

/-- Companion real-ratio characterization of `HasAlmostSureRate` via
`(ENat.toENNReal (τ k ω)).toReal / b k`. -/
theorem hasAlmostSureRate_iff_eventually_lt_top_tendsto_toReal {Q : Measure Ω} {b : ℕ → ℝ} {I : ℝ}
    {τ : ℕ → Ω → WithTop ℕ} (hI : 0 < I) (hb : ∀ᶠ k in atTop, 0 < b k) :
    HasAlmostSureRate Q b I τ ↔
      ∀ᵐ ω ∂Q, (∀ᶠ k in atTop, τ k ω < ⊤) ∧
        Tendsto (fun k ↦ (ENat.toENNReal (τ k ω)).toReal / b k) atTop (𝓝 (1 / I)) := by
  rw [hasAlmostSureRate_iff_eventually_lt_top_tendsto hI hb]
  refine eventually_congr
    (Eventually.of_forall fun ω ↦ and_congr_right fun hfin ↦ tendsto_congr' ?_)
  filter_upwards [hfin] with k htk
  cases h : τ k ω with
  | top => exact absurd h htk.ne
  | coe n =>
    simp only [WithTop.untopD_coe]
    change (n : ℝ) / b k = (ENat.toENNReal (n : ℕ∞)).toReal / b k
    rw [ENat.toENNReal_coe, ENNReal.toReal_natCast]

/-- Pathwise sandwich extraction from `HasAlmostSureRate`: when `0 < I`, `0 < ε`, and `0 < b k`
eventually, `Q`-almost surely there exists `K ≥ 1` such that for all `k ≥ K`, `τ k ω < ⊤` and
`(1 - ε) / I * b k ≤ (((τ k ω).untopD 0 : ℕ) : ℝ) ≤ (1 + ε) / I * b k`. -/
theorem HasAlmostSureRate.eventually_sandwich {Q : Measure Ω} {b : ℕ → ℝ} {I ε : ℝ}
    {τ : ℕ → Ω → WithTop ℕ} (h : HasAlmostSureRate Q b I τ) (hI : 0 < I) (hε : 0 < ε)
    (hb : ∀ᶠ k in atTop, 0 < b k) :
    ∀ᵐ ω ∂Q, ∃ K : ℕ, 1 ≤ K ∧ ∀ k, K ≤ k →
      τ k ω < ⊤ ∧ (1 - ε) / I * b k ≤ (((τ k ω).untopD 0 : ℕ) : ℝ) ∧
        (((τ k ω).untopD 0 : ℕ) : ℝ) ≤ (1 + ε) / I * b k := by
  have hlt1 : (1 - ε) / I < 1 / I := div_lt_div_of_pos_right (by linarith) hI
  have hlt2 : 1 / I < (1 + ε) / I := div_lt_div_of_pos_right (by linarith) hI
  filter_upwards [(hasAlmostSureRate_iff_eventually_lt_top_tendsto hI hb).mp h] with ω ⟨hfin, hlim⟩
  have hev : ∀ᶠ k in atTop, 0 < b k ∧ τ k ω < ⊤ ∧
      (((τ k ω).untopD 0 : ℕ) : ℝ) / b k ∈ Set.Ioo ((1 - ε) / I) ((1 + ε) / I) :=
    hb.and (hfin.and (hlim.eventually (isOpen_Ioo.mem_nhds ⟨hlt1, hlt2⟩)))
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max K₀ 1, le_max_right K₀ 1, fun k hk ↦ ?_⟩
  obtain ⟨hbk, htk, hlo, hhi⟩ := hK₀ k ((le_max_left K₀ 1).trans hk)
  exact ⟨htk, (le_div_iff₀ hbk).mp hlo.le, (div_le_iff₀ hbk).mp hhi.le⟩

end AlmostSureRate

/-! ### Composite e-processes and strict positivity shifts -/

section CompositeEProcess

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- A real-valued process `E : ℕ → Ω → ℝ` is a *composite e-process* on `(Ω, ℱ)` for `P₀` if
`IsEProcess E ℱ P` holds for every `P ∈ P₀`. -/
def IsCompositeEProcess (E : ℕ → Ω → ℝ) (ℱ : Filtration ℕ mΩ) (P₀ : Set (Measure Ω)) : Prop :=
  ∀ P ∈ P₀, IsEProcess E ℱ P

lemma isCompositeEProcess_def (E : ℕ → Ω → ℝ) (ℱ : Filtration ℕ mΩ) (P₀ : Set (Measure Ω)) :
    IsCompositeEProcess E ℱ P₀ = (∀ P ∈ P₀, IsEProcess E ℱ P) := rfl
@[grind =]
lemma isCompositeEProcess_iff {E : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ} {P₀ : Set (Measure Ω)} :
    IsCompositeEProcess E ℱ P₀ ↔ ∀ P ∈ P₀, IsEProcess E ℱ P := Iff.rfl

section RealProjections
variable {E : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ} {P₀ : Set (Measure Ω)}

protected lemma IsCompositeEProcess.isEProcess (h : IsCompositeEProcess E ℱ P₀)
    {P : Measure Ω} (hP : P ∈ P₀) : IsEProcess E ℱ P := h P hP

/-- At any `P`-a.e. finite `ℱ`-stopping time `σ`, a composite e-process yields an e-variable under
`P ∈ P₀`. -/
theorem IsCompositeEProcess.isEVariable_stoppedValue_of_ae_lt_top (h : IsCompositeEProcess E ℱ P₀)
    {P : Measure Ω} (hP : P ∈ P₀) {σ : Ω → WithTop ℕ} (hσ : IsStoppingTime ℱ σ)
    (hfin : ∀ᵐ ω ∂P, σ ω < ⊤) : IsEVariable (stoppedValue E σ) P :=
  (h.isEProcess hP).isEVariable_stoppedValue_of_ae_ne_top hσ (hfin.mono fun _ hω ↦ hω.ne)
theorem IsCompositeEProcess.integrable_stoppedValue_of_ae_lt_top (h : IsCompositeEProcess E ℱ P₀)
    {P : Measure Ω} (hP : P ∈ P₀) {σ : Ω → WithTop ℕ} (hσ : IsStoppingTime ℱ σ)
    (hfin : ∀ᵐ ω ∂P, σ ω < ⊤) : Integrable (stoppedValue E σ) P :=
  (h.isEVariable_stoppedValue_of_ae_lt_top hP hσ hfin).integrable
theorem IsCompositeEProcess.integral_stoppedValue_le_one_of_ae_lt_top
    (h : IsCompositeEProcess E ℱ P₀) {P : Measure Ω} (hP : P ∈ P₀) {σ : Ω → WithTop ℕ}
    (hσ : IsStoppingTime ℱ σ) (hfin : ∀ᵐ ω ∂P, σ ω < ⊤) : ∫ ω, stoppedValue E σ ω ∂P ≤ 1 :=
  (h.isEVariable_stoppedValue_of_ae_lt_top hP hσ hfin).integral_le_one

/-- **Equivalence with everywhere-finite stopping times**: for a strongly `ℱ`-adapted process `E`
that is coordinatewise `P`-a.e. nonnegative for every `P ∈ P₀`, `IsCompositeEProcess E ℱ P₀` holds
iff `stoppedValue E σ` is `P`-integrable with `∫ ω, stoppedValue E σ ω ∂P ≤ 1` for every `P ∈ P₀`
and every everywhere-finite `ℱ`-stopping time `σ`. -/
theorem isCompositeEProcess_iff_finite_stoppingTime (hadp : StronglyAdapted ℱ E)
    (hnn : ∀ P ∈ P₀, ∀ t, 0 ≤ᵐ[P] E t) :
    IsCompositeEProcess E ℱ P₀ ↔
      ∀ P ∈ P₀, ∀ σ : Ω → WithTop ℕ, IsStoppingTime ℱ σ → (∀ ω, σ ω < ⊤) →
        Integrable (stoppedValue E σ) P ∧ ∫ ω, stoppedValue E σ ω ∂P ≤ 1 := by
  constructor
  · intro h P hP σ hσ hfin
    have hev := h.isEVariable_stoppedValue_of_ae_lt_top hP hσ (Eventually.of_forall hfin)
    exact ⟨hev.integrable, hev.integral_le_one⟩
  · intro hfin P hP
    rw [isEProcess_iff]
    refine ⟨hadp, hnn P hP, fun τ hτ ↦ ?_⟩
    rw [isEVariable_iff]
    let σn : ℕ → Ω → WithTop ℕ := fun n ω ↦ min (τ ω) n
    have h_bdd (n : ℕ) := hfin P hP (σn n) (hτ.min_const n)
      (fun _ ↦ (min_le_right _ _).trans_lt (WithTop.coe_lt_top n))
    have hnn_all : ∀ᵐ ω ∂P, ∀ t, 0 ≤ E t ω := ae_all_iff.mpr (hnn P hP)
    have hnn_ind : 0 ≤ᵐ[P] {ω | τ ω ≠ ⊤}.indicator (stoppedValue E τ) := by
      filter_upwards [hnn_all] with ω hω using Set.indicator_nonneg (fun _ _ ↦ hω _) ω
    have hlim (ω : Ω) : ENNReal.ofReal ({ω | τ ω ≠ ⊤}.indicator (stoppedValue E τ) ω) ≤
        Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal (stoppedValue E (σn n) ω)) atTop := by
      by_cases hω : τ ω = ⊤
      · simp [hω]
      · rw [Set.indicator_of_mem (show ω ∈ {x | τ x ≠ ⊤} from hω)]
        lift τ ω to ℕ using hω with k hk
        have hev : ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (stoppedValue E (σn n) ω) =
            ENNReal.ofReal (stoppedValue E τ ω) := by
          filter_upwards [eventually_ge_atTop k] with n hn
          have hmin : min (τ ω) (n : WithTop ℕ) = τ ω :=
            hk ▸ min_eq_left (WithTop.coe_le_coe.mpr hn)
          simp [σn, stoppedValue, hmin]
        rw [Filter.liminf_congr hev, Filter.liminf_const]
    have hlint : ∫⁻ ω, ENNReal.ofReal ({ω | τ ω ≠ ⊤}.indicator (stoppedValue E τ) ω) ∂P ≤ 1 := by
      calc ∫⁻ ω, ENNReal.ofReal ({ω | τ ω ≠ ⊤}.indicator (stoppedValue E τ) ω) ∂P
          ≤ ∫⁻ ω, Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal (stoppedValue E (σn n) ω)) atTop ∂P :=
            lintegral_mono hlim
        _ ≤ Filter.liminf
              (fun n : ℕ ↦ ∫⁻ ω, ENNReal.ofReal (stoppedValue E (σn n) ω) ∂P) atTop :=
            lintegral_liminf_le' fun n ↦ (h_bdd n).1.aemeasurable.ennreal_ofReal
        _ ≤ Filter.liminf (fun _ : ℕ ↦ (1 : ℝ≥0∞)) atTop := by
            refine Filter.liminf_le_liminf (Eventually.of_forall fun n ↦ ?_)
            have hnn_n : 0 ≤ᵐ[P] stoppedValue E (σn n) := by
              filter_upwards [hnn_all] with ω hω using hω _
            rw [← ofReal_integral_eq_lintegral_ofReal (h_bdd n).1 hnn_n]
            exact (ENNReal.ofReal_le_ofReal (h_bdd n).2).trans_eq ENNReal.ofReal_one
        _ = 1 := Filter.liminf_const _
    have hm : Measurable ({ω | τ ω ≠ ⊤}.indicator (stoppedValue E τ)) :=
      (measurable_stoppedValue_of_countable
        (fun n ↦ (hadp n).measurable.mono (ℱ.le n) le_rfl) hτ.measurable').indicator
        hτ.measurableSet_eq_top.compl
    have hint : Integrable ({ω | τ ω ≠ ⊤}.indicator (stoppedValue E τ)) P := by
      refine ⟨hm.stronglyMeasurable.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal hnn_ind]
      exact hlint.trans_lt ENNReal.one_lt_top
    refine ⟨hint, hnn_ind, ?_⟩
    rw [← ENNReal.ofReal_le_ofReal_iff zero_le_one,
      ofReal_integral_eq_lintegral_ofReal hint hnn_ind, ENNReal.ofReal_one]
    exact hlint

end RealProjections

/-- An `ℝ≥0∞`-valued process `M : ℕ → Ω → ℝ≥0∞` is a *composite extended-nonnegative e-process* on
`(Ω, ℱ)` for `P₀` if `M` is `ℱ`-adapted and `∫⁻ ω in {ω | σ ω ≠ ⊤}, stoppedValue M σ ω ∂P ≤ 1`
for every `P ∈ P₀` and every `ℱ`-stopping time `σ`. -/
def IsCompositeENNRealEProcess (M : ℕ → Ω → ℝ≥0∞) (ℱ : Filtration ℕ mΩ)
    (P₀ : Set (Measure Ω)) : Prop :=
  Adapted ℱ M ∧ ∀ P ∈ P₀, ∀ σ : Ω → WithTop ℕ, IsStoppingTime ℱ σ →
    ∫⁻ ω in {ω | σ ω ≠ ⊤}, stoppedValue M σ ω ∂P ≤ 1

lemma isCompositeENNRealEProcess_def (M : ℕ → Ω → ℝ≥0∞) (ℱ : Filtration ℕ mΩ)
    (P₀ : Set (Measure Ω)) :
    IsCompositeENNRealEProcess M ℱ P₀ =
      (Adapted ℱ M ∧ ∀ P ∈ P₀, ∀ σ : Ω → WithTop ℕ, IsStoppingTime ℱ σ →
        ∫⁻ ω in {ω | σ ω ≠ ⊤}, stoppedValue M σ ω ∂P ≤ 1) := rfl

@[grind =]
lemma isCompositeENNRealEProcess_iff {M : ℕ → Ω → ℝ≥0∞} {ℱ : Filtration ℕ mΩ}
    {P₀ : Set (Measure Ω)} :
    IsCompositeENNRealEProcess M ℱ P₀ ↔
      Adapted ℱ M ∧ ∀ P ∈ P₀, ∀ σ : Ω → WithTop ℕ, IsStoppingTime ℱ σ →
        ∫⁻ ω in {ω | σ ω ≠ ⊤}, stoppedValue M σ ω ∂P ≤ 1 := Iff.rfl

section ENNRealProjections

variable {M : ℕ → Ω → ℝ≥0∞} {ℱ : Filtration ℕ mΩ} {P₀ : Set (Measure Ω)}

protected lemma IsCompositeENNRealEProcess.adapted (h : IsCompositeENNRealEProcess M ℱ P₀) :
    Adapted ℱ M := h.1

lemma IsCompositeENNRealEProcess.setLIntegral_stoppedValue_le_one
    (h : IsCompositeENNRealEProcess M ℱ P₀) {P : Measure Ω} (hP : P ∈ P₀)
    {σ : Ω → WithTop ℕ} (hσ : IsStoppingTime ℱ σ) :
    ∫⁻ ω in {ω | σ ω ≠ ⊤}, stoppedValue M σ ω ∂P ≤ 1 := h.2 P hP σ hσ

/-- Equivalence of `IsCompositeENNRealEProcess` with lower-integral bounds at everywhere-finite
stopping times `∀ ω, σ ω < ⊤`. -/
theorem isCompositeENNRealEProcess_iff_finite_stoppingTime (hadp : Adapted ℱ M) :
    IsCompositeENNRealEProcess M ℱ P₀ ↔
      ∀ P ∈ P₀, ∀ σ : Ω → WithTop ℕ, IsStoppingTime ℱ σ → (∀ ω, σ ω < ⊤) →
        ∫⁻ ω, stoppedValue M σ ω ∂P ≤ 1 := by
  constructor
  · intro h P hP σ hσ hfin
    have hle := h.setLIntegral_stoppedValue_le_one hP hσ
    have huniv : {ω | σ ω ≠ ⊤} = Set.univ := Set.eq_univ_of_forall fun ω ↦ (hfin ω).ne
    rwa [huniv, Measure.restrict_univ] at hle
  · intro hfin
    refine ⟨hadp, fun P hP τ hτ ↦ ?_⟩
    let σn : ℕ → Ω → WithTop ℕ := fun n ω ↦ min (τ ω) n
    have hm_n (n : ℕ) : Measurable (stoppedValue M (σn n)) :=
      measurable_stoppedValue_of_countable (fun t ↦ (hadp t).mono (ℱ.le t) le_rfl)
        (hτ.min_const n).measurable'
    have hlim (ω : Ω) : {ω | τ ω ≠ ⊤}.indicator (stoppedValue M τ) ω ≤
        Filter.liminf (fun n : ℕ ↦ stoppedValue M (σn n) ω) atTop := by
      by_cases hω : τ ω = ⊤
      · simp [hω]
      · rw [Set.indicator_of_mem (show ω ∈ {x | τ x ≠ ⊤} from hω)]
        lift τ ω to ℕ using hω with k hk
        have hev : ∀ᶠ n : ℕ in atTop, stoppedValue M (σn n) ω = stoppedValue M τ ω := by
          filter_upwards [eventually_ge_atTop k] with n hn
          have hmin : min (τ ω) (n : WithTop ℕ) = τ ω :=
            hk ▸ min_eq_left (WithTop.coe_le_coe.mpr hn)
          simp [σn, stoppedValue, hmin]
        rw [Filter.liminf_congr hev, Filter.liminf_const]
    have hs : MeasurableSet {ω | τ ω ≠ ⊤} := hτ.measurableSet_eq_top.compl
    rw [← lintegral_indicator hs]
    calc ∫⁻ ω, {ω | τ ω ≠ ⊤}.indicator (stoppedValue M τ) ω ∂P
        ≤ ∫⁻ ω, Filter.liminf (fun n : ℕ ↦ stoppedValue M (σn n) ω) atTop ∂P := lintegral_mono hlim
      _ ≤ Filter.liminf (fun n : ℕ ↦ ∫⁻ ω, stoppedValue M (σn n) ω ∂P) atTop :=
          lintegral_liminf_le hm_n
      _ ≤ Filter.liminf (fun _ : ℕ ↦ (1 : ℝ≥0∞)) atTop :=
          Filter.liminf_le_liminf (Eventually.of_forall fun n ↦
            hfin P hP (σn n) (hτ.min_const n)
              fun _ ↦ (min_le_right _ _).trans_lt (WithTop.coe_lt_top n))
      _ = 1 := Filter.liminf_const _

/-- At each deterministic time `t : ℕ`, `∫⁻ ω, M t ω ∂P ≤ 1` for `P ∈ P₀`. -/
theorem IsCompositeENNRealEProcess.lintegral_le_one (h : IsCompositeENNRealEProcess M ℱ P₀)
    {P : Measure Ω} (hP : P ∈ P₀) (t : ℕ) : ∫⁻ ω, M t ω ∂P ≤ 1 := by
  have heq : (fun ω ↦ M t ω) = stoppedValue M (fun _ ↦ (t : WithTop ℕ)) := by
    ext ω; exact (stoppedValue_of_eq (u := M) (τ := fun _ ↦ (t : WithTop ℕ)) rfl).symm
  rw [heq]
  exact (isCompositeENNRealEProcess_iff_finite_stoppingTime h.adapted).mp h P hP (fun _ ↦ t)
    (isStoppingTime_const ℱ t) fun _ ↦ WithTop.coe_lt_top t

/-- Every coordinate `M t` of an `IsCompositeENNRealEProcess` is `P`-a.e. finite for `P ∈ P₀`. -/
theorem IsCompositeENNRealEProcess.ae_lt_top (h : IsCompositeENNRealEProcess M ℱ P₀)
    {P : Measure Ω} (hP : P ∈ P₀) (t : ℕ) : ∀ᵐ ω ∂P, M t ω < ⊤ :=
  MeasureTheory.ae_lt_top ((h.adapted t).mono (ℱ.le t) le_rfl)
    ((h.lintegral_le_one hP t).trans_lt ENNReal.one_lt_top).ne

/-- Converting an `IsCompositeENNRealEProcess` coordinatewise via `ENNReal.toReal` yields a
real-valued `IsCompositeEProcess`. -/
theorem IsCompositeENNRealEProcess.isCompositeEProcess_toReal
    (h : IsCompositeENNRealEProcess M ℱ P₀) :
    IsCompositeEProcess (fun t ω ↦ (M t ω).toReal) ℱ P₀ := by
  intro P hP
  rw [isEProcess_iff]
  refine ⟨fun t ↦ (h.adapted t).ennreal_toReal.stronglyMeasurable,
    fun _ ↦ Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg, fun σ hσ ↦ ?_⟩
  rw [isEVariable_iff]
  have hs : MeasurableSet {ω | σ ω ≠ ⊤} := hσ.measurableSet_eq_top.compl
  let g : Ω → ℝ≥0∞ := {ω | σ ω ≠ ⊤}.indicator (stoppedValue M σ)
  have hg_meas : Measurable g :=
    (measurable_stoppedValue_of_countable (fun t ↦ (h.adapted t).mono (ℱ.le t) le_rfl)
      hσ.measurable').indicator hs
  have hg_lint : ∫⁻ ω, g ω ∂P ≤ 1 := by
    rw [lintegral_indicator hs]
    exact h.setLIntegral_stoppedValue_le_one hP hσ
  have hg_ne_top : ∫⁻ ω, g ω ∂P ≠ ⊤ := (hg_lint.trans_lt ENNReal.one_lt_top).ne
  have heq : {ω | σ ω ≠ ⊤}.indicator (stoppedValue (fun t x ↦ (M t x).toReal) σ) =
      fun ω ↦ (g ω).toReal := by
    ext ω
    by_cases hω : σ ω = ⊤
    · simp [g, hω]
    · have hmem : ω ∈ {x | σ x ≠ ⊤} := hω
      lift σ ω to ℕ using hω with t ht
      dsimp only [g]
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem,
        stoppedValue_of_eq ht.symm, stoppedValue_of_eq ht.symm]
  rw [heq]
  refine ⟨integrable_toReal_of_lintegral_ne_top hg_meas.aemeasurable hg_ne_top,
    Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg, ?_⟩
  rw [integral_toReal hg_meas.aemeasurable (MeasureTheory.ae_lt_top hg_meas hg_ne_top)]
  exact (ENNReal.toReal_mono ENNReal.one_ne_top hg_lint).trans_eq ENNReal.toReal_one

end ENNRealProjections

/-- Convex-mixture positivity shift `M_t^(η) = η + (1 - η) E_t` of a real-valued process `E`. -/
def posShiftProcess (η : ℝ) (E : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) : ℝ := η + (1 - η) * E t ω

lemma posShiftProcess_def (η : ℝ) (E : ℕ → Ω → ℝ) :
    posShiftProcess η E = fun t ω ↦ η + (1 - η) * E t ω := rfl

@[simp, grind =]
lemma posShiftProcess_apply (η : ℝ) (E : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    posShiftProcess η E t ω = η + (1 - η) * E t ω := rfl

/-- Whenever `η ∈ (0, 1)` and `0 ≤ E t ω`, `posShiftProcess η E t ω` is strictly positive. -/
lemma posShiftProcess_pos {η : ℝ} {E : ℕ → Ω → ℝ} {t : ℕ} {ω : Ω} (hη : η ∈ Set.Ioo (0 : ℝ) 1)
    (hE : 0 ≤ E t ω) : 0 < posShiftProcess η E t ω := by
  rw [posShiftProcess_apply]
  have h1 : 0 ≤ (1 - η) * E t ω := mul_nonneg (sub_nonneg.mpr hη.2.le) hE
  linarith [hη.1]

/-- For `η ∈ (0, 1)` and any family `P₀` of probability measures, `posShiftProcess η E` preserves
`IsCompositeEProcess`. -/
theorem IsCompositeEProcess.posShiftProcess {η : ℝ} {E : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ}
    {P₀ : Set (Measure Ω)} (hE : IsCompositeEProcess E ℱ P₀) (hη : η ∈ Set.Ioo (0 : ℝ) 1)
    (hprob : ∀ P ∈ P₀, IsProbabilityMeasure P) :
    IsCompositeEProcess (Papers.arxiv_2605_12720.posShiftProcess η E) ℱ P₀ := by
  intro P hP
  have : IsProbabilityMeasure P := hprob P hP
  have hEP := hE.isEProcess hP
  rw [isEProcess_iff]
  refine ⟨fun t ↦ stronglyMeasurable_const.add ((hEP.stronglyAdapted t).const_mul (1 - η)),
    fun t ↦ ?_, fun σ hσ ↦ ?_⟩
  · filter_upwards [hEP.ae_nonneg t] with ω hω using (posShiftProcess_pos hη hω).le
  · have hs : MeasurableSet {ω | σ ω ≠ ⊤} := hσ.measurableSet_eq_top.compl
    have hX₁ : IsEVariable ({ω | σ ω ≠ ⊤}.indicator (1 : Ω → ℝ)) P :=
      (isEVariable_one P).indicator hs
    have hX₂ : IsEVariable ({ω | σ ω ≠ ⊤}.indicator (stoppedValue E σ)) P :=
      hEP.isEVariable_stoppedValue_indicator hσ
    have heq : {ω | σ ω ≠ ⊤}.indicator
        (stoppedValue (Papers.arxiv_2605_12720.posShiftProcess η E) σ) =
        fun ω ↦ η * {x | σ x ≠ ⊤}.indicator (1 : Ω → ℝ) ω +
          (1 - η) * {x | σ x ≠ ⊤}.indicator (stoppedValue E σ) ω := by
      ext ω
      by_cases hω : σ ω = ⊤
      · simp [hω]
      · have hmem : ω ∈ {x | σ x ≠ ⊤} := hω
        lift σ ω to ℕ using hω with t ht
        simp [hmem, stoppedValue_of_eq ht.symm]
    rw [heq, isEVariable_iff]
    have hint₁ := hX₁.integrable.const_mul η
    have hint₂ := hX₂.integrable.const_mul (1 - η)
    refine ⟨hint₁.add hint₂, ?_, ?_⟩
    · filter_upwards [hX₁.ae_nonneg, hX₂.ae_nonneg] with ω h1 h2
      exact add_nonneg (mul_nonneg hη.1.le h1) (mul_nonneg (sub_nonneg.mpr hη.2.le) h2)
    · rw [integral_add hint₁ hint₂, integral_const_mul, integral_const_mul]
      have hle₁ := mul_le_mul_of_nonneg_left hX₁.integral_le_one hη.1.le
      have hle₂ := mul_le_mul_of_nonneg_left hX₂.integral_le_one (sub_nonneg.mpr hη.2.le)
      linarith

/-- **Pathwise asymptotic invariance under strict positivity shift**: for `η ∈ (0, 1)`, along any
sample path `ω` on which `E t ω → +∞`, the normalized log-growth difference
`log (posShiftProcess η E t ω) / t - log (E t ω) / t` converges to `0`. -/
theorem tendsto_log_posShiftProcess_div_sub {η : ℝ} {E : ℕ → Ω → ℝ} {ω : Ω}
    (hη : η ∈ Set.Ioo (0 : ℝ) 1) (hlim : Tendsto (fun t : ℕ ↦ E t ω) atTop atTop) :
    Tendsto (fun t : ℕ ↦
      Real.log (posShiftProcess η E t ω) / (t : ℝ) - Real.log (E t ω) / (t : ℝ))
      atTop (𝓝 0) := by
  have h1η : 0 < 1 - η := sub_pos.mpr hη.2
  have hlow : Tendsto (fun t : ℕ ↦ Real.log (1 - η) / (t : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1, hlim.eventually_ge_atTop 1] with t ht hEt
    have ht_pos : 0 < (t : ℝ) := Nat.cast_pos.mpr ht
    have hE_pos : 0 < E t ω := zero_lt_one.trans_le hEt
    have hmul_le : (1 - η) * E t ω ≤ posShiftProcess η E t ω := by
      rw [posShiftProcess_apply]; linarith [hη.1]
    have hlog_le : Real.log (1 - η) + Real.log (E t ω) ≤ Real.log (posShiftProcess η E t ω) := by
      rw [← Real.log_mul h1η.ne' hE_pos.ne']
      exact Real.log_le_log (mul_pos h1η hE_pos) hmul_le
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) ht_pos.le
  · filter_upwards [eventually_ge_atTop 1, hlim.eventually_ge_atTop 1] with t ht hEt
    have ht_pos : 0 < (t : ℝ) := Nat.cast_pos.mpr ht
    have hshift_pos : 0 < posShiftProcess η E t ω := posShiftProcess_pos hη (zero_le_one.trans hEt)
    have hle_E : posShiftProcess η E t ω ≤ E t ω := by
      rw [posShiftProcess_apply]; nlinarith [hη.1]
    rw [← sub_div]
    exact div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (Real.log_le_log hshift_pos hle_E)) ht_pos.le

end CompositeEProcess

/-! ### Subprobability weights, WAIT aggregate, and cumulative weight profile -/

section WaitAndProfile

/-- A sequence `w : ℕ → ℝ` is a *subprobability weight sequence* relative to levels `α : ℕ → ℝ` if
`0 ≤ w k` for `k ≥ 1` and `∑' k : ℕ, (if 1 ≤ k then ENNReal.ofReal (w k * α k) else 0) ≤ 1`. -/
def IsSubprobWeightSeq (α w : ℕ → ℝ) : Prop :=
  (∀ k, 1 ≤ k → 0 ≤ w k) ∧
    (∑' k : ℕ, if 1 ≤ k then ENNReal.ofReal (w k * α k) else 0) ≤ 1

lemma isSubprobWeightSeq_def (α w : ℕ → ℝ) :
    IsSubprobWeightSeq α w = ((∀ k, 1 ≤ k → 0 ≤ w k) ∧
      (∑' k : ℕ, if 1 ≤ k then ENNReal.ofReal (w k * α k) else 0) ≤ 1) := rfl

@[grind =]
lemma isSubprobWeightSeq_iff {α w : ℕ → ℝ} :
    IsSubprobWeightSeq α w ↔ (∀ k, 1 ≤ k → 0 ≤ w k) ∧
      (∑' k : ℕ, if 1 ≤ k then ENNReal.ofReal (w k * α k) else 0) ≤ 1 := Iff.rfl

protected lemma IsSubprobWeightSeq.nonneg {α w : ℕ → ℝ} (h : IsSubprobWeightSeq α w) {k : ℕ}
    (hk : 1 ≤ k) : 0 ≤ w k := h.1 k hk

protected lemma IsSubprobWeightSeq.tsum_le_one {α w : ℕ → ℝ} (h : IsSubprobWeightSeq α w) :
    (∑' k : ℕ, if 1 ≤ k then ENNReal.ofReal (w k * α k) else 0) ≤ 1 := h.2

/-- When `0 ≤ α k` for all `k ≥ 1`, `IsSubprobWeightSeq α w` is equivalent to nonnegativity of
`w k` (`k ≥ 1`) together with real summability and `∑' k, (if 1 ≤ k then w k * α k else 0) ≤ 1`. -/
theorem isSubprobWeightSeq_iff_summable_tsum {α w : ℕ → ℝ} (hα : ∀ k, 1 ≤ k → 0 ≤ α k) :
    IsSubprobWeightSeq α w ↔
      (∀ k, 1 ≤ k → 0 ≤ w k) ∧
        Summable (fun k : ℕ ↦ if 1 ≤ k then w k * α k else 0) ∧
          (∑' k : ℕ, if 1 ≤ k then w k * α k else 0) ≤ 1 := by
  refine ⟨fun ⟨hw, htsum⟩ ↦ ⟨hw, ?_⟩, fun ⟨hw, hsum, hle⟩ ↦ ⟨hw, ?_⟩⟩
  · let r : ℕ → ℝ := fun k ↦ if 1 ≤ k then w k * α k else 0
    have hr_nn (k : ℕ) : 0 ≤ r k := by
      by_cases hk : 1 ≤ k
      · simp only [r, hk, ↓reduceIte]; exact mul_nonneg (hw k hk) (hα k hk)
      · simp [r, hk]
    have heq : (fun k : ℕ ↦ if 1 ≤ k then ENNReal.ofReal (w k * α k) else 0) =
        fun k : ℕ ↦ ((r k).toNNReal : ℝ≥0∞) := by
      ext k; by_cases hk : 1 ≤ k <;> simp [r, hk, ENNReal.ofReal]
    rw [heq] at htsum
    have hsum_nn : Summable (fun k ↦ (r k).toNNReal) :=
      ENNReal.tsum_coe_ne_top_iff_summable.mp (htsum.trans_lt ENNReal.one_lt_top).ne
    have hsum_r : Summable r := by
      have hcoe := NNReal.summable_coe.mpr hsum_nn
      exact hcoe.congr fun k ↦ Real.coe_toNNReal (r k) (hr_nn k)
    refine ⟨hsum_r, ?_⟩
    have hofReal : ENNReal.ofReal (∑' k, r k) ≤ 1 := by
      rw [ENNReal.ofReal_tsum_of_nonneg hr_nn hsum_r]
      exact htsum
    simpa only [ENNReal.toReal_ofReal (tsum_nonneg hr_nn), ENNReal.toReal_one] using
      ENNReal.toReal_mono ENNReal.one_ne_top hofReal
  · have heq : (fun k : ℕ ↦ if 1 ≤ k then ENNReal.ofReal (w k * α k) else 0) =
        fun k : ℕ ↦ ENNReal.ofReal (if 1 ≤ k then w k * α k else 0) := by
      ext k; by_cases hk : 1 ≤ k <;> simp [hk]
    have hnn (k : ℕ) : 0 ≤ (if 1 ≤ k then w k * α k else 0) := by
      by_cases hk : 1 ≤ k
      · simp only [hk, ↓reduceIte]; exact mul_nonneg (hw k hk) (hα k hk)
      · simp [hk]
    rw [heq, ← ENNReal.ofReal_tsum_of_nonneg hnn hsum]
    exact (ENNReal.ofReal_le_ofReal hle).trans_eq ENNReal.ofReal_one

/-- The extended-nonnegative *WAIT aggregate process*
`M_t(ω) = ∑' k : ℕ, if 1 ≤ k ∧ τ k ω ≤ t then ENNReal.ofReal (w k) else 0`. -/
noncomputable def waitProcess {Ω : Type*} (w : ℕ → ℝ) (τ : ℕ → Ω → WithTop ℕ)
    (t : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ∑' k : ℕ, if 1 ≤ k ∧ τ k ω ≤ (t : WithTop ℕ) then ENNReal.ofReal (w k) else 0

lemma waitProcess_def {Ω : Type*} (w : ℕ → ℝ) (τ : ℕ → Ω → WithTop ℕ) :
    waitProcess w τ = fun (t : ℕ) (ω : Ω) ↦
      ∑' k : ℕ, if 1 ≤ k ∧ τ k ω ≤ (t : WithTop ℕ) then ENNReal.ofReal (w k) else 0 := rfl
@[simp, grind =]
lemma waitProcess_apply {Ω : Type*} (w : ℕ → ℝ) (τ : ℕ → Ω → WithTop ℕ) (t : ℕ) (ω : Ω) :
    waitProcess w τ t ω =
      ∑' k : ℕ, if 1 ≤ k ∧ τ k ω ≤ (t : WithTop ℕ) then ENNReal.ofReal (w k) else 0 := rfl

/-- Real-valued *WAIT aggregate process* `(waitProcess w τ t ω).toReal`. -/
noncomputable def waitRealProcess {Ω : Type*} (w : ℕ → ℝ) (τ : ℕ → Ω → WithTop ℕ)
    (t : ℕ) (ω : Ω) : ℝ := (waitProcess w τ t ω).toReal

lemma waitRealProcess_def {Ω : Type*} (w : ℕ → ℝ) (τ : ℕ → Ω → WithTop ℕ) :
    waitRealProcess w τ = fun t ω ↦ (waitProcess w τ t ω).toReal := rfl
@[simp, grind =]
lemma waitRealProcess_apply {Ω : Type*} (w : ℕ → ℝ) (τ : ℕ → Ω → WithTop ℕ) (t : ℕ) (ω : Ω) :
    waitRealProcess w τ t ω = (waitProcess w τ t ω).toReal := rfl
lemma waitRealProcess_nonneg {Ω : Type*} (w : ℕ → ℝ) (τ : ℕ → Ω → WithTop ℕ) (t : ℕ) (ω : Ω) :
    0 ≤ waitRealProcess w τ t ω := ENNReal.toReal_nonneg

/-- `waitProcess w τ · ω` is pathwise nondecreasing in `t : ℕ` for every sample point `ω`. -/
theorem monotone_waitProcess {Ω : Type*} (w : ℕ → ℝ) (τ : ℕ → Ω → WithTop ℕ) (ω : Ω) :
    Monotone fun t ↦ waitProcess w τ t ω := by
  intro s t hst
  simp only [waitProcess_apply]
  refine tsum_le_tsum fun k ↦ ?_
  by_cases hs : 1 ≤ k ∧ τ k ω ≤ (s : WithTop ℕ)
  · have ht : 1 ≤ k ∧ τ k ω ≤ (t : WithTop ℕ) := ⟨hs.1, hs.2.trans (WithTop.coe_le_coe.mpr hst)⟩
    simp only [hs, ht, and_self, ↓reduceIte, le_rfl]
  · simp only [hs, ↓reduceIte, zero_le]

/-- If `0 < τ k ω` for all `k ≥ 1`, then `waitProcess w τ 0 ω = 0`. -/
lemma waitProcess_zero_of_pos {Ω : Type*} (w : ℕ → ℝ) {τ : ℕ → Ω → WithTop ℕ} {ω : Ω}
    (hpos : ∀ k, 1 ≤ k → 0 < τ k ω) : waitProcess w τ 0 ω = 0 := by
  have hzero (k : ℕ) :
      (if 1 ≤ k ∧ τ k ω ≤ ((0 : ℕ) : WithTop ℕ) then ENNReal.ofReal (w k) else 0) = 0 := by
    split_ifs with h
    · exact absurd h.2 (not_le_of_gt (hpos k h.1))
    · rfl
  simp_rw [waitProcess_apply, hzero, tsum_zero]

/-- If `0 < τ k ω` for all `k ≥ 1`, then `waitRealProcess w τ 0 ω = 0`. -/
lemma waitRealProcess_zero_of_pos {Ω : Type*} (w : ℕ → ℝ) {τ : ℕ → Ω → WithTop ℕ} {ω : Ω}
    (hpos : ∀ k, 1 ≤ k → 0 < τ k ω) : waitRealProcess w τ 0 ω = 0 := by
  rw [waitRealProcess_apply, waitProcess_zero_of_pos w hpos, ENNReal.toReal_zero]

/-- When each `τ k` (`k ≥ 1`) is an `ℱ`-stopping time, `waitProcess w τ` is `ℱ`-adapted. -/
theorem adapted_waitProcess {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    (w : ℕ → ℝ) {τ : ℕ → Ω → WithTop ℕ} (hτ : ∀ k, 1 ≤ k → IsStoppingTime ℱ (τ k)) :
    Adapted ℱ (waitProcess w τ) := by
  intro t
  let _ : MeasurableSpace Ω := ℱ t
  refine Measurable.tsum fun k ↦ ?_
  by_cases hk : 1 ≤ k
  · have heq : (fun ω ↦ if 1 ≤ k ∧ τ k ω ≤ (t : WithTop ℕ) then ENNReal.ofReal (w k) else 0) =
        {ω | τ k ω ≤ (t : WithTop ℕ)}.indicator (fun _ ↦ ENNReal.ofReal (w k)) := by
      ext ω; by_cases hω : τ k ω ≤ (t : WithTop ℕ) <;> simp [hk, hω]
    exact heq ▸ measurable_const.indicator (hτ k hk t)
  · have heq : (fun ω : Ω ↦ if 1 ≤ k ∧ τ k ω ≤ (t : WithTop ℕ) then ENNReal.ofReal (w k) else 0) =
        fun _ ↦ 0 := by ext ω; simp [hk]
    exact heq ▸ measurable_const

/-- When each `τ k` (`k ≥ 1`) is an `ℱ`-stopping time, `waitRealProcess w τ` is strongly
`ℱ`-adapted. -/
theorem stronglyAdapted_waitRealProcess {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    (w : ℕ → ℝ) {τ : ℕ → Ω → WithTop ℕ} (hτ : ∀ k, 1 ≤ k → IsStoppingTime ℱ (τ k)) :
    StronglyAdapted ℱ (waitRealProcess w τ) := fun t ↦
  (adapted_waitProcess w hτ t).ennreal_toReal.stronglyMeasurable

/-- Evaluation of `stoppedValue (waitProcess w τ) σ ω` when `σ ω ≠ ⊤`. -/
lemma stoppedValue_waitProcess_of_ne_top {Ω : Type*} (w : ℕ → ℝ) (τ : ℕ → Ω → WithTop ℕ)
    {σ : Ω → WithTop ℕ} {ω : Ω} (hσ : σ ω ≠ ⊤) :
    stoppedValue (waitProcess w τ) σ ω =
      ∑' k : ℕ, if 1 ≤ k ∧ τ k ω ≤ σ ω then ENNReal.ofReal (w k) else 0 := by
  lift σ ω to ℕ using hσ with t ht
  rw [stoppedValue_of_eq ht.symm, waitProcess_apply]
  rfl

/-- Finite-subset lower bound for `waitProcess`: if every `k ∈ S` satisfies `1 ≤ k` and
`τ k ω ≤ t`, then `∑ k ∈ S, ENNReal.ofReal (w k) ≤ waitProcess w τ t ω`. -/
theorem finset_sum_le_waitProcess {Ω : Type*} {w : ℕ → ℝ} {τ : ℕ → Ω → WithTop ℕ}
    {t : ℕ} {ω : Ω} {S : Finset ℕ} (hS : ∀ k ∈ S, 1 ≤ k ∧ τ k ω ≤ (t : WithTop ℕ)) :
    ∑ k ∈ S, ENNReal.ofReal (w k) ≤ waitProcess w τ t ω := by
  rw [waitProcess_apply]
  calc ∑ k ∈ S, ENNReal.ofReal (w k)
      = ∑ k ∈ S, (if 1 ≤ k ∧ τ k ω ≤ (t : WithTop ℕ) then ENNReal.ofReal (w k) else 0) :=
        Finset.sum_congr rfl fun k hk ↦ by simp only [hS k hk, and_self, ↓reduceIte]
    _ ≤ ∑' k : ℕ, if 1 ≤ k ∧ τ k ω ≤ (t : WithTop ℕ) then ENNReal.ofReal (w k) else 0 :=
        sum_le_tsum S

/-- The extended-nonnegative *cumulative weight profile*
`W(x) = ∑' k : ℕ, if 1 ≤ k ∧ b k ≤ x then ENNReal.ofReal (w k) else 0`. -/
noncomputable def weightProfileENNReal (b w : ℕ → ℝ) (x : ℝ) : ℝ≥0∞ :=
  ∑' k : ℕ, if 1 ≤ k ∧ b k ≤ x then ENNReal.ofReal (w k) else 0

lemma weightProfileENNReal_def (b w : ℕ → ℝ) :
    weightProfileENNReal b w =
      fun x ↦ ∑' k : ℕ, if 1 ≤ k ∧ b k ≤ x then ENNReal.ofReal (w k) else 0 := rfl

@[simp, grind =]
lemma weightProfileENNReal_apply (b w : ℕ → ℝ) (x : ℝ) :
    weightProfileENNReal b w x =
      ∑' k : ℕ, if 1 ≤ k ∧ b k ≤ x then ENNReal.ofReal (w k) else 0 := rfl

/-- The real-valued *cumulative weight profile* `(weightProfileENNReal b w x).toReal`. -/
noncomputable def weightProfile (b w : ℕ → ℝ) (x : ℝ) : ℝ := (weightProfileENNReal b w x).toReal

lemma weightProfile_def (b w : ℕ → ℝ) :
    weightProfile b w = fun x ↦ (weightProfileENNReal b w x).toReal := rfl

@[simp, grind =]
lemma weightProfile_apply (b w : ℕ → ℝ) (x : ℝ) :
    weightProfile b w x = (weightProfileENNReal b w x).toReal := rfl

/-- `weightProfileENNReal b w` is nondecreasing on `ℝ`. -/
theorem monotone_weightProfileENNReal (b w : ℕ → ℝ) : Monotone (weightProfileENNReal b w) := by
  intro x y hxy
  simp only [weightProfileENNReal_apply]
  refine tsum_le_tsum fun k ↦ ?_
  by_cases hx : 1 ≤ k ∧ b k ≤ x
  · have hy : 1 ≤ k ∧ b k ≤ y := ⟨hx.1, hx.2.trans hxy⟩
    simp only [hx, hy, and_self, ↓reduceIte, le_rfl]
  · simp only [hx, ↓reduceIte, zero_le]

/-- Finite-subset lower bound for `weightProfileENNReal`. -/
theorem finset_sum_le_weightProfileENNReal {b w : ℕ → ℝ} {x : ℝ} {S : Finset ℕ}
    (hS : ∀ k ∈ S, 1 ≤ k ∧ b k ≤ x) :
    ∑ k ∈ S, ENNReal.ofReal (w k) ≤ weightProfileENNReal b w x := by
  rw [weightProfileENNReal_apply]
  calc ∑ k ∈ S, ENNReal.ofReal (w k)
      = ∑ k ∈ S, (if 1 ≤ k ∧ b k ≤ x then ENNReal.ofReal (w k) else 0) :=
        Finset.sum_congr rfl fun k hk ↦ by simp only [hS k hk, and_self, ↓reduceIte]
    _ ≤ ∑' k : ℕ, if 1 ≤ k ∧ b k ≤ x then ENNReal.ofReal (w k) else 0 :=
        sum_le_tsum S

/-- When `{k : ℕ | 1 ≤ k ∧ b k ≤ x}` is finite, `weightProfileENNReal b w x` equals the finite sum
over `hfin.toFinset`. -/
theorem weightProfileENNReal_eq_finset_sum {b w : ℕ → ℝ} {x : ℝ}
    (hfin : {k : ℕ | 1 ≤ k ∧ b k ≤ x}.Finite) :
    weightProfileENNReal b w x = ∑ k ∈ hfin.toFinset, ENNReal.ofReal (w k) := by
  rw [weightProfileENNReal_apply, tsum_eq_sum (s := hfin.toFinset)]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : 1 ≤ k ∧ b k ≤ x := hfin.mem_toFinset.mp hk
    simp only [hk', and_self, ↓reduceIte]
  · intro k hk
    have hk' : ¬ (1 ≤ k ∧ b k ≤ x) := fun h ↦ hk (hfin.mem_toFinset.mpr h)
    simp only [hk', ↓reduceIte]

/-- When `{k : ℕ | 1 ≤ k ∧ b k ≤ x}` is finite, `weightProfileENNReal b w x < ⊤`. -/
theorem weightProfileENNReal_lt_top_of_finite {b w : ℕ → ℝ} {x : ℝ}
    (hfin : {k : ℕ | 1 ≤ k ∧ b k ≤ x}.Finite) : weightProfileENNReal b w x < ⊤ := by
  rw [weightProfileENNReal_eq_finset_sum hfin]
  exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top

lemma weightProfile_nonneg (b w : ℕ → ℝ) (x : ℝ) : 0 ≤ weightProfile b w x := ENNReal.toReal_nonneg

/-- When `0 ≤ w k` (`k ≥ 1`) and `{k : ℕ | 1 ≤ k ∧ b k ≤ x}` is finite, `weightProfile b w x`
equals the finite real sum `∑ k ∈ hfin.toFinset, w k`. -/
theorem weightProfile_eq_finset_sum {b w : ℕ → ℝ} {x : ℝ} (hw : ∀ k, 1 ≤ k → 0 ≤ w k)
    (hfin : {k : ℕ | 1 ≤ k ∧ b k ≤ x}.Finite) :
    weightProfile b w x = ∑ k ∈ hfin.toFinset, w k := by
  rw [weightProfile_apply, weightProfileENNReal_eq_finset_sum hfin,
    ENNReal.toReal_sum fun _ _ ↦ ENNReal.ofReal_ne_top]
  exact Finset.sum_congr rfl fun k hk ↦ ENNReal.toReal_ofReal (hw k (hfin.mem_toFinset.mp hk).1)

/-- When `{k : ℕ | 1 ≤ k ∧ b k ≤ x}` is finite for every `x : ℝ`, `weightProfile b w` is
nondecreasing on `ℝ`. -/
theorem monotone_weightProfile_of_finite {b w : ℕ → ℝ}
    (hfin : ∀ x : ℝ, {k : ℕ | 1 ≤ k ∧ b k ≤ x}.Finite) :
    Monotone (weightProfile b w) := fun _ y hxy ↦
  ENNReal.toReal_mono (weightProfileENNReal_lt_top_of_finite (hfin y)).ne
    (monotone_weightProfileENNReal b w hxy)

section ProfileComparison
variable {Ω : Type*} {b w : ℕ → ℝ} {τ : ℕ → Ω → WithTop ℕ} {K t : ℕ} {ω : Ω} {x : ℝ}

private lemma sum_Ico_eq_tsum_ite (w : ℕ → ℝ) (K : ℕ) :
    ∑ k ∈ Finset.Ico 1 K, ENNReal.ofReal (w k) =
      ∑' k : ℕ, if k ∈ Finset.Ico 1 K then ENNReal.ofReal (w k) else 0 := by
  rw [tsum_eq_sum (s := Finset.Ico 1 K)]
  · exact Finset.sum_congr rfl fun k hk ↦ by simp only [hk, ↓reduceIte]
  · intro k hk; simp only [hk, ↓reduceIte]

/-- Upper sandwich bound comparing `waitProcess` to `weightProfileENNReal` up to finite prefix
`Finset.Ico 1 K` when every index `k ≥ K` with `1 ≤ k` and `τ k ω ≤ t` satisfies `b k ≤ x`. -/
theorem waitProcess_le_add_of_forall_ge
    (hge : ∀ k, K ≤ k → 1 ≤ k → τ k ω ≤ (t : WithTop ℕ) → b k ≤ x) :
    waitProcess w τ t ω ≤
      (∑ k ∈ Finset.Ico 1 K, ENNReal.ofReal (w k)) + weightProfileENNReal b w x := by
  rw [waitProcess_apply, sum_Ico_eq_tsum_ite w K, weightProfileENNReal_apply, ← tsum_add]
  refine tsum_le_tsum fun k ↦ ?_
  by_cases h : 1 ≤ k ∧ τ k ω ≤ (t : WithTop ℕ)
  · simp only [h, and_self, ↓reduceIte]
    by_cases hkK : k < K
    · simp only [Finset.mem_Ico.mpr ⟨h.1, hkK⟩, ↓reduceIte, le_self_add]
    · simp only [show 1 ≤ k ∧ b k ≤ x from ⟨h.1, hge k (not_lt.mp hkK) h.1 h.2⟩, and_self,
        ↓reduceIte, le_add_self]
  · simp only [h, ↓reduceIte, zero_le]

/-- Lower sandwich bound comparing `weightProfileENNReal` to `waitProcess` up to finite prefix
`Finset.Ico 1 K` when every index `k ≥ K` with `1 ≤ k` and `b k ≤ x` satisfies `τ k ω ≤ t`. -/
theorem weightProfileENNReal_le_waitProcess_add
    (hge : ∀ k, K ≤ k → 1 ≤ k → b k ≤ x → τ k ω ≤ (t : WithTop ℕ)) :
    weightProfileENNReal b w x ≤
      waitProcess w τ t ω + ∑ k ∈ Finset.Ico 1 K, ENNReal.ofReal (w k) := by
  rw [weightProfileENNReal_apply, waitProcess_apply, sum_Ico_eq_tsum_ite w K, ← tsum_add]
  refine tsum_le_tsum fun k ↦ ?_
  by_cases h : 1 ≤ k ∧ b k ≤ x
  · simp only [h, and_self, ↓reduceIte]
    by_cases hkK : k < K
    · simp only [Finset.mem_Ico.mpr ⟨h.1, hkK⟩, ↓reduceIte, le_add_self]
    · simp only [show 1 ≤ k ∧ τ k ω ≤ (t : WithTop ℕ) from ⟨h.1, hge k (not_lt.mp hkK) h.1 h.2⟩,
        and_self, ↓reduceIte, le_self_add]
  · simp only [h, ↓reduceIte, zero_le]

/-- Nested-family upper bound for `waitProcess`: if `¬ (τ k ω ≤ t)` for all `k ≥ K` (`1 ≤ k`) and
`b k ≤ x` for all `1 ≤ k < K`, then `waitProcess w τ t ω ≤ weightProfileENNReal b w x`. -/
theorem waitProcess_le_weightProfileENNReal_of_nested
    (hnot : ∀ k, K ≤ k → 1 ≤ k → ¬ (τ k ω ≤ (t : WithTop ℕ)))
    (hlt : ∀ k, 1 ≤ k → k < K → b k ≤ x) :
    waitProcess w τ t ω ≤ weightProfileENNReal b w x := by
  rw [waitProcess_apply, weightProfileENNReal_apply]
  refine tsum_le_tsum fun k ↦ ?_
  by_cases h : 1 ≤ k ∧ τ k ω ≤ (t : WithTop ℕ)
  · have hkK : k < K := not_le.mp fun hge ↦ hnot k hge h.1 h.2
    have hbk : 1 ≤ k ∧ b k ≤ x := ⟨h.1, hlt k h.1 hkK⟩
    simp only [h, hbk, and_self, ↓reduceIte, le_rfl]
  · simp only [h, ↓reduceIte, zero_le]

/-- Nested-family lower bound for `waitProcess`: if every `k ≥ 1` with `b k ≤ x` satisfies
`k ≤ K`, and every `1 ≤ j ≤ K` satisfies `τ j ω ≤ t`, then
`weightProfileENNReal b w x ≤ waitProcess w τ t ω`. -/
theorem weightProfileENNReal_le_waitProcess_of_nested
    (hle : ∀ k, 1 ≤ k → b k ≤ x → k ≤ K)
    (hstop : ∀ j, 1 ≤ j → j ≤ K → τ j ω ≤ (t : WithTop ℕ)) :
    weightProfileENNReal b w x ≤ waitProcess w τ t ω := by
  rw [weightProfileENNReal_apply, waitProcess_apply]
  refine tsum_le_tsum fun k ↦ ?_
  by_cases h : 1 ≤ k ∧ b k ≤ x
  · have hτk : 1 ≤ k ∧ τ k ω ≤ (t : WithTop ℕ) := ⟨h.1, hstop k h.1 (hle k h.1 h.2)⟩
    simp only [h, hτk, and_self, ↓reduceIte, le_rfl]
  · simp only [h, ↓reduceIte, zero_le]

end ProfileComparison

end WaitAndProfile

/-! ### Logarithmic growth and profile exponent predicates -/

section LogGrowth

/-- A cumulative profile `W : ℝ → ℝ≥0∞` has *profile exponent* `ρ : ℝ` if
`ENNReal.log (W x) / (x : EReal)` converges to `(ρ : EReal)` as `x → ∞`. -/
def HasProfileExponent (W : ℝ → ℝ≥0∞) (ρ : ℝ) : Prop :=
  Tendsto (fun x : ℝ ↦ ENNReal.log (W x) / (x : EReal)) atTop (𝓝 (ρ : EReal))

lemma hasProfileExponent_def (W : ℝ → ℝ≥0∞) (ρ : ℝ) :
    HasProfileExponent W ρ =
      Tendsto (fun x : ℝ ↦ ENNReal.log (W x) / (x : EReal)) atTop (𝓝 (ρ : EReal)) := rfl

@[grind =]
lemma hasProfileExponent_iff {W : ℝ → ℝ≥0∞} {ρ : ℝ} :
    HasProfileExponent W ρ ↔
      Tendsto (fun x : ℝ ↦ ENNReal.log (W x) / (x : EReal)) atTop (𝓝 (ρ : EReal)) := Iff.rfl

private lemma ereal_log_div_pos_mem_Ioo_bot_top {y : ℝ≥0∞} {x : ℝ} (hx : 0 < x)
    (hmem : ENNReal.log y / (x : EReal) ∈ Set.Ioo (⊥ : EReal) ⊤) : 0 < y.toReal := by
  have hx_pos : (0 : EReal) < (x : EReal) := EReal.coe_pos.mpr hx
  have hx_ne_top : (x : EReal) ≠ ⊤ := EReal.coe_ne_top x
  rw [ENNReal.toReal_pos_iff]
  refine ⟨pos_iff_ne_zero.mpr fun hy0 ↦ ?_, lt_top_iff_ne_top.mpr fun hyt ↦ ?_⟩
  · rw [hy0, ENNReal.log_zero, EReal.bot_div_of_pos_ne_top hx_pos hx_ne_top] at hmem
    exact (lt_irrefl (⊥ : EReal)) hmem.1
  · rw [hyt, ENNReal.log_top, EReal.top_div_of_pos_ne_top hx_pos hx_ne_top] at hmem
    exact (lt_irrefl (⊤ : EReal)) hmem.2

private lemma ereal_log_div_eq_coe_of_toReal_pos {y : ℝ≥0∞} (hy : 0 < y.toReal) (x : ℝ) :
    ENNReal.log y / (x : EReal) = ((Real.log y.toReal / x : ℝ) : EReal) := by
  rw [ENNReal.log_pos_real' hy, ← EReal.coe_div]

/-- Real-valued characterization of `HasProfileExponent`: `HasProfileExponent W ρ` holds iff
eventually `0 < (W x).toReal` and `Real.log (W x).toReal / x → ρ` as `x → ∞`. -/
theorem hasProfileExponent_iff_toReal {W : ℝ → ℝ≥0∞} {ρ : ℝ} :
    HasProfileExponent W ρ ↔
      (∀ᶠ x in atTop, 0 < (W x).toReal) ∧
        Tendsto (fun x : ℝ ↦ Real.log (W x).toReal / x) atTop (𝓝 ρ) := by
  rw [hasProfileExponent_iff]
  constructor
  · intro hlim
    have hmem : ∀ᶠ x in atTop, ENNReal.log (W x) / (x : EReal) ∈ Set.Ioo (⊥ : EReal) ⊤ :=
      hlim.eventually (isOpen_Ioo.mem_nhds ⟨EReal.bot_lt_coe ρ, EReal.coe_lt_top ρ⟩)
    have hpos : ∀ᶠ x in atTop, 0 < (W x).toReal := by
      filter_upwards [eventually_gt_atTop (0 : ℝ), hmem] with x hx hmx
      exact ereal_log_div_pos_mem_Ioo_bot_top hx hmx
    refine ⟨hpos, EReal.tendsto_coe.mp (hlim.congr' ?_)⟩
    filter_upwards [hpos] with x hx using ereal_log_div_eq_coe_of_toReal_pos hx x
  · rintro ⟨hpos, hreal⟩
    refine (EReal.tendsto_coe.mpr hreal).congr' ?_
    filter_upwards [hpos] with x hx using (ereal_log_div_eq_coe_of_toReal_pos hx x).symm

/-- Real-valued characterization of `HasProfileExponent` for `fun x ↦ ENNReal.ofReal (f x)`. -/
theorem hasProfileExponent_ofReal_iff {f : ℝ → ℝ} {ρ : ℝ} :
    HasProfileExponent (fun x ↦ ENNReal.ofReal (f x)) ρ ↔
      (∀ᶠ x in atTop, 0 < f x) ∧ Tendsto (fun x : ℝ ↦ Real.log (f x) / x) atTop (𝓝 ρ) := by
  rw [hasProfileExponent_iff_toReal]
  have hpos_iff : (∀ᶠ x in atTop, 0 < (ENNReal.ofReal (f x)).toReal) ↔ ∀ᶠ x in atTop, 0 < f x :=
    eventually_congr (Eventually.of_forall fun _ ↦ by
      simp [ENNReal.toReal_pos_iff, ENNReal.ofReal_pos])
  refine ⟨fun ⟨hpos, hlim⟩ ↦ ?_, fun ⟨hpos, hlim⟩ ↦ ?_⟩
  · have hf := hpos_iff.mp hpos
    refine ⟨hf, hlim.congr' ?_⟩
    filter_upwards [hf] with x hx using by rw [ENNReal.toReal_ofReal hx.le]
  · refine ⟨hpos_iff.mpr hpos, hlim.congr' ?_⟩
    filter_upwards [hpos] with x hx using by rw [ENNReal.toReal_ofReal hx.le]

theorem hasProfileExponent_weightProfileENNReal_iff_weightProfile {b w : ℕ → ℝ} {ρ : ℝ} :
    HasProfileExponent (weightProfileENNReal b w) ρ ↔
      (∀ᶠ x in atTop, 0 < weightProfile b w x) ∧
        Tendsto (fun x : ℝ ↦ Real.log (weightProfile b w x) / x) atTop (𝓝 ρ) :=
  hasProfileExponent_iff_toReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- An `ℝ≥0∞`-valued process `M : ℕ → Ω → ℝ≥0∞` has *almost-sure logarithmic growth rate* `L : ℝ`
under `Q` if `ENNReal.log (M t ω) / (t : EReal)` converges to `(L : EReal)` `Q`-a.s. as `t → ∞`. -/
def HasLogGrowthAE (Q : Measure Ω) (M : ℕ → Ω → ℝ≥0∞) (L : ℝ) : Prop :=
  ∀ᵐ ω ∂Q, Tendsto (fun t : ℕ ↦ ENNReal.log (M t ω) / (t : EReal)) atTop (𝓝 (L : EReal))

lemma hasLogGrowthAE_def (Q : Measure Ω) (M : ℕ → Ω → ℝ≥0∞) (L : ℝ) :
    HasLogGrowthAE Q M L = (∀ᵐ ω ∂Q,
      Tendsto (fun t : ℕ ↦ ENNReal.log (M t ω) / (t : EReal)) atTop (𝓝 (L : EReal))) := rfl

@[grind =]
lemma hasLogGrowthAE_iff {Q : Measure Ω} {M : ℕ → Ω → ℝ≥0∞} {L : ℝ} :
    HasLogGrowthAE Q M L ↔
      ∀ᵐ ω ∂Q, Tendsto (fun t : ℕ ↦ ENNReal.log (M t ω) / (t : EReal)) atTop (𝓝 (L : EReal)) :=
  Iff.rfl

private lemma tendsto_log_div_natCast_iff_toReal {u : ℕ → ℝ≥0∞} {L : ℝ} :
    Tendsto (fun t : ℕ ↦ ENNReal.log (u t) / (t : EReal)) atTop (𝓝 (L : EReal)) ↔
      (∀ᶠ t in atTop, 0 < (u t).toReal) ∧
        Tendsto (fun t : ℕ ↦ Real.log (u t).toReal / (t : ℝ)) atTop (𝓝 L) := by
  constructor
  · intro hlim
    have hmem : ∀ᶠ t : ℕ in atTop, ENNReal.log (u t) / (t : EReal) ∈ Set.Ioo (⊥ : EReal) ⊤ :=
      hlim.eventually (isOpen_Ioo.mem_nhds ⟨EReal.bot_lt_coe L, EReal.coe_lt_top L⟩)
    have hpos : ∀ᶠ t : ℕ in atTop, 0 < (u t).toReal := by
      filter_upwards [eventually_ge_atTop 1, hmem] with t ht hmt
      rw [← EReal.coe_natCast] at hmt
      exact ereal_log_div_pos_mem_Ioo_bot_top (Nat.cast_pos.mpr ht) hmt
    refine ⟨hpos, EReal.tendsto_coe.mp (hlim.congr' ?_)⟩
    filter_upwards [hpos] with t ht
    rw [← EReal.coe_natCast]; exact ereal_log_div_eq_coe_of_toReal_pos ht (t : ℝ)
  · rintro ⟨hpos, hreal⟩
    refine (EReal.tendsto_coe.mpr hreal).congr' ?_
    filter_upwards [hpos] with t ht
    rw [← EReal.coe_natCast]; exact (ereal_log_div_eq_coe_of_toReal_pos ht (t : ℝ)).symm

/-- Real-valued characterization of `HasLogGrowthAE` via `(M t ω).toReal`. -/
theorem hasLogGrowthAE_iff_toReal {Q : Measure Ω} {M : ℕ → Ω → ℝ≥0∞} {L : ℝ} :
    HasLogGrowthAE Q M L ↔
      ∀ᵐ ω ∂Q, (∀ᶠ t in atTop, 0 < (M t ω).toReal) ∧
        Tendsto (fun t : ℕ ↦ Real.log (M t ω).toReal / (t : ℝ)) atTop (𝓝 L) :=
  eventually_congr (Eventually.of_forall fun _ ↦ tendsto_log_div_natCast_iff_toReal)

/-- Real-valued characterization of `HasLogGrowthAE` for `fun t ω ↦ ENNReal.ofReal (E t ω)`. -/
theorem hasLogGrowthAE_ofReal_iff {Q : Measure Ω} {E : ℕ → Ω → ℝ} {L : ℝ} :
    HasLogGrowthAE Q (fun t ω ↦ ENNReal.ofReal (E t ω)) L ↔
      ∀ᵐ ω ∂Q, (∀ᶠ t in atTop, 0 < E t ω) ∧
        Tendsto (fun t : ℕ ↦ Real.log (E t ω) / (t : ℝ)) atTop (𝓝 L) := by
  rw [hasLogGrowthAE_iff_toReal]
  refine eventually_congr (Eventually.of_forall fun ω ↦ ?_)
  have hpos_iff : (∀ᶠ t in atTop, 0 < (ENNReal.ofReal (E t ω)).toReal) ↔
      ∀ᶠ t in atTop, 0 < E t ω :=
    eventually_congr (Eventually.of_forall fun _ ↦ by
      simp [ENNReal.toReal_pos_iff, ENNReal.ofReal_pos])
  refine ⟨fun ⟨hpos, hlim⟩ ↦ ?_, fun ⟨hpos, hlim⟩ ↦ ?_⟩
  · have hE := hpos_iff.mp hpos
    refine ⟨hE, hlim.congr' ?_⟩
    filter_upwards [hE] with t ht using by rw [ENNReal.toReal_ofReal ht.le]
  · refine ⟨hpos_iff.mpr hpos, hlim.congr' ?_⟩
    filter_upwards [hpos] with t ht using by rw [ENNReal.toReal_ofReal ht.le]

theorem hasLogGrowthAE_waitProcess_iff_waitRealProcess {Q : Measure Ω} {w : ℕ → ℝ}
    {τ : ℕ → Ω → WithTop ℕ} {L : ℝ} :
    HasLogGrowthAE Q (waitProcess w τ) L ↔
      ∀ᵐ ω ∂Q, (∀ᶠ t in atTop, 0 < waitRealProcess w τ t ω) ∧
        Tendsto (fun t : ℕ ↦ Real.log (waitRealProcess w τ t ω) / (t : ℝ)) atTop (𝓝 L) :=
  hasLogGrowthAE_iff_toReal

/-- An `ℝ≥0∞`-valued process `M : ℕ → Ω → ℝ≥0∞` has *logarithmic growth rate `L : ℝ` in
`Q`-probability* if for every `ε > 0`, the `Q`-measure of
`{ω | ENNReal.log (M t ω) / (t : EReal) ∉ Set.Ioo ↑(L - ε) ↑(L + ε)}` tends to `0` as `t → ∞`. -/
def HasLogGrowthInProb (Q : Measure Ω) (M : ℕ → Ω → ℝ≥0∞) (L : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun t : ℕ ↦
    Q {ω | ENNReal.log (M t ω) / (t : EReal) ∉
      Set.Ioo ((L - ε : ℝ) : EReal) ((L + ε : ℝ) : EReal)}) atTop (𝓝 0)

lemma hasLogGrowthInProb_def (Q : Measure Ω) (M : ℕ → Ω → ℝ≥0∞) (L : ℝ) :
    HasLogGrowthInProb Q M L = (∀ ε : ℝ, 0 < ε → Tendsto (fun t : ℕ ↦
      Q {ω | ENNReal.log (M t ω) / (t : EReal) ∉
        Set.Ioo ((L - ε : ℝ) : EReal) ((L + ε : ℝ) : EReal)}) atTop (𝓝 0)) := rfl

@[grind =]
lemma hasLogGrowthInProb_iff {Q : Measure Ω} {M : ℕ → Ω → ℝ≥0∞} {L : ℝ} :
    HasLogGrowthInProb Q M L ↔ ∀ ε : ℝ, 0 < ε → Tendsto (fun t : ℕ ↦
      Q {ω | ENNReal.log (M t ω) / (t : EReal) ∉
        Set.Ioo ((L - ε : ℝ) : EReal) ((L + ε : ℝ) : EReal)}) atTop (𝓝 0) := Iff.rfl

/-- Closed-interval characterization of `HasLogGrowthInProb` replacing `Set.Ioo` with `Set.Icc`. -/
theorem hasLogGrowthInProb_iff_Icc {Q : Measure Ω} {M : ℕ → Ω → ℝ≥0∞} {L : ℝ} :
    HasLogGrowthInProb Q M L ↔ ∀ ε : ℝ, 0 < ε → Tendsto (fun t : ℕ ↦
      Q {ω | ENNReal.log (M t ω) / (t : EReal) ∉
        Set.Icc ((L - ε : ℝ) : EReal) ((L + ε : ℝ) : EReal)}) atTop (𝓝 0) := by
  rw [hasLogGrowthInProb_iff]
  constructor
  · intro h ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ε hε)
      (fun _ ↦ bot_le) fun _ ↦ measure_mono fun _ hω hmem ↦ hω (Set.Ioo_subset_Icc_self hmem)
  · intro h ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h (ε / 2) (half_pos hε))
      (fun _ ↦ bot_le) fun _ ↦ measure_mono fun _ hω hmem ↦ hω ?_
    exact ⟨(EReal.coe_lt_coe_iff.mpr (by linarith)).trans_le hmem.1,
      hmem.2.trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith))⟩

private lemma ereal_log_div_natCast_mem_Ioo_iff {y : ℝ≥0∞} {t : ℕ} (ht : 1 ≤ t) {a b : ℝ} :
    ENNReal.log y / (t : EReal) ∈ Set.Ioo (a : EReal) (b : EReal) ↔
      0 < y.toReal ∧ Real.log y.toReal / (t : ℝ) ∈ Set.Ioo a b := by
  constructor
  · intro hmem
    have hbot_top : ENNReal.log y / ((t : ℝ) : EReal) ∈ Set.Ioo (⊥ : EReal) ⊤ := by
      rw [EReal.coe_natCast]
      exact ⟨(EReal.bot_lt_coe a).trans hmem.1, hmem.2.trans (EReal.coe_lt_top b)⟩
    have hy : 0 < y.toReal := ereal_log_div_pos_mem_Ioo_bot_top (Nat.cast_pos.mpr ht) hbot_top
    rw [← EReal.coe_natCast, ereal_log_div_eq_coe_of_toReal_pos hy (t : ℝ)] at hmem
    exact ⟨hy, EReal.coe_lt_coe_iff.mp hmem.1, EReal.coe_lt_coe_iff.mp hmem.2⟩
  · rintro ⟨hy, h1, h2⟩
    rw [← EReal.coe_natCast, ereal_log_div_eq_coe_of_toReal_pos hy (t : ℝ)]
    exact ⟨EReal.coe_lt_coe_iff.mpr h1, EReal.coe_lt_coe_iff.mpr h2⟩

/-- Real-valued characterization of `HasLogGrowthInProb` via `(M t ω).toReal`. -/
theorem hasLogGrowthInProb_iff_toReal {Q : Measure Ω} {M : ℕ → Ω → ℝ≥0∞} {L : ℝ} :
    HasLogGrowthInProb Q M L ↔ ∀ ε : ℝ, 0 < ε → Tendsto (fun t : ℕ ↦
      Q {ω | ¬ (0 < (M t ω).toReal ∧
        Real.log (M t ω).toReal / (t : ℝ) ∈ Set.Ioo (L - ε) (L + ε))}) atTop (𝓝 0) := by
  rw [hasLogGrowthInProb_iff]
  refine forall₂_congr fun ε _ ↦ tendsto_congr' ?_
  filter_upwards [eventually_ge_atTop 1] with t ht
  congr 1; ext ω; exact not_congr (ereal_log_div_natCast_mem_Ioo_iff ht)

/-- Real-valued characterization of `HasLogGrowthInProb` for `fun t ω ↦ ENNReal.ofReal (E t ω)`. -/
theorem hasLogGrowthInProb_ofReal_iff {Q : Measure Ω} {E : ℕ → Ω → ℝ} {L : ℝ} :
    HasLogGrowthInProb Q (fun t ω ↦ ENNReal.ofReal (E t ω)) L ↔
      ∀ ε : ℝ, 0 < ε → Tendsto (fun t : ℕ ↦
        Q {ω | ¬ (0 < E t ω ∧ Real.log (E t ω) / (t : ℝ) ∈ Set.Ioo (L - ε) (L + ε))})
        atTop (𝓝 0) := by
  rw [hasLogGrowthInProb_iff_toReal]
  refine forall₂_congr fun ε _ ↦ tendsto_congr' ?_
  filter_upwards [eventually_ge_atTop 1] with t _
  congr 1; ext ω; simp only [mem_ofPred_eq]
  refine not_congr ⟨fun ⟨hpos, hmem⟩ ↦ ?_, fun ⟨hpos, hmem⟩ ↦ ?_⟩
  · have hE : 0 < E t ω := ENNReal.ofReal_pos.mp (ENNReal.toReal_pos_iff.mp hpos).1
    rw [ENNReal.toReal_ofReal hE.le] at hmem; exact ⟨hE, hmem⟩
  · refine ⟨ENNReal.toReal_pos (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top, ?_⟩
    rwa [ENNReal.toReal_ofReal hpos.le]

theorem hasLogGrowthInProb_waitProcess_iff_waitRealProcess {Q : Measure Ω} {w : ℕ → ℝ}
    {τ : ℕ → Ω → WithTop ℕ} {L : ℝ} :
    HasLogGrowthInProb Q (waitProcess w τ) L ↔ ∀ ε : ℝ, 0 < ε → Tendsto (fun t : ℕ ↦
      Q {ω | ¬ (0 < waitRealProcess w τ t ω ∧
        Real.log (waitRealProcess w τ t ω) / (t : ℝ) ∈ Set.Ioo (L - ε) (L + ε))}) atTop (𝓝 0) :=
  hasLogGrowthInProb_iff_toReal

/-- Almost-sure logarithmic growth `HasLogGrowthAE Q M L` implies logarithmic growth in
`Q`-probability `HasLogGrowthInProb Q M L` on any finite measure space whenever each `M t` is
`Q`-a.e. measurable. -/
theorem HasLogGrowthAE.hasLogGrowthInProb {Q : Measure Ω} [IsFiniteMeasure Q]
    {M : ℕ → Ω → ℝ≥0∞} {L : ℝ} (h : HasLogGrowthAE Q M L)
    (hM : ∀ t, AEMeasurable (M t) Q) : HasLogGrowthInProb Q M L := by
  intro ε hε
  let I_ε : Set EReal := Set.Ioo ((L - ε : ℝ) : EReal) ((L + ε : ℝ) : EReal)
  have hI_nhds : I_ε ∈ 𝓝 (L : EReal) := isOpen_Ioo.mem_nhds
    ⟨EReal.coe_lt_coe_iff.mpr (by linarith), EReal.coe_lt_coe_iff.mpr (by linarith)⟩
  let A : ℕ → Set Ω := fun t ↦ {ω | ENNReal.log (M t ω) / (t : EReal) ∉ I_ε}
  have hA_null (t : ℕ) : NullMeasurableSet (A t) Q := by
    have hmono : Monotone (fun y : ℝ≥0∞ ↦ ENNReal.log y / (t : EReal)) := fun _ _ hy ↦
      EReal.div_le_div_right_of_nonneg (Nat.cast_nonneg' t) (ENNReal.log_monotone hy)
    exact (hmono.measurable.comp_aemeasurable (hM t)).nullMeasurable isOpen_Ioo.measurableSet.compl
  let B : ℕ → Set Ω := fun N ↦ ⋃ t ≥ N, A t
  have hB_null (N : ℕ) : NullMeasurableSet (B N) Q :=
    NullMeasurableSet.biUnion (Set.to_countable _) fun t _ ↦ hA_null t
  have hB_anti : Antitone B := fun _ _ hmn _ hω ↦ by
    simp only [B, mem_iUnion] at hω ⊢; obtain ⟨t, htm, ht⟩ := hω; exact ⟨t, hmn.trans htm, ht⟩
  have hinter_zero : Q (⋂ N, B N) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [h] with ω hω hmem
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hω.eventually hI_nhds)
    have hBN : ω ∈ B N := mem_iInter.mp hmem N
    simp only [B, mem_iUnion, exists_prop] at hBN
    obtain ⟨t, htN, ht⟩ := hBN
    exact ht (hN t htN)
  have hB_lim : Tendsto (fun N ↦ Q (B N)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, hinter_zero] using
      tendsto_measure_iInter_atTop hB_null hB_anti ⟨0, measure_ne_top Q _⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB_lim
    (fun _ ↦ bot_le) fun t ↦ measure_mono fun _ hω ↦ ?_
  simp only [B, mem_iUnion]; exact ⟨t, le_rfl, hω⟩

theorem HasLogGrowthAE.hasLogGrowthInProb_of_adapted {Q : Measure Ω} [IsFiniteMeasure Q]
    {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → ℝ≥0∞} {L : ℝ} (h : HasLogGrowthAE Q M L)
    (hadp : Adapted ℱ M) : HasLogGrowthInProb Q M L :=
  h.hasLogGrowthInProb fun t ↦ ((hadp t).mono (ℱ.le t) le_rfl).aemeasurable

end LogGrowth

/-! ### Composite e-process validity, consistency transfer, and universal profile bound -/

section ValidityConsistencyProfileBound

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma measurableSet_ne_top_and_le {ℱ : Filtration ℕ mΩ} {τ σ : Ω → WithTop ℕ}
    (hτ : IsStoppingTime ℱ τ) (hσ : IsStoppingTime ℱ σ) :
    MeasurableSet {ω | σ ω ≠ ⊤ ∧ τ ω ≤ σ ω} := by
  have hset : {ω | σ ω ≠ ⊤ ∧ τ ω ≤ σ ω} =
      ⋃ t : ℕ, {ω | σ ω = (t : WithTop ℕ)} ∩ {ω | τ ω ≤ (t : WithTop ℕ)} := by
    ext ω; simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    refine ⟨fun ⟨hne, hle⟩ ↦ ?_, fun ⟨t, hst, hle⟩ ↦ ⟨hst ▸ WithTop.coe_ne_top, hst ▸ hle⟩⟩
    lift σ ω to ℕ using hne with t; exact ⟨t, rfl, hle⟩
  rw [hset]
  exact MeasurableSet.iUnion fun t ↦
    ((measurableSet_singleton _).preimage hσ.measurable').inter (ℱ.le t _ (hτ t))

/-- **Composite extended-real e-process validity of WAIT aggregation**: if `τ` is a sequential test
family for `P₀` at level sequence `α` and `w` is a subprobability weight sequence for `α`, then
`waitProcess w τ` satisfies `IsCompositeENNRealEProcess (waitProcess w τ) ℱ P₀`. -/
theorem waitProcess_isCompositeENNRealEProcess {ℱ : Filtration ℕ mΩ} {P₀ : Set (Measure Ω)}
    {α w : ℕ → ℝ} {τ : ℕ → Ω → WithTop ℕ}
    (hτ : IsSequentialTestFamily ℱ P₀ α τ) (hw : IsSubprobWeightSeq α w) :
    IsCompositeENNRealEProcess (waitProcess w τ) ℱ P₀ := by
  refine ⟨adapted_waitProcess w fun k hk ↦ hτ.isStoppingTime hk, fun P hP σ hσ ↦ ?_⟩
  let g : ℕ → Ω → ℝ≥0∞ := fun k ω ↦
    if 1 ≤ k ∧ σ ω ≠ ⊤ ∧ τ k ω ≤ σ ω then ENNReal.ofReal (w k) else 0
  have hg_ind {k : ℕ} (hk : 1 ≤ k) :
      g k = {ω | σ ω ≠ ⊤ ∧ τ k ω ≤ σ ω}.indicator (fun _ ↦ ENNReal.ofReal (w k)) := by
    ext ω; by_cases hω : σ ω ≠ ⊤ ∧ τ k ω ≤ σ ω <;> simp [g, hk, hω]
  have hg_zero {k : ℕ} (hk : ¬ 1 ≤ k) : g k = 0 := by ext ω; simp [g, hk]
  have heq : {ω | σ ω ≠ ⊤}.indicator (stoppedValue (waitProcess w τ) σ) =
      fun ω ↦ ∑' k : ℕ, g k ω := by
    ext ω
    by_cases hω : σ ω = ⊤
    · simp [g, hω]
    · rw [Set.indicator_of_mem (show ω ∈ {x | σ x ≠ ⊤} from hω),
        stoppedValue_waitProcess_of_ne_top w τ hω]
      exact tsum_congr fun k ↦ by simp [g, hω]
  have hg_meas (k : ℕ) : Measurable (g k) := by
    by_cases hk : 1 ≤ k
    · exact hg_ind hk ▸
        measurable_const.indicator (measurableSet_ne_top_and_le (hτ.isStoppingTime hk) hσ)
    · exact hg_zero hk ▸ measurable_const
  have hs : MeasurableSet {ω | σ ω ≠ ⊤} := hσ.measurableSet_eq_top.compl
  rw [← lintegral_indicator hs, heq, lintegral_tsum fun k ↦ (hg_meas k).aemeasurable]
  refine (tsum_le_tsum fun k ↦ ?_).trans hw.tsum_le_one
  by_cases hk : 1 ≤ k
  · simp only [hk, ↓reduceIte]
    rw [hg_ind hk, lintegral_indicator (measurableSet_ne_top_and_le (hτ.isStoppingTime hk) hσ),
      setLIntegral_const]
    have hsub : {ω | σ ω ≠ ⊤ ∧ τ k ω ≤ σ ω} ⊆ {ω | τ k ω < ⊤} := fun _ ⟨hne, hle⟩ ↦
      hle.trans_lt (lt_top_iff_ne_top.mpr hne)
    calc ENNReal.ofReal (w k) * P {ω | σ ω ≠ ⊤ ∧ τ k ω ≤ σ ω}
        ≤ ENNReal.ofReal (w k) * P {ω | τ k ω < ⊤} := by gcongr
      _ ≤ ENNReal.ofReal (w k) * ENNReal.ofReal (α k) := by
          gcongr; exact hτ.measure_lt_top_le hP hk
      _ = ENNReal.ofReal (w k * α k) := (ENNReal.ofReal_mul (hw.nonneg hk)).symm
  · simp [hk, hg_zero hk]

/-- **Composite real-valued e-process validity of WAIT aggregation**: under `IsSequentialTestFamily`
and `IsSubprobWeightSeq`, `waitRealProcess w τ` is a composite e-process for `P₀`. -/
theorem waitRealProcess_isCompositeEProcess {ℱ : Filtration ℕ mΩ} {P₀ : Set (Measure Ω)}
    {α w : ℕ → ℝ} {τ : ℕ → Ω → WithTop ℕ}
    (hτ : IsSequentialTestFamily ℱ P₀ α τ) (hw : IsSubprobWeightSeq α w) :
    IsCompositeEProcess (waitRealProcess w τ) ℱ P₀ :=
  (waitProcess_isCompositeENNRealEProcess hτ hw).isCompositeEProcess_toReal

/-- Under `IsSequentialTestFamily` and `IsSubprobWeightSeq`, `waitRealProcess w τ` is `P`-a.s.
nondecreasing in `t` for every `P ∈ P₀`. -/
theorem ae_monotone_waitRealProcess {ℱ : Filtration ℕ mΩ} {P₀ : Set (Measure Ω)}
    {α w : ℕ → ℝ} {τ : ℕ → Ω → WithTop ℕ}
    (hτ : IsSequentialTestFamily ℱ P₀ α τ) (hw : IsSubprobWeightSeq α w) :
    ∀ P ∈ P₀, ∀ᵐ ω ∂P, Monotone fun t ↦ waitRealProcess w τ t ω := by
  intro P hP
  have hM := waitProcess_isCompositeENNRealEProcess hτ hw
  filter_upwards [ae_all_iff.mpr fun t ↦ hM.ae_lt_top hP t] with ω hω s t hst
  exact ENNReal.toReal_mono (hω t).ne (monotone_waitProcess w τ ω hst)

/-- Bundled validity and `P`-a.s. monotonicity of `waitRealProcess w τ` across `P ∈ P₀`. -/
theorem waitRealProcess_isCompositeEProcess_and_ae_monotone {ℱ : Filtration ℕ mΩ}
    {P₀ : Set (Measure Ω)} {α w : ℕ → ℝ} {τ : ℕ → Ω → WithTop ℕ}
    (hτ : IsSequentialTestFamily ℱ P₀ α τ) (hw : IsSubprobWeightSeq α w) :
    IsCompositeEProcess (waitRealProcess w τ) ℱ P₀ ∧
      ∀ P ∈ P₀, ∀ᵐ ω ∂P, Monotone fun t ↦ waitRealProcess w τ t ω :=
  ⟨waitRealProcess_isCompositeEProcess hτ hw, ae_monotone_waitRealProcess hτ hw⟩

/-- **Consistency transfer from sequential tests to the WAIT aggregate**: if `k₀ ≥ 1`, `0 ≤ w k`
for all `k ≥ k₀`, the tail weight series `∑_{k ≥ k₀} w k` diverges, and `Q`-a.s. every `τ k`
(`k ≥ k₀`) is finite, then `waitProcess w τ t ω → ⊤` `Q`-a.s. as `t → ∞`. -/
theorem tendsto_waitProcess_atTop_ae {Q : Measure Ω} {w : ℕ → ℝ} {τ : ℕ → Ω → WithTop ℕ}
    {k₀ : ℕ} (hk₀ : 1 ≤ k₀) (hw : ∀ k, k₀ ≤ k → 0 ≤ w k)
    (hdiv : ¬ Summable fun k : ℕ ↦ if k₀ ≤ k then w k else 0)
    (hfin : ∀ᵐ ω ∂Q, ∀ k, k₀ ≤ k → τ k ω < ⊤) :
    ∀ᵐ ω ∂Q, Tendsto (fun t ↦ waitProcess w τ t ω) atTop (𝓝 ⊤) := by
  let g : ℕ → ℝ := fun k ↦ if k₀ ≤ k then w k else 0
  have hg_nn (k : ℕ) : 0 ≤ g k := by
    by_cases hk : k₀ ≤ k
    · simp only [g, hk, ↓reduceIte]; exact hw k hk
    · simp [g, hk]
  have hsum_top : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, g k) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg hg_nn).mp hdiv
  filter_upwards [hfin] with ω hω
  refine ENNReal.tendsto_nhds_top fun m ↦ ?_
  obtain ⟨n, hn⟩ := (hsum_top.eventually_ge_atTop ((m : ℝ) + 1)).exists
  let T : ℕ := (Finset.Ico k₀ n).sup fun k ↦ (τ k ω).untopD 0
  filter_upwards [eventually_ge_atTop T] with t ht
  have hS : ∀ k ∈ Finset.Ico k₀ n, 1 ≤ k ∧ τ k ω ≤ (t : WithTop ℕ) := by
    intro k hk
    have hk_ge : k₀ ≤ k := (Finset.mem_Ico.mp hk).1
    have htk : τ k ω < ⊤ := hω k hk_ge
    refine ⟨hk₀.trans hk_ge, ?_⟩
    have hle_T : (τ k ω).untopD 0 ≤ T := Finset.le_sup (f := fun j ↦ (τ j ω).untopD 0) hk
    cases h : τ k ω with
    | top => exact absurd h htk.ne
    | coe r =>
      rw [h, WithTop.untopD_coe] at hle_T
      exact WithTop.coe_le_coe.mpr (hle_T.trans ht)
  have hsum_eq : ∑ k ∈ Finset.Ico k₀ n, ENNReal.ofReal (w k) =
      ENNReal.ofReal (∑ k ∈ Finset.range n, g k) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hg_nn k]
    by_cases hkn : k₀ ≤ n
    · rw [← Finset.sum_range_add_sum_Ico _ hkn]
      have h0 : ∑ k ∈ Finset.range k₀, ENNReal.ofReal (g k) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          have hlt : ¬ k₀ ≤ k := not_le_of_gt (Finset.mem_range.mp hk)
          simp [g, hlt]
      rw [h0, zero_add]
      exact Finset.sum_congr rfl fun k hk ↦ by simp [g, (Finset.mem_Ico.mp hk).1]
    · have hemp : Finset.Ico k₀ n = ∅ := Finset.Ico_eq_empty_of_le (le_of_not_ge hkn)
      have h0 : ∑ k ∈ Finset.range n, ENNReal.ofReal (g k) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          have hlt : ¬ k₀ ≤ k := not_le_of_gt ((Finset.mem_range.mp hk).trans_le (le_of_not_ge hkn))
          simp [g, hlt]
      rw [hemp, Finset.sum_empty, h0]
  calc (m : ℝ≥0∞)
      < ((m : ℝ≥0∞) + 1) := ENNReal.lt_add_right (ENNReal.natCast_ne_top m) one_ne_zero
    _ = ENNReal.ofReal ((m : ℝ) + 1) := by
        rw [ENNReal.ofReal_add (Nat.cast_nonneg m) zero_le_one, ENNReal.ofReal_natCast,
          ENNReal.ofReal_one]
    _ ≤ ENNReal.ofReal (∑ k ∈ Finset.range n, g k) := ENNReal.ofReal_le_ofReal hn
    _ = ∑ k ∈ Finset.Ico k₀ n, ENNReal.ofReal (w k) := hsum_eq.symm
    _ ≤ waitProcess w τ t ω := finset_sum_le_waitProcess hS

/-- Probability-one consistency transfer corollary when `Q` is a probability measure and
`Q {ω | ∀ k, k₀ ≤ k → τ k ω < ⊤} = 1`. -/
theorem tendsto_waitProcess_atTop_ae_of_measure_eq_one {ℱ : Filtration ℕ mΩ} {Q : Measure Ω}
    [IsProbabilityMeasure Q] {α w : ℕ → ℝ} {τ : ℕ → Ω → WithTop ℕ} {k₀ : ℕ}
    (hk₀ : 1 ≤ k₀) (hτ : ∀ k, 1 ≤ k → IsStoppingTime ℱ (τ k)) (hw : IsSubprobWeightSeq α w)
    (hdiv : ¬ Summable fun k : ℕ ↦ if k₀ ≤ k then w k else 0)
    (hprob : Q {ω | ∀ k, k₀ ≤ k → τ k ω < ⊤} = 1) :
    ∀ᵐ ω ∂Q, Tendsto (fun t ↦ waitProcess w τ t ω) atTop (𝓝 ⊤) := by
  have hm : MeasurableSet {ω | ∀ k, k₀ ≤ k → τ k ω < ⊤} := by
    have hset : {ω | ∀ k, k₀ ≤ k → τ k ω < ⊤} = ⋂ (k : ℕ) (_ : k₀ ≤ k), {ω | τ k ω = ⊤}ᶜ := by
      ext ω; simp [lt_top_iff_ne_top]
    rw [hset]
    exact MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun hk ↦
      (hτ k (hk₀.trans hk)).measurableSet_eq_top.compl
  have hfin : ∀ᵐ ω ∂Q, ∀ k, k₀ ≤ k → τ k ω < ⊤ := by
    rwa [ae_iff, show {ω | ¬ ∀ k, k₀ ≤ k → τ k ω < ⊤} = {ω | ∀ k, k₀ ≤ k → τ k ω < ⊤}ᶜ from rfl,
      prob_compl_eq_zero_iff hm]
  exact tendsto_waitProcess_atTop_ae hk₀ (fun _ hk ↦ hw.nonneg (hk₀.trans hk)) hdiv hfin

/-- **Universal exponential upper bound on the cumulative weight profile (`ℝ≥0∞` form)**: if
`0 < α k` for all `k ≥ 1` and `IsSubprobWeightSeq α w` holds, then
`weightProfileENNReal (logLevel α) w x ≤ ENNReal.ofReal (Real.exp x)` for every `x : ℝ`. -/
theorem weightProfileENNReal_le_exp {α w : ℕ → ℝ} (hα : ∀ k, 1 ≤ k → 0 < α k)
    (hw : IsSubprobWeightSeq α w) (x : ℝ) :
    weightProfileENNReal (logLevel α) w x ≤ ENNReal.ofReal (Real.exp x) := by
  rw [weightProfileENNReal_apply]
  have hterm (k : ℕ) :
      (if 1 ≤ k ∧ logLevel α k ≤ x then ENNReal.ofReal (w k) else 0) ≤
        ENNReal.ofReal (Real.exp x) *
          (if 1 ≤ k then ENNReal.ofReal (w k * α k) else 0) := by
    by_cases h : 1 ≤ k ∧ logLevel α k ≤ x
    · simp only [h, and_self, ↓reduceIte]
      rw [← ENNReal.ofReal_mul (Real.exp_pos x).le]
      refine ENNReal.ofReal_le_ofReal ?_
      have hexp_le : 1 / α k ≤ Real.exp x := by
        rw [← exp_logLevel (hα k h.1)]; exact Real.exp_le_exp.mpr h.2
      calc w k
          = (1 / α k) * (w k * α k) := by field_simp [(hα k h.1).ne']
        _ ≤ Real.exp x * (w k * α k) :=
            mul_le_mul_of_nonneg_right hexp_le (mul_nonneg (hw.nonneg h.1) (hα k h.1).le)
    · simp only [h, ↓reduceIte, zero_le]
  calc ∑' k : ℕ, (if 1 ≤ k ∧ logLevel α k ≤ x then ENNReal.ofReal (w k) else 0)
      ≤ ∑' k : ℕ, ENNReal.ofReal (Real.exp x) *
          (if 1 ≤ k then ENNReal.ofReal (w k * α k) else 0) := tsum_le_tsum hterm
    _ = ENNReal.ofReal (Real.exp x) *
          ∑' k : ℕ, (if 1 ≤ k then ENNReal.ofReal (w k * α k) else 0) := ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal (Real.exp x) * 1 := by gcongr; exact hw.tsum_le_one
    _ = ENNReal.ofReal (Real.exp x) := mul_one _

/-- Under `0 < α k` (`k ≥ 1`) and `IsSubprobWeightSeq α w`, `weightProfileENNReal (logLevel α) w x`
is strictly finite for every `x : ℝ`. -/
theorem weightProfileENNReal_logLevel_lt_top {α w : ℕ → ℝ} (hα : ∀ k, 1 ≤ k → 0 < α k)
    (hw : IsSubprobWeightSeq α w) (x : ℝ) :
    weightProfileENNReal (logLevel α) w x < ⊤ :=
  (weightProfileENNReal_le_exp hα hw x).trans_lt ENNReal.ofReal_lt_top

/-- **Universal exponential upper bound on the cumulative weight profile (real form)**: if
`0 < α k` for all `k ≥ 1` and `IsSubprobWeightSeq α w` holds, then
`weightProfile (logLevel α) w x ≤ Real.exp x` for every `x : ℝ`. -/
theorem weightProfile_le_exp {α w : ℕ → ℝ} (hα : ∀ k, 1 ≤ k → 0 < α k)
    (hw : IsSubprobWeightSeq α w) (x : ℝ) :
    weightProfile (logLevel α) w x ≤ Real.exp x := by
  rw [weightProfile_apply, ← ENNReal.toReal_ofReal (Real.exp_pos x).le]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (weightProfileENNReal_le_exp hα hw x)

/-- **Profile exponent upper bound**: if `0 < α k` for all `k ≥ 1` and `IsSubprobWeightSeq α w`
holds, then any profile exponent `ρ` of `weightProfileENNReal (logLevel α) w` satisfies `ρ ≤ 1`. -/
theorem profile_exponent_le_one {α w : ℕ → ℝ} {ρ : ℝ} (hα : ∀ k, 1 ≤ k → 0 < α k)
    (hw : IsSubprobWeightSeq α w)
    (hρ : HasProfileExponent (weightProfileENNReal (logLevel α) w) ρ) : ρ ≤ 1 := by
  have hev : ∀ᶠ x : ℝ in atTop,
      ENNReal.log (weightProfileENNReal (logLevel α) w x) / (x : EReal) ≤ ((1 : ℝ) : EReal) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hx_pos : (0 : EReal) < (x : EReal) := EReal.coe_pos.mpr hx
    have hlog_le : ENNReal.log (weightProfileENNReal (logLevel α) w x) ≤ (x : EReal) := by
      calc ENNReal.log (weightProfileENNReal (logLevel α) w x)
          ≤ ENNReal.log (ENNReal.ofReal (Real.exp x)) :=
            ENNReal.log_monotone (weightProfileENNReal_le_exp hα hw x)
        _ = (x : EReal) := by rw [ENNReal.log_ofReal_of_pos (Real.exp_pos x), Real.log_exp]
    calc ENNReal.log (weightProfileENNReal (logLevel α) w x) / (x : EReal)
        ≤ (x : EReal) / (x : EReal) := EReal.div_le_div_right_of_nonneg hx_pos.le hlog_le
      _ = ((1 : ℝ) : EReal) := EReal.div_self (EReal.coe_ne_bot x) (EReal.coe_ne_top x) hx_pos.ne'
  exact EReal.coe_le_coe_iff.mp (le_of_tendsto hρ hev)

end ValidityConsistencyProfileBound

end Papers.arxiv_2605_12720
