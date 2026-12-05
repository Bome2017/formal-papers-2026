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

public import PaperLib.Statistics.Sequential.WaldIdentity
public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2605_12720.Setup

import Mathlib.Probability.StrongLaw
import TauCeti.Probability.Process.StoppedValue

/-!
# First-Passage Sequential Tests from Score Processes

This module formalizes first-passage sequential tests constructed from real-valued score processes,
their composite Type-I error validity and pathwise almost-sure stopping-time scaling, their
specialization to strictly positive composite e-processes via Ville's inequality, and a concrete
infinite-horizon i.i.d. Bernoulli sequential probability ratio test (SPRT) family:

- **Score first-passage stopping times**: `scoreFirstPassage S α` as the infimum in `WithTop ℕ` of
  times `t : ℕ` where `S t ω ≥ log (1 / α)`, together with its `hittingAfter` bridge, finite-time
  crossing and stopped-value characterizations, automatic antitonicity in the level `α` (yielding
  pathwise nestedness for nonincreasing level schedules), and stopping-time measurability for
  adapted score processes.
- **Valid and pathwise-optimal tests from linear-drift score processes**: exponential tail control
  `⨆ P ∈ P₀, P {ω | (x : EReal) ≤ ⨆ t, (S t ω : EReal)} ≤ ENNReal.ofReal (exp (-x))` for `x ≥ 0`
  yields composite Type-I error validity `IsSequentialTestFamily` across `P₀`, while almost-sure
  linear drift `S_t / t → I` (`I > 0`) under an alternative `Q` yields `HasAlmostSureRate` at scale
  `logLevel α` with rate `I` whenever `α_k → 0` through positive levels.
- **Composite Ville specialization for strictly positive e-processes**: for any strictly positive
  composite e-process `E`, composite Ville's maximal inequality controls the running supremum of
  `log E_t`, identifying `scoreFirstPassage (fun t ω ↦ log (E t ω)) α` with the reciprocal
  threshold test `inf {t | 1 / α ≤ E_t}` and transferring logarithmic growth to threshold-time
  optimality.
- **Infinite-horizon i.i.d. Bernoulli SPRT model**: canonical product probability measures
  `bernoulliNullMeasure` (`Bernoulli(1 / 3)`) and `bernoulliAltMeasure` (`Bernoulli(2 / 3)`) on
  `ℕ → Bool`, cumulative log-likelihood-ratio score process `bernoulliScoreProcess`, likelihood
  ratio martingale `bernoulliLRProcess`, Kullback–Leibler drift `bernoulliKLRate = (1 / 3) * log 2`
  via the strong law of large numbers, composite sequential test validity, pathwise almost-sure
  rate, and nestedness.

## Main declarations

- `Papers.arxiv_2605_12720.scoreFirstPassage`,
  `Papers.arxiv_2605_12720.scoreFirstPassage_eq_hittingAfter`,
  `Papers.arxiv_2605_12720.antitoneOn_scoreFirstPassage`,
  `Papers.arxiv_2605_12720.monotone_scoreFirstPassage_of_antitoneOn`,
  `Papers.arxiv_2605_12720.isStoppingTime_scoreFirstPassage`
- `Papers.arxiv_2605_12720.scoreFirstPassage_iSup_measure_lt_top_le`,
  `Papers.arxiv_2605_12720.scoreFirstPassage_isSequentialTestFamily`,
  `Papers.arxiv_2605_12720.scoreFirstPassage_hasAlmostSureRate`,
  `Papers.arxiv_2605_12720.scoreFirstPassage_sequentialTestFamily_and_rate`
- `Papers.arxiv_2605_12720.IsCompositeEProcess.iSup_measure_iSup_log_ge_le`,
  `Papers.arxiv_2605_12720.scoreFirstPassage_log_eq`,
  `Papers.arxiv_2605_12720.IsCompositeEProcess.scoreFirstPassage_log_isSequentialTestFamily`,
  `Papers.arxiv_2605_12720.IsCompositeEProcess.scoreFirstPassage_log_hasAlmostSureRate`
- `Papers.arxiv_2605_12720.bernoulliNullMeasure`, `Papers.arxiv_2605_12720.bernoulliAltMeasure`,
  `Papers.arxiv_2605_12720.bernoulliLLRStep`, `Papers.arxiv_2605_12720.bernoulliFiltration`,
  `Papers.arxiv_2605_12720.bernoulliScoreProcess`, `Papers.arxiv_2605_12720.bernoulliLRProcess`,
  `Papers.arxiv_2605_12720.bernoulliKLRate`, `Papers.arxiv_2605_12720.bernoulliSPRTFamily`
- `Papers.arxiv_2605_12720.bernoulliKLRate_pos`,
  `Papers.arxiv_2605_12720.isTestMartingale_bernoulliLRProcess`,
  `Papers.arxiv_2605_12720.isCompositeEProcess_bernoulliLRProcess`,
  `Papers.arxiv_2605_12720.tendsto_bernoulliScoreProcess_div_ae`,
  `Papers.arxiv_2605_12720.isSequentialTestFamily_bernoulliSPRTFamily`,
  `Papers.arxiv_2605_12720.hasAlmostSureRate_bernoulliSPRTFamily`,
  `Papers.arxiv_2605_12720.monotone_bernoulliSPRTFamily_of_antitoneOn`

## Source correspondence

From `neurips_2026.tex`:

- `\label{sec:extremelycute}`: construction of valid and pathwise-optimal first-passage sequential
  tests from score processes, strictly positive composite e-processes, and i.i.d. log-likelihood
  ratios (`bernoulliNullMeasure`, `bernoulliAltMeasure`, `bernoulliScoreProcess`,
  `bernoulliLRProcess`, `bernoulliKLRate`, `bernoulliSPRTFamily`,
  `isTestMartingale_bernoulliLRProcess`, `tendsto_bernoulliScoreProcess_div_ae`,
  `isSequentialTestFamily_bernoulliSPRTFamily`, `hasAlmostSureRate_bernoulliSPRTFamily`).
- `\label{def:nested}` (automatic nestedness of score threshold families):
  `antitoneOn_scoreFirstPassage`, `monotone_scoreFirstPassage_of_antitoneOn`,
  `monotone_bernoulliSPRTFamily_of_antitoneOn`.
- `\label{prop:score-to-as}`: `scoreFirstPassage`, `scoreFirstPassage_iSup_measure_lt_top_le`,
  `scoreFirstPassage_isSequentialTestFamily`, `scoreFirstPassage_hasAlmostSureRate`,
  `scoreFirstPassage_sequentialTestFamily_and_rate`,
  `IsCompositeEProcess.iSup_measure_iSup_log_ge_le`, `scoreFirstPassage_log_eq`,
  `IsCompositeEProcess.scoreFirstPassage_log_isSequentialTestFamily`,
  `IsCompositeEProcess.scoreFirstPassage_log_hasAlmostSureRate`,
  `IsCompositeEProcess.scoreFirstPassage_log_sequentialTestFamily_and_rate`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2605_12720

/-! ### Score first-passage stopping times -/

section ScoreFirstPassage

/-- The *score first-passage time* `τ_α(ω) = inf {t ∈ ℕ | log (1 / α) ≤ S t ω}` valued in
`WithTop ℕ`. -/
noncomputable def scoreFirstPassage {Ω : Type*} (S : ℕ → Ω → ℝ) (α : ℝ) (ω : Ω) : WithTop ℕ :=
  sInf ((Nat.cast : ℕ → WithTop ℕ) '' {t : ℕ | Real.log (1 / α) ≤ S t ω})

lemma scoreFirstPassage_def {Ω : Type*} (S : ℕ → Ω → ℝ) (α : ℝ) :
    scoreFirstPassage S α =
      fun ω ↦ sInf ((Nat.cast : ℕ → WithTop ℕ) '' {t : ℕ | Real.log (1 / α) ≤ S t ω}) := rfl

@[simp, grind =]
lemma scoreFirstPassage_apply {Ω : Type*} (S : ℕ → Ω → ℝ) (α : ℝ) (ω : Ω) :
    scoreFirstPassage S α ω =
      sInf ((Nat.cast : ℕ → WithTop ℕ) '' {t : ℕ | Real.log (1 / α) ≤ S t ω}) := rfl

/-- `scoreFirstPassage S α` coincides with `MeasureTheory.hittingAfter S (Set.Ici (log (1 / α))) 0`.
-/
theorem scoreFirstPassage_eq_hittingAfter {Ω : Type*} (S : ℕ → Ω → ℝ) (α : ℝ) :
    scoreFirstPassage S α = hittingAfter S (Set.Ici (Real.log (1 / α))) 0 := by
  classical
  ext ω
  rw [scoreFirstPassage_apply, hittingAfter_def]
  simp only [Nat.zero_le, true_and, mem_Ici]
  split_ifs with hex
  · refine le_antisymm (sInf_le ⟨_, Nat.sInf_mem hex, rfl⟩) (le_sInf ?_)
    rintro _ ⟨t, ht, rfl⟩
    exact WithTop.coe_le_coe.mpr (Nat.sInf_le ht)
  · have hemp : {t : ℕ | Real.log (1 / α) ≤ S t ω} = ∅ :=
      Set.eq_empty_of_forall_notMem fun t ht ↦ hex ⟨t, ht⟩
    rw [hemp, image_empty, sInf_empty]

/-- `scoreFirstPassage S α ω ≤ t` holds if and only if `S` reaches `log (1 / α)` at some `s ≤ t`. -/
theorem scoreFirstPassage_le_iff {Ω : Type*} {S : ℕ → Ω → ℝ} {α : ℝ} {t : ℕ} {ω : Ω} :
    scoreFirstPassage S α ω ≤ (t : WithTop ℕ) ↔ ∃ s ≤ t, Real.log (1 / α) ≤ S s ω := by
  rw [scoreFirstPassage_apply]
  refine ⟨fun h ↦ ?_, fun ⟨s, hst, hs⟩ ↦
    (sInf_le (show (s : WithTop ℕ) ∈
      (Nat.cast : ℕ → WithTop ℕ) '' {u : ℕ | Real.log (1 / α) ≤ S u ω} from ⟨s, hs, rfl⟩)).trans
      (WithTop.coe_le_coe.mpr hst)⟩
  by_contra! hall
  have hgt : ((t + 1 : ℕ) : WithTop ℕ) ≤
      sInf ((Nat.cast : ℕ → WithTop ℕ) '' {u : ℕ | Real.log (1 / α) ≤ S u ω}) := by
    refine le_sInf ?_
    rintro _ ⟨u, hu, rfl⟩
    exact WithTop.coe_le_coe.mpr
      (Nat.succ_le_of_lt (lt_of_not_ge fun hut ↦ not_le_of_gt (hall u hut) hu))
  exact (not_le_of_gt (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self t))) (hgt.trans h)

/-- `scoreFirstPassage S α ω < ⊤` holds if and only if `S` reaches `log (1 / α)` at some finite
time `t : ℕ`. -/
theorem scoreFirstPassage_lt_top_iff {Ω : Type*} {S : ℕ → Ω → ℝ} {α : ℝ} {ω : Ω} :
    scoreFirstPassage S α ω < ⊤ ↔ ∃ t : ℕ, Real.log (1 / α) ≤ S t ω := by
  rw [lt_top_iff_ne_top, ne_eq, congrFun (scoreFirstPassage_eq_hittingAfter S α) ω,
    hittingAfter_eq_top_iff]
  push Not
  simp

/-- `scoreFirstPassage S α ω = ⊤` holds if and only if `S t ω < log (1 / α)` for every `t : ℕ`. -/
theorem scoreFirstPassage_eq_top_iff {Ω : Type*} {S : ℕ → Ω → ℝ} {α : ℝ} {ω : Ω} :
    scoreFirstPassage S α ω = ⊤ ↔ ∀ t : ℕ, S t ω < Real.log (1 / α) := by
  rw [congrFun (scoreFirstPassage_eq_hittingAfter S α) ω, hittingAfter_eq_top_iff]
  simp

/-- Whenever `scoreFirstPassage S α ω < ⊤`, the stopped value of `S` at `scoreFirstPassage S α` is
at least `log (1 / α)`. -/
theorem le_stoppedValue_scoreFirstPassage {Ω : Type*} {S : ℕ → Ω → ℝ} {α : ℝ} {ω : Ω}
    (h : scoreFirstPassage S α ω < ⊤) :
    Real.log (1 / α) ≤ stoppedValue S (scoreFirstPassage S α) ω := by
  have hne : hittingAfter S (Set.Ici (Real.log (1 / α))) 0 ω ≠ ⊤ := by
    rw [← congrFun (scoreFirstPassage_eq_hittingAfter S α) ω]
    exact h.ne
  rw [scoreFirstPassage_eq_hittingAfter]
  exact hittingAfter_mem_set_of_ne_top hne

/-- Strictly before `scoreFirstPassage S α ω`, the score process stays strictly below
`log (1 / α)`. -/
theorem lt_of_lt_scoreFirstPassage {Ω : Type*} {S : ℕ → Ω → ℝ} {α : ℝ} {t : ℕ} {ω : Ω}
    (ht : (t : WithTop ℕ) < scoreFirstPassage S α ω) :
    S t ω < Real.log (1 / α) := by
  rw [congrFun (scoreFirstPassage_eq_hittingAfter S α) ω] at ht
  exact not_le.mp (notMem_of_lt_hittingAfter ht (Nat.zero_le t))

/-- Automatic pathwise antitonicity of `scoreFirstPassage` on `(0, ∞)`: smaller positive levels `α`
yield larger thresholds `log (1 / α)` and therefore larger first-passage stopping times. -/
theorem antitoneOn_scoreFirstPassage {Ω : Type*} {S : ℕ → Ω → ℝ} {α₁ α₂ : ℝ} {ω : Ω}
    (hα₁ : 0 < α₁) (hle : α₁ ≤ α₂) :
    scoreFirstPassage S α₂ ω ≤ scoreFirstPassage S α₁ ω := by
  have hlog : Real.log (1 / α₂) ≤ Real.log (1 / α₁) :=
    Real.log_le_log (one_div_pos.mpr (hα₁.trans_le hle)) (one_div_le_one_div_of_le hα₁ hle)
  rw [scoreFirstPassage_apply, scoreFirstPassage_apply]
  exact sInf_le_sInf (Set.image_mono fun _ ht ↦ hlog.trans ht)

/-- For any positive level sequence `α` on `{k | 1 ≤ k}` that is nonincreasing on `{k | 1 ≤ k}`,
the thresholded stopping times `fun k ↦ scoreFirstPassage S (α k)` are pathwise nested for `k ≥ 1`.
-/
theorem monotone_scoreFirstPassage_of_antitoneOn {Ω : Type*} (S : ℕ → Ω → ℝ) {α : ℕ → ℝ}
    (hα_pos : ∀ k, 1 ≤ k → 0 < α k) (hanti : AntitoneOn α (Set.Ici 1)) :
    ∀ j k ω, 1 ≤ j → j ≤ k → scoreFirstPassage S (α j) ω ≤ scoreFirstPassage S (α k) ω :=
  fun _ k _ hj hjk ↦
    antitoneOn_scoreFirstPassage (hα_pos k (hj.trans hjk)) (hanti hj (hj.trans hjk) hjk)

/-- If `S` is `ℱ`-adapted, then `scoreFirstPassage S α` is an `ℱ`-stopping time. -/
theorem isStoppingTime_scoreFirstPassage {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {S : ℕ → Ω → ℝ} {α : ℝ} (hadp : Adapted ℱ S) :
    IsStoppingTime ℱ (scoreFirstPassage S α) := by
  rw [scoreFirstPassage_eq_hittingAfter]
  exact hadp.isStoppingTime_hittingAfter measurableSet_Ici

end ScoreFirstPassage

/-! ### Composite validity and pathwise first-order rate from score processes -/

section ScoreToAlmostSureRate

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- If `⨆ P ∈ P₀, P {ω | (x : EReal) ≤ ⨆ t : ℕ, (S t ω : EReal)} ≤ ENNReal.ofReal (exp (-x))`
for all `x ≥ 0`, then for every `α ∈ (0, 1)`, the worst-case Type-I error of
`scoreFirstPassage S α` across `P₀` is at most `ENNReal.ofReal α`. -/
theorem scoreFirstPassage_iSup_measure_lt_top_le {P₀ : Set (Measure Ω)} {S : ℕ → Ω → ℝ} {α : ℝ}
    (hbound : ∀ x : ℝ, 0 ≤ x →
      (⨆ P ∈ P₀, P {ω | (x : EReal) ≤ ⨆ t : ℕ, (S t ω : EReal)}) ≤
        ENNReal.ofReal (Real.exp (-x)))
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    (⨆ P ∈ P₀, P {ω | scoreFirstPassage S α ω < ⊤}) ≤ ENNReal.ofReal α := by
  have hx_nn : 0 ≤ Real.log (1 / α) := Real.log_nonneg (one_le_one_div hα.1 hα.2.le)
  have hsub : {ω | scoreFirstPassage S α ω < ⊤} ⊆
      {ω | ((Real.log (1 / α) : ℝ) : EReal) ≤ ⨆ t : ℕ, (S t ω : EReal)} := by
    intro ω hω
    obtain ⟨t, ht⟩ := scoreFirstPassage_lt_top_iff.mp hω
    exact (EReal.coe_le_coe_iff.mpr ht).trans (le_iSup (fun s : ℕ ↦ (S s ω : EReal)) t)
  have hexp : Real.exp (-Real.log (1 / α)) = α := by
    rw [one_div, Real.log_inv, neg_neg, Real.exp_log hα.1]
  calc (⨆ P ∈ P₀, P {ω | scoreFirstPassage S α ω < ⊤})
      ≤ ⨆ P ∈ P₀, P {ω | ((Real.log (1 / α) : ℝ) : EReal) ≤ ⨆ t : ℕ, (S t ω : EReal)} :=
        iSup₂_mono fun P _ ↦ measure_mono hsub
    _ ≤ ENNReal.ofReal (Real.exp (-Real.log (1 / α))) := hbound (Real.log (1 / α)) hx_nn
    _ = ENNReal.ofReal α := by rw [hexp]

/-- An `ℱ`-adapted score process satisfying the exponential running-supremum tail bound across `P₀`
generates a valid composite sequential test family `fun k ↦ scoreFirstPassage S (α k)` for any
level sequence `α` valued in `(0, 1)` on `{k | 1 ≤ k}`. -/
theorem scoreFirstPassage_isSequentialTestFamily {ℱ : Filtration ℕ mΩ} {P₀ : Set (Measure Ω)}
    {S : ℕ → Ω → ℝ} {α : ℕ → ℝ} (hadp : Adapted ℱ S)
    (hbound : ∀ x : ℝ, 0 ≤ x →
      (⨆ P ∈ P₀, P {ω | (x : EReal) ≤ ⨆ t : ℕ, (S t ω : EReal)}) ≤
        ENNReal.ofReal (Real.exp (-x)))
    (hα : ∀ k, 1 ≤ k → α k ∈ Set.Ioo (0 : ℝ) 1) :
    IsSequentialTestFamily ℱ P₀ α (fun k ↦ scoreFirstPassage S (α k)) := by
  rw [isSequentialTestFamily_iff]
  exact ⟨fun _ _ ↦ isStoppingTime_scoreFirstPassage hadp,
    fun k hk ↦ scoreFirstPassage_iSup_measure_lt_top_le hbound (hα k hk)⟩

private lemma scoreFirstPassage_eventually_sandwich_of_tendsto {S : ℕ → Ω → ℝ} {α : ℕ → ℝ}
    {I ε : ℝ} {ω : Ω} (hε0 : 0 < ε) (hεI : ε < I)
    (hω : Tendsto (fun t : ℕ ↦ S t ω / (t : ℝ)) atTop (𝓝 I))
    (hb_top : Tendsto (logLevel α) atTop atTop) :
    ∀ᶠ k in atTop, scoreFirstPassage S (α k) ω < ⊤ ∧
      1 / (I + ε) ≤ (((scoreFirstPassage S (α k) ω).untopD 0 : ℕ) : ℝ) / logLevel α k ∧
      (((scoreFirstPassage S (α k) ω).untopD 0 : ℕ) : ℝ) / logLevel α k ≤
        1 / (I - ε) + 1 / logLevel α k := by
  have hI_sub : 0 < I - ε := sub_pos.mpr hεI
  have hI_add : 0 < I + ε := by linarith
  have hev_t : ∀ᶠ t : ℕ in atTop, S t ω / (t : ℝ) ∈ Set.Ioo (I - ε) (I + ε) :=
    hω.eventually (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp hev_t
  let T : ℕ := max T₀ 1
  let M : ℝ := ∑ t ∈ Finset.range T, |S t ω|
  filter_upwards [hb_top.eventually_gt_atTop M, hb_top.eventually_gt_atTop 0,
    hb_top.eventually_ge_atTop ((T : ℝ) * (I - ε))] with k hM hb_pos hT_le
  let b : ℝ := logLevel α k
  have hb_eq : b = Real.log (1 / α k) := logLevel_apply α k
  let u : ℕ := ⌈b / (I - ε)⌉₊
  have hTu_real : (T : ℝ) ≤ (u : ℝ) :=
    ((le_div_iff₀ hI_sub).mpr hT_le).trans (Nat.le_ceil _)
  have hTu : T ≤ u := Nat.cast_le.mp hTu_real
  have hu_pos : 0 < (u : ℝ) :=
    (Nat.cast_pos.mpr (le_max_right T₀ 1)).trans_le hTu_real
  have hu_mem := hT₀ u ((le_max_left T₀ 1).trans hTu)
  have hSu_ge : Real.log (1 / α k) ≤ S u ω := by
    rw [← hb_eq]
    calc b = (I - ε) * (b / (I - ε)) := by field_simp [hI_sub.ne']
      _ ≤ (I - ε) * (u : ℝ) :=
          mul_le_mul_of_nonneg_left (Nat.le_ceil _) hI_sub.le
      _ ≤ S u ω := ((lt_div_iff₀ hu_pos).mp hu_mem.1).le
  have hle_u : scoreFirstPassage S (α k) ω ≤ (u : WithTop ℕ) :=
    scoreFirstPassage_le_iff.mpr ⟨u, le_rfl, hSu_ge⟩
  have hlt_top : scoreFirstPassage S (α k) ω < ⊤ := hle_u.trans_lt (WithTop.coe_lt_top u)
  refine ⟨hlt_top, ?_, ?_⟩
  · have hsv := le_stoppedValue_scoreFirstPassage hlt_top
    lift scoreFirstPassage S (α k) ω to ℕ using hlt_top.ne with n hn
    rw [WithTop.untopD_coe]
    have hSn_ge : b ≤ S n ω := by
      rw [stoppedValue_of_eq hn.symm, ← hb_eq] at hsv
      exact hsv
    have hTn : T ≤ n := by
      by_contra hlt
      have hSn_le : S n ω ≤ M := (le_abs_self _).trans
        (Finset.single_le_sum (fun s _ ↦ abs_nonneg (S s ω))
          (Finset.mem_range.mpr (not_le.mp hlt)))
      linarith
    have hn_pos : 0 < (n : ℝ) :=
      Nat.cast_pos.mpr ((le_max_right T₀ 1).trans hTn)
    have hn_mem := hT₀ n ((le_max_left T₀ 1).trans hTn)
    have hSn_le : S n ω ≤ (I + ε) * (n : ℝ) := ((div_lt_iff₀ hn_pos).mp hn_mem.2).le
    have hb_le : b ≤ (I + ε) * (n : ℝ) := hSn_ge.trans hSn_le
    rw [div_le_div_iff₀ hI_add hb_pos]
    linarith
  · lift scoreFirstPassage S (α k) ω to ℕ using hlt_top.ne with n hn
    rw [WithTop.untopD_coe]
    have hnu : (n : ℝ) ≤ (u : ℝ) := Nat.cast_le.mpr (WithTop.coe_le_coe.mp (hn ▸ hle_u))
    have hu_lt : (u : ℝ) ≤ b / (I - ε) + 1 :=
      (Nat.ceil_lt_add_one (div_nonneg hb_pos.le hI_sub.le)).le
    calc (n : ℝ) / b
        ≤ (b / (I - ε) + 1) / b := div_le_div_of_nonneg_right (hnu.trans hu_lt) hb_pos.le
      _ = 1 / (I - ε) + 1 / b := by
          rw [add_div, div_div, mul_comm (I - ε) b, ← div_div, div_self hb_pos.ne']

/-- **Pathwise almost-sure stopping-time scaling for score processes**: if `0 < I`, `S_t / t → I`
`Q`-almost surely as `t → ∞`, `0 < α k` eventually, and `α k → 0` as `k → ∞`, then
`fun k ↦ scoreFirstPassage S (α k)` achieves pathwise almost-sure rate `I` at scale `logLevel α`
under `Q`. -/
theorem scoreFirstPassage_hasAlmostSureRate {Q : Measure Ω} {S : ℕ → Ω → ℝ} {α : ℕ → ℝ} {I : ℝ}
    (hI : 0 < I) (hS : ∀ᵐ ω ∂Q, Tendsto (fun t : ℕ ↦ S t ω / (t : ℝ)) atTop (𝓝 I))
    (hα_pos : ∀ᶠ k in atTop, 0 < α k) (hα_zero : Tendsto α atTop (𝓝 0)) :
    HasAlmostSureRate Q (logLevel α) I (fun k ↦ scoreFirstPassage S (α k)) := by
  have hnhds : Tendsto α atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨hα_zero, hα_pos⟩
  have hb_top : Tendsto (logLevel α) atTop atTop :=
    (Filter.tendsto_neg_atBot_atTop.comp
      (Real.tendsto_log_nhdsGT_zero.comp hnhds)).congr fun k ↦ (logLevel_eq_neg_log α k).symm
  rw [hasAlmostSureRate_iff_eventually_lt_top_tendsto hI (hb_top.eventually_gt_atTop 0)]
  filter_upwards [hS] with ω hω
  have hfin : ∀ᶠ k in atTop, scoreFirstPassage S (α k) ω < ⊤ :=
    (scoreFirstPassage_eventually_sandwich_of_tendsto (half_pos hI) (half_lt_self hI)
      hω hb_top).mono fun _ h ↦ h.1
  refine ⟨hfin, (nhds_basis_Ioo_pos (1 / I)).tendsto_right_iff.mpr fun δ hδ ↦ ?_⟩
  let ε : ℝ := min (I / 2) (δ * I ^ 2 / 4)
  have hε0 : 0 < ε := lt_min (half_pos hI) (by positivity)
  have hεI2 : ε ≤ I / 2 := min_le_left _ _
  have hε_δ : ε ≤ δ * I ^ 2 / 4 := min_le_right _ _
  have hεI : ε < I := hεI2.trans_lt (half_lt_self hI)
  have hI_sub : 0 < I - ε := sub_pos.mpr hεI
  have hI_add : 0 < I + ε := by linarith
  have hlo_bound : 1 / I - δ < 1 / (I + ε) := by
    rw [lt_div_iff₀ hI_add]
    have h1 : (1 / I - δ) * (I + ε) = 1 + ε / I - δ * I - δ * ε := by
      field_simp [hI.ne']
      ring
    have h2 : ε / I < δ * I := by
      rw [div_lt_iff₀ hI]
      nlinarith [mul_pos hδ (sq_pos_of_pos hI)]
    linarith [mul_pos hδ hε0]
  have hhi_bound : 1 / (I - ε) ≤ 1 / I + δ / 2 := by
    rw [div_le_iff₀ hI_sub]
    have hprod : I ^ 2 / 2 ≤ I * (I - ε) := by nlinarith
    have hε_le : ε ≤ δ / 2 * (I * (I - ε)) := by nlinarith
    have hident : (1 / I + δ / 2) * (I - ε) = 1 + (δ / 2 * (I * (I - ε)) - ε) / I := by
      field_simp [hI.ne']
      ring
    have hnn : 0 ≤ (δ / 2 * (I * (I - ε)) - ε) / I := div_nonneg (by linarith) hI.le
    linarith
  filter_upwards [scoreFirstPassage_eventually_sandwich_of_tendsto hε0 hεI hω hb_top,
    hb_top.eventually_gt_atTop (2 / δ)] with k ⟨_, hlo, hhi⟩ hb_gt
  have hb_pos : 0 < logLevel α k := (div_pos zero_lt_two hδ).trans hb_gt
  have hinv_lt : 1 / logLevel α k < δ / 2 := by
    rw [div_lt_div_iff₀ hb_pos zero_lt_two]
    have := (div_lt_iff₀ hδ).mp hb_gt
    linarith
  exact ⟨hlo_bound.trans_le hlo, hhi.trans_lt (by linarith)⟩

/-- Bundled composite validity and pathwise almost-sure rate for `scoreFirstPassage` along any
level schedule `IsLevelSchedule α`. -/
theorem scoreFirstPassage_sequentialTestFamily_and_rate {ℱ : Filtration ℕ mΩ}
    {P₀ : Set (Measure Ω)} {Q : Measure Ω} {S : ℕ → Ω → ℝ} {α : ℕ → ℝ} {I : ℝ}
    (hadp : Adapted ℱ S)
    (hbound : ∀ x : ℝ, 0 ≤ x →
      (⨆ P ∈ P₀, P {ω | (x : EReal) ≤ ⨆ t : ℕ, (S t ω : EReal)}) ≤
        ENNReal.ofReal (Real.exp (-x)))
    (hI : 0 < I) (hS : ∀ᵐ ω ∂Q, Tendsto (fun t : ℕ ↦ S t ω / (t : ℝ)) atTop (𝓝 I))
    (hα : IsLevelSchedule α) :
    IsSequentialTestFamily ℱ P₀ α (fun k ↦ scoreFirstPassage S (α k)) ∧
      HasAlmostSureRate Q (logLevel α) I (fun k ↦ scoreFirstPassage S (α k)) :=
  ⟨scoreFirstPassage_isSequentialTestFamily hadp hbound fun _ hk ↦ hα.mem_Ioo hk,
    scoreFirstPassage_hasAlmostSureRate hI hS
      ((eventually_ge_atTop 1).mono fun _ hk ↦ hα.pos hk) hα.tendsto_zero⟩

end ScoreToAlmostSureRate

/-! ### Composite Ville application to strictly positive e-processes -/

section CompositeVilleLogEProcess

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **Composite Ville bound for the log-score of a strictly positive composite e-process**: if `E`
satisfies `IsCompositeEProcess E ℱ P₀` and `0 < E t ω` for all `t` and `ω`, then for every `x : ℝ`,
`⨆ P ∈ P₀, P {ω | (x : EReal) ≤ ⨆ t : ℕ, (log (E t ω) : EReal)} ≤ ENNReal.ofReal (exp (-x))`. -/
theorem IsCompositeEProcess.iSup_measure_iSup_log_ge_le {E : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ}
    {P₀ : Set (Measure Ω)} (hE : IsCompositeEProcess E ℱ P₀) (hpos : ∀ t ω, 0 < E t ω) (x : ℝ) :
    (⨆ P ∈ P₀, P {ω | (x : EReal) ≤ ⨆ t : ℕ, (Real.log (E t ω) : EReal)}) ≤
      ENNReal.ofReal (Real.exp (-x)) := by
  refine iSup₂_le fun P hP ↦ ?_
  let xm : ℕ → ℝ := fun m ↦ x - 1 / ((m : ℝ) + 1)
  have hxm_tendsto : Tendsto (fun m : ℕ ↦ ENNReal.ofReal (Real.exp (-xm m)))
      atTop (𝓝 (ENNReal.ofReal (Real.exp (-x)))) := by
    have hlin : Tendsto xm atTop (𝓝 x) := by
      simpa only [sub_zero] using
        (tendsto_const_nhds (x := x)).sub tendsto_one_div_add_atTop_nhds_zero_nat
    exact (ENNReal.continuous_ofReal.comp
      (Real.continuous_exp.comp continuous_neg)).continuousAt.tendsto.comp hlin
  refine ge_of_tendsto hxm_tendsto (Eventually.of_forall fun m ↦ ?_)
  have hsub : {ω | (x : EReal) ≤ ⨆ t : ℕ, (Real.log (E t ω) : EReal)} ⊆
      {ω | ∃ t : ℕ, Real.exp (xm m) ≤ E t ω} := by
    intro ω hω
    have hlt_x : ((xm m : ℝ) : EReal) < (x : EReal) :=
      EReal.coe_lt_coe_iff.mpr (sub_lt_self x (by positivity))
    obtain ⟨t, ht⟩ := lt_iSup_iff.mp (hlt_x.trans_le hω)
    exact ⟨t, (Real.exp_le_exp.mpr (EReal.coe_lt_coe_iff.mp ht).le).trans_eq
      (Real.exp_log (hpos t ω))⟩
  calc P {ω | (x : EReal) ≤ ⨆ t : ℕ, (Real.log (E t ω) : EReal)}
      ≤ P {ω | ∃ t : ℕ, Real.exp (xm m) ≤ E t ω} := measure_mono hsub
    _ ≤ ENNReal.ofReal (1 / Real.exp (xm m)) :=
        (hE.isEProcess hP).measure_exists_ge_le (Real.exp_pos (xm m))
    _ = ENNReal.ofReal (Real.exp (-xm m)) := by rw [one_div, ← Real.exp_neg]

/-- For a strictly positive process `E` and `0 < α`, the log-score first-passage time
`scoreFirstPassage (fun t ω ↦ log (E t ω)) α` coincides with the reciprocal threshold time
`sInf ((Nat.cast : ℕ → WithTop ℕ) '' {t : ℕ | 1 / α ≤ E t ω})`. -/
theorem scoreFirstPassage_log_eq {E : ℕ → Ω → ℝ} {α : ℝ} (hpos : ∀ t ω, 0 < E t ω) (hα : 0 < α)
    (ω : Ω) :
    scoreFirstPassage (fun t ω' ↦ Real.log (E t ω')) α ω =
      sInf ((Nat.cast : ℕ → WithTop ℕ) '' {t : ℕ | 1 / α ≤ E t ω}) := by
  rw [scoreFirstPassage_apply]
  congr 2
  ext t
  exact Real.log_le_log_iff (one_div_pos.mpr hα) (hpos t ω)

/-- For an `ℱ`-adapted strictly positive composite e-process `E`, the log-score first-passage
family `fun k ↦ scoreFirstPassage (fun t ω ↦ log (E t ω)) (α k)` is a valid sequential test family
for `P₀` whenever `α k ∈ (0, 1)` for `k ≥ 1`. -/
theorem IsCompositeEProcess.scoreFirstPassage_log_isSequentialTestFamily {E : ℕ → Ω → ℝ}
    {ℱ : Filtration ℕ mΩ} {P₀ : Set (Measure Ω)} {α : ℕ → ℝ}
    (hE : IsCompositeEProcess E ℱ P₀) (hadp : Adapted ℱ E) (hpos : ∀ t ω, 0 < E t ω)
    (hα : ∀ k, 1 ≤ k → α k ∈ Set.Ioo (0 : ℝ) 1) :
    IsSequentialTestFamily ℱ P₀ α
      (fun k ↦ scoreFirstPassage (fun t ω ↦ Real.log (E t ω)) (α k)) :=
  scoreFirstPassage_isSequentialTestFamily (fun t ↦ Real.measurable_log.comp (hadp t))
    (fun x _ ↦ hE.iSup_measure_iSup_log_ge_le hpos x) hα

/-- Variant of `IsCompositeEProcess.scoreFirstPassage_log_isSequentialTestFamily` extracting
`Adapted ℱ E` automatically when `P₀` is nonempty. -/
theorem IsCompositeEProcess.scoreFirstPassage_log_isSequentialTestFamily_of_nonempty
    {E : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ} {P₀ : Set (Measure Ω)} {α : ℕ → ℝ}
    (hE : IsCompositeEProcess E ℱ P₀) (hP₀ : P₀.Nonempty) (hpos : ∀ t ω, 0 < E t ω)
    (hα : ∀ k, 1 ≤ k → α k ∈ Set.Ioo (0 : ℝ) 1) :
    IsSequentialTestFamily ℱ P₀ α
      (fun k ↦ scoreFirstPassage (fun t ω ↦ Real.log (E t ω)) (α k)) := by
  obtain ⟨P, hP⟩ := hP₀
  exact hE.scoreFirstPassage_log_isSequentialTestFamily
    (hE.isEProcess hP).stronglyAdapted.adapted hpos hα

/-- Pathwise almost-sure stopping-time scaling for the log-score first-passage family
`fun k ↦ scoreFirstPassage (fun t ω ↦ log (E t ω)) (α k)` when `log (E t ω) / t → I` `Q`-a.s. -/
theorem IsCompositeEProcess.scoreFirstPassage_log_hasAlmostSureRate {E : ℕ → Ω → ℝ}
    {Q : Measure Ω} {α : ℕ → ℝ} {I : ℝ} (hI : 0 < I)
    (hlog : ∀ᵐ ω ∂Q, Tendsto (fun t : ℕ ↦ Real.log (E t ω) / (t : ℝ)) atTop (𝓝 I))
    (hα_pos : ∀ᶠ k in atTop, 0 < α k) (hα_zero : Tendsto α atTop (𝓝 0)) :
    HasAlmostSureRate Q (logLevel α) I
      (fun k ↦ scoreFirstPassage (fun t ω ↦ Real.log (E t ω)) (α k)) :=
  scoreFirstPassage_hasAlmostSureRate hI hlog hα_pos hα_zero

/-- Bridge from `HasLogGrowthAE Q (fun t ω ↦ ENNReal.ofReal (E t ω)) I` to pathwise almost-sure
stopping-time scaling for `fun k ↦ scoreFirstPassage (fun t ω ↦ log (E t ω)) (α k)`. -/
theorem HasLogGrowthAE.scoreFirstPassage_log_hasAlmostSureRate {E : ℕ → Ω → ℝ} {Q : Measure Ω}
    {α : ℕ → ℝ} {I : ℝ} (hlog : HasLogGrowthAE Q (fun t ω ↦ ENNReal.ofReal (E t ω)) I)
    (hI : 0 < I) (hα_pos : ∀ᶠ k in atTop, 0 < α k) (hα_zero : Tendsto α atTop (𝓝 0)) :
    HasAlmostSureRate Q (logLevel α) I
      (fun k ↦ scoreFirstPassage (fun t ω ↦ Real.log (E t ω)) (α k)) :=
  scoreFirstPassage_hasAlmostSureRate hI ((hasLogGrowthAE_ofReal_iff.mp hlog).mono fun _ h ↦ h.2)
    hα_pos hα_zero

/-- Bundled composite validity and pathwise almost-sure stopping-time rate for a strictly positive
`ℱ`-adapted composite e-process `E` along a level schedule `IsLevelSchedule α`. -/
theorem IsCompositeEProcess.scoreFirstPassage_log_sequentialTestFamily_and_rate {E : ℕ → Ω → ℝ}
    {ℱ : Filtration ℕ mΩ} {P₀ : Set (Measure Ω)} {Q : Measure Ω} {α : ℕ → ℝ} {I : ℝ}
    (hE : IsCompositeEProcess E ℱ P₀) (hadp : Adapted ℱ E) (hpos : ∀ t ω, 0 < E t ω)
    (hI : 0 < I)
    (hlog : ∀ᵐ ω ∂Q, Tendsto (fun t : ℕ ↦ Real.log (E t ω) / (t : ℝ)) atTop (𝓝 I))
    (hα : IsLevelSchedule α) :
    IsSequentialTestFamily ℱ P₀ α
      (fun k ↦ scoreFirstPassage (fun t ω ↦ Real.log (E t ω)) (α k)) ∧
      HasAlmostSureRate Q (logLevel α) I
        (fun k ↦ scoreFirstPassage (fun t ω ↦ Real.log (E t ω)) (α k)) :=
  ⟨hE.scoreFirstPassage_log_isSequentialTestFamily hadp hpos fun _ hk ↦ hα.mem_Ioo hk,
    IsCompositeEProcess.scoreFirstPassage_log_hasAlmostSureRate hI hlog
      ((eventually_ge_atTop 1).mono fun _ hk ↦ hα.pos hk) hα.tendsto_zero⟩

end CompositeVilleLogEProcess

/-! ### Concrete infinite-horizon i.i.d. Bernoulli SPRT model -/

section BernoulliSPRTModel

/-- Infinite-horizon i.i.d. Bernoulli(`1 / 3`) null probability measure on `ℕ → Bool`. -/
noncomputable def bernoulliNullMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ : ℕ ↦
    ENNReal.ofReal (1 / 3) • Measure.dirac true + ENNReal.ofReal (2 / 3) • Measure.dirac false

lemma bernoulliNullMeasure_def :
    bernoulliNullMeasure = Measure.infinitePi fun _ : ℕ ↦
      ENNReal.ofReal (1 / 3) • Measure.dirac true +
        ENNReal.ofReal (2 / 3) • Measure.dirac false := rfl

/-- Infinite-horizon i.i.d. Bernoulli(`2 / 3`) alternative probability measure on `ℕ → Bool`. -/
noncomputable def bernoulliAltMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ : ℕ ↦
    ENNReal.ofReal (2 / 3) • Measure.dirac true + ENNReal.ofReal (1 / 3) • Measure.dirac false

lemma bernoulliAltMeasure_def :
    bernoulliAltMeasure = Measure.infinitePi fun _ : ℕ ↦
      ENNReal.ofReal (2 / 3) • Measure.dirac true +
        ENNReal.ofReal (1 / 3) • Measure.dirac false := rfl

private noncomputable def weightedBoolCoin (p q : ℝ) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal q • Measure.dirac false

private lemma isProbabilityMeasure_weightedBoolCoin {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p + q = 1) : IsProbabilityMeasure (weightedBoolCoin p q) :=
  ⟨by simp [weightedBoolCoin, ← ENNReal.ofReal_add hp hq, hpq]⟩

private lemma integral_weightedBoolCoin {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (g : Bool → ℝ) :
    ∫ b, g b ∂weightedBoolCoin p q = p * g true + q * g false := by
  have : IsFiniteMeasure (ENNReal.ofReal p • Measure.dirac true) := ⟨by simp⟩
  have : IsFiniteMeasure (ENNReal.ofReal q • Measure.dirac false) := ⟨by simp⟩
  have hint_t : Integrable g (ENNReal.ofReal p • Measure.dirac true) := Integrable.of_finite
  have hint_f : Integrable g (ENNReal.ofReal q • Measure.dirac false) := Integrable.of_finite
  rw [weightedBoolCoin, integral_add_measure hint_t hint_f, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac, ENNReal.toReal_ofReal hp,
    ENNReal.toReal_ofReal hq, smul_eq_mul, smul_eq_mul]

/-- `bernoulliNullMeasure` is a probability measure on `ℕ → Bool`. -/
instance instIsProbabilityMeasureBernoulliNullMeasure :
    IsProbabilityMeasure bernoulliNullMeasure := by
  have : IsProbabilityMeasure (weightedBoolCoin (1 / 3) (2 / 3)) :=
    isProbabilityMeasure_weightedBoolCoin (by norm_num) (by norm_num) (by norm_num)
  change IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ ↦ weightedBoolCoin (1 / 3) (2 / 3))
  infer_instance

/-- `bernoulliAltMeasure` is a probability measure on `ℕ → Bool`. -/
instance instIsProbabilityMeasureBernoulliAltMeasure :
    IsProbabilityMeasure bernoulliAltMeasure := by
  have : IsProbabilityMeasure (weightedBoolCoin (2 / 3) (1 / 3)) :=
    isProbabilityMeasure_weightedBoolCoin (by norm_num) (by norm_num) (by norm_num)
  change IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ ↦ weightedBoolCoin (2 / 3) (1 / 3))
  infer_instance

/-- Single-observation log-likelihood ratio `log (dQ_0 / dP_0 (ω i)) = ± log 2` between
`Bernoulli(2 / 3)` and `Bernoulli(1 / 3)`. -/
noncomputable def bernoulliLLRStep (i : ℕ) (ω : ℕ → Bool) : ℝ :=
  (if ω i then 1 else -1) * Real.log 2

lemma bernoulliLLRStep_def :
    bernoulliLLRStep = fun (i : ℕ) (ω : ℕ → Bool) ↦ (if ω i then 1 else -1) * Real.log 2 := rfl

@[simp, grind =]
lemma bernoulliLLRStep_apply (i : ℕ) (ω : ℕ → Bool) :
    bernoulliLLRStep i ω = (if ω i then 1 else -1) * Real.log 2 := rfl

/-- Each coordinate log-likelihood-ratio step `bernoulliLLRStep i` is measurable on `ℕ → Bool`. -/
theorem measurable_bernoulliLLRStep (i : ℕ) : Measurable (bernoulliLLRStep i) := by
  have hφ : Measurable (fun b : Bool ↦ (if b then (1 : ℝ) else -1) * Real.log 2) :=
    Measurable.of_discrete
  exact hφ.comp (measurable_pi_apply i)

/-- The canonical prefix filtration on `ℕ → Bool` generated by `(bernoulliLLRStep 0, …)`. -/
noncomputable def bernoulliFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool)) :=
  prefixFiltration bernoulliLLRStep measurable_bernoulliLLRStep

lemma bernoulliFiltration_def :
    bernoulliFiltration = prefixFiltration bernoulliLLRStep measurable_bernoulliLLRStep := rfl

/-- The cumulative log-likelihood-ratio score process `S_t = ∑_{i=0}^{t-1} bernoulliLLRStep i`. -/
noncomputable def bernoulliScoreProcess : ℕ → (ℕ → Bool) → ℝ :=
  partialSumProcess bernoulliLLRStep

lemma bernoulliScoreProcess_def :
    bernoulliScoreProcess = partialSumProcess bernoulliLLRStep := rfl

@[simp, grind =]
lemma bernoulliScoreProcess_apply (t : ℕ) (ω : ℕ → Bool) :
    bernoulliScoreProcess t ω = partialSumProcess bernoulliLLRStep t ω := rfl

/-- The cumulative likelihood-ratio process `L_t = exp (bernoulliScoreProcess t)`. -/
noncomputable def bernoulliLRProcess : ℕ → (ℕ → Bool) → ℝ :=
  fun t ω ↦ Real.exp (bernoulliScoreProcess t ω)

lemma bernoulliLRProcess_def :
    bernoulliLRProcess = fun t ω ↦ Real.exp (bernoulliScoreProcess t ω) := rfl

@[simp, grind =]
lemma bernoulliLRProcess_apply (t : ℕ) (ω : ℕ → Bool) :
    bernoulliLRProcess t ω = Real.exp (bernoulliScoreProcess t ω) := rfl

/-- `bernoulliLRProcess` is strictly positive everywhere. -/
theorem bernoulliLRProcess_pos (t : ℕ) (ω : ℕ → Bool) : 0 < bernoulliLRProcess t ω :=
  Real.exp_pos _

/-- The Kullback–Leibler divergence rate `KL(Bernoulli(2 / 3) ‖ Bernoulli(1 / 3)) = (1 / 3) log 2`.
-/
noncomputable def bernoulliKLRate : ℝ := (1 / 3 : ℝ) * Real.log 2

lemma bernoulliKLRate_def : bernoulliKLRate = (1 / 3 : ℝ) * Real.log 2 := rfl

/-- The Kullback–Leibler drift rate `bernoulliKLRate` is strictly positive. -/
theorem bernoulliKLRate_pos : 0 < bernoulliKLRate := by
  rw [bernoulliKLRate_def]
  exact mul_pos (by norm_num) (Real.log_pos one_lt_two)

/-- Level-indexed family of one-sided Bernoulli SPRT first-passage stopping times
`τ_k(ω) = scoreFirstPassage bernoulliScoreProcess (α k) ω`. -/
noncomputable def bernoulliSPRTFamily (α : ℕ → ℝ) (k : ℕ) (ω : ℕ → Bool) : WithTop ℕ :=
  scoreFirstPassage bernoulliScoreProcess (α k) ω

lemma bernoulliSPRTFamily_def (α : ℕ → ℝ) :
    bernoulliSPRTFamily α = fun k ω ↦ scoreFirstPassage bernoulliScoreProcess (α k) ω := rfl

@[simp, grind =]
lemma bernoulliSPRTFamily_apply (α : ℕ → ℝ) (k : ℕ) (ω : ℕ → Bool) :
    bernoulliSPRTFamily α k ω = scoreFirstPassage bernoulliScoreProcess (α k) ω := rfl

/-- `bernoulliScoreProcess` is strongly adapted to `bernoulliFiltration`. -/
theorem stronglyAdapted_bernoulliScoreProcess :
    StronglyAdapted bernoulliFiltration bernoulliScoreProcess := by
  rw [bernoulliScoreProcess_def, bernoulliFiltration_def]
  exact stronglyAdapted_partialSumProcess fun k ↦
    (measurable_prefixFiltration_succ bernoulliLLRStep measurable_bernoulliLLRStep
      k).stronglyMeasurable

/-- `bernoulliLRProcess` is strongly adapted to `bernoulliFiltration`. -/
theorem stronglyAdapted_bernoulliLRProcess :
    StronglyAdapted bernoulliFiltration bernoulliLRProcess := fun t ↦
  Real.continuous_exp.comp_stronglyMeasurable (stronglyAdapted_bernoulliScoreProcess t)

private lemma infinitePi_bernoulli_iid {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1) :
    let μ := Measure.infinitePi fun _ : ℕ ↦ weightedBoolCoin p q
    iIndepFun bernoulliLLRStep μ ∧
      (∀ k, IdentDistrib (bernoulliLLRStep k) (bernoulliLLRStep 0) μ μ) ∧
      ∀ (k : ℕ) (g : Bool → ℝ),
        ∫ ω, g (ω k) ∂μ = p * g true + q * g false := by
  have : IsProbabilityMeasure (weightedBoolCoin p q) :=
    isProbabilityMeasure_weightedBoolCoin hp hq hpq
  let φ : Bool → ℝ := fun b ↦ (if b then (1 : ℝ) else -1) * Real.log 2
  have hφ : Measurable φ := Measurable.of_discrete
  refine ⟨iIndepFun_infinitePi (P := fun _ : ℕ ↦ weightedBoolCoin p q) (X := fun _ ↦ φ)
    (fun _ ↦ hφ), fun k ↦ ?_, fun k g ↦ ?_⟩
  · exact (IdentDistrib.mk (measurable_pi_apply k).aemeasurable
      (measurable_pi_apply 0).aemeasurable
      ((Measure.infinitePi_map_eval (fun _ : ℕ ↦ weightedBoolCoin p q) k).trans
        (Measure.infinitePi_map_eval (fun _ : ℕ ↦ weightedBoolCoin p q) 0).symm)).comp hφ
  · have hmap := Measure.infinitePi_map_eval (fun _ : ℕ ↦ weightedBoolCoin p q) k
    have hg : Measurable g := Measurable.of_discrete
    rw [← integral_map (measurable_pi_apply k).aemeasurable hg.aestronglyMeasurable, hmap,
      integral_weightedBoolCoin hp hq]

private lemma integrable_bernoulliLRProcess (n : ℕ) :
    Integrable (bernoulliLRProcess n) bernoulliNullMeasure := by
  have hmeas : Measurable (bernoulliLRProcess n) :=
    ((stronglyAdapted_bernoulliLRProcess n).mono (bernoulliFiltration.le n)).measurable
  refine Integrable.of_bound hmeas.aestronglyMeasurable (Real.exp ((n : ℝ) * Real.log 2)) ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_of_pos (bernoulliLRProcess_pos n ω), bernoulliLRProcess_apply,
    Real.exp_le_exp, bernoulliScoreProcess_apply, partialSumProcess_def]
  calc ∑ k ∈ Finset.range n, bernoulliLLRStep k ω
      ≤ ∑ k ∈ Finset.range n, |bernoulliLLRStep k ω| :=
        Finset.sum_le_sum fun k _ ↦ le_abs_self _
    _ = ∑ _k ∈ Finset.range n, Real.log 2 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [bernoulliLLRStep_apply, abs_mul, abs_of_pos (Real.log_pos one_lt_two)]
        cases ω k <;> norm_num
    _ = (n : ℝ) * Real.log 2 := by simp

/-- Under `bernoulliNullMeasure`, the likelihood-ratio process `bernoulliLRProcess` is a test
martingale with respect to `bernoulliFiltration`. -/
theorem isTestMartingale_bernoulliLRProcess :
    IsTestMartingale bernoulliLRProcess bernoulliFiltration bernoulliNullMeasure := by
  obtain ⟨hindep, _, hint_coord⟩ :=
    infinitePi_bernoulli_iid (p := 1 / 3) (q := 2 / 3) (by norm_num) (by norm_num) (by norm_num)
  have hindep_null : iIndepFun bernoulliLLRStep bernoulliNullMeasure := hindep
  have hmart : Martingale bernoulliLRProcess bernoulliFiltration bernoulliNullMeasure := by
    refine martingale_nat stronglyAdapted_bernoulliLRProcess integrable_bernoulliLRProcess
      fun n ↦ ?_
    let Y : (ℕ → Bool) → ℝ := fun ω ↦ Real.exp (bernoulliLLRStep n ω)
    have hY_meas : Measurable Y := Real.measurable_exp.comp (measurable_bernoulliLLRStep n)
    have hY_int : Integrable Y bernoulliNullMeasure := by
      refine Integrable.of_bound hY_meas.aestronglyMeasurable 2 ?_
      filter_upwards with ω
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), bernoulliLLRStep_apply]
      cases ω n
      · simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul, Real.exp_neg,
          Real.exp_log zero_lt_two]
        norm_num
      · simp only [↓reduceIte, one_mul, Real.exp_log zero_lt_two, le_rfl]
    have hprod : bernoulliLRProcess (n + 1) = bernoulliLRProcess n * Y := by
      ext ω
      simp only [Pi.mul_apply, Y, bernoulliLRProcess_apply, bernoulliScoreProcess_apply,
        partialSumProcess_succ, Real.exp_add]
    have hpull : bernoulliNullMeasure[bernoulliLRProcess (n + 1) | bernoulliFiltration n] =ᵐ[
        bernoulliNullMeasure]
        bernoulliLRProcess n * bernoulliNullMeasure[Y | bernoulliFiltration n] := by
      rw [hprod]
      exact condExp_mul_of_stronglyMeasurable_left (stronglyAdapted_bernoulliLRProcess n)
        (hprod ▸ integrable_bernoulliLRProcess (n + 1)) hY_int
    have hX_sm : ∀ k, StronglyMeasurable[bernoulliFiltration (k + 1)] (bernoulliLLRStep k) :=
      fun k ↦ by
        rw [bernoulliFiltration_def]
        exact (measurable_prefixFiltration_succ bernoulliLLRStep measurable_bernoulliLLRStep
          k).stronglyMeasurable
    have hind_filt : ∀ k, Indep (bernoulliFiltration k)
        (MeasurableSpace.comap (bernoulliLLRStep k) inferInstance) bernoulliNullMeasure :=
      fun k ↦ by
        rw [bernoulliFiltration_def]
        exact hindep_null.indep_prefixFiltration measurable_bernoulliLLRStep k
    have hce_Y : bernoulliNullMeasure[Y | bernoulliFiltration n] =ᵐ[bernoulliNullMeasure]
        fun _ ↦ ∫ ω, Y ω ∂bernoulliNullMeasure :=
      condExp_comp_of_indep hX_sm hind_filt Real.exp Real.measurable_exp n
    have hint_Y_eq : ∫ ω, Y ω ∂bernoulliNullMeasure = 1 := by
      let g : Bool → ℝ := fun b ↦ Real.exp ((if b then (1 : ℝ) else -1) * Real.log 2)
      have hYg : ∫ ω, Y ω ∂bernoulliNullMeasure =
          (1 / 3 : ℝ) * g true + (2 / 3 : ℝ) * g false := hint_coord n g
      rw [hYg]
      simp only [g, ↓reduceIte, Bool.false_eq_true, one_mul, neg_mul, Real.exp_neg,
        Real.exp_log zero_lt_two]
      norm_num
    filter_upwards [hpull, hce_Y] with ω hω1 hω2
    simp only [Pi.mul_apply] at hω1
    rw [hω1, hω2, hint_Y_eq, mul_one]
  rw [isTestMartingale_iff]
  refine ⟨hmart, fun n ↦ Eventually.of_forall fun ω ↦ (bernoulliLRProcess_pos n ω).le, ?_⟩
  have h0 : bernoulliLRProcess 0 = fun _ ↦ (1 : ℝ) := by
    ext ω
    simp [partialSumProcess_zero]
  rw [h0, integral_const, probReal_univ, one_smul]

/-- `bernoulliLRProcess` is a composite e-process for `{bernoulliNullMeasure}` with respect to
`bernoulliFiltration`. -/
theorem isCompositeEProcess_bernoulliLRProcess :
    IsCompositeEProcess bernoulliLRProcess bernoulliFiltration {bernoulliNullMeasure} := by
  rw [isCompositeEProcess_iff]
  rintro P rfl
  exact isTestMartingale_bernoulliLRProcess.isEProcess

/-- **Strong law of large numbers for the Bernoulli log-likelihood-ratio score process**: under
`bernoulliAltMeasure`, `bernoulliScoreProcess t ω / t → bernoulliKLRate` almost surely as `t → ∞`.
-/
theorem tendsto_bernoulliScoreProcess_div_ae :
    ∀ᵐ ω ∂bernoulliAltMeasure,
      Tendsto (fun t : ℕ ↦ bernoulliScoreProcess t ω / (t : ℝ)) atTop (𝓝 bernoulliKLRate) := by
  obtain ⟨hindep, hident, hint_coord⟩ :=
    infinitePi_bernoulli_iid (p := 2 / 3) (q := 1 / 3) (by norm_num) (by norm_num) (by norm_num)
  have hint0 : Integrable (bernoulliLLRStep 0) bernoulliAltMeasure := by
    refine Integrable.of_bound (measurable_bernoulliLLRStep 0).aestronglyMeasurable (Real.log 2) ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, bernoulliLLRStep_apply, abs_mul, abs_of_pos (Real.log_pos one_lt_two)]
    cases ω 0 <;> norm_num
  have hslln := strong_law_ae_real bernoulliLLRStep hint0 (fun _ _ hij ↦ hindep.indepFun hij) hident
  have hmean : ∫ ω, bernoulliLLRStep 0 ω ∂bernoulliAltMeasure = bernoulliKLRate := by
    let g : Bool → ℝ := fun b ↦ (if b then (1 : ℝ) else -1) * Real.log 2
    have h0g : ∫ ω, bernoulliLLRStep 0 ω ∂bernoulliAltMeasure =
        (2 / 3 : ℝ) * g true + (1 / 3 : ℝ) * g false := hint_coord 0 g
    rw [h0g, bernoulliKLRate_def]
    simp only [g, ↓reduceIte, Bool.false_eq_true]
    ring
  rw [hmean] at hslln
  refine hslln.mono fun ω hω ↦ hω.congr fun t ↦ ?_
  rw [bernoulliScoreProcess_apply, partialSumProcess_def]

/-- For any level sequence `α` taking values in `(0, 1)` on `{k | 1 ≤ k}`, `bernoulliSPRTFamily α`
is a valid sequential test family for `{bernoulliNullMeasure}`. -/
theorem isSequentialTestFamily_bernoulliSPRTFamily {α : ℕ → ℝ}
    (hα : ∀ k, 1 ≤ k → α k ∈ Set.Ioo (0 : ℝ) 1) :
    IsSequentialTestFamily bernoulliFiltration {bernoulliNullMeasure} α
      (bernoulliSPRTFamily α) := by
  have hlog_eq : (fun t ω ↦ Real.log (bernoulliLRProcess t ω)) = bernoulliScoreProcess := by
    ext t ω
    rw [bernoulliLRProcess_apply, Real.log_exp]
  rw [bernoulliSPRTFamily_def, ← hlog_eq]
  exact isCompositeEProcess_bernoulliLRProcess.scoreFirstPassage_log_isSequentialTestFamily
    stronglyAdapted_bernoulliLRProcess.adapted bernoulliLRProcess_pos hα

/-- Whenever `0 < α k` eventually and `α k → 0`, `bernoulliSPRTFamily α` achieves pathwise
almost-sure stopping-time rate `bernoulliKLRate` at scale `logLevel α` under
`bernoulliAltMeasure`. -/
theorem hasAlmostSureRate_bernoulliSPRTFamily {α : ℕ → ℝ}
    (hα_pos : ∀ᶠ k in atTop, 0 < α k) (hα_zero : Tendsto α atTop (𝓝 0)) :
    HasAlmostSureRate bernoulliAltMeasure (logLevel α) bernoulliKLRate (bernoulliSPRTFamily α) := by
  rw [bernoulliSPRTFamily_def]
  exact scoreFirstPassage_hasAlmostSureRate bernoulliKLRate_pos
    tendsto_bernoulliScoreProcess_div_ae hα_pos hα_zero

/-- Bundled composite validity and pathwise almost-sure rate for `bernoulliSPRTFamily α` along any
level schedule `IsLevelSchedule α`. -/
theorem bernoulliSPRTFamily_sequentialTestFamily_and_rate {α : ℕ → ℝ} (hα : IsLevelSchedule α) :
    IsSequentialTestFamily bernoulliFiltration {bernoulliNullMeasure} α (bernoulliSPRTFamily α) ∧
      HasAlmostSureRate bernoulliAltMeasure (logLevel α) bernoulliKLRate
        (bernoulliSPRTFamily α) :=
  ⟨isSequentialTestFamily_bernoulliSPRTFamily fun _ hk ↦ hα.mem_Ioo hk,
    hasAlmostSureRate_bernoulliSPRTFamily
      ((eventually_ge_atTop 1).mono fun _ hk ↦ hα.pos hk) hα.tendsto_zero⟩

/-- For any positive level sequence `α` on `{k | 1 ≤ k}` that is nonincreasing on `{k | 1 ≤ k}`,
`bernoulliSPRTFamily α` is pathwise nested (`j ≤ k` implies `τ_j ≤ τ_k` everywhere). -/
theorem monotone_bernoulliSPRTFamily_of_antitoneOn {α : ℕ → ℝ}
    (hα_pos : ∀ k, 1 ≤ k → 0 < α k) (hanti : AntitoneOn α (Set.Ici 1)) :
    ∀ j k ω, 1 ≤ j → j ≤ k → bernoulliSPRTFamily α j ω ≤ bernoulliSPRTFamily α k ω :=
  monotone_scoreFirstPassage_of_antitoneOn bernoulliScoreProcess hα_pos hanti

end BernoulliSPRTModel

end Papers.arxiv_2605_12720
