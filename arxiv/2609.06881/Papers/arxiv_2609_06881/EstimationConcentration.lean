module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanne van Kempen, Jaron Sanders, Fiona
   Sloothaak, Maarten G. Wolf, "Learning Adaptive SED for heterogeneous load balancing",
   arXiv:2609.06881 (v1), https://arxiv.org/abs/2609.06881v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_06881.ConcentrationAndExcursion
public import Papers.arxiv_2609_06881.LASEDFiltration

import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2609_06881.SEDBusyReturnMoments
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Empirical Rate Concentration and Misestimation Bounds

Constructs the discrete-epoch multi-episode $\mathrm{LASED}$ trace automaton, establishes its
exact correspondence with `singleEpisodeRun` and `lasedEpisodePair`, proves the exponential
service-time martingale property with respect to `epochFiltration`, and derives the concentration
inequalities for $\hat{\mu}_i^{(k)}$ and $\hat{r}_k$, the
out-of-range domination bound, and the superpolynomial
misestimation bound from `arXiv:2609.06881v1`, verified under standard
Lean axioms.

## Main declarations

`traceQ`, `traceCumDep`, `traceCumBusy`, `expServiceMartingale`,
`martingale_expServiceMartingale`, `lem_rhat_subexp`, `probReal_abs_rHat_sub_ge_half_le`,
`lem_est_out_of_range`, `lem_est_error`.

## Source correspondence

* `\label{lem:rhat_subexp}` (`ProofOutline.tex`, `Appendix.tex`): `expServiceMartingale`,
  `martingale_expServiceMartingale`, `lem_rhat_subexp`.
* `\label{lem:est_out_of_range}` (`ProofOutline.tex`): `lem_est_out_of_range`.
* `\label{lem:est_error}` (`ProofOutline.tex`, `Appendix.tex`): `lem_est_error`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_06881

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Discrete-epoch multi-episode LASED automaton -/

private structure LasedTraceState where
  epIdx : ℕ
  summary : LasedSummary
  epPhase : EpisodePhase
  epQ : ℕ × ℕ
  epDep₁ : ℕ
  epDep₂ : ℕ
  epBusy₁ : ℝ
  epBusy₂ : ℝ
  cumDep₁ : ℕ
  cumDep₂ : ℕ
  cumBusy₁ : ℝ
  cumBusy₂ : ℝ

private instance instMeasurableSpaceLasedTraceState : MeasurableSpace LasedTraceState :=
  MeasurableSpace.comap
    (fun s : LasedTraceState ↦
      ((s.epIdx, s.summary), (s.epPhase, s.epQ),
        (s.epDep₁, s.epDep₂, s.cumDep₁, s.cumDep₂),
        (s.epBusy₁, s.epBusy₂, s.cumBusy₁, s.cumBusy₂)))
    inferInstance

private lemma measurable_into_lasedTraceState_iff {γ : Type*} [MeasurableSpace γ]
    {f : γ → LasedTraceState} :
    Measurable f ↔
      Measurable (fun x ↦ (f x).epIdx) ∧ Measurable (fun x ↦ (f x).summary) ∧
      Measurable (fun x ↦ (f x).epPhase) ∧ Measurable (fun x ↦ (f x).epQ) ∧
      Measurable (fun x ↦ (f x).epDep₁) ∧ Measurable (fun x ↦ (f x).epDep₂) ∧
      Measurable (fun x ↦ (f x).cumDep₁) ∧ Measurable (fun x ↦ (f x).cumDep₂) ∧
      Measurable (fun x ↦ (f x).epBusy₁) ∧ Measurable (fun x ↦ (f x).epBusy₂) ∧
      Measurable (fun x ↦ (f x).cumBusy₁) ∧ Measurable (fun x ↦ (f x).cumBusy₂) := by
  change Measurable[_, MeasurableSpace.comap
    (fun s : LasedTraceState ↦
      ((s.epIdx, s.summary), (s.epPhase, s.epQ),
        (s.epDep₁, s.epDep₂, s.cumDep₁, s.cumDep₂),
        (s.epBusy₁, s.epBusy₂, s.cumBusy₁, s.cumBusy₂)))
    inferInstance] f ↔ _
  rw [measurable_iff_comap_le, MeasurableSpace.comap_comp, ← measurable_iff_comap_le]
  refine ⟨fun hf ↦ ?_, fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ ↦
    (h1.prodMk h2).prodMk ((h3.prodMk h4).prodMk
      ((h5.prodMk (h6.prodMk (h7.prodMk h8))).prodMk
        (h9.prodMk (h10.prodMk (h11.prodMk h12)))))⟩
  have hA := measurable_fst.comp hf
  have hBCD := measurable_snd.comp hf
  have hB := measurable_fst.comp hBCD
  have hCD := measurable_snd.comp hBCD
  have hC := measurable_fst.comp hCD
  have hD := measurable_snd.comp hCD
  have hC2 := measurable_snd.comp hC
  have hC3 := measurable_snd.comp hC2
  have hD2 := measurable_snd.comp hD
  have hD3 := measurable_snd.comp hD2
  exact ⟨measurable_fst.comp hA, measurable_snd.comp hA, measurable_fst.comp hB,
    measurable_snd.comp hB, measurable_fst.comp hC, measurable_fst.comp hC2,
    measurable_fst.comp hC3, measurable_snd.comp hC3, measurable_fst.comp hD,
    measurable_fst.comp hD2, measurable_fst.comp hD3, measurable_snd.comp hD3⟩

private lemma measurable_lasedTraceState_epIdx : Measurable LasedTraceState.epIdx :=
  (measurable_into_lasedTraceState_iff.mp measurable_id).1
private lemma measurable_lasedTraceState_summary : Measurable LasedTraceState.summary :=
  (measurable_into_lasedTraceState_iff.mp measurable_id).2.1
private lemma measurable_lasedTraceState_epPhase : Measurable LasedTraceState.epPhase :=
  (measurable_into_lasedTraceState_iff.mp measurable_id).2.2.1
private lemma measurable_lasedTraceState_epQ : Measurable LasedTraceState.epQ :=
  (measurable_into_lasedTraceState_iff.mp measurable_id).2.2.2.1
private lemma measurable_lasedTraceState_epDep₁ : Measurable LasedTraceState.epDep₁ :=
  (measurable_into_lasedTraceState_iff.mp measurable_id).2.2.2.2.1
private lemma measurable_lasedTraceState_epDep₂ : Measurable LasedTraceState.epDep₂ :=
  (measurable_into_lasedTraceState_iff.mp measurable_id).2.2.2.2.2.1
private lemma measurable_lasedTraceState_cumDep₁ : Measurable LasedTraceState.cumDep₁ :=
  (measurable_into_lasedTraceState_iff.mp measurable_id).2.2.2.2.2.2.1
private lemma measurable_lasedTraceState_cumDep₂ : Measurable LasedTraceState.cumDep₂ :=
  (measurable_into_lasedTraceState_iff.mp measurable_id).2.2.2.2.2.2.2.1
private lemma measurable_lasedTraceState_epBusy₁ : Measurable LasedTraceState.epBusy₁ :=
  (measurable_into_lasedTraceState_iff.mp measurable_id).2.2.2.2.2.2.2.2.1
private lemma measurable_lasedTraceState_epBusy₂ : Measurable LasedTraceState.epBusy₂ :=
  (measurable_into_lasedTraceState_iff.mp measurable_id).2.2.2.2.2.2.2.2.2.1
private lemma measurable_lasedTraceState_cumBusy₁ : Measurable LasedTraceState.cumBusy₁ :=
  (measurable_into_lasedTraceState_iff.mp measurable_id).2.2.2.2.2.2.2.2.2.2.1
private lemma measurable_lasedTraceState_cumBusy₂ : Measurable LasedTraceState.cumBusy₂ :=
  (measurable_into_lasedTraceState_iff.mp measurable_id).2.2.2.2.2.2.2.2.2.2.2

private noncomputable def initLasedTraceState (μMin μMax : ℝ) (α : ℕ → ℕ) : LasedTraceState :=
  let st := initLasedSummary μMin μMax
  { epIdx := 1
    summary := st
    epPhase := initEpisodePhase st (α 1)
    epQ := (0, 0)
    epDep₁ := 0
    epDep₂ := 0
    epBusy₁ := 0
    epBusy₂ := 0
    cumDep₁ := 0
    cumDep₂ := 0
    cumBusy₁ := 0
    cumBusy₂ := 0 }

private noncomputable def lasedTraceStep (μMin μMax : ℝ) (α : ℕ → ℕ) (s : LasedTraceState)
    (Δ : ℝ≥0) (mk : EventMark) : LasedTraceState :=
  let q' := applyMarkWithDecision (phaseDecision s.summary.rBar s.epPhase s.epQ) s.epQ mk
  let d₁ := if 0 < s.epQ.1 ∧ mk = .serviceOne then 1 else 0
  let d₂ := if 0 < s.epQ.2 ∧ mk = .serviceTwo then 1 else 0
  let b₁ := if 0 < s.epQ.1 then (Δ : ℝ) else 0
  let b₂ := if 0 < s.epQ.2 then (Δ : ℝ) else 0
  let dep₁' := s.epDep₁ + d₁
  let dep₂' := s.epDep₂ + d₂
  let busy₁' := s.epBusy₁ + b₁
  let busy₂' := s.epBusy₂ + b₂
  let st' := updateLasedSummary μMin μMax s.summary dep₁' dep₂' busy₁' busy₂'
  let nxt := nextActivePhase s.epPhase q' mk
  { epIdx := if nxt.isNone then s.epIdx + 1 else s.epIdx
    summary := if nxt.isNone then st' else s.summary
    epPhase := if nxt.isNone then initEpisodePhase st' (α (s.epIdx + 1)) else nxt.getD .exploit
    epQ := if nxt.isNone then (0, 0) else q'
    epDep₁ := if nxt.isNone then 0 else dep₁'
    epDep₂ := if nxt.isNone then 0 else dep₂'
    epBusy₁ := if nxt.isNone then 0 else busy₁'
    epBusy₂ := if nxt.isNone then 0 else busy₂'
    cumDep₁ := s.cumDep₁ + d₁
    cumDep₂ := s.cumDep₂ + d₂
    cumBusy₁ := s.cumBusy₁ + b₁
    cumBusy₂ := s.cumBusy₂ + b₂ }

private noncomputable def lasedTrace (μMin μMax : ℝ) (α : ℕ → ℕ) :
    ℕ → SystemSample → LasedTraceState
  | 0, _ => initLasedTraceState μMin μMax α
  | t + 1, ω => lasedTraceStep μMin μMax α (lasedTrace μMin μMax α t ω)
      (epochDelta t ω) (epochMark t ω)

private lemma lasedTrace_zero (μMin μMax : ℝ) (α : ℕ → ℕ) (ω : SystemSample) :
    lasedTrace μMin μMax α 0 ω = initLasedTraceState μMin μMax α := by rfl

private lemma lasedTrace_succ (μMin μMax : ℝ) (α : ℕ → ℕ) (t : ℕ) (ω : SystemSample) :
    lasedTrace μMin μMax α (t + 1) ω =
      lasedTraceStep μMin μMax α (lasedTrace μMin μMax α t ω)
        (epochDelta t ω) (epochMark t ω) := by rfl

private lemma lasedTraceStep_cumDep₁ (μMin μMax : ℝ) (α : ℕ → ℕ) (s : LasedTraceState)
    (Δ : ℝ≥0) (mk : EventMark) :
    (lasedTraceStep μMin μMax α s Δ mk).cumDep₁ =
      s.cumDep₁ + if 0 < s.epQ.1 ∧ mk = .serviceOne then 1 else 0 := by rfl

private lemma lasedTraceStep_cumDep₂ (μMin μMax : ℝ) (α : ℕ → ℕ) (s : LasedTraceState)
    (Δ : ℝ≥0) (mk : EventMark) :
    (lasedTraceStep μMin μMax α s Δ mk).cumDep₂ =
      s.cumDep₂ + if 0 < s.epQ.2 ∧ mk = .serviceTwo then 1 else 0 := by rfl

private lemma lasedTraceStep_cumBusy₁ (μMin μMax : ℝ) (α : ℕ → ℕ) (s : LasedTraceState)
    (Δ : ℝ≥0) (mk : EventMark) :
    (lasedTraceStep μMin μMax α s Δ mk).cumBusy₁ =
      s.cumBusy₁ + if 0 < s.epQ.1 then (Δ : ℝ) else 0 := by rfl

private lemma lasedTraceStep_cumBusy₂ (μMin μMax : ℝ) (α : ℕ → ℕ) (s : LasedTraceState)
    (Δ : ℝ≥0) (mk : EventMark) :
    (lasedTraceStep μMin μMax α s Δ mk).cumBusy₂ =
      s.cumBusy₂ + if 0 < s.epQ.2 then (Δ : ℝ) else 0 := by rfl

/-- Queue length at server `i` at epoch `t` along the multi-episode LASED trace. -/
noncomputable def traceQ (μMin μMax : ℝ) (α : ℕ → ℕ) (i : Server) (t : ℕ)
    (ω : SystemSample) : ℕ :=
  queueCoord i (lasedTrace μMin μMax α t ω).epQ

/-- Cumulative departures observed at server `i` up to epoch `t` along the multi-episode
LASED trace. -/
noncomputable def traceCumDep (μMin μMax : ℝ) (α : ℕ → ℕ) (i : Server) (t : ℕ)
    (ω : SystemSample) : ℕ :=
  match i with
  | .one => (lasedTrace μMin μMax α t ω).cumDep₁
  | .two => (lasedTrace μMin μMax α t ω).cumDep₂

/-- Cumulative busy time accumulated at server `i` up to epoch `t` along the multi-episode
LASED trace. -/
noncomputable def traceCumBusy (μMin μMax : ℝ) (α : ℕ → ℕ) (i : Server) (t : ℕ)
    (ω : SystemSample) : ℝ :=
  match i with
  | .one => (lasedTrace μMin μMax α t ω).cumBusy₁
  | .two => (lasedTrace μMin μMax α t ω).cumBusy₂

@[simp, grind =]
lemma traceCumDep_zero (μMin μMax : ℝ) (α : ℕ → ℕ) (i : Server) (ω : SystemSample) :
    traceCumDep μMin μMax α i 0 ω = 0 := by
  cases i <;> rfl

@[simp, grind =]
lemma traceCumBusy_zero (μMin μMax : ℝ) (α : ℕ → ℕ) (i : Server) (ω : SystemSample) :
    traceCumBusy μMin μMax α i 0 ω = 0 := by
  cases i <;> rfl

lemma traceCumDep_succ (μMin μMax : ℝ) (α : ℕ → ℕ) (i : Server) (t : ℕ)
    (ω : SystemSample) :
    traceCumDep μMin μMax α i (t + 1) ω =
      traceCumDep μMin μMax α i t ω +
        if 0 < traceQ μMin μMax α i t ω ∧ epochMark t ω = serviceMark i then 1 else 0 := by
  cases i
  · simp [traceCumDep, traceQ, lasedTrace_succ, lasedTraceStep_cumDep₁]
  · simp [traceCumDep, traceQ, lasedTrace_succ, lasedTraceStep_cumDep₂]

lemma traceCumBusy_succ (μMin μMax : ℝ) (α : ℕ → ℕ) (i : Server) (t : ℕ)
    (ω : SystemSample) :
    traceCumBusy μMin μMax α i (t + 1) ω =
      traceCumBusy μMin μMax α i t ω +
        if 0 < traceQ μMin μMax α i t ω then (epochDelta t ω : ℝ) else 0 := by
  cases i
  · simp [traceCumBusy, traceQ, lasedTrace_succ, lasedTraceStep_cumBusy₁]
  · simp [traceCumBusy, traceQ, lasedTrace_succ, lasedTraceStep_cumBusy₂]

private lemma measurable_of_countable_fst' {D X Y : Type*} [Countable D] [MeasurableSpace D]
    [MeasurableSingletonClass D] [MeasurableSpace X] [MeasurableSpace Y] {f : D × X → Y}
    (hf : ∀ d : D, Measurable fun x ↦ f (d, x)) : Measurable f := fun S hS ↦ by
  rw [show f ⁻¹' S = ⋃ d : D, ({d} : Set D) ×ˢ ((fun x ↦ f (d, x)) ⁻¹' S) by
    ext ⟨d, x⟩; simp]
  exact MeasurableSet.iUnion fun d ↦ (measurableSet_singleton d).prod (hf d hS)

private lemma measurable_lasedTraceStep (μMin μMax : ℝ) (α : ℕ → ℕ) :
    Measurable fun p : LasedTraceState × ℝ≥0 × EventMark ↦
      lasedTraceStep μMin μMax α p.1 p.2.1 p.2.2 := by
  let P0 := LasedTraceState × ℝ≥0 × EventMark
  have hm_s : Measurable (fun p : P0 ↦ p.1) := measurable_fst
  have hm_Δ : Measurable (fun p : P0 ↦ (p.2.1 : ℝ)) :=
    (measurable_fst.comp measurable_snd).coe_nnreal_real
  have hm_mk : Measurable (fun p : P0 ↦ p.2.2) := measurable_snd.comp measurable_snd
  have hm_epIdx : Measurable fun p : P0 ↦ p.1.epIdx :=
    measurable_lasedTraceState_epIdx.comp hm_s
  have hm_sum : Measurable fun p : P0 ↦ p.1.summary :=
    measurable_lasedTraceState_summary.comp hm_s
  have hm_ph : Measurable fun p : P0 ↦ p.1.epPhase :=
    measurable_lasedTraceState_epPhase.comp hm_s
  have hm_q : Measurable fun p : P0 ↦ p.1.epQ :=
    measurable_lasedTraceState_epQ.comp hm_s
  have hm_dep1 : Measurable fun p : P0 ↦ p.1.epDep₁ :=
    measurable_lasedTraceState_epDep₁.comp hm_s
  have hm_dep2 : Measurable fun p : P0 ↦ p.1.epDep₂ :=
    measurable_lasedTraceState_epDep₂.comp hm_s
  have hm_cumDep1 : Measurable fun p : P0 ↦ p.1.cumDep₁ :=
    measurable_lasedTraceState_cumDep₁.comp hm_s
  have hm_cumDep2 : Measurable fun p : P0 ↦ p.1.cumDep₂ :=
    measurable_lasedTraceState_cumDep₂.comp hm_s
  have hm_epBusy1 : Measurable fun p : P0 ↦ p.1.epBusy₁ :=
    measurable_lasedTraceState_epBusy₁.comp hm_s
  have hm_epBusy2 : Measurable fun p : P0 ↦ p.1.epBusy₂ :=
    measurable_lasedTraceState_epBusy₂.comp hm_s
  have hm_cumBusy1 : Measurable fun p : P0 ↦ p.1.cumBusy₁ :=
    measurable_lasedTraceState_cumBusy₁.comp hm_s
  have hm_cumBusy2 : Measurable fun p : P0 ↦ p.1.cumBusy₂ :=
    measurable_lasedTraceState_cumBusy₂.comp hm_s
  have hm_rBar : Measurable (fun p : P0 ↦ p.1.summary.rBar) :=
    measurable_lasedSummary_rBar.comp hm_sum
  have hm_dec : Measurable (fun p : P0 ↦
      phaseDecision p.1.summary.rBar p.1.epPhase p.1.epQ) := by
    have haux : Measurable fun x : (EpisodePhase × (ℕ × ℕ)) × ℝ ↦
        phaseDecision x.2 x.1.1 x.1.2 := by
      refine measurable_of_countable_fst' fun ⟨ph, q⟩ ↦ ?_
      cases ph
      · exact measurable_const
      · exact measurable_const
      · simp only [phaseDecision_waitFirstArrival, sedDecision_def]
        exact Measurable.ite measurableSet_Iic measurable_const measurable_const
      · simp only [phaseDecision_exploit, sedDecision_def]
        exact Measurable.ite measurableSet_Iic measurable_const measurable_const
    exact haux.comp ((hm_ph.prodMk hm_q).prodMk hm_rBar)
  have hm_q' : Measurable (fun p : P0 ↦
      applyMarkWithDecision (phaseDecision p.1.summary.rBar p.1.epPhase p.1.epQ)
        p.1.epQ p.2.2) :=
    (measurable_of_countable fun x : (Server × (ℕ × ℕ)) × EventMark ↦
      applyMarkWithDecision x.1.1 x.1.2 x.2).comp ((hm_dec.prodMk hm_q).prodMk hm_mk)
  have hm_end : MeasurableSet {p : P0 |
      (nextActivePhase p.1.epPhase
        (applyMarkWithDecision (phaseDecision p.1.summary.rBar p.1.epPhase p.1.epQ)
          p.1.epQ p.2.2) p.2.2).isNone = true} :=
    ((measurable_of_countable fun x : (EpisodePhase × (ℕ × ℕ)) × EventMark ↦
        (nextActivePhase x.1.1 x.1.2 x.2).isNone).comp
      ((hm_ph.prodMk hm_q').prodMk hm_mk)) (measurableSet_singleton true)
  have hm_d1 : Measurable (fun p : P0 ↦
      if 0 < p.1.epQ.1 ∧ p.2.2 = .serviceOne then 1 else 0) :=
    Measurable.ite
      (((measurable_fst.comp hm_q) (MeasurableSet.of_discrete (s := {n : ℕ | 0 < n}))).inter
        (hm_mk (measurableSet_singleton EventMark.serviceOne)))
      measurable_const measurable_const
  have hm_d2 : Measurable (fun p : P0 ↦
      if 0 < p.1.epQ.2 ∧ p.2.2 = .serviceTwo then 1 else 0) :=
    Measurable.ite
      (((measurable_snd.comp hm_q) (MeasurableSet.of_discrete (s := {n : ℕ | 0 < n}))).inter
        (hm_mk (measurableSet_singleton EventMark.serviceTwo)))
      measurable_const measurable_const
  have hm_b1 : Measurable (fun p : P0 ↦ if 0 < p.1.epQ.1 then (p.2.1 : ℝ) else 0) :=
    Measurable.ite
      ((measurable_fst.comp hm_q) (MeasurableSet.of_discrete (s := {n : ℕ | 0 < n})))
      hm_Δ measurable_const
  have hm_b2 : Measurable (fun p : P0 ↦ if 0 < p.1.epQ.2 then (p.2.1 : ℝ) else 0) :=
    Measurable.ite
      ((measurable_snd.comp hm_q) (MeasurableSet.of_discrete (s := {n : ℕ | 0 < n})))
      hm_Δ measurable_const
  have hm_dep1' := hm_dep1.add hm_d1
  have hm_dep2' := hm_dep2.add hm_d2
  have hm_busy1' := hm_epBusy1.add hm_b1
  have hm_busy2' := hm_epBusy2.add hm_b2
  have hm_cumDep1' := hm_cumDep1.add hm_d1
  have hm_cumDep2' := hm_cumDep2.add hm_d2
  have hm_cumBusy1' := hm_cumBusy1.add hm_b1
  have hm_cumBusy2' := hm_cumBusy2.add hm_b2
  let st'Fn : P0 → LasedSummary := fun p ↦
    updateLasedSummary μMin μMax p.1.summary
      (p.1.epDep₁ + if 0 < p.1.epQ.1 ∧ p.2.2 = .serviceOne then 1 else 0)
      (p.1.epDep₂ + if 0 < p.1.epQ.2 ∧ p.2.2 = .serviceTwo then 1 else 0)
      (p.1.epBusy₁ + if 0 < p.1.epQ.1 then (p.2.1 : ℝ) else 0)
      (p.1.epBusy₂ + if 0 < p.1.epQ.2 then (p.2.1 : ℝ) else 0)
  have hm_st' : Measurable st'Fn := by
    rw [measurable_into_lasedSummary_iff]
    have hn1 : Measurable fun p : P0 ↦ (st'Fn p).N₁ :=
      (measurable_lasedSummary_N₁.comp hm_sum).add hm_dep1'
    have hn2 : Measurable fun p : P0 ↦ (st'Fn p).N₂ :=
      (measurable_lasedSummary_N₂.comp hm_sum).add hm_dep2'
    have hs1 : Measurable fun p : P0 ↦ (st'Fn p).S₁ :=
      (measurable_lasedSummary_S₁.comp hm_sum).add hm_busy1'
    have hs2 : Measurable fun p : P0 ↦ (st'Fn p).S₂ :=
      (measurable_lasedSummary_S₂.comp hm_sum).add hm_busy2'
    have hmu1 : Measurable fun p : P0 ↦ (st'Fn p).μHat₁ :=
      ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp hn1).div hs1
    have hmu2 : Measurable fun p : P0 ↦ (st'Fn p).μHat₂ :=
      ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp hn2).div hs2
    have hrhat : Measurable fun p : P0 ↦ (st'Fn p).rHat := hmu2.div hmu1
    have hrbar : Measurable fun p : P0 ↦ (st'Fn p).rBar :=
      measurable_const.min (measurable_const.max hrhat)
    exact ⟨hn1, hn2, hs1, hs2, hmu1, hmu2, hrhat, hrbar⟩
  have hm_init : Measurable (fun p : P0 ↦ initEpisodePhase (st'Fn p) (α (p.1.epIdx + 1))) := by
    let g : (ℕ × ℕ) × ℕ → EpisodePhase := fun x ↦
      if min x.1.1 x.1.2 < α (x.2 + 1) then
        .forcedOne (max (α (x.2 + 1) - x.1.1) 1) (max (α (x.2 + 1) - x.1.2) 1)
      else .waitFirstArrival
    have hN1 : Measurable fun p : P0 ↦ (st'Fn p).N₁ := measurable_lasedSummary_N₁.comp hm_st'
    have hN2 : Measurable fun p : P0 ↦ (st'Fn p).N₂ := measurable_lasedSummary_N₂.comp hm_st'
    exact (measurable_of_countable g).comp ((hN1.prodMk hN2).prodMk hm_epIdx)
  have hm_getD : Measurable (fun p : P0 ↦
      (nextActivePhase p.1.epPhase
        (applyMarkWithDecision (phaseDecision p.1.summary.rBar p.1.epPhase p.1.epQ)
          p.1.epQ p.2.2) p.2.2).getD .exploit) :=
    (measurable_of_countable fun x : (EpisodePhase × (ℕ × ℕ)) × EventMark ↦
      (nextActivePhase x.1.1 x.1.2 x.2).getD .exploit).comp ((hm_ph.prodMk hm_q').prodMk hm_mk)
  rw [measurable_into_lasedTraceState_iff]
  exact ⟨Measurable.ite hm_end (hm_epIdx.add measurable_const) hm_epIdx,
    Measurable.ite hm_end hm_st' hm_sum, Measurable.ite hm_end hm_init hm_getD,
    Measurable.ite hm_end measurable_const hm_q', Measurable.ite hm_end measurable_const hm_dep1',
    Measurable.ite hm_end measurable_const hm_dep2', hm_cumDep1', hm_cumDep2',
    Measurable.ite hm_end measurable_const hm_busy1',
    Measurable.ite hm_end measurable_const hm_busy2', hm_cumBusy1', hm_cumBusy2'⟩

private lemma measurable_lasedTrace (μMin μMax : ℝ) (α : ℕ → ℕ) (t : ℕ) :
    Measurable[epochFiltration t] (lasedTrace μMin μMax α t) := by
  induction t with
  | zero =>
    rw [show lasedTrace μMin μMax α 0 = fun _ ↦ initLasedTraceState μMin μMax α from
      funext (lasedTrace_zero μMin μMax α)]
    exact measurable_const
  | succ t ih =>
    rw [show lasedTrace μMin μMax α (t + 1) = fun ω ↦
        lasedTraceStep μMin μMax α (lasedTrace μMin μMax α t ω) (epochDelta t ω) (epochMark t ω)
      from funext (lasedTrace_succ μMin μMax α t)]
    exact (measurable_lasedTraceStep μMin μMax α).comp
      ((ih.mono (epochFiltration.mono (Nat.le_succ t)) le_rfl).prodMk
        ((measurable_epochDelta_epochFiltration t).prodMk (measurable_epochMark_epochFiltration t)))

private lemma measurable_traceQ (μMin μMax : ℝ) (α : ℕ → ℕ) (i : Server) (t : ℕ) :
    Measurable[epochFiltration t] (traceQ μMin μMax α i t) := by
  rw [show traceQ μMin μMax α i t =
      (fun q : ℕ × ℕ ↦ queueCoord i q) ∘ fun ω ↦ (lasedTrace μMin μMax α t ω).epQ from rfl]
  exact (measurable_of_countable _).comp
    (measurable_lasedTraceState_epQ.comp (measurable_lasedTrace μMin μMax α t))

private lemma measurable_traceCumDep (μMin μMax : ℝ) (α : ℕ → ℕ) (i : Server) (t : ℕ) :
    Measurable[epochFiltration t] (traceCumDep μMin μMax α i t) := by
  cases i
  · exact measurable_lasedTraceState_cumDep₁.comp (measurable_lasedTrace μMin μMax α t)
  · exact measurable_lasedTraceState_cumDep₂.comp (measurable_lasedTrace μMin μMax α t)

private lemma measurable_traceCumBusy (μMin μMax : ℝ) (α : ℕ → ℕ) (i : Server) (t : ℕ) :
    Measurable[epochFiltration t] (traceCumBusy μMin μMax α i t) := by
  cases i
  · exact measurable_lasedTraceState_cumBusy₁.comp (measurable_lasedTrace μMin μMax α t)
  · exact measurable_lasedTraceState_cumBusy₂.comp (measurable_lasedTrace μMin μMax α t)

private lemma traceCumBusy_nonneg_and_pos_of_pos (μMin μMax : ℝ) (α : ℕ → ℕ) (i : Server)
    {ω : SystemSample} (hpos : ∀ j, 0 < epochDelta j ω) (t : ℕ) :
    0 ≤ traceCumBusy μMin μMax α i t ω ∧
      (1 ≤ traceCumDep μMin μMax α i t ω → 0 < traceCumBusy μMin μMax α i t ω) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rcases ih with ⟨hnn, hdep⟩
    rw [traceCumDep_succ, traceCumBusy_succ]
    by_cases hq : 0 < traceQ μMin μMax α i t ω
    · have hΔ : (0 : ℝ) < (epochDelta t ω : ℝ) := NNReal.coe_pos.mpr (hpos t)
      simp only [hq, true_and, ↓reduceIte]
      have hgt : 0 < traceCumBusy μMin μMax α i t ω + (epochDelta t ω : ℝ) := by linarith
      exact ⟨hgt.le, fun _ ↦ hgt⟩
    · simp only [hq, false_and, ↓reduceIte, add_zero]
      exact ⟨hnn, hdep⟩

private lemma add_ite_zero' {α : Type*} [AddZeroClass α] (a b : α) (P : Prop) [Decidable P] :
    a + (if P then b else 0) = if P then a + b else a := by
  split_ifs <;> simp

private lemma add_ite' {α : Type*} [Add α] (a b c : α) (P : Prop) [Decidable P] :
    a + (if P then b else c) = if P then a + b else a + c := by
  split_ifs <;> rfl

private lemma lasedTrace_during_episode {μMin μMax : ℝ} {α : ℕ → ℕ} {k : ℕ}
    {ω : SystemSample} (n_k : ℕ)
    (hstart : lasedTrace μMin μMax α n_k ω =
      { epIdx := k
        summary := lasedSummaryAt μMin μMax α k ω
        epPhase := initEpisodePhase (lasedSummaryAt μMin μMax α k ω) (α k)
        epQ := (0, 0)
        epDep₁ := 0
        epDep₂ := 0
        epBusy₁ := 0
        epBusy₂ := 0
        cumDep₁ := (lasedSummaryAt μMin μMax α k ω).N₁
        cumDep₂ := (lasedSummaryAt μMin μMax α k ω).N₂
        cumBusy₁ := (lasedSummaryAt μMin μMax α k ω).S₁
        cumBusy₂ := (lasedSummaryAt μMin μMax α k ω).S₂ })
    {d_k : ℕ}
    (hd_k : singleEpisodeEndEpoch (lasedSummaryAt μMin μMax α k ω) (α k) (shiftSample n_k ω) =
      (d_k : WithTop ℕ)) :
    ∀ u < d_k,
      ∃ ph : EpisodePhase,
        (singleEpisodeRun (lasedSummaryAt μMin μMax α k ω) (α k) u
          (shiftSample n_k ω)).phase = .active ph ∧
        lasedTrace μMin μMax α (n_k + u) ω =
          { epIdx := k
            summary := lasedSummaryAt μMin μMax α k ω
            epPhase := ph
            epQ := (singleEpisodeRun (lasedSummaryAt μMin μMax α k ω) (α k) u
              (shiftSample n_k ω)).q
            epDep₁ := ((singleEpisodeRun (lasedSummaryAt μMin μMax α k ω) (α k) u
              (shiftSample n_k ω)).acc .one).Z
            epDep₂ := ((singleEpisodeRun (lasedSummaryAt μMin μMax α k ω) (α k) u
              (shiftSample n_k ω)).acc .two).Z
            epBusy₁ := ((singleEpisodeRun (lasedSummaryAt μMin μMax α k ω) (α k) u
              (shiftSample n_k ω)).acc .one).busy
            epBusy₂ := ((singleEpisodeRun (lasedSummaryAt μMin μMax α k ω) (α k) u
              (shiftSample n_k ω)).acc .two).busy
            cumDep₁ := (lasedSummaryAt μMin μMax α k ω).N₁ +
              ((singleEpisodeRun (lasedSummaryAt μMin μMax α k ω) (α k) u
                (shiftSample n_k ω)).acc .one).Z
            cumDep₂ := (lasedSummaryAt μMin μMax α k ω).N₂ +
              ((singleEpisodeRun (lasedSummaryAt μMin μMax α k ω) (α k) u
                (shiftSample n_k ω)).acc .two).Z
            cumBusy₁ := (lasedSummaryAt μMin μMax α k ω).S₁ +
              ((singleEpisodeRun (lasedSummaryAt μMin μMax α k ω) (α k) u
                (shiftSample n_k ω)).acc .one).busy
            cumBusy₂ := (lasedSummaryAt μMin μMax α k ω).S₂ +
              ((singleEpisodeRun (lasedSummaryAt μMin μMax α k ω) (α k) u
                (shiftSample n_k ω)).acc .two).busy } := by
  let st := lasedSummaryAt μMin μMax α k ω
  let ω' := shiftSample n_k ω
  have hnot_done : ∀ u < d_k, (singleEpisodeRun st (α k) u ω').phase ≠ .done := by
    intro u hu hd
    have hle := hittingAfter_le_of_mem (u := fun m ω ↦ (singleEpisodeRun st (α k) m ω).phase)
      (s := {SingleEpPhase.done}) (Nat.zero_le u) (Set.mem_singleton_iff.mpr hd)
    rw [← singleEpisodeEndEpoch_def, hd_k] at hle
    have : d_k ≤ u := WithTop.coe_le_coe.mp hle
    omega
  intro u hu
  induction u with
  | zero =>
    refine ⟨initEpisodePhase st (α k), by rw [singleEpisodeRun_zero, initSingleEpState_phase], ?_⟩
    simpa only [st, ω', singleEpisodeRun_zero, initSingleEpState_q, initSingleEpState_acc,
      initServerEpAcc_Z, initServerEpAcc_busy, Nat.add_zero, add_zero] using hstart
  | succ u ih =>
    rcases ih (Nat.lt_of_succ_lt hu) with ⟨ph, hph, htr⟩
    have hnd : (singleEpisodeRun st (α k) (u + 1) ω').phase ≠ .done := hnot_done (u + 1) hu
    rw [singleEpisodeRun_succ, singleEpisodeStep_phase_of_active hph] at hnd
    cases hnext : nextActivePhase ph
        (applyMarkWithDecision (phaseDecision st.rBar ph (singleEpisodeRun st (α k) u ω').q)
          (singleEpisodeRun st (α k) u ω').q (epochMark u ω'))
        (epochMark u ω') with
    | none =>
      rw [hnext] at hnd
      exact absurd rfl hnd
    | some ph' =>
      refine ⟨ph', ?_, ?_⟩
      · rw [singleEpisodeRun_succ, singleEpisodeStep_phase_of_active hph, hnext]
      · rw [Nat.add_succ, lasedTrace_succ, htr]
        dsimp only [lasedTraceStep]
        rw [epochMark_shiftSample] at hnext
        rw [hnext]
        simp only [singleEpisodeRun_succ, singleEpisodeStep_q_of_active hph,
          singleEpisodeStep_acc_of_active hph, stepServerEpAcc_Z, stepServerEpAcc_busy]
        simp only [decide_eq_true_eq]
        simp only [queueCoord_one, queueCoord_two, serviceMark_one, serviceMark_two,
          Option.isNone_some, Option.getD_some, Bool.false_eq_true, ↓reduceIte,
          epochDelta_shiftSample, epochMark_shiftSample, add_ite', add_zero, add_assoc]

private lemma lasedTrace_at_episodeStartEpoch (μMin μMax : ℝ) (α : ℕ → ℕ) :
    ∀ k ≥ 1, ∀ ω : SystemSample, episodeStartEpoch μMin μMax α k ω ≠ ⊤ →
      lasedTrace μMin μMax α ((episodeStartEpoch μMin μMax α k ω).untopD 0) ω =
        { epIdx := k
          summary := lasedSummaryAt μMin μMax α k ω
          epPhase := initEpisodePhase (lasedSummaryAt μMin μMax α k ω) (α k)
          epQ := (0, 0)
          epDep₁ := 0
          epDep₂ := 0
          epBusy₁ := 0
          epBusy₂ := 0
          cumDep₁ := (lasedSummaryAt μMin μMax α k ω).N₁
          cumDep₂ := (lasedSummaryAt μMin μMax α k ω).N₂
          cumBusy₁ := (lasedSummaryAt μMin μMax α k ω).S₁
          cumBusy₂ := (lasedSummaryAt μMin μMax α k ω).S₂ } := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    intro ω hfin_succ
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · simp [lasedTrace_zero, initLasedTraceState]
    · rcases (episodeStartEpoch_add_one_ne_top_iff hk1).mp hfin_succ with ⟨hfin_k, hend_fin⟩
      obtain ⟨n_k, hn_k⟩ := WithTop.ne_top_iff_exists.mp hfin_k
      have hun_k : (episodeStartEpoch μMin μMax α k ω).untopD 0 = n_k := by
        rw [← hn_k, WithTop.untopD_coe]
      rw [hun_k] at hend_fin
      obtain ⟨d_k, hd_k⟩ := WithTop.ne_top_iff_exists.mp hend_fin
      have hd_pos : 1 ≤ d_k := by
        have hp := singleEpisodeEndEpoch_pos (lasedSummaryAt μMin μMax α k ω) (α k)
          (shiftSample n_k ω)
        rw [← hd_k] at hp
        exact WithTop.coe_le_coe.mp hp
      have hstart := ih hk1 ω hfin_k
      rw [hun_k] at hstart
      obtain ⟨v, hv⟩ : ∃ v : ℕ, d_k = v + 1 := ⟨d_k - 1, (Nat.sub_add_cancel hd_pos).symm⟩
      have hv_lt : v < d_k := by omega
      rcases lasedTrace_during_episode n_k hstart hd_k.symm v hv_lt with
        ⟨ph, hph, htr_v⟩
      set st := lasedSummaryAt μMin μMax α k ω
      set ω' := shiftSample n_k ω
      have hdone_d : (singleEpisodeRun st (α k) d_k ω').phase = .done := by
        have hd := singleEpisodeRun_phase_at_endEpoch hend_fin
        rwa [← hd_k, WithTop.untopD_coe] at hd
      rw [hv, singleEpisodeRun_succ, singleEpisodeStep_phase_of_active hph] at hdone_d
      have hnext_none : nextActivePhase ph
          (applyMarkWithDecision (phaseDecision st.rBar ph (singleEpisodeRun st (α k) v ω').q)
            (singleEpisodeRun st (α k) v ω').q (epochMark v ω'))
          (epochMark v ω') = none := by
        cases hc : nextActivePhase ph
            (applyMarkWithDecision (phaseDecision st.rBar ph (singleEpisodeRun st (α k) v ω').q)
              (singleEpisodeRun st (α k) v ω').q (epochMark v ω'))
            (epochMark v ω') with
        | none => rfl
        | some _ => rw [hc] at hdone_d; simp at hdone_d
      have hn_succ : (episodeStartEpoch μMin μMax α (k + 1) ω).untopD 0 = n_k + d_k := by
        have hs := episodeStartEpoch_succ_of_pos μMin μMax α hk1 ω
        rw [← hn_k] at hs; dsimp only at hs
        rw [← hd_k] at hs; dsimp only at hs
        rw [hs]; rfl
      have hdep_eq : ∀ i,
          ((singleEpisodeRun st (α k) (v + 1) ω').acc i).Z =
            lasedEpDepartures μMin μMax α k i ω := fun i ↦ by
        rw [lasedEpDepartures_def, ite_eq_right_iff.mpr fun h ↦ absurd h hfin_succ,
          episodeDepartures_def, hun_k, ← hd_k, WithTop.untopD_coe, ← hv]
      have hbusy_eq : ∀ i,
          ((singleEpisodeRun st (α k) (v + 1) ω').acc i).busy =
            lasedEpBusyTime μMin μMax α k i ω := fun i ↦ by
        rw [lasedEpBusyTime_def, ite_eq_right_iff.mpr fun h ↦ absurd h hfin_succ,
          episodeBusyTime_def, hun_k, ← hd_k, WithTop.untopD_coe, ← hv]
      have hst_succ := lasedSummaryAt_succ_of_ne_top hk1 hfin_succ
      rw [hn_succ, hv, ← Nat.add_assoc, lasedTrace_succ, htr_v]
      dsimp only [lasedTraceStep]
      rw [epochMark_shiftSample] at hnext_none
      rw [hnext_none]
      have hd1_step : ((singleEpisodeRun st (α k) v ω').acc .one).Z +
          (if 0 < (singleEpisodeRun st (α k) v ω').q.1 ∧
            epochMark (n_k + v) ω = .serviceOne then 1 else 0) =
          lasedEpDepartures μMin μMax α k .one ω := by
        rw [← hdep_eq .one, singleEpisodeRun_succ, singleEpisodeStep_acc_of_active hph,
          stepServerEpAcc_Z]
        dsimp only [ω']
        simp only [decide_eq_true_eq]
        simp only [queueCoord_one, serviceMark_one, epochMark_shiftSample, add_ite_zero']
      have hd2_step : ((singleEpisodeRun st (α k) v ω').acc .two).Z +
          (if 0 < (singleEpisodeRun st (α k) v ω').q.2 ∧
            epochMark (n_k + v) ω = .serviceTwo then 1 else 0) =
          lasedEpDepartures μMin μMax α k .two ω := by
        rw [← hdep_eq .two, singleEpisodeRun_succ, singleEpisodeStep_acc_of_active hph,
          stepServerEpAcc_Z]
        dsimp only [ω']
        simp only [decide_eq_true_eq]
        simp only [queueCoord_two, serviceMark_two, epochMark_shiftSample, add_ite_zero']
      have hb1_step : ((singleEpisodeRun st (α k) v ω').acc .one).busy +
          (if 0 < (singleEpisodeRun st (α k) v ω').q.1 then
            (epochDelta (n_k + v) ω : ℝ) else 0) =
          lasedEpBusyTime μMin μMax α k .one ω := by
        rw [← hbusy_eq .one, singleEpisodeRun_succ, singleEpisodeStep_acc_of_active hph,
          stepServerEpAcc_busy]
        dsimp only [ω']
        simp only [queueCoord_one, epochDelta_shiftSample, add_ite_zero']
      have hb2_step : ((singleEpisodeRun st (α k) v ω').acc .two).busy +
          (if 0 < (singleEpisodeRun st (α k) v ω').q.2 then
            (epochDelta (n_k + v) ω : ℝ) else 0) =
          lasedEpBusyTime μMin μMax α k .two ω := by
        rw [← hbusy_eq .two, singleEpisodeRun_succ, singleEpisodeStep_acc_of_active hph,
          stepServerEpAcc_busy]
        dsimp only [ω']
        simp only [queueCoord_two, epochDelta_shiftSample, add_ite_zero']
      have hupd : updateLasedSummary μMin μMax st
          (lasedEpDepartures μMin μMax α k .one ω)
          (lasedEpDepartures μMin μMax α k .two ω)
          (lasedEpBusyTime μMin μMax α k .one ω)
          (lasedEpBusyTime μMin μMax α k .two ω) =
          lasedSummaryAt μMin μMax α (k + 1) ω := hst_succ.symm
      have hcumDep1 : st.N₁ + ((singleEpisodeRun st (α k) v ω').acc .one).Z +
          (if 0 < (singleEpisodeRun st (α k) v ω').q.1 ∧
            epochMark (n_k + v) ω = .serviceOne then 1 else 0) =
          (lasedSummaryAt μMin μMax α (k + 1) ω).N₁ := by
        rw [Nat.add_assoc, hd1_step, hst_succ, updateLasedSummary_N₁]
      have hcumDep2 : st.N₂ + ((singleEpisodeRun st (α k) v ω').acc .two).Z +
          (if 0 < (singleEpisodeRun st (α k) v ω').q.2 ∧
            epochMark (n_k + v) ω = .serviceTwo then 1 else 0) =
          (lasedSummaryAt μMin μMax α (k + 1) ω).N₂ := by
        rw [Nat.add_assoc, hd2_step, hst_succ, updateLasedSummary_N₂]
      have hcumBusy1 : st.S₁ + ((singleEpisodeRun st (α k) v ω').acc .one).busy +
          (if 0 < (singleEpisodeRun st (α k) v ω').q.1 then
            (epochDelta (n_k + v) ω : ℝ) else 0) =
          (lasedSummaryAt μMin μMax α (k + 1) ω).S₁ := by
        rw [add_assoc, hb1_step, hst_succ, updateLasedSummary_S₁]
      have hcumBusy2 : st.S₂ + ((singleEpisodeRun st (α k) v ω').acc .two).busy +
          (if 0 < (singleEpisodeRun st (α k) v ω').q.2 then
            (epochDelta (n_k + v) ω : ℝ) else 0) =
          (lasedSummaryAt μMin μMax α (k + 1) ω).S₂ := by
        rw [add_assoc, hb2_step, hst_succ, updateLasedSummary_S₂]
      simp only [Option.isNone_none, ↓reduceIte]
      rw [hd1_step, hd2_step, hb1_step, hb2_step, hupd, hcumDep1, hcumDep2, hcumBusy1, hcumBusy2]

private lemma lasedCum_eq_traceCum {μMin μMax : ℝ} {α : ℕ → ℕ} {k : ℕ} (hk : 1 ≤ k)
    (i : Server) {ω : SystemSample} (hfin : episodeStartEpoch μMin μMax α k ω ≠ ⊤) :
    lasedCumDepartures μMin μMax α k i ω =
      traceCumDep μMin μMax α i ((episodeStartEpoch μMin μMax α k ω).untopD 0) ω ∧
    lasedCumService μMin μMax α k i ω =
      traceCumBusy μMin μMax α i ((episodeStartEpoch μMin μMax α k ω).untopD 0) ω := by
  have htr := lasedTrace_at_episodeStartEpoch μMin μMax α k hk ω hfin
  cases i
  · simp [lasedCumDepartures_one, lasedCumService_one, traceCumDep, traceCumBusy, htr]
  · simp [lasedCumDepartures_two, lasedCumService_two, traceCumDep, traceCumBusy, htr]

/-! ### 2. Exponential service-time martingale -/

/-- Exponential service-completion martingale
$V_t^{(i)}(s) = (1 + s)^{N_i(t)} \exp(-s \mu_i B_i(t))$ with respect to `epochFiltration`. -/
noncomputable def expServiceMartingale (μMin μMax : ℝ) (α : ℕ → ℕ) (μᵢ : ℝ) (i : Server)
    (s : ℝ) (t : ℕ) (ω : SystemSample) : ℝ :=
  (1 + s) ^ traceCumDep μMin μMax α i t ω *
    Real.exp (-s * μᵢ * traceCumBusy μMin μMax α i t ω)

lemma expServiceMartingale_def (μMin μMax : ℝ) (α : ℕ → ℕ) (μᵢ : ℝ) (i : Server) (s : ℝ)
    (t : ℕ) (ω : SystemSample) :
    expServiceMartingale μMin μMax α μᵢ i s t ω =
      (1 + s) ^ traceCumDep μMin μMax α i t ω *
        Real.exp (-s * μᵢ * traceCumBusy μMin μMax α i t ω) := by rfl

@[simp, grind =]
lemma expServiceMartingale_apply (μMin μMax : ℝ) (α : ℕ → ℕ) (μᵢ : ℝ) (i : Server) (s : ℝ)
    (t : ℕ) (ω : SystemSample) :
    expServiceMartingale μMin μMax α μᵢ i s t ω =
      (1 + s) ^ traceCumDep μMin μMax α i t ω *
        Real.exp (-s * μᵢ * traceCumBusy μMin μMax α i t ω) := by rfl

lemma expServiceMartingale_zero (μMin μMax : ℝ) (α : ℕ → ℕ) (μᵢ : ℝ) (i : Server) (s : ℝ)
    (ω : SystemSample) :
    expServiceMartingale μMin μMax α μᵢ i s 0 ω = 1 := by
  simp

private lemma expServiceMartingale_nonneg (μMin μMax : ℝ) (α : ℕ → ℕ) (μᵢ : ℝ) (i : Server)
    {s : ℝ} (hs1 : -1 < s) (t : ℕ) (ω : SystemSample) :
    0 ≤ expServiceMartingale μMin μMax α μᵢ i s t ω := by
  have h1s : 0 < 1 + s := by linarith
  rw [expServiceMartingale_def]
  exact mul_nonneg (pow_nonneg h1s.le _) (Real.exp_pos _).le

private noncomputable def expServiceStepFactor (μᵢ : ℝ) (i : Server) (s : ℝ)
    (ω : SystemSample) : ℝ :=
  (if epochMark 0 ω = serviceMark i then 1 + s else 1) *
    Real.exp (-s * μᵢ * (epochDelta 0 ω : ℝ))

private lemma measurable_expServiceStepFactor (μᵢ : ℝ) (i : Server) (s : ℝ) :
    Measurable (expServiceStepFactor μᵢ i s) := by
  have hm1 : Measurable fun ω : SystemSample ↦
      if epochMark 0 ω = serviceMark i then 1 + s else 1 :=
    Measurable.ite (measurable_epochMark 0 (measurableSet_singleton _))
      measurable_const measurable_const
  have hm2 : Measurable fun ω : SystemSample ↦ Real.exp (-s * μᵢ * (epochDelta 0 ω : ℝ)) :=
    Real.measurable_exp.comp
      (measurable_const.mul (measurable_epochDelta 0).coe_nnreal_real)
  exact hm1.mul hm2

private lemma expServiceMartingale_succ (μMin μMax : ℝ) (α : ℕ → ℕ) (μᵢ : ℝ) (i : Server)
    (s : ℝ) (t : ℕ) (ω : SystemSample) :
    expServiceMartingale μMin μMax α μᵢ i s (t + 1) ω =
      if 0 < traceQ μMin μMax α i t ω then
        expServiceMartingale μMin μMax α μᵢ i s t ω *
          expServiceStepFactor μᵢ i s (shiftSample t ω)
      else expServiceMartingale μMin μMax α μᵢ i s t ω := by
  rw [expServiceMartingale_def, traceCumDep_succ, traceCumBusy_succ]
  by_cases hq : 0 < traceQ μMin μMax α i t ω
  · simp only [hq, true_and, ↓reduceIte, expServiceMartingale_def, expServiceStepFactor,
      epochMark_shiftSample, epochDelta_shiftSample, add_zero]
    by_cases hmk : epochMark t ω = serviceMark i
    · simp only [hmk, ↓reduceIte, pow_add, pow_one, mul_add, Real.exp_add]
      ring
    · simp only [hmk, ↓reduceIte, add_zero, mul_add, Real.exp_add]
      ring
  · simp only [hq, false_and, ↓reduceIte, add_zero, expServiceMartingale_def]

private lemma integrable_and_integral_expServiceStepFactor {lam μ₁ μ₂ μᵢ : ℝ}
    (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (i : Server) (s : ℝ)
    (hμᵢ : μᵢ = serverRate μ₁ μ₂ i) (hs2 : -(s * μᵢ) < totalRate lam μ₁ μ₂) :
    Integrable (expServiceStepFactor μᵢ i s) (systemMeasure lam μ₁ μ₂) ∧
      ∫ ω, expServiceStepFactor μᵢ i s ω ∂(systemMeasure lam μ₁ μ₂) = 1 := by
  let P := systemMeasure lam μ₁ μ₂
  let fM : SystemSample → ℝ := fun ω ↦ if epochMark 0 ω = serviceMark i then 1 + s else 1
  let fΔ : SystemSample → ℝ := fun ω ↦ Real.exp (-s * μᵢ * (epochDelta 0 ω : ℝ))
  have hm_M : Measurable fM :=
    Measurable.ite (measurable_epochMark 0 (measurableSet_singleton _))
      measurable_const measurable_const
  have hm_Δ : Measurable fΔ :=
    Real.measurable_exp.comp
      (measurable_const.mul (measurable_epochDelta 0).coe_nnreal_real)
  have hind : IndepFun fM fΔ P := by
    have hM_fn : Measurable fun y : ℕ → EventMark ↦
        if y 0 = serviceMark i then 1 + s else 1 :=
      Measurable.ite ((measurable_pi_apply 0) (measurableSet_singleton _))
        measurable_const measurable_const
    have hΔ_fn : Measurable fun x : ℕ → ℝ≥0 ↦ Real.exp (-s * μᵢ * (x 0 : ℝ)) :=
      Real.measurable_exp.comp (measurable_const.mul (measurable_pi_apply 0).coe_nnreal_real)
    exact (indepFun_epochDelta_epochMark hlam hμ₁ hμ₂).symm.comp hM_fn hΔ_fn
  have hint_M : Integrable fM P :=
    Integrable.of_bound hm_M.aestronglyMeasurable (max |1 + s| 1)
      (Filter.Eventually.of_forall fun ω ↦ by
        dsimp only [fM]
        split_ifs
        · exact le_max_left _ _
        · simp)
  have hΛ_pos : 0 < totalRate lam μ₁ μ₂ := totalRate_pos hlam hμ₁ hμ₂
  have hΛ_coe : ((totalRate lam μ₁ μ₂).toNNReal : ℝ) = totalRate lam μ₁ μ₂ :=
    Real.coe_toNNReal _ hΛ_pos.le
  have hlaw_Δ := hasLaw_epochDelta hlam hμ₁ hμ₂ 0
  have hint_exp : Integrable (fun x : ℝ ↦ Real.exp (-(s * μᵢ) * x))
      (expMeasure (totalRate lam μ₁ μ₂).toNNReal) := by
    rw [TauCeti.Probability.integrable_exp_mul_expMeasure_iff
      (by rwa [hΛ_coe]), hΛ_coe]
    exact hs2
  have hint_Δ : Integrable fΔ P := by
    have h1 := (integrable_map_measure
      (Real.measurable_exp.comp (measurable_const.mul measurable_id)).aestronglyMeasurable
      hlaw_Δ.aemeasurable).mp (by rwa [hlaw_Δ.map_eq])
    refine h1.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Function.comp_apply, Pi.mul_apply, id_eq, fΔ]
    congr 1; ring
  have hint_prod : Integrable (expServiceStepFactor μᵢ i s) P :=
    hind.integrable_mul hint_M hint_Δ
  have hint_val_M : ∫ ω, fM ω ∂P = (totalRate lam μ₁ μ₂ + s * μᵢ) / totalRate lam μ₁ μ₂ := by
    have heq : fM = fun ω ↦
        (1 : ℝ) + s * ((epochMark 0 ⁻¹' {serviceMark i}).indicator (fun _ ↦ (1 : ℝ)) ω) := by
      ext ω
      dsimp only [fM, Set.indicator]
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      split_ifs <;> ring
    have hm_set : MeasurableSet (epochMark 0 ⁻¹' {serviceMark i}) :=
      measurable_epochMark 0 (measurableSet_singleton _)
    have hind_int : Integrable
        ((epochMark 0 ⁻¹' {serviceMark i}).indicator (fun _ ↦ (1 : ℝ))) P :=
      (integrable_const (1 : ℝ)).indicator hm_set
    have hlaw_M := hasLaw_epochMark hlam hμ₁ hμ₂ 0
    have hprob : P.real (epochMark 0 ⁻¹' {serviceMark i}) = μᵢ / totalRate lam μ₁ μ₂ := by
      rw [measureReal_def, ← Measure.map_apply (measurable_epochMark 0) (measurableSet_singleton _),
        hlaw_M.map_eq, ← measureReal_def, eventMarkMeasure_real_singleton hlam hμ₁ hμ₂, hμᵢ]
      cases i <;> simp [eventMarkWeight_serviceOne, eventMarkWeight_serviceTwo, totalRate_apply]
    rw [heq, integral_add (integrable_const (1 : ℝ)) (hind_int.const_mul s), integral_const,
      probReal_univ, one_smul, integral_const_mul, integral_indicator_const (1 : ℝ) hm_set,
      smul_eq_mul, mul_one, hprob]
    field_simp [hΛ_pos.ne']
  have hint_val_Δ : ∫ ω, fΔ ω ∂P = totalRate lam μ₁ μ₂ / (totalRate lam μ₁ μ₂ + s * μᵢ) := by
    have hmgf := TauCeti.Probability.mgf_id_expMeasure
      (r := ((totalRate lam μ₁ μ₂).toNNReal : ℝ)) (t := -(s * μᵢ))
      (by rwa [hΛ_coe]) (by rwa [hΛ_coe])
    rw [mgf] at hmgf
    have hmeas_exp : Measurable fun x : ℝ ↦ Real.exp (-(s * μᵢ) * x) :=
      Real.measurable_exp.comp (measurable_const.mul measurable_id)
    have heq_map : ∫ ω, fΔ ω ∂P =
        ∫ x, Real.exp (-(s * μᵢ) * x) ∂(expMeasure (totalRate lam μ₁ μ₂).toNNReal) := by
      rw [← hlaw_Δ.map_eq, integral_map hlaw_Δ.aemeasurable hmeas_exp.aestronglyMeasurable]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      dsimp only [fΔ]; congr 1; ring
    have hmgf_eq :
        ∫ x, Real.exp (-(s * μᵢ) * x) ∂(expMeasure (totalRate lam μ₁ μ₂).toNNReal) =
          ((totalRate lam μ₁ μ₂).toNNReal : ℝ) /
            (((totalRate lam μ₁ μ₂).toNNReal : ℝ) - -(s * μᵢ)) := by
      simpa only [id_eq] using hmgf
    rw [heq_map, hmgf_eq, hΛ_coe, sub_neg_eq_add]
  refine ⟨hint_prod, ?_⟩
  rw [show expServiceStepFactor μᵢ i s = fun ω ↦ fM ω * fΔ ω from rfl,
    hind.integral_fun_mul_eq_mul_integral hm_M.aestronglyMeasurable hm_Δ.aestronglyMeasurable,
    hint_val_M, hint_val_Δ]
  have hden_pos : 0 < totalRate lam μ₁ μ₂ + s * μᵢ := by linarith
  field_simp [hΛ_pos.ne', hden_pos.ne']

private lemma indepFun_of_epochFiltration_shift' {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {lam μ₁ μ₂ : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (n : ℕ) {X : SystemSample → α} (hX : Measurable[epochFiltration n] X)
    {g : SystemSample → β} (hg : Measurable g) :
    IndepFun X (fun ω ↦ g (shiftSample n ω)) (systemMeasure lam μ₁ μ₂) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro A B hA hB
  exact (Indep_iff _ _ _).mp (indep_epochFiltration_shiftSample hlam hμ₁ hμ₂ n)
    (X ⁻¹' A) ((fun ω ↦ g (shiftSample n ω)) ⁻¹' B) (hX hA) ⟨g ⁻¹' B, hg hB, rfl⟩

/-- **Exponential service-time martingale**: for `s` satisfying `-(s * μᵢ) < Λ = λ + μ₁ + μ₂`,
`(1 + s)^{N_i(t)} exp(-s μᵢ B_i(t))` is an `epochFiltration`-martingale starting at `1`. -/
theorem martingale_expServiceMartingale {lam μ₁ μ₂ μMin μMax μᵢ : ℝ}
    (hlam : 0 < lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (α : ℕ → ℕ) (i : Server) (s : ℝ)
    (hμᵢ : μᵢ = serverRate μ₁ μ₂ i) (hs2 : -(s * μᵢ) < totalRate lam μ₁ μ₂) :
    Martingale (expServiceMartingale μMin μMax α μᵢ i s) epochFiltration
      (systemMeasure lam μ₁ μ₂) := by
  let P := systemMeasure lam μ₁ μ₂
  let V := expServiceMartingale μMin μMax α μᵢ i s
  have hm_V : ∀ t, Measurable[epochFiltration t] (V t) := fun t ↦
    ((measurable_of_countable (fun n : ℕ ↦ (1 + s) ^ n)).comp
      (measurable_traceCumDep μMin μMax α i t)).mul
      (Real.measurable_exp.comp
        (measurable_const.mul (measurable_traceCumBusy μMin μMax α i t)))
  have hadp : StronglyAdapted epochFiltration V := fun t ↦ (hm_V t).stronglyMeasurable
  rcases integrable_and_integral_expServiceStepFactor hlam hμ₁ hμ₂ i s hμᵢ hs2 with
    ⟨hint_step, hint_eq_one⟩
  have hm_q : ∀ t, MeasurableSet[epochFiltration t] {ω | 0 < traceQ μMin μMax α i t ω} :=
    fun t ↦ (measurable_traceQ μMin μMax α i t)
      (MeasurableSet.of_discrete (s := {n : ℕ | 0 < n}))
  let H₁ : ℕ → SystemSample → ℝ := fun t ω ↦ if 0 < traceQ μMin μMax α i t ω then V t ω else 0
  let H₂ : ℕ → SystemSample → ℝ := fun t ω ↦ if 0 < traceQ μMin μMax α i t ω then 0 else V t ω
  have hm_H₁ : ∀ t, Measurable[epochFiltration t] (H₁ t) := fun t ↦
    Measurable.ite (hm_q t) (hm_V t) measurable_const
  have hint_H₁ : ∀ t, Integrable (V t) P → Integrable (H₁ t) P := fun t ht ↦
    (ht.indicator (epochFiltration.le t _ (hm_q t))).congr (Filter.Eventually.of_forall fun ω ↦ by
      dsimp only [H₁, Set.indicator, Set.mem_ofPred_eq]; split_ifs <;> rfl)
  have hint_H₂ : ∀ t, Integrable (V t) P → Integrable (H₂ t) P := fun t ht ↦
    (ht.indicator (epochFiltration.le t _ (hm_q t)).compl).congr
      (Filter.Eventually.of_forall fun ω ↦ by
        dsimp only [H₂, Set.indicator, Set.mem_compl_iff, Set.mem_ofPred_eq]
        split_ifs <;> first | rfl | contradiction)
  have hint_shift : ∀ t, Integrable (fun ω ↦ expServiceStepFactor μᵢ i s (shiftSample t ω)) P :=
    fun t ↦ (measurePreserving_shiftSample hlam hμ₁ hμ₂ t).integrable_comp_of_integrable
      hint_step
  have hsplit_t : ∀ t ω, V t ω = H₁ t ω + H₂ t ω := fun t ω ↦ by
    dsimp only [H₁, H₂]; split_ifs <;> ring
  have hsplit_succ : ∀ t ω, V (t + 1) ω =
      H₁ t ω * expServiceStepFactor μᵢ i s (shiftSample t ω) + H₂ t ω := fun t ω ↦ by
    dsimp only [H₁, H₂, V]; rw [expServiceMartingale_succ]; split_ifs <;> ring
  have hint_V : ∀ t, Integrable (V t) P := fun t ↦ by
    induction t with
    | zero =>
      rw [show V 0 = fun _ ↦ (1 : ℝ) from funext (expServiceMartingale_zero μMin μMax α μᵢ i s)]
      exact integrable_const 1
    | succ t ih =>
      have hint_mul := (indepFun_of_epochFiltration_shift' hlam hμ₁ hμ₂ t (hm_H₁ t)
        (measurable_expServiceStepFactor μᵢ i s)).integrable_mul (hint_H₁ t ih) (hint_shift t)
      refine (hint_mul.add (hint_H₂ t ih)).congr (Filter.Eventually.of_forall fun ω ↦ ?_)
      dsimp only [Pi.add_apply, Pi.mul_apply]; exact (hsplit_succ t ω).symm
  refine martingale_of_setIntegral_eq_succ hadp hint_V fun t A hA ↦ ?_
  have hint_mul_on : IntegrableOn
      (fun ω ↦ H₁ t ω * expServiceStepFactor μᵢ i s (shiftSample t ω)) A P :=
    ((indepFun_of_epochFiltration_shift' hlam hμ₁ hμ₂ t (hm_H₁ t)
      (measurable_expServiceStepFactor μᵢ i s)).integrable_mul
        (hint_H₁ t (hint_V t)) (hint_shift t)).integrableOn
  have hmul_int : ∫ ω in A, H₁ t ω * expServiceStepFactor μᵢ i s (shiftSample t ω) ∂P =
      ∫ ω in A, H₁ t ω ∂P := by
    have hind_ind : IndepFun (A.indicator (H₁ t))
        (fun ω ↦ expServiceStepFactor μᵢ i s (shiftSample t ω)) P :=
      indepFun_of_epochFiltration_shift' hlam hμ₁ hμ₂ t ((hm_H₁ t).indicator hA)
        (measurable_expServiceStepFactor μᵢ i s)
    rw [← integral_indicator (epochFiltration.le t _ hA),
      ← integral_indicator (epochFiltration.le t _ hA),
      show A.indicator (fun ω ↦ H₁ t ω * expServiceStepFactor μᵢ i s (shiftSample t ω)) =
        fun ω ↦ A.indicator (H₁ t) ω * expServiceStepFactor μᵢ i s (shiftSample t ω) by
        ext ω; dsimp only [Set.indicator]; split_ifs <;> ring,
      hind_ind.integral_fun_mul_eq_mul_integral
        (((hm_H₁ t).indicator hA).mono (epochFiltration.le t) le_rfl).aestronglyMeasurable
        ((measurable_expServiceStepFactor μᵢ i s).comp
          (measurable_shiftSample t)).aestronglyMeasurable,
      ← integral_map (measurable_shiftSample t).aemeasurable
        (measurable_expServiceStepFactor μᵢ i s).aestronglyMeasurable,
      (measurePreserving_shiftSample hlam hμ₁ hμ₂ t).map_eq, hint_eq_one, mul_one]
  change ∫ ω in A, V t ω ∂P = ∫ ω in A, V (t + 1) ω ∂P
  rw [integral_congr_ae (Filter.Eventually.of_forall (hsplit_t t)),
    integral_congr_ae (Filter.Eventually.of_forall (hsplit_succ t)),
    integral_add (hint_H₁ t (hint_V t)).integrableOn (hint_H₂ t (hint_V t)).integrableOn,
    integral_add hint_mul_on (hint_H₂ t (hint_V t)).integrableOn, hmul_int]

/-! ### 3. Concentration and misestimation error bounds -/

private lemma lasedMuHat_eq_div_of_ge_two {μMin μMax : ℝ} {α : ℕ → ℕ} {k : ℕ} (hk : 2 ≤ k)
    (i : Server) {ω : SystemSample} (hfin : episodeStartEpoch μMin μMax α k ω ≠ ⊤) :
    lasedMuHat μMin μMax α k i ω =
      (lasedCumDepartures μMin μMax α k i ω : ℝ) / lasedCumService μMin μMax α k i ω := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hm1 : 1 ≤ m + 1 := by omega
  have hst := lasedSummaryAt_succ_of_ne_top hm1 hfin
  cases i
  · simp [lasedMuHat_one, lasedCumDepartures_one, lasedCumService_one, hst]
  · simp [lasedMuHat_two, lasedCumDepartures_two, lasedCumService_two, hst]

private lemma lasedRHat_eq_div_of_ge_two {μMin μMax : ℝ} {α : ℕ → ℕ} {k : ℕ} (hk : 2 ≤ k)
    {ω : SystemSample} (hfin : episodeStartEpoch μMin μMax α k ω ≠ ⊤) :
    lasedRHat μMin μMax α k ω =
      lasedMuHat μMin μMax α k .two ω / lasedMuHat μMin μMax α k .one ω := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hm1 : 1 ≤ m + 1 := by omega
  have hst := lasedSummaryAt_succ_of_ne_top hm1 hfin
  simp [lasedRHat_def, lasedMuHat_one, lasedMuHat_two, hst]

private lemma exp_nat_mul_log_eq_pow {b : ℝ} (hb : 0 < b) (n : ℕ) :
    Real.exp ((n : ℝ) * Real.log b) = b ^ n := by
  rw [Real.exp_nat_mul, Real.exp_log hb]

private lemma probReal_muHat_rel_ge_le {lam μ₁ μ₂ μMin μMax : ℝ} (hlam : 0 < lam)
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (α : ℕ → ℕ) (i : Server) {k m : ℕ} (hk : 2 ≤ k)
    (hm : 1 ≤ m)
    (hfin : ∀ᵐ ω ∂(systemMeasure lam μ₁ μ₂), episodeStartEpoch μMin μMax α k ω ≠ ⊤)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    (systemMeasure lam μ₁ μ₂).real
      {ω | δ ≤ |lasedMuHat μMin μMax α k i ω / serverRate μ₁ μ₂ i - 1| ∧
        m ≤ lasedCumDepartures μMin μMax α k i ω} ≤
      2 * Real.exp (-(m : ℝ) * δ ^ 2 / 8) := by
  let P := systemMeasure lam μ₁ μ₂
  let μᵢ := serverRate μ₁ μ₂ i
  have hμᵢ : 0 < μᵢ := by cases i <;> simpa [μᵢ]
  have hΛ : totalRate lam μ₁ μ₂ = lam + μ₁ + μ₂ := totalRate_apply lam μ₁ μ₂
  have hμᵢ_lt : μᵢ < totalRate lam μ₁ μ₂ := by
    rw [hΛ]
    dsimp [μᵢ]
    cases i <;> simp only [serverRate_one, serverRate_two] <;> linarith
  have hV_plus : Martingale (expServiceMartingale μMin μMax α μᵢ i δ) epochFiltration P :=
    martingale_expServiceMartingale hlam hμ₁ hμ₂ α i δ (μᵢ := μᵢ) rfl (by nlinarith)
  have hV_minus : Martingale (expServiceMartingale μMin μMax α μᵢ i (-δ)) epochFiltration P :=
    martingale_expServiceMartingale hlam hμ₁ hμ₂ α i (-δ) (μᵢ := μᵢ) rfl (by
      have : -((-δ) * μᵢ) = δ * μᵢ := by ring
      rw [this]
      nlinarith)
  let c : ℝ := Real.exp ((m : ℝ) * δ ^ 2 / 8)
  have hc_pos : 0 < c := Real.exp_pos _
  have hville_plus : P.real
      {ω | ∃ t : ℕ, c ≤ expServiceMartingale μMin μMax α μᵢ i δ t ω} ≤
      Real.exp (-(m : ℝ) * δ ^ 2 / 8) := by
    have hv := ville_supermartingale_exists_ge hV_plus.supermartingale
      (expServiceMartingale_nonneg μMin μMax α μᵢ i (by linarith)) hc_pos
    have h0 : ∫ ω, expServiceMartingale μMin μMax α μᵢ i δ 0 ω ∂P = 1 := by
      simp
    rw [h0, one_div, ← Real.exp_neg] at hv
    simpa [c, neg_div, neg_mul] using hv
  have hville_minus : P.real
      {ω | ∃ t : ℕ, c ≤ expServiceMartingale μMin μMax α μᵢ i (-δ) t ω} ≤
      Real.exp (-(m : ℝ) * δ ^ 2 / 8) := by
    have hv := ville_supermartingale_exists_ge hV_minus.supermartingale
      (expServiceMartingale_nonneg μMin μMax α μᵢ i (by linarith)) hc_pos
    have h0 : ∫ ω, expServiceMartingale μMin μMax α μᵢ i (-δ) 0 ω ∂P = 1 := by
      simp
    rw [h0, one_div, ← Real.exp_neg] at hv
    simpa [c, neg_div, neg_mul] using hv
  have hgood_ae : ∀ᵐ ω ∂P,
      episodeStartEpoch μMin μMax α k ω ≠ ⊤ ∧ ∀ j, 0 < epochDelta j ω :=
    hfin.and (ae_all_iff.mpr (ae_epochDelta_pos hlam hμ₁ hμ₂))
  let E : Set SystemSample :=
    {ω | δ ≤ |lasedMuHat μMin μMax α k i ω / μᵢ - 1| ∧
      m ≤ lasedCumDepartures μMin μMax α k i ω}
  let B₁ : Set SystemSample :=
    {ω | ∃ t : ℕ, c ≤ expServiceMartingale μMin μMax α μᵢ i δ t ω}
  let B₂ : Set SystemSample :=
    {ω | ∃ t : ℕ, c ≤ expServiceMartingale μMin μMax α μᵢ i (-δ) t ω}
  have hae_sub : E ≤ᵐ[P] (B₁ ∪ B₂ : Set SystemSample) := by
    filter_upwards [hgood_ae] with ω ⟨hω_fin, hω_pos⟩ hE
    rcases hE with ⟨habs, hm_le⟩
    set t := (episodeStartEpoch μMin μMax α k ω).untopD 0
    have hk1 : 1 ≤ k := by omega
    rcases lasedCum_eq_traceCum hk1 i hω_fin with ⟨hN_eq, hS_eq⟩
    set N := lasedCumDepartures μMin μMax α k i ω
    set S := lasedCumService μMin μMax α k i ω
    have hN1 : 1 ≤ N := hm.trans hm_le
    have hS_pos : 0 < S := by
      rw [hS_eq]
      refine (traceCumBusy_nonneg_and_pos_of_pos μMin μMax α i hω_pos t).2 ?_
      rwa [← hN_eq]
    have hmuHat : lasedMuHat μMin μMax α k i ω = (N : ℝ) / S :=
      lasedMuHat_eq_div_of_ge_two hk i hω_fin
    have hN_ge_m : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hm_le
    have h1pd : 0 < 1 + δ := by linarith
    have h1md : 0 < 1 - δ := by linarith
    rcases le_abs.mp habs with hpos_br | hneg_br
    · refine Or.inl ⟨t, ?_⟩
      have hratio : 1 + δ ≤ (N : ℝ) / (μᵢ * S) := by
        rw [hmuHat] at hpos_br
        have heq : (N : ℝ) / S / μᵢ = (N : ℝ) / (μᵢ * S) := by rw [div_div, mul_comm]
        linarith
      have hbound : μᵢ * S ≤ (N : ℝ) / (1 + δ) := by
        rw [le_div_iff₀ (mul_pos hμᵢ hS_pos)] at hratio
        rw [le_div_iff₀ h1pd]
        linarith
      have hmul_δ : δ * μᵢ * S ≤ δ * (N : ℝ) / (1 + δ) := by
        have h1 := mul_le_mul_of_nonneg_left hbound hδ0.le
        linarith [show δ * ((N : ℝ) / (1 + δ)) = δ * (N : ℝ) / (1 + δ) by ring]
      have hq_nonneg : 0 ≤ Real.log (1 + δ) - δ / (1 + δ) :=
        log_one_add_sub_div_nonneg hδ0.le
      have hq_ge : δ ^ 2 / 8 ≤ Real.log (1 + δ) - δ / (1 + δ) :=
        log_one_add_sub_div_ge hδ0.le (by linarith)
      rw [expServiceMartingale_def, ← hN_eq, ← hS_eq, ← exp_nat_mul_log_eq_pow h1pd N,
        ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hstep1 : (m : ℝ) * δ ^ 2 / 8 ≤ (m : ℝ) * (Real.log (1 + δ) - δ / (1 + δ)) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) m]
      have hstep2 : (m : ℝ) * (Real.log (1 + δ) - δ / (1 + δ)) ≤
          (N : ℝ) * (Real.log (1 + δ) - δ / (1 + δ)) :=
        mul_le_mul_of_nonneg_right hN_ge_m hq_nonneg
      have hstep3 : (N : ℝ) * (Real.log (1 + δ) - δ / (1 + δ)) ≤
          (N : ℝ) * Real.log (1 + δ) + -δ * μᵢ * S := by
        linarith [show (N : ℝ) * (Real.log (1 + δ) - δ / (1 + δ)) =
          (N : ℝ) * Real.log (1 + δ) - δ * (N : ℝ) / (1 + δ) by ring]
      linarith
    · refine Or.inr ⟨t, ?_⟩
      have hratio : (N : ℝ) / (μᵢ * S) ≤ 1 - δ := by
        rw [hmuHat] at hneg_br
        have heq : (N : ℝ) / S / μᵢ = (N : ℝ) / (μᵢ * S) := by rw [div_div, mul_comm]
        linarith
      have hbound : (N : ℝ) / (1 - δ) ≤ μᵢ * S := by
        rw [div_le_iff₀ (mul_pos hμᵢ hS_pos)] at hratio
        rw [div_le_iff₀ h1md]
        linarith
      have hmul_δ : δ * (N : ℝ) / (1 - δ) ≤ δ * μᵢ * S := by
        have h1 := mul_le_mul_of_nonneg_left hbound hδ0.le
        linarith [show δ * ((N : ℝ) / (1 - δ)) = δ * (N : ℝ) / (1 - δ) by ring]
      have hq_ge : δ ^ 2 / 8 ≤ δ / (1 - δ) + Real.log (1 - δ) :=
        div_one_sub_add_log_ge hδ0.le (by linarith)
      have hq_nonneg : 0 ≤ δ / (1 - δ) + Real.log (1 - δ) :=
        (by positivity : 0 ≤ δ ^ 2 / 8).trans hq_ge
      rw [expServiceMartingale_def, ← hN_eq, ← hS_eq, show 1 + (-δ) = 1 - δ by ring,
        ← exp_nat_mul_log_eq_pow h1md N, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hstep1 : (m : ℝ) * δ ^ 2 / 8 ≤ (m : ℝ) * (δ / (1 - δ) + Real.log (1 - δ)) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) m]
      have hstep2 : (m : ℝ) * (δ / (1 - δ) + Real.log (1 - δ)) ≤
          (N : ℝ) * (δ / (1 - δ) + Real.log (1 - δ)) :=
        mul_le_mul_of_nonneg_right hN_ge_m hq_nonneg
      have hstep3 : (N : ℝ) * (δ / (1 - δ) + Real.log (1 - δ)) ≤
          (N : ℝ) * Real.log (1 - δ) + -(-δ) * μᵢ * S := by
        linarith [show (N : ℝ) * (δ / (1 - δ) + Real.log (1 - δ)) =
          (N : ℝ) * Real.log (1 - δ) + δ * (N : ℝ) / (1 - δ) by ring]
      linarith
  have hmono : P.real E ≤ P.real (B₁ ∪ B₂) :=
    ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hae_sub)
  exact hmono.trans ((measureReal_union_le B₁ B₂).trans (by linarith))

/-- **Subexponential concentration inequality for $\hat{r}_k$**:
under positive rates, $\lambda < \mu_1 + \mu_2$, and $0 < \mu_{\min} < \mu_{\max}$, for $k, m \ge 1$
and $0 < \varepsilon < 2 r^*$, $\mathbb{P}(|\hat{r}_k - r^*| \ge \varepsilon,\,
N_1^{(k)} \wedge N_2^{(k)} \ge m) \le 4 \exp(-m \varepsilon^2 / (128 (r^*)^2))$. -/
theorem lem_rhat_subexp {lam μ₁ μ₂ μMin μMax : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁)
    (hμ₂ : 0 < μ₂) (hstab : lam < μ₁ + μ₂) (hMin : 0 < μMin) (hMinMax : μMin < μMax)
    (α : ℕ → ℕ) {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε < 2 * rStar μ₁ μ₂) :
    (systemMeasure lam μ₁ μ₂).real
      {ω | ε ≤ |lasedRHat μMin μMax α k ω - rStar μ₁ μ₂| ∧
        m ≤ min (lasedCumDepartures μMin μMax α k .one ω)
          (lasedCumDepartures μMin μMax α k .two ω)} ≤
      4 * Real.exp (-(m : ℝ) * ε ^ 2 / (128 * rStar μ₁ μ₂ ^ 2)) := by
  let P := systemMeasure lam μ₁ μ₂
  rcases eq_or_lt_of_le hk with rfl | hk2
  · have hempty :
        {ω | ε ≤ |lasedRHat μMin μMax α 1 ω - rStar μ₁ μ₂| ∧
          m ≤ min (lasedCumDepartures μMin μMax α 1 .one ω)
            (lasedCumDepartures μMin μMax α 1 .two ω)} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq, lasedCumDepartures_one, lasedCumDepartures_two,
        lasedSummaryAt_one, initLasedSummary_N₁, initLasedSummary_N₂, min_self,
        mem_empty_iff_false, iff_false, not_and, not_le]
      intro _; omega
    rw [hempty, measureReal_empty]
    positivity
  · have hfin := ae_episodeStartEpoch_ne_top hlam hμ₁ hμ₂ hstab hMin hMinMax α k hk
    have hr_pos : 0 < rStar μ₁ μ₂ := rStar_pos hμ₁ hμ₂
    set δ : ℝ := ε / (4 * rStar μ₁ μ₂)
    have hδ0 : 0 < δ := by positivity
    have hδ1 : δ < 1 / 2 := by
      dsimp [δ]
      rw [div_lt_iff₀ (by positivity)]
      rw [rStar_apply] at hε
      linarith
    let E₁ : Set SystemSample :=
      {ω | δ ≤ |lasedMuHat μMin μMax α k .one ω / serverRate μ₁ μ₂ .one - 1| ∧
        m ≤ lasedCumDepartures μMin μMax α k .one ω}
    let E₂ : Set SystemSample :=
      {ω | δ ≤ |lasedMuHat μMin μMax α k .two ω / serverRate μ₁ μ₂ .two - 1| ∧
        m ≤ lasedCumDepartures μMin μMax α k .two ω}
    let E : Set SystemSample :=
      {ω | ε ≤ |lasedRHat μMin μMax α k ω - rStar μ₁ μ₂| ∧
        m ≤ min (lasedCumDepartures μMin μMax α k .one ω)
          (lasedCumDepartures μMin μMax α k .two ω)}
    have hae_sub : E ≤ᵐ[P] (E₁ ∪ E₂ : Set SystemSample) := by
      filter_upwards [hfin] with ω hω_fin ⟨hdiff, hm_min⟩
      rw [lasedRHat_eq_div_of_ge_two hk2 hω_fin] at hdiff
      have hm1 : m ≤ lasedCumDepartures μMin μMax α k .one ω :=
        hm_min.trans (min_le_left _ _)
      have hm2 : m ≤ lasedCumDepartures μMin μMax α k .two ω :=
        hm_min.trans (min_le_right _ _)
      rcases abs_div_sub_rStar_ge_imp hμ₁ hμ₂ hε0 hε hdiff with h1 | h2
      · exact Or.inl ⟨h1, hm1⟩
      · exact Or.inr ⟨h2, hm2⟩
    have hmono : P.real E ≤ P.real (E₁ ∪ E₂) :=
      ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hae_sub)
    have h1 := probReal_muHat_rel_ge_le hlam hμ₁ hμ₂ α .one hk2 hm hfin hδ0 hδ1
    have h2 := probReal_muHat_rel_ge_le hlam hμ₁ hμ₂ α .two hk2 hm hfin hδ0 hδ1
    have hexp_eq : -(m : ℝ) * δ ^ 2 / 8 = -(m : ℝ) * ε ^ 2 / (128 * rStar μ₁ μ₂ ^ 2) := by
      dsimp [δ]
      field_simp [hr_pos.ne']
      ring
    rw [hexp_eq] at h1 h2
    exact hmono.trans ((measureReal_union_le E₁ E₂).trans (by linarith))

/-- Polynomial-tail concentration bound for $\hat{r}_k$ at deviation $r^* / 2$ under the
exploration schedule `alphaThresh`. -/
theorem probReal_abs_rHat_sub_ge_half_le {lam μ₁ μ₂ μMin μMax : ℝ} (hlam : 0 < lam)
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hstab : lam < μ₁ + μ₂) (hMin : 0 < μMin)
    (hMinMax : μMin < μMax) {k : ℕ} (hk : 1 ≤ k) :
    (systemMeasure lam μ₁ μ₂).real
      {ω | rStar μ₁ μ₂ / 2 ≤ |lasedRHat μMin μMax alphaThresh k ω - rStar μ₁ μ₂|} ≤
      4 * Real.exp 17 * (k : ℝ) ^ (-3 : ℝ) := by
  let P := systemMeasure lam μ₁ μ₂
  rcases eq_or_lt_of_le hk with rfl | hk2
  · have h1 : P.real {ω | rStar μ₁ μ₂ / 2 ≤
        |lasedRHat μMin μMax alphaThresh 1 ω - rStar μ₁ μ₂|} ≤ 1 :=
      (measureReal_mono (subset_univ _)).trans_eq probReal_univ
    have hexp : (1 : ℝ) ≤ Real.exp 17 := Real.one_le_exp (by norm_num)
    simpa using h1.trans (by linarith)
  · have hfin := ae_episodeStartEpoch_ne_top hlam hμ₁ hμ₂ hstab hMin hMinMax alphaThresh k hk
    have hr_pos : 0 < rStar μ₁ μ₂ := rStar_pos hμ₁ hμ₂
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hα_pos : 1 ≤ alphaThresh (k - 1) := alphaThresh_pos (by omega)
    have hae_sub :
        {ω | rStar μ₁ μ₂ / 2 ≤ |lasedRHat μMin μMax alphaThresh k ω - rStar μ₁ μ₂|} ≤ᵐ[P]
          {ω | rStar μ₁ μ₂ / 2 ≤ |lasedRHat μMin μMax alphaThresh k ω - rStar μ₁ μ₂| ∧
            alphaThresh (k - 1) ≤ min (lasedCumDepartures μMin μMax alphaThresh k .one ω)
              (lasedCumDepartures μMin μMax alphaThresh k .two ω)} := by
      filter_upwards [hfin] with ω hω_fin hdiff
      exact ⟨hdiff, min_lasedCumDepartures_ge alphaThresh hk2 hω_fin⟩
    have hmono : P.real
        {ω | rStar μ₁ μ₂ / 2 ≤ |lasedRHat μMin μMax alphaThresh k ω - rStar μ₁ μ₂|} ≤
        P.real {ω | rStar μ₁ μ₂ / 2 ≤ |lasedRHat μMin μMax alphaThresh k ω - rStar μ₁ μ₂| ∧
          alphaThresh (k - 1) ≤ min (lasedCumDepartures μMin μMax alphaThresh k .one ω)
            (lasedCumDepartures μMin μMax alphaThresh k .two ω)} :=
      ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hae_sub)
    have hsub := lem_rhat_subexp hlam hμ₁ hμ₂ hstab hMin hMinMax alphaThresh hk hα_pos
      (by positivity : 0 < rStar μ₁ μ₂ / 2) (by linarith)
    have hlog_le : Real.log (k : ℝ) ^ 4 ≤ (alphaThresh (k - 1) : ℝ) := by
      have hcast : (((k - 1 : ℕ) : ℝ) + 1) = (k : ℝ) := by exact_mod_cast Nat.sub_add_cancel hk
      simpa only [hcast] using le_alphaThresh (k - 1)
    have hexp_arg : -(alphaThresh (k - 1) : ℝ) * (rStar μ₁ μ₂ / 2) ^ 2 /
        (128 * rStar μ₁ μ₂ ^ 2) ≤ 17 - 3 * Real.log (k : ℝ) := by
      have heq : -(alphaThresh (k - 1) : ℝ) * (rStar μ₁ μ₂ / 2) ^ 2 / (128 * rStar μ₁ μ₂ ^ 2) =
          -(alphaThresh (k - 1) : ℝ) / 512 := by
        field_simp [hr_pos.ne']
        ring
      rw [heq]
      have h1 : -(alphaThresh (k - 1) : ℝ) / 512 ≤ -(Real.log (k : ℝ) ^ 4) / 512 := by
        linarith
      have h2 := three_mul_sub_pow_four_div_512_lt_17 (Real.log (k : ℝ))
      linarith
    have hrpow : Real.exp 17 * (k : ℝ) ^ (-3 : ℝ) = Real.exp (17 - 3 * Real.log (k : ℝ)) := by
      rw [Real.rpow_def_of_pos hk_pos, ← Real.exp_add]
      congr 1; ring
    refine hmono.trans (hsub.trans ?_)
    rw [mul_assoc, hrpow]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg) (by positivity)

/-- **Out-of-range domination**: for sufficiently large $k$,
the event $\{\hat{r}_k \notin [r_{\min}, r_{\max}]\}$ is contained in
$\{|\hat{r}_k - r^*| \ge u_{r^*}(m(k))\}$, so the misestimation probability is bounded by
$\mathbb{P}(|\hat{r}_k - r^*| \ge u_{r^*}(m(k)))$. -/
theorem lem_est_out_of_range {lam μ₁ μ₂ μMin μMax c₁ : ℝ} (hMin : 0 < μMin)
    (h₁Min : μMin < μ₁) (h₁Max : μ₁ < μMax) (h₂Min : μMin < μ₂) (h₂Max : μ₂ < μMax)
    (hc₁ : 0 < c₁) (α : ℕ → ℕ) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k ≥ k₀,
      (systemMeasure lam μ₁ μ₂).real
        {ω | lasedRHat μMin μMax α k ω ∉
          Set.Icc (rMinParam μMin μMax) (rMaxParam μMin μMax) ∨
          uVal (rStar μ₁ μ₂) (safetyRadius c₁ k) ≤
            |lasedRHat μMin μMax α k ω - rStar μ₁ μ₂|} ≤
        (systemMeasure lam μ₁ μ₂).real
          {ω | uVal (rStar μ₁ μ₂) (safetyRadius c₁ k) ≤
            |lasedRHat μMin μMax α k ω - rStar μ₁ μ₂|} := by
  have hμ₁ : 0 < μ₁ := hMin.trans h₁Min
  have hμ₂ : 0 < μ₂ := hMin.trans h₂Min
  have hr_pos : 0 < rStar μ₁ μ₂ := rStar_pos hμ₁ hμ₂
  rcases rMinParam_lt_rStar_and_rStar_lt_rMaxParam hMin h₁Min h₁Max h₂Min h₂Max with
    ⟨hrMin_lt, hrMax_gt⟩
  set ε : ℝ := min (rStar μ₁ μ₂ - rMinParam μMin μMax) (rMaxParam μMin μMax - rStar μ₁ μ₂)
  have hε_pos : 0 < ε := lt_min (by linarith) (by linarith)
  have htend : Tendsto (fun k ↦ uVal (rStar μ₁ μ₂) (safetyRadius c₁ k)) atTop (𝓝 0) :=
    (tendsto_uVal_atTop hr_pos).comp (tendsto_safetyRadius_atTop hc₁)
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨K, hK⟩ := htend ε hε_pos
  refine ⟨max K 1, le_max_right K 1, fun k hk ↦ ?_⟩
  have hkK : K ≤ k := (le_max_left K 1).trans hk
  have hu_lt : uVal (rStar μ₁ μ₂) (safetyRadius c₁ k) < ε := by
    have hdist := hK k hkK
    rw [Real.dist_eq, sub_zero, abs_of_pos (uVal_pos _ _)] at hdist
    exact hdist
  refine measureReal_mono fun ω hω ↦ ?_
  rcases hω with hnot_mem | hge
  · by_contra hlt
    simp only [Set.mem_ofPred_eq, not_le] at hlt
    have habs : |lasedRHat μMin μMax α k ω - rStar μ₁ μ₂| < ε := hlt.trans hu_lt
    rcases abs_lt.mp habs with ⟨hlo, hhi⟩
    have hmem : lasedRHat μMin μMax α k ω ∈
        Set.Icc (rMinParam μMin μMax) (rMaxParam μMin μMax) := by
      refine ⟨?_, ?_⟩
      · linarith [min_le_left (rStar μ₁ μ₂ - rMinParam μMin μMax)
          (rMaxParam μMin μMax - rStar μ₁ μ₂)]
      · linarith [min_le_right (rStar μ₁ μ₂ - rMinParam μMin μMax)
          (rMaxParam μMin μMax - rStar μ₁ μ₂)]
    exact hnot_mem hmem
  · exact hge

/-- **Superpolynomial misestimation error bound**: under positive
rates, $\lambda < \mu_1 + \mu_2$, and $0 < \mu_{\min} < \mu_{\max}$, when $r^* = a / b$ in lowest
terms ($a, b \ge 1$, $\gcd(a, b) = 1$) and $k \ge \max(2, \exp(1 / c_1))$,
$\mathbb{P}(|\hat{r}_k - r^*| \ge u_{r^*}(m(k))) \le 4 k^{-\ln(k) / (512 a^2 c_1^2)}$. -/
theorem lem_est_error {lam μ₁ μ₂ μMin μMax c₁ : ℝ} (hlam : 0 < lam) (hμ₁ : 0 < μ₁)
    (hμ₂ : 0 < μ₂) (hstab : lam < μ₁ + μ₂) (hMin : 0 < μMin) (hMinMax : μMin < μMax)
    (hc₁ : 0 < c₁) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hcop : Nat.Coprime a b) (hr : rStar μ₁ μ₂ = (a : ℝ) / (b : ℝ))
    {k : ℕ} (hk2 : 2 ≤ k) (hkexp : Real.exp (1 / c₁) ≤ (k : ℝ)) :
    (systemMeasure lam μ₁ μ₂).real
      {ω | uVal (rStar μ₁ μ₂) (safetyRadius c₁ k) ≤
        |lasedRHat μMin μMax alphaThresh k ω - rStar μ₁ μ₂|} ≤
      4 * (k : ℝ) ^ (-(Real.log (k : ℝ) / (512 * (a : ℝ) ^ 2 * c₁ ^ 2))) := by
  let P := systemMeasure lam μ₁ μ₂
  have hk1 : 1 ≤ k := by omega
  have hfin := ae_episodeStartEpoch_ne_top hlam hμ₁ hμ₂ hstab hMin hMinMax alphaThresh k hk1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hk_gt1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk2
  have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos hk_gt1
  have hm_pos : 1 ≤ safetyRadius c₁ k := safetyRadius_pos hc₁ hkexp
  have hu_ge : 1 / (((safetyRadius c₁ k : ℝ) + 1) * (b : ℝ)) ≤
      uVal (rStar μ₁ μ₂) (safetyRadius c₁ k) := by
    rw [hr]
    exact lem_number_approximation ha hb hcop hm_pos
  have hfloor_le : (safetyRadius c₁ k : ℝ) ≤ c₁ * Real.log (k : ℝ) := by
    rw [safetyRadius_def]
    exact Nat.floor_le (by positivity)
  set ζ : ℝ := (c₁ * Real.log (k : ℝ) + 1) * (b : ℝ)
  have ha_real : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hζ_pos : 0 < ζ := by positivity
  have hζ_inv_le : ζ⁻¹ ≤ uVal (rStar μ₁ μ₂) (safetyRadius c₁ k) := by
    refine le_trans ?_ hu_ge
    rw [one_div]
    exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have hε0 : 0 < ζ⁻¹ := inv_pos.mpr hζ_pos
  have hε_lt : ζ⁻¹ < 2 * rStar μ₁ μ₂ := by
    have hb_lt_ζ : (b : ℝ) < ζ := by
      dsimp [ζ]
      nlinarith [mul_pos hc₁ hlog_pos]
    have h1_lt : ζ⁻¹ < 1 / (b : ℝ) := by
      rw [one_div]
      exact inv_strictAnti₀ (by positivity) hb_lt_ζ
    have h2 : 1 / (b : ℝ) < 2 * ((a : ℝ) / (b : ℝ)) := by
      rw [div_lt_iff₀ hb_pos, show 2 * ((a : ℝ) / (b : ℝ)) * (b : ℝ) = 2 * (a : ℝ) by
        field_simp [hb_pos.ne']]
      linarith
    rw [hr]
    exact h1_lt.trans h2
  have hα_pos : 1 ≤ alphaThresh (k - 1) := alphaThresh_pos (by omega)
  have hae_sub :
      {ω | uVal (rStar μ₁ μ₂) (safetyRadius c₁ k) ≤
        |lasedRHat μMin μMax alphaThresh k ω - rStar μ₁ μ₂|} ≤ᵐ[P]
        {ω | ζ⁻¹ ≤ |lasedRHat μMin μMax alphaThresh k ω - rStar μ₁ μ₂| ∧
          alphaThresh (k - 1) ≤ min (lasedCumDepartures μMin μMax alphaThresh k .one ω)
            (lasedCumDepartures μMin μMax alphaThresh k .two ω)} := by
    filter_upwards [hfin] with ω hω_fin hdiff
    exact ⟨hζ_inv_le.trans hdiff, min_lasedCumDepartures_ge alphaThresh hk2 hω_fin⟩
  have hmono : P.real
      {ω | uVal (rStar μ₁ μ₂) (safetyRadius c₁ k) ≤
        |lasedRHat μMin μMax alphaThresh k ω - rStar μ₁ μ₂|} ≤
      P.real {ω | ζ⁻¹ ≤ |lasedRHat μMin μMax alphaThresh k ω - rStar μ₁ μ₂| ∧
        alphaThresh (k - 1) ≤ min (lasedCumDepartures μMin μMax alphaThresh k .one ω)
          (lasedCumDepartures μMin μMax alphaThresh k .two ω)} :=
    ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hae_sub)
  have hsub := lem_rhat_subexp hlam hμ₁ hμ₂ hstab hMin hMinMax alphaThresh hk1 hα_pos hε0 hε_lt
  have h1c_le : 1 ≤ c₁ * Real.log (k : ℝ) := by
    have hlog_exp : 1 / c₁ ≤ Real.log (k : ℝ) := by
      rw [← Real.log_exp (1 / c₁)]
      exact Real.log_le_log (Real.exp_pos _) hkexp
    exact (div_le_iff₀' hc₁).mp hlog_exp
  have hsq_le : (c₁ * Real.log (k : ℝ) + 1) ^ 2 ≤ 4 * (c₁ * Real.log (k : ℝ)) ^ 2 := by
    nlinarith
  have hlog4 : Real.log (k : ℝ) ^ 4 ≤ (alphaThresh (k - 1) : ℝ) := by
    have hcast : (((k - 1 : ℕ) : ℝ) + 1) = (k : ℝ) := by exact_mod_cast Nat.sub_add_cancel hk1
    simpa only [hcast] using le_alphaThresh (k - 1)
  have hexp_le :
      -(alphaThresh (k - 1) : ℝ) * (ζ⁻¹) ^ 2 / (128 * rStar μ₁ μ₂ ^ 2) ≤
        -(Real.log (k : ℝ) ^ 2 / (512 * (a : ℝ) ^ 2 * c₁ ^ 2)) := by
    have hden1 : 0 < 128 * (a : ℝ) ^ 2 * (c₁ * Real.log (k : ℝ) + 1) ^ 2 := by positivity
    have heq1 : (alphaThresh (k - 1) : ℝ) * (ζ⁻¹) ^ 2 / (128 * rStar μ₁ μ₂ ^ 2) =
        (alphaThresh (k - 1) : ℝ) / (128 * (a : ℝ) ^ 2 * (c₁ * Real.log (k : ℝ) + 1) ^ 2) := by
      rw [hr]
      dsimp [ζ]
      field_simp [ha_pos.ne', hb_pos.ne']
    have heq2 : Real.log (k : ℝ) ^ 2 / (512 * (a : ℝ) ^ 2 * c₁ ^ 2) =
        Real.log (k : ℝ) ^ 4 / (512 * (a : ℝ) ^ 2 * (c₁ * Real.log (k : ℝ)) ^ 2) := by
      field_simp [ha_pos.ne', hc₁.ne', hlog_pos.ne']
    have h1 : Real.log (k : ℝ) ^ 4 / (512 * (a : ℝ) ^ 2 * (c₁ * Real.log (k : ℝ)) ^ 2) ≤
        Real.log (k : ℝ) ^ 4 / (128 * (a : ℝ) ^ 2 * (c₁ * Real.log (k : ℝ) + 1) ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) hden1 (by nlinarith)
    have h2 : Real.log (k : ℝ) ^ 4 / (128 * (a : ℝ) ^ 2 * (c₁ * Real.log (k : ℝ) + 1) ^ 2) ≤
        (alphaThresh (k - 1) : ℝ) /
          (128 * (a : ℝ) ^ 2 * (c₁ * Real.log (k : ℝ) + 1) ^ 2) :=
      div_le_div_of_nonneg_right hlog4 hden1.le
    rw [show -(alphaThresh (k - 1) : ℝ) * (ζ⁻¹) ^ 2 / (128 * rStar μ₁ μ₂ ^ 2) =
        -((alphaThresh (k - 1) : ℝ) * (ζ⁻¹) ^ 2 / (128 * rStar μ₁ μ₂ ^ 2)) by ring,
      neg_le_neg_iff, heq1, heq2]
    exact h1.trans h2
  have hrpow : (k : ℝ) ^ (-(Real.log (k : ℝ) / (512 * (a : ℝ) ^ 2 * c₁ ^ 2))) =
      Real.exp (-(Real.log (k : ℝ) ^ 2 / (512 * (a : ℝ) ^ 2 * c₁ ^ 2))) := by
    rw [Real.rpow_def_of_pos hk_pos]
    congr 1
    ring
  rw [hrpow]
  exact hmono.trans (hsub.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le)
    (by positivity)))

end Papers.arxiv_2609_06881
end
