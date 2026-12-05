module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim V. Churilov, "Predictive Holonomy and
   Minimal Completion of Coarse Dynamics", arXiv:2610.13951 (v1),
   https://arxiv.org/abs/2610.13951v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FDivergence.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import TauCeti.InformationTheory.KullbackLeibler.Basic
public import TauCeti.Probability.Kernel.PMF

import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous

/-!
# Operational State and Predictive Holonomy

This module formalizes Section 2 of *Predictive Holonomy and Minimal Completion of Coarse Dynamics*
(`arXiv:2610.13951v1`), covering counterfactual predictive equivalence, the canonical predictive
state quotient (`thm:canonical-state`), predictive holonomy between composite channels
(`eq:holonomy`), its finite-dimensional matrix specialization, and an explicit non-memoryless
non-vacuity witness on `Bool`.

## Main declarations

* `Papers.arxiv_2610_13951.History`, `History.snoc`: discrete-time action-observation histories.
* `Papers.arxiv_2610_13951.ControlledProcess`, `ControlledProcess.interventPMF`,
  `ControlledProcess.interventProb`, `ControlledProcess.policyHistoryPMF`,
  `ControlledProcess.IsAdmissible`, `ControlledProcess.isAdmissible_iff_exists_policy`:
  controlled stochastic processes, interventional test laws, policy-induced trajectory laws, and
  history admissibility.
* `Papers.arxiv_2610_13951.AdmissibleHistory`, `ControlledProcess.PredictiveEquiv`,
  `Papers.arxiv_2610_13951.predictiveSetoid`, `Papers.arxiv_2610_13951.PredictiveState`:
  counterfactual predictive equivalence and the canonical predictive state space.
* `Papers.arxiv_2610_13951.stateInterventPMF`,
  `Papers.arxiv_2610_13951.canonicalState_sufficient`,
  `Papers.arxiv_2610_13951.canonicalStateUpdate`,
  `Papers.arxiv_2610_13951.canonicalState_minimal`,
  `Papers.arxiv_2610_13951.canonical_state`: sufficiency, recursive update, and minimality of the
  counterfactual predictive state quotient.
* `Papers.arxiv_2610_13951.predictiveHolonomy`,
  `Papers.arxiv_2610_13951.predictiveHolonomy_klDiv_eq_zero_iff`,
  `Papers.arxiv_2610_13951.matrixPredictiveHolonomy`: predictive holonomy between Markov kernels
  and between finite column-stochastic matrices.
* `Papers.arxiv_2610_13951.operationalState_witness_bool`: explicit non-memoryless `Bool`
  witness exercising equivalence, inequivalence, recursive state updates, and nonzero KL holonomy.

## Source correspondence

* `main.tex` (Section 2, lines 131-198):
  `\label{eq:counterfactual-equivalence}`;
  finite-vector divergence form from Section 6 (lines 611-618, 728, 762, 799).

## Formalization Notes

None.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix Topology

namespace Papers.arxiv_2610_13951

/-! ### Histories and controlled stochastic processes -/

section HistoriesAndProcesses

/-- A finite discrete-time history `h_t = (o_0, a_0, o_1, ..., a_{t-1}, o_t)` consisting of an
initial observation `o0` and a list `tail` of subsequent `(action, observation)` pairs. -/
@[ext]
structure History (Act Obs : Type*) where
  /-- Initial observation `o_0`. -/
  o0 : Obs
  /-- Sequence of action-observation steps `(a_0, o_1), ..., (a_{t-1}, o_t)`. -/
  tail : List (Act × Obs)

namespace History

variable {Act Obs : Type*}

/-- Append one action-observation step `(a, o)` to the end of a history `h`. -/
def snoc (h : History Act Obs) (a : Act) (o : Obs) : History Act Obs :=
  ⟨h.o0, h.tail ++ [(a, o)]⟩

/-- Definitional unfolding of `History.snoc`. -/
theorem snoc_def (h : History Act Obs) (a : Act) (o : Obs) :
    h.snoc a o = ⟨h.o0, h.tail ++ [(a, o)]⟩ := by rfl

/-- Appending a step preserves the initial observation `o0`. -/
@[simp, grind =]
theorem snoc_o0 (h : History Act Obs) (a : Act) (o : Obs) : (h.snoc a o).o0 = h.o0 := by rfl

/-- Appending a step appends `(a, o)` to `tail`. -/
@[simp, grind =]
theorem snoc_tail (h : History Act Obs) (a : Act) (o : Obs) :
    (h.snoc a o).tail = h.tail ++ [(a, o)] := by rfl

/-- Appending a step increases the tail length by `1`. -/
@[grind =]
theorem snoc_tail_length (h : History Act Obs) (a : Act) (o : Obs) :
    (h.snoc a o).tail.length = h.tail.length + 1 := by simp

/-- Injectivity of `History.snoc`. -/
@[simp]
theorem snoc_inj {h₁ h₂ : History Act Obs} {a₁ a₂ : Act} {o₁ o₂ : Obs} :
    h₁.snoc a₁ o₁ = h₂.snoc a₂ o₂ ↔ h₁ = h₂ ∧ a₁ = a₂ ∧ o₁ = o₂ := by
  constructor
  · intro h
    have ho0 : h₁.o0 = h₂.o0 := by simpa using congrArg History.o0 h
    have htail : h₁.tail ++ [(a₁, o₁)] = h₂.tail ++ [(a₂, o₂)] := by
      simpa using congrArg History.tail h
    obtain ⟨ht, hp⟩ := List.append_inj' htail (by simp)
    cases hp
    exact ⟨History.ext ho0 ht, rfl, rfl⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

/-- An extended history `h.snoc a o` is never equal to a zero-step history `⟨o0, []⟩`. -/
@[simp]
theorem snoc_ne_nil (h : History Act Obs) (a : Act) (o o0 : Obs) :
    h.snoc a o ≠ ⟨o0, []⟩ := by
  intro heq
  have hlen := congrArg (fun x : History Act Obs => x.tail.length) heq
  simp at hlen

/-- Snoc-induction principle for `History Act Obs`. -/
theorem snoc_induction {motive : History Act Obs → Prop}
    (init : ∀ o0 : Obs, motive ⟨o0, []⟩)
    (snoc : ∀ (h : History Act Obs) (a : Act) (o : Obs), motive h → motive (h.snoc a o))
    (h : History Act Obs) : motive h := by
  rcases h with ⟨o0, t⟩
  induction t using List.reverseRecOn with
  | nil => exact init o0
  | append_singleton t p ih => exact snoc ⟨o0, t⟩ p.1 p.2 ih

end History

/-- A discrete-time controlled stochastic process on action type `Act` and observation type `Obs`,
specified by an initial observation distribution `init` and a one-step observation law
`step h a` conditioned on past history `h` and intervened action `a`. -/
@[ext]
structure ControlledProcess (Act Obs : Type*) where
  /-- Initial observation probability mass function. -/
  init : PMF Obs
  /-- One-step interventional observation probability mass function given history and action. -/
  step : History Act Obs → Act → PMF Obs

namespace ControlledProcess

variable {Act Obs : Type*}

private lemma pmf_bind_eq_bind_of_forall_mem_support {α β : Type*} (p : PMF α)
    {f g : α → PMF β} (hfg : ∀ x ∈ p.support, f x = g x) : p.bind f = p.bind g := by
  ext y
  simp only [PMF.bind_apply]
  refine tsum_congr fun x => ?_
  by_cases hx : p x = 0
  · simp [hx]
  · rw [hfg x ((p.mem_support_iff x).mpr hx)]

/-- Finite-horizon interventional observation distribution `Pr(O = . | h, do(A = as))` induced
from history `h` by forcing the finite action sequence `as`. -/
noncomputable def interventPMF (P : ControlledProcess Act Obs) :
    History Act Obs → List Act → PMF (List Obs)
  | _, [] => PMF.pure []
  | h, a :: as => (P.step h a).bind fun o => (P.interventPMF (h.snoc a o) as).map (o :: ·)

/-- Empty future action strings yield the empty observation string with probability `1`. -/
@[simp, grind =]
theorem interventPMF_nil (P : ControlledProcess Act Obs) (h : History Act Obs) :
    P.interventPMF h [] = PMF.pure [] := by rfl

/-- One-step chain decomposition of `ControlledProcess.interventPMF` on `a :: as`. -/
theorem interventPMF_cons (P : ControlledProcess Act Obs) (h : History Act Obs)
    (a : Act) (as : List Act) :
    P.interventPMF h (a :: as) =
      (P.step h a).bind fun o => (P.interventPMF (h.snoc a o) as).map (o :: ·) := by rfl

/-- Scalar interventional test probability `Pr(O = os | h, do(A = as))` in `ℝ≥0∞`. -/
noncomputable def interventProb (P : ControlledProcess Act Obs) (h : History Act Obs)
    (as : List Act) (os : List Obs) : ℝ≥0∞ :=
  (P.interventPMF h as) os

/-- Definitional unfolding of `ControlledProcess.interventProb`. -/
theorem interventProb_def (P : ControlledProcess Act Obs) (h : History Act Obs)
    (as : List Act) (os : List Obs) :
    P.interventProb h as os = (P.interventPMF h as) os := by rfl

/-- Interventional probability of the empty observation string under empty intervention is `1`. -/
@[simp, grind =]
theorem interventProb_nil_nil (P : ControlledProcess Act Obs) (h : History Act Obs) :
    P.interventProb h [] [] = 1 := by
  simp [interventProb_def]

/-- Empty interventions assign probability `0` to nonempty observation strings. -/
@[simp, grind =]
theorem interventProb_nil_cons (P : ControlledProcess Act Obs) (h : History Act Obs)
    (o : Obs) (os : List Obs) :
    P.interventProb h [] (o :: os) = 0 := by
  simp [interventProb_def]

/-- Nonempty interventions assign probability `0` to the empty observation string. -/
@[simp, grind =]
theorem interventProb_cons_nil (P : ControlledProcess Act Obs) (h : History Act Obs)
    (a : Act) (as : List Act) :
    P.interventProb h (a :: as) [] = 0 := by
  simp [interventProb_def, interventPMF_cons]

/-- Chain-rule factorization of `interventProb` along `a :: as` and `o :: os`. -/
@[simp, grind =]
theorem interventProb_cons_cons (P : ControlledProcess Act Obs) (h : History Act Obs)
    (a : Act) (as : List Act) (o : Obs) (os : List Obs) :
    P.interventProb h (a :: as) (o :: os) =
      P.step h a o * P.interventProb (h.snoc a o) as os := by
  classical
  rw [interventProb_def, interventPMF_cons, PMF.bind_apply]
  have hinner : ∀ o' : Obs,
      ((P.interventPMF (h.snoc a o') as).map (o' :: ·)) (o :: os) =
        if o' = o then P.interventProb (h.snoc a o) as os else 0 := by
    intro o'
    rw [PMF.map_apply]
    by_cases ho : o' = o
    · subst ho
      simp only [↓reduceIte, List.cons.injEq, true_and, interventProb_def]
      refine (tsum_congr fun os' => ?_).trans
        (tsum_ite_eq os fun os' => P.interventProb (h.snoc a o') as os')
      by_cases hos : os' = os <;> simp [hos, Ne.symm, interventProb_def]
    · simp only [ho, Ne.symm ho, ↓reduceIte, List.cons.injEq, false_and]
      exact tsum_zero
  simp_rw [hinner]
  refine (tsum_congr fun o' => ?_).trans
    (tsum_ite_eq o fun o' => P.step h a o' * P.interventProb (h.snoc a o') as os)
  by_cases ho : o' = o <;> simp [ho]

/-- Single-step interventional probability `Pr([o] | h, do([a]))` equals `P.step h a o`. -/
@[grind =]
theorem interventProb_singleton (P : ControlledProcess Act Obs) (h : History Act Obs)
    (a : Act) (o : Obs) :
    P.interventProb h [a] [o] = P.step h a o := by
  simp

/-- Incompatible observation and action string lengths have interventional probability `0`. -/
theorem interventProb_eq_zero_of_length_ne (P : ControlledProcess Act Obs)
    (h : History Act Obs) {as : List Act} {os : List Obs} (hlen : os.length ≠ as.length) :
    P.interventProb h as os = 0 := by
  induction as generalizing h os with
  | nil =>
      cases os with
      | nil => exact absurd rfl hlen
      | cons o os' => simp
  | cons a as ih =>
      cases os with
      | nil => simp
      | cons o os' =>
          have hlen' : os'.length ≠ as.length := by simpa using hlen
          rw [interventProb_cons_cons, ih (h.snoc a o) hlen', mul_zero]

/-- Distribution over length-`t` histories generated by closed-loop execution of stochastic policy
`π : History Act Obs → PMF Act` on process `P`. -/
noncomputable def policyHistoryPMF (P : ControlledProcess Act Obs)
    (π : History Act Obs → PMF Act) : ℕ → PMF (History Act Obs)
  | 0 => P.init.map fun o => ⟨o, []⟩
  | t + 1 =>
      (P.policyHistoryPMF π t).bind fun h =>
        (π h).bind fun a => (P.step h a).map (h.snoc a)

/-- Horizon-`0` history distribution generated by policy `π`. -/
@[simp, grind =]
theorem policyHistoryPMF_zero (P : ControlledProcess Act Obs)
    (π : History Act Obs → PMF Act) :
    P.policyHistoryPMF π 0 = P.init.map fun o => ⟨o, []⟩ := by rfl

/-- Inductive step of the closed-loop policy history distribution at horizon `t + 1`. -/
theorem policyHistoryPMF_succ (P : ControlledProcess Act Obs)
    (π : History Act Obs → PMF Act) (t : ℕ) :
    P.policyHistoryPMF π (t + 1) =
      (P.policyHistoryPMF π t).bind fun h =>
        (π h).bind fun a => (P.step h a).map (h.snoc a) := by rfl

/-- Evaluation of `policyHistoryPMF π 0` at a zero-step history `⟨o0, []⟩`. -/
@[grind =]
theorem policyHistoryPMF_zero_mk_nil (P : ControlledProcess Act Obs)
    (π : History Act Obs → PMF Act) (o0 : Obs) :
    P.policyHistoryPMF π 0 ⟨o0, []⟩ = P.init o0 := by
  classical
  rw [policyHistoryPMF_zero, PMF.map_apply]
  refine (tsum_congr fun o => ?_).trans (tsum_ite_eq o0 fun o => P.init o)
  by_cases ho : o = o0 <;> simp [ho, Ne.symm]

/-- Exact probability factorization of `policyHistoryPMF π (t + 1)` at `h.snoc a o`. -/
@[simp, grind =]
theorem policyHistoryPMF_succ_snoc (P : ControlledProcess Act Obs)
    (π : History Act Obs → PMF Act) (t : ℕ) (h : History Act Obs) (a : Act) (o : Obs) :
    P.policyHistoryPMF π (t + 1) (h.snoc a o) =
      P.policyHistoryPMF π t h * (π h a * P.step h a o) := by
  classical
  rw [policyHistoryPMF_succ, PMF.bind_apply]
  have hinner₁ : ∀ (h' : History Act Obs) (a' : Act),
      ((P.step h' a').map (h'.snoc a')) (h.snoc a o) =
        if h' = h ∧ a' = a then P.step h a o else 0 := by
    intro h' a'
    rw [PMF.map_apply]
    by_cases hha : h' = h ∧ a' = a
    · rcases hha with ⟨rfl, rfl⟩
      simp only [↓reduceIte, History.snoc_inj, true_and]
      refine (tsum_congr fun o' => ?_).trans (tsum_ite_eq o fun o' => P.step h' a' o')
      by_cases ho : o' = o <;> simp [ho, Ne.symm]
    · rw [ite_eq_right hha]
      refine tsum_eq_zero_iff.mpr fun o' => ?_
      have hne : h.snoc a o ≠ h'.snoc a' o' := by
        intro heq
        rw [History.snoc_inj] at heq
        exact hha ⟨heq.1.symm, heq.2.1.symm⟩
      simp [hne]
  have hinner₂ : ∀ h' : History Act Obs,
      ((π h').bind fun a' => (P.step h' a').map (h'.snoc a')) (h.snoc a o) =
        if h' = h then π h a * P.step h a o else 0 := by
    intro h'
    rw [PMF.bind_apply]
    simp_rw [hinner₁]
    by_cases hh : h' = h
    · subst hh
      simp only [↓reduceIte, true_and]
      refine (tsum_congr fun a' => ?_).trans (tsum_ite_eq a fun a' => π h' a' * P.step h' a' o)
      by_cases ha : a' = a <;> simp [ha]
    · simp [hh]
  simp_rw [hinner₂]
  refine (tsum_congr fun h' => ?_).trans
    (tsum_ite_eq h fun h' => P.policyHistoryPMF π t h' * (π h' a * P.step h' a o))
  by_cases hh : h' = h <;> simp [hh]

private lemma length_eq_of_mem_support_policyHistoryPMF (P : ControlledProcess Act Obs)
    (π : History Act Obs → PMF Act) :
    ∀ {t : ℕ} {h : History Act Obs}, h ∈ (P.policyHistoryPMF π t).support → h.tail.length = t
  | 0, h, hh => by
      rw [policyHistoryPMF_zero, PMF.mem_support_map_iff] at hh
      obtain ⟨o, _, rfl⟩ := hh
      rfl
  | t + 1, h, hh => by
      rw [policyHistoryPMF_succ, PMF.mem_support_bind_iff] at hh
      obtain ⟨h', hh', ha⟩ := hh
      rw [PMF.mem_support_bind_iff] at ha
      obtain ⟨a, _, ho⟩ := ha
      rw [PMF.mem_support_map_iff] at ho
      obtain ⟨o, _, rfl⟩ := ho
      rw [History.snoc_tail_length, length_eq_of_mem_support_policyHistoryPMF P π hh']

private lemma policyHistoryPMF_eq_of_lt (P : ControlledProcess Act Obs)
    {π₁ π₂ : History Act Obs → PMF Act} :
    ∀ {t : ℕ}, (∀ x : History Act Obs, x.tail.length < t → π₁ x = π₂ x) →
      P.policyHistoryPMF π₁ t = P.policyHistoryPMF π₂ t
  | 0, _ => rfl
  | t + 1, hπ => by
      have ht : P.policyHistoryPMF π₁ t = P.policyHistoryPMF π₂ t :=
        policyHistoryPMF_eq_of_lt P fun x hx => hπ x (Nat.lt_succ_of_lt hx)
      rw [policyHistoryPMF_succ, policyHistoryPMF_succ, ht]
      refine pmf_bind_eq_bind_of_forall_mem_support _ fun x hx => ?_
      have hxlen : x.tail.length = t := by
        rw [← ht] at hx
        exact length_eq_of_mem_support_policyHistoryPMF P π₁ hx
      rw [hπ x (hxlen ▸ Nat.lt_succ_self t)]

/-- Inductive characterization of admissible histories: initial histories `⟨o0, []⟩` are admissible
when `0 < P.init o0`, and extensions `h.snoc a o` are admissible when `h` is admissible and
`0 < P.step h a o`. -/
inductive IsAdmissible (P : ControlledProcess Act Obs) : History Act Obs → Prop
  | init (o0 : Obs) (ho : 0 < P.init o0) : P.IsAdmissible ⟨o0, []⟩
  | snoc {h : History Act Obs} {a : Act} {o : Obs} :
      P.IsAdmissible h → 0 < P.step h a o → P.IsAdmissible (h.snoc a o)

/-- A history with empty tail is admissible if and only if its initial observation has positive
initial probability. -/
theorem isAdmissible_of_tail_eq_nil (P : ControlledProcess Act Obs)
    {h : History Act Obs} (ht : h.tail = []) :
    P.IsAdmissible h ↔ 0 < P.init h.o0 := by
  constructor
  · intro hadm
    cases hadm with
    | init o0 ho => exact ho
    | snoc _ _ =>
        rename_i h' a o
        have hlen := congrArg List.length ht
        simp at hlen
  · intro ho
    rcases h with ⟨o0, t⟩
    dsimp only at ht ho
    subst ht
    exact IsAdmissible.init o0 ho

/-- A zero-step history `⟨o0, []⟩` is admissible iff `0 < P.init o0`. -/
@[simp, grind =]
theorem isAdmissible_mk_nil (P : ControlledProcess Act Obs) (o0 : Obs) :
    P.IsAdmissible ⟨o0, []⟩ ↔ 0 < P.init o0 :=
  P.isAdmissible_of_tail_eq_nil rfl

/-- An extended history `h.snoc a o` is admissible iff `h` is admissible and `0 < P.step h a o`. -/
@[simp, grind =]
theorem isAdmissible_snoc_iff (P : ControlledProcess Act Obs) (h : History Act Obs)
    (a : Act) (o : Obs) :
    P.IsAdmissible (h.snoc a o) ↔ P.IsAdmissible h ∧ 0 < P.step h a o := by
  constructor
  · suffices ∀ h', P.IsAdmissible h' → h' = h.snoc a o → P.IsAdmissible h ∧ 0 < P.step h a o from
      fun hadm => this (h.snoc a o) hadm rfl
    intro h' hadm heq
    cases hadm with
    | init o0 _ =>
        exact absurd (congrArg (fun x : History Act Obs => x.tail.length) heq) (by simp)
    | snoc hh hs =>
        rw [History.snoc_inj] at heq
        rcases heq with ⟨rfl, rfl, rfl⟩
        exact ⟨hh, hs⟩
  · rintro ⟨hh, hs⟩
    exact hh.snoc hs

private lemma isAdmissible_of_policyHistoryPMF_pos (P : ControlledProcess Act Obs) :
    ∀ (t : ℕ) (h : History Act Obs) (π : History Act Obs → PMF Act),
      0 < P.policyHistoryPMF π t h → P.IsAdmissible h
  | 0, h, π, hpos => by
      rw [PMF.apply_pos_iff, policyHistoryPMF_zero, PMF.mem_support_map_iff] at hpos
      obtain ⟨o, ho, rfl⟩ := hpos
      exact IsAdmissible.init o ((P.init.apply_pos_iff o).mpr ho)
  | t + 1, h, π, hpos => by
      rw [PMF.apply_pos_iff, policyHistoryPMF_succ, PMF.mem_support_bind_iff] at hpos
      obtain ⟨h', hh', ha⟩ := hpos
      rw [PMF.mem_support_bind_iff] at ha
      obtain ⟨a, _, ho⟩ := ha
      rw [PMF.mem_support_map_iff] at ho
      obtain ⟨o, ho_pos, rfl⟩ := ho
      have hadm' :=
        isAdmissible_of_policyHistoryPMF_pos P t h' π ((PMF.apply_pos_iff _ h').mpr hh')
      exact hadm'.snoc ((P.step h' a).apply_pos_iff o |>.mpr ho_pos)

/-- Equivalence between recursive history admissibility and having positive probability under at
least one policy `π : History Act Obs → PMF Act`. -/
theorem isAdmissible_iff_exists_policy [Nonempty Act] (P : ControlledProcess Act Obs)
    (h : History Act Obs) :
    P.IsAdmissible h ↔
      ∃ π : History Act Obs → PMF Act, 0 < P.policyHistoryPMF π h.tail.length h := by
  classical
  constructor
  · intro hadm
    induction hadm with
    | init o0 ho =>
        refine ⟨fun _ => PMF.pure (Classical.arbitrary Act), ?_⟩
        simpa using ho
    | snoc hh hs ih =>
        rename_i h' a o
        obtain ⟨π', hπ'⟩ := ih
        let π : History Act Obs → PMF Act := fun x => if x = h' then PMF.pure a else π' x
        have hlt : P.policyHistoryPMF π h'.tail.length = P.policyHistoryPMF π' h'.tail.length :=
          policyHistoryPMF_eq_of_lt P fun x hx =>
            ite_eq_right (fun heq => by subst heq; exact Nat.lt_irrefl _ hx)
        refine ⟨π, ?_⟩
        rw [History.snoc_tail_length, policyHistoryPMF_succ_snoc, hlt]
        have hπ_self : π h' a = 1 := by simp [π]
        rw [hπ_self, one_mul]
        exact ENNReal.mul_pos hπ'.ne' hs.ne'
  · rintro ⟨π, hpos⟩
    exact isAdmissible_of_policyHistoryPMF_pos P h.tail.length h π hpos

end ControlledProcess

end HistoriesAndProcesses

/-! ### Counterfactual predictive equivalence and canonical state -/

section CanonicalState

variable {Act Obs : Type*}

/-- Subtype of admissible histories of a controlled process `P`. -/
abbrev AdmissibleHistory (P : ControlledProcess Act Obs) :=
  {h : History Act Obs // P.IsAdmissible h}

/-- Every controlled process has at least one admissible zero-step history, since `P.init` has
nonempty support. -/
instance instNonemptyAdmissibleHistory (P : ControlledProcess Act Obs) :
    Nonempty (AdmissibleHistory P) := by
  obtain ⟨o0, ho0⟩ := P.init.support_nonempty
  exact ⟨⟨⟨o0, []⟩, ControlledProcess.IsAdmissible.init o0 ((P.init.apply_pos_iff o0).mpr ho0)⟩⟩

namespace ControlledProcess

/-- Two admissible histories `h₁, h₂` of `P` are counterfactually predictively equivalent when
they induce identical interventional future probabilities for every finite action string `as` and
every compatible observation string `os`. -/
def PredictiveEquiv (P : ControlledProcess Act Obs) (h₁ h₂ : AdmissibleHistory P) : Prop :=
  ∀ (as : List Act) (os : List Obs),
    os.length = as.length → P.interventProb h₁.1 as os = P.interventProb h₂.1 as os

/-- Definitional unfolding of `ControlledProcess.PredictiveEquiv`. -/
theorem predictiveEquiv_def (P : ControlledProcess Act Obs) (h₁ h₂ : AdmissibleHistory P) :
    P.PredictiveEquiv h₁ h₂ ↔
      ∀ (as : List Act) (os : List Obs),
        os.length = as.length → P.interventProb h₁.1 as os = P.interventProb h₂.1 as os :=
  Iff.rfl

/-- Predictive equivalence is equivalent to equality of all interventional `PMF`s. -/
theorem predictiveEquiv_iff_interventPMF_eq (P : ControlledProcess Act Obs)
    (h₁ h₂ : AdmissibleHistory P) :
    P.PredictiveEquiv h₁ h₂ ↔ ∀ as : List Act, P.interventPMF h₁.1 as = P.interventPMF h₂.1 as := by
  constructor
  · intro heq as
    ext os
    by_cases hlen : os.length = as.length
    · exact heq as os hlen
    · rw [← interventProb_def, ← interventProb_def,
        interventProb_eq_zero_of_length_ne P h₁.1 hlen,
        interventProb_eq_zero_of_length_ne P h₂.1 hlen]
  · intro hpmf as os _
    rw [interventProb_def, interventProb_def, hpmf as]

/-- Reflexivity of counterfactual predictive equivalence. -/
theorem predictiveEquiv_refl (P : ControlledProcess Act Obs) (h : AdmissibleHistory P) :
    P.PredictiveEquiv h h := fun _ _ _ => rfl

/-- Symmetry of counterfactual predictive equivalence. -/
theorem predictiveEquiv_symm (P : ControlledProcess Act Obs) {h₁ h₂ : AdmissibleHistory P}
    (heq : P.PredictiveEquiv h₁ h₂) : P.PredictiveEquiv h₂ h₁ :=
  fun as os hlen => (heq as os hlen).symm

/-- Transitivity of counterfactual predictive equivalence. -/
theorem predictiveEquiv_trans (P : ControlledProcess Act Obs) {h₁ h₂ h₃ : AdmissibleHistory P}
    (h₁₂ : P.PredictiveEquiv h₁ h₂) (h₂₃ : P.PredictiveEquiv h₂ h₃) :
    P.PredictiveEquiv h₁ h₃ :=
  fun as os hlen => (h₁₂ as os hlen).trans (h₂₃ as os hlen)

/-- Predictively equivalent histories share the same one-step interventional observation laws. -/
theorem step_eq_of_predictiveEquiv (P : ControlledProcess Act Obs) {h₁ h₂ : AdmissibleHistory P}
    (heq : P.PredictiveEquiv h₁ h₂) (a : Act) (o : Obs) :
    P.step h₁.1 a o = P.step h₂.1 a o := by
  have h1 := heq [a] [o] rfl
  simpa using h1

end ControlledProcess

/-- Setoid of counterfactual predictive equivalence on admissible histories of `P`. -/
def predictiveSetoid (P : ControlledProcess Act Obs) : Setoid (AdmissibleHistory P) where
  r := P.PredictiveEquiv
  iseqv := ⟨P.predictiveEquiv_refl, P.predictiveEquiv_symm, P.predictiveEquiv_trans⟩

/-- The canonical counterfactual predictive state space `S_ε = H / ~`. -/
abbrev PredictiveState (P : ControlledProcess Act Obs) :=
  Quotient (predictiveSetoid P)

/-- Every controlled process has at least one canonical predictive state. -/
instance instNonemptyPredictiveState (P : ControlledProcess Act Obs) :
    Nonempty (PredictiveState P) :=
  ⟨⟦Classical.arbitrary (AdmissibleHistory P)⟧⟩

/-- Admissibility of a one-step extension `h.snoc a o` is invariant under predictive equivalence. -/
theorem isAdmissible_snoc_of_predictiveEquiv {P : ControlledProcess Act Obs}
    {h₁ h₂ : AdmissibleHistory P} (heq : P.PredictiveEquiv h₁ h₂) {a : Act} {o : Obs}
    (hh₁ : P.IsAdmissible (h₁.1.snoc a o)) : P.IsAdmissible (h₂.1.snoc a o) := by
  rw [ControlledProcess.isAdmissible_snoc_iff] at hh₁ ⊢
  refine ⟨h₂.2, ?_⟩
  rw [← P.step_eq_of_predictiveEquiv heq a o]
  exact hh₁.2

/-- Bidirectional invariance of one-step admissibility under predictive equivalence. -/
theorem isAdmissible_snoc_iff_of_predictiveEquiv {P : ControlledProcess Act Obs}
    {h₁ h₂ : AdmissibleHistory P} (heq : P.PredictiveEquiv h₁ h₂) (a : Act) (o : Obs) :
    P.IsAdmissible (h₁.1.snoc a o) ↔ P.IsAdmissible (h₂.1.snoc a o) :=
  ⟨isAdmissible_snoc_of_predictiveEquiv heq,
    isAdmissible_snoc_of_predictiveEquiv (P.predictiveEquiv_symm heq)⟩

/-- One-step extensions `(h₁.snoc a o)` and `(h₂.snoc a o)` of predictively equivalent histories
remain predictively equivalent whenever both extensions are admissible. -/
theorem predictiveEquiv_snoc {P : ControlledProcess Act Obs} {h₁ h₂ : AdmissibleHistory P}
    (heq : P.PredictiveEquiv h₁ h₂) {a : Act} {o : Obs}
    (hh₁ : P.IsAdmissible (h₁.1.snoc a o)) (hh₂ : P.IsAdmissible (h₂.1.snoc a o)) :
    P.PredictiveEquiv ⟨h₁.1.snoc a o, hh₁⟩ ⟨h₂.1.snoc a o, hh₂⟩ := by
  intro as os hlen
  have hstep_pos : 0 < P.step h₁.1 a o :=
    ((P.isAdmissible_snoc_iff h₁.1 a o).mp hh₁).2
  have hstep_eq : P.step h₁.1 a o = P.step h₂.1 a o := P.step_eq_of_predictiveEquiv heq a o
  have hjoint := heq (a :: as) (o :: os) (by simp [hlen])
  rw [ControlledProcess.interventProb_cons_cons, ControlledProcess.interventProb_cons_cons,
    ← hstep_eq] at hjoint
  exact (ENNReal.mul_right_inj hstep_pos.ne' ((P.step h₁.1 a).apply_ne_top o)).mp hjoint

/-- Well-defined interventional future distribution on `PredictiveState P`. -/
noncomputable def stateInterventPMF {P : ControlledProcess Act Obs}
    (s : PredictiveState P) (as : List Act) : PMF (List Obs) :=
  Quotient.liftOn s (fun h => P.interventPMF h.1 as) fun h₁ h₂ heq =>
    (P.predictiveEquiv_iff_interventPMF_eq h₁ h₂).mp heq as

/-- Evaluation of `stateInterventPMF` on an equivalence class `⟦h⟧`. -/
@[simp, grind =]
theorem stateInterventPMF_mk {P : ControlledProcess Act Obs}
    (h : AdmissibleHistory P) (as : List Act) :
    stateInterventPMF (⟦h⟧ : PredictiveState P) as = P.interventPMF h.1 as := by rfl

/-- Scalar interventional future probability evaluated at a predictive state `s`. -/
noncomputable def stateInterventProb {P : ControlledProcess Act Obs}
    (s : PredictiveState P) (as : List Act) (os : List Obs) : ℝ≥0∞ :=
  (stateInterventPMF s as) os

/-- Definitional unfolding of `stateInterventProb`. -/
theorem stateInterventProb_def {P : ControlledProcess Act Obs}
    (s : PredictiveState P) (as : List Act) (os : List Obs) :
    stateInterventProb s as os = (stateInterventPMF s as) os := by rfl

/-- Evaluation of `stateInterventProb` on an equivalence class `⟦h⟧`. -/
@[simp, grind =]
theorem stateInterventProb_mk {P : ControlledProcess Act Obs}
    (h : AdmissibleHistory P) (as : List Act) (os : List Obs) :
    stateInterventProb (⟦h⟧ : PredictiveState P) as os = P.interventProb h.1 as os := by rfl

/-- **Canonical predictive state, part (i) (Predictive sufficiency)**: `PredictiveState P` is
predictively sufficient for every finite intervention-conditioned future. -/
theorem canonicalState_sufficient (P : ControlledProcess Act Obs) :
    ∀ (h : AdmissibleHistory P) (as : List Act),
      stateInterventPMF (⟦h⟧ : PredictiveState P) as = P.interventPMF h.1 as :=
  fun h as => stateInterventPMF_mk h as

/-- Predicate expressing that predictive state `s` admits extension by action `a` and observation
`o` (equivalently, `h.snoc a o` is admissible for any representative `h` of `s`). -/
def ControlledProcess.CanExtendState (P : ControlledProcess Act Obs)
    (s : PredictiveState P) (a : Act) (o : Obs) : Prop :=
  Quotient.liftOn s (fun h => P.IsAdmissible (h.1.snoc a o))
    fun _ _ heq => propext (isAdmissible_snoc_iff_of_predictiveEquiv heq a o)

/-- Evaluation of `CanExtendState` on a class `⟦h⟧`. -/
@[simp, grind =]
theorem canExtendState_mk (P : ControlledProcess Act Obs) (h : AdmissibleHistory P)
    (a : Act) (o : Obs) :
    P.CanExtendState (⟦h⟧ : PredictiveState P) a o ↔ P.IsAdmissible (h.1.snoc a o) := by
  exact Iff.rfl

/-- Well-defined recursive state update `([h], a, o) ↦ [hao]` whenever `hao` is admissible. -/
noncomputable def canonicalStateUpdate {P : ControlledProcess Act Obs}
    (s : PredictiveState P) (a : Act) (o : Obs) (hs : P.CanExtendState s a o) :
    PredictiveState P :=
  Quotient.hrecOn (motive := fun q => P.CanExtendState q a o → PredictiveState P) s
    (fun h hh => (⟦⟨h.1.snoc a o, hh⟩⟧ : PredictiveState P))
    (fun h₁ h₂ heq => by
      have hprop : P.CanExtendState (⟦h₁⟧ : PredictiveState P) a o =
          P.CanExtendState (⟦h₂⟧ : PredictiveState P) a o :=
        congrArg (fun q => P.CanExtendState q a o) (Quotient.sound heq)
      exact Function.hfunext hprop fun hh₁ hh₂ _ =>
        heq_of_eq (Quotient.sound (predictiveEquiv_snoc heq hh₁ hh₂)))
    hs

/-- Recursive update equation on equivalence classes: `([h], a, o) ↦ [h.snoc a o]`. -/
@[simp, grind =]
theorem canonicalStateUpdate_mk {P : ControlledProcess Act Obs} (h : AdmissibleHistory P)
    (a : Act) (o : Obs) (hh : P.IsAdmissible (h.1.snoc a o)) :
    canonicalStateUpdate (⟦h⟧ : PredictiveState P) a o ((canExtendState_mk P h a o).mpr hh) =
      (⟦⟨h.1.snoc a o, hh⟩⟧ : PredictiveState P) := by rfl

/-- **Canonical predictive state, part (iii) (Minimality)**: any representation `φ` of admissible
histories that determines all finite intervention-conditioned future probabilities factors through
`PredictiveState P`. -/
theorem canonicalState_minimal {Q : Type*} (P : ControlledProcess Act Obs)
    (φ : AdmissibleHistory P → Q)
    (hφ : ∀ h₁ h₂, φ h₁ = φ h₂ →
      ∀ (as : List Act) (os : List Obs),
        os.length = as.length → P.interventProb h₁.1 as os = P.interventProb h₂.1 as os) :
    ∃ g : Q → PredictiveState P,
      ∀ h : AdmissibleHistory P, (⟦h⟧ : PredictiveState P) = g (φ h) := by
  classical
  let h0 : AdmissibleHistory P := Classical.arbitrary (AdmissibleHistory P)
  refine ⟨fun q => if hq : ∃ h : AdmissibleHistory P, φ h = q then ⟦hq.choose⟧ else ⟦h0⟧, ?_⟩
  intro h
  dsimp only
  split_ifs with hq
  · exact Quotient.sound (hφ h hq.choose hq.choose_spec.symm)
  · exact absurd ⟨h, rfl⟩ hq

/-- **Canonical predictive state**: `PredictiveState P` is predictively sufficient for all finite
interventional futures, admits a well-defined recursive update `([h], a, o) ↦ [h.snoc a o]` on
admissible extensions, and is minimal among all exact counterfactual representations. -/
theorem canonical_state.{u, v, w} {Act : Type u} {Obs : Type v}
    (P : ControlledProcess Act Obs) :
    (∀ (h : AdmissibleHistory P) (as : List Act),
        stateInterventPMF (⟦h⟧ : PredictiveState P) as = P.interventPMF h.1 as) ∧
      (∀ (h : AdmissibleHistory P) (a : Act) (o : Obs) (hh : P.IsAdmissible (h.1.snoc a o)),
        canonicalStateUpdate (⟦h⟧ : PredictiveState P) a o ((canExtendState_mk P h a o).mpr hh) =
          (⟦⟨h.1.snoc a o, hh⟩⟧ : PredictiveState P)) ∧
      (∀ {Q : Type w} (φ : AdmissibleHistory P → Q),
        (∀ h₁ h₂, φ h₁ = φ h₂ → ∀ (as : List Act) (os : List Obs),
          os.length = as.length → P.interventProb h₁.1 as os = P.interventProb h₂.1 as os) →
        ∃ g : Q → PredictiveState P, ∀ h : AdmissibleHistory P,
          (⟦h⟧ : PredictiveState P) = g (φ h)) :=
  ⟨canonicalState_sufficient P, fun h a o hh => canonicalStateUpdate_mk h a o hh,
    fun φ hφ => canonicalState_minimal P φ hφ⟩

/-- A state description `φ : AdmissibleHistory P → Q` is **dynamically complete** over the
operational domain of `P` if `φ h` suffices to determine the future observation distribution under
every finite action intervention (`main.tex` Section 10, Principle: Predictive state completion). -/
def ControlledProcess.IsDynamicallyComplete {Q : Type*} (P : ControlledProcess Act Obs)
    (φ : AdmissibleHistory P → Q) : Prop :=
  ∃ ψ : Q → List Act → PMF (List Obs),
    ∀ (h : AdmissibleHistory P) (as : List Act), ψ (φ h) as = P.interventPMF h.1 as

/-- Definitional unfolding of `ControlledProcess.IsDynamicallyComplete`. -/
theorem ControlledProcess.isDynamicallyComplete_def {Q : Type*} (P : ControlledProcess Act Obs)
    (φ : AdmissibleHistory P → Q) :
    P.IsDynamicallyComplete φ ↔
      ∃ ψ : Q → List Act → PMF (List Obs),
        ∀ (h : AdmissibleHistory P) (as : List Act), ψ (φ h) as = P.interventPMF h.1 as :=
  Iff.rfl

/-- Characterization of dynamic completeness via factorization through `PredictiveState P`. -/
theorem isDynamicallyComplete_iff_factors {Q : Type*} (P : ControlledProcess Act Obs)
    (φ : AdmissibleHistory P → Q) :
    P.IsDynamicallyComplete φ ↔
      ∃ g : Q → PredictiveState P, ∀ h : AdmissibleHistory P,
        (⟦h⟧ : PredictiveState P) = g (φ h) := by
  constructor
  · rintro ⟨ψ, hψ⟩
    refine canonicalState_minimal P φ fun h₁ h₂ hφ as os _ => ?_
    rw [ControlledProcess.interventProb_def, ControlledProcess.interventProb_def,
      ← hψ h₁ as, ← hψ h₂ as, hφ]
  · rintro ⟨g, hg⟩
    exact ⟨fun q as => stateInterventPMF (g q) as, fun h as => by
      dsimp only
      rw [← hg h, stateInterventPMF_mk]⟩

/-- **Principle (Predictive state completion)**:
1. The canonical quotient projection `h ↦ (⟦h⟧ : PredictiveState P)` is dynamically complete.
2. An arbitrary description `φ : AdmissibleHistory P → Q` is dynamically complete if and only if
   its level sets refine counterfactual predictive equivalence (equivalently, `PredictiveState P`
   factors through `φ`).
3. Coordinate choices inside any minimal dynamically complete extension carry no independent
   operational meaning: any two surjective minimal dynamically complete descriptions `φ₁` and `φ₂`
   are intertwined by a canonical bijection `e : Q₁ ≃ Q₂` satisfying `e (φ₁ h) = φ₂ h`. -/
theorem predictiveStateCompletion_principle.{u, v, w} {Act : Type u} {Obs : Type v}
    (P : ControlledProcess Act Obs) :
    P.IsDynamicallyComplete (Quotient.mk (predictiveSetoid P)) ∧
      (∀ {Q : Type w} (φ : AdmissibleHistory P → Q),
        P.IsDynamicallyComplete φ ↔
          ∃ g : Q → PredictiveState P, ∀ h : AdmissibleHistory P,
            (⟦h⟧ : PredictiveState P) = g (φ h)) ∧
      (∀ {Q₁ Q₂ : Type w} (φ₁ : AdmissibleHistory P → Q₁) (φ₂ : AdmissibleHistory P → Q₂),
        Function.Surjective φ₁ → Function.Surjective φ₂ →
        (∀ h h', φ₁ h = φ₁ h' ↔ P.PredictiveEquiv h h') →
        (∀ h h', φ₂ h = φ₂ h' ↔ P.PredictiveEquiv h h') →
        ∃ e : Q₁ ≃ Q₂, ∀ h : AdmissibleHistory P, e (φ₁ h) = φ₂ h) := by
  refine ⟨⟨stateInterventPMF, canonicalState_sufficient P⟩,
    fun φ => isDynamicallyComplete_iff_factors P φ, ?_⟩
  intro Q₁ Q₂ φ₁ φ₂ hsurj₁ hsurj₂ hiff₁ hiff₂
  let f₁ : PredictiveState P → Q₁ :=
    Quotient.lift φ₁ fun _ _ h => (hiff₁ _ _).mpr h
  let f₂ : PredictiveState P → Q₂ :=
    Quotient.lift φ₂ fun _ _ h => (hiff₂ _ _).mpr h
  have hbij₁ : Function.Bijective f₁ :=
    ⟨Quotient.ind₂ fun h₁ h₂ heq => Quotient.sound ((hiff₁ h₁ h₂).mp heq),
      fun q => let ⟨h, hh⟩ := hsurj₁ q; ⟨⟦h⟧, hh⟩⟩
  have hbij₂ : Function.Bijective f₂ :=
    ⟨Quotient.ind₂ fun h₁ h₂ heq => Quotient.sound ((hiff₂ h₁ h₂).mp heq),
      fun q => let ⟨h, hh⟩ := hsurj₂ q; ⟨⟦h⟧, hh⟩⟩
  let e₁ : PredictiveState P ≃ Q₁ := Equiv.ofBijective f₁ hbij₁
  let e₂ : PredictiveState P ≃ Q₂ := Equiv.ofBijective f₂ hbij₂
  refine ⟨e₁.symm.trans e₂, fun h => ?_⟩
  have he₁ : e₁ ⟦h⟧ = φ₁ h := rfl
  rw [Equiv.trans_apply, ← he₁, e₁.symm_apply_apply]
  rfl

end CanonicalState

/-! ### Predictive holonomy and finite matrix form -/

section PredictiveHolonomy

/-- Predictive holonomy `h_D(Φ₁, Φ₂; ρ) := D(Φ₁ ∘ₘ ρ ‖ Φ₂ ∘ₘ ρ)` comparing two composite Markov
channels `Φ₁, Φ₂` with the same operational endpoints at state `ρ` under divergence `D`. -/
noncomputable def predictiveHolonomy {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (D : Measure β → Measure β → ℝ≥0∞) (Φ₁ Φ₂ : ProbabilityTheory.Kernel α β)
    (ρ : Measure α) : ℝ≥0∞ :=
  D (Φ₁ ∘ₘ ρ) (Φ₂ ∘ₘ ρ)

/-- Definitional unfolding of `predictiveHolonomy`. -/
theorem predictiveHolonomy_def {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (D : Measure β → Measure β → ℝ≥0∞) (Φ₁ Φ₂ : ProbabilityTheory.Kernel α β)
    (ρ : Measure α) :
    predictiveHolonomy D Φ₁ Φ₂ ρ = D (Φ₁ ∘ₘ ρ) (Φ₂ ∘ₘ ρ) := by rfl

/-- Vanishing KL predictive holonomy characterizes exact path independence `Φ₁ ∘ₘ ρ = Φ₂ ∘ₘ ρ`. -/
theorem predictiveHolonomy_klDiv_eq_zero_iff {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (Φ₁ Φ₂ : ProbabilityTheory.Kernel α β) (ρ : Measure α)
    [IsProbabilityMeasure ρ] [IsMarkovKernel Φ₁] [IsMarkovKernel Φ₂] :
    predictiveHolonomy klDiv Φ₁ Φ₂ ρ = 0 ↔ Φ₁ ∘ₘ ρ = Φ₂ ∘ₘ ρ := by
  rw [predictiveHolonomy_def, klDiv_eq_zero_iff]

/-- Self-holonomy under any `f`-divergence with `f 1 = 0` vanishes for Markov channels. -/
@[simp, grind =]
theorem predictiveHolonomy_fDiv_self {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : ℝ → ℝ} (hf1 : f 1 = 0) (Φ : ProbabilityTheory.Kernel α β) (ρ : Measure α)
    [IsProbabilityMeasure ρ] [IsMarkovKernel Φ] :
    predictiveHolonomy (fDiv f) Φ Φ ρ = 0 := by
  rw [predictiveHolonomy_def, fDiv_self hf1]

/-- Data-processing contraction for post-composed predictive holonomy under any Csiszár
`f`-divergence. -/
theorem predictiveHolonomy_fDiv_comp_le {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (κ : ProbabilityTheory.Kernel β γ) (Φ₁ Φ₂ : ProbabilityTheory.Kernel α β) (ρ : Measure α)
    [IsProbabilityMeasure ρ] [IsMarkovKernel κ] [IsMarkovKernel Φ₁] [IsMarkovKernel Φ₂] :
    predictiveHolonomy (fDiv f) (κ ∘ₖ Φ₁) (κ ∘ₖ Φ₂) ρ ≤
      predictiveHolonomy (fDiv f) Φ₁ Φ₂ ρ := by
  rw [predictiveHolonomy_def, predictiveHolonomy_def,
    ← Measure.comp_assoc, ← Measure.comp_assoc]
  exact fDiv_comp_right_le hf hf1 (Φ₁ ∘ₘ ρ) (Φ₂ ∘ₘ ρ) κ

private lemma measure_finset_sum_apply {β ι : Type*} [MeasurableSpace β]
    (s : Finset ι) (μ : ι → Measure β) (t : Set β) :
    (∑ i ∈ s, μ i) t = ∑ i ∈ s, μ i t := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Discrete measure on a finite measurable space `β` assigning mass `ENNReal.ofReal (v b)` to
each atom `b`. -/
noncomputable def discreteMeasure {β : Type*} [Fintype β] [MeasurableSpace β]
    (v : β → ℝ) : Measure β :=
  ∑ b : β, ENNReal.ofReal (v b) • Measure.dirac b

/-- Definitional unfolding of `discreteMeasure`. -/
theorem discreteMeasure_def {β : Type*} [Fintype β] [MeasurableSpace β] (v : β → ℝ) :
    discreteMeasure v = ∑ b : β, ENNReal.ofReal (v b) • Measure.dirac b := by rfl

/-- Evaluation of `discreteMeasure` on an arbitrary set `s`. -/
theorem discreteMeasure_apply {β : Type*} [Fintype β] [MeasurableSpace β]
    (v : β → ℝ) (s : Set β) :
    discreteMeasure v s = ∑ b : β, ENNReal.ofReal (v b) * Measure.dirac b s := by
  rw [discreteMeasure_def, measure_finset_sum_apply]
  simp [smul_eq_mul]

/-- Singleton mass of `discreteMeasure v` at `b` equals `ENNReal.ofReal (v b)`. -/
@[simp, grind =]
theorem discreteMeasure_singleton {β : Type*} [Fintype β] [MeasurableSpace β]
    [MeasurableSingletonClass β] (v : β → ℝ) (b : β) :
    discreteMeasure v {b} = ENNReal.ofReal (v b) := by
  rw [discreteMeasure_apply]
  refine (Finset.sum_eq_single b (fun b' _ hb' => ?_) (fun h => absurd (Finset.mem_univ b) h)).trans
    ?_
  · rw [Measure.dirac_apply' _ (measurableSet_singleton b), Set.indicator_of_notMem, mul_zero]
    simp [hb']
  · rw [Measure.dirac_apply' _ (measurableSet_singleton b), Set.indicator_of_mem (by simp),
      Pi.one_apply, mul_one]

/-- Every discrete measure constructed from real weights on a `Fintype` is finite. -/
instance instIsFiniteMeasureDiscreteMeasure {β : Type*} [Fintype β] [MeasurableSpace β]
    (v : β → ℝ) : IsFiniteMeasure (discreteMeasure v) := by
  refine ⟨?_⟩
  rw [discreteMeasure_apply]
  simp only [Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem,
    Pi.one_apply, mul_one]
  exact ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.ofReal_lt_top

/-- A nonnegative real vector summing to `1` induces a probability measure under
`discreteMeasure`. -/
theorem isProbabilityMeasure_discreteMeasure {β : Type*} [Fintype β] [MeasurableSpace β]
    {v : β → ℝ} (hv_nn : ∀ b, 0 ≤ v b) (hv_sum : ∑ b, v b = 1) :
    IsProbabilityMeasure (discreteMeasure v) := by
  refine ⟨?_⟩
  rw [discreteMeasure_apply]
  simp only [Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem,
    Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun b _ => hv_nn b, hv_sum, ENNReal.ofReal_one]

/-- Finite-dimensional matrix predictive holonomy `D(discreteMeasure (A *ᵥ q) ‖ discreteMeasure
(B *ᵥ q))` for column-stochastic matrices `A, B : Matrix β α ℝ` acting on probability vectors
`q : α → ℝ`. -/
noncomputable def matrixPredictiveHolonomy {α β : Type*} [Fintype α] [Fintype β]
    [MeasurableSpace β] (D : Measure β → Measure β → ℝ≥0∞)
    (A B : Matrix β α ℝ) (q : α → ℝ) : ℝ≥0∞ :=
  D (discreteMeasure (A *ᵥ q)) (discreteMeasure (B *ᵥ q))

/-- Definitional unfolding of `matrixPredictiveHolonomy`. -/
theorem matrixPredictiveHolonomy_def {α β : Type*} [Fintype α] [Fintype β]
    [MeasurableSpace β] (D : Measure β → Measure β → ℝ≥0∞)
    (A B : Matrix β α ℝ) (q : α → ℝ) :
    matrixPredictiveHolonomy D A B q = D (discreteMeasure (A *ᵥ q)) (discreteMeasure (B *ᵥ q)) := by
  rfl

/-- Markov kernel associated with a column-stochastic real matrix `A : Matrix β α ℝ`. -/
noncomputable def colStochasticKernel {α β : Type*} [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β]
    (A : Matrix β α ℝ) (hA_nn : ∀ i j, 0 ≤ A i j) (hA_col : ∀ j, ∑ i, A i j = 1) :
    ProbabilityTheory.Kernel α β :=
  Kernel.ofPMF fun j =>
    PMF.ofFintype (fun i => ENNReal.ofReal (A i j)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => hA_nn i j, hA_col j, ENNReal.ofReal_one])

/-- Pushing `discreteMeasure q` forward along `colStochasticKernel A` yields
`discreteMeasure (A *ᵥ q)`. -/
theorem colStochasticKernel_comp_discreteMeasure {α β : Type*} [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    (A : Matrix β α ℝ) (hA_nn : ∀ i j, 0 ≤ A i j) (hA_col : ∀ j, ∑ i, A i j = 1)
    (q : α → ℝ) (hq_nn : ∀ j, 0 ≤ q j) :
    colStochasticKernel A hA_nn hA_col ∘ₘ discreteMeasure q = discreteMeasure (A *ᵥ q) := by
  refine Measure.ext_iff_singleton.mpr fun i => ?_
  rw [Measure.bind_apply (measurableSet_singleton i) (Kernel.aemeasurable _), lintegral_fintype,
    discreteMeasure_singleton]
  simp only [colStochasticKernel, Kernel.ofPMF_apply_singleton, PMF.ofFintype_apply,
    discreteMeasure_singleton, Matrix.mulVec, dotProduct]
  have hterm : ∀ j : α,
      ENNReal.ofReal (A i j) * ENNReal.ofReal (q j) = ENNReal.ofReal (A i j * q j) :=
    fun j => (ENNReal.ofReal_mul (hA_nn i j)).symm
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg (hA_nn i j) (hq_nn j)]

/-- For column-stochastic matrices `A, B` and a nonnegative vector `q`, `matrixPredictiveHolonomy`
coincides with kernel `predictiveHolonomy` on `discreteMeasure q`. -/
theorem matrixPredictiveHolonomy_eq_predictiveHolonomy {α β : Type*} [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    (D : Measure β → Measure β → ℝ≥0∞) (A B : Matrix β α ℝ)
    (hA_nn : ∀ i j, 0 ≤ A i j) (hA_col : ∀ j, ∑ i, A i j = 1)
    (hB_nn : ∀ i j, 0 ≤ B i j) (hB_col : ∀ j, ∑ i, B i j = 1)
    (q : α → ℝ) (hq_nn : ∀ j, 0 ≤ q j) :
    matrixPredictiveHolonomy D A B q =
      predictiveHolonomy D (colStochasticKernel A hA_nn hA_col)
        (colStochasticKernel B hB_nn hB_col) (discreteMeasure q) := by
  rw [matrixPredictiveHolonomy_def, predictiveHolonomy_def,
    colStochasticKernel_comp_discreteMeasure A hA_nn hA_col q hq_nn,
    colStochasticKernel_comp_discreteMeasure B hB_nn hB_col q hq_nn]

/-- Vanishing finite-matrix KL predictive holonomy characterizes `A *ᵥ q = B *ᵥ q` when both
pushed-forward vectors are entrywise nonnegative. -/
theorem matrixPredictiveHolonomy_klDiv_eq_zero_iff {α β : Type*} [Fintype α] [Fintype β]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    (A B : Matrix β α ℝ) (q : α → ℝ)
    (hAq_nn : ∀ i, 0 ≤ (A *ᵥ q) i) (hBq_nn : ∀ i, 0 ≤ (B *ᵥ q) i) :
    matrixPredictiveHolonomy klDiv A B q = 0 ↔ A *ᵥ q = B *ᵥ q := by
  rw [matrixPredictiveHolonomy_def, klDiv_eq_zero_iff]
  constructor
  · intro heq
    ext i
    have hi := congrArg (fun μ : Measure β => μ {i}) heq
    simp only [discreteMeasure_singleton] at hi
    exact (ENNReal.ofReal_eq_ofReal_iff (hAq_nn i) (hBq_nn i)).mp hi
  · intro heq
    rw [heq]

/-- Explicit finite-sum evaluation of `matrixPredictiveHolonomy klDiv A B q` on probability
vectors with `B *ᵥ q` strictly positive everywhere. -/
theorem matrixPredictiveHolonomy_klDiv_eq_ofReal_sum {α β : Type*} [Fintype α] [Fintype β]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    (A B : Matrix β α ℝ) (q : α → ℝ)
    (hAq_nn : ∀ i, 0 ≤ (A *ᵥ q) i) (hAq_sum : ∑ i, (A *ᵥ q) i = 1)
    (hBq_pos : ∀ i, 0 < (B *ᵥ q) i) (hBq_sum : ∑ i, (B *ᵥ q) i = 1) :
    matrixPredictiveHolonomy klDiv A B q =
      ENNReal.ofReal (∑ i, (A *ᵥ q) i * Real.log ((A *ᵥ q) i / (B *ᵥ q) i)) := by
  have hν : ∀ i : β, discreteMeasure (B *ᵥ q) {i} ≠ 0 := fun i => by
    rw [discreteMeasure_singleton]
    exact (ENNReal.ofReal_pos.mpr (hBq_pos i)).ne'
  rw [matrixPredictiveHolonomy_def, TauCeti.klDiv_eq_ofReal_sum_log_singleton hν]
  have hrealA : ∀ i, (discreteMeasure (A *ᵥ q)).real {i} = (A *ᵥ q) i := fun i => by
    rw [Measure.real, discreteMeasure_singleton, ENNReal.toReal_ofReal (hAq_nn i)]
  have hrealB : ∀ i, (discreteMeasure (B *ᵥ q)).real {i} = (B *ᵥ q) i := fun i => by
    rw [Measure.real, discreteMeasure_singleton, ENNReal.toReal_ofReal (hBq_pos i).le]
  have _ : IsProbabilityMeasure (discreteMeasure (A *ᵥ q)) :=
    isProbabilityMeasure_discreteMeasure hAq_nn hAq_sum
  have _ : IsProbabilityMeasure (discreteMeasure (B *ᵥ q)) :=
    isProbabilityMeasure_discreteMeasure (fun i => (hBq_pos i).le) hBq_sum
  simp_rw [hrealA, hrealB, probReal_univ, add_sub_cancel_right]

/-- Explicit finite-sum evaluation of `matrixPredictiveHolonomy (fDiv f) A B q` for any convex
generator `f` with `f 1 = 0` on strictly positive probability vectors `A *ᵥ q` and `B *ᵥ q`. -/
theorem matrixPredictiveHolonomy_fDiv_eq_ofReal_sum_of_pos {α β : Type*}
    [Fintype α] [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (A B : Matrix β α ℝ) (q : α → ℝ)
    (hAq_pos : ∀ i, 0 < (A *ᵥ q) i) (hAq_sum : ∑ i, (A *ᵥ q) i = 1)
    (hBq_pos : ∀ i, 0 < (B *ᵥ q) i) (hBq_sum : ∑ i, (B *ᵥ q) i = 1) :
    matrixPredictiveHolonomy (fDiv f) A B q =
      ENNReal.ofReal (∑ i, (B *ᵥ q) i * f ((A *ᵥ q) i / (B *ᵥ q) i)) := by
  let μ : Measure β := discreteMeasure (A *ᵥ q)
  let ν : Measure β := discreteMeasure (B *ᵥ q)
  have _ : IsProbabilityMeasure μ :=
    isProbabilityMeasure_discreteMeasure (fun i => (hAq_pos i).le) hAq_sum
  have _ : IsProbabilityMeasure ν :=
    isProbabilityMeasure_discreteMeasure (fun i => (hBq_pos i).le) hBq_sum
  have hν_ne : ∀ i : β, ν {i} ≠ 0 := fun i => by
    dsimp [ν]
    rw [discreteMeasure_singleton]
    exact (ENNReal.ofReal_pos.mpr (hBq_pos i)).ne'
  have hμν : μ ≪ ν := TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero hν_ne
  set a := fDivSubgrad f
  have ha : ∀ t > 0, a * (t - 1) ≤ f t := fun t ht => fDivSubgrad_spec hf hf1 ht
  rw [matrixPredictiveHolonomy_def]
  change fDiv f μ ν = _
  rw [fDiv_eq_lintegral_of_subgrad hf hf1 ha hμν, lintegral_fintype]
  have hterm : ∀ i : β,
      fDivShifted f a (μ.rnDeriv ν i).toReal * ν {i} =
        ENNReal.ofReal ((B *ᵥ q) i * (f ((A *ᵥ q) i / (B *ᵥ q) i) -
          a * ((A *ᵥ q) i / (B *ᵥ q) i - 1))) := by
    intro i
    have hrn : (μ.rnDeriv ν i).toReal = (A *ᵥ q) i / (B *ᵥ q) i := by
      rw [Measure.rnDeriv_eq_measure_singleton_div (hν_ne i) (measure_ne_top ν _),
        ENNReal.toReal_div]
      dsimp [μ, ν]
      rw [discreteMeasure_singleton, discreteMeasure_singleton,
        ENNReal.toReal_ofReal (hAq_pos i).le, ENNReal.toReal_ofReal (hBq_pos i).le]
    have hratio_pos : 0 < (A *ᵥ q) i / (B *ᵥ q) i := div_pos (hAq_pos i) (hBq_pos i)
    rw [hrn, fDivShifted_of_pos f a hratio_pos]
    dsimp [ν]
    rw [discreteMeasure_singleton, mul_comm, ← ENNReal.ofReal_mul (hBq_pos i).le]
  simp_rw [hterm]
  have hnn : ∀ i ∈ Finset.univ,
      0 ≤ (B *ᵥ q) i * (f ((A *ᵥ q) i / (B *ᵥ q) i) - a * ((A *ᵥ q) i / (B *ᵥ q) i - 1)) :=
    fun i _ => mul_nonneg (hBq_pos i).le
      (sub_nonneg.mpr (ha _ (div_pos (hAq_pos i) (hBq_pos i))))
  rw [← ENNReal.ofReal_sum_of_nonneg hnn]
  congr 1
  have hsimp : ∀ i : β,
      (B *ᵥ q) i * (f ((A *ᵥ q) i / (B *ᵥ q) i) - a * ((A *ᵥ q) i / (B *ᵥ q) i - 1)) =
        (B *ᵥ q) i * f ((A *ᵥ q) i / (B *ᵥ q) i) - a * ((A *ᵥ q) i - (B *ᵥ q) i) := by
    intro i
    have hbne : (B *ᵥ q) i ≠ 0 := (hBq_pos i).ne'
    field_simp [hbne]
  simp_rw [hsimp, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    hAq_sum, hBq_sum, sub_self, mul_zero, sub_zero]

/-- Explicit finite-sum evaluation of `matrixPredictiveHolonomy (fDiv f) A B q` for nonnegative
right-continuous convex generators `f` with `f 1 = 0`, allowing boundary zeros in `A *ᵥ q`. -/
theorem matrixPredictiveHolonomy_fDiv_eq_ofReal_sum_of_nonneg {α β : Type*}
    [Fintype α] [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (hnonneg : ∀ t > 0, 0 ≤ f t) (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    (A B : Matrix β α ℝ) (q : α → ℝ)
    (hAq_nn : ∀ i, 0 ≤ (A *ᵥ q) i) (hAq_sum : ∑ i, (A *ᵥ q) i = 1)
    (hBq_pos : ∀ i, 0 < (B *ᵥ q) i) (hBq_sum : ∑ i, (B *ᵥ q) i = 1) :
    matrixPredictiveHolonomy (fDiv f) A B q =
      ENNReal.ofReal (∑ i, (B *ᵥ q) i * f ((A *ᵥ q) i / (B *ᵥ q) i)) := by
  let μ : Measure β := discreteMeasure (A *ᵥ q)
  let ν : Measure β := discreteMeasure (B *ᵥ q)
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_discreteMeasure hAq_nn hAq_sum
  have _ : IsProbabilityMeasure ν :=
    isProbabilityMeasure_discreteMeasure (fun i => (hBq_pos i).le) hBq_sum
  have hν_ne : ∀ i : β, ν {i} ≠ 0 := fun i => by
    dsimp [ν]
    rw [discreteMeasure_singleton]
    exact (ENNReal.ofReal_pos.mpr (hBq_pos i)).ne'
  have hμν : μ ≪ ν := TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero hν_ne
  have hf_nn : ∀ t ≥ 0, 0 ≤ f t := by
    intro t ht
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · exact ge_of_tendsto hcont0 (eventually_nhdsWithin_of_forall fun x hx => hnonneg x hx)
    · exact hnonneg t ht_pos
  rw [matrixPredictiveHolonomy_def]
  change fDiv f μ ν = _
  rw [fDiv_eq_lintegral_of_nonneg hf hf1 hnonneg hcont0 hμν, lintegral_fintype]
  have hterm : ∀ i : β,
      ENNReal.ofReal (f (μ.rnDeriv ν i).toReal) * ν {i} =
        ENNReal.ofReal ((B *ᵥ q) i * f ((A *ᵥ q) i / (B *ᵥ q) i)) := by
    intro i
    have hrn : (μ.rnDeriv ν i).toReal = (A *ᵥ q) i / (B *ᵥ q) i := by
      rw [Measure.rnDeriv_eq_measure_singleton_div (hν_ne i) (measure_ne_top ν _),
        ENNReal.toReal_div]
      dsimp [μ, ν]
      rw [discreteMeasure_singleton, discreteMeasure_singleton,
        ENNReal.toReal_ofReal (hAq_nn i), ENNReal.toReal_ofReal (hBq_pos i).le]
    rw [hrn]
    dsimp [ν]
    rw [discreteMeasure_singleton, mul_comm, ← ENNReal.ofReal_mul (hBq_pos i).le]
  simp_rw [hterm]
  have hnn : ∀ i ∈ Finset.univ, 0 ≤ (B *ᵥ q) i * f ((A *ᵥ q) i / (B *ᵥ q) i) :=
    fun i _ => mul_nonneg (hBq_pos i).le (hf_nn _ (div_nonneg (hAq_nn i) (hBq_pos i).le))
  rw [← ENNReal.ofReal_sum_of_nonneg hnn]

end PredictiveHolonomy

/-! ### Non-vacuity witness on `Bool` -/

section NonVacuityWitness

private def boolHistoryParity (h : History Bool Bool) : Bool :=
  h.tail.foldl (fun acc p => xor acc p.2) h.o0

@[simp]
private lemma boolHistoryParity_mk_nil (o0 : Bool) :
    boolHistoryParity ⟨o0, []⟩ = o0 := rfl

@[simp]
private lemma boolHistoryParity_snoc (h : History Bool Bool) (a o : Bool) :
    boolHistoryParity (h.snoc a o) = xor (boolHistoryParity h) o := by
  simp [boolHistoryParity, History.snoc]

private lemma ennreal_quarter_add_three_quarters :
    (1 : ℝ≥0∞) / 4 + 3 / 4 = 1 := by
  have h1 : (1 : ℝ≥0∞) / 4 = ENNReal.ofReal (1 / 4) := by
    symm; rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  have h3 : (3 : ℝ≥0∞) / 4 = ENNReal.ofReal (3 / 4) := by
    symm; rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  rw [h1, h3, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

private noncomputable def boolBiasPMF (bias : Bool) : PMF Bool :=
  PMF.ofFintype (fun o : Bool => if o = bias then (3 : ℝ≥0∞) / 4 else 1 / 4) (by
    rw [Fintype.sum_bool]
    cases bias
    · simpa using ennreal_quarter_add_three_quarters
    · simpa [add_comm] using ennreal_quarter_add_three_quarters)

private lemma boolBiasPMF_apply (bias o : Bool) :
    boolBiasPMF bias o = if o = bias then (3 : ℝ≥0∞) / 4 else 1 / 4 := rfl

private lemma boolBiasPMF_pos (bias o : Bool) : 0 < boolBiasPMF bias o := by
  rw [boolBiasPMF_apply]
  split_ifs
  · exact ENNReal.div_pos (by norm_num) (by norm_num)
  · exact ENNReal.div_pos one_ne_zero (by norm_num)

private noncomputable def boolParityProcess : ControlledProcess Bool Bool where
  init := PMF.ofFintype (fun _ : Bool => (1 : ℝ≥0∞) / 2) (by
    rw [Fintype.sum_bool, ENNReal.add_halves])
  step h a := boolBiasPMF (xor (boolHistoryParity h) a)

private lemma boolParityProcess_isAdmissible (h : History Bool Bool) :
    boolParityProcess.IsAdmissible h := by
  induction h using History.snoc_induction with
  | init o0 =>
      rw [ControlledProcess.isAdmissible_mk_nil]
      change 0 < (1 : ℝ≥0∞) / 2
      exact ENNReal.div_pos one_ne_zero (by norm_num)
  | snoc h a o ih =>
      rw [ControlledProcess.isAdmissible_snoc_iff]
      exact ⟨ih, boolBiasPMF_pos _ o⟩

private lemma boolParityProcess_interventPMF_eq_of_parity_eq :
    ∀ (as : List Bool) {h₁ h₂ : History Bool Bool},
      boolHistoryParity h₁ = boolHistoryParity h₂ →
      boolParityProcess.interventPMF h₁ as = boolParityProcess.interventPMF h₂ as
  | [], _, _, _ => rfl
  | a :: as, h₁, h₂, hpar => by
      rw [ControlledProcess.interventPMF_cons, ControlledProcess.interventPMF_cons]
      have hstep : boolParityProcess.step h₁ a = boolParityProcess.step h₂ a := by
        simp [boolParityProcess, hpar]
      rw [hstep]
      congr 1
      funext o
      exact congrArg (PMF.map (o :: ·))
        (boolParityProcess_interventPMF_eq_of_parity_eq as
          (by simp [boolHistoryParity_snoc, hpar]))

/-- **Intended-domain non-vacuity witness**: constructs an explicit non-memoryless controlled
process `P : ControlledProcess Bool Bool` exhibiting:
1. two histories `h₂, h₄` with identical last observation `true` yet distinct one-step laws
   `P.step h₂ false ≠ P.step h₄ false` (so `P` is neither memoryless nor 1-step observation Markov);
2. two distinct admissible histories `h₁ ≠ h₂` that are predictively equivalent (`⟦h₁⟧ = ⟦h₂⟧`);
3. two admissible histories `h₁, h₃` that are predictively inequivalent (`⟦h₁⟧ ≠ ⟦h₃⟧`);
4. clean recursive update `canonicalStateUpdate ⟦h₁⟧ false true _ = ⟦h₁.snoc false true⟧ = ⟦h₃⟧`;
5. Markov channels `Φ₁, Φ₂` and finite matrices `A, B` distinguishing zero self-holonomy from
   strictly positive, finite KL holonomy (`0 < predictiveHolonomy klDiv Φ₁ Φ₂ ρ < ⊤`). -/
theorem operationalState_witness_bool :
    ∃ (P : ControlledProcess Bool Bool)
      (h₁ h₂ h₃ : AdmissibleHistory P)
      (h₄ : History Bool Bool)
      (hh₁_ext : P.IsAdmissible (h₁.1.snoc false true))
      (Φ₁ Φ₂ : ProbabilityTheory.Kernel Bool Bool) (ρ : Measure Bool)
      (_ : IsProbabilityMeasure ρ) (_ : IsMarkovKernel Φ₁) (_ : IsMarkovKernel Φ₂)
      (A B : Matrix Bool Bool ℝ) (q : Bool → ℝ),
      P.step h₂.1 false ≠ P.step h₄ false ∧
      h₁.1 ≠ h₂.1 ∧
      P.PredictiveEquiv h₁ h₂ ∧
      (⟦h₁⟧ : PredictiveState P) = ⟦h₂⟧ ∧
      ¬ P.PredictiveEquiv h₁ h₃ ∧
      (⟦h₁⟧ : PredictiveState P) ≠ ⟦h₃⟧ ∧
      canonicalStateUpdate (⟦h₁⟧ : PredictiveState P) false true
        ((canExtendState_mk P h₁ false true).mpr hh₁_ext) =
        (⟦⟨h₁.1.snoc false true, hh₁_ext⟩⟧ : PredictiveState P) ∧
      (⟦⟨h₁.1.snoc false true, hh₁_ext⟩⟧ : PredictiveState P) = ⟦h₃⟧ ∧
      predictiveHolonomy klDiv Φ₁ Φ₁ ρ = 0 ∧
      0 < predictiveHolonomy klDiv Φ₁ Φ₂ ρ ∧
      predictiveHolonomy klDiv Φ₁ Φ₂ ρ < ⊤ ∧
      matrixPredictiveHolonomy klDiv A A q = 0 ∧
      0 < matrixPredictiveHolonomy klDiv A B q := by
  let P := boolParityProcess
  let h₁ : AdmissibleHistory P := ⟨⟨false, []⟩, boolParityProcess_isAdmissible _⟩
  let h₂ : AdmissibleHistory P := ⟨⟨true, [(false, true)]⟩, boolParityProcess_isAdmissible _⟩
  let h₃ : AdmissibleHistory P := ⟨⟨true, []⟩, boolParityProcess_isAdmissible _⟩
  let h₄ : History Bool Bool := ⟨false, [(false, true)]⟩
  have hh₁_ext : P.IsAdmissible (h₁.1.snoc false true) := boolParityProcess_isAdmissible _
  have hstep_ne : P.step h₂.1 false ≠ P.step h₄ false := by
    intro heq
    have hval := congrArg (fun p : PMF Bool => p true) heq
    have hv1 : P.step h₂.1 false true = 1 / 4 := by
      simp [P, boolParityProcess, h₂, boolHistoryParity, boolBiasPMF_apply]
    have hv2 : P.step h₄ false true = 3 / 4 := by
      simp [P, boolParityProcess, h₄, boolHistoryParity, boolBiasPMF_apply]
    rw [hv1, hv2] at hval
    have : (1 : ℝ≥0∞) / 4 ≠ 3 / 4 := by
      intro h34
      have h13 : ((1 / 4 : ℝ≥0∞).toReal) = ((3 / 4 : ℝ≥0∞).toReal) := congrArg ENNReal.toReal h34
      norm_num at h13
    exact this hval
  have h₁_ne_h₂ : h₁.1 ≠ h₂.1 := by
    intro heq
    have hlen := congrArg (fun h : History Bool Bool => h.tail.length) heq
    simp [h₁, h₂] at hlen
  have h₁_eq_h₂ : P.PredictiveEquiv h₁ h₂ := by
    rw [ControlledProcess.predictiveEquiv_iff_interventPMF_eq]
    intro as
    exact boolParityProcess_interventPMF_eq_of_parity_eq as
      (by simp [h₁, h₂, boolHistoryParity])
  have h₁_not_eq_h₃ : ¬ P.PredictiveEquiv h₁ h₃ := by
    intro heq
    have hval := heq [false] [true] rfl
    simp only [ControlledProcess.interventProb_singleton] at hval
    have hv1 : P.step h₁.1 false true = 1 / 4 := by
      simp [P, boolParityProcess, h₁, boolHistoryParity, boolBiasPMF_apply]
    have hv3 : P.step h₃.1 false true = 3 / 4 := by
      simp [P, boolParityProcess, h₃, boolHistoryParity, boolBiasPMF_apply]
    rw [hv1, hv3] at hval
    have h13 : ((1 / 4 : ℝ≥0∞).toReal) = ((3 / 4 : ℝ≥0∞).toReal) := congrArg ENNReal.toReal hval
    norm_num at h13
  have hext_eq_h₃ : (⟦⟨h₁.1.snoc false true, hh₁_ext⟩⟧ : PredictiveState P) = ⟦h₃⟧ := by
    refine Quotient.sound ?_
    change P.PredictiveEquiv ⟨h₁.1.snoc false true, hh₁_ext⟩ h₃
    rw [ControlledProcess.predictiveEquiv_iff_interventPMF_eq]
    intro as
    exact boolParityProcess_interventPMF_eq_of_parity_eq as
      (by simp [h₁, h₃, History.snoc, boolHistoryParity])
  let Φ₁ : ProbabilityTheory.Kernel Bool Bool :=
    Kernel.ofPMF fun s => boolBiasPMF (xor s false)
  let Φ₂ : ProbabilityTheory.Kernel Bool Bool :=
    Kernel.ofPMF fun s => boolBiasPMF (xor s true)
  let ρ : Measure Bool := Measure.dirac false
  have hΦ₁_comp : Φ₁ ∘ₘ ρ = (boolBiasPMF false).toMeasure := by
    ext s hs
    rw [Measure.bind_apply hs (Kernel.aemeasurable _)]
    change (∫⁻ x, Φ₁ x s ∂Measure.dirac false) = _
    rw [lintegral_dirac' _ (Kernel.measurable_coe _ hs)]
    simp [Φ₁, Kernel.ofPMF_apply]
  have hΦ₂_comp : Φ₂ ∘ₘ ρ = (boolBiasPMF true).toMeasure := by
    ext s hs
    rw [Measure.bind_apply hs (Kernel.aemeasurable _)]
    change (∫⁻ x, Φ₂ x s ∂Measure.dirac false) = _
    rw [lintegral_dirac' _ (Kernel.measurable_coe _ hs)]
    simp [Φ₂, Kernel.ofPMF_apply]
  have hΦ_ne : Φ₁ ∘ₘ ρ ≠ Φ₂ ∘ₘ ρ := by
    intro heq
    have ht := congrArg (fun μ : Measure Bool => μ {true}) heq
    rw [hΦ₁_comp, hΦ₂_comp, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton true),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton true),
      boolBiasPMF_apply, boolBiasPMF_apply] at ht
    simp only [Bool.true_eq_false, ↓reduceIte] at ht
    have h13 : ((1 / 4 : ℝ≥0∞).toReal) = ((3 / 4 : ℝ≥0∞).toReal) := congrArg ENNReal.toReal ht
    norm_num at h13
  have hhol_pos : 0 < predictiveHolonomy klDiv Φ₁ Φ₂ ρ :=
    pos_iff_ne_zero.mpr (mt (predictiveHolonomy_klDiv_eq_zero_iff Φ₁ Φ₂ ρ).mp hΦ_ne)
  have hhol_lt_top : predictiveHolonomy klDiv Φ₁ Φ₂ ρ < ⊤ := by
    rw [predictiveHolonomy_def]
    have hfull : ∀ b : Bool, (Φ₂ ∘ₘ ρ) {b} ≠ 0 := fun b => by
      rw [hΦ₂_comp, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b)]
      exact (boolBiasPMF_pos true b).ne'
    have hac : Φ₁ ∘ₘ ρ ≪ Φ₂ ∘ₘ ρ :=
      TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero hfull
    exact lt_top_iff_ne_top.mpr (klDiv_ne_top hac Integrable.of_finite)
  let A : Matrix Bool Bool ℝ := Matrix.of fun o s => if o = xor s false then 3 / 4 else 1 / 4
  let B : Matrix Bool Bool ℝ := Matrix.of fun o s => if o = xor s true then 3 / 4 else 1 / 4
  let q : Bool → ℝ := fun s => if s = false then 1 else 0
  have hAq_nn : ∀ o : Bool, 0 ≤ (A *ᵥ q) o := fun o => by
    cases o <;> simp [A, q, Matrix.mulVec, dotProduct]; norm_num
  have hBq_nn : ∀ o : Bool, 0 ≤ (B *ᵥ q) o := fun o => by
    cases o <;> simp [B, q, Matrix.mulVec, dotProduct]; norm_num
  have hABq_ne : A *ᵥ q ≠ B *ᵥ q := by
    intro heq
    have ht := congrFun heq true
    simp [A, B, q, Matrix.mulVec, dotProduct] at ht
    norm_num at ht
  have hmat_pos : 0 < matrixPredictiveHolonomy klDiv A B q :=
    pos_iff_ne_zero.mpr (mt (matrixPredictiveHolonomy_klDiv_eq_zero_iff A B q hAq_nn hBq_nn).mp
      hABq_ne)
  refine ⟨P, h₁, h₂, h₃, h₄, hh₁_ext, Φ₁, Φ₂, ρ, inferInstance, inferInstance, inferInstance,
    A, B, q, hstep_ne, h₁_ne_h₂, h₁_eq_h₂, Quotient.sound h₁_eq_h₂, h₁_not_eq_h₃,
    fun hq => h₁_not_eq_h₃ (Quotient.exact hq),
    canonicalStateUpdate_mk h₁ false true hh₁_ext, hext_eq_h₃,
    ?_, hhol_pos, hhol_lt_top, ?_, hmat_pos⟩
  · exact (predictiveHolonomy_klDiv_eq_zero_iff Φ₁ Φ₁ ρ).mpr rfl
  · exact (matrixPredictiveHolonomy_klDiv_eq_zero_iff A A q hAq_nn hAq_nn).mpr rfl

end NonVacuityWitness

end Papers.arxiv_2610_13951
