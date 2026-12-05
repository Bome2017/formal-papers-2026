module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Kutrib, Andreas Malcher, Matthias
   Wendlandt, "On some Open Problems for Finite Automata with Translucent Input Letters",
   arXiv:2606.26683, https://arxiv.org/abs/2606.26683, DOI: https://doi.org/10.4204/EPTCS.446.5.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_26683.Defs

import Papers.arxiv_2606_26683.Pumping
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Basic
import Mathlib.Tactic.Linarith

/-!
# Non-Closure of `ℒ(nrNFAwtl)` under Complementation

This module formalizes Section 3 (`sec:open-closure`) up to Corollary 1
(`cor:nrnfawtl-not-closed-compl`) of Kutrib, Malcher, and Wendlandt (`arXiv:2606.26683`).
Every auxiliary fact cited in the text—that `L_eq ∈ ℒ(DFAwtl)`, `R = {aa, bb}*` is regular,
`ℒ(nrNFAwtl)` is closed under union, and `L_dab = L_eq ∩ R ∉ ℒ(nrNFAwtl)`—is proved
unconditionally under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2606_26683.AB`: the binary alphabet `{a, b}`.
* `Papers.arxiv_2606_26683.langEq`: `L_eq = { w ∈ {a, b}+ | |w|_a = |w|_b }`.
* `Papers.arxiv_2606_26683.langDoubleAB`: `R = {aa, bb}*`.
* `Papers.arxiv_2606_26683.langDab`: `L_dab = L_eq ∩ R`.

## Main results

* `langEq_isDFAwtlLanguage`: `L_eq ∈ ℒ(DFAwtl)`.
* `langDoubleAB_isRegular`: `R = {aa, bb}*` is regular.
* `langDab_not_isNRNFAwtlLanguage`: `L_dab ∉ ℒ(nrNFAwtl)`.
* `nrnfawtl_not_closed_inter_regular`, `nrdfawtl_not_closed_inter_regular`: non-closure under
  intersection with regular languages.
* `nrnfawtl_not_closed_compl`: Corollary 1 (`cor:nrnfawtl-not-closed-compl`), `ℒ(nrNFAwtl)` is
  not closed under complementation.
-/

namespace Papers.arxiv_2606_26683

public section

/-- Binary alphabet `{a, b}` used for `L_eq`, `R = {aa, bb}*`, and `L_dab`. -/
inductive AB : Type where
  /-- Input symbol `a`. -/
  | a
  /-- Input symbol `b`. -/
  | b
  deriving DecidableEq

/-- `Fintype` instance for `AB`. -/
instance instFintypeAB : Fintype AB :=
  Fintype.ofEquiv Bool
    { toFun := fun b => if b then .a else .b
      invFun := fun | .a => true | .b => false
      left_inv := fun b => by cases b <;> rfl
      right_inv := fun c => by cases c <;> rfl }

/-- The language `L_eq = { w ∈ {a, b}+ | |w|_a = |w|_b }`. -/
def langEq : Language AB :=
  { w | w ≠ [] ∧ w.count .a = w.count .b }

/-- The regular language `R = {aa, bb}*`. -/
def langDoubleAB : Language AB :=
  KStar.kstar (({[.a, .a]} : Language AB) + {[.b, .b]})

/-- The intersection language `L_dab = L_eq ∩ {aa, bb}*`. -/
def langDab : Language AB :=
  langEq ⊓ langDoubleAB

private theorem mem_langDoubleAB_iff {w : List AB} :
    w ∈ langDoubleAB ↔
      ∃ L : List (List AB), w = L.flatten ∧ ∀ y ∈ L, y = [.a, .a] ∨ y = [.b, .b] := by
  change w ∈ KStar.kstar (({[.a, .a]} : Language AB) + {[.b, .b]}) ↔ _
  rw [Language.mem_kstar]
  simp only [Language.mem_add]
  rfl

/-! ### `L_eq ∈ ℒ(DFAwtl)` -/

private inductive EqState : Type
  | q0 | qa | qb | q1
  deriving DecidableEq

private local instance instFintypeEqState : Fintype EqState :=
  Fintype.ofEquiv (Fin 4)
    { toFun := fun
        | ⟨0, _⟩ => .q0
        | ⟨1, _⟩ => .qa
        | ⟨2, _⟩ => .qb
        | ⟨3, _⟩ => .q1
      invFun := fun
        | .q0 => 0
        | .qa => 1
        | .qb => 2
        | .q1 => 3
      left_inv := fun ⟨i, hi⟩ => by
        match i, hi with
        | 0, _ => rfl
        | 1, _ => rfl
        | 2, _ => rfl
        | 3, _ => rfl
      right_inv := fun q => by cases q <;> rfl }

private def eqAut : TranslucentNFA EqState AB where
  start := .q0
  translucent
    | .q0 => ∅
    | .qa => {.a}
    | .qb => {.b}
    | .q1 => ∅
  step
    | .q0, .a => {.qa}
    | .q0, .b => {.qb}
    | .qa, .b => {.q1}
    | .qb, .a => {.q1}
    | .q1, .a => {.qa}
    | .q1, .b => {.qb}
    | _, _ => ∅
  endStep
    | .q1 => .accept
    | _ => .returnTo ∅

private theorem eqAut_det : eqAut.IsDeterministic := by
  rw [TranslucentNFA.isDeterministic_iff]
  constructor
  · intro q c
    cases q <;> cases c <;> simp [eqAut]
  · intro q
    cases q <;> simp [eqAut]

private theorem exists_split_first_eq {α : Type*} (c : α) {w : List α}
    (hc : c ∈ w) : ∃ x y, w = x ++ c :: y ∧ ∀ z ∈ x, z ≠ c := by
  classical
  induction w with
  | nil => cases hc
  | cons b ws ih =>
    by_cases hbc : b = c
    · subst hbc; exact ⟨[], ws, rfl, fun _ h => by cases h⟩
    · have hc' : c ∈ ws := by
        simp only [List.mem_cons] at hc
        exact hc.resolve_left (Ne.symm hbc)
      obtain ⟨x, y, rfl, hx⟩ := ih hc'
      refine ⟨b :: x, y, rfl, ?_⟩
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact hbc
      · exact hx z hz

private theorem eqAut_qa_step {w : List AB} (hb : AB.b ∈ w) :
    ∃ w', RetStep eqAut (.running .qa w) (.running .q1 w') ∧
      w'.length + 1 = w.length ∧ w'.count .a = w.count .a ∧ w'.count .b + 1 = w.count .b := by
  obtain ⟨x, y, rfl, hx⟩ := exists_split_first_eq AB.b hb
  have hxa : ∀ z ∈ x, z ∈ eqAut.translucent .qa := by
    intro z hz
    cases z with
    | a => exact rfl
    | b => exact absurd rfl (hx .b hz)
  refine ⟨x ++ y, RetStep.consume (M := eqAut) .qa .q1 x .b y hxa (by simp [eqAut])
    (by simp [eqAut]), ?_, ?_, ?_⟩
  · simp; omega
  · simp [List.count_append]
  · simp [List.count_append]; omega

private theorem eqAut_qb_step {w : List AB} (ha : AB.a ∈ w) :
    ∃ w', RetStep eqAut (.running .qb w) (.running .q1 w') ∧
      w'.length + 1 = w.length ∧ w'.count .a + 1 = w.count .a ∧ w'.count .b = w.count .b := by
  obtain ⟨x, y, rfl, hx⟩ := exists_split_first_eq AB.a ha
  have hxb : ∀ z ∈ x, z ∈ eqAut.translucent .qb := by
    intro z hz
    cases z with
    | a => exact absurd rfl (hx .a hz)
    | b => exact rfl
  refine ⟨x ++ y, RetStep.consume (M := eqAut) .qb .q1 x .a y hxb (by simp [eqAut])
    (by simp [eqAut]), ?_, ?_, ?_⟩
  · simp; omega
  · simp [List.count_append]; omega
  · simp [List.count_append]

private theorem eqAut_qa_stuck {w : List AB} (hb : AB.b ∉ w) :
    ¬ RetStepsPlus eqAut (.running .qa w) .accept := by
  intro h
  have hstep : ∃ c, RetStep eqAut (.running .qa w) c := by
    rcases TranslucentNFA.retStepsPlus_cases_head h with hs | ⟨c, hs, _⟩
    · exact ⟨_, hs⟩
    · exact ⟨c, hs⟩
  obtain ⟨c, hs⟩ := hstep
  rcases TranslucentNFA.retStep_running_cases hs with
    ⟨p, x, d, y, rfl, _, hx, hd, _⟩ | ⟨_, _, _, _, hend, hp⟩ | ⟨_, _, hend⟩
  · cases d with
    | a => exact hd rfl
    | b => exact hb (by simp)
  · cases hend; exact hp
  · cases hend

private theorem eqAut_qb_stuck {w : List AB} (ha : AB.a ∉ w) :
    ¬ RetStepsPlus eqAut (.running .qb w) .accept := by
  intro h
  have hstep : ∃ c, RetStep eqAut (.running .qb w) c := by
    rcases TranslucentNFA.retStepsPlus_cases_head h with hs | ⟨c, hs, _⟩
    · exact ⟨_, hs⟩
    · exact ⟨c, hs⟩
  obtain ⟨c, hs⟩ := hstep
  rcases TranslucentNFA.retStep_running_cases hs with
    ⟨p, x, d, y, rfl, _, hx, hd, _⟩ | ⟨_, _, _, _, hend, hp⟩ | ⟨_, _, hend⟩
  · cases d with
    | a => exact ha (by simp)
    | b => exact hd rfl
  · cases hend; exact hp
  · cases hend

private theorem eqAut_q1_iff (n : ℕ) :
    ∀ w : List AB, w.length ≤ n →
      (RetStepsPlus eqAut (.running .q1 w) .accept ↔ w.count .a = w.count .b) := by
  induction n with
  | zero =>
    intro w hw
    have hnil : w = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hw)
    subst hnil
    simp only [List.count_nil, iff_true]
    exact Relation.TransGen.single
      (RetStep.acceptEnd (M := eqAut) .q1 [] (fun _ h => by cases h) rfl)
  | succ n ih =>
    intro w hw
    cases w with
    | nil =>
      simp only [List.count_nil, iff_true]
      exact Relation.TransGen.single
        (RetStep.acceptEnd (M := eqAut) .q1 [] (fun _ h => by cases h) rfl)
    | cons c ws =>
      cases c with
      | a =>
        have s1 : RetStep eqAut (.running .q1 (.a :: ws)) (.running .qa ws) := by
          simpa using RetStep.consume (M := eqAut) .q1 .qa [] .a ws
            (fun _ h => by cases h) (by simp [eqAut]) (by simp [eqAut])
        rw [eqAut.retStepsPlus_accept_iff eqAut_det s1, TranslucentNFA.retSteps_accept_iff_plus]
        by_cases hb : AB.b ∈ ws
        · obtain ⟨w', s2, hlen, hca, hcb⟩ := eqAut_qa_step hb
          rw [eqAut.retStepsPlus_accept_iff eqAut_det s2, TranslucentNFA.retSteps_accept_iff_plus,
            ih w' (by simp at hw; omega)]
          simp only [List.count_cons, beq_self_eq_true, ↓reduceIte,
            show (AB.a == AB.b) = false from rfl, Bool.false_eq_true]
          omega
        · have hcb0 : ws.count .b = 0 := List.count_eq_zero.2 hb
          simp only [eqAut_qa_stuck hb, false_iff, List.count_cons, beq_self_eq_true, hcb0]
          simp
      | b =>
        have s1 : RetStep eqAut (.running .q1 (.b :: ws)) (.running .qb ws) := by
          simpa using RetStep.consume (M := eqAut) .q1 .qb [] .b ws
            (fun _ h => by cases h) (by simp [eqAut]) (by simp [eqAut])
        rw [eqAut.retStepsPlus_accept_iff eqAut_det s1, TranslucentNFA.retSteps_accept_iff_plus]
        by_cases ha : AB.a ∈ ws
        · obtain ⟨w', s2, hlen, hca, hcb⟩ := eqAut_qb_step ha
          rw [eqAut.retStepsPlus_accept_iff eqAut_det s2, TranslucentNFA.retSteps_accept_iff_plus,
            ih w' (by simp at hw; omega)]
          simp only [List.count_cons, beq_self_eq_true, ↓reduceIte,
            show (AB.b == AB.a) = false from rfl, Bool.false_eq_true]
          omega
        · have hca0 : ws.count .a = 0 := List.count_eq_zero.2 ha
          simp only [eqAut_qb_stuck ha, false_iff, List.count_cons, beq_self_eq_true, hca0]
          simp

/-- `L_eq = { w ∈ {a, b}+ | |w|_a = |w|_b }` belongs to `ℒ(DFAwtl)` (Nagy & Otto 2013). -/
theorem langEq_isDFAwtlLanguage : IsDFAwtlLanguage langEq := by
  rw [isDFAwtlLanguage_iff]
  refine ⟨EqState, inferInstance, eqAut, eqAut_det, ?_⟩
  ext w
  rw [TranslucentNFA.mem_retLanguage_iff]
  change RetStepsPlus eqAut (.running .q0 w) .accept ↔ w ≠ [] ∧ w.count .a = w.count .b
  cases w with
  | nil =>
    simp only [ne_eq, not_true_eq_false, false_and, iff_false]
    intro h
    have hstep : ∃ c, RetStep eqAut (.running .q0 []) c := by
      rcases TranslucentNFA.retStepsPlus_cases_head h with hs | ⟨c, hs, _⟩
      · exact ⟨_, hs⟩
      · exact ⟨c, hs⟩
    obtain ⟨c, hs⟩ := hstep
    rcases TranslucentNFA.retStep_running_cases hs with
      ⟨_, x, d, y, hw, _, _, _, _⟩ | ⟨_, _, _, _, hend, hp⟩ | ⟨_, _, hend⟩
    · exact (by simp : x ++ d :: y ≠ []) hw.symm
    · cases hend; exact hp
    · cases hend
  | cons c ws =>
    simp only [ne_eq, List.cons_ne_nil, not_false_eq_true, true_and]
    cases c with
    | a =>
      have s1 : RetStep eqAut (.running .q0 (.a :: ws)) (.running .qa ws) := by
        simpa using RetStep.consume (M := eqAut) .q0 .qa [] .a ws
          (fun _ h => by cases h) (by simp [eqAut]) (by simp [eqAut])
      rw [eqAut.retStepsPlus_accept_iff eqAut_det s1, TranslucentNFA.retSteps_accept_iff_plus]
      by_cases hb : AB.b ∈ ws
      · obtain ⟨w', s2, _, hca, hcb⟩ := eqAut_qa_step hb
        rw [eqAut.retStepsPlus_accept_iff eqAut_det s2, TranslucentNFA.retSteps_accept_iff_plus,
          eqAut_q1_iff w'.length w' le_rfl]
        simp only [List.count_cons, beq_self_eq_true, ↓reduceIte,
          show (AB.a == AB.b) = false from rfl, Bool.false_eq_true]
        omega
      · have hcb0 : ws.count .b = 0 := List.count_eq_zero.2 hb
        simp only [eqAut_qa_stuck hb, false_iff, List.count_cons, beq_self_eq_true, hcb0]
        simp
    | b =>
      have s1 : RetStep eqAut (.running .q0 (.b :: ws)) (.running .qb ws) := by
        simpa using RetStep.consume (M := eqAut) .q0 .qb [] .b ws
          (fun _ h => by cases h) (by simp [eqAut]) (by simp [eqAut])
      rw [eqAut.retStepsPlus_accept_iff eqAut_det s1, TranslucentNFA.retSteps_accept_iff_plus]
      by_cases ha : AB.a ∈ ws
      · obtain ⟨w', s2, _, hca, hcb⟩ := eqAut_qb_step ha
        rw [eqAut.retStepsPlus_accept_iff eqAut_det s2, TranslucentNFA.retSteps_accept_iff_plus,
          eqAut_q1_iff w'.length w' le_rfl]
        simp only [List.count_cons, beq_self_eq_true, ↓reduceIte,
          show (AB.b == AB.a) = false from rfl, Bool.false_eq_true]
        omega
      · have hca0 : ws.count .a = 0 := List.count_eq_zero.2 ha
        simp only [eqAut_qb_stuck ha, false_iff, List.count_cons, beq_self_eq_true, hca0]
        simp

/-! ### `R = {aa, bb}*` is regular -/

private inductive DoubleState : Type
  | even | oddA | oddB | dead
  deriving DecidableEq

private local instance instFintypeDoubleState : Fintype DoubleState :=
  Fintype.ofEquiv (Fin 4)
    { toFun := fun
        | ⟨0, _⟩ => .even
        | ⟨1, _⟩ => .oddA
        | ⟨2, _⟩ => .oddB
        | ⟨3, _⟩ => .dead
      invFun := fun
        | .even => 0
        | .oddA => 1
        | .oddB => 2
        | .dead => 3
      left_inv := fun ⟨i, hi⟩ => by
        match i, hi with
        | 0, _ => rfl
        | 1, _ => rfl
        | 2, _ => rfl
        | 3, _ => rfl
      right_inv := fun q => by cases q <;> rfl }

private def doubleDFA : DFA AB DoubleState where
  start := .even
  accept := {.even}
  step
    | .even, .a => .oddA
    | .oddA, .a => .even
    | .even, .b => .oddB
    | .oddB, .b => .even
    | _, _ => .dead

private theorem doubleDFA_evalFrom_dead (w : List AB) :
    doubleDFA.evalFrom .dead w = .dead := by
  induction w with
  | nil => rfl
  | cons c ws ih => cases c <;> exact ih

private theorem doubleDFA_evalFrom_even_iff (n : ℕ) :
    ∀ w : List AB, w.length ≤ n →
      (doubleDFA.evalFrom .even w = .even ↔ w ∈ langDoubleAB) := by
  induction n with
  | zero =>
    intro w hw
    have hnil : w = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hw)
    subst hnil
    exact ⟨fun _ => mem_langDoubleAB_iff.2 ⟨[], rfl, fun _ h => by cases h⟩, fun _ => rfl⟩
  | succ n ih =>
    intro w hw
    constructor
    · intro hev
      cases w with
      | nil => exact mem_langDoubleAB_iff.2 ⟨[], rfl, fun _ h => by cases h⟩
      | cons c rest =>
        cases rest with
        | nil => cases c <;> simp [doubleDFA] at hev
        | cons d tail =>
          cases c <;> cases d
          · have htail : doubleDFA.evalFrom .even tail = .even := by
              simpa [doubleDFA] using hev
            have hmem := (ih tail (by simp at hw; omega)).1 htail
            obtain ⟨L, hflat, hL⟩ := mem_langDoubleAB_iff.1 hmem
            refine mem_langDoubleAB_iff.2 ⟨[.a, .a] :: L, by simp [hflat], ?_⟩
            intro y hy
            simp only [List.mem_cons] at hy
            rcases hy with rfl | hy
            · exact Or.inl rfl
            · exact hL y hy
          · have hdead : doubleDFA.evalFrom .dead tail = .even := by
              simpa [DFA.evalFrom_cons, doubleDFA] using hev
            rw [doubleDFA_evalFrom_dead] at hdead
            cases hdead
          · have hdead : doubleDFA.evalFrom .dead tail = .even := by
              simpa [DFA.evalFrom_cons, doubleDFA] using hev
            rw [doubleDFA_evalFrom_dead] at hdead
            cases hdead
          · have htail : doubleDFA.evalFrom .even tail = .even := by
              simpa [doubleDFA] using hev
            have hmem := (ih tail (by simp at hw; omega)).1 htail
            obtain ⟨L, hflat, hL⟩ := mem_langDoubleAB_iff.1 hmem
            refine mem_langDoubleAB_iff.2 ⟨[.b, .b] :: L, by simp [hflat], ?_⟩
            intro y hy
            simp only [List.mem_cons] at hy
            rcases hy with rfl | hy
            · exact Or.inr rfl
            · exact hL y hy
    · intro hmem
      obtain ⟨L, rfl, hL⟩ := mem_langDoubleAB_iff.1 hmem
      clear hw ih hmem
      induction L with
      | nil => rfl
      | cons y ys ihy =>
        have hy := hL y List.mem_cons_self
        have hys := ihy (fun z hz => hL z (List.mem_cons_of_mem _ hz))
        rcases hy with rfl | rfl
        · simpa [DFA.evalFrom_cons, doubleDFA] using hys
        · simpa [DFA.evalFrom_cons, doubleDFA] using hys

/-- The language `R = {aa, bb}*` is regular. -/
theorem langDoubleAB_isRegular : langDoubleAB.IsRegular := by
  refine ⟨DoubleState, inferInstance, doubleDFA, ?_⟩
  ext w
  exact doubleDFA_evalFrom_even_iff w.length w le_rfl

/-! ### `L_dab ∉ ℒ(nrNFAwtl)` -/

private theorem replicate_two_mul_mem_langDoubleAB (c : AB) (n : ℕ) :
    List.replicate (2 * n) c ∈ langDoubleAB := by
  refine mem_langDoubleAB_iff.2 ⟨List.replicate n [c, c], ?_, ?_⟩
  · induction n with
    | zero => rfl
    | succ k ih =>
      have h2 : 2 * (k + 1) = 2 + 2 * k := by omega
      rw [h2, List.replicate_add, ih, List.replicate_succ (n := k)]
      rfl
  · intro y hy
    rcases List.mem_replicate.1 hy with ⟨_, rfl⟩
    cases c
    · exact Or.inl rfl
    · exact Or.inr rfl

private theorem append_mem_langDoubleAB {u v : List AB}
    (hu : u ∈ langDoubleAB) (hv : v ∈ langDoubleAB) : u ++ v ∈ langDoubleAB := by
  obtain ⟨Lu, rfl, hLu⟩ := mem_langDoubleAB_iff.1 hu
  obtain ⟨Lv, rfl, hLv⟩ := mem_langDoubleAB_iff.1 hv
  refine mem_langDoubleAB_iff.2 ⟨Lu ++ Lv, by simp, ?_⟩
  intro y hy
  rcases List.mem_append.1 hy with hy | hy
  · exact hLu y hy
  · exact hLv y hy

private theorem even_leading_a_of_mem_langDoubleAB {w : List AB} (hw : w ∈ langDoubleAB) :
    ∀ k v, w = List.replicate k .a ++ .b :: v → k % 2 = 0 := by
  obtain ⟨L, rfl, hL⟩ := mem_langDoubleAB_iff.1 hw
  clear hw
  induction L with
  | nil =>
    intro k v heq
    cases k <;> simp at heq
  | cons y ys ih =>
    intro k v heq
    have hy := hL y List.mem_cons_self
    have hys := ih (fun z hz => hL z (List.mem_cons_of_mem _ hz))
    rcases hy with rfl | rfl
    · cases k with
      | zero => simp at heq
      | succ k₁ =>
        cases k₁ with
        | zero => simp at heq
        | succ k₂ =>
          simp only [List.flatten_cons, List.replicate_succ, List.cons_append,
            List.cons.injEq] at heq
          obtain ⟨_, _, hrest⟩ := heq
          have hev := hys k₂ v hrest
          omega
    · cases k with
      | zero => rfl
      | succ k₁ => simp [List.replicate_succ] at heq

private theorem dab_word_mem (n : ℕ) (hn : 1 ≤ n) :
    List.replicate (2 * n) .a ++ [.b, .b] ++
      List.replicate (2 * n) .a ++ List.replicate (4 * n - 2) .b ∈ langDab := by
  refine ⟨⟨by simp, ?_⟩, ?_⟩
  · simp [List.count_append, List.count_replicate]
    omega
  · have h1 := replicate_two_mul_mem_langDoubleAB .a n
    have h2 : ([AB.b, .b] : List AB) ∈ langDoubleAB := by
      simpa using replicate_two_mul_mem_langDoubleAB .b 1
    have h3 := replicate_two_mul_mem_langDoubleAB .b (2 * n - 1)
    have heq : 2 * (2 * n - 1) = 4 * n - 2 := by omega
    rw [heq] at h3
    exact append_mem_langDoubleAB (append_mem_langDoubleAB (append_mem_langDoubleAB h1 h2) h1) h3

private theorem dab_shifted_not_mem (n : ℕ) (_hn : 1 ≤ n) :
    List.replicate (2 * n + 1) .a ++ [.b, .b] ++
      List.replicate (2 * n - 1) .a ++ List.replicate (4 * n - 2) .b ∉ langDab := by
  intro hmem
  have hev := even_leading_a_of_mem_langDoubleAB hmem.2 (2 * n + 1)
    (.b :: (List.replicate (2 * n - 1) .a ++ List.replicate (4 * n - 2) .b)) (by simp)
  omega

private theorem dab_unbalanced_left_not_mem {n d : ℕ} (hd : 0 < d) (hdn : d ≤ 2 * n) :
    List.replicate (2 * n - d) .a ++ [.b, .b] ++
      List.replicate (2 * n) .a ++ List.replicate (4 * n - 2) .b ∉ langDab := by
  intro hmem
  have hcnt := hmem.1.2
  simp [List.count_append, List.count_replicate] at hcnt
  omega

private theorem dab_unbalanced_right_not_mem {n d : ℕ} (hd : 0 < d) (hdn : d ≤ 2 * n) :
    List.replicate (2 * n) .a ++ [.b, .b] ++
      List.replicate (2 * n - d) .a ++ List.replicate (4 * n - 2) .b ∉ langDab := by
  intro hmem
  have hcnt := hmem.1.2
  simp [List.count_append, List.count_replicate] at hcnt
  omega

private theorem mem_langDab_of_nrSteps {Q : Type} {M : TranslucentNFA Q AB}
    (hL : M.nrLanguage = langDab) {w : List AB}
    (h : NRSteps M (.running [] M.start w) .accept) : w ∈ langDab := by
  rw [← hL, TranslucentNFA.mem_nrLanguage_iff]
  exact TranslucentNFA.nrSteps_accept_iff_plus.1 h

private theorem dab_merge_contradiction {Q : Type} [Fintype Q] {M : TranslucentNFA Q AB}
    (hL : M.nrLanguage = langDab) {n X Z w₁ : ℕ} {q₃ : Q}
    (hn : 1 ≤ n)
    (hX : X < 2 * n) (hZ : Z + Fintype.card Q < 2 * n - 1)
    (hacc : NRStepsPlus M
      (.running (List.replicate (2 * n - X) .a) q₃
        (List.replicate (2 * n - Z) .a ++ List.replicate (4 * n - 2 - w₁) .b)) .accept)
    (hshift : NRSteps M
      (.running [] M.start
        (List.replicate (2 * n + 1) .a ++ [.b, .b] ++
          List.replicate (2 * n - 1) .a ++ List.replicate (4 * n - 2) .b))
      (.running (List.replicate (2 * n + 1 - X) .a) q₃
        (List.replicate (2 * n - 1 - Z) .a ++ List.replicate (4 * n - 2 - w₁) .b)))
    (hpumpZ : ∀ d, 0 < d → d ≤ Fintype.card Q →
      NRSteps M
        (.running [] M.start
          (List.replicate (2 * n) .a ++ [.b, .b] ++
            List.replicate (2 * n - d) .a ++ List.replicate (4 * n - 2) .b))
        (.running (List.replicate (2 * n - X) .a) q₃
          (List.replicate (2 * n - d - Z) .a ++ List.replicate (4 * n - 2 - w₁) .b))) :
    False := by
  obtain ⟨z₂, hz₂_le, p₃, hchain, hp₃_acc, hterm⟩ := extract_pureLetterChain hacc
  by_cases hbig : Fintype.card Q ≤ z₂
  · obtain ⟨z₂', hz₂'_lt, hz₂'_diff, hchain'⟩ := hchain.pump hbig
    set d := z₂ - z₂'
    have hd_pos : 0 < d := by omega
    have hd_le : d ≤ Fintype.card Q := hz₂'_diff
    have hreach1 := hpumpZ d hd_pos hd_le
    have hreach2 : NRSteps M
        (.running (List.replicate (2 * n - X) .a) q₃
          (List.replicate (2 * n - d - Z) .a ++ List.replicate (4 * n - 2 - w₁) .b))
        (.running (List.replicate (2 * n - X) .a) p₃
          (List.replicate (2 * n - Z - z₂) .a ++ List.replicate (4 * n - 2 - w₁) .b)) := by
      have heq : 2 * n - d - Z - z₂' = 2 * n - Z - z₂ := by omega
      rw [← heq]
      exact hchain'.to_nrSteps (by omega) _ _
    have htot := hreach1.trans (hreach2.trans hp₃_acc.to_reflTransGen)
    exact dab_unbalanced_right_not_mem hd_pos (by omega) (mem_langDab_of_nrSteps hL htot)
  · push Not at hbig
    have hta : AB.a ∈ M.translucent p₃ := by
      rcases hterm with rfl | hta
      · omega
      · exact hta
    have hshift2 : NRSteps M
        (.running [] M.start
          (List.replicate (2 * n + 1) .a ++ [.b, .b] ++
            List.replicate (2 * n - 1) .a ++ List.replicate (4 * n - 2) .b))
        (.running (List.replicate (2 * n + 1 - X) .a) p₃
          (List.replicate (2 * n - 1 - Z - z₂) .a ++ List.replicate (4 * n - 2 - w₁) .b)) :=
      hshift.trans (hchain.to_nrSteps (by omega) _ _)
    obtain ⟨steps, hpos, hrun⟩ := exists_nrStepN_of_nrStepsPlus hp₃_acc
    cases hrun with
    | step hstep hrest =>
      rcases TranslucentNFA.nrStep_running_cases hstep with
        ⟨p₄, x, c, y, hv, hc_eq, hx, hc, hp₄⟩ |
        ⟨p₄, targets, hc_eq, hvt, hend, hp₄⟩ |
        ⟨hc_eq, hvt, hend⟩
      · obtain ⟨x', rfl, hsuf⟩ := replicate_prefix_of_first_visible hta hx hc hv
        have hcb : c = .b := by
          have : c ∈ List.replicate (4 * n - 2 - w₁) AB.b := by rw [hsuf]; simp
          exact (List.mem_replicate.1 this).2
        subst hcb
        have hx'_nil : x' = [] := by
          cases x' with
          | nil => rfl
          | cons d ds =>
            have hd_b : d = .b := by
              have : d ∈ List.replicate (4 * n - 2 - w₁) AB.b := by rw [hsuf]; simp
              exact (List.mem_replicate.1 this).2
            subst hd_b
            exact absurd (hx .b (by simp)) hc
        subst hx'_nil
        have hstep' : NRStep M
            (.running (List.replicate (2 * n + 1 - X) .a) p₃
              (List.replicate (2 * n - 1 - Z - z₂) .a ++ List.replicate (4 * n - 2 - w₁) .b))
            (.running (List.replicate (2 * n + 1 - X) .a ++ List.replicate (2 * n - 1 - Z - z₂) .a)
              p₄ y) := by
          rw [hsuf]
          exact NRStep.consume (M := M) (List.replicate (2 * n + 1 - X) .a) p₃ p₄
            (List.replicate (2 * n - 1 - Z - z₂) .a) .b y
            (fun z hz => (List.mem_replicate.1 hz).2 ▸ hta) hc hp₄
        have hmerge :
            List.replicate (2 * n + 1 - X) AB.a ++ List.replicate (2 * n - 1 - Z - z₂) .a =
            List.replicate (2 * n - X) .a ++ List.replicate (2 * n - Z - z₂) .a := by
          rw [← List.replicate_add, ← List.replicate_add]
          congr 1; omega
        rw [hmerge] at hstep'
        have hrest' : NRSteps M
            (.running (List.replicate (2 * n - X) .a ++ List.replicate (2 * n - Z - z₂) .a)
              p₄ y) .accept := by
          rw [hc_eq] at hrest
          simpa using hrest.to_nrSteps
        exact dab_shifted_not_mem n hn
          (mem_langDab_of_nrSteps hL (hshift2.trans (Relation.ReflTransGen.head hstep' hrest')))
      · have hvt' : ∀ z ∈ List.replicate (2 * n - 1 - Z - z₂) AB.a ++
            List.replicate (4 * n - 2 - w₁) .b, z ∈ M.translucent p₃ := by
          intro z hz
          simp only [List.mem_append, List.mem_replicate] at hz
          rcases hz with ⟨_, rfl⟩ | ⟨hpos', rfl⟩
          · exact hta
          · exact hvt .b (List.mem_append_right _ (List.mem_replicate.2 ⟨hpos', rfl⟩))
        have hstep' : NRStep M
            (.running (List.replicate (2 * n + 1 - X) .a) p₃
              (List.replicate (2 * n - 1 - Z - z₂) .a ++ List.replicate (4 * n - 2 - w₁) .b))
            (.running [] p₄
              (List.replicate (2 * n + 1 - X) .a ++
                (List.replicate (2 * n - 1 - Z - z₂) .a ++ List.replicate (4 * n - 2 - w₁) .b))) :=
          NRStep.returnEnd (M := M) _ p₃ p₄ _ targets hvt' hend hp₄
        have hmerge :
            List.replicate (2 * n + 1 - X) AB.a ++
              (List.replicate (2 * n - 1 - Z - z₂) .a ++ List.replicate (4 * n - 2 - w₁) .b) =
            List.replicate (2 * n - X) .a ++
              (List.replicate (2 * n - Z - z₂) .a ++ List.replicate (4 * n - 2 - w₁) .b) := by
          rw [← List.append_assoc, ← List.append_assoc, ← List.replicate_add, ← List.replicate_add]
          congr 2; omega
        rw [hmerge] at hstep'
        have hrest' : NRSteps M
            (.running [] p₄
              (List.replicate (2 * n - X) .a ++
                (List.replicate (2 * n - Z - z₂) .a ++ List.replicate (4 * n - 2 - w₁) .b)))
            .accept := by
          rw [hc_eq] at hrest
          exact hrest.to_nrSteps
        exact dab_shifted_not_mem n hn
          (mem_langDab_of_nrSteps hL (hshift2.trans (Relation.ReflTransGen.head hstep' hrest')))
      · have hvt' : ∀ z ∈ List.replicate (2 * n - 1 - Z - z₂) AB.a ++
            List.replicate (4 * n - 2 - w₁) .b, z ∈ M.translucent p₃ := by
          intro z hz
          simp only [List.mem_append, List.mem_replicate] at hz
          rcases hz with ⟨_, rfl⟩ | ⟨hpos', rfl⟩
          · exact hta
          · exact hvt .b (List.mem_append_right _ (List.mem_replicate.2 ⟨hpos', rfl⟩))
        have hstep' : NRStep M
            (.running (List.replicate (2 * n + 1 - X) .a) p₃
              (List.replicate (2 * n - 1 - Z - z₂) .a ++ List.replicate (4 * n - 2 - w₁) .b))
            .accept := NRStep.acceptEnd (M := M) _ p₃ _ hvt' hend
        exact dab_shifted_not_mem n hn
          (mem_langDab_of_nrSteps hL (hshift2.trans (Relation.ReflTransGen.single hstep')))

private theorem dab_sweep2_contradiction {Q : Type} [Fintype Q] {M : TranslucentNFA Q AB}
    (hL : M.nrLanguage = langDab) {n x₁ z₁ w₁ : ℕ} {r₀ : Q}
    (hn : 1 ≤ n)
    (hx₁ : x₁ + Fintype.card Q < 2 * n) (hz₁ : z₁ + Fintype.card Q < 2 * n - 1)
    (hacc : NRStepsPlus M
      (.running [] r₀
        (List.replicate (2 * n - x₁) .a ++
          .b :: (List.replicate (2 * n - z₁) .a ++ List.replicate (4 * n - 2 - w₁) .b))) .accept)
    (hshift : NRSteps M
      (.running [] M.start
        (List.replicate (2 * n + 1) .a ++ [.b, .b] ++
          List.replicate (2 * n - 1) .a ++ List.replicate (4 * n - 2) .b))
      (.running [] r₀
        (List.replicate (2 * n + 1 - x₁) .a ++
          .b :: (List.replicate (2 * n - 1 - z₁) .a ++ List.replicate (4 * n - 2 - w₁) .b))))
    (hpumpL : ∀ d, 0 < d → d ≤ Fintype.card Q →
      NRSteps M
        (.running [] M.start
          (List.replicate (2 * n - d) .a ++ [.b, .b] ++
            List.replicate (2 * n) .a ++ List.replicate (4 * n - 2) .b))
        (.running [] r₀
          (List.replicate (2 * n - d - x₁) .a ++
            .b :: (List.replicate (2 * n - z₁) .a ++ List.replicate (4 * n - 2 - w₁) .b))))
    (hpumpR : ∀ d, 0 < d → d ≤ Fintype.card Q →
      NRSteps M
        (.running [] M.start
          (List.replicate (2 * n) .a ++ [.b, .b] ++
            List.replicate (2 * n - d) .a ++ List.replicate (4 * n - 2) .b))
        (.running [] r₀
          (List.replicate (2 * n - x₁) .a ++
            .b :: (List.replicate (2 * n - d - z₁) .a ++ List.replicate (4 * n - 2 - w₁) .b)))) :
    False := by
  have hS : ∀ c : AB, c ∈ (Set.univ : Set AB) ↔
      c ∈ AB.b :: (List.replicate (2 * n - z₁) .a ++ List.replicate (4 * n - 2 - w₁) .b) := by
    intro c
    cases c with
    | a =>
      simp only [Set.mem_univ, List.mem_cons, List.mem_append, List.mem_replicate, true_iff]
      right; left; exact ⟨by omega, trivial⟩
    | b => simp
  obtain ⟨x₂, hx₂_le, p₂, hchain, hcase⟩ := extract_leftBlockChain hS hacc
  by_cases hbig : Fintype.card Q ≤ x₂
  · obtain ⟨x₂', hx₂'_lt, hx₂'_diff, hchain'⟩ := hchain.pump hbig
    set d := x₂ - x₂'
    have hd_pos : 0 < d := by omega
    have hd_le : d ≤ Fintype.card Q := hx₂'_diff
    have hr1 := hpumpL d hd_pos hd_le
    have hr2 : NRSteps M
        (.running [] r₀
          (List.replicate (2 * n - d - x₁) .a ++
            .b :: (List.replicate (2 * n - z₁) .a ++ List.replicate (4 * n - 2 - w₁) .b)))
        (.running [] p₂
          (List.replicate (2 * n - x₁ - x₂) .a ++
            .b :: (List.replicate (2 * n - z₁) .a ++ List.replicate (4 * n - 2 - w₁) .b))) := by
      have heq : 2 * n - d - x₁ - x₂' = 2 * n - x₁ - x₂ := by omega
      rw [← heq]
      exact hchain'.to_nrSteps (by omega) (fun _ _ => Set.mem_univ _)
    have hp₂_acc : NRStepsPlus M
        (.running [] p₂
          (List.replicate (2 * n - x₁ - x₂) .a ++
            .b :: (List.replicate (2 * n - z₁) .a ++ List.replicate (4 * n - 2 - w₁) .b)))
        .accept := by
      rcases hcase with ⟨rfl, ha⟩ | ⟨_, hta, huniv, hend⟩ |
        ⟨_, hta, p', x', y, b', hsuf, hx', hb', hp', hp'acc⟩
      · simpa using ha
      · exact Relation.TransGen.single
          (NRStep.acceptEnd (M := M) [] p₂ _ (fun z _ => huniv (Set.mem_univ z)) hend)
      · rw [hsuf]
        have hs : NRStep M
            (.running [] p₂ (List.replicate (2 * n - x₁ - x₂) .a ++ (x' ++ b' :: y)))
            (.running ([] ++ (List.replicate (2 * n - x₁ - x₂) .a ++ x')) p' y) := by
          rw [← List.append_assoc]
          refine NRStep.consume (M := M) [] p₂ p' (List.replicate (2 * n - x₁ - x₂) .a ++ x') b' y
            (fun z hz => ?_) hb' hp'
          rcases List.mem_append.1 hz with hz | hz
          · exact (List.mem_replicate.1 hz).2 ▸ hta
          · exact hx' z hz
        exact Relation.TransGen.head (by simpa using hs) hp'acc
    have htot := hr1.trans (hr2.trans hp₂_acc.to_reflTransGen)
    exact dab_unbalanced_left_not_mem hd_pos (by omega) (mem_langDab_of_nrSteps hL htot)
  · push Not at hbig
    rcases hcase with ⟨rfl, _⟩ | ⟨_, hta, huniv, hend⟩ |
      ⟨_, hta, q₃, x', y, b', hsuf, hx', hb', hq₃, hq₃_acc⟩
    · omega
    · have hs1 := hshift.trans (hchain.to_nrSteps (by omega) (fun _ _ => Set.mem_univ _))
      have hs2 : NRStep M
          (.running [] p₂
            (List.replicate (2 * n + 1 - x₁ - x₂) .a ++
              .b :: (List.replicate (2 * n - 1 - z₁) .a ++ List.replicate (4 * n - 2 - w₁) .b)))
          .accept := NRStep.acceptEnd (M := M) [] p₂ _ (fun z _ => huniv (Set.mem_univ z)) hend
      exact dab_shifted_not_mem n hn
        (mem_langDab_of_nrSteps hL (hs1.trans (Relation.ReflTransGen.single hs2)))
    · have hb'_eq : b' = .b := by
        cases b' with
        | a => exact absurd hta hb'
        | b => rfl
      subst hb'_eq
      have hx'_nil : x' = [] := by
        cases x' with
        | nil => rfl
        | cons d ds =>
          simp only [List.cons_append, List.cons.injEq] at hsuf
          exact absurd (hsuf.1 ▸ hx' d List.mem_cons_self) hb'
      subst hx'_nil
      simp only [List.nil_append, List.cons.injEq] at hsuf
      obtain ⟨_, rfl⟩ := hsuf
      have hq₃_acc' : NRStepsPlus M
          (.running (List.replicate (2 * n - (x₁ + x₂)) .a) q₃
            (List.replicate (2 * n - z₁) .a ++ List.replicate (4 * n - 2 - w₁) .b)) .accept := by
        have heq : 2 * n - x₁ - x₂ = 2 * n - (x₁ + x₂) := by omega
        simpa [heq] using hq₃_acc
      refine dab_merge_contradiction hL hn (X := x₁ + x₂) (Z := z₁) (w₁ := w₁) (by omega)
        (by omega) hq₃_acc' ?_ ?_
      · have hs1 := hshift.trans (hchain.to_nrSteps (by omega) (fun _ _ => Set.mem_univ _))
        have hs2 : NRStep M
            (.running [] p₂
              (List.replicate (2 * n + 1 - x₁ - x₂) .a ++
                .b :: (List.replicate (2 * n - 1 - z₁) .a ++ List.replicate (4 * n - 2 - w₁) .b)))
            (.running (List.replicate (2 * n + 1 - (x₁ + x₂)) .a) q₃
              (List.replicate (2 * n - 1 - z₁) .a ++ List.replicate (4 * n - 2 - w₁) .b)) := by
          have heq : 2 * n + 1 - x₁ - x₂ = 2 * n + 1 - (x₁ + x₂) := by omega
          rw [heq]
          simpa using NRStep.consume (M := M) [] p₂ q₃
            (List.replicate (2 * n + 1 - (x₁ + x₂)) .a) .b
            (List.replicate (2 * n - 1 - z₁) .a ++ List.replicate (4 * n - 2 - w₁) .b)
            (fun z hz => (List.mem_replicate.1 hz).2 ▸ hta) hb' hq₃
        exact hs1.trans (Relation.ReflTransGen.single hs2)
      · intro d hd_pos hd_le
        have hr1 := (hpumpR d hd_pos hd_le).trans
          (hchain.to_nrSteps (by omega) (fun _ _ => Set.mem_univ _))
        have hr2 : NRStep M
            (.running [] p₂
              (List.replicate (2 * n - x₁ - x₂) .a ++
                .b :: (List.replicate (2 * n - d - z₁) .a ++ List.replicate (4 * n - 2 - w₁) .b)))
            (.running (List.replicate (2 * n - (x₁ + x₂)) .a) q₃
              (List.replicate (2 * n - d - z₁) .a ++ List.replicate (4 * n - 2 - w₁) .b)) := by
          have heq : 2 * n - x₁ - x₂ = 2 * n - (x₁ + x₂) := by omega
          rw [heq]
          simpa using NRStep.consume (M := M) [] p₂ q₃
            (List.replicate (2 * n - (x₁ + x₂)) .a) .b
            (List.replicate (2 * n - d - z₁) .a ++ List.replicate (4 * n - 2 - w₁) .b)
            (fun z hz => (List.mem_replicate.1 hz).2 ▸ hta) hb' hq₃
        exact hr1.trans (Relation.ReflTransGen.single hr2)

private theorem extract_end_b_block {Q : Type} {M : TranslucentNFA Q AB}
    {u : List AB} {q : Q} {m : ℕ}
    (hacc : NRStepsPlus M (.running u q (List.replicate m .b)) .accept) :
    ∃ w₁ ≤ m, ∃ p : Q,
      PureLetterChain M .b q p w₁ ∧
      (M.endStep p = .accept ∧ (w₁ < m → AB.b ∈ M.translucent p) ∨
       ∃ (r₀ : Q) (targets : Set Q),
         (w₁ < m → AB.b ∈ M.translucent p) ∧
         M.endStep p = .returnTo targets ∧
         r₀ ∈ targets ∧
         NRStepsPlus M (.running [] r₀ (u ++ List.replicate (m - w₁) .b)) .accept) := by
  have hacc' : NRStepsPlus M (.running u q (List.replicate m .b ++ [])) .accept := by
    simpa using hacc
  obtain ⟨w₁, hw₁_le, p, hchain, hp_acc, hterm⟩ := extract_pureLetterChain hacc'
  simp only [List.append_nil] at hp_acc
  have htb : w₁ < m → AB.b ∈ M.translucent p := fun hlt =>
    hterm.resolve_left (Nat.ne_of_lt hlt)
  obtain ⟨n, hpos, hrun⟩ := exists_nrStepN_of_nrStepsPlus hp_acc
  cases hrun with
  | step hstep hrest =>
    rcases TranslucentNFA.nrStep_running_cases hstep with
      ⟨_, x, c, y, hv, _, _, hc, _⟩ |
      ⟨r₀, targets, hc_eq, _, hend, hr₀⟩ |
      ⟨_, _, hend⟩
    · have hc_b : c = .b := by
        have : c ∈ List.replicate (m - w₁) AB.b := by rw [hv]; simp
        exact (List.mem_replicate.1 this).2
      subst hc_b
      have hlt : w₁ < m := by
        have hlen : 0 < (List.replicate (m - w₁) AB.b).length := by rw [hv]; simp
        simp at hlen; omega
      exact absurd (htb hlt) hc
    · refine ⟨w₁, hw₁_le, p, hchain, Or.inr ⟨r₀, targets, htb, hend, hr₀, ?_⟩⟩
      rw [hc_eq] at hrest
      exact TranslucentNFA.nrSteps_accept_iff_plus.1 hrest.to_nrSteps
    · exact ⟨w₁, hw₁_le, p, hchain, Or.inl ⟨hend, htb⟩⟩

/-- `L_dab = L_eq ∩ {aa, bb}*` is not accepted by any `nrNFAwtl` (Kutrib & Malcher 2026). -/
theorem langDab_not_isNRNFAwtlLanguage : ¬ IsNRNFAwtlLanguage langDab := by
  rw [isNRNFAwtlLanguage_iff]
  rintro ⟨Q, _, M, hL⟩
  set K := Fintype.card Q
  set n := 2 * K + 2
  have hn : 1 ≤ n := by omega
  have hw_mem : List.replicate (2 * n) .a ++ [.b, .b] ++
      List.replicate (2 * n) .a ++ List.replicate (4 * n - 2) .b ∈ M.nrLanguage :=
    hL ▸ dab_word_mem n hn
  have hw_acc : NRStepsPlus M
      (.running [] M.start
        (List.replicate (2 * n) .a ++
          (.b :: .b :: (List.replicate (2 * n) .a ++ List.replicate (4 * n - 2) .b)))) .accept := by
    rw [TranslucentNFA.mem_nrLanguage_iff] at hw_mem
    simpa [List.append_assoc] using hw_mem
  have hS : ∀ c : AB, c ∈ (Set.univ : Set AB) ↔
      c ∈ AB.b :: .b :: (List.replicate (2 * n) .a ++ List.replicate (4 * n - 2) .b) := by
    intro c
    cases c with
    | a =>
      simp only [Set.mem_univ, List.mem_cons, List.mem_append, List.mem_replicate, true_iff]
      right; right; left; exact ⟨by omega, trivial⟩
    | b => simp
  obtain ⟨x₁, hx₁_le, p₁, hc₁, hcase₁⟩ := extract_leftBlockChain hS hw_acc
  by_cases hbig₁ : K ≤ x₁
  · obtain ⟨x₁', hx₁'_lt, hx₁'_diff, hc₁'⟩ := hc₁.pump hbig₁
    set d := x₁ - x₁'
    have hd_pos : 0 < d := by omega
    have hr1 : NRSteps M
        (.running [] M.start
          (List.replicate (2 * n - d) .a ++
            (.b :: .b :: (List.replicate (2 * n) .a ++ List.replicate (4 * n - 2) .b))))
        (.running [] p₁
          (List.replicate (2 * n - x₁) .a ++
            (.b :: .b :: (List.replicate (2 * n) .a ++ List.replicate (4 * n - 2) .b)))) := by
      have heq : 2 * n - d - x₁' = 2 * n - x₁ := by omega
      rw [← heq]
      exact hc₁'.to_nrSteps (by omega) (fun _ _ => Set.mem_univ _)
    have hp₁_acc : NRStepsPlus M
        (.running [] p₁
          (List.replicate (2 * n - x₁) .a ++
            (.b :: .b :: (List.replicate (2 * n) .a ++ List.replicate (4 * n - 2) .b))))
        .accept := by
      rcases hcase₁ with ⟨rfl, ha⟩ | ⟨_, _, huniv, hend⟩ |
        ⟨_, hta, p', x', y, b', hsuf, hx', hb', hp', hp'acc⟩
      · simpa using ha
      · exact Relation.TransGen.single
          (NRStep.acceptEnd (M := M) [] p₁ _ (fun z _ => huniv (Set.mem_univ z)) hend)
      · rw [hsuf]
        have hs : NRStep M
            (.running [] p₁ (List.replicate (2 * n - x₁) .a ++ (x' ++ b' :: y)))
            (.running ([] ++ (List.replicate (2 * n - x₁) .a ++ x')) p' y) := by
          rw [← List.append_assoc]
          refine NRStep.consume (M := M) [] p₁ p' (List.replicate (2 * n - x₁) .a ++ x') b' y
            (fun z hz => ?_) hb' hp'
          rcases List.mem_append.1 hz with hz | hz
          · exact (List.mem_replicate.1 hz).2 ▸ hta
          · exact hx' z hz
        exact Relation.TransGen.head (by simpa using hs) hp'acc
    have htot := hr1.trans hp₁_acc.to_reflTransGen
    exact dab_unbalanced_left_not_mem (n := n) hd_pos (by omega)
      (mem_langDab_of_nrSteps hL (by simpa [List.append_assoc] using htot))
  · push Not at hbig₁
    rcases hcase₁ with ⟨rfl, _⟩ | ⟨_, _, huniv, hend⟩ |
      ⟨_, hta₁, q₂, x', y, b', hsuf, hx', hb₁', hq₂, hq₂_acc⟩
    · omega
    · have hs1 := hc₁.to_nrSteps (m := 2 * n + 1) (by omega)
        (suffix := .b :: .b :: (List.replicate (2 * n - 1) .a ++ List.replicate (4 * n - 2) .b))
        (fun _ _ => Set.mem_univ _)
      have hs2 : NRStep M
          (.running [] p₁
            (List.replicate (2 * n + 1 - x₁) .a ++
              (.b :: .b :: (List.replicate (2 * n - 1) .a ++ List.replicate (4 * n - 2) .b))))
          .accept := NRStep.acceptEnd (M := M) [] p₁ _ (fun z _ => huniv (Set.mem_univ z)) hend
      have htot := hs1.trans (Relation.ReflTransGen.single hs2)
      exact dab_shifted_not_mem n hn
        (mem_langDab_of_nrSteps hL (by simpa [List.append_assoc] using htot))
    · have hb'_eq : b' = .b := by
        cases b' with
        | a => exact absurd hta₁ hb₁'
        | b => rfl
      subst hb'_eq
      have hx'_nil : x' = [] := by
        cases x' with
        | nil => rfl
        | cons d ds =>
          simp only [List.cons_append, List.cons.injEq] at hsuf
          exact absurd (hsuf.1 ▸ hx' d List.mem_cons_self) hb₁'
      subst hx'_nil
      simp only [List.nil_append, List.cons.injEq] at hsuf
      obtain ⟨_, rfl⟩ := hsuf
      have hq₂_acc' : NRStepsPlus M
          (.running (List.replicate (2 * n - x₁) .a) q₂
            (.b :: (List.replicate (2 * n) .a ++ List.replicate (4 * n - 2) .b))) .accept := by
        simpa using hq₂_acc
      have hreach_q₂ : ∀ m₁ m₃, x₁ ≤ m₁ →
          NRSteps M
            (.running [] M.start
              (List.replicate m₁ .a ++ [.b, .b] ++
                List.replicate m₃ .a ++ List.replicate (4 * n - 2) .b))
            (.running (List.replicate (m₁ - x₁) .a) q₂
              (.b :: (List.replicate m₃ .a ++ List.replicate (4 * n - 2) .b))) := by
        intro m₁ m₃ hm₁
        have s1 : NRSteps M
            (.running [] M.start
              (List.replicate m₁ .a ++
                (.b :: .b :: (List.replicate m₃ .a ++ List.replicate (4 * n - 2) .b))))
            (.running [] p₁
              (List.replicate (m₁ - x₁) .a ++
                (.b :: .b :: (List.replicate m₃ .a ++ List.replicate (4 * n - 2) .b)))) :=
          hc₁.to_nrSteps hm₁ (fun _ _ => Set.mem_univ _)
        have s2 : NRStep M
            (.running [] p₁
              (List.replicate (m₁ - x₁) .a ++
                (.b :: .b :: (List.replicate m₃ .a ++ List.replicate (4 * n - 2) .b))))
            (.running (List.replicate (m₁ - x₁) .a) q₂
              (.b :: (List.replicate m₃ .a ++ List.replicate (4 * n - 2) .b))) := by
          simpa using NRStep.consume (M := M) [] p₁ q₂ (List.replicate (m₁ - x₁) .a) .b
            (.b :: (List.replicate m₃ .a ++ List.replicate (4 * n - 2) .b))
            (fun z hz => (List.mem_replicate.1 hz).2 ▸ hta₁) hb₁' hq₂
        simpa [List.append_assoc] using s1.trans (Relation.ReflTransGen.single s2)
      obtain ⟨steps, hpos, hrun⟩ := exists_nrStepN_of_nrStepsPlus hq₂_acc'
      cases hrun with
      | step hstep hrest =>
        rcases TranslucentNFA.nrStep_running_cases hstep with
          ⟨q₃, x, c, y, hv, hc_eq, hx, hc, hq₃⟩ |
          ⟨r₀, targets, hc_eq, hvt, hend, hr₀⟩ |
          ⟨_, hvt, hend⟩
        · cases x with
          | nil =>
            simp only [List.nil_append, List.cons.injEq] at hv
            obtain ⟨rfl, rfl⟩ := hv
            have hq₃_acc' : NRStepsPlus M
                (.running (List.replicate (2 * n - x₁) .a) q₃
                  (List.replicate (2 * n - 0) .a ++ List.replicate (4 * n - 2 - 0) .b))
                .accept := by
              rw [hc_eq] at hrest
              exact TranslucentNFA.nrSteps_accept_iff_plus.1 (by simpa using hrest.to_nrSteps)
            have hstep_b2 : ∀ m₁ m₃, x₁ ≤ m₁ →
                NRSteps M
                  (.running [] M.start
                    (List.replicate m₁ .a ++ [.b, .b] ++
                      List.replicate m₃ .a ++ List.replicate (4 * n - 2) .b))
                  (.running (List.replicate (m₁ - x₁) .a) q₃
                    (List.replicate (m₃ - 0) .a ++ List.replicate (4 * n - 2 - 0) .b)) := by
              intro m₁ m₃ hm₁
              have hs : NRStep M
                  (.running (List.replicate (m₁ - x₁) .a) q₂
                    (.b :: (List.replicate m₃ .a ++ List.replicate (4 * n - 2) .b)))
                  (.running (List.replicate (m₁ - x₁) .a) q₃
                    (List.replicate m₃ .a ++ List.replicate (4 * n - 2) .b)) := by
                simpa using NRStep.consume (M := M) (List.replicate (m₁ - x₁) .a) q₂ q₃ [] .b
                  (List.replicate m₃ .a ++ List.replicate (4 * n - 2) .b)
                  (fun _ h => by cases h) hc hq₃
              simpa using (hreach_q₂ m₁ m₃ hm₁).trans (Relation.ReflTransGen.single hs)
            exact dab_merge_contradiction hL hn (X := x₁) (Z := 0) (w₁ := 0)
              (by omega) (by omega) hq₃_acc'
              (hstep_b2 (2 * n + 1) (2 * n - 1) (by omega))
              (fun d _ hd => hstep_b2 (2 * n) (2 * n - d) (by omega))
          | cons d ds =>
            simp only [List.cons_append, List.cons.injEq] at hv
            obtain ⟨rfl, hrest_v⟩ := hv
            have htb₂ : AB.b ∈ M.translucent q₂ := hx .b List.mem_cons_self
            have hca : c = .a := by
              cases c with
              | a => rfl
              | b => exact absurd htb₂ hc
            subst hca
            have hds_nil : ds = [] := by
              cases ds with
              | nil => rfl
              | cons e es =>
                have h2n_pos : 2 * n = (2 * n - 1) + 1 := by omega
                rw [h2n_pos, List.replicate_succ, List.cons_append, List.cons_append,
                  List.cons.injEq] at hrest_v
                exact absurd (hrest_v.1 ▸ hx e (List.mem_cons_of_mem _ List.mem_cons_self)) hc
            subst hds_nil
            have hy_eq : y = List.replicate (2 * n - 1) .a ++ List.replicate (4 * n - 2) .b := by
              have h2n_pos : 2 * n = (2 * n - 1) + 1 := by omega
              rw [h2n_pos, List.replicate_succ, List.cons_append, List.nil_append,
                List.cons.injEq] at hrest_v
              exact hrest_v.2.symm
            subst hy_eq
            have hq₃_acc' : NRStepsPlus M
                (.running (List.replicate (2 * n - x₁) .a ++ [.b]) q₃
                  (List.replicate (2 * n - 1) .a ++ List.replicate (4 * n - 2) .b)) .accept := by
              rw [hc_eq] at hrest
              exact TranslucentNFA.nrSteps_accept_iff_plus.1 (by simpa using hrest.to_nrSteps)
            obtain ⟨z₀, hz₀_le, p₃, hcz, hp₃_acc, hterm_z⟩ := extract_pureLetterChain hq₃_acc'
            have hreach_p₃ : ∀ m₁ m₃, x₁ ≤ m₁ → 1 + z₀ ≤ m₃ →
                NRSteps M
                  (.running [] M.start
                    (List.replicate m₁ .a ++ [.b, .b] ++
                      List.replicate m₃ .a ++ List.replicate (4 * n - 2) .b))
                  (.running (List.replicate (m₁ - x₁) .a ++ [.b]) p₃
                    (List.replicate (m₃ - (1 + z₀)) .a ++ List.replicate (4 * n - 2) .b)) := by
              intro m₁ m₃ hm₁ hm₃
              have hm3_split : m₃ = (m₃ - 1) + 1 := by omega
              have hs : NRStep M
                  (.running (List.replicate (m₁ - x₁) .a) q₂
                    (.b :: (List.replicate m₃ .a ++ List.replicate (4 * n - 2) .b)))
                  (.running (List.replicate (m₁ - x₁) .a ++ [.b]) q₃
                    (List.replicate (m₃ - 1) .a ++ List.replicate (4 * n - 2) .b)) := by
                rw [hm3_split, List.replicate_succ, List.cons_append]
                exact NRStep.consume (M := M) (List.replicate (m₁ - x₁) .a) q₂ q₃ [.b] .a
                  (List.replicate (m₃ - 1) .a ++ List.replicate (4 * n - 2) .b)
                  (fun z hz => by simp only [List.mem_singleton] at hz; subst hz; exact htb₂) hc hq₃
              have hs2 : NRSteps M
                  (.running (List.replicate (m₁ - x₁) .a ++ [.b]) q₃
                    (List.replicate (m₃ - 1) .a ++ List.replicate (4 * n - 2) .b))
                  (.running (List.replicate (m₁ - x₁) .a ++ [.b]) p₃
                    (List.replicate (m₃ - (1 + z₀)) .a ++ List.replicate (4 * n - 2) .b)) := by
                have heq : m₃ - 1 - z₀ = m₃ - (1 + z₀) := by omega
                rw [← heq]
                exact hcz.to_nrSteps (by omega) _ _
              exact (hreach_q₂ m₁ m₃ hm₁).trans (Relation.ReflTransGen.head hs hs2)
            by_cases hbig_z : K ≤ z₀
            · obtain ⟨z₀', hz₀'_lt, hz₀'_diff, hcz'⟩ := hcz.pump hbig_z
              set d := z₀ - z₀'
              have hd_pos : 0 < d := by omega
              have hm3_split : 2 * n - d = (2 * n - d - 1) + 1 := by omega
              have hs : NRStep M
                  (.running (List.replicate (2 * n - x₁) .a) q₂
                    (.b :: (List.replicate (2 * n - d) .a ++ List.replicate (4 * n - 2) .b)))
                  (.running (List.replicate (2 * n - x₁) .a ++ [.b]) q₃
                    (List.replicate (2 * n - d - 1) .a ++ List.replicate (4 * n - 2) .b)) := by
                rw [hm3_split, List.replicate_succ, List.cons_append]
                exact NRStep.consume (M := M) (List.replicate (2 * n - x₁) .a) q₂ q₃ [.b] .a
                  (List.replicate (2 * n - d - 1) .a ++ List.replicate (4 * n - 2) .b)
                  (fun z hz => by simp only [List.mem_singleton] at hz; subst hz; exact htb₂) hc hq₃
              have hs2 : NRSteps M
                  (.running (List.replicate (2 * n - x₁) .a ++ [.b]) q₃
                    (List.replicate (2 * n - d - 1) .a ++ List.replicate (4 * n - 2) .b))
                  (.running (List.replicate (2 * n - x₁) .a ++ [.b]) p₃
                    (List.replicate (2 * n - 1 - z₀) .a ++ List.replicate (4 * n - 2) .b)) := by
                have heq : 2 * n - d - 1 - z₀' = 2 * n - 1 - z₀ := by omega
                rw [← heq]
                exact hcz'.to_nrSteps (by omega) _ _
              have htot := (hreach_q₂ (2 * n) (2 * n - d) (by omega)).trans
                (Relation.ReflTransGen.head hs (hs2.trans hp₃_acc.to_reflTransGen))
              exact dab_unbalanced_right_not_mem hd_pos (by omega) (mem_langDab_of_nrSteps hL htot)
            · push Not at hbig_z
              have hta₃ : AB.a ∈ M.translucent p₃ := by
                rcases hterm_z with rfl | hta
                · omega
                · exact hta
              obtain ⟨st3, _, hrun3⟩ := exists_nrStepN_of_nrStepsPlus hp₃_acc
              cases hrun3 with
              | step hstep3 hrest3 =>
                rcases TranslucentNFA.nrStep_running_cases hstep3 with
                  ⟨q₄, x₃, c₃, y₃, hv3, hc3_eq, hx₃, hc₃, hq₄⟩ |
                  ⟨r₀, targets, hc3_eq, hvt3, hend3, hr₀⟩ |
                  ⟨_, hvt3, hend3⟩
                · obtain ⟨x₃', rfl, hsuf3⟩ := replicate_prefix_of_first_visible hta₃ hx₃ hc₃ hv3
                  have hc₃_b : c₃ = .b := by
                    have : c₃ ∈ List.replicate (4 * n - 2) AB.b := by rw [hsuf3]; simp
                    exact (List.mem_replicate.1 this).2
                  subst hc₃_b
                  have hx₃'_nil : x₃' = [] := by
                    cases x₃' with
                    | nil => rfl
                    | cons d ds =>
                      have hd_b : d = .b := by
                        have : d ∈ List.replicate (4 * n - 2) AB.b := by rw [hsuf3]; simp
                        exact (List.mem_replicate.1 this).2
                      subst hd_b
                      exact absurd (hx₃ .b (by simp)) hc₃
                  subst hx₃'_nil
                  have hy₃_eq : y₃ = List.replicate (4 * n - 2 - 1) .b := by
                    have h4n : 4 * n - 2 = (4 * n - 2 - 1) + 1 := by omega
                    rw [h4n, List.replicate_succ, List.nil_append, List.cons.injEq] at hsuf3
                    exact hsuf3.2.symm
                  subst hy₃_eq
                  have hq₄_acc : NRStepsPlus M
                      (.running
                        (List.replicate (2 * n - x₁) .a ++ [.b] ++
                          List.replicate (2 * n - 1 - z₀) .a) q₄
                        (List.replicate (4 * n - 2 - 1) .b)) .accept := by
                    rw [hc3_eq] at hrest3
                    exact TranslucentNFA.nrSteps_accept_iff_plus.1
                      (by simpa using hrest3.to_nrSteps)
                  obtain ⟨w₀, hw₀_le, p₄, hcb, hend_case⟩ := extract_end_b_block hq₄_acc
                  have hreach_p₄ : ∀ m₁ m₃, x₁ ≤ m₁ → 1 + z₀ ≤ m₃ →
                      NRSteps M
                        (.running [] M.start
                          (List.replicate m₁ .a ++ [.b, .b] ++
                            List.replicate m₃ .a ++ List.replicate (4 * n - 2) .b))
                        (.running
                          (List.replicate (m₁ - x₁) .a ++ [.b] ++
                            List.replicate (m₃ - (1 + z₀)) .a) p₄
                          (List.replicate (4 * n - 2 - (1 + w₀)) .b)) := by
                    intro m₁ m₃ hm₁ hm₃
                    have h4n : 4 * n - 2 = (4 * n - 2 - 1) + 1 := by omega
                    have hs : NRStep M
                        (.running (List.replicate (m₁ - x₁) .a ++ [.b]) p₃
                          (List.replicate (m₃ - (1 + z₀)) .a ++ List.replicate (4 * n - 2) .b))
                        (.running
                          (List.replicate (m₁ - x₁) .a ++ [.b] ++
                            List.replicate (m₃ - (1 + z₀)) .a) q₄
                          (List.replicate (4 * n - 2 - 1) .b)) := by
                      rw [h4n, List.replicate_succ]
                      exact NRStep.consume (M := M) (List.replicate (m₁ - x₁) .a ++ [.b]) p₃ q₄
                        (List.replicate (m₃ - (1 + z₀)) .a) .b (List.replicate (4 * n - 2 - 1) .b)
                        (fun z hz => (List.mem_replicate.1 hz).2 ▸ hta₃) hc₃ hq₄
                    have hs2 : NRSteps M
                        (.running
                          (List.replicate (m₁ - x₁) .a ++ [.b] ++
                            List.replicate (m₃ - (1 + z₀)) .a) q₄
                          (List.replicate (4 * n - 2 - 1) .b))
                        (.running
                          (List.replicate (m₁ - x₁) .a ++ [.b] ++
                            List.replicate (m₃ - (1 + z₀)) .a) p₄
                          (List.replicate (4 * n - 2 - (1 + w₀)) .b)) := by
                      have heq : 4 * n - 2 - 1 - w₀ = 4 * n - 2 - (1 + w₀) := by omega
                      rw [← heq]
                      simpa using hcb.to_nrSteps hw₀_le _ []
                    exact (hreach_p₃ m₁ m₃ hm₁ hm₃).trans (Relation.ReflTransGen.head hs hs2)
                  rcases hend_case with ⟨hend4, htb4⟩ | ⟨r₀, targets, htb4, hend4, hr₀, hr₀_acc⟩
                  · have hr := hreach_p₄ (2 * n + 1) (2 * n - 1) (by omega) (by omega)
                    have hs : NRStep M
                        (.running
                          (List.replicate (2 * n + 1 - x₁) .a ++ [.b] ++
                            List.replicate (2 * n - 1 - (1 + z₀)) .a) p₄
                          (List.replicate (4 * n - 2 - (1 + w₀)) .b)) .accept :=
                      NRStep.acceptEnd (M := M) _ p₄ _ (fun z hz => by
                        obtain ⟨hpos', rfl⟩ := List.mem_replicate.1 hz
                        exact htb4 (by omega)) hend4
                    exact dab_shifted_not_mem n hn
                      (mem_langDab_of_nrSteps hL (hr.trans (Relation.ReflTransGen.single hs)))
                  · have hr₀_acc' : NRStepsPlus M
                        (.running [] r₀
                          (List.replicate (2 * n - x₁) .a ++
                            .b :: (List.replicate (2 * n - (1 + z₀)) .a ++
                              List.replicate (4 * n - 2 - (1 + w₀)) .b))) .accept := by
                      have heq1 : 2 * n - 1 - z₀ = 2 * n - (1 + z₀) := by omega
                      have heq2 : 4 * n - 2 - 1 - w₀ = 4 * n - 2 - (1 + w₀) := by omega
                      simpa [heq1, heq2, List.append_assoc] using hr₀_acc
                    have hret4 : ∀ m₁ m₃, x₁ ≤ m₁ → 1 + z₀ ≤ m₃ →
                        NRSteps M
                          (.running [] M.start
                            (List.replicate m₁ .a ++ [.b, .b] ++
                              List.replicate m₃ .a ++ List.replicate (4 * n - 2) .b))
                          (.running [] r₀
                            (List.replicate (m₁ - x₁) .a ++
                              .b :: (List.replicate (m₃ - (1 + z₀)) .a ++
                                List.replicate (4 * n - 2 - (1 + w₀)) .b))) := by
                      intro m₁ m₃ hm₁ hm₃
                      have hs : NRStep M
                          (.running
                            (List.replicate (m₁ - x₁) .a ++ [.b] ++
                              List.replicate (m₃ - (1 + z₀)) .a) p₄
                            (List.replicate (4 * n - 2 - (1 + w₀)) .b))
                          (.running [] r₀
                            (List.replicate (m₁ - x₁) .a ++
                              .b :: (List.replicate (m₃ - (1 + z₀)) .a ++
                                List.replicate (4 * n - 2 - (1 + w₀)) .b))) := by
                        have hstep0 := NRStep.returnEnd (M := M)
                          (List.replicate (m₁ - x₁) .a ++ [.b] ++
                            List.replicate (m₃ - (1 + z₀)) .a) p₄ r₀
                          (List.replicate (4 * n - 2 - (1 + w₀)) .b) targets
                          (fun z hz => by
                            obtain ⟨hpos', rfl⟩ := List.mem_replicate.1 hz
                            exact htb4 (by omega)) hend4 hr₀
                        have heq_tape :
                            List.replicate (m₁ - x₁) AB.a ++ [AB.b] ++
                              List.replicate (m₃ - (1 + z₀)) .a ++
                              List.replicate (4 * n - 2 - (1 + w₀)) .b =
                            List.replicate (m₁ - x₁) .a ++
                              .b :: (List.replicate (m₃ - (1 + z₀)) .a ++
                                List.replicate (4 * n - 2 - (1 + w₀)) .b) := by
                          simp [List.append_assoc]
                        rwa [heq_tape] at hstep0
                      exact (hreach_p₄ m₁ m₃ hm₁ hm₃).trans (Relation.ReflTransGen.single hs)
                    exact dab_sweep2_contradiction hL hn (x₁ := x₁) (z₁ := 1 + z₀) (w₁ := 1 + w₀)
                      (by omega) (by omega) hr₀_acc'
                      (hret4 (2 * n + 1) (2 * n - 1) (by omega) (by omega))
                      (fun d _ hd => hret4 (2 * n - d) (2 * n) (by omega) (by omega))
                      (fun d _ hd => hret4 (2 * n) (2 * n - d) (by omega) (by omega))
                · have htb₃ : AB.b ∈ M.translucent p₃ :=
                    hvt3 .b (List.mem_append_right _ (List.mem_replicate.2 ⟨by omega, rfl⟩))
                  have hrest3' : NRStepsPlus M
                      (.running [] r₀
                        (List.replicate (2 * n - x₁) .a ++
                          .b :: (List.replicate (2 * n - (1 + z₀)) .a ++
                            List.replicate (4 * n - 2 - 0) .b))) .accept := by
                    rw [hc3_eq] at hrest3
                    have heq : 2 * n - 1 - z₀ = 2 * n - (1 + z₀) := by omega
                    have h := TranslucentNFA.nrSteps_accept_iff_plus.1
                      (by simpa [List.append_assoc] using hrest3.to_nrSteps)
                    simpa [heq] using h
                  have hret3 : ∀ m₁ m₃, x₁ ≤ m₁ → 1 + z₀ ≤ m₃ →
                      NRSteps M
                        (.running [] M.start
                          (List.replicate m₁ .a ++ [.b, .b] ++
                            List.replicate m₃ .a ++ List.replicate (4 * n - 2) .b))
                        (.running [] r₀
                          (List.replicate (m₁ - x₁) .a ++
                            .b :: (List.replicate (m₃ - (1 + z₀)) .a ++
                              List.replicate (4 * n - 2 - 0) .b))) := by
                    intro m₁ m₃ hm₁ hm₃
                    have hs : NRStep M
                        (.running (List.replicate (m₁ - x₁) .a ++ [.b]) p₃
                          (List.replicate (m₃ - (1 + z₀)) .a ++ List.replicate (4 * n - 2) .b))
                        (.running [] r₀
                          (List.replicate (m₁ - x₁) .a ++
                            .b :: (List.replicate (m₃ - (1 + z₀)) .a ++
                              List.replicate (4 * n - 2 - 0) .b))) := by
                      have hstep0 := NRStep.returnEnd (M := M)
                        (List.replicate (m₁ - x₁) .a ++ [.b]) p₃ r₀
                        (List.replicate (m₃ - (1 + z₀)) .a ++ List.replicate (4 * n - 2) .b) targets
                        (fun z _ => by cases z <;> assumption) hend3 hr₀
                      have heq_tape :
                          List.replicate (m₁ - x₁) AB.a ++ [AB.b] ++
                            (List.replicate (m₃ - (1 + z₀)) .a ++ List.replicate (4 * n - 2) .b) =
                          List.replicate (m₁ - x₁) .a ++
                            .b :: (List.replicate (m₃ - (1 + z₀)) .a ++
                              List.replicate (4 * n - 2 - 0) .b) := by
                        simp [List.append_assoc]
                      rwa [heq_tape] at hstep0
                    exact (hreach_p₃ m₁ m₃ hm₁ hm₃).trans (Relation.ReflTransGen.single hs)
                  exact dab_sweep2_contradiction hL hn (x₁ := x₁) (z₁ := 1 + z₀) (w₁ := 0)
                    (by omega) (by omega) hrest3'
                    (hret3 (2 * n + 1) (2 * n - 1) (by omega) (by omega))
                    (fun d _ hd => hret3 (2 * n - d) (2 * n) (by omega) (by omega))
                    (fun d _ hd => hret3 (2 * n) (2 * n - d) (by omega) (by omega))
                · have htb₃ : AB.b ∈ M.translucent p₃ :=
                    hvt3 .b (List.mem_append_right _ (List.mem_replicate.2 ⟨by omega, rfl⟩))
                  have hr := hreach_p₃ (2 * n + 1) (2 * n - 1) (by omega) (by omega)
                  have hs : NRStep M
                      (.running (List.replicate (2 * n + 1 - x₁) .a ++ [.b]) p₃
                        (List.replicate (2 * n - 1 - (1 + z₀)) .a ++
                          List.replicate (4 * n - 2) .b)) .accept :=
                    NRStep.acceptEnd (M := M) _ p₃ _ (fun z _ => by cases z <;> assumption) hend3
                  exact dab_shifted_not_mem n hn
                    (mem_langDab_of_nrSteps hL (hr.trans (Relation.ReflTransGen.single hs)))
        · have htb₂ : AB.b ∈ M.translucent q₂ := hvt .b (by simp)
          have hta₂ : AB.a ∈ M.translucent q₂ :=
            hvt .a (List.mem_cons_of_mem _
              (List.mem_append_left _ (List.mem_replicate.2 ⟨by omega, rfl⟩)))
          have hrest' : NRStepsPlus M
              (.running [] r₀
                (List.replicate (2 * n - x₁) .a ++
                  .b :: (List.replicate (2 * n - 0) .a ++ List.replicate (4 * n - 2 - 0) .b)))
              .accept := by
            rw [hc_eq] at hrest
            exact TranslucentNFA.nrSteps_accept_iff_plus.1 (by simpa using hrest.to_nrSteps)
          have hret : ∀ m₁ m₃, x₁ ≤ m₁ →
              NRSteps M
                (.running [] M.start
                  (List.replicate m₁ .a ++ [.b, .b] ++
                    List.replicate m₃ .a ++ List.replicate (4 * n - 2) .b))
                (.running [] r₀
                  (List.replicate (m₁ - x₁) .a ++
                    .b :: (List.replicate (m₃ - 0) .a ++ List.replicate (4 * n - 2 - 0) .b))) := by
            intro m₁ m₃ hm₁
            have hs : NRStep M
                (.running (List.replicate (m₁ - x₁) .a) q₂
                  (.b :: (List.replicate m₃ .a ++ List.replicate (4 * n - 2) .b)))
                (.running [] r₀
                  (List.replicate (m₁ - x₁) .a ++
                    .b :: (List.replicate m₃ .a ++ List.replicate (4 * n - 2) .b))) :=
              NRStep.returnEnd (M := M) _ q₂ r₀ _ targets
                (fun z _ => by cases z <;> assumption) hend hr₀
            simpa using (hreach_q₂ m₁ m₃ hm₁).trans (Relation.ReflTransGen.single hs)
          exact dab_sweep2_contradiction hL hn (x₁ := x₁) (z₁ := 0) (w₁ := 0)
            (by omega) (by omega) hrest' (hret (2 * n + 1) (2 * n - 1) (by omega))
            (fun d _ hd => hret (2 * n - d) (2 * n) (by omega))
            (fun d _ hd => hret (2 * n) (2 * n - d) (by omega))
        · have htb₂ : AB.b ∈ M.translucent q₂ := hvt .b (by simp)
          have hta₂ : AB.a ∈ M.translucent q₂ :=
            hvt .a (List.mem_cons_of_mem _
              (List.mem_append_left _ (List.mem_replicate.2 ⟨by omega, rfl⟩)))
          have hr := hreach_q₂ (2 * n + 1) (2 * n - 1) (by omega)
          have hs : NRStep M
              (.running (List.replicate (2 * n + 1 - x₁) .a) q₂
                (.b :: (List.replicate (2 * n - 1) .a ++ List.replicate (4 * n - 2) .b)))
              .accept :=
            NRStep.acceptEnd (M := M) _ q₂ _ (fun z _ => by cases z <;> assumption) hend
          exact dab_shifted_not_mem n hn
            (mem_langDab_of_nrSteps hL (hr.trans (Relation.ReflTransGen.single hs)))

/-! ### Non-closure under intersection with regular languages and complementation -/

/-- `ℒ(nrNFAwtl)` is not closed under intersection with regular languages. -/
theorem nrnfawtl_not_closed_inter_regular :
    ¬ ∀ (α : Type) [Fintype α] (L R : Language α),
      IsNRNFAwtlLanguage L → R.IsRegular → IsNRNFAwtlLanguage (L ⊓ R) := by
  intro hclosed
  have h1 : IsNRNFAwtlLanguage langEq :=
    isNRNFAwtlLanguage_of_isNRDFAwtlLanguage
      (isNRDFAwtlLanguage_of_isDFAwtlLanguage langEq_isDFAwtlLanguage)
  exact langDab_not_isNRNFAwtlLanguage (hclosed AB langEq langDoubleAB h1 langDoubleAB_isRegular)

/-- `ℒ(nrDFAwtl)` is not closed under intersection with regular languages. -/
theorem nrdfawtl_not_closed_inter_regular :
    ¬ ∀ (α : Type) [Fintype α] (L R : Language α),
      IsNRDFAwtlLanguage L → R.IsRegular → IsNRDFAwtlLanguage (L ⊓ R) := by
  intro hclosed
  have h1 : IsNRDFAwtlLanguage langEq :=
    isNRDFAwtlLanguage_of_isDFAwtlLanguage langEq_isDFAwtlLanguage
  exact langDab_not_isNRNFAwtlLanguage
    (isNRNFAwtlLanguage_of_isNRDFAwtlLanguage
      (hclosed AB langEq langDoubleAB h1 langDoubleAB_isRegular))

/-- **Corollary 1** (`cor:nrnfawtl-not-closed-compl`): The family `ℒ(nrNFAwtl)` is not closed
under complementation. -/
theorem nrnfawtl_not_closed_compl :
    ¬ ∀ (α : Type) [Fintype α] (L : Language α),
      IsNRNFAwtlLanguage L → IsNRNFAwtlLanguage Lᶜ := by
  intro hcompl
  have hEq : IsNRNFAwtlLanguage langEq :=
    isNRNFAwtlLanguage_of_isNRDFAwtlLanguage
      (isNRDFAwtlLanguage_of_isDFAwtlLanguage langEq_isDFAwtlLanguage)
  have hR : IsNRNFAwtlLanguage langDoubleAB :=
    isNRNFAwtlLanguage_of_isRegular langDoubleAB_isRegular
  have hU : IsNRNFAwtlLanguage (langEqᶜ + langDoubleABᶜ) :=
    isNRNFAwtlLanguage_add (hcompl AB langEq hEq) (hcompl AB langDoubleAB hR)
  have hInter : IsNRNFAwtlLanguage (langEqᶜ + langDoubleABᶜ)ᶜ :=
    hcompl AB _ hU
  have heq : (langEqᶜ + langDoubleABᶜ)ᶜ = langDab := by
    ext w
    change w ∉ langEqᶜ + langDoubleABᶜ ↔ w ∈ langEq ∧ w ∈ langDoubleAB
    rw [Language.mem_add]
    change ¬(w ∉ langEq ∨ w ∉ langDoubleAB) ↔ w ∈ langEq ∧ w ∈ langDoubleAB
    tauto
  rw [heq] at hInter
  exact langDab_not_isNRNFAwtlLanguage hInter

end

end Papers.arxiv_2606_26683
