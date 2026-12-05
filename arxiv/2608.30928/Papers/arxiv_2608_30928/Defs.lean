module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Nicol, "Further Remarks on Separating
   Words", arXiv:2608.30928, https://arxiv.org/abs/2608.30928. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Basic.Real.Basic
public import Mathlib.Computability.DFA
public import Mathlib.Computability.NFA
public import Mathlib.Data.Fintype.Basic

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.List.Rotate
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Primorial
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Separating Words

Foundational definitions and general lemmas for the Lean 4 formalization of John W. Nicol,
"Further Remarks on Separating Words" (`arXiv:2608.30928`).

## Main definitions

* `DFASeparates`, `sep`: deterministic separation by complete DFAs (`Mathlib.Computability.DFA`).
* `NFASeparates`, `nsep`: nondeterministic separation by single-initial-state NFAs
  (`Mathlib.Computability.NFA`).
* `S`, `R`, `A`, `H`: worst-case deterministic separation, conjugate separation, nondeterministic
  orientation asymmetry, and deterministic-to-nondeterministic separation ratio.
* `diffWord`, `isBoundary`, `diffRuns`, `listHammingDist`: difference word, boundaries, runs of
  differences, and Hamming distance for binary words.

## Main results

* `nsep_reverse`: nondeterministic separation is invariant under word reversal.
* `sep_le_two_pow_nsep`: determinization upper bound `sep w x ≤ 2 ^ nsep w x`.
* `card_boundaries_eq_two_mul_diffRuns`: a difference word with `d` runs has `2 * d` boundaries.
* `exists_prime_not_dvd_bound`: Chebyshev-based bound producing a small prime not dividing `M`.
-/

public section

namespace Papers.arxiv_2608_30928

/-! ### Deterministic separation (`sep`) -/

/-- A complete DFA `M` separates words `w` and `x` if it accepts one and rejects the other. -/
def DFASeparates {α σ : Type*} (M : DFA α σ) (w x : List α) : Prop :=
  (w ∈ M.accepts) ≠ (x ∈ M.accepts)

theorem dfaSeparates_iff {α σ : Type*} {M : DFA α σ} {w x : List α} :
    DFASeparates M w x ↔ (w ∈ M.accepts) ≠ (x ∈ M.accepts) :=
  Iff.rfl

theorem dfaSeparates_symm {α σ : Type*} {M : DFA α σ} {w x : List α}
    (h : DFASeparates M w x) : DFASeparates M x w :=
  h.symm

theorem dfaSeparates_compl_iff {α σ : Type*} {M : DFA α σ} {w x : List α} :
    DFASeparates Mᶜ w x ↔ DFASeparates M w x := by
  simp only [DFASeparates, DFA.accepts_compl]
  change ((w ∉ M.accepts) ≠ (x ∉ M.accepts)) ↔ ((w ∈ M.accepts) ≠ (x ∈ M.accepts))
  tauto

theorem dfaSeparates_reindex_iff {α σ σ' : Type*} (e : σ ≃ σ') {M : DFA α σ} {w x : List α} :
    DFASeparates (M.reindex e) w x ↔ DFASeparates M w x := by
  simp only [DFASeparates, DFA.accepts_reindex]

theorem dfaSeparates_of_eval_ne {α σ : Type*} (M : DFA α σ) {w x : List α}
    (hne : M.eval w ≠ M.eval x) :
    DFASeparates ({ step := M.step, start := M.start, accept := {M.eval w} } : DFA α σ) w x := by
  change (M.eval w ∈ ({M.eval w} : Set σ)) ≠ (M.eval x ∈ ({M.eval w} : Set σ))
  simp [hne.symm]

/-- The number of states in the smallest complete DFA separating `w` and `x`
(equals `0` when `w = x`). -/
noncomputable def sep {α : Type*} (w x : List α) : ℕ :=
  sInf {n : ℕ | ∃ M : DFA α (Fin n), DFASeparates M w x}

/-- Exact-match prefix DFA on `Fin (w.length + 2)` accepting precisely `{w}`. -/
private def exactMatchDFA {α : Type*} [DecidableEq α] (w : List α) :
    DFA α (Fin (w.length + 2)) where
  step s a :=
    if h : s.val < w.length then
      if w[s.val] = a then ⟨s.val + 1, by omega⟩ else ⟨w.length + 1, by omega⟩
    else ⟨w.length + 1, by omega⟩
  start := ⟨0, by omega⟩
  accept := {⟨w.length, by omega⟩}

private theorem exactMatchDFA_eval {α : Type*} [DecidableEq α] (w u : List α) :
    (exactMatchDFA w).eval u =
      if h : u.length ≤ w.length ∧ u = w.take u.length then
        ⟨u.length, by omega⟩
      else ⟨w.length + 1, by omega⟩ := by
  induction u using List.reverseRecOn with
  | nil =>
    simp [exactMatchDFA]
  | append_singleton u a ih =>
    rw [DFA.eval_append_singleton, ih]
    split_ifs with h1 h2 h3
    · have hlen : u.length < w.length := by
        have := h2.1
        simp only [List.length_append, List.length_singleton] at this
        omega
      have ha : w[u.length] = a := by
        have htake := congrArg (fun l ↦ l[u.length]?) h2.2
        simp only [List.getElem?_append_right (le_refl _), Nat.sub_self,
          List.getElem?_cons_zero, List.getElem?_take_of_lt (show u.length < (u ++ [a]).length by
            simp), List.getElem?_eq_getElem hlen, Option.some.injEq] at htake
        exact htake.symm
      dsimp only [exactMatchDFA]
      simp [hlen, ha]
    · by_cases hlen : u.length < w.length
      · have hne : w[u.length] ≠ a := by
          intro ha
          apply h2
          refine ⟨by simp; omega, ?_⟩
          have htake : w.take (u.length + 1) = w.take u.length ++ [w[u.length]] :=
            List.take_add_one (i := u.length) (l := w) ▸ by simp [List.getElem?_eq_getElem hlen]
          rw [List.length_append, List.length_singleton, htake, ← h1.2, ha]
        dsimp only [exactMatchDFA]
        simp [hlen, hne]
      · dsimp only [exactMatchDFA]
        simp [hlen]
    · exfalso
      apply h1
      have hlen : u.length ≤ w.length := by
        have := h3.1
        simp only [List.length_append, List.length_singleton] at this
        omega
      refine ⟨hlen, ?_⟩
      have htake := congrArg (List.take u.length) h3.2
      simp only [List.take_left, List.take_take, List.length_append, List.length_singleton,
        Nat.min_eq_left (Nat.le_succ u.length)] at htake
      exact htake
    · dsimp only [exactMatchDFA]
      simp

private theorem exactMatchDFA_mem_accepts {α : Type*} [DecidableEq α] (w u : List α) :
    u ∈ (exactMatchDFA w).accepts ↔ u = w := by
  rw [DFA.mem_accepts, exactMatchDFA_eval]
  change (if h : u.length ≤ w.length ∧ u = w.take u.length then
    (⟨u.length, by omega⟩ : Fin (w.length + 2)) else ⟨w.length + 1, by omega⟩) ∈
      ({⟨w.length, by omega⟩} : Set (Fin (w.length + 2))) ↔ u = w
  simp only [Set.mem_singleton_iff]
  split_ifs with h
  · constructor
    · intro heq
      have hlen : u.length = w.length := congrArg Fin.val heq
      rw [h.2, hlen, List.take_length]
    · rintro rfl
      rfl
  · constructor
    · intro heq
      have : w.length + 1 = w.length := congrArg Fin.val heq
      omega
    · rintro rfl
      exfalso
      exact h ⟨le_refl _, List.take_length.symm⟩

theorem sep_set_nonempty {α : Type*} {w x : List α} (hne : w ≠ x) :
    {n : ℕ | ∃ M : DFA α (Fin n), DFASeparates M w x}.Nonempty := by
  classical
  refine ⟨w.length + 2, exactMatchDFA w, ?_⟩
  simp only [DFASeparates, exactMatchDFA_mem_accepts]
  simp [hne.symm]

theorem sep_eq_zero_of_eq {α : Type*} (w : List α) : sep w w = 0 := by
  have hempty : {n : ℕ | ∃ M : DFA α (Fin n), DFASeparates M w w} = ∅ := by
    ext n
    simp [DFASeparates]
  simp [sep, hempty]

theorem sep_symm {α : Type*} (w x : List α) : sep w x = sep x w := by
  unfold sep
  congr 1
  ext n
  constructor <;> rintro ⟨M, hM⟩ <;> exact ⟨M, hM.symm⟩

theorem sep_le_card {α σ : Type*} [Fintype σ] {M : DFA α σ} {w x : List α}
    (h : DFASeparates M w x) : sep w x ≤ Fintype.card σ := by
  apply Nat.sInf_le
  exact ⟨M.reindex (Fintype.equivFin σ), (dfaSeparates_reindex_iff _).mpr h⟩

theorem sep_le_length_add_two {α : Type*} {w x : List α} (hne : w ≠ x) :
    sep w x ≤ w.length + 2 := by
  classical
  have h := sep_le_card (M := exactMatchDFA w) (w := w) (x := x) (by
    simp only [DFASeparates, exactMatchDFA_mem_accepts]
    simp [hne.symm])
  simpa using h

theorem exists_dfa_separating {α : Type*} {w x : List α} (hne : w ≠ x) :
    ∃ M : DFA α (Fin (sep w x)), DFASeparates M w x :=
  Nat.sInf_mem (sep_set_nonempty hne)

theorem two_le_sep {α : Type*} {w x : List α} (hne : w ≠ x) : 2 ≤ sep w x := by
  obtain ⟨M, hM⟩ := exists_dfa_separating hne
  by_contra hlt
  push Not at hlt
  have hle : sep w x ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
  · exact Fin.elim0 (h0 ▸ M.start)
  · have heq : M.eval w = M.eval x := by
      apply Fin.ext
      have hw := (M.eval w).isLt
      have hx := (M.eval x).isLt
      omega
    apply hM
    simp [DFA.mem_accepts, heq]

theorem lt_sep_of_forall_not_separates {α : Type*} {w x : List α} {N : ℕ} (hne : w ≠ x)
    (h : ∀ m ≤ N, ∀ M : DFA α (Fin m), ¬ DFASeparates M w x) : N < sep w x := by
  obtain ⟨M, hM⟩ := exists_dfa_separating hne
  by_contra hle
  push Not at hle
  exact h (sep w x) hle M hM

theorem sep_le_append_right {α : Type*} {w x suf : List α} (hne : w ≠ x) :
    sep w x ≤ sep (w ++ suf) (x ++ suf) := by
  have hne' : w ++ suf ≠ x ++ suf := fun h ↦ hne (List.append_left_inj _ |>.mp h)
  obtain ⟨M, hM⟩ := exists_dfa_separating hne'
  have heval : M.eval w ≠ M.eval x := by
    intro heq
    apply hM
    simp only [DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append]
    change (M.evalFrom (M.eval w) suf ∈ M.accept) = (M.evalFrom (M.eval x) suf ∈ M.accept)
    rw [heq]
  have hle := sep_le_card (dfaSeparates_of_eval_ne M heval)
  simpa using hle

/-! ### Nondeterministic separation (`nsep`) -/

/-- A single-initial-state NFA `M` accepts `w` and rejects `x`. -/
def NFASeparates {α σ : Type*} (M : NFA α σ) (w x : List α) : Prop :=
  (∃ q₀ : σ, M.start = {q₀}) ∧ w ∈ M.accepts ∧ x ∉ M.accepts

theorem nfaSeparates_iff {α σ : Type*} {M : NFA α σ} {w x : List α} :
    NFASeparates M w x ↔ (∃ q₀ : σ, M.start = {q₀}) ∧ w ∈ M.accepts ∧ x ∉ M.accepts :=
  Iff.rfl

/-- The number of states in the smallest single-initial-state NFA accepting `w` and rejecting `x`
(equals `0` when `w = x`). -/
noncomputable def nsep {α : Type*} (w x : List α) : ℕ :=
  sInf {n : ℕ | ∃ M : NFA α (Fin n), NFASeparates M w x}

/-- Reindexing the state space of an NFA along an equivalence. -/
private def nfaReindex {α σ σ' : Type*} (e : σ ≃ σ') (M : NFA α σ) : NFA α σ' where
  step s a := e '' M.step (e.symm s) a
  start := e '' M.start
  accept := e '' M.accept

private theorem nfaReindex_stepSet {α σ σ' : Type*} (e : σ ≃ σ') (M : NFA α σ)
    (S : Set σ) (a : α) :
    (nfaReindex e M).stepSet (e '' S) a = e '' M.stepSet S a := by
  ext s'
  simp only [NFA.mem_stepSet, nfaReindex, Set.mem_image]
  constructor
  · rintro ⟨t', ⟨t, ht, rfl⟩, u, hu, rfl⟩
    simp only [Equiv.symm_apply_apply] at hu
    exact ⟨u, ⟨t, ht, hu⟩, rfl⟩
  · rintro ⟨u, ⟨t, ht, hu⟩, rfl⟩
    exact ⟨e t, ⟨t, ht, rfl⟩, u, by simpa using hu, rfl⟩

private theorem nfaReindex_evalFrom {α σ σ' : Type*} (e : σ ≃ σ') (M : NFA α σ)
    (S : Set σ) (u : List α) :
    (nfaReindex e M).evalFrom (e '' S) u = e '' M.evalFrom S u := by
  induction u generalizing S with
  | nil => simp
  | cons a u ih =>
    simp only [NFA.evalFrom_cons, nfaReindex_stepSet, ih]

private theorem nfaReindex_accepts {α σ σ' : Type*} (e : σ ≃ σ') (M : NFA α σ) :
    (nfaReindex e M).accepts = M.accepts := by
  ext u
  rw [NFA.mem_accepts, NFA.mem_accepts]
  change (∃ s' ∈ e '' M.accept, s' ∈ (nfaReindex e M).evalFrom (e '' M.start) u) ↔ _
  rw [nfaReindex_evalFrom]
  simp only [Set.mem_image]
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, t, ht, heq⟩
    exact ⟨s, hs, e.injective heq ▸ ht⟩
  · rintro ⟨s, hs, ht⟩
    exact ⟨e s, ⟨s, hs, rfl⟩, s, ht, rfl⟩

private theorem nfaSeparates_reindex {α σ σ' : Type*} (e : σ ≃ σ') {M : NFA α σ}
    {w x : List α} (h : NFASeparates M w x) :
    NFASeparates (nfaReindex e M) w x := by
  rcases h with ⟨⟨q₀, hstart⟩, hw, hx⟩
  refine ⟨⟨e q₀, ?_⟩, ?_, ?_⟩
  · simp [nfaReindex, hstart]
  · rwa [nfaReindex_accepts]
  · rwa [nfaReindex_accepts]

/-- Restricting a multi-start NFA accepting `w` and rejecting `x` to a single start state
preserves separation on the same state set. -/
theorem exists_singleStart_of_nfa_accepts_not_accepts {α σ : Type*} {M : NFA α σ}
    {w x : List α} (hw : w ∈ M.accepts) (hx : x ∉ M.accepts) :
    ∃ M' : NFA α σ, NFASeparates M' w x := by
  rw [NFA.mem_accepts] at hw
  rcases hw with ⟨f, hf, hreach⟩
  rw [NFA.mem_evalFrom_iff_exists] at hreach
  rcases hreach with ⟨q₀, hq₀, hreach⟩
  refine ⟨{ step := M.step, start := {q₀}, accept := M.accept }, ⟨q₀, rfl⟩, ?_, ?_⟩
  · exact ⟨f, hf, hreach⟩
  · intro hx'
    apply hx
    rcases hx' with ⟨f', hf', hreach'⟩
    change f' ∈ M.evalFrom {q₀} x at hreach'
    exact ⟨f', hf', NFA.mem_evalFrom_iff_exists.mpr ⟨q₀, hq₀, hreach'⟩⟩

theorem nsep_le_card {α σ : Type*} [Fintype σ] {M : NFA α σ} {w x : List α}
    (h : NFASeparates M w x) : nsep w x ≤ Fintype.card σ := by
  apply Nat.sInf_le
  exact ⟨nfaReindex (Fintype.equivFin σ) M, nfaSeparates_reindex _ h⟩

theorem nsep_le_card_of_accepts {α σ : Type*} [Fintype σ] {M : NFA α σ} {w x : List α}
    (hw : w ∈ M.accepts) (hx : x ∉ M.accepts) : nsep w x ≤ Fintype.card σ := by
  obtain ⟨M', hM'⟩ := exists_singleStart_of_nfa_accepts_not_accepts hw hx
  exact nsep_le_card hM'

theorem nsep_eq_zero_of_eq {α : Type*} (w : List α) : nsep w w = 0 := by
  have hempty : {n : ℕ | ∃ M : NFA α (Fin n), NFASeparates M w w} = ∅ := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
    intro M hM
    exact hM.2.2 hM.2.1
  simp [nsep, hempty]

theorem nsep_le_sep {α : Type*} (w x : List α) : nsep w x ≤ sep w x := by
  by_cases h : w = x
  · subst h
    simp [nsep_eq_zero_of_eq, sep_eq_zero_of_eq]
  · obtain ⟨M, hM⟩ := exists_dfa_separating h
    by_cases hw : w ∈ M.accepts
    · have hx : x ∉ M.accepts := fun hx ↦ hM (by simp [hw, hx])
      have hsep : NFASeparates M.toNFA w x :=
        ⟨⟨M.start, rfl⟩, by simpa using hw, by simpa using hx⟩
      simpa using nsep_le_card hsep
    · have hx : x ∈ M.accepts := by
        by_contra hx
        exact hM (by simp [hw, hx])
      have hsep : NFASeparates (Mᶜ).toNFA w x :=
        ⟨⟨Mᶜ.start, rfl⟩,
          by rw [DFA.toNFA_correct, DFA.accepts_compl]; exact hw,
          by rw [DFA.toNFA_correct, DFA.accepts_compl]; exact not_not.mpr hx⟩
      simpa using nsep_le_card hsep

theorem nsep_set_nonempty {α : Type*} {w x : List α} (hne : w ≠ x) :
    {n : ℕ | ∃ M : NFA α (Fin n), NFASeparates M w x}.Nonempty := by
  classical
  refine ⟨w.length + 2, (exactMatchDFA w).toNFA, ⟨(exactMatchDFA w).start, rfl⟩, ?_, ?_⟩
  · simp [exactMatchDFA_mem_accepts]
  · simp [exactMatchDFA_mem_accepts, hne.symm]

theorem exists_nfa_separating {α : Type*} {w x : List α} (hne : w ≠ x) :
    ∃ M : NFA α (Fin (nsep w x)), NFASeparates M w x :=
  Nat.sInf_mem (nsep_set_nonempty hne)

theorem one_le_nsep {α : Type*} {w x : List α} (hne : w ≠ x) : 1 ≤ nsep w x := by
  obtain ⟨M, ⟨q₀, _⟩, _, _⟩ := exists_nfa_separating hne
  by_contra hlt
  push Not at hlt
  have h0 : nsep w x = 0 := by omega
  exact Fin.elim0 (h0 ▸ q₀)

/-- Allowing arbitrary sets of initial states does not change `nsep w x`. -/
theorem nsep_eq_sInf_general {α : Type*} (w x : List α) :
    nsep w x = sInf {n : ℕ | ∃ M : NFA α (Fin n), w ∈ M.accepts ∧ x ∉ M.accepts} := by
  unfold nsep
  congr 1
  ext n
  constructor
  · rintro ⟨M, _, hw, hx⟩
    exact ⟨M, hw, hx⟩
  · rintro ⟨M, hw, hx⟩
    exact exists_singleStart_of_nfa_accepts_not_accepts hw hx

/-- Determinization upper bound: `sep w x ≤ 2 ^ nsep w x`. -/
theorem sep_le_two_pow_nsep {α : Type*} {w x : List α} (hne : w ≠ x) :
    sep w x ≤ 2 ^ nsep w x := by
  classical
  obtain ⟨M, _, hw, hx⟩ := exists_nfa_separating hne
  have hD : DFASeparates M.toDFA w x := by
    simp only [DFASeparates, NFA.toDFA_correct]
    intro heq
    exact hx (heq ▸ hw)
  have hle := sep_le_card hD
  simpa [Fintype.card_set] using hle

/-- Nondeterministic separation is invariant under reversal (`main.tex` §4.2, L467–479). -/
theorem nsep_reverse {α : Type*} (w x : List α) : nsep w.reverse x.reverse = nsep w x := by
  suffices hle : ∀ u v : List α, nsep u.reverse v.reverse ≤ nsep u v from
    le_antisymm (hle w x) (by simpa [List.reverse_reverse] using hle w.reverse x.reverse)
  intro u v
  by_cases huv : u = v
  · subst huv
    simp [nsep_eq_zero_of_eq]
  · obtain ⟨M, ⟨q₀, hstart⟩, hu, hv⟩ := exists_nfa_separating huv
    have hu' : ∃ f ∈ M.accept, f ∈ M.evalFrom {q₀} u := by
      simpa [NFA.mem_accepts, hstart] using hu
    rcases hu' with ⟨f, hf, hreach⟩
    let Mrev : NFA α (Fin (nsep u v)) :=
      { step := M.reverse.step
        start := {f}
        accept := {q₀} }
    have hstep : ∀ (S : Set (Fin (nsep u v))) (t : List α),
        Mrev.evalFrom S t = M.reverse.evalFrom S t := fun _ _ ↦ rfl
    have hsep : NFASeparates Mrev u.reverse v.reverse := by
      refine ⟨⟨f, rfl⟩, ?_, ?_⟩
      · refine ⟨q₀, rfl, ?_⟩
        change q₀ ∈ Mrev.evalFrom {f} u.reverse
        rw [hstep]
        by_contra hnot
        have hdisj : Disjoint {q₀} (M.reverse.evalFrom {f} u.reverse) := by
          simpa [Set.disjoint_singleton_left] using hnot
        have hdisj' := NFA.disjoint_evalFrom_reverse hdisj
        rw [List.reverse_reverse, Set.disjoint_singleton_left] at hdisj'
        exact hdisj' hreach
      · intro hacc
        rcases hacc with ⟨s, hs, hreach'⟩
        rw [Set.mem_singleton_iff] at hs
        subst hs
        change s ∈ Mrev.evalFrom {f} v.reverse at hreach'
        rw [hstep] at hreach'
        have hnotdisj : ¬ Disjoint {s} (M.reverse.evalFrom {f} v.reverse) := by
          simp [Set.disjoint_singleton_left, hreach']
        rw [NFA.disjoint_evalFrom_reverse_iff, List.reverse_reverse,
          Set.disjoint_singleton_left, not_not] at hnotdisj
        exact hv ⟨f, hf, by change f ∈ M.evalFrom M.start v; rwa [hstart]⟩
    simpa using nsep_le_card hsep

/-! ### Extremal functions `S`, `R`, `A`, `H` -/

/-- Exact-length worst-case DFA separation complexity `S(n)`. -/
noncomputable def S (n : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ w x : List Bool, w.length = n ∧ x.length = n ∧ w ≠ x ∧ sep w x = m}

/-- Worst-case DFA separation complexity `R(n, k)` between length-`n` words and their
left cyclic shift by `k`. -/
noncomputable def R (n k : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ W : List Bool, W.length = n ∧ W ≠ W.rotate k ∧ sep W (W.rotate k) = m}

/-- Maximum reverse-direction NFA separation `A(q)` given forward NFA separation at most `q`. -/
noncomputable def A (q : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ w x : List Bool,
    w.length = x.length ∧ w ≠ x ∧ nsep x w ≤ q ∧ nsep w x = m}

/-- Worst-case ratio `H(L)` of deterministic to nondeterministic separation at common length `L`. -/
noncomputable def H (L : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ w x : List Bool,
    w.length = L ∧ x.length = L ∧ w ≠ x ∧ r = (sep w x : ℝ) / (nsep w x : ℝ)}

theorem S_bddAbove (n : ℕ) :
    BddAbove {m : ℕ | ∃ w x : List Bool, w.length = n ∧ x.length = n ∧ w ≠ x ∧ sep w x = m} := by
  refine ⟨n + 2, ?_⟩
  rintro m ⟨w, x, hw, _, hne, rfl⟩
  exact hw ▸ sep_le_length_add_two hne

theorem R_bddAbove (n k : ℕ) :
    BddAbove {m : ℕ | ∃ W : List Bool, W.length = n ∧ W ≠ W.rotate k ∧ sep W (W.rotate k) = m} := by
  refine ⟨n + 2, ?_⟩
  rintro m ⟨W, hW, hne, rfl⟩
  exact hW ▸ sep_le_length_add_two hne

theorem A_bddAbove (q : ℕ) :
    BddAbove {m : ℕ | ∃ w x : List Bool,
      w.length = x.length ∧ w ≠ x ∧ nsep x w ≤ q ∧ nsep w x = m} := by
  refine ⟨2 ^ q, ?_⟩
  rintro m ⟨w, x, _, hne, hq, rfl⟩
  calc nsep w x ≤ sep w x := nsep_le_sep w x
    _ = sep x w := sep_symm w x
    _ ≤ 2 ^ nsep x w := sep_le_two_pow_nsep hne.symm
    _ ≤ 2 ^ q := Nat.pow_le_pow_right (by omega) hq

theorem H_bddAbove (L : ℕ) :
    BddAbove {r : ℝ | ∃ w x : List Bool,
      w.length = L ∧ x.length = L ∧ w ≠ x ∧ r = (sep w x : ℝ) / (nsep w x : ℝ)} := by
  refine ⟨(L + 2 : ℝ), ?_⟩
  rintro r ⟨w, x, hw, _, hne, rfl⟩
  have h1 : (1 : ℝ) ≤ (nsep w x : ℝ) := by exact_mod_cast one_le_nsep hne
  have h2 : (sep w x : ℝ) ≤ (L + 2 : ℝ) := by exact_mod_cast (hw ▸ sep_le_length_add_two hne)
  exact (div_le_iff₀ (by positivity)).mpr (by nlinarith)

theorem sep_le_S {n : ℕ} {w x : List Bool} (hw : w.length = n) (hx : x.length = n)
    (hne : w ≠ x) : sep w x ≤ S n :=
  le_csSup (S_bddAbove n) ⟨w, x, hw, hx, hne, rfl⟩

theorem S_le {n B : ℕ}
    (h : ∀ w x : List Bool, w.length = n → x.length = n → w ≠ x → sep w x ≤ B) :
    S n ≤ B := by
  by_cases hne : {m : ℕ | ∃ w x : List Bool,
      w.length = n ∧ x.length = n ∧ w ≠ x ∧ sep w x = m}.Nonempty
  · exact csSup_le hne (by rintro m ⟨w, x, hw, hx, hwx, rfl⟩; exact h w x hw hx hwx)
  · rw [S, Set.not_nonempty_iff_eq_empty.mp hne]
    simp

theorem sep_rotate_le_R {n k : ℕ} {W : List Bool} (hW : W.length = n)
    (hne : W ≠ W.rotate k) : sep W (W.rotate k) ≤ R n k :=
  le_csSup (R_bddAbove n k) ⟨W, hW, hne, rfl⟩

theorem R_le {n k B : ℕ}
    (h : ∀ W : List Bool, W.length = n → W ≠ W.rotate k → sep W (W.rotate k) ≤ B) :
    R n k ≤ B := by
  by_cases hne : {m : ℕ | ∃ W : List Bool,
      W.length = n ∧ W ≠ W.rotate k ∧ sep W (W.rotate k) = m}.Nonempty
  · exact csSup_le hne (by rintro m ⟨W, hW, hWne, rfl⟩; exact h W hW hWne)
  · rw [R, Set.not_nonempty_iff_eq_empty.mp hne]
    simp

theorem nsep_le_A {q : ℕ} {w x : List Bool} (hlen : w.length = x.length) (hne : w ≠ x)
    (hq : nsep x w ≤ q) : nsep w x ≤ A q :=
  le_csSup (A_bddAbove q) ⟨w, x, hlen, hne, hq, rfl⟩

theorem A_le_two_pow (q : ℕ) : A q ≤ 2 ^ q := by
  by_cases hne : {m : ℕ | ∃ w x : List Bool,
      w.length = x.length ∧ w ≠ x ∧ nsep x w ≤ q ∧ nsep w x = m}.Nonempty
  · exact csSup_le hne (A_bddAbove q).choose_spec |> fun _ ↦
      csSup_le hne (by
        rintro m ⟨w, x, _, hwx, hq, rfl⟩
        calc nsep w x ≤ sep w x := nsep_le_sep w x
          _ = sep x w := sep_symm w x
          _ ≤ 2 ^ nsep x w := sep_le_two_pow_nsep hwx.symm
          _ ≤ 2 ^ q := Nat.pow_le_pow_right (by omega) hq)
  · rw [A, Set.not_nonempty_iff_eq_empty.mp hne]
    simp

theorem ratio_le_H {L : ℕ} {w x : List Bool} (hw : w.length = L) (hx : x.length = L)
    (hne : w ≠ x) : (sep w x : ℝ) / (nsep w x : ℝ) ≤ H L :=
  le_csSup (H_bddAbove L) ⟨w, x, hw, hx, hne, rfl⟩

/-! ### Difference word, boundaries, runs of differences, and Hamming distance -/

/-- The bitwise XOR difference word `Δ = w ⊕ x` of two binary words. -/
def diffWord (w x : List Bool) : List Bool :=
  List.zipWith xor w x

@[simp]
theorem diffWord_length (w x : List Bool) :
    (diffWord w x).length = min w.length x.length := by
  simp [diffWord]

theorem diffWord_getElem {w x : List Bool} {i : ℕ} (hi : i < (diffWord w x).length) :
    (diffWord w x)[i] = xor (w[i]'(by simp [diffWord] at hi; omega))
      (x[i]'(by simp [diffWord] at hi; omega)) := by
  simp [diffWord]

/-- The bit immediately before index `i` in `Δ`, padded with `false` at `i = 0` and past the end. -/
def prevBit (Δ : List Bool) : ℕ → Bool
  | 0 => false
  | i + 1 => Δ[i]?.getD false

@[simp]
theorem prevBit_zero (Δ : List Bool) : prevBit Δ 0 = false := by rfl

@[simp]
theorem prevBit_succ (Δ : List Bool) (i : ℕ) : prevBit Δ (i + 1) = Δ[i]?.getD false := by rfl

/-- Position `i` is a boundary of `Δ` if `Δ_{i-1} ≠ Δ_i` (with `Δ_{-1} = Δ_n = false`). -/
def isBoundary (Δ : List Bool) (i : ℕ) : Prop :=
  prevBit Δ i ≠ Δ[i]?.getD false

theorem isBoundary_iff (Δ : List Bool) (i : ℕ) :
    isBoundary Δ i ↔ prevBit Δ i ≠ Δ[i]?.getD false := by
  rfl

/-- Position `i` starts a maximal run of `true`s in `Δ`. -/
def isRunStart (Δ : List Bool) (i : ℕ) : Prop :=
  prevBit Δ i = false ∧ Δ[i]?.getD false = true

/-- Position `i` ends a maximal run of `true`s in `Δ`. -/
def isRunEnd (Δ : List Bool) (i : ℕ) : Prop :=
  prevBit Δ i = true ∧ Δ[i]?.getD false = false

/-- Local decidability for `isBoundary`, `isRunStart`, `isRunEnd`. -/
instance instDecidableIsBoundary (Δ : List Bool) (i : ℕ) : Decidable (isBoundary Δ i) :=
  inferInstanceAs (Decidable (prevBit Δ i ≠ Δ[i]?.getD false))

instance instDecidableIsRunStart (Δ : List Bool) (i : ℕ) : Decidable (isRunStart Δ i) :=
  inferInstanceAs (Decidable (prevBit Δ i = false ∧ Δ[i]?.getD false = true))

instance instDecidableIsRunEnd (Δ : List Bool) (i : ℕ) : Decidable (isRunEnd Δ i) :=
  inferInstanceAs (Decidable (prevBit Δ i = true ∧ Δ[i]?.getD false = false))

/-- The number of maximal runs of `true`s in a binary word `Δ`. -/
def numRuns (Δ : List Bool) : ℕ :=
  ((Finset.range Δ.length).filter (isRunStart Δ)).card

/-- The number of runs of differences between equal-length binary words `w` and `x`. -/
def diffRuns (w x : List Bool) : ℕ :=
  numRuns (diffWord w x)

/-- The set of boundaries of a binary word `Δ` in `{0, ..., Δ.length}`. -/
def boundarySet (Δ : List Bool) : Finset ℕ :=
  (Finset.range (Δ.length + 1)).filter (isBoundary Δ)

theorem boundarySet_eq_filter (Δ : List Bool) :
    boundarySet Δ = (Finset.range (Δ.length + 1)).filter (isBoundary Δ) := by
  rfl

theorem mem_boundarySet_iff {Δ : List Bool} {i : ℕ} :
    i ∈ boundarySet Δ ↔ i < Δ.length + 1 ∧ isBoundary Δ i := by
  simp [boundarySet]

/-- The Hamming distance between two binary words (number of positions where `diffWord` is `true`).
-/
def listHammingDist (w x : List Bool) : ℕ :=
  ((Finset.range (diffWord w x).length).filter (fun i ↦ (diffWord w x)[i]?.getD false = true)).card

theorem listHammingDist_eq_card (w x : List Bool) :
    listHammingDist w x =
      ((Finset.range (diffWord w x).length).filter
        (fun i ↦ (diffWord w x)[i]?.getD false = true)).card := by
  rfl

theorem listHammingDist_self (w : List Bool) : listHammingDist w w = 0 := by
  unfold listHammingDist
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i hi
  have hi' : i < (diffWord w w).length := Finset.mem_range.mp hi
  rw [List.getElem?_eq_getElem hi', Option.getD_some, diffWord_getElem hi']
  simp

theorem numRuns_le_count_true (Δ : List Bool) :
    numRuns Δ ≤ ((Finset.range Δ.length).filter (fun i ↦ Δ[i]?.getD false = true)).card := by
  unfold numRuns
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_range, isRunStart] at hi ⊢
  exact ⟨hi.1, hi.2.2⟩

theorem diffRuns_le_listHammingDist (w x : List Bool) :
    diffRuns w x ≤ listHammingDist w x :=
  numRuns_le_count_true (diffWord w x)

theorem card_boundarySet_eq_two_mul_numRuns (Δ : List Bool) :
    (boundarySet Δ).card = 2 * numRuns Δ := by
  let starts := (Finset.range (Δ.length + 1)).filter (isRunStart Δ)
  let ends := (Finset.range (Δ.length + 1)).filter (isRunEnd Δ)
  have hstarts_eq : starts = (Finset.range Δ.length).filter (isRunStart Δ) := by
    ext i
    simp only [starts, Finset.mem_filter, Finset.mem_range, isRunStart]
    constructor
    · rintro ⟨hi, h0, h1⟩
      refine ⟨?_, h0, h1⟩
      by_contra hge
      have hge' : Δ.length ≤ i := by omega
      simp [List.getElem?_eq_none hge'] at h1
    · rintro ⟨hi, h0, h1⟩
      exact ⟨by omega, h0, h1⟩
  have hdisj : Disjoint starts ends := by
    rw [Finset.disjoint_left]
    intro i hs he
    simp only [starts, ends, Finset.mem_filter, isRunStart, isRunEnd] at hs he
    exact Bool.false_ne_true (hs.2.1.symm.trans he.2.1)
  have hunion : boundarySet Δ = starts ∪ ends := by
    ext i
    simp only [boundarySet, starts, ends, Finset.mem_union, Finset.mem_filter,
      isBoundary, isRunStart, isRunEnd]
    cases prevBit Δ i <;> cases Δ[i]?.getD false <;> simp
  have hcard_eq : starts.card = ends.card := by
    let val : ℕ → ℤ := fun i ↦ if Δ[i]?.getD false then 1 else 0
    let pval : ℕ → ℤ := fun i ↦ if prevBit Δ i then 1 else 0
    have hstep : ∀ i : ℕ, val i - pval i =
        (if isRunStart Δ i then (1 : ℤ) else 0) - (if isRunEnd Δ i then 1 else 0) := by
      intro i
      rcases h1 : prevBit Δ i with _ | _ <;> rcases h2 : Δ[i]?.getD false with _ | _ <;>
        simp [val, pval, isRunStart, isRunEnd, h1, h2]
    have htele : ∑ i ∈ Finset.range (Δ.length + 1), (val i - pval i) = 0 := by
      have hsub : ∀ n : ℕ, ∑ i ∈ Finset.range (n + 1), (val i - pval i) = val n := by
        intro n
        induction n with
        | zero =>
          rw [Nat.zero_add, Finset.sum_range_one]
          simp [val, pval, prevBit]
        | succ k ih =>
          rw [Finset.sum_range_succ, ih]
          have hp : pval (k + 1) = val k := rfl
          linarith
      rw [hsub Δ.length]
      simp [val]
    have hsum : ∑ i ∈ Finset.range (Δ.length + 1), (val i - pval i) =
        (starts.card : ℤ) - (ends.card : ℤ) := by
      simp_rw [hstep, Finset.sum_sub_distrib, Finset.sum_boole, starts, ends]
    omega
  rw [hunion, Finset.card_union_of_disjoint hdisj, ← hcard_eq, hstarts_eq, numRuns]
  omega

theorem card_boundarySet_diffWord (w x : List Bool) :
    (boundarySet (diffWord w x)).card = 2 * diffRuns w x :=
  card_boundarySet_eq_two_mul_numRuns (diffWord w x)

theorem diffRuns_pos_of_ne {w x : List Bool} (hlen : w.length = x.length) (hne : w ≠ x) :
    0 < diffRuns w x := by
  have hdiff_ne : ∃ i : ℕ, ∃ hi : i < (diffWord w x).length, (diffWord w x)[i]'hi = true := by
    by_contra hall
    push Not at hall
    apply hne
    apply List.ext_getElem hlen
    intro i hi1 hi2
    have hi : i < (diffWord w x).length := by simp [diffWord, hlen, hi2]
    have hfalse : (diffWord w x)[i]'hi = false := by
      cases hval : (diffWord w x)[i]'hi
      · rfl
      · exact False.elim (hall i hi hval)
    rw [diffWord_getElem hi] at hfalse
    cases h1 : w[i]'hi1 <;> cases h2 : x[i]'hi2 <;> simp_all
  let P : ℕ → Prop := fun i ↦ ∃ hi : i < (diffWord w x).length, (diffWord w x)[i] = true
  classical
  let i₀ := Nat.find hdiff_ne
  have hi₀ : P i₀ := Nat.find_spec hdiff_ne
  have hstart : isRunStart (diffWord w x) i₀ := by
    refine ⟨?_, ?_⟩
    · cases h : i₀ with
      | zero => rfl
      | succ k =>
        have hklt : k < (diffWord w x).length := by have := hi₀.1; omega
        have hkmin : ¬ P k := Nat.find_min hdiff_ne (by omega)
        have hkf : (diffWord w x)[k] = false := by
          cases hv : (diffWord w x)[k]
          · rfl
          · exact False.elim (hkmin ⟨hklt, hv⟩)
        simp [prevBit, List.getElem?_eq_getElem hklt, hkf]
    · simp [List.getElem?_eq_getElem hi₀.1, hi₀.2]
  exact Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi₀.1, hstart⟩⟩

/-! ### Chebyshev prime-nondivisor bound -/

/-- Using Mathlib's Chebyshev lower bound for `θ` (`Chebyshev.psi_ge_of_seven_le` and
`Chebyshev.psi_sub_theta_le_mul_sqrt`), there exists an absolute constant `C > 0` such that
for every `M ≥ 1` and every `x ≥ 1` with `Real.logb 2 M ≤ x`, there is a prime `p ≤ C * x`
that does not divide `M`. -/
theorem exists_prime_not_dvd_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ), 0 < M → ∀ (x : ℝ), 1 ≤ x → Real.logb 2 M ≤ x →
      ∃ p : ℕ, p.Prime ∧ ¬ (p ∣ M) ∧ (p : ℝ) ≤ C * x := by
  obtain ⟨K, hK⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let K' : ℝ := max K 0
  have hK' : ∀ y : ℝ, Chebyshev.psi y - Chebyshev.theta y ≤ K' * Real.sqrt y := by
    intro y
    calc Chebyshev.psi y - Chebyshev.theta y
        ≤ K * Real.sqrt y := hK y
      _ ≤ K' * Real.sqrt y := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg y)
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  let N₀ : ℕ := max 7 (Nat.ceil ((2 * K' / Real.log 2) ^ 2) + 1)
  have htheta_lin : ∀ m : ℕ, N₀ ≤ m → (m : ℝ) * (Real.log 2 / 2) ≤ Chebyshev.theta m := by
    intro m hm
    have hm7 : 7 ≤ m := le_trans (le_max_left _ _) hm
    have hpsi : (m : ℝ) * Real.log 2 ≤ Chebyshev.psi m := Chebyshev.psi_ge_of_seven_le hm7
    have hdiff : Chebyshev.psi m - Chebyshev.theta m ≤ K' * Real.sqrt m := hK' m
    have hK_le : K' * Real.sqrt m ≤ (m : ℝ) * (Real.log 2 / 2) := by
      have hm_ge : (2 * K' / Real.log 2) ^ 2 ≤ (m : ℝ) := by
        have hceil : Nat.ceil ((2 * K' / Real.log 2) ^ 2) ≤ m := by
          have : Nat.ceil ((2 * K' / Real.log 2) ^ 2) + 1 ≤ m := le_trans (le_max_right _ _) hm
          omega
        exact le_trans (Nat.le_ceil _) (by exact_mod_cast hceil)
      have hsqrt_ge : 2 * K' / Real.log 2 ≤ Real.sqrt m := by
        have hnonneg : 0 ≤ 2 * K' / Real.log 2 := by
          apply div_nonneg
          · have : 0 ≤ K' := le_max_right _ _
            linarith
          · exact hlog2_pos.le
        rw [← Real.sqrt_sq hnonneg]
        exact Real.sqrt_le_sqrt hm_ge
      have hmul : K' ≤ (Real.log 2 / 2) * Real.sqrt m := by
        have h1 := (div_le_iff₀ hlog2_pos).mp hsqrt_ge
        linarith
      have hsqrt_nonneg : 0 ≤ Real.sqrt m := Real.sqrt_nonneg m
      have hm_nonneg : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      calc K' * Real.sqrt m
          ≤ ((Real.log 2 / 2) * Real.sqrt m) * Real.sqrt m :=
            mul_le_mul_of_nonneg_right hmul hsqrt_nonneg
        _ = (Real.log 2 / 2) * (Real.sqrt m * Real.sqrt m) := by ring
        _ = (Real.log 2 / 2) * (m : ℝ) := by rw [Real.mul_self_sqrt hm_nonneg]
        _ = (m : ℝ) * (Real.log 2 / 2) := by ring
    linarith
  refine ⟨(N₀ : ℝ) + 4, by positivity, fun M hM x hx hMx ↦ ?_⟩
  let m : ℕ := max N₀ (Nat.ceil (2 * x) + 1)
  have hm_ge_N₀ : N₀ ≤ m := le_max_left _ _
  have hm_gt : 2 * x < (m : ℝ) := by
    have h1 : Nat.ceil (2 * x) + 1 ≤ m := le_max_right _ _
    have h2 : 2 * x ≤ (Nat.ceil (2 * x) : ℝ) := Nat.le_ceil (2 * x)
    have h3 : (Nat.ceil (2 * x) : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast h1
    linarith
  have hm_le : (m : ℝ) ≤ ((N₀ : ℝ) + 4) * x := by
    rcases le_total N₀ (Nat.ceil (2 * x) + 1) with hle | hle
    · rw [show m = Nat.ceil (2 * x) + 1 from max_eq_right hle]
      have hceil_lt : (Nat.ceil (2 * x) : ℝ) < 2 * x + 1 := Nat.ceil_lt_add_one (by linarith)
      push_cast
      nlinarith
    · rw [show m = N₀ from max_eq_left hle]
      nlinarith
  have hlogM_lt : Real.log M < Chebyshev.theta m := by
    have hlogM_le : Real.log M ≤ x * Real.log 2 := by
      have h1 : Real.log M / Real.log 2 ≤ x := by simpa [Real.logb] using hMx
      exact (div_le_iff₀ hlog2_pos).mp h1
    have h1 : x * Real.log 2 < (m : ℝ) * (Real.log 2 / 2) := by nlinarith
    exact lt_of_le_of_lt hlogM_le (lt_of_lt_of_le h1 (htheta_lin m hm_ge_N₀))
  have hM_lt_prim : M < primorial m := by
    rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast] at hlogM_lt
    have hcast : (M : ℝ) < (primorial m : ℝ) := by
      by_contra hge
      push Not at hge
      have hlog : Real.log (primorial m : ℝ) ≤ Real.log (M : ℝ) :=
        Real.log_le_log (by exact_mod_cast primorial_pos m) hge
      linarith
    exact_mod_cast hcast
  have hnot_dvd : ¬ (primorial m ∣ M) := fun hdvd ↦
    not_le_of_gt hM_lt_prim (Nat.le_of_dvd hM hdvd)
  have hex : ∃ p ∈ Nat.primesLE m, ¬ (p ∣ M) := by
    by_contra hall
    push Not at hall
    apply hnot_dvd
    rw [primorial_eq_prod_primesLE]
    have hprod_dvd : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) → (∀ p ∈ s, p ∣ M) → ∏ p ∈ s, p ∣ M := by
      intro s
      induction s using Finset.cons_induction with
      | empty => intros; simp
      | cons a s ha ih =>
        intro hpr hdvd
        rw [Finset.prod_cons]
        have ha_pr : a.Prime := hpr a (Finset.mem_cons_self a s)
        have ha_dvd : a ∣ M := hdvd a (Finset.mem_cons_self a s)
        have hs_dvd : ∏ p ∈ s, p ∣ M :=
          ih (fun p hp ↦ hpr p (Finset.mem_cons_of_mem hp))
            (fun p hp ↦ hdvd p (Finset.mem_cons_of_mem hp))
        have hcop : Nat.Coprime a (∏ p ∈ s, p) :=
          Nat.Coprime.prod_right fun p hp ↦
            (Nat.coprime_primes ha_pr (hpr p (Finset.mem_cons_of_mem hp))).mpr
              (fun heq ↦ ha (heq ▸ hp))
        exact hcop.mul_dvd_of_dvd_of_dvd ha_dvd hs_dvd
    exact hprod_dvd (Nat.primesLE m) (fun _ hp ↦ Nat.prime_of_mem_primesLE hp) hall
  rcases hex with ⟨p, hp, hndvd⟩
  refine ⟨p, Nat.prime_of_mem_primesLE hp, hndvd, ?_⟩
  have hpm : (p : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_of_mem_primesLE hp
  exact le_trans hpm hm_le

end Papers.arxiv_2608_30928

end
