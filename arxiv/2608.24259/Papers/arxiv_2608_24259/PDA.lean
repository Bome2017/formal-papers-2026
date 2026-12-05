module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni Pighizzini, "Turn Complexity and
   Bounded Languages", arXiv:2608.24259, https://arxiv.org/abs/2608.24259, DOI:
   https://doi.org/10.4204/EPTCS.451.18. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Computability.Language
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.List
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Count
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.Linarith

/-!
# Pushdown Automata, Turn Complexity, and Bounded Languages

This module formalizes the foundational definitions from Section 2 (`\label{sec:prel}`) of
Giovanni Pighizzini, *Turn Complexity and Bounded Languages* (`arXiv:2608.24259`):

- Pushdown automata accepting by empty store (`PDA`), configurations (`PDA.Config`), one-step
  transitions (`PDA.Step`), computations (`PDA.Run`, `PDA.AcceptingRun`), accepted languages
  (`PDA.language`), and deterministic pushdown automata (`PDA.IsDeterministic`).
- Turns in a computation (`IsTurnAt`, `countTurns`), equivalence with the phase-tracking counter
  (`Phase`, `countTurnsPhase`), and stuttering invariance under stationary moves.
- Turn complexity measures (`Definition \ref{def:turns}`): weak acceptance in `k` turns
  (`PDA.AcceptsInTurns`), acceptance in `t(n)` turns (`PDA.AcceptsInTurnBound`), acceptance in a
  finite number of turns (`PDA.AcceptsInFiniteTurns`), exact weak turn complexity
  (`PDA.weakTurnComplexity`), and exact `accept` turn complexity (`PDA.acceptTurnComplexity`),
  together with `ℕ∞` asymptotic predicates (`IsBigOConstENat`, `IsBigOLinearENat`,
  `IsLittleOLinearENat`).
- Word-bounded, letter-bounded, and strictly letter-bounded languages (`wordBoundedLang`,
  `IsWordBounded`, `IsLetterBounded`, `IsStrictlyLetterBounded`), the Parikh map (`parikhWord`,
  `parikhImage`), and the one-to-one correspondence between strictly letter-bounded languages and
  their Parikh images.
-/

public section

namespace Papers.arxiv_2608_24259

open Asymptotics Filter

/-! ### Turns in a sequence of pushdown heights -/

/-- A turn closes at step `j → j + 1` in a stack-height sequence `hs` when there exists `i < j`
such that `hs[i] < hs[i + 1] = ⋯ = hs[j] > hs[j + 1]`. -/
@[expose] def IsTurnAt (hs : List ℕ) (j : ℕ) : Prop :=
  ∃ h : j + 1 < hs.length, ∃ i : ℕ, ∃ hi : i < j,
    hs[i]'(by omega) < hs[i + 1]'(by omega) ∧
    (∀ r : ℕ, ∀ hr : r < j, i + 1 ≤ r → hs[r]'(by omega) = hs[r + 1]'(by omega)) ∧
    hs[j + 1]'h < hs[j]'(by omega)

instance instDecidableIsTurnAt (hs : List ℕ) (j : ℕ) : Decidable (IsTurnAt hs j) :=
  if h : j + 1 < hs.length then
    decidable_of_iff
      (∃ i : Fin j,
        hs[i.val]'(by omega) < hs[i.val + 1]'(by omega) ∧
        (∀ r : Fin j, i.val + 1 ≤ r.val →
          hs[r.val]'(by omega) = hs[r.val + 1]'(by omega)) ∧
        hs[j + 1]'h < hs[j]'(by omega))
      (by
        constructor
        · rintro ⟨i, h1, h2, h3⟩
          exact ⟨h, i.val, i.isLt, h1, fun r hr hle ↦ h2 ⟨r, hr⟩ hle, h3⟩
        · rintro ⟨_, i, hi, h1, h2, h3⟩
          exact ⟨⟨i, hi⟩, h1, fun r hle ↦ h2 r.val r.isLt hle, h3⟩)
  else
    isFalse fun ⟨h', _⟩ ↦ h h'

/-- The number of turns in a sequence of pushdown stack heights. -/
def countTurns (hs : List ℕ) : ℕ :=
  ((List.range hs.length).filter fun j ↦ decide (IsTurnAt hs j)).length

/-- The phase of the pushdown store tracked by a finite control: unmarked (`none`),
increasing (`inc`), or decreasing (`dec`). -/
inductive Phase where
  /-- No increasing move has yet occurred. -/
  | none
  /-- The most recent height-changing move was an increase. -/
  | inc
  /-- The most recent height-changing move was a decrease after an increase. -/
  | dec
  deriving DecidableEq, Repr

/-- Update the tracked phase across a single move from stack height `h₁` to `h₂`. -/
@[expose] def updatePhase (ph : Phase) (h₁ h₂ : ℕ) : Phase :=
  if h₁ < h₂ then .inc
  else if h₂ < h₁ then (if ph = .none then .none else .dec)
  else ph

/-- Whether a move from height `h₁` to `h₂` in phase `ph` completes a turn. -/
@[expose] def isTurnStep (ph : Phase) (h₁ h₂ : ℕ) : Bool :=
  ph == .inc && decide (h₂ < h₁)

/-- Auxiliary fold computing the final `(phase, turnCount)` from an initial phase and height. -/
@[expose] def phaseCountAux : Phase → ℕ → List ℕ → Phase × ℕ
  | ph, _, [] => (ph, 0)
  | ph, h₁, h₂ :: rest =>
      let res := phaseCountAux (updatePhase ph h₁ h₂) h₂ rest
      (res.1, res.2 + if isTurnStep ph h₁ h₂ then 1 else 0)

/-- Final phase and turn count of a height sequence computed by phase tracking. -/
@[expose] def phaseCount : List ℕ → Phase × ℕ
  | [] => (.none, 0)
  | h :: rest => phaseCountAux .none h rest

/-- The final phase of a height sequence. -/
def endPhase (hs : List ℕ) : Phase := (phaseCount hs).1

/-- The turn count of a height sequence computed by phase tracking. -/
def countTurnsPhase (hs : List ℕ) : ℕ := (phaseCount hs).2

theorem countTurnsPhase_eq (hs : List ℕ) : countTurnsPhase hs = (phaseCount hs).2 := by rfl

@[simp] theorem updatePhase_self (ph : Phase) (h : ℕ) : updatePhase ph h h = ph := by
  simp [updatePhase]

@[simp] theorem isTurnStep_self (ph : Phase) (h : ℕ) : isTurnStep ph h h = false := by
  simp [isTurnStep]

theorem updatePhase_of_lt (ph : Phase) {h₁ h₂ : ℕ} (h : h₁ < h₂) :
    updatePhase ph h₁ h₂ = .inc := by
  simp [updatePhase, h]

theorem updatePhase_of_gt_none {h₁ h₂ : ℕ} (h : h₂ < h₁) :
    updatePhase .none h₁ h₂ = .none := by
  simp [updatePhase, h, Nat.not_lt.2 (le_of_lt h)]

theorem updatePhase_of_gt_inc {h₁ h₂ : ℕ} (h : h₂ < h₁) :
    updatePhase .inc h₁ h₂ = .dec := by
  simp [updatePhase, h, Nat.not_lt.2 (le_of_lt h)]

theorem updatePhase_of_gt_dec {h₁ h₂ : ℕ} (h : h₂ < h₁) :
    updatePhase .dec h₁ h₂ = .dec := by
  simp [updatePhase, h, Nat.not_lt.2 (le_of_lt h)]

theorem updatePhase_of_gt (ph : Phase) {h₁ h₂ : ℕ} (h : h₂ < h₁) :
    updatePhase ph h₁ h₂ = if ph = .none then .none else .dec := by
  simp [updatePhase, h, Nat.not_lt.2 (le_of_lt h)]

theorem updatePhase_none_of_ge {h₁ h₂ : ℕ} (h : h₂ ≤ h₁) :
    updatePhase .none h₁ h₂ = .none := by
  simp [updatePhase, Nat.not_lt.2 h]

theorem updatePhase_dec_of_ge {h₁ h₂ : ℕ} (h : h₂ ≤ h₁) :
    updatePhase .dec h₁ h₂ = .dec := by
  simp [updatePhase, Nat.not_lt.2 h]

theorem isTurnStep_inc_of_gt {h₁ h₂ : ℕ} (h : h₂ < h₁) :
    isTurnStep .inc h₁ h₂ = true := by
  simp [isTurnStep, h]

theorem isTurnStep_of_le (ph : Phase) {h₁ h₂ : ℕ} (h : h₁ ≤ h₂) :
    isTurnStep ph h₁ h₂ = false := by
  simp [isTurnStep, Nat.not_lt.2 h]

theorem isTurnStep_none (h₁ h₂ : ℕ) : isTurnStep .none h₁ h₂ = false := by
  simp [isTurnStep]

theorem isTurnStep_dec (h₁ h₂ : ℕ) : isTurnStep .dec h₁ h₂ = false := by
  simp [isTurnStep]

theorem phaseCountAux_nil (ph : Phase) (h : ℕ) : phaseCountAux ph h [] = (ph, 0) := rfl

theorem phaseCountAux_cons (ph : Phase) (h₁ h₂ : ℕ) (rest : List ℕ) :
    phaseCountAux ph h₁ (h₂ :: rest) =
      let res := phaseCountAux (updatePhase ph h₁ h₂) h₂ rest
      (res.1, res.2 + if isTurnStep ph h₁ h₂ then 1 else 0) := rfl

theorem phaseCount_nil : phaseCount [] = (.none, 0) := rfl

theorem phaseCount_cons (h : ℕ) (rest : List ℕ) :
    phaseCount (h :: rest) = phaseCountAux .none h rest := rfl

private lemma phaseCountAux_append (ph : Phase) (h₀ : ℕ) (xs : List ℕ) (h : ℕ) :
    phaseCountAux ph h₀ (xs ++ [h]) =
      let r := phaseCountAux ph h₀ xs
      (updatePhase r.1 ((h₀ :: xs).getLast (List.cons_ne_nil _ _)) h,
       r.2 + if isTurnStep r.1 ((h₀ :: xs).getLast (List.cons_ne_nil _ _)) h then 1 else 0) := by
  induction xs generalizing ph h₀ with
  | nil =>
    simp only [List.nil_append, phaseCountAux, List.getLast_singleton, zero_add]
    rfl
  | cons x xs ih =>
    simp only [List.cons_append, phaseCountAux, ih]
    have hlast : (h₀ :: x :: xs).getLast (List.cons_ne_nil _ _) =
        (x :: xs).getLast (List.cons_ne_nil _ _) := rfl
    rw [hlast]
    refine Prod.ext rfl ?_
    dsimp only
    exact Nat.add_right_comm _ _ _

/-- Phase-count update when appending a single height to a nonempty sequence. -/
theorem phaseCount_append_singleton (hs : List ℕ) (hne : hs ≠ []) (h : ℕ) :
    phaseCount (hs ++ [h]) =
      let r := phaseCount hs
      (updatePhase r.1 (hs.getLast hne) h,
       r.2 + if isTurnStep r.1 (hs.getLast hne) h then 1 else 0) := by
  cases hs with
  | nil => exact absurd rfl hne
  | cons h₀ xs => exact phaseCountAux_append .none h₀ xs h

/-- `endPhase hs = .inc` iff the last strictly height-changing move in `hs` was an increase. -/
theorem endPhase_eq_inc_iff (hs : List ℕ) :
    endPhase hs = .inc ↔
      ∃ i : ℕ, ∃ h : i + 1 < hs.length,
        hs[i] < hs[i + 1] ∧
        ∀ r : ℕ, i + 1 ≤ r → ∀ hr : r + 1 < hs.length, hs[r] = hs[r + 1] := by
  induction hs using List.reverseRecOn with
  | nil =>
    simp [endPhase, phaseCount]
  | append_singleton xs x ih =>
    cases xs with
    | nil =>
      simp [endPhase, phaseCount, phaseCountAux]
    | cons h₀ ys =>
      set hs := h₀ :: ys
      have hne : hs ≠ [] := List.cons_ne_nil _ _
      have hlast : hs.getLast hne = hs[hs.length - 1]'(by simp [hs]) := by
        rw [List.getLast_eq_getElem]
      have hend : endPhase (hs ++ [x]) = updatePhase (endPhase hs) (hs.getLast hne) x := by
        simp [endPhase, phaseCount_append_singleton hs hne x]
      rw [hend, hlast]
      set m := hs.length - 1
      have hm : m + 1 = hs.length := by simp [m, hs]
      have hlen : (hs ++ [x]).length = hs.length + 1 := by simp
      have hget_m : (hs ++ [x])[m]'(by omega) = hs[m]'(by omega) :=
        List.getElem_append_left (by omega)
      have hget_m1 : (hs ++ [x])[m + 1]'(by omega) = x := by
        rw [List.getElem_append_right (by omega : hs.length ≤ m + 1)]
        simp [hm]
      by_cases hlt : hs[m] < x
      · have hup : updatePhase (endPhase hs) hs[m] x = .inc := by simp [updatePhase, hlt]
        rw [hup]
        simp only [true_iff]
        refine ⟨m, by omega, ?_, ?_⟩
        · rw [hget_m, hget_m1]; exact hlt
        · intro r hr1 hr2
          omega
      · by_cases hgt : x < hs[m]
        · have hup : updatePhase (endPhase hs) hs[m] x ≠ .inc := by
            simp only [updatePhase, hlt, ↓reduceIte, hgt]
            split_ifs <;> decide
          refine ⟨fun h ↦ absurd h hup, ?_⟩
          rintro ⟨i, hi, hi_lt, hconst⟩
          by_cases him : i = m
          · subst him
            rw [hget_m, hget_m1] at hi_lt
            omega
          · have hr := hconst m (by omega) (by omega)
            rw [hget_m, hget_m1] at hr
            omega
        · have heq : hs[m] = x := by omega
          have hup : updatePhase (endPhase hs) hs[m] x = endPhase hs := by
            simp [updatePhase, hlt, hgt]
          rw [hup, ih]
          constructor
          · rintro ⟨i, hi, hi_lt, hconst⟩
            refine ⟨i, by omega, ?_, ?_⟩
            · simpa [List.getElem_append_left (by omega : i < hs.length),
                List.getElem_append_left hi] using hi_lt
            · intro r hr1 hr2
              by_cases hrm : r = m
              · subst hrm
                rw [hget_m, hget_m1]
                exact heq
              · have hr' : r + 1 < hs.length := by omega
                simpa [List.getElem_append_left (by omega : r < hs.length),
                  List.getElem_append_left hr'] using hconst r hr1 hr'
          · rintro ⟨i, hi, hi_lt, hconst⟩
            have him : i ≠ m := by
              rintro rfl
              rw [hget_m, hget_m1] at hi_lt
              omega
            refine ⟨i, by omega, ?_, ?_⟩
            · simpa [List.getElem_append_left (by omega : i < hs.length),
                List.getElem_append_left (by omega : i + 1 < hs.length)] using hi_lt
            · intro r hr1 hr2
              have := hconst r hr1 (by omega)
              simpa [List.getElem_append_left (by omega : r < hs.length),
                List.getElem_append_left hr2] using this

/-- The phase-tracking turn counter equals the direct turn count `countTurns`. -/
theorem countTurnsPhase_eq_countTurns (hs : List ℕ) : countTurnsPhase hs = countTurns hs := by
  induction hs using List.reverseRecOn with
  | nil => simp [countTurnsPhase, phaseCount, countTurns]
  | append_singleton xs x ih =>
    cases xs with
    | nil =>
      simp [countTurnsPhase, phaseCount, phaseCountAux, countTurns, IsTurnAt]
    | cons h₀ ys =>
      set hs := h₀ :: ys
      have hne : hs ≠ [] := List.cons_ne_nil _ _
      have hstep : countTurnsPhase (hs ++ [x]) =
          countTurnsPhase hs + if isTurnStep (endPhase hs) (hs.getLast hne) x then 1 else 0 := by
        simp only [countTurnsPhase, endPhase, phaseCount_append_singleton hs hne x]
        rfl
      rw [hstep, ih]
      unfold countTurns
      rw [List.length_append, List.length_singleton, List.range_succ, List.filter_append,
        List.length_append]
      have hpref : (List.range hs.length).filter (fun j ↦ decide (IsTurnAt (hs ++ [x]) j)) =
          (List.range (hs.length - 1)).filter (fun j ↦ decide (IsTurnAt hs j)) ++
            if IsTurnAt (hs ++ [x]) (hs.length - 1) then [hs.length - 1] else [] := by
        have hlen_pos : 0 < hs.length := by simp [hs]
        conv_lhs => rw [show hs.length = (hs.length - 1) + 1 by omega, List.range_succ,
          List.filter_append]
        congr 1
        · refine List.filter_congr ?_
          intro j hj
          simp only [List.mem_range] at hj
          simp only [decide_eq_decide]
          constructor
          · rintro ⟨_, i, hij, h1, h2, h3⟩
            refine ⟨by omega, i, hij, ?_, ?_, ?_⟩
            · simpa [List.getElem_append_left (by omega : i < hs.length),
                List.getElem_append_left (by omega : i + 1 < hs.length)] using h1
            · intro r hr2 hr1
              simpa [List.getElem_append_left (by omega : r < hs.length),
                List.getElem_append_left (by omega : r + 1 < hs.length)] using h2 r hr2 hr1
            · simpa [List.getElem_append_left (by omega : j < hs.length),
                List.getElem_append_left (by omega : j + 1 < hs.length)] using h3
          · rintro ⟨_, i, hij, h1, h2, h3⟩
            refine ⟨by simp; omega, i, hij, ?_, ?_, ?_⟩
            · simpa [List.getElem_append_left (by omega : i < hs.length),
                List.getElem_append_left (by omega : i + 1 < hs.length)] using h1
            · intro r hr2 hr1
              simpa [List.getElem_append_left (by omega : r < hs.length),
                List.getElem_append_left (by omega : r + 1 < hs.length)] using h2 r hr2 hr1
            · simpa [List.getElem_append_left (by omega : j < hs.length),
                List.getElem_append_left (by omega : j + 1 < hs.length)] using h3
        · by_cases ht : IsTurnAt (hs ++ [x]) (hs.length - 1) <;> simp [ht]
      have htail : [hs.length].filter (fun j ↦ decide (IsTurnAt (hs ++ [x]) j)) = [] := by
        simp only [List.filter_cons, List.filter_nil]
        have hnot : ¬ IsTurnAt (hs ++ [x]) hs.length := by
          rintro ⟨h, _⟩
          simp at h
        simp [hnot]
      have hs_split : (List.range hs.length).filter (fun j ↦ decide (IsTurnAt hs j)) =
          (List.range (hs.length - 1)).filter (fun j ↦ decide (IsTurnAt hs j)) := by
        have hlen_pos : 0 < hs.length := by simp [hs]
        conv_lhs => rw [show hs.length = (hs.length - 1) + 1 by omega, List.range_succ,
          List.filter_append]
        have hnot : ¬ IsTurnAt hs (hs.length - 1) := by
          rintro ⟨h, _⟩
          omega
        simp [hnot]
      have hturn_iff : IsTurnAt (hs ++ [x]) (hs.length - 1) ↔
          isTurnStep (endPhase hs) (hs.getLast hne) x = true := by
        have hlen_pos : 0 < hs.length := by simp [hs]
        have hm : (hs.length - 1) + 1 = hs.length := by omega
        have hget_m : (hs ++ [x])[hs.length - 1]'(by simp) = hs[hs.length - 1]'(by omega) :=
          List.getElem_append_left (by omega)
        have hget_m1 : (hs ++ [x])[hs.length - 1 + 1]'(by simp; omega) = x := by
          rw [List.getElem_append_right (by omega : hs.length ≤ hs.length - 1 + 1)]
          simp [hm]
        simp only [isTurnStep, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
          endPhase_eq_inc_iff, List.getLast_eq_getElem]
        constructor
        · rintro ⟨_, i, hij, h1, h2, h3⟩
          refine ⟨⟨i, by omega, ?_, ?_⟩, ?_⟩
          · simpa [List.getElem_append_left (by omega : i < hs.length),
              List.getElem_append_left (by omega : i + 1 < hs.length)] using h1
          · intro r hr1 hr2
            simpa [List.getElem_append_left (by omega : r < hs.length),
              List.getElem_append_left hr2] using h2 r (by omega) hr1
          · rw [hget_m, hget_m1] at h3; exact h3
        · rintro ⟨⟨i, hi, h1, h2⟩, h3⟩
          refine ⟨by simp; omega, i, by omega, ?_, ?_, ?_⟩
          · simpa [List.getElem_append_left (by omega : i < hs.length),
              List.getElem_append_left hi] using h1
          · intro r hr2 hr1
            simpa [List.getElem_append_left (by omega : r < hs.length),
              List.getElem_append_left (by omega : r + 1 < hs.length)] using h2 r hr1 (by omega)
          · rw [hget_m, hget_m1]; exact h3
      rw [hpref, htail, hs_split]
      simp only [List.length_append, List.length_nil, add_zero]
      by_cases ht : isTurnStep (endPhase hs) (hs.getLast hne) x = true
      · simp [ht, hturn_iff.2 ht]
      · have ht' : ¬ IsTurnAt (hs ++ [x]) (hs.length - 1) := mt hturn_iff.1 ht
        simp [ht, ht']

/-- Repeating an equal consecutive height does not change `phaseCountAux`. -/
theorem phaseCountAux_stutter (ph : Phase) (h : ℕ) (xs : List ℕ) :
    phaseCountAux ph h (h :: xs) = phaseCountAux ph h xs := by
  simp [phaseCountAux]

/-- Repeating an equal consecutive height anywhere in a height sequence preserves `countTurns`. -/
theorem countTurns_stutter (pre : List ℕ) (h : ℕ) (suf : List ℕ) :
    countTurns (pre ++ h :: h :: suf) = countTurns (pre ++ h :: suf) := by
  rw [← countTurnsPhase_eq_countTurns, ← countTurnsPhase_eq_countTurns]
  unfold countTurnsPhase
  cases pre with
  | nil =>
    simp [phaseCount, phaseCountAux_stutter]
  | cons a pre' =>
    suffices ∀ ph a pre',
        phaseCountAux ph a (pre' ++ h :: h :: suf) = phaseCountAux ph a (pre' ++ h :: suf) by
      simpa [phaseCount] using congrArg Prod.snd (this .none a pre')
    intro ph a pre'
    induction pre' generalizing ph a with
    | nil =>
      simp [phaseCountAux]
    | cons b pre'' ih =>
      simp [phaseCountAux, ih]

/-- Repeating `h` finitely many times (`k + 1` copies) has the same turn count as a single `h`. -/
theorem countTurns_replicate_stutter (pre : List ℕ) (h : ℕ) (k : ℕ) (suf : List ℕ) :
    countTurns (pre ++ List.replicate (k + 1) h ++ suf) = countTurns (pre ++ h :: suf) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : pre ++ List.replicate (k + 2) h ++ suf =
        pre ++ h :: h :: (List.replicate k h ++ suf) := by
      simp [List.replicate_succ, List.append_assoc]
    have h2 : pre ++ h :: (List.replicate k h ++ suf) =
        pre ++ List.replicate (k + 1) h ++ suf := by
      simp [List.replicate_succ, List.append_assoc]
    rw [h1, countTurns_stutter, h2, ih]

/-! ### Pushdown automata accepting by empty store -/

/-- A pushdown automaton accepting by empty store, following `main.tex:271–285`:
`ℳ = (Q, Σ, Γ, δ, q₀, Z₀)` with finite transition sets `δ(q, σ, A) ⊆ Q × Γ*`. -/
@[ext]
structure PDA (Q α Γ : Type*) where
  /-- The initial state `q₀`. -/
  start : Q
  /-- The start stack symbol `Z₀`. -/
  bottom : Γ
  /-- The transition function `δ : Q × (α ∪ {ε}) × Γ → 𝒫_fin(Q × Γ*)`. -/
  transition : Q → Option α → Γ → Finset (Q × List Γ)

namespace PDA

variable {Q α Γ : Type*}

/-- A configuration `(q, w, γ)` of a PDA, with stack `γ` written from top to bottom. -/
@[ext]
structure Config (Q α Γ : Type*) where
  /-- Current finite-control state. -/
  state : Q
  /-- Remaining unread input word. -/
  input : List α
  /-- Current pushdown store contents, top symbol at head. -/
  stack : List Γ
  deriving DecidableEq

/-- The initial configuration `(q₀, w, [Z₀])` on input word `w`. -/
@[expose] def initial (M : PDA Q α Γ) (w : List α) : Config Q α Γ :=
  ⟨M.start, w, [M.bottom]⟩

theorem initial_eq (M : PDA Q α Γ) (w : List α) :
    M.initial w = ⟨M.start, w, [M.bottom]⟩ := rfl

/-- One-step transition relation `⊢` on configurations of `M`. -/
inductive Step (M : PDA Q α Γ) : Config Q α Γ → Config Q α Γ → Prop
  /-- An `ε`-transition replacing top stack symbol `A` with `α` without consuming input. -/
  | eps {q p : Q} {input : List α} {A : Γ} {rest α : List Γ}
      (h : (p, α) ∈ M.transition q none A) :
      Step M ⟨q, input, A :: rest⟩ ⟨p, input, α ++ rest⟩
  /-- A symbol-reading transition reading `a` and replacing top stack symbol `A` with `α`. -/
  | sym {q p : Q} {a : α} {input : List α} {A : Γ} {rest α : List Γ}
      (h : (p, α) ∈ M.transition q (some a) A) :
      Step M ⟨q, a :: input, A :: rest⟩ ⟨p, input, α ++ rest⟩

/-- No transition can be taken from a configuration with an empty stack. -/
theorem not_step_of_stack_nil (M : PDA Q α Γ) {q : Q} {input : List α} {d : Config Q α Γ} :
    ¬ M.Step ⟨q, input, []⟩ d := by
  intro h
  cases h

/-- A finite computation (sequence of configurations) of `M` from `c` to `d`. -/
@[ext]
structure Run (M : PDA Q α Γ) (c d : Config Q α Γ) where
  /-- The nonempty list of consecutive configurations in the computation. -/
  configs : List (Config Q α Γ)
  /-- The list of configurations is nonempty. -/
  ne_nil : configs ≠ []
  /-- The computation begins at `c`. -/
  head_eq : configs.head ne_nil = c
  /-- The computation ends at `d`. -/
  last_eq : configs.getLast ne_nil = d
  /-- Every consecutive pair of configurations is a valid transition of `M`. -/
  chain_step : configs.IsChain M.Step

/-- An accepting computation of `M` on input `w`: a computation from `(q₀, w, [Z₀])`
reaching a configuration `(q, [], [])` with all input consumed and empty stack. -/
@[ext]
structure AcceptingRun (M : PDA Q α Γ) (w : List α) where
  /-- The final state reached with empty stack. -/
  endState : Q
  /-- The underlying computation from `M.initial w` to `⟨endState, [], []⟩`. -/
  run : M.Run (M.initial w) ⟨endState, [], []⟩

/-- The sequence of stack heights along a computation. -/
def Run.heights {M : PDA Q α Γ} {c d : Config Q α Γ} (r : M.Run c d) : List ℕ :=
  r.configs.map fun cfg ↦ cfg.stack.length

theorem Run.heights_eq {M : PDA Q α Γ} {c d : Config Q α Γ} (r : M.Run c d) :
    r.heights = r.configs.map fun cfg ↦ cfg.stack.length := by rfl

/-- The number of turns made by a computation. -/
def Run.numTurns {M : PDA Q α Γ} {c d : Config Q α Γ} (r : M.Run c d) : ℕ :=
  countTurns r.heights

theorem Run.numTurns_eq {M : PDA Q α Γ} {c d : Config Q α Γ} (r : M.Run c d) :
    r.numTurns = countTurns r.heights := by rfl

/-- The number of turns made by an accepting computation. -/
def AcceptingRun.numTurns {M : PDA Q α Γ} {w : List α} (r : M.AcceptingRun w) : ℕ :=
  r.run.numTurns

theorem AcceptingRun.numTurns_eq {M : PDA Q α Γ} {w : List α} (r : M.AcceptingRun w) :
    r.numTurns = r.run.numTurns := by rfl

/-- `M` accepts `w` by empty store if there exists an accepting computation on `w`. -/
def Accepts (M : PDA Q α Γ) (w : List α) : Prop :=
  Nonempty (M.AcceptingRun w)

/-- The language accepted by `M` by empty store. -/
def language (M : PDA Q α Γ) : Language α :=
  {w | M.Accepts w}

theorem mem_language_iff (M : PDA Q α Γ) (w : List α) :
    w ∈ M.language ↔ Nonempty (M.AcceptingRun w) := Iff.rfl

/-- Converting a `Run` to `Relation.ReflTransGen M.Step`. -/
theorem Run.reflTransGen {M : PDA Q α Γ} {c d : Config Q α Γ} (r : M.Run c d) :
    Relation.ReflTransGen M.Step c d := by
  rcases r with ⟨l, hne, hhead, hlast, hchain⟩
  induction l generalizing c with
  | nil => exact absurd rfl hne
  | cons x xs ih =>
    simp only [List.head_cons] at hhead
    subst hhead
    cases xs with
    | nil =>
      simp only [List.getLast_singleton] at hlast
      subst hlast
      exact .refl
    | cons y ys =>
      rw [List.isChain_cons_cons] at hchain
      exact .head hchain.1 (ih (List.cons_ne_nil y ys) rfl hlast hchain.2)

/-- Converting `Relation.ReflTransGen M.Step` to a `Run`. -/
theorem exists_run_of_reflTransGen {M : PDA Q α Γ} {c d : Config Q α Γ}
    (h : Relation.ReflTransGen M.Step c d) : Nonempty (M.Run c d) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    exact ⟨⟨[d], List.cons_ne_nil _ _, rfl, rfl, List.isChain_singleton _⟩⟩
  | head hstep _ ih =>
    rcases ih with ⟨⟨l, hne, hhead, hlast, hchain⟩⟩
    refine ⟨⟨_ :: l, List.cons_ne_nil _ _, rfl, ?_, ?_⟩⟩
    · simp [List.getLast_cons hne, hlast]
    · cases l with
      | nil => exact absurd rfl hne
      | cons y ys =>
        simp only [List.head_cons] at hhead
        subst hhead
        exact List.isChain_cons_cons.2 ⟨hstep, hchain⟩

/-- `w ∈ M.language` iff some empty-stack configuration `(q, [], [])` is reachable from
`M.initial w` via `Relation.ReflTransGen M.Step`. -/
theorem mem_language_iff_reflTransGen (M : PDA Q α Γ) (w : List α) :
    w ∈ M.language ↔ ∃ q : Q, Relation.ReflTransGen M.Step (M.initial w) ⟨q, [], []⟩ := by
  constructor
  · rintro ⟨⟨q, r⟩⟩
    exact ⟨q, r.reflTransGen⟩
  · rintro ⟨q, h⟩
    rcases exists_run_of_reflTransGen h with ⟨r⟩
    exact ⟨⟨q, r⟩⟩

/-- Concatenate two composable computations, sharing their junction configuration. -/
def Run.trans {M : PDA Q α Γ} {c d e : Config Q α Γ}
    (r₁ : M.Run c d) (r₂ : M.Run d e) : M.Run c e where
  configs := r₁.configs ++ r₂.configs.tail
  ne_nil := List.append_ne_nil_of_left_ne_nil r₁.ne_nil _
  head_eq := by rw [List.head_append_of_ne_nil r₁.ne_nil, r₁.head_eq]
  last_eq := by
    cases h₂ : r₂.configs with
    | nil => exact absurd h₂ r₂.ne_nil
    | cons x xs =>
      cases xs with
      | nil =>
        have hxd : x = d := by simpa [h₂] using r₂.head_eq
        have hxe : x = e := by simpa [h₂] using r₂.last_eq
        simp [r₁.last_eq, hxd.symm.trans hxe]
      | cons y ys =>
        have htne : (y :: ys) ≠ [] := List.cons_ne_nil _ _
        simp only [List.tail_cons, List.getLast_append_of_ne_nil _ htne]
        simpa [h₂, List.getLast_cons htne] using r₂.last_eq
  chain_step := by
    cases h₂ : r₂.configs with
    | nil => exact absurd h₂ r₂.ne_nil
    | cons x xs =>
      cases xs with
      | nil => simpa using r₁.chain_step
      | cons y ys =>
        have hxd : x = d := by simpa [h₂] using r₂.head_eq
        have hc₂ := r₂.chain_step
        rw [h₂, List.isChain_cons_cons] at hc₂
        rw [List.tail_cons, List.isChain_append]
        refine ⟨r₁.chain_step, hc₂.2, ?_⟩
        intro a ha b hb
        have had : a = d := by
          have := r₁.last_eq
          rw [List.getLast?_eq_some_getLast r₁.ne_nil, Option.mem_def, Option.some.injEq] at ha
          exact ha.symm.trans this
        have hby : b = y := by
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
          exact hb.symm
        rw [had, hby, ← hxd]
        exact hc₂.1

/-! ### Deterministic pushdown automata -/

/-- A PDA is deterministic (`main.tex:883–889`, Hopcroft–Ullman empty-store DPDA) if at most one
transition is enabled for each `(q, σ, A)` and an enabled `ε`-transition precludes all input
transitions from `(q, A)`. -/
def IsDeterministic (M : PDA Q α Γ) : Prop :=
  (∀ q a A, (M.transition q a A).card ≤ 1) ∧
  (∀ q A σ, (M.transition q none A).Nonempty → M.transition q (some σ) A = ∅)

theorem isDeterministic_iff (M : PDA Q α Γ) :
    M.IsDeterministic ↔
      (∀ q a A, (M.transition q a A).card ≤ 1) ∧
      (∀ q A σ, (M.transition q none A).Nonempty → M.transition q (some σ) A = ∅) := Iff.rfl

/-- Deterministic PDAs have a deterministic one-step transition relation. -/
theorem IsDeterministic.step_deterministic {M : PDA Q α Γ} (hM : M.IsDeterministic)
    {c d e : Config Q α Γ} (hd : M.Step c d) (he : M.Step c e) : d = e := by
  cases hd with
  | @eps q p₁ input A rest α₁ h₁ =>
    cases he with
    | @eps _ p₂ _ _ _ α₂ h₂ =>
      have hcard := hM.1 q none A
      have heq := Finset.card_le_one.1 hcard _ h₁ _ h₂
      cases heq
      rfl
    | @sym _ _ σ _ _ _ _ h₂ =>
      have hemp := hM.2 q A σ ⟨(p₁, α₁), h₁⟩
      simp [hemp] at h₂
  | @sym q p₁ σ input A rest α₁ h₁ =>
    cases he with
    | @eps _ p₂ _ _ _ α₂ h₂ =>
      have hemp := hM.2 q A σ ⟨(p₂, α₂), h₂⟩
      simp [hemp] at h₁
    | @sym _ p₂ _ _ _ _ α₂ h₂ =>
      have hcard := hM.1 q (some σ) A
      have heq := Finset.card_le_one.1 hcard _ h₁ _ h₂
      cases heq
      rfl

private lemma deterministic_configs_eq {M : PDA Q α Γ} (hM : M.IsDeterministic)
    {l₁ l₂ : List (Config Q α Γ)} (hne₁ : l₁ ≠ []) (hne₂ : l₂ ≠ [])
    (hhead : l₁.head hne₁ = l₂.head hne₂)
    (hchain₁ : l₁.IsChain M.Step) (hchain₂ : l₂.IsChain M.Step)
    (hlast₁ : (l₁.getLast hne₁).stack = []) (hlast₂ : (l₂.getLast hne₂).stack = []) :
    l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => exact absurd rfl hne₁
  | cons a₁ t₁ ih =>
    cases l₂ with
    | nil => exact absurd rfl hne₂
    | cons a₂ t₂ =>
      simp only [List.head_cons] at hhead
      subst hhead
      cases t₁ with
      | nil =>
        cases t₂ with
        | nil => rfl
        | cons b₂ u₂ =>
          rw [List.isChain_cons_cons] at hchain₂
          simp only [List.getLast_singleton] at hlast₁
          rcases a₁ with ⟨q, inp, stk⟩
          simp only at hlast₁
          subst hlast₁
          exact absurd hchain₂.1 (M.not_step_of_stack_nil)
      | cons b₁ u₁ =>
        cases t₂ with
        | nil =>
          rw [List.isChain_cons_cons] at hchain₁
          simp only [List.getLast_singleton] at hlast₂
          rcases a₁ with ⟨q, inp, stk⟩
          simp only at hlast₂
          subst hlast₂
          exact absurd hchain₁.1 (M.not_step_of_stack_nil)
        | cons b₂ u₂ =>
          rw [List.isChain_cons_cons] at hchain₁ hchain₂
          have hb : b₁ = b₂ := hM.step_deterministic hchain₁.1 hchain₂.1
          subst hb
          have hne₁' : b₁ :: u₁ ≠ [] := List.cons_ne_nil _ _
          have hne₂' : b₁ :: u₂ ≠ [] := List.cons_ne_nil _ _
          have ht := ih hne₁' hne₂' rfl hchain₁.2 hchain₂.2
            (by simpa [List.getLast_cons hne₁'] using hlast₁)
            (by simpa [List.getLast_cons hne₂'] using hlast₂)
          rw [ht]

/-- In a deterministic PDA accepting by empty store, every input word has at most one accepting
computation (`main.tex:883`). -/
theorem IsDeterministic.subsingleton_acceptingRun {M : PDA Q α Γ} (hM : M.IsDeterministic)
    (w : List α) : Subsingleton (M.AcceptingRun w) := by
  refine ⟨fun r₁ r₂ ↦ ?_⟩
  have hcfg : r₁.run.configs = r₂.run.configs :=
    deterministic_configs_eq hM r₁.run.ne_nil r₂.run.ne_nil
      (by rw [r₁.run.head_eq, r₂.run.head_eq])
      r₁.run.chain_step r₂.run.chain_step
      (by rw [r₁.run.last_eq])
      (by rw [r₂.run.last_eq])
  have hq : r₁.endState = r₂.endState := by
    have h1 := r₁.run.last_eq
    have h2 := r₂.run.last_eq
    have hlast : r₁.run.configs.getLast r₁.run.ne_nil = r₂.run.configs.getLast r₂.run.ne_nil := by
      congr 1
    rw [h1, h2] at hlast
    exact congrArg Config.state hlast
  cases r₁ with
  | mk q₁ run₁ =>
    cases r₂ with
    | mk q₂ run₂ =>
      simp only at hq hcfg
      subst hq
      congr 1
      exact Run.ext hcfg

/-! ### Turn complexity measures (`Definition \ref{def:turns}`) -/

/-- `Definition \ref{def:turns}` (part 1): a string `w ∈ L(M)` is accepted in `k` turns (`weak`
measure) when there exists an accepting computation on `w` containing at most `k` turns. -/
def AcceptsInTurns (M : PDA Q α Γ) (w : List α) (k : ℕ) : Prop :=
  ∃ r : M.AcceptingRun w, r.numTurns ≤ k

theorem acceptsInTurns_iff (M : PDA Q α Γ) (w : List α) (k : ℕ) :
    M.AcceptsInTurns w k ↔ ∃ r : M.AcceptingRun w, r.numTurns ≤ k := Iff.rfl

/-- `Definition \ref{def:turns}` (part 2): `M` accepts `L(M)` in `t(n)` turns (`weak` measure)
when every accepted string `w` of length `n` has an accepting computation with at most `t n`
turns. -/
def AcceptsInTurnBound (M : PDA Q α Γ) (t : ℕ → ℕ) : Prop :=
  ∀ w : List α, w ∈ M.language → M.AcceptsInTurns w (t w.length)

theorem acceptsInTurnBound_iff (M : PDA Q α Γ) (t : ℕ → ℕ) :
    M.AcceptsInTurnBound t ↔ ∀ w : List α, w ∈ M.language → M.AcceptsInTurns w (t w.length) :=
  Iff.rfl

/-- `Definition \ref{def:turns}` (part 3): `M` accepts in a finite number of turns (`weak`
measure) when `M` accepts in `t(n)` turns for some constant-bounded function `t`. -/
def AcceptsInFiniteTurns (M : PDA Q α Γ) : Prop :=
  ∃ k : ℕ, M.AcceptsInTurnBound (fun _ ↦ k)

theorem acceptsInFiniteTurns_iff (M : PDA Q α Γ) :
    M.AcceptsInFiniteTurns ↔ ∃ k : ℕ, M.AcceptsInTurnBound (fun _ ↦ k) := Iff.rfl

/-- Acceptance in `t(n)` turns for a bounded function `t` is equivalent to
`AcceptsInFiniteTurns`. -/
theorem acceptsInFiniteTurns_iff_exists_bounded (M : PDA Q α Γ) :
    M.AcceptsInFiniteTurns ↔ ∃ t : ℕ → ℕ, (∃ C, ∀ n, t n ≤ C) ∧ M.AcceptsInTurnBound t := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨fun _ ↦ k, ⟨k, fun _ ↦ le_rfl⟩, hk⟩
  · rintro ⟨t, ⟨C, hC⟩, ht⟩
    refine ⟨C, fun w hw ↦ ?_⟩
    rcases ht w hw with ⟨r, hr⟩
    exact ⟨r, hr.trans (hC w.length)⟩

/-- Minimum number of turns used by `M` to accept `w` (`0` if `w ∉ L(M)`), as in `main.tex:759`. -/
noncomputable def minTurnsWord (M : PDA Q α Γ) (w : List α) : ℕ :=
  by
    classical
    exact if h : M.Accepts w then
      Nat.find (⟨h.some.numTurns, ⟨h.some, le_rfl⟩⟩ : ∃ k, M.AcceptsInTurns w k)
    else 0

/-- For `w ∈ L(M)`, `M` accepts `w` in `M.minTurnsWord w` turns. -/
theorem minTurnsWord_spec {M : PDA Q α Γ} {w : List α} (hw : w ∈ M.language) :
    ∃ r : M.AcceptingRun w, r.numTurns = M.minTurnsWord w := by
  classical
  have hacc : M.Accepts w := hw
  simp only [minTurnsWord, hacc, ↓reduceDIte]
  set k := Nat.find (⟨hacc.some.numTurns, ⟨hacc.some, le_rfl⟩⟩ : ∃ k, M.AcceptsInTurns w k)
  rcases Nat.find_spec (⟨hacc.some.numTurns, ⟨hacc.some, le_rfl⟩⟩ : ∃ k, M.AcceptsInTurns w k) with
    ⟨r, hr⟩
  refine ⟨r, le_antisymm hr ?_⟩
  exact Nat.find_min' _ ⟨r, le_rfl⟩

/-- `M.minTurnsWord w` is a lower bound on the turn count of every accepting run on `w`. -/
theorem minTurnsWord_le {M : PDA Q α Γ} {w : List α} (r : M.AcceptingRun w) :
    M.minTurnsWord w ≤ r.numTurns := by
  classical
  have hacc : M.Accepts w := ⟨r⟩
  simp only [minTurnsWord, hacc, ↓reduceDIte]
  exact Nat.find_min' _ ⟨r, le_rfl⟩

/-- The exact weak turn complexity function `t(n)` defined in `main.tex:752–759`:
the maximum over `|w| = n, w ∈ L(M)` of `minTurnsWord M w`, or `0` if no word of length `n` is
accepted. -/
noncomputable def weakTurnComplexity [Fintype α] (M : PDA Q α Γ) (n : ℕ) : ℕ :=
  by
    classical
    let words : Finset (List α) :=
      (Finset.univ : Finset (Fin n → α)).image List.ofFn
    let accWords := words.filter (fun w ↦ w ∈ M.language)
    exact accWords.sup M.minTurnsWord

/-- Every word of length `n` has `M.minTurnsWord w ≤ M.weakTurnComplexity n`. -/
theorem minTurnsWord_le_weakTurnComplexity [Fintype α] (M : PDA Q α Γ) {w : List α}
    (hw : w ∈ M.language) : M.minTurnsWord w ≤ M.weakTurnComplexity w.length := by
  classical
  unfold weakTurnComplexity
  refine Finset.le_sup (f := M.minTurnsWord) ?_
  rw [Finset.mem_filter]
  refine ⟨?_, hw⟩
  rw [Finset.mem_image]
  exact ⟨fun i ↦ w.get i, Finset.mem_univ _, List.ofFn_get w⟩

/-- `M` accepts its language in `M.weakTurnComplexity` turns. -/
theorem weakTurnComplexity_acceptsInTurnBound [Fintype α] (M : PDA Q α Γ) :
    M.AcceptsInTurnBound M.weakTurnComplexity := by
  intro w hw
  rcases minTurnsWord_spec hw with ⟨r, hr⟩
  exact ⟨r, hr ▸ M.minTurnsWord_le_weakTurnComplexity hw⟩

/-- `M.weakTurnComplexity` is pointwise minimal among all turn-bound functions for `M`. -/
theorem weakTurnComplexity_le_of_acceptsInTurnBound [Fintype α] (M : PDA Q α Γ) {t : ℕ → ℕ}
    (ht : M.AcceptsInTurnBound t) (n : ℕ) : M.weakTurnComplexity n ≤ t n := by
  classical
  unfold weakTurnComplexity
  refine Finset.sup_le fun w hw ↦ ?_
  rw [Finset.mem_filter, Finset.mem_image] at hw
  rcases hw with ⟨⟨f, _, rfl⟩, hmem⟩
  rcases ht (List.ofFn f) hmem with ⟨r, hr⟩
  have hlen : (List.ofFn f).length = n := List.length_ofFn
  rw [hlen] at hr
  exact (M.minTurnsWord_le r).trans hr

/-- If `M` accepts at least one word of length `n`, then `M.weakTurnComplexity n` is attained
by some accepted word of length `n`. -/
theorem exists_word_weakTurnComplexity [Fintype α] (M : PDA Q α Γ) {n : ℕ}
    (hne : ∃ w : List α, w.length = n ∧ w ∈ M.language) :
    ∃ w : List α, w.length = n ∧ w ∈ M.language ∧ M.minTurnsWord w = M.weakTurnComplexity n := by
  classical
  rcases hne with ⟨w₀, hlen₀, hw₀⟩
  let words : Finset (List α) :=
    (Finset.univ : Finset (Fin n → α)).image List.ofFn
  let accWords := words.filter (fun w ↦ w ∈ M.language)
  have haccNe : accWords.Nonempty := by
    refine ⟨w₀, Finset.mem_filter.2 ⟨Finset.mem_image.2 ?_, hw₀⟩⟩
    refine ⟨fun i ↦ w₀.get (i.cast hlen₀.symm), Finset.mem_univ _, ?_⟩
    refine List.ext_get (by simp [hlen₀]) fun i hi₁ hi₂ ↦ by simp
  rcases Finset.exists_mem_eq_sup accWords haccNe M.minTurnsWord with ⟨w, hw, hsup⟩
  rw [Finset.mem_filter, Finset.mem_image] at hw
  rcases hw with ⟨⟨f, _, rfl⟩, hmem⟩
  exact ⟨List.ofFn f, List.length_ofFn, hmem, hsup.symm⟩

/-- If `M` accepts no word of length `n`, then `M.weakTurnComplexity n = 0`. -/
theorem weakTurnComplexity_eq_zero_of_no_word [Fintype α] (M : PDA Q α Γ) {n : ℕ}
    (hno : ∀ w : List α, w.length = n → w ∉ M.language) : M.weakTurnComplexity n = 0 := by
  classical
  unfold weakTurnComplexity
  have hemp : ((Finset.univ : Finset (Fin n → α)).image List.ofFn).filter
      (fun w ↦ w ∈ M.language) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro w hw
    rw [Finset.mem_image] at hw
    rcases hw with ⟨f, _, rfl⟩
    exact hno _ List.length_ofFn
  simp [hemp]

/-- The `accept` turn complexity function (`main.tex:834–835`), valued in `ℕ∞`: the supremum of
turn counts over all accepting computations on inputs of length `n` (`0` if none exists, `⊤` if
unbounded). -/
noncomputable def acceptTurnComplexity (M : PDA Q α Γ) (n : ℕ) : ℕ∞ :=
  ⨆ (w : {w : List α // w.length = n}) (r : M.AcceptingRun w.1), (r.numTurns : ℕ∞)

theorem acceptTurnComplexity_eq (M : PDA Q α Γ) (n : ℕ) :
    M.acceptTurnComplexity n =
      ⨆ (w : {w : List α // w.length = n}) (r : M.AcceptingRun w.1), (r.numTurns : ℕ∞) := by rfl

/-- For a deterministic PDA, the `accept` and `weak` turn complexity measures coincide
(`main.tex:883–884`). -/
theorem IsDeterministic.acceptTurnComplexity_eq_weak [Fintype α] {M : PDA Q α Γ}
    (hM : M.IsDeterministic) (n : ℕ) :
    M.acceptTurnComplexity n = (M.weakTurnComplexity n : ℕ∞) := by
  apply le_antisymm
  · refine iSup_le fun ⟨w, hlen⟩ ↦ iSup_le fun r ↦ ?_
    have : Subsingleton (M.AcceptingRun w) := hM.subsingleton_acceptingRun w
    have hmin : r.numTurns = M.minTurnsWord w := by
      rcases minTurnsWord_spec ⟨r⟩ with ⟨r', hr'⟩
      rw [Subsingleton.elim r r', hr']
    rw [hmin]
    exact Nat.cast_le.2 (hlen ▸ M.minTurnsWord_le_weakTurnComplexity ⟨r⟩)
  · by_cases hne : ∃ w : List α, w.length = n ∧ w ∈ M.language
    · rcases M.exists_word_weakTurnComplexity hne with ⟨w, hlen, hw, hval⟩
      rcases minTurnsWord_spec hw with ⟨r, hr⟩
      rw [← hval, ← hr]
      exact le_iSup_of_le ⟨w, hlen⟩ (le_iSup_of_le r le_rfl)
    · push Not at hne
      rw [M.weakTurnComplexity_eq_zero_of_no_word hne]
      exact bot_le

end PDA

/-! ### Asymptotic predicates on `ℕ → ℕ∞` -/

/-- `f : ℕ → ℕ∞` is `O(1)` asymptotically (`∃ C N, ∀ n ≥ N, f n ≤ C`). -/
def IsBigOConstENat (f : ℕ → ℕ∞) : Prop :=
  ∃ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, f n ≤ C

theorem isBigOConstENat_iff (f : ℕ → ℕ∞) :
    IsBigOConstENat f ↔ ∃ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, f n ≤ C := Iff.rfl

/-- `f : ℕ → ℕ∞` is `O(n)` asymptotically (`∃ C N, ∀ n ≥ N, f n ≤ C * n`). -/
def IsBigOLinearENat (f : ℕ → ℕ∞) : Prop :=
  ∃ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, f n ≤ (C * n : ℕ)

theorem isBigOLinearENat_iff (f : ℕ → ℕ∞) :
    IsBigOLinearENat f ↔ ∃ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, f n ≤ (C * n : ℕ) := Iff.rfl

/-- `f : ℕ → ℕ∞` is `o(n)` asymptotically: for every `ε > 0`, eventually `f n` is finite and
bounded by `ε * n`. -/
def IsLittleOLinearENat (f : ℕ → ℕ∞) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∃ m : ℕ, f n = m ∧ (m : ℝ) ≤ ε * n

theorem isLittleOLinearENat_iff (f : ℕ → ℕ∞) :
    IsLittleOLinearENat f ↔
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∃ m : ℕ, f n = m ∧ (m : ℝ) ≤ ε * n := Iff.rfl

/-- Bridge between `IsBigOConstENat` on a `ℕ`-valued function and Mathlib `IsBigO atTop _ 1`. -/
theorem isBigOConstENat_coe_iff (g : ℕ → ℕ) :
    IsBigOConstENat (fun n ↦ (g n : ℕ∞)) ↔
      (fun n : ℕ ↦ (g n : ℝ)) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  constructor
  · rintro ⟨C, N, hC⟩
    refine ⟨C, Filter.eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩⟩
    have hle : g n ≤ C := Nat.cast_le.1 (hC n hn)
    simp only [Real.norm_natCast, norm_one, mul_one]
    exact_mod_cast hle
  · rintro ⟨C, hC⟩
    rcases Filter.eventually_atTop.1 hC with ⟨N, hN⟩
    obtain ⟨K, hK⟩ := exists_nat_ge C
    refine ⟨K, N, fun n hn ↦ ?_⟩
    have h1 := hN n hn
    simp only [Real.norm_natCast, norm_one, mul_one] at h1
    have h2 : (g n : ℝ) ≤ (K : ℝ) := h1.trans hK
    exact Nat.cast_le.2 (by exact_mod_cast h2)

/-- Bridge between `IsBigOLinearENat` on a `ℕ`-valued function and Mathlib `IsBigO atTop _ id`. -/
theorem isBigOLinearENat_coe_iff (g : ℕ → ℕ) :
    IsBigOLinearENat (fun n ↦ (g n : ℕ∞)) ↔
      (fun n : ℕ ↦ (g n : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  constructor
  · rintro ⟨C, N, hC⟩
    refine ⟨C, Filter.eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩⟩
    have hle : g n ≤ C * n := Nat.cast_le.1 (hC n hn)
    simp only [Real.norm_natCast]
    exact_mod_cast hle
  · rintro ⟨C, hC⟩
    rcases Filter.eventually_atTop.1 hC with ⟨N, hN⟩
    obtain ⟨K, hK⟩ := exists_nat_ge C
    refine ⟨K, N, fun n hn ↦ ?_⟩
    have h1 := hN n hn
    simp only [Real.norm_natCast] at h1
    have h2 : (g n : ℝ) ≤ (K : ℝ) * (n : ℝ) :=
      h1.trans (mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg n))
    have h3 : g n ≤ K * n := by exact_mod_cast h2
    exact Nat.cast_le.2 h3

/-- Bridge between `IsLittleOLinearENat` on a `ℕ`-valued function and Mathlib `IsLittleO`. -/
theorem isLittleOLinearENat_coe_iff (g : ℕ → ℕ) :
    IsLittleOLinearENat (fun n ↦ (g n : ℕ∞)) ↔
      (fun n : ℕ ↦ (g n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  rw [Asymptotics.isLittleO_iff]
  constructor
  · intro h ε hε
    rcases h ε hε with ⟨N, hN⟩
    refine Filter.eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩
    rcases hN n hn with ⟨m, hm, hle⟩
    have hmg : g n = m := Nat.cast_inj.1 hm
    subst hmg
    simpa [Real.norm_natCast] using hle
  · intro h ε hε
    rcases Filter.eventually_atTop.1 (h hε) with ⟨N, hN⟩
    refine ⟨N, fun n hn ↦ ⟨g n, rfl, ?_⟩⟩
    simpa [Real.norm_natCast] using hN n hn

/-- For a `ℕ`-valued function, `IsBigO atTop _ 1` is equivalent to global boundedness. -/
theorem isBigO_one_iff_bounded (g : ℕ → ℕ) :
    (fun n : ℕ ↦ (g n : ℝ)) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) ↔ ∃ C : ℕ, ∀ n : ℕ, g n ≤ C := by
  rw [← isBigOConstENat_coe_iff]
  constructor
  · rintro ⟨C, N, hC⟩
    refine ⟨max C ((Finset.range N).sup g), fun n ↦ ?_⟩
    by_cases hn : n < N
    · exact le_trans (Finset.le_sup (Finset.mem_range.2 hn)) (le_max_right _ _)
    · exact le_trans (Nat.cast_le.1 (hC n (by omega))) (le_max_left _ _)
  · rintro ⟨C, hC⟩
    exact ⟨C, 0, fun n _ ↦ Nat.cast_le.2 (hC n)⟩

/-! ### Bounded languages and Parikh images -/

/-- The word-bounded language `w₁* w₂* ⋯ wₘ*` for a list of words `ws = [w₁, …, wₘ]`. -/
@[expose] def wordBoundedLang {α : Type*} : List (List α) → Language α
  | [] => 1
  | w :: ws => KStar.kstar ({w} : Language α) * wordBoundedLang ws

theorem wordBoundedLang_nil {α : Type*} : wordBoundedLang ([] : List (List α)) = 1 := rfl

theorem wordBoundedLang_cons {α : Type*} (w : List α) (ws : List (List α)) :
    wordBoundedLang (w :: ws) = KStar.kstar ({w} : Language α) * wordBoundedLang ws := rfl

/-- A language `L` is word-bounded (or bounded) if `L ⊆ w₁* w₂* ⋯ wₘ*` for some `w₁, …, wₘ`. -/
def IsWordBounded {α : Type*} (L : Language α) : Prop :=
  ∃ ws : List (List α), L ≤ wordBoundedLang ws

theorem isWordBounded_iff {α : Type*} (L : Language α) :
    IsWordBounded L ↔ ∃ ws : List (List α), L ≤ wordBoundedLang ws :=
  Iff.rfl

/-- The letter-bounded language `a₁* a₂* ⋯ aₘ*` for a list of letters `as = [a₁, …, aₘ]`. -/
@[expose] def letterBoundedLang {α : Type*} (as : List α) : Language α :=
  wordBoundedLang (as.map fun a ↦ [a])

theorem letterBoundedLang_eq_wordBoundedLang {α : Type*} (as : List α) :
    letterBoundedLang as = wordBoundedLang (as.map fun a ↦ [a]) := rfl

/-- A language `L` is letter-bounded if `L ⊆ a₁* a₂* ⋯ aₘ*` for some letters `a₁, …, aₘ`. -/
def IsLetterBounded {α : Type*} (L : Language α) : Prop :=
  ∃ as : List α, L ≤ letterBoundedLang as

/-- A language `L` is strictly letter-bounded if `L ⊆ a₁* a₂* ⋯ aₘ*` for pairwise distinct
letters `a₁, …, aₘ`. -/
def IsStrictlyLetterBounded {α : Type*} (L : Language α) : Prop :=
  ∃ as : List α, as.Nodup ∧ L ≤ letterBoundedLang as

theorem isStrictlyLetterBounded_iff {α : Type*} (L : Language α) :
    IsStrictlyLetterBounded L ↔ ∃ as : List α, as.Nodup ∧ L ≤ letterBoundedLang as := Iff.rfl

/-- Membership in `KStar.kstar {w}` is equivalent to being a repetition `w^k`. -/
theorem mem_kstar_singleton_iff {α : Type*} {w x : List α} :
    x ∈ KStar.kstar ({w} : Language α) ↔ ∃ k : ℕ, x = (List.replicate k w).flatten := by
  rw [Language.mem_kstar]
  constructor
  · rintro ⟨L, rfl, hL⟩
    refine ⟨L.length, ?_⟩
    congr 1
    exact List.eq_replicate_iff.2 ⟨rfl, fun y hy ↦ hL y hy⟩
  · rintro ⟨k, rfl⟩
    refine ⟨List.replicate k w, rfl, fun y hy ↦ ?_⟩
    rw [List.mem_replicate] at hy
    exact hy.2

/-- Characterization of membership in `wordBoundedLang ws` via exponent tuples. -/
theorem mem_wordBoundedLang_iff {α : Type*} (ws : List (List α)) (x : List α) :
    x ∈ wordBoundedLang ws ↔
      ∃ e : Fin ws.length → ℕ,
        x = (List.ofFn fun i : Fin ws.length ↦
          (List.replicate (e i) (ws.get i)).flatten).flatten := by
  induction ws generalizing x with
  | nil =>
    simp [wordBoundedLang, Language.mem_one]
  | cons w ws ih =>
    simp only [wordBoundedLang, Language.mem_mul, mem_kstar_singleton_iff, ih]
    constructor
    · rintro ⟨a, ⟨k, rfl⟩, b, ⟨e, rfl⟩, rfl⟩
      refine ⟨Fin.cons k e, ?_⟩
      simp [List.ofFn_succ]
    · rintro ⟨e, rfl⟩
      refine ⟨(List.replicate (e 0) w).flatten, ⟨e 0, rfl⟩,
        (List.ofFn fun i : Fin ws.length ↦
          (List.replicate (e i.succ) (ws.get i)).flatten).flatten,
        ⟨fun i ↦ e i.succ, rfl⟩, ?_⟩
      simp [List.ofFn_succ]

/-- Every strictly letter-bounded language is letter-bounded. -/
theorem IsStrictlyLetterBounded.isLetterBounded {α : Type*} {L : Language α}
    (h : IsStrictlyLetterBounded L) : IsLetterBounded L :=
  let ⟨as, _, hL⟩ := h; ⟨as, hL⟩

/-- Every letter-bounded language is word-bounded. -/
theorem IsLetterBounded.isWordBounded {α : Type*} {L : Language α}
    (h : IsLetterBounded L) : IsWordBounded L :=
  let ⟨as, hL⟩ := h; ⟨as.map fun a ↦ [a], hL⟩

/-- Concatenation of `wordBoundedLang` corresponds to appending the bounding word lists. -/
theorem wordBoundedLang_append {α : Type*} (ws₁ ws₂ : List (List α)) :
    wordBoundedLang (ws₁ ++ ws₂) = wordBoundedLang ws₁ * wordBoundedLang ws₂ := by
  induction ws₁ with
  | nil => simp [wordBoundedLang]
  | cons w ws₁ ih => simp [wordBoundedLang, ih, mul_assoc]

/-- The empty word belongs to every `wordBoundedLang ws`. -/
theorem nil_mem_wordBoundedLang {α : Type*} (ws : List (List α)) :
    [] ∈ wordBoundedLang ws := by
  rw [mem_wordBoundedLang_iff]
  refine ⟨fun _ ↦ 0, ?_⟩
  simp

/-- `wordBoundedLang ws₁` is contained in `wordBoundedLang (ws₁ ++ ws₂)`. -/
theorem wordBoundedLang_le_append_left {α : Type*} (ws₁ ws₂ : List (List α)) :
    wordBoundedLang ws₁ ≤ wordBoundedLang (ws₁ ++ ws₂) := by
  intro x hx
  change x ∈ wordBoundedLang (ws₁ ++ ws₂)
  rw [wordBoundedLang_append, Language.mem_mul]
  exact ⟨x, hx, [], nil_mem_wordBoundedLang ws₂, List.append_nil x⟩

/-- `wordBoundedLang ws₂` is contained in `wordBoundedLang (ws₁ ++ ws₂)`. -/
theorem wordBoundedLang_le_append_right {α : Type*} (ws₁ ws₂ : List (List α)) :
    wordBoundedLang ws₂ ≤ wordBoundedLang (ws₁ ++ ws₂) := by
  intro x hx
  change x ∈ wordBoundedLang (ws₁ ++ ws₂)
  rw [wordBoundedLang_append, Language.mem_mul]
  exact ⟨[], nil_mem_wordBoundedLang ws₁, x, hx, List.nil_append x⟩

/-- Every finite union of word-bounded languages is word-bounded. -/
theorem IsWordBounded.add {α : Type*} {L₁ L₂ : Language α}
    (h₁ : IsWordBounded L₁) (h₂ : IsWordBounded L₂) : IsWordBounded (L₁ + L₂) := by
  rcases h₁ with ⟨ws₁, hws₁⟩
  rcases h₂ with ⟨ws₂, hws₂⟩
  refine ⟨ws₁ ++ ws₂, fun x hx ↦ ?_⟩
  change x ∈ L₁ + L₂ at hx
  rw [Language.mem_add] at hx
  rcases hx with hx | hx
  · exact wordBoundedLang_le_append_left ws₁ ws₂ (hws₁ hx)
  · exact wordBoundedLang_le_append_right ws₁ ws₂ (hws₂ hx)

/-- Concatenation of word-bounded languages is word-bounded. -/
theorem IsWordBounded.mul {α : Type*} {L₁ L₂ : Language α}
    (h₁ : IsWordBounded L₁) (h₂ : IsWordBounded L₂) : IsWordBounded (L₁ * L₂) := by
  rcases h₁ with ⟨ws₁, hws₁⟩
  rcases h₂ with ⟨ws₂, hws₂⟩
  refine ⟨ws₁ ++ ws₂, ?_⟩
  rw [wordBoundedLang_append]
  exact mul_le_mul' hws₁ hws₂

/-- Any subset of a word-bounded language is word-bounded. -/
theorem IsWordBounded.mono {α : Type*} {L₁ L₂ : Language α}
    (hsub : L₁ ≤ L₂) (h₂ : IsWordBounded L₂) : IsWordBounded L₁ :=
  let ⟨ws, hws⟩ := h₂; ⟨ws, hsub.trans hws⟩

/-- The zero (empty) language is word-bounded. -/
theorem isWordBounded_zero {α : Type*} : IsWordBounded (0 : Language α) :=
  ⟨[], bot_le⟩

/-- The unit language `{[]}` is word-bounded. -/
theorem isWordBounded_one {α : Type*} : IsWordBounded (1 : Language α) :=
  ⟨[], le_rfl⟩

/-- Any singleton language `{w}` is word-bounded. -/
theorem isWordBounded_singleton {α : Type*} (w : List α) :
    IsWordBounded ({w} : Language α) := by
  refine ⟨[w], fun x hx ↦ ?_⟩
  have hxw : x = w := hx
  subst hxw
  change x ∈ wordBoundedLang [x]
  rw [mem_wordBoundedLang_iff]
  exact ⟨fun _ ↦ 1, by simp⟩

/-- Build the canonical ordered word `a₁^{i₁} a₂^{i₂} ⋯ aₘ^{iₘ}` from a list of letters and
exponents. -/
def letterWord {α : Type*} (as : List α) (e : Fin as.length → ℕ) : List α :=
  (List.ofFn fun i : Fin as.length ↦ List.replicate (e i) (as.get i)).flatten

theorem letterWord_nil {α : Type*} (e : Fin 0 → ℕ) : letterWord ([] : List α) e = [] := by
  simp [letterWord]

theorem letterWord_cons {α : Type*} (a : α) (as : List α) (e : Fin (as.length + 1) → ℕ) :
    letterWord (a :: as) e = List.replicate (e 0) a ++ letterWord as (fun j ↦ e j.succ) := by
  simp [letterWord, List.ofFn_succ]

/-- Membership in `letterBoundedLang as` via `letterWord`. -/
theorem mem_letterBoundedLang_iff {α : Type*} (as : List α) (x : List α) :
    x ∈ letterBoundedLang as ↔ ∃ e : Fin as.length → ℕ, x = letterWord as e := by
  unfold letterBoundedLang
  rw [mem_wordBoundedLang_iff]
  constructor
  · rintro ⟨e, rfl⟩
    refine ⟨fun i ↦ e (i.cast (List.length_map _).symm), ?_⟩
    unfold letterWord
    congr 1
    refine List.ext_get (by simp) fun i hi₁ hi₂ ↦ ?_
    simp [List.flatten_replicate_singleton]
  · rintro ⟨e, rfl⟩
    refine ⟨fun i ↦ e (i.cast (List.length_map _)), ?_⟩
    unfold letterWord
    congr 1
    refine List.ext_get (by simp) fun i hi₁ hi₂ ↦ ?_
    simp [List.flatten_replicate_singleton]

/-- On a finite alphabet, `L` is strictly letter-bounded iff `L ⊆ a₁* ⋯ aₘ*` for some
ordering `a₁, …, aₘ` listing every symbol of `Σ` once (a permutation of `Σ`, `main.tex:598`). -/
theorem isStrictlyLetterBounded_iff_exists_perm {α : Type*} [Finite α]
    (L : Language α) :
    IsStrictlyLetterBounded L ↔
      ∃ as : List α, as.Nodup ∧ (∀ a : α, a ∈ as) ∧ L ≤ letterBoundedLang as := by
  classical
  have := Fintype.ofFinite α
  constructor
  · rintro ⟨as, hnodup, hL⟩
    let rest := Finset.univ.toList.filter (fun a ↦ a ∉ as)
    refine ⟨as ++ rest, ?_, ?_, ?_⟩
    · rw [List.nodup_append]
      refine ⟨hnodup, (Finset.nodup_toList _).filter _, fun a ha b hb hab ↦ ?_⟩
      subst hab
      simp only [rest, List.mem_filter] at hb
      exact of_decide_eq_true hb.2 ha
    · intro a
      by_cases ha : a ∈ as
      · exact List.mem_append_left _ ha
      · exact List.mem_append_right _ (List.mem_filter.2 ⟨by simp, by simpa using ha⟩)
    · refine hL.trans ?_
      unfold letterBoundedLang
      rw [List.map_append]
      exact wordBoundedLang_le_append_left _ _
  · rintro ⟨as, hnodup, _, hL⟩
    exact ⟨as, hnodup, hL⟩

/-- The Parikh vector `ψ(w) : α → ℕ` counting occurrences of each letter in `w` (`main.tex:461`). -/
def parikhWord {α : Type*} [DecidableEq α] (w : List α) : α → ℕ :=
  fun a ↦ w.count a

theorem parikhWord_apply {α : Type*} [DecidableEq α] (w : List α) (a : α) :
    parikhWord w a = w.count a := by rfl

/-- The Parikh image `ψ(L) ⊆ (α → ℕ)` of a language `L` (`main.tex:468`). -/
def parikhImage {α : Type*} [DecidableEq α] (L : Language α) : Set (α → ℕ) :=
  parikhWord '' L

theorem mem_parikhImage_iff {α : Type*} [DecidableEq α] (L : Language α) (v : α → ℕ) :
    v ∈ parikhImage L ↔ ∃ w ∈ L, parikhWord w = v :=
  Iff.rfl

@[simp] theorem parikhWord_nil {α : Type*} [DecidableEq α] : parikhWord ([] : List α) = 0 := by
  ext a; simp [parikhWord]

@[simp] theorem parikhWord_append {α : Type*} [DecidableEq α] (u v : List α) :
    parikhWord (u ++ v) = parikhWord u + parikhWord v := by
  ext a; simp [parikhWord, List.count_append]

@[simp] theorem parikhWord_singleton {α : Type*} [DecidableEq α] (a : α) :
    parikhWord [a] = Pi.single a 1 := by
  ext b
  by_cases h : b = a
  · subst h; simp [parikhWord]
  · simp only [parikhWord, Pi.single_eq_of_ne h]
    exact List.count_eq_zero.2 (by simp [h])

/-- The sum of coordinates of `parikhWord w` equals `w.length`. -/
theorem sum_parikhWord {α : Type*} [Fintype α] [DecidableEq α] (w : List α) :
    ∑ a : α, parikhWord w a = w.length := by
  induction w with
  | nil => simp
  | cons a w ih =>
    have hcons : a :: w = [a] ++ w := rfl
    rw [hcons, parikhWord_append]
    simp only [Pi.add_apply, Finset.sum_add_distrib, ih, parikhWord_singleton]
    have hsingle : ∑ x : α, Pi.single a (1 : ℕ) x = 1 := by
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hba
        exact Pi.single_eq_of_ne hba _
      · intro ha
        exact absurd (Finset.mem_univ a) ha
    rw [hsingle, List.length_append, List.length_singleton]

private lemma list_sum_ofFn {n : ℕ} (f : Fin n → ℕ) : (List.ofFn f).sum = ∑ i : Fin n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.sum_cons, ih, Fin.sum_univ_succ]

/-- Counting a symbol in `letterWord as e` when `as` has no duplicates. -/
theorem count_letterWord {α : Type*} [DecidableEq α] {as : List α} (hnodup : as.Nodup)
    (e : Fin as.length → ℕ) (i : Fin as.length) :
    (letterWord as e).count (as.get i) = e i := by
  unfold letterWord
  rw [List.count_flatten]
  simp only [List.map_ofFn, Function.comp_def, list_sum_ofFn]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    have hne : as.get j ≠ as.get i := fun h ↦ hji ((List.nodup_iff_injective_get.1 hnodup) h)
    rw [List.count_replicate]
    simp only [List.get_eq_getElem] at hne
    simp [hne]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- A symbol not in `as` does not occur in `letterWord as e`. -/
theorem count_letterWord_of_notMem {α : Type*} [DecidableEq α] {as : List α}
    (e : Fin as.length → ℕ) {a : α} (ha : a ∉ as) :
    (letterWord as e).count a = 0 := by
  unfold letterWord
  rw [List.count_flatten]
  simp only [List.map_ofFn, Function.comp_def, list_sum_ofFn]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hne : as.get j ≠ a := fun h ↦ ha (h ▸ List.get_mem as j)
  rw [List.count_replicate]
  simp only [List.get_eq_getElem] at hne
  simp [hne]

/-- For a strictly letter-bounded language `L ⊆ a₁* ⋯ aₘ*`, `parikhWord` is injective on
`letterBoundedLang as`, giving the one-to-one correspondence with `ψ(L)` (`main.tex:480–484`). -/
theorem parikhWord_injOn_letterBoundedLang {α : Type*} [DecidableEq α] {as : List α}
    (hnodup : as.Nodup) :
    Set.InjOn parikhWord (letterBoundedLang as) := by
  intro x hx y hy hxy
  change x ∈ letterBoundedLang as at hx
  change y ∈ letterBoundedLang as at hy
  rw [mem_letterBoundedLang_iff] at hx hy
  rcases hx with ⟨e₁, rfl⟩
  rcases hy with ⟨e₂, rfl⟩
  have he : e₁ = e₂ := by
    funext i
    have h1 := count_letterWord hnodup e₁ i
    have h2 := count_letterWord hnodup e₂ i
    have hEq := congrFun hxy (as.get i)
    simp only [parikhWord] at hEq
    omega
  rw [he]

/-- Explicit characterization `main.tex:483`: when `L ⊆ a₁* ⋯ aₘ*` with `a₁, …, aₘ` distinct,
`letterWord as e ∈ L ↔ parikhWord (letterWord as e) ∈ parikhImage L`. -/
theorem letterWord_mem_iff_parikh {α : Type*} [DecidableEq α] {as : List α} (hnodup : as.Nodup)
    {L : Language α} (hL : L ≤ letterBoundedLang as) (e : Fin as.length → ℕ) :
    letterWord as e ∈ L ↔ parikhWord (letterWord as e) ∈ parikhImage L := by
  constructor
  · exact fun h ↦ ⟨letterWord as e, h, rfl⟩
  · rintro ⟨w, hw, hpar⟩
    have hmem : letterWord as e ∈ letterBoundedLang as :=
      (mem_letterBoundedLang_iff as _).2 ⟨e, rfl⟩
    have heq : w = letterWord as e :=
      parikhWord_injOn_letterBoundedLang hnodup (hL hw) hmem hpar
    exact heq ▸ hw

end Papers.arxiv_2608_24259
