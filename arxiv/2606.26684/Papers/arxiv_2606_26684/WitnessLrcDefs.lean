module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jana Schulz, "Parallel Communicating Finite
   Automata: The Non-Forgetting Model", arXiv:2606.26684, https://arxiv.org/abs/2606.26684, DOI:
   https://doi.org/10.4204/EPTCS.446.6. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_26684.WitnessLanguages

import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Set.Subsingleton
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Proposition 1 Automaton & Component Dynamics (`dcpcfaLrc`)

Formalization of Proposition 1 (`main.tex:536-542`) of Jana Schulz,
*"Parallel Communicating Finite Automata: The Non-Forgetting Model"* (`arXiv:2606.26684`).

## Main results

* `lrc_mem_dcpcfa`, `lrc_mem_nfDCPCFA`: for all `k ≥ 3`, `L_rc ∈ ℒ(DCPCFA(k))` and
  `L_rc ∈ ℒ(nfDCPCFA(k))`.
-/

public section

namespace Papers.arxiv_2606_26684

section Prop1DCPCFA

/-- Phase of the slowed-down third component `A_3` in `dcpcfaLrc`. -/
inductive LrcA3Phase : Type
  | scanU
  | scanC
  | scanV
  | scanU2
  deriving DecidableEq

/-- Unified state type for the classical `DCPCFA(3)` recognizing `L_rc` (Proposition 1). -/
inductive LrcState : Type
  | a1Init
  | a1SkipC
  | a1Accept
  | a2U
  | a2C
  | a2V
  | a2Dollar
  | a2U2a
  | a2U2b
  | a2Hash2
  | a2Done
  | a3Scan (ph : LrcA3Phase) (v0 : Option Bool) (tick : Fin 3)
  | a3CheckV0 (v0 : Option Bool)
  | a3EmptyOk
  | a3V0Ok
  | a3Va
  | a3Vb
  | a3Veoi
  deriving DecidableEq

instance instFiniteLrcA3Phase : Finite LrcA3Phase := by
  refine Finite.of_equiv (Fin 4) ?_
  exact
    { toFun := fun i => match i.val with | 0 => .scanU | 1 => .scanC | 2 => .scanV | _ => .scanU2
      invFun := fun p => match p with
        | .scanU => ⟨0, by decide⟩ | .scanC => ⟨1, by decide⟩
        | .scanV => ⟨2, by decide⟩ | .scanU2 => ⟨3, by decide⟩
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun p => by cases p <;> rfl }

instance instFiniteLrcState : Finite LrcState := by
  refine Finite.of_equiv
    (Fin 16 ⊕ (LrcA3Phase × Option Bool × Fin 3) ⊕ Option Bool) ?_
  exact
    { toFun := fun x => match x with
        | .inl i => match i.val with
          | 0 => .a1Init | 1 => .a1SkipC | 2 => .a1Accept
          | 3 => .a2U | 4 => .a2C | 5 => .a2V | 6 => .a2Dollar
          | 7 => .a2U2a | 8 => .a2U2b | 9 => .a2Hash2 | 10 => .a2Done
          | 11 => .a3EmptyOk | 12 => .a3V0Ok | 13 => .a3Va | 14 => .a3Vb
          | _ => .a3Veoi
        | .inr (.inl (ph, v0, t)) => .a3Scan ph v0 t
        | .inr (.inr v0) => .a3CheckV0 v0
      invFun := fun s => match s with
        | .a1Init => .inl ⟨0, by decide⟩ | .a1SkipC => .inl ⟨1, by decide⟩
        | .a1Accept => .inl ⟨2, by decide⟩ | .a2U => .inl ⟨3, by decide⟩
        | .a2C => .inl ⟨4, by decide⟩ | .a2V => .inl ⟨5, by decide⟩
        | .a2Dollar => .inl ⟨6, by decide⟩ | .a2U2a => .inl ⟨7, by decide⟩
        | .a2U2b => .inl ⟨8, by decide⟩ | .a2Hash2 => .inl ⟨9, by decide⟩
        | .a2Done => .inl ⟨10, by decide⟩ | .a3EmptyOk => .inl ⟨11, by decide⟩
        | .a3V0Ok => .inl ⟨12, by decide⟩ | .a3Va => .inl ⟨13, by decide⟩
        | .a3Vb => .inl ⟨14, by decide⟩ | .a3Veoi => .inl ⟨15, by decide⟩
        | .a3Scan ph v0 t => .inr (.inl (ph, v0, t))
        | .a3CheckV0 v0 => .inr (.inr v0)
      left_inv := fun x => by
        rcases x with i | ⟨_, _, _⟩ | _
        · fin_cases i <;> rfl
        · rfl
        · rfl
      right_inv := fun s => by cases s <;> rfl }

/-- Query state by which component `A_1` queries component `A_2` in `dcpcfaLrc`. -/
@[expose]
def qA2 : PCFAState 3 LrcState ⟨0, by decide⟩ := .query ⟨1, by decide⟩ (by decide)

/-- Query state by which component `A_1` queries component `A_3` in `dcpcfaLrc`. -/
@[expose]
def qA3 : PCFAState 3 LrcState ⟨0, by decide⟩ := .query ⟨2, by decide⟩ (by decide)

/-- Classical deterministic centralized non-returning `DCPCFA(3)` recognizing `L_rc`
(Proposition 1, `main.tex:536-542`). -/
@[expose]
def dcpcfaLrc : PCFA 3 Sym5 LrcState where
  δ := fun i st x =>
    match i with
    | ⟨0, _⟩ =>
      match st, x with
      | .a1Init, .eps => {qA2}
      | .a2U, .eps | .a2C, .eps | .a2V, .eps | .a2Dollar, .eps => {qA2}
      | .a2U2a, .sym (.sym .a) => {qA2}
      | .a2U2b, .sym (.sym .b) => {qA2}
      | .a2Hash2, .sym (.sym .hash) => {.state .a1SkipC}
      | .a1SkipC, .sym (.sym .c) => {.state .a1SkipC}
      | .a1SkipC, .sym (.sym .a) | .a1SkipC, .sym (.sym .b) | .a1SkipC, .sym (.sym .dollar) =>
        {qA3}
      | .a3Scan _ _ _, .eps | .a3CheckV0 _, .eps | .a3V0Ok, .eps => {qA3}
      | .a3EmptyOk, .eps => {.state .a1Accept}
      | .a3Va, .sym (.sym .a) => {qA3}
      | .a3Vb, .sym (.sym .b) => {qA3}
      | .a3Veoi, .sym (.sym .dollar) => {.state .a1Accept}
      | _, _ => ∅
    | ⟨1, _⟩ =>
      match st, x with
      | .a2U, .sym (.sym .a) | .a2U, .sym (.sym .b) => {.state .a2U}
      | .a2U, .sym (.sym .hash) => {.state .a2C}
      | .a2C, .sym (.sym .c) => {.state .a2C}
      | .a2C, .sym (.sym .a) | .a2C, .sym (.sym .b) => {.state .a2V}
      | .a2C, .sym (.sym .dollar) => {.state .a2Dollar}
      | .a2V, .sym (.sym .a) | .a2V, .sym (.sym .b) => {.state .a2V}
      | .a2V, .sym (.sym .dollar) => {.state .a2Dollar}
      | .a2Dollar, .sym (.sym .a) | .a2U2a, .sym (.sym .a) | .a2U2b, .sym (.sym .a) =>
        {.state .a2U2a}
      | .a2Dollar, .sym (.sym .b) | .a2U2a, .sym (.sym .b) | .a2U2b, .sym (.sym .b) =>
        {.state .a2U2b}
      | .a2Dollar, .sym (.sym .hash) | .a2U2a, .sym (.sym .hash) | .a2U2b, .sym (.sym .hash) =>
        {.state .a2Hash2}
      | .a2Hash2, .sym (.sym .a) | .a2Hash2, .sym (.sym .b) => {.state .a2Hash2}
      | .a2Hash2, .sym .eoi | .a2Done, .sym .eoi => {.state .a2Done}
      | _, _ => ∅
    | ⟨2, _⟩ =>
      match st, x with
      | .a3Scan ph v0 ⟨0, _⟩, .eps => {.state (.a3Scan ph v0 ⟨1, by decide⟩)}
      | .a3Scan ph v0 ⟨1, _⟩, .eps => {.state (.a3Scan ph v0 ⟨2, by decide⟩)}
      | .a3Scan .scanU v0 ⟨2, _⟩, .sym (.sym .a) | .a3Scan .scanU v0 ⟨2, _⟩, .sym (.sym .b) =>
        {.state (.a3Scan .scanU v0 ⟨0, by decide⟩)}
      | .a3Scan .scanU v0 ⟨2, _⟩, .sym (.sym .hash) =>
        {.state (.a3Scan .scanC v0 ⟨0, by decide⟩)}
      | .a3Scan .scanC v0 ⟨2, _⟩, .sym (.sym .c) =>
        {.state (.a3Scan .scanC v0 ⟨0, by decide⟩)}
      | .a3Scan .scanC _ ⟨2, _⟩, .sym (.sym .a) =>
        {.state (.a3Scan .scanV (some false) ⟨0, by decide⟩)}
      | .a3Scan .scanC _ ⟨2, _⟩, .sym (.sym .b) =>
        {.state (.a3Scan .scanV (some true) ⟨0, by decide⟩)}
      | .a3Scan .scanC _ ⟨2, _⟩, .sym (.sym .dollar) =>
        {.state (.a3Scan .scanU2 none ⟨0, by decide⟩)}
      | .a3Scan .scanV v0 ⟨2, _⟩, .sym (.sym .a) | .a3Scan .scanV v0 ⟨2, _⟩, .sym (.sym .b) =>
        {.state (.a3Scan .scanV v0 ⟨0, by decide⟩)}
      | .a3Scan .scanV v0 ⟨2, _⟩, .sym (.sym .dollar) =>
        {.state (.a3Scan .scanU2 v0 ⟨0, by decide⟩)}
      | .a3Scan .scanU2 v0 ⟨2, _⟩, .sym (.sym .a) | .a3Scan .scanU2 v0 ⟨2, _⟩, .sym (.sym .b) =>
        {.state (.a3Scan .scanU2 v0 ⟨0, by decide⟩)}
      | .a3Scan .scanU2 v0 ⟨2, _⟩, .sym (.sym .hash) => {.state (.a3CheckV0 v0)}
      | .a3CheckV0 none, .sym .eoi => {.state .a3EmptyOk}
      | .a3CheckV0 (some false), .sym (.sym .a) => {.state .a3V0Ok}
      | .a3CheckV0 (some true), .sym (.sym .b) => {.state .a3V0Ok}
      | .a3EmptyOk, .sym .eoi => {.state .a3EmptyOk}
      | .a3V0Ok, .sym (.sym .a) | .a3Va, .sym (.sym .a) | .a3Vb, .sym (.sym .a) => {.state .a3Va}
      | .a3V0Ok, .sym (.sym .b) | .a3Va, .sym (.sym .b) | .a3Vb, .sym (.sym .b) => {.state .a3Vb}
      | .a3V0Ok, .sym .eoi | .a3Va, .sym .eoi | .a3Vb, .sym .eoi | .a3Veoi, .sym .eoi =>
        {.state .a3Veoi}
      | _, _ => ∅
  init := fun i => match i.val with
    | 0 => .a1Init
    | 1 => .a2U
    | _ => .a3Scan .scanU none ⟨0, by decide⟩
  accept := fun i => match i.val with
    | 0 => {.a1Accept}
    | _ => ∅

theorem dcpcfaLrc_isDeterministic : dcpcfaLrc.IsDeterministic := by
  rw [PCFA.isDeterministic_iff]
  intro i st
  fin_cases i <;> dsimp only [dcpcfaLrc]
  · cases st with
    | a1Init | a2U | a2C | a2V | a2Dollar | a3Scan _ _ _ | a3CheckV0 _ | a3V0Ok | a3EmptyOk =>
      exact ⟨Set.subsingleton_singleton, fun _ => Set.subsingleton_empty, fun _ _ => rfl⟩
    | a1SkipC | a1Accept | a2U2a | a2U2b | a2Hash2 | a2Done | a3Va | a3Vb | a3Veoi =>
      refine ⟨Set.subsingleton_empty, fun a => ?_, fun _ ⟨_, h⟩ => False.elim h⟩
      cases a with
      | eoi => exact Set.subsingleton_empty
      | sym s =>
        cases s <;> first | exact Set.subsingleton_singleton | exact Set.subsingleton_empty
  · cases st <;>
    · refine ⟨Set.subsingleton_empty, fun a => ?_, fun _ ⟨_, h⟩ => False.elim h⟩
      cases a with
      | eoi => first | exact Set.subsingleton_singleton | exact Set.subsingleton_empty
      | sym s =>
        cases s <;> first | exact Set.subsingleton_singleton | exact Set.subsingleton_empty
  · cases st with
    | a3Scan ph v0 t =>
      cases t with
      | mk tv htv =>
        interval_cases tv
        · exact ⟨Set.subsingleton_singleton, fun _ => Set.subsingleton_empty, fun _ _ => rfl⟩
        · exact ⟨Set.subsingleton_singleton, fun _ => Set.subsingleton_empty, fun _ _ => rfl⟩
        · cases ph <;>
          · refine ⟨Set.subsingleton_empty, fun a => ?_, fun _ ⟨_, h⟩ => False.elim h⟩
            cases a with
            | eoi => exact Set.subsingleton_empty
            | sym s =>
              cases s <;> first | exact Set.subsingleton_singleton | exact Set.subsingleton_empty
    | a3CheckV0 v0 =>
      cases v0 with
      | none =>
        refine ⟨Set.subsingleton_empty, fun a => ?_, fun _ ⟨_, h⟩ => False.elim h⟩
        cases a with
        | eoi => exact Set.subsingleton_singleton
        | sym s => cases s <;> exact Set.subsingleton_empty
      | some b =>
        cases b <;>
        · refine ⟨Set.subsingleton_empty, fun a => ?_, fun _ ⟨_, h⟩ => False.elim h⟩
          cases a with
          | eoi => exact Set.subsingleton_empty
          | sym s =>
            cases s <;> first | exact Set.subsingleton_singleton | exact Set.subsingleton_empty
    | a3EmptyOk | a3V0Ok | a3Va | a3Vb | a3Veoi =>
      refine ⟨Set.subsingleton_empty, fun a => ?_, fun _ ⟨_, h⟩ => False.elim h⟩
      cases a with
      | eoi => exact Set.subsingleton_singleton
      | sym s =>
        cases s <;> first | exact Set.subsingleton_singleton | exact Set.subsingleton_empty
    | _ => exact ⟨Set.subsingleton_empty, fun _ => Set.subsingleton_empty,
      fun _ ⟨_, h⟩ => False.elim h⟩

theorem dcpcfaLrc_isCentralized : dcpcfaLrc.IsCentralized := by
  refine (PCFA.isCentralized_iff _).2 ⟨⟨0, by decide⟩, (PCFA.isCentralizedAt_iff _ _).2 ?_⟩
  intro i hne s x st hmem
  fin_cases i <;> dsimp only [dcpcfaLrc] at hmem
  · exact False.elim (hne rfl)
  · cases s with
    | a2U | a2C | a2V | a2Dollar | a2U2a | a2U2b | a2Hash2 | a2Done =>
      cases x with
      | eps => exact False.elim hmem
      | sym a =>
        cases a with
        | eoi =>
          dsimp only at hmem
          first | exact False.elim hmem | (rw [Set.mem_singleton_iff] at hmem; rw [hmem]; rfl)
        | sym sym =>
          cases sym <;>
          · dsimp only at hmem
            first | exact False.elim hmem | (rw [Set.mem_singleton_iff] at hmem; rw [hmem]; rfl)
    | _ => cases x <;> exact False.elim hmem
  · cases s with
    | a3Scan ph v0 t =>
      cases t with
      | mk tv htv =>
        interval_cases tv <;> cases x with
        | eps =>
          cases ph <;> cases v0 <;>
            first
            | exact False.elim hmem
            | (have h1 := Set.mem_singleton_iff.mp hmem; rw [h1]; rfl)
        | sym a =>
          cases ph <;> cases v0 <;> cases a with
          | eoi => exact False.elim hmem
          | sym sym =>
            cases sym <;>
              first
              | exact False.elim hmem
              | (have h1 := Set.mem_singleton_iff.mp hmem; rw [h1]; rfl)
    | a3CheckV0 v0 =>
      cases v0 with
      | none =>
        cases x with
        | eps => exact False.elim hmem
        | sym a =>
          cases a with
          | eoi => rw [Set.mem_singleton_iff] at hmem; rw [hmem]; rfl
          | sym sym => cases sym <;> exact False.elim hmem
      | some b =>
        cases b <;> cases x with
        | eps => exact False.elim hmem
        | sym a =>
          cases a with
          | eoi => exact False.elim hmem
          | sym sym =>
            cases sym <;>
            · dsimp only [dcpcfaLrc] at hmem
              first | exact False.elim hmem | (rw [Set.mem_singleton_iff] at hmem; rw [hmem]; rfl)
    | a3EmptyOk | a3V0Ok | a3Va | a3Vb | a3Veoi =>
      cases x with
      | eps => exact False.elim hmem
      | sym a =>
        cases a with
        | eoi =>
          dsimp only [dcpcfaLrc] at hmem
          rw [Set.mem_singleton_iff] at hmem; rw [hmem]; rfl
        | sym sym =>
          cases sym <;>
          · dsimp only [dcpcfaLrc] at hmem
            first | exact False.elim hmem | (rw [Set.mem_singleton_iff] at hmem; rw [hmem]; rfl)
    | _ => cases x <;> exact False.elim hmem

/-- Deterministic next-state/next-tape function for non-querying component `A_2` (`i = 1`). -/
@[expose]
def a2Step (st : LrcState) (t : List Sym5) : Option (LrcState × List Sym5) :=
  match st, headSym t with
  | .a2U, .sym .a | .a2U, .sym .b => some (.a2U, advanceTape t .right)
  | .a2U, .sym .hash => some (.a2C, advanceTape t .right)
  | .a2C, .sym .c => some (.a2C, advanceTape t .right)
  | .a2C, .sym .a | .a2C, .sym .b => some (.a2V, advanceTape t .right)
  | .a2C, .sym .dollar => some (.a2Dollar, advanceTape t .right)
  | .a2V, .sym .a | .a2V, .sym .b => some (.a2V, advanceTape t .right)
  | .a2V, .sym .dollar => some (.a2Dollar, advanceTape t .right)
  | .a2Dollar, .sym .a | .a2U2a, .sym .a | .a2U2b, .sym .a => some (.a2U2a, advanceTape t .right)
  | .a2Dollar, .sym .b | .a2U2a, .sym .b | .a2U2b, .sym .b => some (.a2U2b, advanceTape t .right)
  | .a2Dollar, .sym .hash | .a2U2a, .sym .hash | .a2U2b, .sym .hash =>
    some (.a2Hash2, advanceTape t .right)
  | .a2Hash2, .sym .a | .a2Hash2, .sym .b => some (.a2Hash2, advanceTape t .right)
  | .a2Hash2, .eoi | .a2Done, .eoi => some (.a2Done, advanceTape t .right)
  | _, _ => none

/-- Deterministic next-state/next-tape function for non-querying component `A_3` (`i = 2`). -/
@[expose]
def a3Step (st : LrcState) (t : List Sym5) : Option (LrcState × List Sym5) :=
  match st with
  | .a3Scan ph v0 ⟨0, _⟩ => some (.a3Scan ph v0 ⟨1, by decide⟩, t)
  | .a3Scan ph v0 ⟨1, _⟩ => some (.a3Scan ph v0 ⟨2, by decide⟩, t)
  | .a3Scan .scanU v0 ⟨2, _⟩ =>
    match headSym t with
    | .sym .a | .sym .b => some (.a3Scan .scanU v0 ⟨0, by decide⟩, advanceTape t .right)
    | .sym .hash => some (.a3Scan .scanC v0 ⟨0, by decide⟩, advanceTape t .right)
    | _ => none
  | .a3Scan .scanC v0 ⟨2, _⟩ =>
    match headSym t with
    | .sym .c => some (.a3Scan .scanC v0 ⟨0, by decide⟩, advanceTape t .right)
    | .sym .a => some (.a3Scan .scanV (some false) ⟨0, by decide⟩, advanceTape t .right)
    | .sym .b => some (.a3Scan .scanV (some true) ⟨0, by decide⟩, advanceTape t .right)
    | .sym .dollar => some (.a3Scan .scanU2 none ⟨0, by decide⟩, advanceTape t .right)
    | _ => none
  | .a3Scan .scanV v0 ⟨2, _⟩ =>
    match headSym t with
    | .sym .a | .sym .b => some (.a3Scan .scanV v0 ⟨0, by decide⟩, advanceTape t .right)
    | .sym .dollar => some (.a3Scan .scanU2 v0 ⟨0, by decide⟩, advanceTape t .right)
    | _ => none
  | .a3Scan .scanU2 v0 ⟨2, _⟩ =>
    match headSym t with
    | .sym .a | .sym .b => some (.a3Scan .scanU2 v0 ⟨0, by decide⟩, advanceTape t .right)
    | .sym .hash => some (.a3CheckV0 v0, advanceTape t .right)
    | _ => none
  | .a3CheckV0 none =>
    match headSym t with
    | .eoi => some (.a3EmptyOk, advanceTape t .right)
    | _ => none
  | .a3CheckV0 (some false) =>
    match headSym t with
    | .sym .a => some (.a3V0Ok, advanceTape t .right)
    | _ => none
  | .a3CheckV0 (some true) =>
    match headSym t with
    | .sym .b => some (.a3V0Ok, advanceTape t .right)
    | _ => none
  | .a3EmptyOk =>
    match headSym t with
    | .eoi => some (.a3EmptyOk, advanceTape t .right)
    | _ => none
  | .a3V0Ok | .a3Va | .a3Vb =>
    match headSym t with
    | .sym .a => some (.a3Va, advanceTape t .right)
    | .sym .b => some (.a3Vb, advanceTape t .right)
    | .eoi => some (.a3Veoi, advanceTape t .right)
    | _ => none
  | .a3Veoi =>
    match headSym t with
    | .eoi => some (.a3Veoi, advanceTape t .right)
    | _ => none
  | _ => none

/-- Deterministic macro-step trajectory of component `A_2` in `dcpcfaLrc` on word `w`. -/
@[expose]
def a2Run (w : List Sym5) : ℕ → Option (LrcState × List Sym5)
  | 0 => some (.a2U, w)
  | n + 1 => (a2Run w n).bind fun p => a2Step p.1 p.2

@[simp] theorem a2Run_zero (w : List Sym5) : a2Run w 0 = some (.a2U, w) := rfl
@[simp] theorem a2Run_succ (w : List Sym5) (n : ℕ) :
    a2Run w (n + 1) = (a2Run w n).bind fun p => a2Step p.1 p.2 := rfl

/-- Deterministic macro-step trajectory of component `A_3` in `dcpcfaLrc` on word `w`. -/
@[expose]
def a3Run (w : List Sym5) : ℕ → Option (LrcState × List Sym5)
  | 0 => some (.a3Scan .scanU none ⟨0, by decide⟩, w)
  | n + 1 => (a3Run w n).bind fun p => a3Step p.1 p.2

@[simp] theorem a3Run_zero (w : List Sym5) :
    a3Run w 0 = some (.a3Scan .scanU none ⟨0, by decide⟩, w) := rfl
@[simp] theorem a3Run_succ (w : List Sym5) (n : ℕ) :
    a3Run w (n + 1) = (a3Run w n).bind fun p => a3Step p.1 p.2 := rfl

/-- Soundness of `A_3` alone: if `a3Run w n` reaches `.a3EmptyOk` or `.a3Veoi`, then `w` has the
exact syntactic shape `wordLrcGen u v x u' v'` with `u, v, u', v' ∈ {a, b}*`. -/
private theorem a3Run_formatted {w : List Sym5} :
    ∀ n st t, a3Run w n = some (st, t) →
      (st = .a3EmptyOk ∨ st = .a3Veoi) →
      ∃ u v x u' v', IsABWord u ∧ IsABWord v ∧ IsABWord u' ∧ IsABWord v' ∧
        w = wordLrcGen u v x u' v' := by
  let Inv3 (st : LrcState) (t : List Sym5) : Prop :=
    match st with
    | .a3Scan .scanU _ _ => ∃ u, IsABWord u ∧ w = u ++ t
    | .a3Scan .scanC _ _ => ∃ u x, IsABWord u ∧ w = u ++ [.hash] ++ List.replicate x .c ++ t
    | .a3Scan .scanV _ _ =>
      ∃ u x v, IsABWord u ∧ IsABWord v ∧ w = u ++ [.hash] ++ List.replicate x .c ++ v ++ t
    | .a3Scan .scanU2 _ _ =>
      ∃ u x v u', IsABWord u ∧ IsABWord v ∧ IsABWord u' ∧
        w = u ++ [.hash] ++ List.replicate x .c ++ v ++ [.dollar] ++ u' ++ t
    | .a3CheckV0 _ | .a3V0Ok | .a3Va | .a3Vb =>
      ∃ u x v u' v', IsABWord u ∧ IsABWord v ∧ IsABWord u' ∧ IsABWord v' ∧
        w = wordLrcGen u v x u' v' ++ t
    | .a3EmptyOk | .a3Veoi =>
      ∃ u v x u' v', IsABWord u ∧ IsABWord v ∧ IsABWord u' ∧ IsABWord v' ∧
        w = wordLrcGen u v x u' v'
    | _ => False
  have hstep : ∀ st t st' t', Inv3 st t → a3Step st t = some (st', t') → Inv3 st' t' := by
    intro st t st' t' hi hs
    cases st with
    | a3Scan ph v0 tick =>
      fin_cases tick
      · simp only [a3Step, Option.some.injEq, Prod.mk.injEq] at hs
        rcases hs with ⟨rfl, rfl⟩; cases ph <;> exact hi
      · simp only [a3Step, Option.some.injEq, Prod.mk.injEq] at hs
        rcases hs with ⟨rfl, rfl⟩; cases ph <;> exact hi
      · cases ph with
        | scanU =>
          rcases hi with ⟨u, hu, hw⟩
          cases ht : t with
          | nil => simp [a3Step, ht] at hs
          | cons sym rest =>
            simp only [a3Step, ht, headSym_cons] at hs
            cases sym with
            | a =>
              simp only [Option.some.injEq, Prod.mk.injEq] at hs
              rcases hs with ⟨rfl, rfl⟩
              exact ⟨u ++ [.a],
                isABWord_append.2 ⟨hu, isABWord_cons.2 ⟨Or.inl rfl, isABWord_nil⟩⟩,
                by simp [hw, ht, List.append_assoc]⟩
            | b =>
              simp only [Option.some.injEq, Prod.mk.injEq] at hs
              rcases hs with ⟨rfl, rfl⟩
              exact ⟨u ++ [.b],
                isABWord_append.2 ⟨hu, isABWord_cons.2 ⟨Or.inr rfl, isABWord_nil⟩⟩,
                by simp [hw, ht, List.append_assoc]⟩
            | hash =>
              simp only [Option.some.injEq, Prod.mk.injEq] at hs
              rcases hs with ⟨rfl, rfl⟩
              exact ⟨u, 0, hu, by simp [hw, ht, List.append_assoc]⟩
            | c | dollar => cases hs
        | scanC =>
          rcases hi with ⟨u, x, hu, hw⟩
          cases ht : t with
          | nil => simp [a3Step, ht] at hs
          | cons sym rest =>
            simp only [a3Step, ht, headSym_cons] at hs
            cases sym with
            | c =>
              simp only [Option.some.injEq, Prod.mk.injEq] at hs
              rcases hs with ⟨rfl, rfl⟩
              exact ⟨u, x + 1, hu, by
                simp only [advanceTape_cons_right, List.replicate_succ', List.append_assoc,
                  List.singleton_append] at hw ⊢
                simpa [ht, List.append_assoc] using hw⟩
            | a =>
              simp only [Option.some.injEq, Prod.mk.injEq] at hs
              rcases hs with ⟨rfl, rfl⟩
              exact ⟨u, x, [.a], hu, isABWord_cons.2 ⟨Or.inl rfl, isABWord_nil⟩,
                by simp [hw, ht, List.append_assoc]⟩
            | b =>
              simp only [Option.some.injEq, Prod.mk.injEq] at hs
              rcases hs with ⟨rfl, rfl⟩
              exact ⟨u, x, [.b], hu, isABWord_cons.2 ⟨Or.inr rfl, isABWord_nil⟩,
                by simp [hw, ht, List.append_assoc]⟩
            | dollar =>
              simp only [Option.some.injEq, Prod.mk.injEq] at hs
              rcases hs with ⟨rfl, rfl⟩
              exact ⟨u, x, [], [], hu, isABWord_nil, isABWord_nil,
                by simp [hw, ht, List.append_assoc]⟩
            | hash => cases hs
        | scanV =>
          rcases hi with ⟨u, x, v, hu, hv, hw⟩
          cases ht : t with
          | nil => simp [a3Step, ht] at hs
          | cons sym rest =>
            simp only [a3Step, ht, headSym_cons] at hs
            cases sym with
            | a =>
              simp only [Option.some.injEq, Prod.mk.injEq] at hs
              rcases hs with ⟨rfl, rfl⟩
              exact ⟨u, x, v ++ [.a], hu,
                isABWord_append.2 ⟨hv, isABWord_cons.2 ⟨Or.inl rfl, isABWord_nil⟩⟩,
                by simp [hw, ht, List.append_assoc]⟩
            | b =>
              simp only [Option.some.injEq, Prod.mk.injEq] at hs
              rcases hs with ⟨rfl, rfl⟩
              exact ⟨u, x, v ++ [.b], hu,
                isABWord_append.2 ⟨hv, isABWord_cons.2 ⟨Or.inr rfl, isABWord_nil⟩⟩,
                by simp [hw, ht, List.append_assoc]⟩
            | dollar =>
              simp only [Option.some.injEq, Prod.mk.injEq] at hs
              rcases hs with ⟨rfl, rfl⟩
              exact ⟨u, x, v, [], hu, hv, isABWord_nil, by simp [hw, ht, List.append_assoc]⟩
            | c | hash => cases hs
        | scanU2 =>
          rcases hi with ⟨u, x, v, u', hu, hv, hu', hw⟩
          cases ht : t with
          | nil => simp [a3Step, ht] at hs
          | cons sym rest =>
            simp only [a3Step, ht, headSym_cons] at hs
            cases sym with
            | a =>
              simp only [Option.some.injEq, Prod.mk.injEq] at hs
              rcases hs with ⟨rfl, rfl⟩
              exact ⟨u, x, v, u' ++ [.a], hu, hv,
                isABWord_append.2 ⟨hu', isABWord_cons.2 ⟨Or.inl rfl, isABWord_nil⟩⟩,
                by simp [hw, ht, List.append_assoc]⟩
            | b =>
              simp only [Option.some.injEq, Prod.mk.injEq] at hs
              rcases hs with ⟨rfl, rfl⟩
              exact ⟨u, x, v, u' ++ [.b], hu, hv,
                isABWord_append.2 ⟨hu', isABWord_cons.2 ⟨Or.inr rfl, isABWord_nil⟩⟩,
                by simp [hw, ht, List.append_assoc]⟩
            | hash =>
              simp only [Option.some.injEq, Prod.mk.injEq] at hs
              rcases hs with ⟨rfl, rfl⟩
              exact ⟨u, x, v, u', [], hu, hv, hu', isABWord_nil,
                by simp [wordLrcGen_eq_append_u, hw, ht, List.append_assoc]⟩
            | c | dollar => cases hs
    | a3CheckV0 v0 =>
      rcases hi with ⟨u, x, v, u', v', hu, hv, hu', hv', hw⟩
      cases v0 with
      | none =>
        cases ht : t with
        | nil =>
          simp only [a3Step, ht, headSym_nil, Option.some.injEq, Prod.mk.injEq] at hs
          rcases hs with ⟨rfl, rfl⟩
          exact ⟨u, v, x, u', v', hu, hv, hu', hv', by simpa [ht] using hw⟩
        | cons _ _ => simp [a3Step, ht] at hs
      | some b =>
        cases ht : t with
        | nil => cases b <;> simp [a3Step, ht] at hs
        | cons sym rest =>
          cases b <;> cases sym <;>
            (simp only [a3Step, ht, headSym_cons] at hs; try contradiction)
          · simp only [Option.some.injEq, Prod.mk.injEq] at hs
            rcases hs with ⟨rfl, rfl⟩
            exact ⟨u, x, v, u', v' ++ [.a], hu, hv, hu',
              isABWord_append.2 ⟨hv', isABWord_cons.2 ⟨Or.inl rfl, isABWord_nil⟩⟩,
              by simp [wordLrcGen_eq_append_u, hw, ht, List.append_assoc]⟩
          · simp only [Option.some.injEq, Prod.mk.injEq] at hs
            rcases hs with ⟨rfl, rfl⟩
            exact ⟨u, x, v, u', v' ++ [.b], hu, hv, hu',
              isABWord_append.2 ⟨hv', isABWord_cons.2 ⟨Or.inr rfl, isABWord_nil⟩⟩,
              by simp [wordLrcGen_eq_append_u, hw, ht, List.append_assoc]⟩
    | a3EmptyOk =>
      cases ht : t with
      | nil =>
        simp only [a3Step, ht, headSym_nil, Option.some.injEq, Prod.mk.injEq] at hs
        rcases hs with ⟨rfl, rfl⟩; exact hi
      | cons _ _ => simp [a3Step, ht] at hs
    | a3V0Ok | a3Va | a3Vb =>
      rcases hi with ⟨u, x, v, u', v', hu, hv, hu', hv', hw⟩
      cases ht : t with
      | nil =>
        simp only [a3Step, ht, headSym_nil, Option.some.injEq, Prod.mk.injEq] at hs
        rcases hs with ⟨rfl, rfl⟩
        exact ⟨u, v, x, u', v', hu, hv, hu', hv', by simpa [ht] using hw⟩
      | cons sym rest =>
        simp only [a3Step, ht, headSym_cons] at hs
        cases sym with
        | a =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hs
          rcases hs with ⟨rfl, rfl⟩
          exact ⟨u, x, v, u', v' ++ [.a], hu, hv, hu',
            isABWord_append.2 ⟨hv', isABWord_cons.2 ⟨Or.inl rfl, isABWord_nil⟩⟩,
            by simp [wordLrcGen_eq_append_u, hw, ht, List.append_assoc]⟩
        | b =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hs
          rcases hs with ⟨rfl, rfl⟩
          exact ⟨u, x, v, u', v' ++ [.b], hu, hv, hu',
            isABWord_append.2 ⟨hv', isABWord_cons.2 ⟨Or.inr rfl, isABWord_nil⟩⟩,
            by simp [wordLrcGen_eq_append_u, hw, ht, List.append_assoc]⟩
        | c | hash | dollar => cases hs
    | a3Veoi =>
      cases ht : t with
      | nil =>
        simp only [a3Step, ht, headSym_nil, Option.some.injEq, Prod.mk.injEq] at hs
        rcases hs with ⟨rfl, rfl⟩; exact hi
      | cons _ _ => simp [a3Step, ht] at hs
    | _ => exact False.elim hi
  have hall : ∀ n st t, a3Run w n = some (st, t) → Inv3 st t := by
    intro n
    induction n with
    | zero =>
      intro st t h
      simp only [a3Run, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨[], isABWord_nil, rfl⟩
    | succ n ih =>
      intro st t h
      simp only [a3Run] at h
      cases hp : a3Run w n with
      | none => simp [hp] at h
      | some p =>
        simp only [hp, Option.bind_some] at h
        exact hstep p.1 p.2 st t (ih p.1 p.2 hp) h
  intro n st t hrun hst
  have hi := hall n st t hrun
  rcases hst with rfl | rfl <;> exact hi

/-- `a2Step` only produces `a2*` states, never `a3EmptyOk`, `a3Veoi`, or `a1Accept`. -/
private def IsA2State : LrcState → Prop
  | .a2U | .a2C | .a2V | .a2Dollar | .a2U2a | .a2U2b | .a2Hash2 | .a2Done => True
  | _ => False

/-- `a3Step` only produces `a3*` states, never `a1Accept`. -/
private def IsA3State : LrcState → Prop
  | .a3Scan _ _ _ | .a3CheckV0 _ | .a3EmptyOk | .a3V0Ok | .a3Va | .a3Vb | .a3Veoi => True
  | _ => False

private theorem a2Step_isA2State {st st' : LrcState} {t t' : List Sym5}
    (h : a2Step st t = some (st', t')) : IsA2State st' := by
  cases st with
  | a2U | a2C | a2V | a2Dollar | a2U2a | a2U2b | a2Hash2 | a2Done =>
    cases hhd : headSym t with
    | eoi =>
      dsimp only [a2Step] at h; rw [hhd] at h
      first | (cases h; done) | (cases h; trivial)
    | sym s =>
      cases s <;>
      · dsimp only [a2Step] at h; rw [hhd] at h
        first | (cases h; done) | (cases h; trivial)
  | _ => dsimp only [a2Step] at h; cases h

private theorem a3Step_isA3State {st st' : LrcState} {t t' : List Sym5}
    (h : a3Step st t = some (st', t')) : IsA3State st' := by
  cases st with
  | a3Scan ph v0 tick =>
    cases tick with
    | mk tv htv =>
      interval_cases tv <;> dsimp only [a3Step] at h
      · cases h; trivial
      · cases h; trivial
      · cases ph <;> cases hhd : headSym t with
        | eoi => rw [hhd] at h; cases h
        | sym s =>
          cases s <;> (rw [hhd] at h; first | (cases h; done) | (cases h; trivial))
  | a3CheckV0 v0 =>
    cases v0 with
    | none =>
      cases hhd : headSym t with
      | eoi => dsimp only [a3Step] at h; rw [hhd] at h; cases h; trivial
      | sym s => cases s <;> (dsimp only [a3Step] at h; rw [hhd] at h; cases h)
    | some b =>
      cases b <;> cases hhd : headSym t with
      | eoi => dsimp only [a3Step] at h; rw [hhd] at h; cases h
      | sym s =>
        cases s <;>
        · dsimp only [a3Step] at h; rw [hhd] at h
          first | (cases h; done) | (cases h; trivial)
  | a3EmptyOk | a3V0Ok | a3Va | a3Vb | a3Veoi =>
    cases hhd : headSym t with
    | eoi =>
      dsimp only [a3Step] at h; rw [hhd] at h
      first | (cases h; done) | (cases h; trivial)
    | sym s =>
      cases s <;>
      · dsimp only [a3Step] at h; rw [hhd] at h
        first | (cases h; done) | (cases h; trivial)
  | _ => dsimp only [a3Step] at h; cases h

private theorem a2Run_isA2State {w : List Sym5} :
    ∀ n st t, a2Run w n = some (st, t) → IsA2State st := by
  intro n
  induction n with
  | zero =>
    intro st t h; simp only [a2Run, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩; trivial
  | succ n _ =>
    intro st t h; simp only [a2Run] at h
    cases hp : a2Run w n with
    | none => simp [hp] at h
    | some p => simp only [hp, Option.bind_some] at h; exact a2Step_isA2State h

private theorem a3Run_isA3State {w : List Sym5} :
    ∀ n st t, a3Run w n = some (st, t) → IsA3State st := by
  intro n
  induction n with
  | zero =>
    intro st t h; simp only [a3Run, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩; trivial
  | succ n _ =>
    intro st t h; simp only [a3Run] at h
    cases hp : a3Run w n with
    | none => simp [hp] at h
    | some p => simp only [hp, Option.bind_some] at h; exact a3Step_isA3State h

private theorem dcpcfaLrc_step2_iff {s2 t2 s2' t2'} :
    ((PCFAState.state s2' ∈ dcpcfaLrc.δ ⟨1, by decide⟩ s2 .eps ∧ t2' = t2) ∨
     (PCFAState.state s2' ∈ dcpcfaLrc.δ ⟨1, by decide⟩ s2 (.sym (headSym t2)) ∧
      t2' = advanceTape t2 .right)) ↔
    a2Step s2 t2 = some (s2', t2') := by
  constructor
  · rintro (⟨he, _⟩ | ⟨hs, rfl⟩)
    · cases s2 <;> exact False.elim he
    · cases s2 with
      | a2U | a2C | a2V | a2Dollar | a2U2a | a2U2b | a2Hash2 | a2Done =>
        cases hhd : headSym t2 with
        | eoi =>
          rw [hhd] at hs; dsimp only [dcpcfaLrc] at hs
          first
          | exact False.elim hs
          | (rw [Set.mem_singleton_iff] at hs; cases PCFAState.state.inj hs;
             dsimp only [a2Step]; rw [hhd])
        | sym sym =>
          cases sym <;>
          · rw [hhd] at hs; dsimp only [dcpcfaLrc] at hs
            first
            | exact False.elim hs
            | (rw [Set.mem_singleton_iff] at hs; cases PCFAState.state.inj hs;
               dsimp only [a2Step]; rw [hhd])
      | _ => cases hhd : headSym t2 <;> (rw [hhd] at hs; exact False.elim hs)
  · intro h
    right
    cases s2 with
    | a2U | a2C | a2V | a2Dollar | a2U2a | a2U2b | a2Hash2 | a2Done =>
      cases hhd : headSym t2 with
      | eoi =>
        dsimp only [a2Step] at h; rw [hhd] at h
        first | (cases h; done) | (cases h; exact ⟨rfl, rfl⟩)
      | sym sym =>
        cases sym <;>
        · dsimp only [a2Step] at h; rw [hhd] at h
          first | (cases h; done) | (cases h; exact ⟨rfl, rfl⟩)
    | _ => dsimp only [a2Step] at h; cases h

private theorem dcpcfaLrc_step3_iff {s3 t3 s3' t3'} :
    ((PCFAState.state s3' ∈ dcpcfaLrc.δ ⟨2, by decide⟩ s3 .eps ∧ t3' = t3) ∨
     (PCFAState.state s3' ∈ dcpcfaLrc.δ ⟨2, by decide⟩ s3 (.sym (headSym t3)) ∧
      t3' = advanceTape t3 .right)) ↔
    a3Step s3 t3 = some (s3', t3') := by
  constructor
  · rintro (⟨he, rfl⟩ | ⟨hs, rfl⟩)
    · cases s3 with
      | a3Scan ph v0 tick =>
        cases tick with
        | mk tv htv =>
          interval_cases tv <;> cases ph <;> cases v0 <;>
            first
            | exact False.elim he
            | (have h1 := Set.mem_singleton_iff.mp he; cases PCFAState.state.inj h1; rfl)
      | a3CheckV0 v0 =>
        cases v0 with
        | none => exact False.elim he
        | some b => cases b <;> exact False.elim he
      | _ => exact False.elim he
    · cases s3 with
      | a3Scan ph v0 tick =>
        cases tick with
        | mk tv htv =>
          interval_cases tv
          · cases ph <;> cases v0 <;> exact False.elim hs
          · cases ph <;> cases v0 <;> exact False.elim hs
          · cases ph <;> cases v0 <;> cases hhd : headSym t3 with
            | eoi => rw [hhd] at hs; exact False.elim hs
            | sym sym =>
              cases sym <;>
              · rw [hhd] at hs
                first
                | exact False.elim hs
                | (have h1 := Set.mem_singleton_iff.mp hs; cases PCFAState.state.inj h1;
                   dsimp only [a3Step]; rw [hhd]; rfl)
      | a3CheckV0 v0 =>
        cases v0 with
        | none =>
          cases hhd : headSym t3 with
          | eoi =>
            rw [hhd] at hs; dsimp only [dcpcfaLrc] at hs
            rw [Set.mem_singleton_iff] at hs; cases PCFAState.state.inj hs
            dsimp only [a3Step]; rw [hhd]
          | sym sym => cases sym <;> (rw [hhd] at hs; exact False.elim hs)
        | some b =>
          cases b <;> cases hhd : headSym t3 with
          | eoi => rw [hhd] at hs; exact False.elim hs
          | sym sym =>
            cases sym <;>
            · rw [hhd] at hs; dsimp only [dcpcfaLrc] at hs
              first
              | exact False.elim hs
              | (rw [Set.mem_singleton_iff] at hs; cases PCFAState.state.inj hs;
                 dsimp only [a3Step]; rw [hhd])
      | a3EmptyOk | a3V0Ok | a3Va | a3Vb | a3Veoi =>
        cases hhd : headSym t3 with
        | eoi =>
          rw [hhd] at hs; dsimp only [dcpcfaLrc] at hs
          rw [Set.mem_singleton_iff] at hs; cases PCFAState.state.inj hs
          dsimp only [a3Step]; rw [hhd]
        | sym sym =>
          cases sym <;>
          · rw [hhd] at hs; dsimp only [dcpcfaLrc] at hs
            first
            | exact False.elim hs
            | (rw [Set.mem_singleton_iff] at hs; cases PCFAState.state.inj hs;
               dsimp only [a3Step]; rw [hhd])
      | _ => exact False.elim hs
  · intro h
    cases s3 with
    | a3Scan ph v0 tick =>
      cases tick with
      | mk tv htv =>
        interval_cases tv
        · dsimp only [a3Step] at h; cases h; left; exact ⟨rfl, rfl⟩
        · dsimp only [a3Step] at h; cases h; left; exact ⟨rfl, rfl⟩
        · right
          cases ph <;> cases hhd : headSym t3 with
          | eoi => dsimp only [a3Step] at h; rw [hhd] at h; cases h
          | sym sym =>
            cases sym <;>
            · dsimp only [a3Step] at h; rw [hhd] at h
              first | (cases h; done) | (cases h; exact ⟨rfl, rfl⟩)
    | a3CheckV0 v0 =>
      right
      cases v0 with
      | none =>
        cases hhd : headSym t3 with
        | eoi =>
          dsimp only [a3Step] at h; rw [hhd] at h
          cases h; exact ⟨rfl, rfl⟩
        | sym sym => cases sym <;> (dsimp only [a3Step] at h; rw [hhd] at h; cases h)
      | some b =>
        cases b <;> cases hhd : headSym t3 with
        | eoi => dsimp only [a3Step] at h; rw [hhd] at h; cases h
        | sym sym =>
          cases sym <;>
          · dsimp only [a3Step] at h; rw [hhd] at h
            first | (cases h; done) | (cases h; exact ⟨rfl, rfl⟩)
    | a3EmptyOk | a3V0Ok | a3Va | a3Vb | a3Veoi =>
      right
      cases hhd : headSym t3 with
      | eoi =>
        dsimp only [a3Step] at h; rw [hhd] at h
        first | (cases h; done) | (cases h; exact ⟨rfl, rfl⟩)
      | sym sym =>
        cases sym <;>
        · dsimp only [a3Step] at h; rw [hhd] at h
          first | (cases h; done) | (cases h; exact ⟨rfl, rfl⟩)
    | _ => dsimp only [a3Step] at h; cases h

/-- Every reachable configuration of `dcpcfaLrc` tracks independent runs of `A_2` and `A_3`,
and `A_1` can only reach `a1Accept` after `A_3` has reached `a3EmptyOk` or `a3Veoi`. -/
theorem dcpcfaLrc_sound_format {w : List Sym5} (hacc : dcpcfaLrc.Accepts false w) :
    ∃ u v x u' v', IsABWord u ∧ IsABWord v ∧ IsABWord u' ∧ IsABWord v' ∧
      w = wordLrcGen u v x u' v' := by
  rw [PCFA.accepts_iff] at hacc
  rcases hacc with ⟨cEnd, hreach, hEnd⟩
  rw [PCFA.isAcceptingConfig_iff] at hEnd
  let Formatted : Prop :=
    ∃ u v x u' v', IsABWord u ∧ IsABWord v ∧ IsABWord u' ∧ IsABWord v' ∧
      w = wordLrcGen u v x u' v'
  let Safe (c : PCFAConfig 3 Sym5 LrcState) : Prop :=
    (∃ n s2 s3,
      c.state ⟨1, by decide⟩ = .state s2 ∧ a2Run w n = some (s2, c.tape ⟨1, by decide⟩) ∧
      c.state ⟨2, by decide⟩ = .state s3 ∧ a3Run w n = some (s3, c.tape ⟨2, by decide⟩)) ∧
    ((c.state ⟨0, by decide⟩ = .state .a3EmptyOk ∨
      c.state ⟨0, by decide⟩ = .state .a3Veoi ∨
      c.state ⟨0, by decide⟩ = .state .a1Accept) → Formatted)
  have hcent0 : dcpcfaLrc.IsCentralizedAt ⟨0, by decide⟩ := by
    rw [PCFA.isCentralizedAt_iff]
    intro i hne s x st hmem
    rcases (PCFA.isCentralized_iff _).1 dcpcfaLrc_isCentralized with ⟨c0, hc0⟩
    rw [PCFA.isCentralizedAt_iff] at hc0
    have hc0_eq : c0 = ⟨0, by decide⟩ := by
      by_contra hc0ne
      have hq := hc0 ⟨0, by decide⟩ (Ne.symm hc0ne) .a1Init .eps qA2 (by simp [dcpcfaLrc])
      cases hq
    exact hc0 i (hc0_eq ▸ hne) s x st hmem
  have hpres : ∀ c₁ c₂, Relation.ReflTransGen (dcpcfaLrc.Step false) c₁ c₂ → Safe c₁ → Safe c₂ := by
    intro c₁ c₂ hr
    induction hr with
    | refl => exact id
    | @tail cm cn _ hstep ih =>
      intro h1
      rcases ih h1 with ⟨⟨n, s2, s3, hs2m, hrun2m, hs3m, hrun3m⟩, hfm⟩
      cases hstep with
      | ordinary _ hord =>
        have extractNonQ : ∀ (i : Fin 3) (hne : i ≠ ⟨0, by decide⟩) (si : LrcState),
            cm.state i = .state si →
            ∃ sin : LrcState, cn.state i = .state sin ∧
              ((PCFAState.state sin ∈ dcpcfaLrc.δ i si .eps ∧ cn.tape i = cm.tape i) ∨
               (PCFAState.state sin ∈ dcpcfaLrc.δ i si (.sym (headSym (cm.tape i))) ∧
                cn.tape i = advanceTape (cm.tape i) .right)) := by
          intro i hne si hsim
          rcases hord i with ⟨si', hsi', hmv⟩
          rw [hsim] at hsi'; cases PCFAState.state.inj hsi'
          have hq : (cn.state i).isQuery = false := by
            rcases hmv with ⟨hm, _⟩ | ⟨hm, _⟩
            · exact (PCFA.isCentralizedAt_iff _ _).1 hcent0 i hne si .eps _ hm
            · exact (PCFA.isCentralizedAt_iff _ _).1 hcent0 i hne si _ _ hm
          cases hst : cn.state i with
          | query _ _ => rw [hst] at hq; cases hq
          | state sin => exact ⟨sin, rfl, by simpa [hst] using hmv⟩
        rcases extractNonQ ⟨1, by decide⟩ (by decide) s2 hs2m with ⟨s2n, hs2n, hmv2⟩
        rcases extractNonQ ⟨2, by decide⟩ (by decide) s3 hs3m with ⟨s3n, hs3n, hmv3⟩
        have hstep2' := dcpcfaLrc_step2_iff.1 hmv2
        have hstep3' := dcpcfaLrc_step3_iff.1 hmv3
        refine ⟨⟨n + 1, s2n, s3n, hs2n,
          by rw [a2Run, hrun2m, Option.bind_some]; exact hstep2',
          hs3n, by rw [a3Run, hrun3m, Option.bind_some]; exact hstep3'⟩, ?_⟩
        intro hbad
        rcases hord ⟨0, by decide⟩ with ⟨s0, hs0, hmv0⟩
        rcases hmv0 with ⟨h0, _⟩ | ⟨h0, _⟩
        · cases s0 with
          | a3EmptyOk => exact hfm (Or.inl hs0)
          | a1Init | a2U | a2C | a2V | a2Dollar | a3Scan _ _ _ | a3CheckV0 _ | a3V0Ok =>
            dsimp only [dcpcfaLrc] at h0; rw [Set.mem_singleton_iff] at h0
            rcases hbad with h | h | h <;> (rw [h] at h0; cases h0)
          | _ => exact False.elim h0
        · cases s0 with
          | a3Veoi => exact hfm (Or.inr (Or.inl hs0))
          | a2U2a | a2U2b | a2Hash2 | a1SkipC | a3Va | a3Vb =>
            cases hhd : headSym (cm.tape ⟨0, by decide⟩) with
            | eoi => rw [hhd] at h0; exact False.elim h0
            | sym sym =>
              cases sym <;>
              · rw [hhd] at h0; dsimp only [dcpcfaLrc] at h0
                first
                | exact False.elim h0
                | (rw [Set.mem_singleton_iff] at h0;
                   rcases hbad with h | h | h <;> (rw [h] at h0; cases h0))
          | _ => cases hhd : headSym (cm.tape ⟨0,
            by decide⟩) <;> (rw [hhd] at h0; exact False.elim h0)
      | comm _ htape hst =>
        have h2eq : cn.state ⟨1, by decide⟩ = .state s2 := by
          have h2 := (hst ⟨1, by decide⟩).2 (fun h => Bool.noConfusion h.1)
          rw [hs2m] at h2; exact h2
        have h3eq : cn.state ⟨2, by decide⟩ = .state s3 := by
          have h3 := (hst ⟨2, by decide⟩).2 (fun h => Bool.noConfusion h.1)
          rw [hs3m] at h3; exact h3
        refine ⟨⟨n, s2, s3, h2eq, by rw [htape]; exact hrun2m,
          h3eq, by rw [htape]; exact hrun3m⟩, ?_⟩
        intro hbad
        have h0 := (hst ⟨0, by decide⟩).2 (fun h => Bool.noConfusion h.1)
        cases hm0 : cm.state ⟨0, by decide⟩ with
        | state s0 =>
          simp only [hm0] at h0
          rw [h0] at hbad
          exact hfm (by rw [hm0]; exact hbad)
        | query j hne =>
          simp only [hm0] at h0
          fin_cases j
          · exact False.elim (hne rfl)
          · simp only [hs2m] at h0
            have ha2 := a2Run_isA2State n s2 _ hrun2m
            rcases hbad with h | h | h <;>
              (rw [h] at h0; cases PCFAState.state.inj h0; exact False.elim ha2)
          · simp only [hs3m] at h0
            have ha3 := a3Run_isA3State n s3 _ hrun3m
            rcases hbad with h | h | h
            · rw [h] at h0; cases PCFAState.state.inj h0
              exact a3Run_formatted n .a3EmptyOk _ hrun3m (Or.inl rfl)
            · rw [h] at h0; cases PCFAState.state.inj h0
              exact a3Run_formatted n .a3Veoi _ hrun3m (Or.inr rfl)
            · rw [h] at h0; cases PCFAState.state.inj h0
              exact False.elim ha3
  have hInitSafe : Safe (dcpcfaLrc.initConfig w) := by
    refine ⟨⟨0, .a2U, .a3Scan .scanU none ⟨0, by decide⟩, rfl, rfl, rfl, rfl⟩, ?_⟩
    rintro (h | h | h) <;> simp [dcpcfaLrc] at h
  have hEndSafe := hpres _ _ hreach hInitSafe
  rcases hEnd.2 with ⟨i, s, hsi, hsacc, _, _⟩
  fin_cases i
  · simp only [dcpcfaLrc, Set.mem_singleton_iff] at hsacc
    subst hsacc
    exact hEndSafe.2 (Or.inr (Or.inr hsi))
  · exact False.elim hsacc
  · exact False.elim hsacc

/-- Innate configuration constructor for the 3-component automaton `dcpcfaLrc`. -/
@[expose]
def mkLrcCfg (s0 s1 s2 : LrcState) (t0 t1 t2 : List Sym5) : PCFAConfig 3 Sym5 LrcState where
  state := fun i => match i.val with | 0 => .state s0 | 1 => .state s1 | _ => .state s2
  tape := fun i => match i.val with | 0 => t0 | 1 => t1 | _ => t2

theorem dcpcfaLrc_macro_innate {s0 s0' s1 s1' s2 s2' : LrcState}
    {t0 t0' t1 t1' t2 t2' : List Sym5}
    (h0 : (PCFAState.state s0' ∈ dcpcfaLrc.δ ⟨0, by decide⟩ s0 .eps ∧ t0' = t0) ∨
      (PCFAState.state s0' ∈ dcpcfaLrc.δ ⟨0, by decide⟩ s0 (.sym (headSym t0)) ∧
        t0' = advanceTape t0 .right))
    (h1 : a2Step s1 t1 = some (s1', t1'))
    (h2 : a3Step s2 t2 = some (s2', t2')) :
    dcpcfaLrc.Step false (mkLrcCfg s0 s1 s2 t0 t1 t2) (mkLrcCfg s0' s1' s2' t0' t1' t2') := by
  apply PCFA.Step.ordinary (fun i => by fin_cases i <;> exact ⟨_, rfl⟩)
  intro i
  fin_cases i
  · exact ⟨s0, rfl, h0⟩
  · exact ⟨s1, rfl, dcpcfaLrc_step2_iff.2 h1⟩
  · exact ⟨s2, rfl, dcpcfaLrc_step3_iff.2 h2⟩

theorem dcpcfaLrc_macro_query2 {s0 s1 s1' s2 s2' : LrcState}
    {t0 t0' t1 t1' t2 t2' : List Sym5}
    (h0 : (qA2 ∈ dcpcfaLrc.δ ⟨0, by decide⟩ s0 .eps ∧ t0' = t0) ∨
      (qA2 ∈ dcpcfaLrc.δ ⟨0, by decide⟩ s0 (.sym (headSym t0)) ∧ t0' = advanceTape t0 .right))
    (h1 : a2Step s1 t1 = some (s1', t1'))
    (h2 : a3Step s2 t2 = some (s2', t2')) :
    Relation.ReflTransGen (dcpcfaLrc.Step false)
      (mkLrcCfg s0 s1 s2 t0 t1 t2) (mkLrcCfg s1' s1' s2' t0' t1' t2') := by
  let cMid : PCFAConfig 3 Sym5 LrcState :=
    { state := fun i => match i with
        | ⟨0, _⟩ => qA2 | ⟨1, _⟩ => .state s1' | ⟨2, _⟩ => .state s2'
      tape := fun i => match i.val with | 0 => t0' | 1 => t1' | _ => t2' }
  have hs1 : dcpcfaLrc.Step false (mkLrcCfg s0 s1 s2 t0 t1 t2) cMid := by
    apply PCFA.Step.ordinary (fun i => by fin_cases i <;> exact ⟨_, rfl⟩)
    intro i; fin_cases i
    · exact ⟨s0, rfl, h0⟩
    · exact ⟨s1, rfl, dcpcfaLrc_step2_iff.2 h1⟩
    · exact ⟨s2, rfl, dcpcfaLrc_step3_iff.2 h2⟩
  have hs2 : dcpcfaLrc.Step false cMid (mkLrcCfg s1' s1' s2' t0' t1' t2') := by
    refine PCFA.Step.comm ⟨⟨1, by decide⟩,
      (PCFAConfig.isAnsweredTarget_iff _ _).2 ⟨⟨s1', rfl⟩, ⟨0, by decide⟩, by decide, rfl⟩⟩ rfl ?_
    intro i; fin_cases i
    · exact ⟨fun h => Bool.noConfusion h.1, fun _ => rfl⟩
    · exact ⟨fun h => Bool.noConfusion h.1, fun _ => rfl⟩
    · exact ⟨fun h => Bool.noConfusion h.1, fun _ => rfl⟩
  exact .head hs1 (.head hs2 .refl)

theorem dcpcfaLrc_macro_query3 {s0 s1 s1' s2 s2' : LrcState}
    {t0 t0' t1 t1' t2 t2' : List Sym5}
    (h0 : (qA3 ∈ dcpcfaLrc.δ ⟨0, by decide⟩ s0 .eps ∧ t0' = t0) ∨
      (qA3 ∈ dcpcfaLrc.δ ⟨0, by decide⟩ s0 (.sym (headSym t0)) ∧ t0' = advanceTape t0 .right))
    (h1 : a2Step s1 t1 = some (s1', t1'))
    (h2 : a3Step s2 t2 = some (s2', t2')) :
    Relation.ReflTransGen (dcpcfaLrc.Step false)
      (mkLrcCfg s0 s1 s2 t0 t1 t2) (mkLrcCfg s2' s1' s2' t0' t1' t2') := by
  let cMid : PCFAConfig 3 Sym5 LrcState :=
    { state := fun i => match i with
        | ⟨0, _⟩ => qA3 | ⟨1, _⟩ => .state s1' | ⟨2, _⟩ => .state s2'
      tape := fun i => match i.val with | 0 => t0' | 1 => t1' | _ => t2' }
  have hs1 : dcpcfaLrc.Step false (mkLrcCfg s0 s1 s2 t0 t1 t2) cMid := by
    apply PCFA.Step.ordinary (fun i => by fin_cases i <;> exact ⟨_, rfl⟩)
    intro i; fin_cases i
    · exact ⟨s0, rfl, h0⟩
    · exact ⟨s1, rfl, dcpcfaLrc_step2_iff.2 h1⟩
    · exact ⟨s2, rfl, dcpcfaLrc_step3_iff.2 h2⟩
  have hs2 : dcpcfaLrc.Step false cMid (mkLrcCfg s2' s1' s2' t0' t1' t2') := by
    refine PCFA.Step.comm ⟨⟨2, by decide⟩,
      (PCFAConfig.isAnsweredTarget_iff _ _).2 ⟨⟨s2', rfl⟩, ⟨0, by decide⟩, by decide, rfl⟩⟩ rfl ?_
    intro i; fin_cases i
    · exact ⟨fun h => Bool.noConfusion h.1, fun _ => rfl⟩
    · exact ⟨fun h => Bool.noConfusion h.1, fun _ => rfl⟩
    · exact ⟨fun h => Bool.noConfusion h.1, fun _ => rfl⟩
  exact .head hs1 (.head hs2 .refl)

/-- First `{a, b}` symbol of a word encoded as `none` (empty), `some false` (`a`), or `some true`
(`b`), used by component `A_3` in `dcpcfaLrc`. -/
@[expose]
def firstAB : List Sym5 → Option Bool
  | [] => none
  | .a :: _ => some false
  | .b :: _ => some true
  | _ => none

@[simp] theorem firstAB_nil : firstAB [] = none := rfl
@[simp] theorem firstAB_cons_a (t : List Sym5) : firstAB (.a :: t) = some false := rfl
@[simp] theorem firstAB_cons_b (t : List Sym5) : firstAB (.b :: t) = some true := rfl

private def a2Iter : ℕ → LrcState × List Sym5 → Option (LrcState × List Sym5)
  | 0, p => some p
  | n + 1, p => (a2Step p.1 p.2).bind (a2Iter n)

private theorem a2Iter_add (m n : ℕ) (p : LrcState × List Sym5) :
    a2Iter (m + n) p = (a2Iter m p).bind (a2Iter n) := by
  induction m generalizing p with
  | zero => simp [a2Iter]
  | succ m ih =>
    rw [Nat.succ_add]
    simp only [a2Iter]
    cases a2Step p.1 p.2 with
    | none => rfl
    | some q => exact ih q

private theorem a2Run_eq_iter (w : List Sym5) (n : ℕ) :
    a2Run w n = a2Iter n (.a2U, w) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h1 : n + 1 = n + 1 := rfl
    rw [a2Run, ih, a2Iter_add n 1 (.a2U, w)]
    cases a2Iter n (.a2U, w) with
    | none => rfl
    | some p => simp [a2Iter]

private def a3Iter : ℕ → LrcState × List Sym5 → Option (LrcState × List Sym5)
  | 0, p => some p
  | n + 1, p => (a3Step p.1 p.2).bind (a3Iter n)

private theorem a3Iter_add (m n : ℕ) (p : LrcState × List Sym5) :
    a3Iter (m + n) p = (a3Iter m p).bind (a3Iter n) := by
  induction m generalizing p with
  | zero => simp [a3Iter]
  | succ m ih =>
    rw [Nat.succ_add]
    simp only [a3Iter]
    cases a3Step p.1 p.2 with
    | none => rfl
    | some q => exact ih q

private theorem a3Run_eq_iter (w : List Sym5) (n : ℕ) :
    a3Run w n = a3Iter n (.a3Scan .scanU none ⟨0, by decide⟩, w) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [a3Run, ih, a3Iter_add n 1]
    cases a3Iter n (.a3Scan .scanU none ⟨0, by decide⟩, w) with
    | none => rfl
    | some p => simp [a3Iter]

private theorem a2Iter_scanAB {st : LrcState} (hst : st = .a2U ∨ st = .a2V ∨ st = .a2Hash2)
    {u r : List Sym5} (hu : IsABWord u) :
    a2Iter u.length (st, u ++ r) = some (st, r) := by
  induction u with
  | nil => rfl
  | cons s t ih =>
    rcases isABWord_cons.1 hu with ⟨hs, ht⟩
    rcases hs with rfl | rfl
    · simp only [List.length_cons, List.cons_append]
      rw [a2Iter]
      have hst1 : a2Step st (.a :: (t ++ r)) = some (st, t ++ r) := by
        rcases hst with rfl | rfl | rfl <;> rfl
      rw [hst1, Option.bind_some]
      exact ih ht
    · simp only [List.length_cons, List.cons_append]
      rw [a2Iter]
      have hst1 : a2Step st (.b :: (t ++ r)) = some (st, t ++ r) := by
        rcases hst with rfl | rfl | rfl <;> rfl
      rw [hst1, Option.bind_some]
      exact ih ht

private theorem a2Iter_scanC (x : ℕ) (r : List Sym5) :
    a2Iter x (.a2C, List.replicate x .c ++ r) = some (.a2C, r) := by
  induction x with
  | zero => rfl
  | succ x ih =>
    simp only [a2Iter, List.replicate_succ, List.cons_append, a2Step, headSym_cons,
      advanceTape_cons_right, Option.bind_some]
    exact ih

private theorem a2Iter_done (n : ℕ) : a2Iter n (.a2Done, []) = some (.a2Done, []) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [a2Iter, a2Step, ih]

/-- On any formatted word `w = wordLrcGen u v x u' v'`, `a2Run w t` never halts (`isSome` for
all `t`), stays in `{a2U, a2C, a2V}` for `t < T_dol`, reaches `(.a2Dollar, u' ++ [.hash] ++ v')`
at `t = T_dol`, and steps cleanly through `u' # v'`. -/
theorem a2Run_wordLrcGen {u v u' v' : List Sym5} {x : ℕ}
    (hu : IsABWord u) (hv : IsABWord v) (hu' : IsABWord u') (hv' : IsABWord v') :
    let w := wordLrcGen u v x u' v'
    let tdol := u.length + 1 + x + v.length + 1
    (∀ t, (a2Run w t).isSome) ∧
    (∀ t, t < tdol → ∃ s t2, a2Run w t = some (s, t2) ∧ (s = .a2U ∨ s = .a2C ∨ s = .a2V)) ∧
    a2Run w tdol = some (.a2Dollar, u' ++ [.hash] ++ v') := by
  intro w tdol
  have hw : w = u ++ (.hash :: (List.replicate x .c ++ (v ++ (.dollar :: (u' ++ (.hash :: v'))))))
    :=
    wordLrcGen_eq_append_u u v x u' v'
  have htoC : a2Iter (u.length + 1) (.a2U, w) =
      some (.a2C, List.replicate x .c ++ (v ++ (.dollar :: (u' ++ (.hash :: v'))))) := by
    rw [hw, a2Iter_add, a2Iter_scanAB (Or.inl rfl) hu]
    simp [a2Iter, a2Step]
  have htoV : a2Iter (u.length + 1 + x) (.a2U, w) =
      some (.a2C, v ++ (.dollar :: (u' ++ (.hash :: v')))) := by
    rw [a2Iter_add, htoC, Option.bind_some, a2Iter_scanC]
  have htoDol : a2Iter tdol (.a2U, w) = some (.a2Dollar, u' ++ [.hash] ++ v') := by
    dsimp only [tdol]
    rw [show u.length + 1 + x + v.length + 1 = (u.length + 1 + x) + (v.length + 1) by omega,
      a2Iter_add, htoV, Option.bind_some]
    cases hvc : v with
    | nil => simp [a2Iter, a2Step, List.append_assoc]
    | cons sv tv =>
      rcases isABWord_cons.1 (hvc ▸ hv) with ⟨hsv, htv⟩
      rw [show (sv :: tv).length + 1 = 1 + (tv.length + 1) by simp; omega, a2Iter_add]
      have hfirst : a2Iter 1 (.a2C, (sv :: tv) ++ .dollar :: (u' ++ (.hash :: v'))) =
          some (.a2V, tv ++ .dollar :: (u' ++ (.hash :: v'))) := by
        rcases hsv with rfl | rfl <;> rfl
      rw [hfirst, Option.bind_some, a2Iter_add, a2Iter_scanAB (Or.inr (Or.inl rfl)) htv]
      simp [a2Iter, a2Step, List.append_assoc]
  have hrun_dol : a2Run w tdol = some (.a2Dollar, u' ++ [.hash] ++ v') := by
    rw [a2Run_eq_iter, htoDol]
  -- Helper: from `a2Dollar`, `u' # v'` never halts
  have hfromDol : ∀ (st : LrcState) (r : List Sym5),
      (st = .a2Dollar ∨ st = .a2U2a ∨ st = .a2U2b) → IsABWord r →
      ∀ n, (a2Iter n (st, r ++ [.hash] ++ v')).isSome := by
    have hfromHash2 : ∀ (r' : List Sym5), IsABWord r' → ∀ n, (a2Iter n (.a2Hash2, r')).isSome := by
      intro r' hr' n
      induction n generalizing r' with
      | zero => simp [a2Iter]
      | succ n ih =>
        cases r' with
        | nil =>
          simp only [a2Iter, a2Step, headSym_nil, advanceTape_nil, Option.bind_some, a2Iter_done,
            Option.isSome_some]
        | cons s t =>
          rcases isABWord_cons.1 hr' with ⟨rfl | rfl, ht⟩ <;>
            simp [a2Iter, a2Step, ih t ht]
    intro st r hst hr n
    induction n generalizing st r with
    | zero => simp [a2Iter]
    | succ n ih =>
      cases r with
      | nil =>
        have hstep : a2Step st ([.hash] ++ v') = some (.a2Hash2, v') := by
          rcases hst with rfl | rfl | rfl <;> simp [a2Step]
        simp only [List.nil_append, a2Iter, hstep, Option.bind_some]
        exact hfromHash2 v' hv' n
      | cons s t =>
        rcases isABWord_cons.1 hr with ⟨rfl | rfl, ht⟩
        · have hstep : a2Step st ((.a :: t) ++ [.hash] ++ v') =
          some (.a2U2a, t ++ [.hash] ++ v') := by
            rcases hst with rfl | rfl | rfl <;> simp [a2Step]
          simp only [a2Iter, hstep, Option.bind_some]
          exact ih .a2U2a t (Or.inr (Or.inl rfl)) ht
        · have hstep : a2Step st ((.b :: t) ++ [.hash] ++ v') =
          some (.a2U2b, t ++ [.hash] ++ v') := by
            rcases hst with rfl | rfl | rfl <;> simp [a2Step]
          simp only [a2Iter, hstep, Option.bind_some]
          exact ih .a2U2b t (Or.inr (Or.inr rfl)) ht
  -- Prefix states before `tdol`
  have hpre : ∀ t, t < tdol →
      ∃ s t2, a2Run w t = some (s, t2) ∧ (s = .a2U ∨ s = .a2C ∨ s = .a2V) := by
    intro t ht
    have hsplit : a2Iter tdol (.a2U, w) = (a2Iter t (.a2U, w)).bind (a2Iter (tdol - t)) := by
      rw [← a2Iter_add, Nat.add_sub_of_le (Nat.le_of_lt ht)]
    rw [htoDol] at hsplit
    cases hp : a2Iter t (.a2U, w) with
    | none => simp [hp] at hsplit
    | some p =>
      refine ⟨p.1, p.2, by rw [a2Run_eq_iter, hp], ?_⟩
      -- Show `p.1 ∈ {a2U, a2C, a2V}` because `p.1` cannot reach `a2Dollar` before `tdol`!
      -- Even simpler: direct case split on `t ≤ u.length`, `t ≤ u.length + 1 + x`, else!
      rw [hp] at hsplit
      by_cases h1 : t ≤ u.length
      · have hval : ∃ t2, a2Iter t (.a2U,
            u ++ (.hash :: (List.replicate x .c ++ (v ++ (.dollar :: (u' ++ (.hash :: v'))))))) =
            some (.a2U, t2) := by
          have htake : u = u.take t ++ u.drop t := (List.take_append_drop t u).symm
          have hlen : (u.take t).length = t := List.length_take_of_le h1
          have hut : IsABWord (u.take t) :=
            (isABWord_iff _).2 fun s hs => (isABWord_iff _).1 hu s (List.mem_of_mem_take hs)
          refine ⟨u.drop t ++ (.hash :: (List.replicate x .c ++
            (v ++ (.dollar :: (u' ++ (.hash :: v')))))), ?_⟩
          have hsc := a2Iter_scanAB (st := .a2U) (r := u.drop t ++ (.hash ::
            (List.replicate x .c ++ (v ++ (.dollar :: (u' ++ (.hash :: v'))))))) (Or.inl rfl) hut
          rw [hlen, ← List.append_assoc, ← htake] at hsc
          exact hsc
        rw [← hw, hp] at hval
        rcases hval with ⟨_, heq⟩
        exact Or.inl (congrArg Prod.fst (Option.some.inj heq))
      · by_cases h2 : t ≤ u.length + 1 + x
        · have hle : u.length + 1 ≤ t := by omega
          let k := t - (u.length + 1)
          have hk : k ≤ x := by omega
          have hrep : List.replicate x Sym5.c =
              List.replicate k Sym5.c ++ List.replicate (x - k) Sym5.c := by
            rw [← List.replicate_add, Nat.add_sub_of_le hk]
          have hval : a2Iter t (.a2U, w) =
              some (.a2C, List.replicate (x -
                k) .c ++ (v ++ (.dollar :: (u' ++ (.hash :: v'))))) := by
            rw [show t = u.length + 1 + k by omega, a2Iter_add, htoC, Option.bind_some,
              hrep, List.append_assoc, a2Iter_scanC]
          rw [hp] at hval
          exact Or.inr (Or.inl (congrArg Prod.fst (Option.some.inj hval)))
        · have hle : u.length + 1 + x < t := by omega
          let k := t - (u.length + 1 + x)
          have hk1 : 1 ≤ k := by omega
          have hkv : k ≤ v.length := by omega
          cases hvc : v with
          | nil => simp [hvc] at hkv; omega
          | cons sv tv =>
            have hstep1 : a2Iter (u.length + 1 + x + 1) (.a2U, w) =
                some (.a2V, tv ++ (.dollar :: (u' ++ (.hash :: v')))) := by
              rw [a2Iter_add, htoV, Option.bind_some, hvc]
              rcases isABWord_cons.1 (hvc ▸ hv) with ⟨rfl | rfl, _⟩ <;> simp [a2Iter, a2Step]
            let j := k - 1
            have hj : j ≤ tv.length := by simp [hvc] at hkv; omega
            have htv : IsABWord tv := (isABWord_cons.1 (hvc ▸ hv)).2
            have hval : a2Iter t (.a2U, w) =
                some (.a2V, tv.drop j ++ (.dollar :: (u' ++ (.hash :: v')))) := by
              rw [show t = (u.length + 1 + x + 1) + j by omega, a2Iter_add, hstep1,
                Option.bind_some]
              have htake : tv = tv.take j ++ tv.drop j := (List.take_append_drop j tv).symm
              have hlen : (tv.take j).length = j := List.length_take_of_le hj
              have hjt : IsABWord (tv.take j) :=
                (isABWord_iff _).2 fun s hs => (isABWord_iff _).1 htv s (List.mem_of_mem_take hs)
              have hsc := a2Iter_scanAB (st := .a2V)
                (r := tv.drop j ++ (.dollar :: (u' ++ (.hash :: v')))) (Or.inr (Or.inl rfl)) hjt
              rw [hlen, ← List.append_assoc, ← htake] at hsc
              exact hsc
            rw [hp] at hval
            exact Or.inr (Or.inr (congrArg Prod.fst (Option.some.inj hval)))
  refine ⟨fun t => ?_, hpre, hrun_dol⟩
  by_cases ht : t < tdol
  · rcases hpre t ht with ⟨_, _, hr, _⟩; simp [hr]
  · rw [a2Run_eq_iter, show t = tdol + (t - tdol) by omega, a2Iter_add, htoDol, Option.bind_some]
    exact hfromDol .a2Dollar u' (Or.inl rfl) hu' (t - tdol)

private theorem a3Iter_scanAB_slow {ph : LrcA3Phase} (hph : ph = .scanU ∨ ph = .scanV ∨
    ph = .scanU2)
    (v0 : Option Bool) {u r : List Sym5} (hu : IsABWord u) :
    a3Iter (3 * u.length) (.a3Scan ph v0 ⟨0, by decide⟩, u ++ r) =
      some (.a3Scan ph v0 ⟨0, by decide⟩, r) := by
  induction u with
  | nil => rfl
  | cons s t ih =>
    rcases isABWord_cons.1 hu with ⟨hs, ht⟩
    rcases hs with rfl | rfl
    · rw [List.length_cons, Nat.mul_succ, add_comm (3 * t.length) 3, a3Iter_add]
      have h3 : a3Iter 3 (.a3Scan ph v0 ⟨0, by decide⟩, (.a :: t) ++ r) =
          some (.a3Scan ph v0 ⟨0, by decide⟩, t ++ r) := by
        rcases hph with rfl | rfl | rfl <;> rfl
      rw [h3, Option.bind_some]
      exact ih ht
    · rw [List.length_cons, Nat.mul_succ, add_comm (3 * t.length) 3, a3Iter_add]
      have h3 : a3Iter 3 (.a3Scan ph v0 ⟨0, by decide⟩, (.b :: t) ++ r) =
          some (.a3Scan ph v0 ⟨0, by decide⟩, t ++ r) := by
        rcases hph with rfl | rfl | rfl <;> rfl
      rw [h3, Option.bind_some]
      exact ih ht

private theorem a3Iter_scanC_slow (v0 : Option Bool) (x : ℕ) (r : List Sym5) :
    a3Iter (3 * x) (.a3Scan .scanC v0 ⟨0, by decide⟩, List.replicate x .c ++ r) =
      some (.a3Scan .scanC v0 ⟨0, by decide⟩, r) := by
  induction x with
  | zero => rfl
  | succ x ih =>
    rw [Nat.mul_succ, add_comm (3 * x) 3, a3Iter_add]
    simp only [a3Iter, List.replicate_succ, List.cons_append, a3Step, headSym_cons,
      advanceTape_cons_right, Option.bind_some]
    exact ih

/-- On any formatted word `w = wordLrcGen u v x u' v'`, `a3Run w t` stays in `.a3Scan _ _ _` for
all `t < T_A3 = 3 * (|u| + 1 + x + |v| + 1 + |u'| + 1)` and reaches `(.a3CheckV0 (firstAB v), v')`
at `t = T_A3`. -/
theorem a3Run_wordLrcGen {u v u' v' : List Sym5} {x : ℕ}
    (hu : IsABWord u) (hv : IsABWord v) (hu' : IsABWord u') :
    let w := wordLrcGen u v x u' v'
    let t3 := 3 * (u.length + 1 + x + v.length + 1 + u'.length + 1)
    a3Run w t3 = some (.a3CheckV0 (firstAB v), v') ∧
    ∀ t, t < t3 → ∃ ph v0 tick rem, a3Run w t = some (.a3Scan ph v0 tick, rem) := by
  intro w t3
  have hw : w = u ++ (.hash :: (List.replicate x .c ++ (v ++ (.dollar :: (u' ++ (.hash :: v'))))))
    :=
    wordLrcGen_eq_append_u u v x u' v'
  have h1 : a3Iter (3 * u.length + 3) (.a3Scan .scanU none ⟨0, by decide⟩, w) =
      some (.a3Scan .scanC none ⟨0, by decide⟩,
        List.replicate x .c ++ (v ++ (.dollar :: (u' ++ (.hash :: v'))))) := by
    rw [hw, a3Iter_add, a3Iter_scanAB_slow (Or.inl rfl) none hu, Option.bind_some]
    rfl
  have h2 : a3Iter (3 * u.length + 3 + 3 * x) (.a3Scan .scanU none ⟨0, by decide⟩, w) =
      some (.a3Scan .scanC none ⟨0, by decide⟩, v ++ (.dollar :: (u' ++ (.hash :: v')))) := by
    rw [a3Iter_add, h1, Option.bind_some, a3Iter_scanC_slow]
  have h3 : a3Iter (3 * (u.length + 1 + x + v.length + 1)) (.a3Scan .scanU none ⟨0, by decide⟩, w) =
      some (.a3Scan .scanU2 (firstAB v) ⟨0, by decide⟩, u' ++ (.hash :: v')) := by
    rw [show 3 * (u.length + 1 + x + v.length + 1) =
      (3 * u.length + 3 + 3 * x) + (3 * v.length + 3) by omega, a3Iter_add, h2, Option.bind_some]
    cases hvc : v with
    | nil => rfl
    | cons sv tv =>
      rcases isABWord_cons.1 (hvc ▸ hv) with ⟨hsv, htv⟩
      rw [List.length_cons, show 3 * (tv.length + 1) + 3 = 3 + (3 * tv.length + 3) by omega,
        a3Iter_add]
      have hfirst : a3Iter 3 (.a3Scan .scanC none ⟨0, by decide⟩,
          (sv :: tv) ++ .dollar :: (u' ++ (.hash :: v'))) =
          some (.a3Scan .scanV (firstAB (sv :: tv)) ⟨0, by decide⟩,
            tv ++ .dollar :: (u' ++ (.hash :: v'))) := by
        rcases hsv with rfl | rfl <;> rfl
      rw [hfirst, Option.bind_some, a3Iter_add, a3Iter_scanAB_slow (Or.inr (Or.inl rfl)) _ htv,
        Option.bind_some]
      rfl
  have h4 : a3Iter t3 (.a3Scan .scanU none ⟨0, by decide⟩, w) =
      some (.a3CheckV0 (firstAB v), v') := by
    dsimp only [t3]
    rw [show 3 * (u.length + 1 + x + v.length + 1 + u'.length + 1) =
      3 * (u.length + 1 + x + v.length + 1) + (3 * u'.length + 3) by omega,
      a3Iter_add, h3, Option.bind_some, a3Iter_add,
      a3Iter_scanAB_slow (Or.inr (Or.inr rfl)) _ hu', Option.bind_some]
    rfl
  have hrun_t3 : a3Run w t3 = some (.a3CheckV0 (firstAB v), v') := by
    rw [a3Run_eq_iter, h4]
  have hno_return : ∀ n st rem st' rem',
      (∀ ph v0 tick, st ≠ .a3Scan ph v0 tick) →
      a3Iter n (st, rem) = some (st', rem') →
      (n > 0 → ∀ v0, st' ≠ .a3CheckV0 v0) := by
    have hstep_leave : ∀ s t s' t',
        (∀ ph v0 tick, s ≠ .a3Scan ph v0 tick) →
        a3Step s t = some (s', t') →
        (∀ ph v0 tick, s' ≠ .a3Scan ph v0 tick) ∧ (∀ v0, s' ≠ .a3CheckV0 v0) := by
      intro s t s' t' hne hs
      cases s with
      | a3Scan ph v0 tick => exact False.elim (hne ph v0 tick rfl)
      | a3CheckV0 v0 =>
        cases v0 with
        | none =>
          cases hhd : headSym t with
          | eoi =>
            dsimp only [a3Step] at hs; rw [hhd] at hs; cases hs
            exact ⟨(fun _ _ _ h => by cases h), (fun _ h => by cases h)⟩
          | sym sym => cases sym <;> (dsimp only [a3Step] at hs; rw [hhd] at hs; cases hs)
        | some b =>
          cases b <;> cases hhd : headSym t with
          | eoi => dsimp only [a3Step] at hs; rw [hhd] at hs; cases hs
          | sym sym =>
            cases sym <;>
            · dsimp only [a3Step] at hs; rw [hhd] at hs
              first
              | (cases hs; done)
              | (cases hs; exact ⟨(fun _ _ _ h => by cases h), (fun _ h => by cases h)⟩)
      | a3EmptyOk | a3V0Ok | a3Va | a3Vb | a3Veoi =>
        cases hhd : headSym t with
        | eoi =>
          dsimp only [a3Step] at hs; rw [hhd] at hs
          first
          | (cases hs; done)
          | (cases hs; exact ⟨(fun _ _ _ h => by cases h), (fun _ h => by cases h)⟩)
        | sym sym =>
          cases sym <;>
          · dsimp only [a3Step] at hs; rw [hhd] at hs
            first
            | (cases hs; done)
            | (cases hs; exact ⟨(fun _ _ _ h => by cases h), (fun _ h => by cases h)⟩)
      | _ => dsimp only [a3Step] at hs; cases hs
    intro n
    induction n with
    | zero => intro _ _ _ _ _ _ hpos; omega
    | succ n ih =>
      intro st rem st' rem' hne hiter _
      simp only [a3Iter] at hiter
      cases hs : a3Step st rem with
      | none => simp [hs] at hiter
      | some q =>
        simp only [hs, Option.bind_some] at hiter
        rcases hstep_leave st rem q.1 q.2 hne hs with ⟨hne', hnc'⟩
        cases n with
        | zero =>
          simp only [a3Iter, Option.some.injEq] at hiter
          rcases hiter with ⟨rfl, _⟩
          exact hnc'
        | succ n' => exact ih q.1 q.2 st' rem' hne' hiter (Nat.succ_pos _)
  refine ⟨hrun_t3, fun t ht => ?_⟩
  have hsplit : a3Iter t3 (.a3Scan .scanU none ⟨0, by decide⟩, w) =
      (a3Iter t (.a3Scan .scanU none ⟨0, by decide⟩, w)).bind (a3Iter (t3 - t)) := by
    rw [← a3Iter_add, Nat.add_sub_of_le (Nat.le_of_lt ht)]
  rw [h4] at hsplit
  cases hp : a3Iter t (.a3Scan .scanU none ⟨0, by decide⟩, w) with
  | none => rw [hp] at hsplit; cases hsplit
  | some p =>
    rw [hp, Option.bind_some] at hsplit
    cases hst : p.1 with
    | a3Scan ph v0 tick =>
      exact ⟨ph, v0, tick, p.2, by rw [a3Run_eq_iter, hp, ← hst]⟩
    | _ =>
      have hcontra := hno_return (t3 - t) p.1 p.2 (.a3CheckV0 (firstAB v)) v'
        (fun _ _ _ heq => by rw [hst] at heq; cases heq) hsplit.symm (by omega) (firstAB v)
      exact False.elim (hcontra rfl)


end Prop1DCPCFA

end Papers.arxiv_2606_26684
