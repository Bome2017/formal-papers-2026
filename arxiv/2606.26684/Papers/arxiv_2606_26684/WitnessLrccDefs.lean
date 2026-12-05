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

/-!
# Theorem 7 Positive Automaton & Transition Infrastructure (`drpcfaLrcc`)

Defines the classical deterministic returning `DRPCFA(3)` automaton `drpcfaLrcc` recognizing
`L_rcc`, together with determinism, syntactic-format soundness, macro-step helpers, and halting
lemmas used in `WitnessLrcc.lean`.

## Main definitions

* `LrccState`: 22-state finite state space for the returning `DRPCFA(3)`.
* `drpcfaLrcc`: explicit classical deterministic returning `DRPCFA(3)` recognizing `L_rcc`.

## Main results

* `drpcfaLrcc_isDeterministic`: `drpcfaLrcc` is deterministic.
* `drpcfaLrcc_sound_format`: every accepted word has the shape `wordLrccGen u v x v' y u'`.
-/

public section

namespace Papers.arxiv_2606_26684

section Theorem7Defs

/-- Finite state space for the classical deterministic returning `DRPCFA(3)` recognizing `L_rcc`
(Theorem 7 positive part, `main.tex:547-554`). -/
inductive LrccState : Type
  | s0Init
  | s0Sym (σ : TapeSymbol Sym5)
  | s1Init
  | s1P1U
  | s1P1C
  | s1P1V
  | s1P1V2
  | s1P1C2
  | s1Hash2
  | s1UDone
  | s1GoP2
  | s1Idle
  | s2Init
  | s2C
  | s2V
  | s2Wait
  | s2Accept
  deriving DecidableEq

instance instFiniteLrccState : Finite LrccState := by
  refine Finite.of_equiv (Fin 16 ⊕ TapeSymbol Sym5) ?_
  exact
    { toFun := fun x => match x with
        | .inl i => match i.val with
          | 0 => .s0Init | 1 => .s1Init | 2 => .s1P1U | 3 => .s1P1C
          | 4 => .s1P1V | 5 => .s1P1V2 | 6 => .s1P1C2 | 7 => .s1Hash2
          | 8 => .s1UDone | 9 => .s1GoP2 | 10 => .s1Idle | 11 => .s2Init
          | 12 => .s2C | 13 => .s2V | 14 => .s2Wait | _ => .s2Accept
        | .inr σ => .s0Sym σ
      invFun := fun s => match s with
        | .s0Init => .inl ⟨0, by decide⟩ | .s1Init => .inl ⟨1, by decide⟩
        | .s1P1U => .inl ⟨2, by decide⟩ | .s1P1C => .inl ⟨3, by decide⟩
        | .s1P1V => .inl ⟨4, by decide⟩ | .s1P1V2 => .inl ⟨5, by decide⟩
        | .s1P1C2 => .inl ⟨6, by decide⟩ | .s1Hash2 => .inl ⟨7, by decide⟩
        | .s1UDone => .inl ⟨8, by decide⟩ | .s1GoP2 => .inl ⟨9, by decide⟩
        | .s1Idle => .inl ⟨10, by decide⟩ | .s2Init => .inl ⟨11, by decide⟩
        | .s2C => .inl ⟨12, by decide⟩ | .s2V => .inl ⟨13, by decide⟩
        | .s2Wait => .inl ⟨14, by decide⟩ | .s2Accept => .inl ⟨15, by decide⟩
        | .s0Sym σ => .inr σ
      left_inv := fun x => by
        rcases x with i | _
        · fin_cases i <;> rfl
        · rfl
      right_inv := fun s => by cases s <;> rfl }

/-- Canonical component indices for the 3-component automaton `drpcfaLrcc`. -/
abbrev lrccIdx0 : Fin 3 := ⟨0, by decide⟩
/-- Component index `1` of `drpcfaLrcc`. -/
abbrev lrccIdx1 : Fin 3 := ⟨1, by decide⟩
/-- Component index `2` of `drpcfaLrcc`. -/
abbrev lrccIdx2 : Fin 3 := ⟨2, by decide⟩

/-- Query state of `A_1` querying `A_0`. -/
@[expose] def lrccQ10 : PCFAState 3 LrccState lrccIdx1 := .query lrccIdx0 (by decide)
/-- Query state of `A_1` querying `A_2`. -/
@[expose] def lrccQ12 : PCFAState 3 LrccState lrccIdx1 := .query lrccIdx2 (by decide)
/-- Query state of `A_2` querying `A_0`. -/
@[expose] def lrccQ20 : PCFAState 3 LrccState lrccIdx2 := .query lrccIdx0 (by decide)
/-- Query state of `A_2` querying `A_1`. -/
@[expose] def lrccQ21 : PCFAState 3 LrccState lrccIdx2 := .query lrccIdx1 (by decide)

/-- Classical deterministic returning `DRPCFA(3)` recognizing `L_rcc`
(Theorem 7 positive part, `main.tex:547-554`). -/
@[expose]
def drpcfaLrcc : PCFA 3 Sym5 LrccState where
  δ := fun i st x =>
    match i with
    | ⟨0, _⟩ =>
      match st, x with
      | .s0Init, .sym σ => {.state (.s0Sym σ)}
      | .s0Sym σ, .eps => {.state (.s0Sym σ)}
      | _, _ => ∅
    | ⟨1, _⟩ =>
      match st, x with
      | .s1Init, .eps => {.state .s1P1U}
      | .s1P1U, .sym (.sym .a) | .s1P1U, .sym (.sym .b) => {.state .s1P1U}
      | .s1P1U, .sym (.sym .hash) => {.state .s1P1C}
      | .s1P1U, .sym .eoi => {.state .s1Idle}
      | .s1P1C, .sym (.sym .c) => {.state .s1P1C}
      | .s1P1C, .sym (.sym .a) | .s1P1C, .sym (.sym .b) => {.state .s1P1V}
      | .s1P1C, .sym (.sym .dollar) => {.state .s1P1V2}
      | .s1P1V, .sym (.sym .a) | .s1P1V, .sym (.sym .b) => {.state .s1P1V}
      | .s1P1V, .sym (.sym .dollar) => {.state .s1P1V2}
      | .s1P1V2, .sym (.sym .a) | .s1P1V2, .sym (.sym .b) => {.state .s1P1V2}
      | .s1P1V2, .sym (.sym .c) => {.state .s1P1C2}
      | .s1P1V2, .sym (.sym .hash) => {.state .s1Hash2}
      | .s1P1C2, .sym (.sym .c) => {.state .s1P1C2}
      | .s1P1C2, .sym (.sym .hash) => {.state .s1Hash2}
      | .s1Hash2, .eps => {lrccQ10}
      | .s0Sym (.sym .a), .sym (.sym .a) => {lrccQ10}
      | .s0Sym (.sym .b), .sym (.sym .b) => {lrccQ10}
      | .s0Sym (.sym .hash), .sym .eoi => {.state .s1UDone}
      | .s1UDone, .eps => {lrccQ12}
      | .s2Wait, .eps => {.state .s1GoP2}
      | .s1Idle, .sym .eoi => {.state .s1Idle}
      | _, _ => ∅
    | ⟨2, _⟩ =>
      match st, x with
      | .s2Init, .eps => {lrccQ21}
      | .s1P1U, .sym (.sym .a) | .s1P1U, .sym (.sym .b) => {.state .s1P1U}
      | .s1P1U, .sym (.sym .hash) => {.state .s2C}
      | .s2C, .sym (.sym .c) => {.state .s2C}
      | .s2C, .sym (.sym .a) | .s2C, .sym (.sym .b) => {.state .s2V}
      | .s2C, .sym (.sym .dollar) => {.state .s2Wait}
      | .s2V, .sym (.sym .a) | .s2V, .sym (.sym .b) => {.state .s2V}
      | .s2V, .sym (.sym .dollar) => {.state .s2Wait}
      | .s2Wait, .eps => {.state .s2Wait}
      | .s1GoP2, .eps => {lrccQ20}
      | .s0Sym (.sym .c), .eps => {lrccQ20}
      | .s0Sym (.sym .a), .sym (.sym .a) => {lrccQ20}
      | .s0Sym (.sym .b), .sym (.sym .b) => {lrccQ20}
      | .s0Sym (.sym .dollar), .sym (.sym .c) | .s0Sym (.sym .dollar), .sym (.sym .hash) =>
        {.state .s2Accept}
      | _, _ => ∅
  init := fun i => match i.val with
    | 0 => .s0Init
    | 1 => .s1Init
    | _ => .s2Init
  accept := fun i => match i.val with
    | 2 => {.s2Accept}
    | _ => ∅

theorem drpcfaLrcc_isDeterministic : drpcfaLrcc.IsDeterministic := by
  rw [PCFA.isDeterministic_iff]
  intro i st
  fin_cases i <;> dsimp only [drpcfaLrcc]
  · cases st with
    | s0Init =>
      exact ⟨Set.subsingleton_empty, fun _ => Set.subsingleton_singleton,
        fun _ ⟨_, h⟩ => False.elim h⟩
    | s0Sym _ =>
      exact ⟨Set.subsingleton_singleton, fun _ => Set.subsingleton_empty, fun _ _ => rfl⟩
    | _ =>
      exact ⟨Set.subsingleton_empty, fun _ => Set.subsingleton_empty,
        fun _ ⟨_, h⟩ => False.elim h⟩
  · cases st with
    | s1Init | s1Hash2 | s1UDone | s2Wait =>
      exact ⟨Set.subsingleton_singleton, fun _ => Set.subsingleton_empty, fun _ _ => rfl⟩
    | s0Sym σ =>
      cases σ with
      | eoi =>
        exact ⟨Set.subsingleton_empty, fun _ => Set.subsingleton_empty,
          fun _ ⟨_, h⟩ => False.elim h⟩
      | sym s =>
        cases s <;>
        · refine ⟨Set.subsingleton_empty, fun a => ?_, fun _ ⟨_, h⟩ => False.elim h⟩
          cases a with
          | eoi => first | exact Set.subsingleton_singleton | exact Set.subsingleton_empty
          | sym s' =>
            cases s' <;> first | exact Set.subsingleton_singleton | exact Set.subsingleton_empty
    | s1P1U | s1P1C | s1P1V | s1P1V2 | s1P1C2 | s1Idle =>
      refine ⟨Set.subsingleton_empty, fun a => ?_, fun _ ⟨_, h⟩ => False.elim h⟩
      cases a with
      | eoi => first | exact Set.subsingleton_singleton | exact Set.subsingleton_empty
      | sym s =>
        cases s <;> first | exact Set.subsingleton_singleton | exact Set.subsingleton_empty
    | _ =>
      exact ⟨Set.subsingleton_empty, fun _ => Set.subsingleton_empty,
        fun _ ⟨_, h⟩ => False.elim h⟩
  · cases st with
    | s2Init | s2Wait | s1GoP2 =>
      exact ⟨Set.subsingleton_singleton, fun _ => Set.subsingleton_empty, fun _ _ => rfl⟩
    | s0Sym σ =>
      cases σ with
      | eoi =>
        exact ⟨Set.subsingleton_empty, fun _ => Set.subsingleton_empty,
          fun _ ⟨_, h⟩ => False.elim h⟩
      | sym s =>
        cases s with
        | c =>
          exact ⟨Set.subsingleton_singleton, fun _ => Set.subsingleton_empty, fun _ _ => rfl⟩
        | a | b | dollar =>
          refine ⟨Set.subsingleton_empty, fun a => ?_, fun _ ⟨_, h⟩ => False.elim h⟩
          cases a with
          | eoi => exact Set.subsingleton_empty
          | sym s' =>
            cases s' <;> first | exact Set.subsingleton_singleton | exact Set.subsingleton_empty
        | hash =>
          exact ⟨Set.subsingleton_empty, fun _ => Set.subsingleton_empty,
            fun _ ⟨_, h⟩ => False.elim h⟩
    | s1P1U | s2C | s2V =>
      refine ⟨Set.subsingleton_empty, fun a => ?_, fun _ ⟨_, h⟩ => False.elim h⟩
      cases a with
      | eoi => exact Set.subsingleton_empty
      | sym s =>
        cases s <;> first | exact Set.subsingleton_singleton | exact Set.subsingleton_empty
    | _ =>
      exact ⟨Set.subsingleton_empty, fun _ => Set.subsingleton_empty,
        fun _ ⟨_, h⟩ => False.elim h⟩

/-- Construct an innate configuration of `drpcfaLrcc` from the three component states and tapes. -/
@[expose]
def mkLrccCfg (s0 s1 s2 : LrccState) (t0 t1 t2 : List Sym5) :
    PCFAConfig 3 Sym5 LrccState where
  state := fun i => match i.val with | 0 => .state s0 | 1 => .state s1 | _ => .state s2
  tape := fun i => match i.val with | 0 => t0 | 1 => t1 | _ => t2

private def LrccA1Pre (w : List Sym5) (st : PCFAState 3 LrccState lrccIdx1)
    (t : List Sym5) : Prop :=
  match st with
  | .state .s1Init => t = w
  | .state .s1P1U => ∃ u, IsABWord u ∧ w = u ++ t
  | .state .s1P1C =>
    ∃ u x, IsABWord u ∧ w = u ++ [Sym5.hash] ++ List.replicate x Sym5.c ++ t
  | .state .s1P1V =>
    ∃ u x v, IsABWord u ∧ IsABWord v ∧
      w = u ++ [Sym5.hash] ++ List.replicate x Sym5.c ++ v ++ t
  | .state .s1P1V2 =>
    ∃ u x v v', IsABWord u ∧ IsABWord v ∧ IsABWord v' ∧
      w = u ++ [Sym5.hash] ++ List.replicate x Sym5.c ++ v ++ [Sym5.dollar] ++ v' ++ t
  | .state .s1P1C2 =>
    ∃ u x v v' y, IsABWord u ∧ IsABWord v ∧ IsABWord v' ∧
      w = u ++ [Sym5.hash] ++ List.replicate x Sym5.c ++ v ++ [Sym5.dollar] ++ v' ++
        List.replicate y Sym5.c ++ t
  | .state .s1Hash2 | .state (.s0Sym _) =>
    ∃ u x v v' y u', IsABWord u ∧ IsABWord v ∧ IsABWord v' ∧ IsABWord u' ∧
      w = wordLrccGen u v x v' y u' ++ t
  | .state .s1Idle | .state .s0Init => True
  | .query j _ =>
    j = lrccIdx0 ∧
    ∃ u x v v' y u', IsABWord u ∧ IsABWord v ∧ IsABWord v' ∧ IsABWord u' ∧
      w = wordLrccGen u v x v' y u' ++ t
  | _ => False

private def LrccA2Pre (st : PCFAState 3 LrccState lrccIdx2) : Prop :=
  match st with
  | .state .s2Init | .state .s1P1U | .state .s2C | .state .s2V | .state .s2Wait => True
  | .query j _ => j = lrccIdx1
  | _ => False

/-- Soundness of syntactic format: `drpcfaLrcc` can only accept words of the shape
`wordLrccGen u v x v' y u'` with `u, v, v', u' ∈ {a, b}*`. -/
theorem drpcfaLrcc_sound_format {w : List Sym5} (hacc : drpcfaLrcc.Accepts true w) :
    ∃ u v x v' y u', IsABWord u ∧ IsABWord v ∧ IsABWord v' ∧ IsABWord u' ∧
      w = wordLrccGen u v x v' y u' := by
  rw [PCFA.accepts_iff] at hacc
  rcases hacc with ⟨cEnd, hreach, hEnd⟩
  rw [PCFA.isAcceptingConfig_iff] at hEnd
  let Formatted : Prop :=
    ∃ u v x v' y u', IsABWord u ∧ IsABWord v ∧ IsABWord v' ∧ IsABWord u' ∧
      w = wordLrccGen u v x v' y u'
  let Safe (c : PCFAConfig 3 Sym5 LrccState) : Prop :=
    Formatted ∨
    ((∃ s0, c.state lrccIdx0 = .state s0 ∧ (s0 = .s0Init ∨ ∃ σ, s0 = .s0Sym σ)) ∧
     LrccA1Pre w (c.state lrccIdx1) (c.tape lrccIdx1) ∧
     LrccA2Pre (c.state lrccIdx2) ∧
     (c.state lrccIdx2 = .state .s2Init →
        c.state lrccIdx1 = .state .s1Init ∧ c.tape lrccIdx1 = w) ∧
     (c.state lrccIdx2 = lrccQ21 →
        c.state lrccIdx1 = .state .s1P1U ∧ c.tape lrccIdx1 = w))
  have hpres : ∀ c₁ c₂, Relation.ReflTransGen (drpcfaLrcc.Step true) c₁ c₂ → Safe c₁ → Safe c₂ := by
    intro c₁ c₂ hr
    induction hr with
    | refl => exact id
    | @tail cm cn _ hstep ih =>
      intro h1
      rcases ih h1 with hfmt | ⟨⟨s0, hs0m, hs0ok⟩, h1m, h2m, h2init, h2q⟩
      · exact Or.inl hfmt
      · cases hstep with
        | ordinary _ hord =>
          have h0n : ∃ s0', cn.state lrccIdx0 = .state s0' ∧
              (s0' = .s0Init ∨ ∃ σ, s0' = .s0Sym σ) := by
            rcases hord lrccIdx0 with ⟨s, hs, hmv⟩
            rw [hs0m] at hs; cases PCFAState.state.inj hs
            rcases hs0ok with rfl | ⟨σ, rfl⟩
            · rcases hmv with ⟨he, _⟩ | ⟨hsym, _⟩
              · exact False.elim he
              · simp only [drpcfaLrcc, Set.mem_singleton_iff] at hsym
                exact ⟨_, hsym, Or.inr ⟨_, rfl⟩⟩
            · rcases hmv with ⟨he, _⟩ | ⟨hsym, _⟩
              · simp only [drpcfaLrcc, Set.mem_singleton_iff] at he
                exact ⟨_, he, Or.inr ⟨σ, rfl⟩⟩
              · exact False.elim hsym
          have h2info : LrccA2Pre (cn.state lrccIdx2) ∧
              cn.state lrccIdx2 ≠ .state .s2Init ∧
              (cn.state lrccIdx2 = lrccQ21 →
                cn.state lrccIdx1 = .state .s1P1U ∧ cn.tape lrccIdx1 = w) := by
            rcases hord lrccIdx2 with ⟨s2, hs2, hmv2⟩
            rw [hs2] at h2m
            cases s2 with
            | s2Init =>
              rcases hmv2 with ⟨he, _⟩ | ⟨hsym, _⟩
              · simp only [drpcfaLrcc, Set.mem_singleton_iff] at he
                refine ⟨by rw [he]; rfl, (fun hc => by rw [he] at hc; cases hc), fun _ => ?_⟩
                rcases h2init hs2 with ⟨h1i, ht1w⟩
                rcases hord lrccIdx1 with ⟨s1', hs1', hmv1'⟩
                rw [h1i] at hs1'; cases PCFAState.state.inj hs1'
                rcases hmv1' with ⟨h1e, h1t⟩ | ⟨h1s, _⟩
                · simp only [drpcfaLrcc, Set.mem_singleton_iff] at h1e
                  exact ⟨h1e, h1t.trans ht1w⟩
                · exact False.elim h1s
              · exact False.elim hsym
            | s1P1U =>
              rcases hmv2 with ⟨he, _⟩ | ⟨hsym, _⟩
              · exact False.elim he
              · cases hhd : headSym (cm.tape lrccIdx2) with
                | eoi => rw [hhd] at hsym; exact False.elim hsym
                | sym sym =>
                  rw [hhd] at hsym
                  cases sym <;> dsimp only [drpcfaLrcc] at hsym <;>
                    first
                    | exact False.elim hsym
                    | (rw [Set.mem_singleton_iff] at hsym; rw [hsym];
                       exact ⟨trivial, (fun h => by cases h), (fun h => by cases h)⟩)
            | s2C =>
              rcases hmv2 with ⟨he, _⟩ | ⟨hsym, _⟩
              · exact False.elim he
              · cases hhd : headSym (cm.tape lrccIdx2) with
                | eoi => rw [hhd] at hsym; exact False.elim hsym
                | sym sym =>
                  rw [hhd] at hsym
                  cases sym <;> dsimp only [drpcfaLrcc] at hsym <;>
                    first
                    | exact False.elim hsym
                    | (rw [Set.mem_singleton_iff] at hsym; rw [hsym];
                       exact ⟨trivial, (fun h => by cases h), (fun h => by cases h)⟩)
            | s2V =>
              rcases hmv2 with ⟨he, _⟩ | ⟨hsym, _⟩
              · exact False.elim he
              · cases hhd : headSym (cm.tape lrccIdx2) with
                | eoi => rw [hhd] at hsym; exact False.elim hsym
                | sym sym =>
                  rw [hhd] at hsym
                  cases sym <;> dsimp only [drpcfaLrcc] at hsym <;>
                    first
                    | exact False.elim hsym
                    | (rw [Set.mem_singleton_iff] at hsym; rw [hsym];
                       exact ⟨trivial, (fun h => by cases h), (fun h => by cases h)⟩)
            | s2Wait =>
              rcases hmv2 with ⟨he, _⟩ | ⟨hsym, _⟩
              · simp only [drpcfaLrcc, Set.mem_singleton_iff] at he
                rw [he]; exact ⟨trivial, (fun h => by cases h), (fun h => by cases h)⟩
              · exact False.elim hsym
            | _ => exact False.elim h2m
          rcases h2info with ⟨h2n, h2ni, h2qn⟩
          rcases hord lrccIdx1 with ⟨s1, hs1, hmv1⟩
          rw [hs1] at h1m
          cases s1 with
          | s1Init =>
            rcases hmv1 with ⟨he, htp⟩ | ⟨hsym, _⟩
            · simp only [drpcfaLrcc, Set.mem_singleton_iff] at he
              right; refine ⟨h0n, ?_, h2n, fun h => False.elim (h2ni h), h2qn⟩
              rw [he]; exact ⟨[], isABWord_nil, by rw [htp]; exact h1m.symm⟩
            · exact False.elim hsym
          | s1P1U =>
            rcases h1m with ⟨u, hu, hw⟩
            rcases hmv1 with ⟨he, _⟩ | ⟨hsym, htp⟩
            · exact False.elim he
            · cases ht1 : cm.tape lrccIdx1 with
              | nil =>
                simp only [ht1, headSym_nil, drpcfaLrcc, Set.mem_singleton_iff] at hsym
                right; refine ⟨h0n, ?_, h2n, fun h => False.elim (h2ni h), h2qn⟩
                rw [hsym]; trivial
              | cons sym rest =>
                simp only [ht1, headSym_cons] at hsym
                rw [ht1] at hw
                cases sym with
                | a =>
                  simp only [drpcfaLrcc, Set.mem_singleton_iff] at hsym
                  right; refine ⟨h0n, ?_, h2n, fun h => False.elim (h2ni h), h2qn⟩; rw [hsym]
                  exact ⟨u ++ [.a],
                    isABWord_append.2 ⟨hu, isABWord_cons.2 ⟨Or.inl rfl, isABWord_nil⟩⟩,
                    by rw [htp, ht1]; simp [hw, List.append_assoc]⟩
                | b =>
                  simp only [drpcfaLrcc, Set.mem_singleton_iff] at hsym
                  right; refine ⟨h0n, ?_, h2n, fun h => False.elim (h2ni h), h2qn⟩; rw [hsym]
                  exact ⟨u ++ [.b],
                    isABWord_append.2 ⟨hu, isABWord_cons.2 ⟨Or.inr rfl, isABWord_nil⟩⟩,
                    by rw [htp, ht1]; simp [hw, List.append_assoc]⟩
                | hash =>
                  simp only [drpcfaLrcc, Set.mem_singleton_iff] at hsym
                  right; refine ⟨h0n, ?_, h2n, fun h => False.elim (h2ni h), h2qn⟩; rw [hsym]
                  exact ⟨u, 0, hu, by rw [htp, ht1]; simp [hw, List.append_assoc]⟩
                | c | dollar => exact False.elim hsym
          | s1P1C =>
            rcases h1m with ⟨u, x, hu, hw⟩
            rcases hmv1 with ⟨he, _⟩ | ⟨hsym, htp⟩
            · exact False.elim he
            · cases ht1 : cm.tape lrccIdx1 with
              | nil => simp only [ht1, headSym_nil] at hsym; exact False.elim hsym
              | cons sym rest =>
                simp only [ht1, headSym_cons] at hsym
                rw [ht1] at hw
                cases sym with
                | c =>
                  simp only [drpcfaLrcc, Set.mem_singleton_iff] at hsym
                  right; refine ⟨h0n, ?_, h2n, fun h => False.elim (h2ni h), h2qn⟩; rw [hsym]
                  refine ⟨u, x + 1, hu, ?_⟩
                  rw [htp, ht1]
                  simp only [advanceTape_cons_right, List.replicate_succ', List.append_assoc,
                    List.singleton_append]
                  simpa [List.append_assoc] using hw
                | a =>
                  simp only [drpcfaLrcc, Set.mem_singleton_iff] at hsym
                  right; refine ⟨h0n, ?_, h2n, fun h => False.elim (h2ni h), h2qn⟩; rw [hsym]
                  exact ⟨u, x, [.a], hu, isABWord_cons.2 ⟨Or.inl rfl, isABWord_nil⟩,
                    by rw [htp, ht1]; simp [hw, List.append_assoc]⟩
                | b =>
                  simp only [drpcfaLrcc, Set.mem_singleton_iff] at hsym
                  right; refine ⟨h0n, ?_, h2n, fun h => False.elim (h2ni h), h2qn⟩; rw [hsym]
                  exact ⟨u, x, [.b], hu, isABWord_cons.2 ⟨Or.inr rfl, isABWord_nil⟩,
                    by rw [htp, ht1]; simp [hw, List.append_assoc]⟩
                | dollar =>
                  simp only [drpcfaLrcc, Set.mem_singleton_iff] at hsym
                  right; refine ⟨h0n, ?_, h2n, fun h => False.elim (h2ni h), h2qn⟩; rw [hsym]
                  exact ⟨u, x, [], [], hu, isABWord_nil, isABWord_nil,
                    by rw [htp, ht1]; simp [hw, List.append_assoc]⟩
                | hash => exact False.elim hsym
          | s1P1V =>
            rcases h1m with ⟨u, x, v, hu, hv, hw⟩
            rcases hmv1 with ⟨he, _⟩ | ⟨hsym, htp⟩
            · exact False.elim he
            · cases ht1 : cm.tape lrccIdx1 with
              | nil => simp only [ht1, headSym_nil] at hsym; exact False.elim hsym
              | cons sym rest =>
                simp only [ht1, headSym_cons] at hsym
                rw [ht1] at hw
                cases sym with
                | a =>
                  simp only [drpcfaLrcc, Set.mem_singleton_iff] at hsym
                  right; refine ⟨h0n, ?_, h2n, fun h => False.elim (h2ni h), h2qn⟩; rw [hsym]
                  exact ⟨u, x, v ++ [.a], hu,
                    isABWord_append.2 ⟨hv, isABWord_cons.2 ⟨Or.inl rfl, isABWord_nil⟩⟩,
                    by rw [htp, ht1]; simp [hw, List.append_assoc]⟩
                | b =>
                  simp only [drpcfaLrcc, Set.mem_singleton_iff] at hsym
                  right; refine ⟨h0n, ?_, h2n, fun h => False.elim (h2ni h), h2qn⟩; rw [hsym]
                  exact ⟨u, x, v ++ [.b], hu,
                    isABWord_append.2 ⟨hv, isABWord_cons.2 ⟨Or.inr rfl, isABWord_nil⟩⟩,
                    by rw [htp, ht1]; simp [hw, List.append_assoc]⟩
                | dollar =>
                  simp only [drpcfaLrcc, Set.mem_singleton_iff] at hsym
                  right; refine ⟨h0n, ?_, h2n, fun h => False.elim (h2ni h), h2qn⟩; rw [hsym]
                  exact ⟨u, x, v, [], hu, hv, isABWord_nil,
                    by rw [htp, ht1]; simp [hw, List.append_assoc]⟩
                | c | hash => exact False.elim hsym
          | s1P1V2 =>
            rcases h1m with ⟨u, x, v, v', hu, hv, hv', hw⟩
            rcases hmv1 with ⟨he, _⟩ | ⟨hsym, htp⟩
            · exact False.elim he
            · cases ht1 : cm.tape lrccIdx1 with
              | nil => simp only [ht1, headSym_nil] at hsym; exact False.elim hsym
              | cons sym rest =>
                simp only [ht1, headSym_cons] at hsym
                rw [ht1] at hw
                cases sym with
                | a =>
                  simp only [drpcfaLrcc, Set.mem_singleton_iff] at hsym
                  right; refine ⟨h0n, ?_, h2n, fun h => False.elim (h2ni h), h2qn⟩; rw [hsym]
                  exact ⟨u, x, v, v' ++ [.a], hu, hv,
                    isABWord_append.2 ⟨hv', isABWord_cons.2 ⟨Or.inl rfl, isABWord_nil⟩⟩,
                    by rw [htp, ht1]; simp [hw, List.append_assoc]⟩
                | b =>
                  simp only [drpcfaLrcc, Set.mem_singleton_iff] at hsym
                  right; refine ⟨h0n, ?_, h2n, fun h => False.elim (h2ni h), h2qn⟩; rw [hsym]
                  exact ⟨u, x, v, v' ++ [.b], hu, hv,
                    isABWord_append.2 ⟨hv', isABWord_cons.2 ⟨Or.inr rfl, isABWord_nil⟩⟩,
                    by rw [htp, ht1]; simp [hw, List.append_assoc]⟩
                | c =>
                  simp only [drpcfaLrcc, Set.mem_singleton_iff] at hsym
                  right; refine ⟨h0n, ?_, h2n, fun h => False.elim (h2ni h), h2qn⟩; rw [hsym]
                  exact ⟨u, x, v, v', 1, hu, hv, hv',
                    by rw [htp, ht1]; simp [hw, List.append_assoc]⟩
                | hash =>
                  simp only [drpcfaLrcc, Set.mem_singleton_iff] at hsym
                  right; refine ⟨h0n, ?_, h2n, fun h => False.elim (h2ni h), h2qn⟩; rw [hsym]
                  exact ⟨u, x, v, v', 0, [], hu, hv, hv', isABWord_nil,
                    by rw [htp, ht1]; simp [wordLrccGen_eq_append_u, hw, List.append_assoc]⟩
                | dollar => exact False.elim hsym
          | s1P1C2 =>
            rcases h1m with ⟨u, x, v, v', y, hu, hv, hv', hw⟩
            rcases hmv1 with ⟨he, _⟩ | ⟨hsym, htp⟩
            · exact False.elim he
            · cases ht1 : cm.tape lrccIdx1 with
              | nil => simp only [ht1, headSym_nil] at hsym; exact False.elim hsym
              | cons sym rest =>
                simp only [ht1, headSym_cons] at hsym
                rw [ht1] at hw
                cases sym with
                | c =>
                  simp only [drpcfaLrcc, Set.mem_singleton_iff] at hsym
                  right; refine ⟨h0n, ?_, h2n, fun h => False.elim (h2ni h), h2qn⟩; rw [hsym]
                  refine ⟨u, x, v, v', y + 1, hu, hv, hv', ?_⟩
                  rw [htp, ht1]
                  simp only [advanceTape_cons_right, List.replicate_succ', List.append_assoc,
                    List.singleton_append]
                  simpa [List.append_assoc] using hw
                | hash =>
                  simp only [drpcfaLrcc, Set.mem_singleton_iff] at hsym
                  right; refine ⟨h0n, ?_, h2n, fun h => False.elim (h2ni h), h2qn⟩; rw [hsym]
                  exact ⟨u, x, v, v', y, [], hu, hv, hv', isABWord_nil,
                    by rw [htp, ht1]; simp [wordLrccGen_eq_append_u, hw, List.append_assoc]⟩
                | a | b | dollar => exact False.elim hsym
          | s1Hash2 =>
            rcases hmv1 with ⟨he, htp⟩ | ⟨hsym, _⟩
            · simp only [drpcfaLrcc, Set.mem_singleton_iff] at he
              right; refine ⟨h0n, ?_, h2n, fun h => False.elim (h2ni h), h2qn⟩
              rw [he]; exact ⟨rfl, by rw [htp]; exact h1m⟩
            · exact False.elim hsym
          | s0Sym σ =>
            rcases h1m with ⟨u, x, v, v', y, u', hu, hv, hv', hu', hw⟩
            rcases hmv1 with ⟨he, _⟩ | ⟨hsym, htp⟩
            · cases σ with
              | eoi => exact False.elim he
              | sym s => cases s <;> exact False.elim he
            · cases σ with
              | eoi => exact False.elim hsym
              | sym s =>
                cases s with
                | a =>
                  cases ht1 : cm.tape lrccIdx1 with
                  | nil => simp only [ht1, headSym_nil] at hsym; exact False.elim hsym
                  | cons sym rest =>
                    simp only [ht1, headSym_cons] at hsym
                    rw [ht1] at hw
                    cases sym with
                    | a =>
                      simp only [drpcfaLrcc, Set.mem_singleton_iff] at hsym
                      right; refine ⟨h0n, ?_, h2n, fun h => False.elim (h2ni h), h2qn⟩; rw [hsym]
                      exact ⟨rfl, u, x, v, v', y, u' ++ [.a], hu, hv, hv',
                        isABWord_append.2 ⟨hu', isABWord_cons.2 ⟨Or.inl rfl, isABWord_nil⟩⟩,
                        by rw [htp, ht1]; simp [wordLrccGen_eq_append_u, hw, List.append_assoc]⟩
                    | b | c | hash | dollar => exact False.elim hsym
                | b =>
                  cases ht1 : cm.tape lrccIdx1 with
                  | nil => simp only [ht1, headSym_nil] at hsym; exact False.elim hsym
                  | cons sym rest =>
                    simp only [ht1, headSym_cons] at hsym
                    rw [ht1] at hw
                    cases sym with
                    | b =>
                      simp only [drpcfaLrcc, Set.mem_singleton_iff] at hsym
                      right; refine ⟨h0n, ?_, h2n, fun h => False.elim (h2ni h), h2qn⟩; rw [hsym]
                      exact ⟨rfl, u, x, v, v', y, u' ++ [.b], hu, hv, hv',
                        isABWord_append.2 ⟨hu', isABWord_cons.2 ⟨Or.inr rfl, isABWord_nil⟩⟩,
                        by rw [htp, ht1]; simp [wordLrccGen_eq_append_u, hw, List.append_assoc]⟩
                    | a | c | hash | dollar => exact False.elim hsym
                | hash =>
                  cases ht1 : cm.tape lrccIdx1 with
                  | nil =>
                    rw [ht1] at hw
                    left
                    exact ⟨u, v, x, v', y, u', hu, hv, hv', hu', by simpa using hw⟩
                  | cons sym rest =>
                    simp only [ht1, headSym_cons] at hsym
                    cases sym <;> exact False.elim hsym
                | c | dollar => exact False.elim hsym
          | s1Idle =>
            rcases hmv1 with ⟨he, _⟩ | ⟨hsym, _⟩
            · exact False.elim he
            · cases ht1 : cm.tape lrccIdx1 with
              | nil =>
                simp only [ht1, headSym_nil, drpcfaLrcc, Set.mem_singleton_iff] at hsym
                right; refine ⟨h0n, ?_, h2n, fun h => False.elim (h2ni h), h2qn⟩
                rw [hsym]; trivial
              | cons sym _ =>
                simp only [ht1, headSym_cons] at hsym; cases sym <;> exact False.elim hsym
          | s0Init =>
            rcases hmv1 with ⟨he, _⟩ | ⟨hsym, _⟩
            · exact False.elim he
            · cases headSym (cm.tape lrccIdx1) with
              | eoi => exact False.elim hsym
              | sym s => cases s <;> exact False.elim hsym
          | _ => exact False.elim h1m
        | comm hres htape hst =>
          have hnot_q2 : ¬ cm.IsAnsweredTarget lrccIdx2 := by
            intro ht
            rw [PCFAConfig.isAnsweredTarget_iff] at ht
            rcases ht with ⟨_, m, hne, hqm⟩
            fin_cases m
            · rw [hs0m] at hqm; cases hqm
            · rw [hqm] at h1m; exact absurd h1m.1 (by decide)
            · exact hne rfl
          have h0n : ∃ s0', cn.state lrccIdx0 = .state s0' ∧
              (s0' = .s0Init ∨ ∃ σ, s0' = .s0Sym σ) := by
            by_cases h0t : cm.IsAnsweredTarget lrccIdx0
            · exact ⟨.s0Init, (hst lrccIdx0).1 ⟨rfl, h0t⟩, Or.inl rfl⟩
            · have heq := (hst lrccIdx0).2 (fun h => h0t h.2)
              rw [hs0m] at heq
              exact ⟨s0, heq, hs0ok⟩
          have h1n : LrccA1Pre w (cn.state lrccIdx1) (cn.tape lrccIdx1) := by
            rw [htape]
            by_cases h1t : cm.IsAnsweredTarget lrccIdx1
            · rw [(hst lrccIdx1).1 ⟨rfl, h1t⟩]
              rw [PCFAConfig.isAnsweredTarget_iff] at h1t
              rcases h1t with ⟨_, m, hne, hqm⟩
              fin_cases m
              · rw [hs0m] at hqm; cases hqm
              · exact False.elim (hne rfl)
              · exact (h2q hqm).2
            · have heq := (hst lrccIdx1).2 (fun h => h1t h.2)
              cases hm1 : cm.state lrccIdx1 with
              | state s1 =>
                simp only [hm1] at heq; rw [heq, ← hm1]; exact h1m
              | query j hne =>
                simp only [hm1] at heq h1m
                rcases h1m with ⟨rfl, hfmt_tail⟩
                simp only [hs0m] at heq
                rw [heq]
                rcases hs0ok with rfl | ⟨σ, rfl⟩
                · trivial
                · exact hfmt_tail
          have h2comm : LrccA2Pre (cn.state lrccIdx2) ∧
              (cn.state lrccIdx2 = .state .s2Init →
                cn.state lrccIdx1 = .state .s1Init ∧ cn.tape lrccIdx1 = w) ∧
              (cn.state lrccIdx2 = lrccQ21 →
                cn.state lrccIdx1 = .state .s1P1U ∧ cn.tape lrccIdx1 = w) := by
            have heq2 := (hst lrccIdx2).2 (fun h => hnot_q2 h.2)
            cases hm2 : cm.state lrccIdx2 with
            | state s2 =>
              simp only [hm2] at heq2
              rw [heq2]
              refine ⟨by simpa [hm2] using h2m, fun hs2i => ?_, fun hq => by cases hq⟩
              rcases h2init (hm2.trans hs2i) with ⟨h1i, _⟩
              rcases hres with ⟨_, hj⟩
              rw [PCFAConfig.isAnsweredTarget_iff] at hj
              rcases hj with ⟨_, m, _, hqm⟩
              fin_cases m
              · rw [hs0m] at hqm; cases hqm
              · rw [h1i] at hqm; cases hqm
              · rw [hm2] at hqm; cases hqm
            | query j hne =>
              simp only [hm2] at heq2 h2m
              have hj1 : j = lrccIdx1 := h2m
              subst hj1
              rcases h2q hm2 with ⟨h1p, _⟩
              simp only [h1p] at heq2
              rw [heq2]
              exact ⟨trivial, (fun h => by cases h), (fun h => by cases h)⟩
          right
          exact ⟨h0n, h1n, h2comm.1, h2comm.2.1, h2comm.2.2⟩
  have hInitSafe : Safe (drpcfaLrcc.initConfig w) := by
    right
    refine ⟨⟨.s0Init, rfl, Or.inl rfl⟩, rfl, trivial, fun _ => ⟨rfl, rfl⟩, fun h => by cases h⟩
  rcases hpres _ _ hreach hInitSafe with hfmt | ⟨_, _, h2e, _, _⟩
  · exact hfmt
  · rcases hEnd.2 with ⟨i, s, hsi, hsacc, _, _⟩
    fin_cases i
    · exact False.elim hsacc
    · exact False.elim hsacc
    · simp only [drpcfaLrcc, Set.mem_singleton_iff] at hsacc
      subst hsacc
      rw [hsi] at h2e
      exact False.elim h2e

/-- Step `A_0`, `A_1`, `A_2` simultaneously when all three take innate transitions. -/
theorem drpcfaLrcc_step_innate {s0 s0' s1 s1' s2 s2' : LrccState}
    {t0 t0' t1 t1' t2 t2' : List Sym5}
    (h0 : (PCFAState.state s0' ∈ drpcfaLrcc.δ lrccIdx0 s0 .eps ∧ t0' = t0) ∨
      (PCFAState.state s0' ∈ drpcfaLrcc.δ lrccIdx0 s0 (.sym (headSym t0)) ∧
        t0' = advanceTape t0 .right))
    (h1 : (PCFAState.state s1' ∈ drpcfaLrcc.δ lrccIdx1 s1 .eps ∧ t1' = t1) ∨
      (PCFAState.state s1' ∈ drpcfaLrcc.δ lrccIdx1 s1 (.sym (headSym t1)) ∧
        t1' = advanceTape t1 .right))
    (h2 : (PCFAState.state s2' ∈ drpcfaLrcc.δ lrccIdx2 s2 .eps ∧ t2' = t2) ∨
      (PCFAState.state s2' ∈ drpcfaLrcc.δ lrccIdx2 s2 (.sym (headSym t2)) ∧
        t2' = advanceTape t2 .right)) :
    drpcfaLrcc.Step true (mkLrccCfg s0 s1 s2 t0 t1 t2) (mkLrccCfg s0' s1' s2' t0' t1' t2') := by
  apply PCFA.Step.ordinary (fun i => by fin_cases i <;> exact ⟨_, rfl⟩)
  intro i; fin_cases i
  · exact ⟨s0, rfl, h0⟩
  · exact ⟨s1, rfl, h1⟩
  · exact ⟨s2, rfl, h2⟩

private theorem drpcfaLrcc_macro_aux {s0 s1 s2 s0'' s1'' s2'' stgt : LrccState}
    {t0 t0' t1 t1' t2 t2' : List Sym5}
    (cMid : PCFAConfig 3 Sym5 LrccState) (src tgt : Fin 3) (hne : tgt ≠ src)
    (h0 : (cMid.state lrccIdx0 ∈ drpcfaLrcc.δ lrccIdx0 s0 .eps ∧ t0' = t0) ∨
      (cMid.state lrccIdx0 ∈ drpcfaLrcc.δ lrccIdx0 s0 (.sym (headSym t0)) ∧
        t0' = advanceTape t0 .right))
    (h1 : (cMid.state lrccIdx1 ∈ drpcfaLrcc.δ lrccIdx1 s1 .eps ∧ t1' = t1) ∨
      (cMid.state lrccIdx1 ∈ drpcfaLrcc.δ lrccIdx1 s1 (.sym (headSym t1)) ∧
        t1' = advanceTape t1 .right))
    (h2 : (cMid.state lrccIdx2 ∈ drpcfaLrcc.δ lrccIdx2 s2 .eps ∧ t2' = t2) ∨
      (cMid.state lrccIdx2 ∈ drpcfaLrcc.δ lrccIdx2 s2 (.sym (headSym t2)) ∧
        t2' = advanceTape t2 .right))
    (htape : cMid.tape = (mkLrccCfg s0'' s1'' s2'' t0' t1' t2').tape)
    (hsrc : cMid.state src = .query tgt hne)
    (htgt_st : cMid.state tgt = .state stgt)
    (hinn : ∀ i, i ≠ src → ∃ s, cMid.state i = .state s)
    (htgt_next : (mkLrccCfg s0'' s1'' s2'' t0' t1' t2').state tgt = .state (drpcfaLrcc.init tgt))
    (hsrc_next : (mkLrccCfg s0'' s1'' s2'' t0' t1' t2').state src = .state stgt)
    (hother_next : ∀ i, i ≠ tgt → i ≠ src →
      (mkLrccCfg s0'' s1'' s2'' t0' t1' t2').state i = cMid.state i) :
    Relation.ReflTransGen (drpcfaLrcc.Step true)
      (mkLrccCfg s0 s1 s2 t0 t1 t2) (mkLrccCfg s0'' s1'' s2'' t0' t1' t2') := by
  have hs1 : drpcfaLrcc.Step true (mkLrccCfg s0 s1 s2 t0 t1 t2) cMid := by
    apply PCFA.Step.ordinary (fun i => by fin_cases i <;> exact ⟨_, rfl⟩)
    intro i; fin_cases i
    · exact ⟨s0, rfl, by rw [htape]; exact h0⟩
    · exact ⟨s1, rfl, by rw [htape]; exact h1⟩
    · exact ⟨s2, rfl, by rw [htape]; exact h2⟩
  have htgt : ∀ i : Fin 3, cMid.IsAnsweredTarget i ↔ i = tgt := by
    intro i
    rw [PCFAConfig.isAnsweredTarget_iff]
    constructor
    · rintro ⟨_, m, _, hqm⟩
      by_cases hms : m = src
      · subst hms; rw [hsrc] at hqm; exact (PCFAState.query.inj hqm).symm
      · rcases hinn m hms with ⟨_, hs⟩; rw [hs] at hqm; cases hqm
    · rintro rfl
      exact ⟨⟨stgt, htgt_st⟩, src, hne, hsrc⟩
  have hs2 : drpcfaLrcc.Step true cMid (mkLrccCfg s0'' s1'' s2'' t0' t1' t2') := by
    refine PCFA.Step.comm ⟨tgt, (htgt tgt).2 rfl⟩ htape.symm ?_
    intro i
    constructor
    · intro h
      have hi : i = tgt := (htgt i).1 h.2
      subst hi; exact htgt_next
    · intro hn
      have hit : i ≠ tgt := fun hi => hn ⟨rfl, (htgt i).2 hi⟩
      by_cases his : i = src
      · subst his
        simp only [hsrc, htgt_st]
        exact hsrc_next
      · rcases hinn i his with ⟨si, hsi⟩
        simp only [hsi]
        exact (hother_next i hit his).trans hsi
  exact .head hs1 (.head hs2 .refl)

/-- Macro-step (ordinary + returning comm) where `A_1` queries `A_0` (`lrccQ10`). -/
theorem drpcfaLrcc_macro_q10 {s0 s0' s1 s2 s2' : LrccState}
    {t0 t0' t1 t1' t2 t2' : List Sym5}
    (h0 : (PCFAState.state s0' ∈ drpcfaLrcc.δ lrccIdx0 s0 .eps ∧ t0' = t0) ∨
      (PCFAState.state s0' ∈ drpcfaLrcc.δ lrccIdx0 s0 (.sym (headSym t0)) ∧
        t0' = advanceTape t0 .right))
    (h1 : (lrccQ10 ∈ drpcfaLrcc.δ lrccIdx1 s1 .eps ∧ t1' = t1) ∨
      (lrccQ10 ∈ drpcfaLrcc.δ lrccIdx1 s1 (.sym (headSym t1)) ∧
        t1' = advanceTape t1 .right))
    (h2 : (PCFAState.state s2' ∈ drpcfaLrcc.δ lrccIdx2 s2 .eps ∧ t2' = t2) ∨
      (PCFAState.state s2' ∈ drpcfaLrcc.δ lrccIdx2 s2 (.sym (headSym t2)) ∧
        t2' = advanceTape t2 .right)) :
    Relation.ReflTransGen (drpcfaLrcc.Step true)
      (mkLrccCfg s0 s1 s2 t0 t1 t2) (mkLrccCfg .s0Init s0' s2' t0' t1' t2') :=
  drpcfaLrcc_macro_aux (stgt := s0')
    { state := fun i => match i with
        | ⟨0, _⟩ => .state s0' | ⟨1, _⟩ => lrccQ10 | ⟨2, _⟩ => .state s2'
      tape := (mkLrccCfg .s0Init s0' s2' t0' t1' t2').tape }
    lrccIdx1 lrccIdx0 (by decide) h0 h1 h2 rfl rfl rfl
    (fun i hi => by fin_cases i <;> first | exact False.elim (hi rfl) | exact ⟨_, rfl⟩)
    rfl rfl
    (fun i h1 h2 => by
      fin_cases i <;> first | exact False.elim (h1 rfl) | exact False.elim (h2 rfl) | rfl)

/-- Macro-step (ordinary + returning comm) where `A_2` queries `A_0` (`lrccQ20`). -/
theorem drpcfaLrcc_macro_q20 {s0 s0' s1 s1' s2 : LrccState}
    {t0 t0' t1 t1' t2 t2' : List Sym5}
    (h0 : (PCFAState.state s0' ∈ drpcfaLrcc.δ lrccIdx0 s0 .eps ∧ t0' = t0) ∨
      (PCFAState.state s0' ∈ drpcfaLrcc.δ lrccIdx0 s0 (.sym (headSym t0)) ∧
        t0' = advanceTape t0 .right))
    (h1 : (PCFAState.state s1' ∈ drpcfaLrcc.δ lrccIdx1 s1 .eps ∧ t1' = t1) ∨
      (PCFAState.state s1' ∈ drpcfaLrcc.δ lrccIdx1 s1 (.sym (headSym t1)) ∧
        t1' = advanceTape t1 .right))
    (h2 : (lrccQ20 ∈ drpcfaLrcc.δ lrccIdx2 s2 .eps ∧ t2' = t2) ∨
      (lrccQ20 ∈ drpcfaLrcc.δ lrccIdx2 s2 (.sym (headSym t2)) ∧
        t2' = advanceTape t2 .right)) :
    Relation.ReflTransGen (drpcfaLrcc.Step true)
      (mkLrccCfg s0 s1 s2 t0 t1 t2) (mkLrccCfg .s0Init s1' s0' t0' t1' t2') :=
  drpcfaLrcc_macro_aux (stgt := s0')
    { state := fun i => match i with
        | ⟨0, _⟩ => .state s0' | ⟨1, _⟩ => .state s1' | ⟨2, _⟩ => lrccQ20
      tape := (mkLrccCfg .s0Init s1' s0' t0' t1' t2').tape }
    lrccIdx2 lrccIdx0 (by decide) h0 h1 h2 rfl rfl rfl
    (fun i hi => by fin_cases i <;> first | exact False.elim (hi rfl) | exact ⟨_, rfl⟩)
    rfl rfl
    (fun i h1 h2 => by
      fin_cases i <;> first | exact False.elim (h1 rfl) | exact False.elim (h2 rfl) | rfl)

/-- Macro-step where `A_2` queries `A_1` (`lrccQ21`) and `A_1` resets to `.s1Init`. -/
theorem drpcfaLrcc_macro_q21 {s0 s0' s1 s1' s2 : LrccState}
    {t0 t0' t1 t1' t2 t2' : List Sym5}
    (h0 : (PCFAState.state s0' ∈ drpcfaLrcc.δ lrccIdx0 s0 .eps ∧ t0' = t0) ∨
      (PCFAState.state s0' ∈ drpcfaLrcc.δ lrccIdx0 s0 (.sym (headSym t0)) ∧
        t0' = advanceTape t0 .right))
    (h1 : (PCFAState.state s1' ∈ drpcfaLrcc.δ lrccIdx1 s1 .eps ∧ t1' = t1) ∨
      (PCFAState.state s1' ∈ drpcfaLrcc.δ lrccIdx1 s1 (.sym (headSym t1)) ∧
        t1' = advanceTape t1 .right))
    (h2 : (lrccQ21 ∈ drpcfaLrcc.δ lrccIdx2 s2 .eps ∧ t2' = t2) ∨
      (lrccQ21 ∈ drpcfaLrcc.δ lrccIdx2 s2 (.sym (headSym t2)) ∧
        t2' = advanceTape t2 .right)) :
    Relation.ReflTransGen (drpcfaLrcc.Step true)
      (mkLrccCfg s0 s1 s2 t0 t1 t2) (mkLrccCfg s0' .s1Init s1' t0' t1' t2') :=
  drpcfaLrcc_macro_aux (stgt := s1')
    { state := fun i => match i with
        | ⟨0, _⟩ => .state s0' | ⟨1, _⟩ => .state s1' | ⟨2, _⟩ => lrccQ21
      tape := (mkLrccCfg s0' .s1Init s1' t0' t1' t2').tape }
    lrccIdx2 lrccIdx1 (by decide) h0 h1 h2 rfl rfl rfl
    (fun i hi => by fin_cases i <;> first | exact False.elim (hi rfl) | exact ⟨_, rfl⟩)
    rfl rfl
    (fun i h1 h2 => by
      fin_cases i <;> first | exact False.elim (h1 rfl) | exact False.elim (h2 rfl) | rfl)

/-- Macro-step where `A_1` queries `A_2` (`lrccQ12`) and `A_2` resets to `.s2Init`. -/
theorem drpcfaLrcc_macro_q12 {s0 s0' s1 s2 s2' : LrccState}
    {t0 t0' t1 t1' t2 t2' : List Sym5}
    (h0 : (PCFAState.state s0' ∈ drpcfaLrcc.δ lrccIdx0 s0 .eps ∧ t0' = t0) ∨
      (PCFAState.state s0' ∈ drpcfaLrcc.δ lrccIdx0 s0 (.sym (headSym t0)) ∧
        t0' = advanceTape t0 .right))
    (h1 : (lrccQ12 ∈ drpcfaLrcc.δ lrccIdx1 s1 .eps ∧ t1' = t1) ∨
      (lrccQ12 ∈ drpcfaLrcc.δ lrccIdx1 s1 (.sym (headSym t1)) ∧
        t1' = advanceTape t1 .right))
    (h2 : (PCFAState.state s2' ∈ drpcfaLrcc.δ lrccIdx2 s2 .eps ∧ t2' = t2) ∨
      (PCFAState.state s2' ∈ drpcfaLrcc.δ lrccIdx2 s2 (.sym (headSym t2)) ∧
        t2' = advanceTape t2 .right)) :
    Relation.ReflTransGen (drpcfaLrcc.Step true)
      (mkLrccCfg s0 s1 s2 t0 t1 t2) (mkLrccCfg s0' s2' .s2Init t0' t1' t2') :=
  drpcfaLrcc_macro_aux (stgt := s2')
    { state := fun i => match i with
        | ⟨0, _⟩ => .state s0' | ⟨1, _⟩ => lrccQ12 | ⟨2, _⟩ => .state s2'
      tape := (mkLrccCfg s0' s2' .s2Init t0' t1' t2').tape }
    lrccIdx1 lrccIdx2 (by decide) h0 h1 h2 rfl rfl rfl
    (fun i hi => by fin_cases i <;> first | exact False.elim (hi rfl) | exact ⟨_, rfl⟩)
    rfl rfl
    (fun i h1 h2 => by
      fin_cases i <;> first | exact False.elim (h1 rfl) | exact False.elim (h2 rfl) | rfl)

/-- Non-accepting halting criterion when component `A_1` has no enabled transitions. -/
theorem drpcfaLrcc_halt_a1 {s0 s1 s2 : LrccState} {t0 t1 t2 : List Sym5}
    (hne2 : s2 ≠ .s2Accept)
    (he : drpcfaLrcc.δ lrccIdx1 s1 .eps = ∅)
    (hs : drpcfaLrcc.δ lrccIdx1 s1 (.sym (headSym t1)) = ∅) :
    (∀ c', ¬ drpcfaLrcc.Step true (mkLrccCfg s0 s1 s2 t0 t1 t2) c') ∧
    ¬ drpcfaLrcc.IsAcceptingConfig (mkLrccCfg s0 s1 s2 t0 t1 t2) := by
  constructor
  · intro c' hstep
    cases hstep with
    | comm hres _ _ =>
      rcases hres with ⟨_, hj⟩
      rw [PCFAConfig.isAnsweredTarget_iff] at hj
      rcases hj with ⟨_, m, _, hqm⟩
      fin_cases m <;> cases hqm
    | ordinary _ hord =>
      rcases hord lrccIdx1 with ⟨s', hs', h1 | h2⟩
      · cases PCFAState.state.inj hs'; rw [he] at h1; exact h1.1
      · cases PCFAState.state.inj hs'; simp only [mkLrccCfg] at h2; rw [hs] at h2; exact h2.1
  · intro hacc'
    rw [PCFA.isAcceptingConfig_iff] at hacc'
    rcases hacc'.2 with ⟨i, s, hsi, hsacc, _, _⟩
    fin_cases i
    · exact hsacc
    · exact hsacc
    · cases PCFAState.state.inj hsi; exact hne2 hsacc

/-- Non-accepting halting criterion when component `A_2` has no enabled transitions. -/
theorem drpcfaLrcc_halt_a2 {s0 s1 s2 : LrccState} {t0 t1 t2 : List Sym5}
    (hne2 : s2 ≠ .s2Accept)
    (he : drpcfaLrcc.δ lrccIdx2 s2 .eps = ∅)
    (hs : drpcfaLrcc.δ lrccIdx2 s2 (.sym (headSym t2)) = ∅) :
    (∀ c', ¬ drpcfaLrcc.Step true (mkLrccCfg s0 s1 s2 t0 t1 t2) c') ∧
    ¬ drpcfaLrcc.IsAcceptingConfig (mkLrccCfg s0 s1 s2 t0 t1 t2) := by
  constructor
  · intro c' hstep
    cases hstep with
    | comm hres _ _ =>
      rcases hres with ⟨_, hj⟩
      rw [PCFAConfig.isAnsweredTarget_iff] at hj
      rcases hj with ⟨_, m, _, hqm⟩
      fin_cases m <;> cases hqm
    | ordinary _ hord =>
      rcases hord lrccIdx2 with ⟨s', hs', h1 | h2⟩
      · cases PCFAState.state.inj hs'; rw [he] at h1; exact h1.1
      · cases PCFAState.state.inj hs'; simp only [mkLrccCfg] at h2; rw [hs] at h2; exact h2.1
  · intro hacc'
    rw [PCFA.isAcceptingConfig_iff] at hacc'
    rcases hacc'.2 with ⟨i, s, hsi, hsacc, _, _⟩
    fin_cases i
    · exact hsacc
    · exact hsacc
    · cases PCFAState.state.inj hsi; exact hne2 hsacc

end Theorem7Defs

end Papers.arxiv_2606_26684
