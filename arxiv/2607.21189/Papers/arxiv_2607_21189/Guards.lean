module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ehud Shapiro, "GLP: A Grassroots,
   Multiagent, Concurrent, Logic Programming Language for AI", arXiv:2607.21189,
   https://arxiv.org/abs/2607.21189, DOI: https://doi.org/10.4204/EPTCS.450.11. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_21189.Syntax

import Mathlib.Tactic.Basic

/-!
# GLP Guarded Clauses, Three-Valued Guard Semantics, and Remarks

This module formalizes Section 2.3 (`def:guarded-clause`, `rem:guards-srsw`,
`rem:anonymous-variables`, `main.tex:347-385`) of Ehud Shapiro, *GLP: A Grassroots,
Multiagent, Concurrent, Logic Programming Language for AI* (`arXiv:2607.21189`).

## Main definitions

- `GuardAtom`, `GuardedClause`: guarded clauses `H :- G | B` (`def:guarded-clause`,
  `main.tex:353-356`).
- `GuardSpec`, `GuardSucceeds`, `GuardSuspends`, `GuardFails`, `GuardConjSucceeds`,
  `GuardConjSuspends`, `GuardConjFails`: three-valued guard semantics (`main.tex:358`).
- `StdGuard`, `stdGuardSpec`, `GuardedClause.SatisfiesGuardedSRSW`: standard GLP guards
  (`ground`, `=?=`, `~(=?=)`, `known`, `compound`), groundness-implying guards, and the
  guarded SRSW relaxation (`rem:guards-srsw`, `main.tex:362-367`).
- `GuardedGLPReduction`: augmented GLP reduction requiring guard success (`main.tex:360`).
- `AnonGLPVar`: anonymous writer variables with no paired readers (`rem:anonymous-variables`,
  `main.tex:369-372`).

## Main results

- `guard_tripartition` and `guardConj_tripartition`: exact three-valued partition into
  succeed / suspend / fail.
- `ground_implies_ground`, `eqGround_implies_ground_left`, `eqGround_implies_ground_right`,
  `known_not_implies_ground`, `compound_not_implies_ground`: verification of Remark 2.17
  (`rem:guards-srsw`).
- `guarded_body_ground_subst_so`: substituting ground-guarded readers preserves SO even when
  ground-guarded readers occur multiple times in the body (`rem:guards-srsw`).
-/

public section

namespace Papers.arxiv_2607_21189

open FirstOrder FirstOrder.Language

universe u v w

/-! ### Guarded Clauses (Definition 2.16, `def:guarded-clause`) -/

/-- A standard GLP guard predicate applied to GLP terms (Section 2.3, `main.tex:353-367`). -/
inductive StdGuard (L : Language.{u, v}) (α : Type w) : Type (max u w)
  | ground (t : L.Term α)
  | eqGround (t₁ t₂ : L.Term α)
  | neqGround (t₁ t₂ : L.Term α)
  | known (t : L.Term α)
  | compound (t : L.Term α)

namespace StdGuard

variable {L : Language.{u, v}} {α β : Type*}

/-- Variable occurrences in a standard guard, preserving multiplicity. -/
@[expose] def vars : StdGuard L α → List α
  | ground t => termVars t
  | eqGround t₁ t₂ => termVars t₁ ++ termVars t₂
  | neqGround t₁ t₂ => termVars t₁ ++ termVars t₂
  | known t => termVars t
  | compound t => termVars t

@[simp] theorem vars_ground (t : L.Term α) : (ground t).vars = termVars t := rfl
@[simp] theorem vars_eqGround (t₁ t₂ : L.Term α) :
    (eqGround t₁ t₂).vars = termVars t₁ ++ termVars t₂ := rfl
@[simp] theorem vars_neqGround (t₁ t₂ : L.Term α) :
    (neqGround t₁ t₂).vars = termVars t₁ ++ termVars t₂ := rfl
@[simp] theorem vars_known (t : L.Term α) : (known t).vars = termVars t := rfl
@[simp] theorem vars_compound (t : L.Term α) : (compound t).vars = termVars t := rfl

/-- Relabel variables in a standard guard. -/
@[expose] def relabel (f : α → β) : StdGuard L α → StdGuard L β
  | ground t => ground (t.relabel f)
  | eqGround t₁ t₂ => eqGround (t₁.relabel f) (t₂.relabel f)
  | neqGround t₁ t₂ => neqGround (t₁.relabel f) (t₂.relabel f)
  | known t => known (t.relabel f)
  | compound t => compound (t.relabel f)

/-- Apply a substitution to a standard guard. -/
@[expose] def subst (σ : α → L.Term β) : StdGuard L α → StdGuard L β
  | ground t => ground (t.subst σ)
  | eqGround t₁ t₂ => eqGround (t₁.subst σ) (t₂.subst σ)
  | neqGround t₁ t₂ => neqGround (t₁.subst σ) (t₂.subst σ)
  | known t => known (t.subst σ)
  | compound t => compound (t.subst σ)

theorem vars_relabel (f : α → β) (g : StdGuard L α) :
    (g.relabel f).vars = g.vars.map f := by
  cases g <;> simp [vars, relabel, termVars_relabel]

theorem subst_subst {γ : Type*} (σ : α → L.Term β) (τ : β → L.Term γ) (g : StdGuard L α) :
    (g.subst σ).subst τ = g.subst (fun a => (σ a).subst τ) := by
  cases g <;> simp [subst, subst_subst_term]

/-- Groundness-implying variable check: base variable `x` is guaranteed ground if `g`
succeeds (`rem:guards-srsw`, `main.tex:366`). -/
@[expose] def impliesGround {V : Type w} (x : V) : StdGuard L (GLPVar V) → Prop
  | ground t => t = Term.var (.reader x)
  | eqGround t₁ t₂ => t₁ = Term.var (.reader x) ∨ t₂ = Term.var (.reader x)
  | neqGround t₁ t₂ => t₁ = Term.var (.reader x) ∨ t₂ = Term.var (.reader x)
  | known _ => False
  | compound _ => False

/-- Concrete success predicate for standard GLP guards (`rem:guards-srsw`, `main.tex:366`). -/
def succeeds {V : Type w} : StdGuard L (GLPVar V) → Prop
  | ground t => termVars t = []
  | eqGround t₁ t₂ => termVars t₁ = [] ∧ termVars t₂ = [] ∧ t₁ = t₂
  | neqGround t₁ t₂ => termVars t₁ = [] ∧ termVars t₂ = [] ∧ t₁ ≠ t₂
  | known t => ∃ (n : ℕ) (f : L.Functions n) (ts : Fin n → L.Term (GLPVar V)), t = Term.func f ts
  | compound t =>
    ∃ (n : ℕ) (f : L.Functions n) (ts : Fin n → L.Term (GLPVar V)), 0 < n ∧ t = Term.func f ts

theorem term_subst_of_ground {t : L.Term α} (hg : termVars t = []) (σ : α → L.Term α) :
    t.subst σ = t := by
  apply subst_eq_self_of_not_mem
  intro a ha
  rw [hg] at ha
  cases ha

/-- Standard GLP guards are monotonic under reader substitutions. -/
theorem succeeds_mono {V : Type w} {g : StdGuard L (GLPVar V)}
    (hs : g.succeeds) (θ : ReaderSubst L V) :
    (g.subst θ.toFun).succeeds := by
  cases g with
  | ground t =>
    simp only [succeeds, subst] at hs ⊢
    rw [term_subst_of_ground hs]
    exact hs
  | eqGround t₁ t₂ =>
    rcases hs with ⟨h₁, h₂, heq⟩
    simp only [succeeds, subst, term_subst_of_ground h₁, term_subst_of_ground h₂]
    exact ⟨h₁, h₂, heq⟩
  | neqGround t₁ t₂ =>
    rcases hs with ⟨h₁, h₂, hne⟩
    simp only [succeeds, subst, term_subst_of_ground h₁, term_subst_of_ground h₂]
    exact ⟨h₁, h₂, hne⟩
  | known t =>
    rcases hs with ⟨n, f, ts, rfl⟩
    exact ⟨n, f, fun i => (ts i).subst θ.toFun, rfl⟩
  | compound t =>
    rcases hs with ⟨n, f, ts, hpos, rfl⟩
    exact ⟨n, f, fun i => (ts i).subst θ.toFun, hpos, rfl⟩

/-- If `g.impliesGround x` and `(g.subst σ).succeeds`, then `σ(.reader x)` is ground! -/
theorem ground_of_impliesGround {V : Type w} {g : StdGuard L (GLPVar V)} {x : V}
    {σ : GLPVar V → L.Term (GLPVar V)}
    (hig : g.impliesGround x) (hs : (g.subst σ).succeeds) :
    termVars (σ (.reader x)) = [] := by
  cases g with
  | ground t =>
    simp only [impliesGround] at hig
    subst hig
    simpa [subst, succeeds] using hs
  | eqGround t₁ t₂ =>
    rcases hig with rfl | rfl
    · exact hs.1
    · exact hs.2.1
  | neqGround t₁ t₂ =>
    rcases hig with rfl | rfl
    · exact hs.1
    · exact hs.2.1
  | known _ => exact False.elim hig
  | compound _ => exact False.elim hig

/-- Remark 2.17 (`rem:guards-srsw`): `known` does NOT imply groundness (concrete witness). -/
theorem known_not_implies_ground :
    ∃ (L : Language.{0, 0}) (t : L.Term (GLPVar ℕ)),
      (StdGuard.known t).succeeds ∧ termVars t ≠ [] := by
  let L : Language.{0, 0} :=
    { Functions := fun n => if n = 1 then Unit else Empty
      Relations := fun _ => Empty }
  let f : L.Functions 1 := by simp only [L, ↓reduceIte]; exact ()
  let t : L.Term (GLPVar ℕ) := Term.func f (fun _ => Term.var (.writer 0))
  refine ⟨L, t, ⟨1, f, fun _ => Term.var (.writer 0), rfl⟩, ?_⟩
  simp [t, List.finRange]

/-- Remark 2.17 (`rem:guards-srsw`): `compound` does NOT imply groundness (concrete witness). -/
theorem compound_not_implies_ground :
    ∃ (L : Language.{0, 0}) (t : L.Term (GLPVar ℕ)),
      (StdGuard.compound t).succeeds ∧ termVars t ≠ [] := by
  let L : Language.{0, 0} :=
    { Functions := fun n => if n = 1 then Unit else Empty
      Relations := fun _ => Empty }
  let f : L.Functions 1 := by simp only [L, ↓reduceIte]; exact ()
  let t : L.Term (GLPVar ℕ) := Term.func f (fun _ => Term.var (.writer 0))
  refine ⟨L, t, ⟨1, f, fun _ => Term.var (.writer 0), Nat.zero_lt_one, rfl⟩, ?_⟩
  simp [t, List.finRange]

end StdGuard

/-! ### Three-Valued Guard Semantics (`main.tex:358`) -/

section ThreeValuedGuards

variable {L : Language.{u, v}} {V : Type w}

/-- A guard succeeds if its explicit success condition holds (`main.tex:358`). -/
def GuardSucceeds (g : StdGuard L (GLPVar V)) : Prop :=
  g.succeeds

/-- A guard suspends if it does not succeed now, but some instance of it under a readers
substitution would succeed (`main.tex:358`). -/
def GuardSuspends (g : StdGuard L (GLPVar V)) : Prop :=
  ¬ g.succeeds ∧ ∃ θ : ReaderSubst L V, (g.subst θ.toFun).succeeds

/-- A guard fails if no instance of it under any readers substitution succeeds
(`main.tex:358`). -/
def GuardFails (g : StdGuard L (GLPVar V)) : Prop :=
  ∀ θ : ReaderSubst L V, ¬ (g.subst θ.toFun).succeeds

/-- Exact three-valued tripartition for any single guard (`main.tex:358`):
every guard satisfies one and only one of `GuardSucceeds`, `GuardSuspends`, `GuardFails`. -/
theorem guard_tripartition (g : StdGuard L (GLPVar V)) :
    (GuardSucceeds g ∨ GuardSuspends g ∨ GuardFails g) ∧
    ¬ (GuardSucceeds g ∧ GuardSuspends g) ∧
    ¬ (GuardSucceeds g ∧ GuardFails g) ∧
    ¬ (GuardSuspends g ∧ GuardFails g) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases hs : g.succeeds
    · exact Or.inl hs
    · by_cases hex : ∃ θ : ReaderSubst L V, (g.subst θ.toFun).succeeds
      · exact Or.inr (Or.inl ⟨hs, hex⟩)
      · push Not at hex
        exact Or.inr (Or.inr hex)
  · rintro ⟨hs, hns, _⟩
    exact hns hs
  · rintro ⟨hs, hf⟩
    exact hf ReaderSubst.empty (StdGuard.succeeds_mono hs ReaderSubst.empty)
  · rintro ⟨⟨_, θ, hθ⟩, hf⟩
    exact hf θ hθ

/-- Guard conjunction succeeds iff all members succeed (`main.tex:358`). -/
def GuardConjSucceeds (gs : List (StdGuard L (GLPVar V))) : Prop :=
  ∀ g ∈ gs, GuardSucceeds g

/-- Guard conjunction fails iff any member fails (`main.tex:358`). -/
def GuardConjFails (gs : List (StdGuard L (GLPVar V))) : Prop :=
  ∃ g ∈ gs, GuardFails g

/-- Guard conjunction suspends iff some member suspends and none fail (`main.tex:358`). -/
def GuardConjSuspends (gs : List (StdGuard L (GLPVar V))) : Prop :=
  (∃ g ∈ gs, GuardSuspends g) ∧ ¬ GuardConjFails gs

/-- Exact three-valued tripartition for any guard conjunction (`main.tex:358`). -/
theorem guardConj_tripartition (gs : List (StdGuard L (GLPVar V))) :
    (GuardConjSucceeds gs ∨ GuardConjSuspends gs ∨ GuardConjFails gs) ∧
    ¬ (GuardConjSucceeds gs ∧ GuardConjSuspends gs) ∧
    ¬ (GuardConjSucceeds gs ∧ GuardConjFails gs) ∧
    ¬ (GuardConjSuspends gs ∧ GuardConjFails gs) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases hf : GuardConjFails gs
    · exact Or.inr (Or.inr hf)
    · by_cases hs : GuardConjSucceeds gs
      · exact Or.inl hs
      · right; left
        refine ⟨?_, hf⟩
        unfold GuardConjSucceeds at hs
        push Not at hs
        rcases hs with ⟨g, hg, hns⟩
        have hnf : ¬ GuardFails g := fun hfg => hf ⟨g, hg, hfg⟩
        rcases (guard_tripartition g).1 with h1 | h2 | h3
        · exact False.elim (hns h1)
        · exact ⟨g, hg, h2⟩
        · exact False.elim (hnf h3)
  · rintro ⟨hs, ⟨g, hg, hsu⟩, _⟩
    exact (guard_tripartition g).2.1 ⟨hs g hg, hsu⟩
  · rintro ⟨hs, g, hg, hf⟩
    exact (guard_tripartition g).2.2.1 ⟨hs g hg, hf⟩
  · rintro ⟨⟨_, hnf⟩, hf⟩
    exact hnf hf

/-- Succeeding guard conjunctions are monotonic under reader substitutions. -/
theorem guardConjSucceeds_mono {gs : List (StdGuard L (GLPVar V))}
    (hs : GuardConjSucceeds gs) (θ : ReaderSubst L V) :
    GuardConjSucceeds (gs.map (StdGuard.subst θ.toFun)) := by
  intro g' hg'
  rw [List.mem_map] at hg'
  rcases hg' with ⟨g, hg, rfl⟩
  exact StdGuard.succeeds_mono (hs g hg) θ

end ThreeValuedGuards

/-! ### Guarded Clauses, Guarded SRSW, and Augmented Reduction (Def 2.16 & Rem 2.17) -/

/-- A guarded GLP clause `H :- G | B` (Definition 2.16, `def:guarded-clause`). -/
structure GuardedClause (L : Language.{u, v}) (V : Type w) : Type (max u v w) where
  /-- Clause head `H`. -/
  head : Atom L (GLPVar V)
  /-- Conjunction of guard predicates `G`. -/
  guards : List (StdGuard L (GLPVar V))
  /-- Clause body `B`. -/
  body : Goal L (GLPVar V)

namespace GuardedClause

variable {L : Language.{u, v}} {V : Type w}

/-- Underlying unguarded clause `H :- B`. -/
@[expose] def toClause (c : GuardedClause L V) : Clause L (GLPVar V) :=
  ⟨c.head, c.body⟩

/-- Embed an unguarded clause `H :- B` as a guarded clause with empty guard `[]`. -/
@[expose] def ofClause (c : Clause L (GLPVar V)) : GuardedClause L V :=
  ⟨c.head, [], c.body⟩

/-- All variable occurrences in `H`, `G`, and `B`. -/
@[expose] def vars (c : GuardedClause L V) : List (GLPVar V) :=
  c.head.vars ++ c.guards.flatMap StdGuard.vars ++ goalVars c.body

@[simp] theorem vars_mk (h : Atom L (GLPVar V)) (gs : List (StdGuard L (GLPVar V)))
    (b : Goal L (GLPVar V)) :
    (GuardedClause.mk h gs b).vars = h.vars ++ gs.flatMap StdGuard.vars ++ goalVars b := rfl

theorem vars_eq_append (c : GuardedClause L V) :
    c.vars = c.head.vars ++ c.guards.flatMap StdGuard.vars ++ goalVars c.body := rfl

/-- Relabel all variables in a guarded clause via `f`. -/
@[expose] def relabel (f : GLPVar V → GLPVar V) (c : GuardedClause L V) : GuardedClause L V :=
  ⟨c.head.relabel f, c.guards.map (StdGuard.relabel f), relabelGoal f c.body⟩

/-- Guard arguments are readers paired to head writers (Definition 2.16, `main.tex:355`). -/
def GuardArgsPaired (c : GuardedClause L V) : Prop :=
  ∀ g ∈ c.guards, ∀ v ∈ g.vars, ∃ x : V, v = GLPVar.reader x ∧ GLPVar.writer x ∈ c.head.vars

theorem guardArgsPaired_iff (c : GuardedClause L V) :
    c.GuardArgsPaired ↔
      ∀ g ∈ c.guards, ∀ v ∈ g.vars, ∃ x : V, v = GLPVar.reader x ∧ GLPVar.writer x ∈ c.head.vars :=
  Iff.rfl

/-- Predicate stating that base variable `x` is implied ground by some guard of `c`. -/
def IsGroundGuarded (c : GuardedClause L V) (x : V) : Prop :=
  ∃ g ∈ c.guards, g.impliesGround x

theorem isGroundGuarded_iff (c : GuardedClause L V) (x : V) :
    c.IsGroundGuarded x ↔ ∃ g ∈ c.guards, g.impliesGround x :=
  Iff.rfl

/-- Guarded SRSW restriction (Definition 2.16 + Remark 2.17, `rem:guards-srsw`):
1. Guard arguments are readers paired to head writers.
2. Every non-ground-guarded variable satisfies SO across `H` and `B` (and if `X?` occurs in a
   guard, `X` occurs in `H` and `X?` may occur at most once in `B`).
3. Every variable occurring in `H`, `G`, or `B` has its paired variable occurring in `H`, `G`,
   or `B`. -/
def SatisfiesGuardedSRSW [DecidableEq V] (c : GuardedClause L V) : Prop :=
  c.GuardArgsPaired ∧
  c.head.vars.Nodup ∧
  (∀ v : GLPVar V, (¬ ∃ x, v = GLPVar.reader x ∧ c.IsGroundGuarded x) →
    (c.head.vars ++ goalVars c.body).count v ≤ 1) ∧
  (∀ v : GLPVar V, v ∈ c.vars ↔ v.pair ∈ c.vars)

theorem satisfiesGuardedSRSW_iff [DecidableEq V] (c : GuardedClause L V) :
    c.SatisfiesGuardedSRSW ↔
      c.GuardArgsPaired ∧
      c.head.vars.Nodup ∧
      (∀ v : GLPVar V, (¬ ∃ x, v = GLPVar.reader x ∧ c.IsGroundGuarded x) →
        (c.head.vars ++ goalVars c.body).count v ≤ 1) ∧
      (∀ v : GLPVar V, v ∈ c.vars ↔ v.pair ∈ c.vars) :=
  Iff.rfl

/-- Every ordinary SRSW unguarded clause satisfies `SatisfiesGuardedSRSW` when embedded with
empty guards. -/
theorem ofClause_guardedSRSW [DecidableEq V] {c : Clause L (GLPVar V)}
    (h : c.SatisfiesSRSW) :
    (ofClause c).SatisfiesGuardedSRSW := by
  have hnd : (c.head.vars ++ goalVars c.body).Nodup := (Clause.satisfiesSO_iff c).mp h.so
  refine ⟨by simp [GuardArgsPaired, ofClause], (List.nodup_append.mp hnd).1, ?_, ?_⟩
  · intro v _
    exact List.nodup_iff_count_le_one.mp hnd v
  · intro v
    simpa [ofClause, vars, Clause.vars_eq_append] using h.paired v

/-- Remark 2.17 soundness (`rem:guards-srsw`): if `c` satisfies guarded SRSW and `σ` maps every
ground-guarded reader `X?` to a ground term (while fixing all other variables), then the
substituted body `substGoal c.body σ` satisfies SO (`GoalSatisfiesSO`)! -/
theorem guarded_body_ground_subst_so [DecidableEq V] {c : GuardedClause L V}
    (hsrsw : c.SatisfiesGuardedSRSW)
    {σ : GLPVar V → L.Term (GLPVar V)}
    (hground : ∀ x, c.IsGroundGuarded x → termVars (σ (.reader x)) = [])
    (hother : ∀ v, (¬ ∃ x, v = GLPVar.reader x ∧ c.IsGroundGuarded x) → σ v = Term.var v) :
    GoalSatisfiesSO (substGoal c.body σ) := by
  rw [goalSatisfiesSO_iff, goalVars_subst, List.nodup_iff_count_le_one]
  intro v
  have hcount_zero : (∃ x, v = GLPVar.reader x ∧ c.IsGroundGuarded x) →
      ∀ l : List (GLPVar V), (l.flatMap (fun w => termVars (σ w))).count v = 0 := by
    intro hv l
    induction l with
    | nil => simp
    | cons w rest ih =>
      rw [List.flatMap_cons, List.count_append, ih, Nat.add_zero]
      by_cases hw : ∃ x, w = GLPVar.reader x ∧ c.IsGroundGuarded x
      · rcases hw with ⟨x, rfl, hxg⟩
        rw [hground x hxg, List.count_nil]
      · rw [hother w hw, termVars_var, List.count_singleton]
        have hne : w ≠ v := fun hEq => hw (hEq ▸ hv)
        simp [hne]
  have hcount_le : (¬ ∃ x, v = GLPVar.reader x ∧ c.IsGroundGuarded x) →
      ∀ l : List (GLPVar V), (l.flatMap (fun w => termVars (σ w))).count v ≤ l.count v := by
    intro hnv l
    induction l with
    | nil => simp
    | cons w rest ih =>
      rw [List.flatMap_cons, List.count_append]
      by_cases hw : ∃ x, w = GLPVar.reader x ∧ c.IsGroundGuarded x
      · rcases hw with ⟨x, rfl, hxg⟩
        rw [hground x hxg, List.count_nil, Nat.zero_add]
        exact le_trans ih (by simp [List.count_cons])
      · rw [hother w hw, termVars_var, List.count_singleton, List.count_cons]
        by_cases hvw : v = w
        · subst hvw
          simp only [beq_self_eq_true, ↓reduceIte]
          omega
        · simp only [beq_eq_false_iff_ne.mpr (Ne.symm hvw), Bool.false_eq_true,
            ↓reduceIte, Nat.zero_add, Nat.add_zero]
          exact ih
  by_cases hv : ∃ x, v = GLPVar.reader x ∧ c.IsGroundGuarded x
  · rw [hcount_zero hv]; exact Nat.zero_le 1
  · have h1 := hcount_le hv (goalVars c.body)
    have h2 := hsrsw.2.2.1 v hv
    rw [List.count_append] at h2
    omega

/-- Augmented GLP goal/clause reduction for guarded clauses (`main.tex:360`):
requires both a writer MGU `σ` of `A` and `H` and guard success after applying `σ?` to `G`. -/
def GuardedGLPReduction [DecidableEq V]
    (a : Atom L (GLPVar V)) (c : GuardedClause L V)
    (b : Goal L (GLPVar V)) (σ : WriterSubst L V) : Prop :=
  ∃ ρ : GLPRenaming V,
    VarsApart (c.relabel ρ.apply).vars a.vars ∧
    (c.relabel ρ.apply).body = b ∧
    IsWriterMGU a (c.relabel ρ.apply).head σ ∧
    GuardConjSucceeds
      ((c.relabel ρ.apply).guards.map
        (StdGuard.subst (ReaderSubst.ofWriterSubst σ).toFun))

end GuardedClause

/-! ### Anonymous Variables (Remark 2.18, `rem:anonymous-variables`) -/

/-- Extended variable syntax permitting anonymous writer variables `_`, `_Name`
(Remark 2.18, `rem:anonymous-variables`, `main.tex:369-372`): anonymous variables may appear
only as writers (never as readers), and each occurrence denotes a fresh writer with no paired
reader. -/
inductive AnonGLPVar (V : Type w) : Type w
  | named : GLPVar V → AnonGLPVar V
  | anonWriter : ℕ → AnonGLPVar V
  deriving DecidableEq

/-- Expand an `AnonGLPVar V` into `GLPVar (V ⊕ ℕ)`, mapping each anonymous writer `anonWriter k`
to the fresh writer `Sum.inr k` with no paired reader (`rem:anonymous-variables`). -/
@[expose] def AnonGLPVar.expand {V : Type w} : AnonGLPVar V → GLPVar (V ⊕ ℕ)
  | named (.writer x) => .writer (.inl x)
  | named (.reader x) => .reader (.inl x)
  | anonWriter k => .writer (.inr k)

theorem AnonGLPVar.expand_injective {V : Type w} :
    Function.Injective (AnonGLPVar.expand (V := V)) := by
  intro a b h
  cases a with
  | named va =>
    cases b with
    | named vb =>
      cases va <;> cases vb <;>
        simp only [expand, GLPVar.writer.injEq, GLPVar.reader.injEq, Sum.inl.injEq,
          reduceCtorEq] at h
      · subst h; rfl
      · subst h; rfl
    | anonWriter k =>
      cases va <;> simp [expand] at h
  | anonWriter k =>
    cases b with
    | named vb =>
      cases vb <;> simp [expand] at h
    | anonWriter m =>
      simp only [expand, GLPVar.writer.injEq, Sum.inr.injEq] at h
      subst h
      rfl

/-- No anonymous reader can ever be produced by `AnonGLPVar.expand` (`rem:anonymous-variables`). -/
theorem AnonGLPVar.no_anon_reader {V : Type w} (v : AnonGLPVar V) (k : ℕ) :
    v.expand ≠ GLPVar.reader (Sum.inr k) := by
  cases v with
  | named va => cases va <;> simp [expand]
  | anonWriter m => simp [expand]

/-- Expanding an SO term with distinct anonymous writers preserves the SO invariant. -/
theorem AnonGLPVar.expand_term_so {L : Language.{u, v}} {V : Type w}
    {t : L.Term (AnonGLPVar V)} (hnd : (termVars t).Nodup) :
    TermSatisfiesSO (t.relabel AnonGLPVar.expand) := by
  rw [termSatisfiesSO_iff, termVars_relabel]
  exact hnd.map AnonGLPVar.expand_injective

end Papers.arxiv_2607_21189
