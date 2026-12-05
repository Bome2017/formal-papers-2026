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

public import Mathlib.ModelTheory.Syntax
public import Mathlib.ModelTheory.Semantics
public import Mathlib.Data.List.Nodup

import Mathlib.Data.Finset.Basic
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Basic

/-!
# GLP Syntax, Substitutions, Renamings, and Writer MGU

This module formalizes Section 2.1 and the substitution/matching machinery of Section 2.2 of
Ehud Shapiro, *GLP: A Grassroots, Multiagent, Concurrent, Logic Programming Language for AI*
(`arXiv:2607.21189`).

## Main definitions

- `GLPVar`: writer/reader variable pairs (`def:glp-variables`, `main.tex:213-216`).
- `Atom`, `Goal`, `Clause`, `GLPProgram`: first-order GLP unit goals, goals, clauses,
  the Single-Occurrence (SO) invariant (`def:so-invariant`, `main.tex:219-222`), and the
  Single-Reader/Single-Writer (SRSW) restriction (`def:glp-program`, `main.tex:224-229`).
- `LogicalConsequence`: genuine Tarski first-order logical consequence via
  `FirstOrder.Language.Formula.Realize` (`Mathlib.ModelTheory.Semantics`).
- `WriterSubst`, `ReaderSubst`, `HasPairCompletion`: GLP writer/reader assignments,
  substitutions, counterparts `σ?` and `τ!`, composition, and pair completion
  (`def:writers-assignment`, `main.tex:263-266`).
- `GLPRenaming`, `HasVarInCommon`, `RenamesApart`: GLP renamings and renaming apart
  (`def:glp-renaming`, `main.tex:268-271`).
- `IsWriterMGU`, `GLPReduction`: writer most general unifier (`def:writer-mgu`,
  `main.tex:273-276`), term-matching traversal (`main.tex:344`), and GLP
  goal/clause reduction (`def:glp-reduction`, `main.tex:278-281`).
-/

public section

namespace Papers.arxiv_2607_21189

open FirstOrder FirstOrder.Language

universe u v w

/-! ### GLP Variables (Definition 2.1, `def:glp-variables`) -/

/-- A GLP variable over a base type of LP variables `V` is either a writer `X` or its paired
reader `X?` (Definition 2.1, `def:glp-variables`). -/
inductive GLPVar (V : Type w) : Type w
  | writer : V → GLPVar V
  | reader : V → GLPVar V
  deriving DecidableEq, Repr

namespace GLPVar

variable {V : Type w}

/-- The underlying LP variable (writer base) of a GLP variable. Applying `base` implements
the `/?` operator replacing every reader `X?` by its paired writer `X`. -/
@[expose] def base : GLPVar V → V
  | writer x => x
  | reader x => x

/-- The paired variable of a GLP variable (`X ↔ X?`). -/
@[expose] def pair : GLPVar V → GLPVar V
  | writer x => reader x
  | reader x => writer x

/-- Predicate testing whether a GLP variable is a writer. -/
@[expose] def isWriter : GLPVar V → Bool
  | writer _ => true
  | reader _ => false

/-- Predicate testing whether a GLP variable is a reader. -/
@[expose] def isReader : GLPVar V → Bool
  | writer _ => false
  | reader _ => true

@[simp] theorem base_writer (x : V) : (writer x).base = x := rfl
@[simp] theorem base_reader (x : V) : (reader x).base = x := rfl
@[simp] theorem pair_writer (x : V) : (writer x).pair = reader x := rfl
@[simp] theorem pair_reader (x : V) : (reader x).pair = writer x := rfl
@[simp] theorem isWriter_writer (x : V) : (writer x).isWriter = true := rfl
@[simp] theorem isWriter_reader (x : V) : (reader x).isWriter = false := rfl
@[simp] theorem isReader_writer (x : V) : (writer x).isReader = false := rfl
@[simp] theorem isReader_reader (x : V) : (reader x).isReader = true := rfl

@[simp] theorem pair_pair (v : GLPVar V) : v.pair.pair = v := by
  cases v <;> rfl

@[simp] theorem base_pair (v : GLPVar V) : v.pair.base = v.base := by
  cases v <;> rfl

theorem pair_ne_self (v : GLPVar V) : v.pair ≠ v := by
  cases v <;> simp

theorem pair_injective : Function.Injective (pair (V := V)) := by
  intro a b h
  have := congrArg pair h
  simpa using this

end GLPVar

/-! ### Terms, Variable Occurrences, and the SO Invariant (Definition 2.2) -/

section Terms

variable {L : Language.{u, v}} {α β γ : Type*}

/-- Predicate testing whether a GLP term is a bare writer variable (`T ∈ V`). -/
@[expose] def isWriterTerm {V : Type w} : L.Term (GLPVar V) → Bool
  | Term.var (.writer _) => true
  | _ => false

@[simp] theorem isWriterTerm_writer {V : Type w} (x : V) :
    isWriterTerm (L := L) (Term.var (GLPVar.writer x)) = true := rfl

@[simp] theorem isWriterTerm_reader {V : Type w} (x : V) :
    isWriterTerm (L := L) (Term.var (GLPVar.reader x)) = false := rfl

@[simp] theorem isWriterTerm_func {V : Type w} {n : ℕ} (f : L.Functions n)
    (ts : Fin n → L.Term (GLPVar V)) :
    isWriterTerm (Term.func f ts) = false := rfl

/-- Ordered list of all variable occurrences in a first-order term, preserving multiplicity. -/
@[expose] def termVars : L.Term α → List α
  | Term.var a => [a]
  | Term.func _ ts => (List.finRange _).flatMap (fun i => termVars (ts i))

@[simp] theorem termVars_var (a : α) : termVars (L := L) (Term.var a) = [a] := rfl

@[simp] theorem termVars_func {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term α) :
    termVars (Term.func f ts) = (List.finRange n).flatMap (fun i => termVars (ts i)) := rfl

theorem mem_termVars_func {n : ℕ} {f : L.Functions n} {ts : Fin n → L.Term α} {a : α} :
    a ∈ termVars (Term.func f ts) ↔ ∃ i : Fin n, a ∈ termVars (ts i) := by
  simp [termVars]

theorem termVars_relabel (g : α → β) (t : L.Term α) :
    termVars (t.relabel g) = (termVars t).map g := by
  induction t with
  | var a => rfl
  | func f ts ih =>
    simp [termVars, List.map_flatMap, ih]

theorem termVars_subst (t : L.Term α) (σ : α → L.Term β) :
    termVars (t.subst σ) = (termVars t).flatMap (fun a => termVars (σ a)) := by
  induction t with
  | var a => simp [termVars]
  | func f ts ih =>
    simp [termVars, List.flatMap_assoc, ih]

theorem subst_id_term (t : L.Term α) : t.subst Term.var = t := by
  induction t with
  | var a => rfl
  | func f ts ih =>
    simp only [Term.subst]
    congr 1
    funext i
    exact ih i

theorem subst_subst_term (t : L.Term α) (σ : α → L.Term β) (τ : β → L.Term γ) :
    (t.subst σ).subst τ = t.subst (fun a => (σ a).subst τ) := by
  induction t with
  | var a => rfl
  | func f ts ih =>
    simp only [Term.subst]
    congr 1
    funext i
    exact ih i

theorem subst_congr_term {t : L.Term α} {σ τ : α → L.Term β}
    (h : ∀ a ∈ termVars t, σ a = τ a) : t.subst σ = t.subst τ := by
  induction t with
  | var a => exact h a (by simp)
  | func f ts ih =>
    simp only [Term.subst]
    congr 1
    funext i
    exact ih i (fun a ha => h a (mem_termVars_func.mpr ⟨i, ha⟩))

theorem subst_eq_self_of_not_mem {t : L.Term α} {σ : α → L.Term α}
    (h : ∀ a ∈ termVars t, σ a = Term.var a) : t.subst σ = t := by
  simpa [subst_id_term] using subst_congr_term (τ := Term.var) h

theorem relabel_eq_subst (g : α → β) (t : L.Term α) :
    t.relabel g = t.subst (fun a => Term.var (g a)) := by
  induction t with
  | var a => rfl
  | func f ts ih =>
    simp only [Term.relabel, Term.subst]
    congr 1
    funext i
    exact ih i

/-- The `/?` operator on GLP terms, replacing every reader `X?` by its paired writer `X`. -/
@[expose] def eraseReadersTerm {V : Type w} (t : L.Term (GLPVar V)) : L.Term V :=
  t.relabel GLPVar.base

@[simp] theorem eraseReadersTerm_var {V : Type w} (v : GLPVar V) :
    eraseReadersTerm (L := L) (Term.var v) = Term.var v.base := rfl

@[simp] theorem eraseReadersTerm_func {V : Type w} {n : ℕ} (f : L.Functions n)
    (ts : Fin n → L.Term (GLPVar V)) :
    eraseReadersTerm (Term.func f ts) = Term.func f (fun i => eraseReadersTerm (ts i)) := rfl

theorem eraseReadersTerm_eq_relabel {V : Type w} (t : L.Term (GLPVar V)) :
    eraseReadersTerm t = t.relabel GLPVar.base := rfl

/-- A GLP term satisfies the Single-Occurrence (SO) invariant if every variable occurs in it
at most once (Definition 2.2, `def:so-invariant`). -/
def TermSatisfiesSO {V : Type w} (t : L.Term (GLPVar V)) : Prop :=
  (termVars t).Nodup

theorem termSatisfiesSO_iff {V : Type w} (t : L.Term (GLPVar V)) :
    TermSatisfiesSO t ↔ (termVars t).Nodup := Iff.rfl

end Terms

/-! ### Unit Goals (Atoms), Goals, Clauses, and GLP Programs (Definition 2.3) -/

/-- A first-order unit goal (atomic formula) `p(t₁, ..., tₙ)` over language `L` and
variables `α`. -/
structure Atom (L : Language.{u, v}) (α : Type w) : Type (max u v w) where
  /-- Predicate arity. -/
  arity : ℕ
  /-- Predicate symbol. -/
  rel : L.Relations arity
  /-- Argument terms. -/
  args : Fin arity → L.Term α

namespace Atom

variable {L : Language.{u, v}} {α β γ : Type*}

/-- Ordered list of all variable occurrences in an atom, preserving multiplicity. -/
@[expose] def vars (a : Atom L α) : List α :=
  (List.finRange a.arity).flatMap (fun i => termVars (a.args i))

@[simp] theorem vars_mk {n : ℕ} (r : L.Relations n) (args : Fin n → L.Term α) :
    (Atom.mk n r args).vars = (List.finRange n).flatMap (fun i => termVars (args i)) := rfl

/-- Apply a variable relabeling to an atom. -/
@[expose, simps] def relabel (g : α → β) (a : Atom L α) : Atom L β :=
  ⟨a.arity, a.rel, fun i => (a.args i).relabel g⟩

@[simp] theorem relabel_mk (g : α → β) {n : ℕ} (r : L.Relations n) (args : Fin n → L.Term α) :
    (Atom.mk n r args).relabel g = Atom.mk n r (fun i => (args i).relabel g) := rfl

/-- Apply a substitution to an atom. -/
@[expose, simps] def subst (a : Atom L α) (σ : α → L.Term β) : Atom L β :=
  ⟨a.arity, a.rel, fun i => (a.args i).subst σ⟩

@[simp] theorem subst_mk {n : ℕ} (r : L.Relations n) (args : Fin n → L.Term α)
    (σ : α → L.Term β) :
    (Atom.mk n r args).subst σ = Atom.mk n r (fun i => (args i).subst σ) := rfl

/-- Replace every reader `X?` in a GLP atom by its paired writer `X` (`/?`). -/
@[expose] def eraseReaders {V : Type w} (a : Atom L (GLPVar V)) : Atom L V :=
  a.relabel GLPVar.base

theorem eraseReaders_eq_relabel {V : Type w} (a : Atom L (GLPVar V)) :
    a.eraseReaders = a.relabel GLPVar.base := rfl

@[simp] theorem eraseReaders_arity {V : Type w} (a : Atom L (GLPVar V)) :
    a.eraseReaders.arity = a.arity := rfl

@[simp] theorem eraseReaders_rel {V : Type w} (a : Atom L (GLPVar V)) :
    a.eraseReaders.rel = a.rel := rfl

@[simp] theorem eraseReaders_args {V : Type w} (a : Atom L (GLPVar V)) (i : Fin a.arity) :
    a.eraseReaders.args i = eraseReadersTerm (a.args i) := rfl

@[simp] theorem eraseReaders_mk {V : Type w} {n : ℕ} (r : L.Relations n)
    (args : Fin n → L.Term (GLPVar V)) :
    (Atom.mk n r args).eraseReaders = Atom.mk n r (fun i => eraseReadersTerm (args i)) := rfl

theorem eraseReaders_relabel {V : Type w} (f : α → GLPVar V) (a : Atom L α) :
    (a.relabel f).eraseReaders = a.relabel (GLPVar.base ∘ f) := by
  cases a with
  | mk n r args =>
    simp only [relabel_mk, eraseReaders_mk, eraseReadersTerm_eq_relabel, mk.injEq, heq_eq_eq,
      true_and]
    funext i
    exact Term.relabel_relabel f GLPVar.base (args i)

/-- Embed an atom into `FirstOrder.Language.Formula`. -/
@[expose] def toFormula (a : Atom L α) : L.Formula α :=
  BoundedFormula.rel a.rel (fun i => (a.args i).relabel Sum.inl)

/-- Tarski semantics of an atom in an `L`-structure `M` under valuation `ρ`. -/
def Realize {M : Type*} [L.Structure M] (ρ : α → M) (a : Atom L α) : Prop :=
  Structure.RelMap a.rel (fun i => (a.args i).realize ρ)

theorem realize_iff_toFormula {M : Type*} [L.Structure M] (ρ : α → M) (a : Atom L α) :
    a.Realize ρ ↔ a.toFormula.Realize ρ := by
  simp [Realize, toFormula, Formula.Realize, BoundedFormula.Realize]

theorem realize_subst {M : Type*} [L.Structure M] (ρ : β → M) (a : Atom L α)
    (σ : α → L.Term β) :
    (a.subst σ).Realize ρ ↔ a.Realize (fun x => (σ x).realize ρ) := by
  simp [Realize, subst, Term.realize_subst]

theorem realize_relabel {M : Type*} [L.Structure M] (ρ : β → M) (g : α → β) (a : Atom L α) :
    (a.relabel g).Realize ρ ↔ a.Realize (ρ ∘ g) := by
  simp [Realize, relabel, Term.realize_relabel]

theorem mem_vars {a : Atom L α} {x : α} :
    x ∈ a.vars ↔ ∃ i : Fin a.arity, x ∈ termVars (a.args i) := by
  simp [vars]

theorem vars_relabel (g : α → β) (a : Atom L α) :
    (a.relabel g).vars = a.vars.map g := by
  simp [vars, relabel, List.map_flatMap, termVars_relabel]

theorem vars_subst (a : Atom L α) (σ : α → L.Term β) :
    (a.subst σ).vars = a.vars.flatMap (fun x => termVars (σ x)) := by
  simp [vars, subst, List.flatMap_assoc, termVars_subst]

@[simp] theorem subst_id (a : Atom L α) : a.subst Term.var = a := by
  cases a with
  | mk n r args =>
    simp only [subst, mk.injEq, heq_eq_eq, true_and]
    funext i
    exact subst_id_term (args i)

theorem subst_subst (a : Atom L α) (σ : α → L.Term β) (τ : β → L.Term γ) :
    (a.subst σ).subst τ = a.subst (fun x => (σ x).subst τ) := by
  cases a with
  | mk n r args =>
    simp only [subst, mk.injEq, heq_eq_eq, true_and]
    funext i
    exact subst_subst_term (args i) σ τ

theorem subst_congr {a : Atom L α} {σ τ : α → L.Term β}
    (h : ∀ x ∈ a.vars, σ x = τ x) : a.subst σ = a.subst τ := by
  cases a with
  | mk n r args =>
    simp only [subst, mk.injEq, heq_eq_eq, true_and]
    funext i
    exact subst_congr_term (fun x hx => h x (mem_vars.mpr ⟨i, hx⟩))

theorem subst_eq_self_of_not_mem {a : Atom L α} {σ : α → L.Term α}
    (h : ∀ x ∈ a.vars, σ x = Term.var x) : a.subst σ = a := by
  simpa [subst_id] using subst_congr (τ := Term.var) h

theorem relabel_eq_subst (g : α → β) (a : Atom L α) :
    a.relabel g = a.subst (fun x => Term.var (g x)) := by
  cases a with
  | mk n r args =>
    simp only [relabel, subst, mk.injEq, heq_eq_eq, true_and]
    funext i
    exact _root_.Papers.arxiv_2607_21189.relabel_eq_subst g (args i)

@[simp] theorem relabel_id (a : Atom L α) : a.relabel id = a := by
  cases a with
  | mk n r args =>
    simp only [relabel, mk.injEq, heq_eq_eq, true_and]
    funext i
    exact Term.relabel_id (args i)

theorem relabel_relabel (g : α → β) (h : β → γ) (a : Atom L α) :
    (a.relabel g).relabel h = a.relabel (h ∘ g) := by
  cases a with
  | mk n r args =>
    simp only [relabel, mk.injEq, heq_eq_eq, true_and]
    funext i
    exact Term.relabel_relabel g h (args i)

/-- Single-Occurrence invariant on a unit goal (Definition 2.2). -/
def SatisfiesSO {V : Type w} (a : Atom L (GLPVar V)) : Prop :=
  a.vars.Nodup

end Atom

/-- A GLP goal is a finite sequence (multiset) of unit goals. -/
abbrev Goal (L : Language.{u, v}) (α : Type w) := List (Atom L α)

/-- Variable occurrences in a goal, preserving multiplicity. -/
@[expose] def goalVars {L : Language.{u, v}} {α : Type*} (g : Goal L α) : List α :=
  g.flatMap Atom.vars

@[simp] theorem goalVars_nil {L : Language.{u, v}} {α : Type*} :
    goalVars (L := L) (α := α) [] = [] := rfl

@[simp] theorem goalVars_cons {L : Language.{u, v}} {α : Type*} (a : Atom L α) (g : Goal L α) :
    goalVars (a :: g) = a.vars ++ goalVars g := rfl

theorem mem_goalVars_iff {L : Language.{u, v}} {α : Type*} {g : Goal L α} {x : α} :
    x ∈ goalVars g ↔ ∃ a ∈ g, x ∈ a.vars := List.mem_flatMap

theorem goalVars_eq_flatMap {L : Language.{u, v}} {α : Type*} (g : Goal L α) :
    goalVars g = g.flatMap Atom.vars := rfl

/-- Apply a substitution to every atom in a goal. -/
@[expose] def substGoal {L : Language.{u, v}} {α β : Type*} (g : Goal L α)
    (σ : α → L.Term β) : Goal L β :=
  g.map (fun a => a.subst σ)

@[simp] theorem substGoal_nil {L : Language.{u, v}} {α β : Type*} (σ : α → L.Term β) :
    substGoal (L := L) [] σ = [] := rfl

@[simp] theorem substGoal_cons {L : Language.{u, v}} {α β : Type*} (a : Atom L α) (g : Goal L α)
    (σ : α → L.Term β) :
    substGoal (a :: g) σ = a.subst σ :: substGoal g σ := rfl

theorem substGoal_append {L : Language.{u, v}} {α β : Type*} (g₁ g₂ : Goal L α)
    (σ : α → L.Term β) :
    substGoal (g₁ ++ g₂) σ = substGoal g₁ σ ++ substGoal g₂ σ := List.map_append

theorem mem_substGoal_iff {L : Language.{u, v}} {α β : Type*} {g : Goal L α}
    {σ : α → L.Term β} {b : Atom L β} :
    b ∈ substGoal g σ ↔ ∃ a ∈ g, a.subst σ = b := List.mem_map

/-- Apply a relabeling to every atom in a goal. -/
@[expose] def relabelGoal {L : Language.{u, v}} {α β : Type*} (f : α → β)
    (g : Goal L α) : Goal L β :=
  g.map (fun a => a.relabel f)

@[simp] theorem relabelGoal_nil {L : Language.{u, v}} {α β : Type*} (f : α → β) :
    relabelGoal (L := L) f [] = [] := rfl

@[simp] theorem relabelGoal_cons {L : Language.{u, v}} {α β : Type*} (f : α → β) (a : Atom L α)
    (g : Goal L α) :
    relabelGoal f (a :: g) = a.relabel f :: relabelGoal f g := rfl

theorem relabelGoal_append {L : Language.{u, v}} {α β : Type*} (f : α → β) (g₁ g₂ : Goal L α) :
    relabelGoal f (g₁ ++ g₂) = relabelGoal f g₁ ++ relabelGoal f g₂ := List.map_append

theorem mem_relabelGoal_iff {L : Language.{u, v}} {α β : Type*} {f : α → β} {g : Goal L α}
    {b : Atom L β} :
    b ∈ relabelGoal f g ↔ ∃ a ∈ g, a.relabel f = b := List.mem_map

theorem relabelGoal_eq_map {L : Language.{u, v}} {α β : Type*} (f : α → β) (g : Goal L α) :
    relabelGoal f g = g.map (fun a => a.relabel f) := rfl

theorem relabelGoal_relabelGoal {L : Language.{u, v}} {α β γ : Type*} (f : α → β) (h : β → γ)
    (g : Goal L α) :
    relabelGoal h (relabelGoal f g) = relabelGoal (h ∘ f) g := by
  induction g with
  | nil => rfl
  | cons a rest ih => simp [Atom.relabel_relabel, ih]

/-- Apply the `/?` reader-erasure operator to a goal. -/
@[expose] def eraseReadersGoal {L : Language.{u, v}} {V : Type w}
    (g : Goal L (GLPVar V)) : Goal L V :=
  relabelGoal GLPVar.base g

@[simp] theorem eraseReadersGoal_nil {L : Language.{u, v}} {V : Type w} :
    eraseReadersGoal (L := L) (V := V) [] = [] := rfl

@[simp] theorem eraseReadersGoal_cons {L : Language.{u, v}} {V : Type w}
    (a : Atom L (GLPVar V)) (g : Goal L (GLPVar V)) :
    eraseReadersGoal (a :: g) = a.eraseReaders :: eraseReadersGoal g := rfl

theorem mem_eraseReadersGoal_iff {L : Language.{u, v}} {V : Type w}
    {g : Goal L (GLPVar V)} {b : Atom L V} :
    b ∈ eraseReadersGoal g ↔ ∃ a ∈ g, a.eraseReaders = b := List.mem_map

/-- A goal satisfies the Single-Occurrence (SO) invariant if every variable occurs in it at
most once (Definition 2.2, `def:so-invariant`). -/
def GoalSatisfiesSO {L : Language.{u, v}} {V : Type w} (g : Goal L (GLPVar V)) : Prop :=
  (goalVars g).Nodup

theorem goalSatisfiesSO_iff {L : Language.{u, v}} {V : Type w} (g : Goal L (GLPVar V)) :
    GoalSatisfiesSO g ↔ (goalVars g).Nodup := Iff.rfl

theorem goalVars_append {L : Language.{u, v}} {α : Type*} (g₁ g₂ : Goal L α) :
    goalVars (g₁ ++ g₂) = goalVars g₁ ++ goalVars g₂ :=
  List.flatMap_append

theorem goalVars_subst {L : Language.{u, v}} {α β : Type*} (g : Goal L α)
    (σ : α → L.Term β) :
    goalVars (substGoal g σ) = (goalVars g).flatMap (fun x => termVars (σ x)) := by
  induction g with
  | nil => rfl
  | cons a rest ih =>
    simp only [goalVars, substGoal, List.map_cons, List.flatMap_cons, Atom.vars_subst,
      List.flatMap_append]
    exact congrArg _ ih

theorem substGoal_id {L : Language.{u, v}} {α : Type*} (g : Goal L α) :
    substGoal g Term.var = g := by
  simp [substGoal]

theorem substGoal_substGoal {L : Language.{u, v}} {α β γ : Type*} (g : Goal L α)
    (σ : α → L.Term β) (τ : β → L.Term γ) :
    substGoal (substGoal g σ) τ = substGoal g (fun x => (σ x).subst τ) := by
  simp [substGoal, Atom.subst_subst]

/-- Conjunction of a finite list of atoms as a first-order formula. -/
@[expose] def goalToFormula {L : Language.{u, v}} {α : Type*} : Goal L α → L.Formula α
  | [] => ⊤
  | a :: rest => a.toFormula ⊓ goalToFormula rest

theorem realize_goalToFormula {L : Language.{u, v}} {α : Type*} {M : Type*} [L.Structure M]
    (ρ : α → M) (g : Goal L α) :
    (goalToFormula g).Realize ρ ↔ ∀ a ∈ g, a.Realize ρ := by
  induction g with
  | nil => simp [goalToFormula]
  | cons a rest ih =>
    rw [goalToFormula, Formula.realize_inf, ← Atom.realize_iff_toFormula, ih]
    simp

/-- First-order formula representing the outcome clause `G₀ :- Gₙ` (i.e., `⋀ Gₙ → ⋀ G₀`). -/
@[expose] def goalClauseFormula {L : Language.{u, v}} {α : Type*}
    (g₀ gₙ : Goal L α) : L.Formula α :=
  goalToFormula gₙ ⟹ goalToFormula g₀

theorem realize_goalClauseFormula {L : Language.{u, v}} {α : Type*} {M : Type*} [L.Structure M]
    (ρ : α → M) (g₀ gₙ : Goal L α) :
    (goalClauseFormula g₀ gₙ).Realize ρ ↔
      (∀ a ∈ gₙ, a.Realize ρ) → (∀ a ∈ g₀, a.Realize ρ) := by
  rw [goalClauseFormula, Formula.realize_imp, realize_goalToFormula, realize_goalToFormula]

/-- A definite Horn clause `H :- B` over language `L` and variables `α`. -/
structure Clause (L : Language.{u, v}) (α : Type w) : Type (max u v w) where
  /-- Clause head `H`. -/
  head : Atom L α
  /-- Clause body `B`. -/
  body : Goal L α

namespace Clause

variable {L : Language.{u, v}} {α β : Type*}

/-- Variable occurrences in a clause `H :- B`, preserving multiplicity. -/
@[expose] def vars (c : Clause L α) : List α :=
  c.head.vars ++ goalVars c.body

@[simp] theorem vars_mk (h : Atom L α) (b : Goal L α) :
    (Clause.mk h b).vars = h.vars ++ goalVars b := rfl

theorem vars_eq_append (c : Clause L α) :
    c.vars = c.head.vars ++ goalVars c.body := rfl

/-- Apply a relabeling to a clause. -/
@[expose, simps] def relabel (f : α → β) (c : Clause L α) : Clause L β :=
  ⟨c.head.relabel f, relabelGoal f c.body⟩

@[simp] theorem relabel_mk (f : α → β) (h : Atom L α) (b : Goal L α) :
    (Clause.mk h b).relabel f = Clause.mk (h.relabel f) (relabelGoal f b) := rfl

/-- Apply the `/?` operator to a GLP clause. -/
@[expose] def eraseReaders {V : Type w} (c : Clause L (GLPVar V)) : Clause L V :=
  c.relabel GLPVar.base

theorem eraseReaders_eq_relabel {V : Type w} (c : Clause L (GLPVar V)) :
    c.eraseReaders = c.relabel GLPVar.base := rfl

@[simp] theorem eraseReaders_head {V : Type w} (c : Clause L (GLPVar V)) :
    c.eraseReaders.head = c.head.eraseReaders := rfl

@[simp] theorem eraseReaders_body {V : Type w} (c : Clause L (GLPVar V)) :
    c.eraseReaders.body = eraseReadersGoal c.body := rfl

@[simp] theorem eraseReaders_mk {V : Type w} (h : Atom L (GLPVar V))
    (b : Goal L (GLPVar V)) :
    (Clause.mk h b).eraseReaders = Clause.mk h.eraseReaders (eraseReadersGoal b) := rfl

/-- Translate a definite Horn clause `H :- B` to a first-order formula `⋀ B → H`. -/
@[expose] def toFormula (c : Clause L α) : L.Formula α :=
  goalToFormula c.body ⟹ c.head.toFormula

theorem realize_toFormula {M : Type*} [L.Structure M] (ρ : α → M) (c : Clause L α) :
    c.toFormula.Realize ρ ↔ (∀ a ∈ c.body, a.Realize ρ) → c.head.Realize ρ := by
  rw [toFormula, Formula.realize_imp, realize_goalToFormula, ← Atom.realize_iff_toFormula]

/-- A clause satisfies the Single-Occurrence (SO) invariant (Definition 2.2). -/
def SatisfiesSO {V : Type w} (c : Clause L (GLPVar V)) : Prop :=
  c.vars.Nodup

theorem satisfiesSO_iff {V : Type w} (c : Clause L (GLPVar V)) :
    c.SatisfiesSO ↔ c.vars.Nodup := Iff.rfl

/-- A clause satisfies the Single-Reader/Single-Writer (SRSW) restriction if it satisfies SO
and a variable occurs in `c` iff its paired variable also occurs in `c`
(Definition 2.3, `def:glp-program`). -/
def SatisfiesSRSW {V : Type w} (c : Clause L (GLPVar V)) : Prop :=
  c.SatisfiesSO ∧ ∀ v : GLPVar V, v ∈ c.vars ↔ v.pair ∈ c.vars

theorem SatisfiesSRSW.so {V : Type w} {c : Clause L (GLPVar V)} (h : c.SatisfiesSRSW) :
    c.SatisfiesSO := h.1

theorem SatisfiesSRSW.paired {V : Type w} {c : Clause L (GLPVar V)} (h : c.SatisfiesSRSW)
    (v : GLPVar V) : v ∈ c.vars ↔ v.pair ∈ c.vars := h.2 v

theorem satisfiesSRSW_iff {V : Type w} (c : Clause L (GLPVar V)) :
    c.SatisfiesSRSW ↔ c.SatisfiesSO ∧ ∀ v : GLPVar V, v ∈ c.vars ↔ v.pair ∈ c.vars := Iff.rfl

theorem vars_relabel (f : α → β) (c : Clause L α) :
    (c.relabel f).vars = c.vars.map f := by
  simp only [vars, relabel, Atom.vars_relabel, List.map_append]
  congr 1
  induction c.body with
  | nil => rfl
  | cons a rest ih =>
    simp only [goalVars, relabelGoal, List.map_cons, List.flatMap_cons, Atom.vars_relabel,
      List.map_append]
    exact congrArg _ ih

end Clause

/-- A GLP program is a finite sequence of clauses satisfying SRSW
(Definition 2.3, `def:glp-program`). -/
structure GLPProgram (L : Language.{u, v}) (V : Type w) : Type (max u v w) where
  /-- Ordered finite list of clauses. -/
  clauses : List (Clause L (GLPVar V))
  /-- Every clause in the program satisfies SRSW. -/
  srsw : ∀ c ∈ clauses, c.SatisfiesSRSW

/-- A structure `M` models `P/?` if every universally closed clause in `P/?` holds in `M`. -/
def ModelsProgram {L : Language.{u, v}} {V : Type w} (M : Type*) [L.Structure M]
    (P : GLPProgram L V) : Prop :=
  ∀ c ∈ P.clauses, ∀ ρ : V → M, c.eraseReaders.toFormula.Realize ρ

theorem modelsProgram_iff {L : Language.{u, v}} {V : Type w} (M : Type*) [L.Structure M]
    (P : GLPProgram L V) :
    ModelsProgram M P ↔ ∀ c ∈ P.clauses, ∀ ρ : V → M, c.eraseReaders.toFormula.Realize ρ :=
  Iff.rfl

/-- First-order logical consequence: `(G₀ :- Gₙ)/?` is a logical consequence of `P/?` iff
every `L`-structure modelling `P/?` satisfies the universal closure of `(G₀ :- Gₙ)/?`. -/
def LogicalConsequence {L : Language.{u, v}} {V : Type w}
    (P : GLPProgram L V) (g₀ gₙ : Goal L V) : Prop :=
  ∀ (M : Type (max u v w)) [L.Structure M],
    ModelsProgram M P → ∀ ρ : V → M, (goalClauseFormula g₀ gₙ).Realize ρ

/-- Universe-polymorphic version of logical consequence across all model universes. -/
def LogicalConsequenceUniv.{z, u', v', w'} {L : Language.{u', v'}} {V : Type w'}
    (P : GLPProgram L V) (g₀ gₙ : Goal L V) : Prop :=
  ∀ (M : Type z) [L.Structure M],
    ModelsProgram M P → ∀ ρ : V → M, (goalClauseFormula g₀ gₙ).Realize ρ

theorem logicalConsequenceUniv_iff.{z, u', v', w'} {L : Language.{u', v'}} {V : Type w'}
    (P : GLPProgram L V) (g₀ gₙ : Goal L V) :
    LogicalConsequenceUniv.{z, u', v', w'} P g₀ gₙ ↔
      ∀ (M : Type z) [L.Structure M],
        ModelsProgram M P → ∀ ρ : V → M, (goalClauseFormula g₀ gₙ).Realize ρ :=
  Iff.rfl

theorem logicalConsequence_of_univ {L : Language.{u, v}} {V : Type w}
    {P : GLPProgram L V} {g₀ gₙ : Goal L V}
    (h : LogicalConsequenceUniv.{max u v w, u, v, w} P g₀ gₙ) :
    LogicalConsequence P g₀ gₙ := h


end Papers.arxiv_2607_21189
