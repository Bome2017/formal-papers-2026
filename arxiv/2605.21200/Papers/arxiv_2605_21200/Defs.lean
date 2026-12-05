module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lydia Kondylidou, Jasmin Blanchette, Marijn
   J. H. Heule, "Tao's Equational Proof Challenge Accepted (Technical Report)",
   arXiv:2605.21200, https://arxiv.org/abs/2605.21200. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Syntax.HasAlphaEquiv
public import Mathlib.ModelTheory.Semantics
public import Mathlib.ModelTheory.Syntax

import Mathlib.Data.Fin.VecNotation

/-!
# Core Definitions for Unit-Equality Logic and Magmas

This module defines the syntactic and semantic foundations for the unit-equality fragment of
first-order logic used throughout Lydia Kondylidou, Jasmin Blanchette, and Marijn J. H. Heule,
*Tao's Equational Proof Challenge Accepted (Technical Report)* (`arXiv:2605.21200`, Sections 1–5).

Terms and structures are built directly on Mathlib's `FirstOrder.Language.Term` and
`FirstOrder.Language.Structure`, and α-equivalence integrates with `Cslib.HasAlphaEquiv`.

## Main definitions

- `UnitEq`: implicitly universally quantified unit equation `lhs = rhs` in a first-order language.
- `UnitEq.IsAlphaEquiv`: variable-renaming equivalence on unit equations (Section 5.1).
- `UnitEq.IsAbstraction`: subterm-generalization relation for abstracted lemma problems (Section 4).
- `EqSign` and `UnitClause`: polarity and unit-equality clauses (`t₁ = t₂`, `t₁ ≠ t₂`, `⊥`,
  Section 2.1).
- `TermContext` and `ParallelContext`: single-hole and multi-hole term contexts for standard
  and parallel superposition (Section 2.1).
- `IsUnifier` and `IsMGU`: unifiers and most general unifiers of first-order terms (Section 2.1).
- `magmaLanguage` and `magmaStructure`: the first-order language of magmas `(G, ◇)` bridged to
  Mathlib's `[Mul G]`.
-/

namespace Papers.arxiv_2605_21200

open FirstOrder FirstOrder.Language

universe u v w w' z

public section

private theorem term_subst_var {L : Language.{u, v}} {α : Type w} (t : L.Term α) :
    t.subst Term.var = t := by
  induction t with
  | var _ => rfl
  | func f ts ih =>
    simp only [Term.subst]
    congr 1
    funext i
    exact ih i

/-! ### Unit Equations, α-Equivalence, and Abstractions -/

/-- A universally quantified unit equation `lhs = rhs` in a first-order language `L` over
variables indexed by `α` (Section 2.1). -/
@[ext]
structure UnitEq (L : Language.{u, v}) (α : Type w) : Type (max u w) where
  /-- Left-hand side term of the equation. -/
  lhs : L.Term α
  /-- Right-hand side term of the equation. -/
  rhs : L.Term α

namespace UnitEq

variable {L : Language.{u, v}} {α : Type w} {β : Type w'} {γ : Type z}

/-- Swaps the left-hand and right-hand sides of a unit equation (commutativity of `=`). -/
def swap (e : UnitEq L α) : UnitEq L α :=
  ⟨e.rhs, e.lhs⟩

@[simp]
theorem swap_lhs (e : UnitEq L α) : e.swap.lhs = e.rhs := by
  rfl

@[simp]
theorem swap_rhs (e : UnitEq L α) : e.swap.rhs = e.lhs := by
  rfl

@[simp]
theorem swap_swap (e : UnitEq L α) : e.swap.swap = e := by
  rfl

@[simp]
theorem swap_mk (t₁ t₂ : L.Term α) : (UnitEq.mk t₁ t₂).swap = UnitEq.mk t₂ t₁ := by
  rfl

/-- Renames variables in a unit equation along `g : α → β`. -/
def relabel (g : α → β) (e : UnitEq L α) : UnitEq L β :=
  ⟨e.lhs.relabel g, e.rhs.relabel g⟩

@[simp]
theorem relabel_lhs (g : α → β) (e : UnitEq L α) : (e.relabel g).lhs = e.lhs.relabel g := by
  rfl

@[simp]
theorem relabel_rhs (g : α → β) (e : UnitEq L α) : (e.relabel g).rhs = e.rhs.relabel g := by
  rfl

@[simp]
theorem relabel_id (e : UnitEq L α) : e.relabel id = e := by
  ext <;> simp

theorem relabel_relabel (f : α → β) (g : β → γ) (e : UnitEq L α) :
    (e.relabel f).relabel g = e.relabel (g ∘ f) := by
  ext <;> simp [Term.relabel_relabel]

/-- Applies a term substitution `σ : α → L.Term β` to both sides of a unit equation. -/
def subst (σ : α → L.Term β) (e : UnitEq L α) : UnitEq L β :=
  ⟨e.lhs.subst σ, e.rhs.subst σ⟩

@[simp]
theorem subst_lhs (σ : α → L.Term β) (e : UnitEq L α) : (e.subst σ).lhs = e.lhs.subst σ := by
  rfl

@[simp]
theorem subst_rhs (σ : α → L.Term β) (e : UnitEq L α) : (e.subst σ).rhs = e.rhs.subst σ := by
  rfl

theorem subst_var (e : UnitEq L α) : e.subst Term.var = e := by
  ext <;> simp only [subst_lhs, subst_rhs, term_subst_var]

/-- Satisfaction of a unit equation in an `L`-structure `M` at variable assignment `v`. -/
def RealizeAt (M : Type*) [L.Structure M] (v : α → M) (e : UnitEq L α) : Prop :=
  e.lhs.realize v = e.rhs.realize v

/-- Universal validity of a unit equation in an `L`-structure `M`. -/
def Realize (M : Type*) [L.Structure M] (e : UnitEq L α) : Prop :=
  ∀ v : α → M, e.RealizeAt M v

/-- Universal validity of every equation in a set `Ax` in an `L`-structure `M`. -/
def RealizeSet (M : Type*) [L.Structure M] (Ax : Set (UnitEq L α)) : Prop :=
  ∀ e ∈ Ax, e.Realize M

@[simp]
theorem realizeAt_mk {M : Type*} [L.Structure M] (v : α → M) (t₁ t₂ : L.Term α) :
    (UnitEq.mk t₁ t₂).RealizeAt M v ↔ t₁.realize v = t₂.realize v := by
  rfl

theorem realize_iff {M : Type*} [L.Structure M] (e : UnitEq L α) :
    e.Realize M ↔ ∀ v : α → M, e.lhs.realize v = e.rhs.realize v := by
  rfl

theorem realizeSet_iff {M : Type*} [L.Structure M] (Ax : Set (UnitEq L α)) :
    RealizeSet M Ax ↔ ∀ e ∈ Ax, e.Realize M := by
  rfl

theorem realize_refl {M : Type*} [L.Structure M] (t : L.Term α) :
    (UnitEq.mk t t).Realize M :=
  fun _ ↦ rfl

theorem realize_swap_iff {M : Type*} [L.Structure M] (e : UnitEq L α) :
    e.swap.Realize M ↔ e.Realize M := by
  constructor <;> intro h v <;> exact (h v).symm

theorem realize_of_relabel {M : Type*} [L.Structure M] {g : α → β} {e : UnitEq L α}
    (h : e.Realize M) : (e.relabel g).Realize M := by
  intro v
  change (e.lhs.relabel g).realize v = (e.rhs.relabel g).realize v
  simp only [Term.realize_relabel]
  exact h (v ∘ g)

theorem realize_relabel_equiv_iff {M : Type*} [L.Structure M] (g : α ≃ β) (e : UnitEq L α) :
    (e.relabel g).Realize M ↔ e.Realize M := by
  constructor
  · intro h v
    have hv := h (v ∘ g.symm)
    change (e.lhs.relabel g).realize (v ∘ g.symm) = (e.rhs.relabel g).realize (v ∘ g.symm) at hv
    simp only [Term.realize_relabel, Function.comp_assoc] at hv
    have hcomp : g.symm ∘ g = id := funext g.symm_apply_apply
    rw [hcomp, Function.comp_id] at hv
    exact hv
  · exact realize_of_relabel

theorem realize_of_subst {M : Type*} [L.Structure M] {σ : α → L.Term β} {e : UnitEq L α}
    (h : e.Realize M) : (e.subst σ).Realize M := by
  intro v
  change (e.lhs.subst σ).realize v = (e.rhs.subst σ).realize v
  simp only [Term.realize_subst]
  exact h (fun a ↦ (σ a).realize v)

/-- Two unit equations are α-equivalent if they coincide up to a bijective renaming of variables
(Section 5.1, merging lemmas identical up to variable naming). -/
def IsAlphaEquiv (e₁ e₂ : UnitEq L α) : Prop :=
  ∃ π : α ≃ α, e₁.relabel π = e₂

/-- `Cslib.HasAlphaEquiv` instance for unit equations. -/
instance instHasAlphaEquiv : Cslib.HasAlphaEquiv (UnitEq L α) where
  AlphaEquiv := IsAlphaEquiv

theorem isAlphaEquiv_refl (e : UnitEq L α) : IsAlphaEquiv e e :=
  ⟨Equiv.refl α, relabel_id e⟩

theorem isAlphaEquiv_symm {e₁ e₂ : UnitEq L α} (h : IsAlphaEquiv e₁ e₂) :
    IsAlphaEquiv e₂ e₁ := by
  rcases h with ⟨π, rfl⟩
  refine ⟨π.symm, ?_⟩
  rw [relabel_relabel]
  have hcomp : (π.symm : α → α) ∘ (π : α → α) = id := funext π.symm_apply_apply
  rw [hcomp, relabel_id]

theorem isAlphaEquiv_trans {e₁ e₂ e₃ : UnitEq L α}
    (h₁ : IsAlphaEquiv e₁ e₂) (h₂ : IsAlphaEquiv e₂ e₃) : IsAlphaEquiv e₁ e₃ := by
  rcases h₁ with ⟨π₁, rfl⟩
  rcases h₂ with ⟨π₂, rfl⟩
  exact ⟨π₁.trans π₂, by rw [relabel_relabel]; rfl⟩

theorem isAlphaEquiv_equivalence : Equivalence (@IsAlphaEquiv L α) :=
  ⟨isAlphaEquiv_refl, isAlphaEquiv_symm, isAlphaEquiv_trans⟩

theorem IsAlphaEquiv.realize_iff {M : Type*} [L.Structure M] {e₁ e₂ : UnitEq L α}
    (h : IsAlphaEquiv e₁ e₂) : e₁.Realize M ↔ e₂.Realize M := by
  rcases h with ⟨π, rfl⟩
  exact (realize_relabel_equiv_iff π e₁).symm

/-- Equation `eAbs` is an abstraction of `e` if `e` is a substitution instance of `eAbs`,
corresponding to replacing selected subterms of `e` with fresh universally quantified variables
(Section 4, abstracted problems). -/
def IsAbstraction (eAbs : UnitEq L β) (e : UnitEq L α) : Prop :=
  ∃ σ : β → L.Term α, eAbs.subst σ = e

theorem IsAbstraction.realize {M : Type*} [L.Structure M] {eAbs : UnitEq L β} {e : UnitEq L α}
    (hAbs : IsAbstraction eAbs e) (h : eAbs.Realize M) : e.Realize M := by
  rcases hAbs with ⟨σ, rfl⟩
  exact realize_of_subst h

end UnitEq

/-! ### Unit-Equality Clauses -/

/-- Polarity `⋈ ∈ {=, ≠}` of a non-empty unit-equality literal (Section 2.1). -/
inductive EqSign : Type where
  /-- Positive equality `=`. -/
  | pos
  /-- Negative disequality `≠`. -/
  | neg
  deriving DecidableEq

/-- A clause in the unit-equality fragment of first-order logic: either a positive equation
`t₁ = t₂`, a disequation `t₁ ≠ t₂`, or the empty contradictory clause `⊥` (Section 2.1). -/
inductive UnitClause (L : Language.{u, v}) (α : Type w) : Type (max u w) where
  /-- A positive unit equation `lhs = rhs`. -/
  | eq (lhs rhs : L.Term α)
  /-- A negative unit disequation `lhs ≠ rhs`. -/
  | neq (lhs rhs : L.Term α)
  /-- The contradictory clause `⊥`. -/
  | bot

namespace UnitClause

variable {L : Language.{u, v}} {α : Type w} {β : Type w'}

/-- Constructs a positive equation or negative disequation according to polarity `sgn`. -/
def ofSign : EqSign → L.Term α → L.Term α → UnitClause L α
  | EqSign.pos, t₁, t₂ => eq t₁ t₂
  | EqSign.neg, t₁, t₂ => neq t₁ t₂

@[simp]
theorem ofSign_pos (t₁ t₂ : L.Term α) : ofSign EqSign.pos t₁ t₂ = eq t₁ t₂ := by
  rfl

@[simp]
theorem ofSign_neg (t₁ t₂ : L.Term α) : ofSign EqSign.neg t₁ t₂ = neq t₁ t₂ := by
  rfl

/-- Swaps the two sides of an equation or disequation, leaving `⊥` unchanged
(commutativity of `=` and `≠`, Section 2.1). -/
def swap : UnitClause L α → UnitClause L α
  | eq t₁ t₂ => eq t₂ t₁
  | neq t₁ t₂ => neq t₂ t₁
  | bot => bot

@[simp]
theorem swap_eq (t₁ t₂ : L.Term α) : (eq t₁ t₂).swap = eq t₂ t₁ := by
  rfl

@[simp]
theorem swap_neq (t₁ t₂ : L.Term α) : (neq t₁ t₂).swap = neq t₂ t₁ := by
  rfl

@[simp]
theorem swap_bot : (bot : UnitClause L α).swap = bot := by
  rfl

@[simp]
theorem swap_swap (c : UnitClause L α) : c.swap.swap = c := by
  cases c <;> rfl

@[simp]
theorem swap_ofSign (sgn : EqSign) (t₁ t₂ : L.Term α) :
    (ofSign sgn t₁ t₂).swap = ofSign sgn t₂ t₁ := by
  cases sgn <;> rfl

/-- Renames variables in a unit clause along `g : α → β`. -/
def relabel (g : α → β) : UnitClause L α → UnitClause L β
  | eq t₁ t₂ => eq (t₁.relabel g) (t₂.relabel g)
  | neq t₁ t₂ => neq (t₁.relabel g) (t₂.relabel g)
  | bot => bot

@[simp]
theorem relabel_eq (g : α → β) (t₁ t₂ : L.Term α) :
    (eq t₁ t₂).relabel g = eq (t₁.relabel g) (t₂.relabel g) := by
  rfl

@[simp]
theorem relabel_neq (g : α → β) (t₁ t₂ : L.Term α) :
    (neq t₁ t₂).relabel g = neq (t₁.relabel g) (t₂.relabel g) := by
  rfl

@[simp]
theorem relabel_bot (g : α → β) : (bot : UnitClause L α).relabel g = bot := by
  rfl

/-- Applies a term substitution `σ : α → L.Term β` to a unit clause. -/
def subst (σ : α → L.Term β) : UnitClause L α → UnitClause L β
  | eq t₁ t₂ => eq (t₁.subst σ) (t₂.subst σ)
  | neq t₁ t₂ => neq (t₁.subst σ) (t₂.subst σ)
  | bot => bot

@[simp]
theorem subst_eq (σ : α → L.Term β) (t₁ t₂ : L.Term α) :
    (eq t₁ t₂).subst σ = eq (t₁.subst σ) (t₂.subst σ) := by
  rfl

@[simp]
theorem subst_neq (σ : α → L.Term β) (t₁ t₂ : L.Term α) :
    (neq t₁ t₂).subst σ = neq (t₁.subst σ) (t₂.subst σ) := by
  rfl

@[simp]
theorem subst_bot (σ : α → L.Term β) : (bot : UnitClause L α).subst σ = bot := by
  rfl

/-- Satisfaction of a unit clause in `M` under variable valuation `v : α → M`. -/
def RealizeAt (M : Type*) [L.Structure M] (v : α → M) : UnitClause L α → Prop
  | eq t₁ t₂ => t₁.realize v = t₂.realize v
  | neq t₁ t₂ => t₁.realize v ≠ t₂.realize v
  | bot => False

@[simp]
theorem realizeAt_eq {M : Type*} [L.Structure M] (v : α → M) (t₁ t₂ : L.Term α) :
    (eq t₁ t₂).RealizeAt M v ↔ t₁.realize v = t₂.realize v := by
  rfl

@[simp]
theorem realizeAt_neq {M : Type*} [L.Structure M] (v : α → M) (t₁ t₂ : L.Term α) :
    (neq t₁ t₂).RealizeAt M v ↔ t₁.realize v ≠ t₂.realize v := by
  rfl

@[simp]
theorem realizeAt_bot {M : Type*} [L.Structure M] (v : α → M) :
    (bot : UnitClause L α).RealizeAt M v ↔ False := by
  rfl

/-- Universal validity of a unit clause in an `L`-structure `M`. -/
def Realize (M : Type*) [L.Structure M] (c : UnitClause L α) : Prop :=
  ∀ v : α → M, c.RealizeAt M v

theorem realize_iff {M : Type*} [L.Structure M] (c : UnitClause L α) :
    c.Realize M ↔ ∀ v : α → M, c.RealizeAt M v := by
  rfl

theorem realize_eq_iff {M : Type*} [L.Structure M] (t₁ t₂ : L.Term α) :
    (eq t₁ t₂).Realize M ↔ (UnitEq.mk t₁ t₂).Realize M := by
  rfl

theorem realize_neq_iff {M : Type*} [L.Structure M] (t₁ t₂ : L.Term α) :
    (neq t₁ t₂).Realize M ↔ ∀ v : α → M, t₁.realize v ≠ t₂.realize v := by
  rfl

theorem realize_swap_iff {M : Type*} [L.Structure M] (c : UnitClause L α) :
    c.swap.Realize M ↔ c.Realize M := by
  cases c with
  | eq t₁ t₂ => constructor <;> intro h v <;> exact (h v).symm
  | neq t₁ t₂ => constructor <;> intro h v <;> exact Ne.symm (h v)
  | bot => rfl

theorem realize_of_relabel {M : Type*} [L.Structure M] {g : α → β} {c : UnitClause L α}
    (h : c.Realize M) : (c.relabel g).Realize M := by
  cases c with
  | eq t₁ t₂ =>
    intro v
    simp only [relabel_eq, realizeAt_eq, Term.realize_relabel]
    exact h (v ∘ g)
  | neq t₁ t₂ =>
    intro v
    simp only [relabel_neq, realizeAt_neq, Term.realize_relabel]
    exact h (v ∘ g)
  | bot =>
    intro v
    exact h (v ∘ g)

theorem realize_of_subst {M : Type*} [L.Structure M] {σ : α → L.Term β} {c : UnitClause L α}
    (h : c.Realize M) : (c.subst σ).Realize M := by
  cases c with
  | eq t₁ t₂ =>
    intro v
    simp only [subst_eq, realizeAt_eq, Term.realize_subst]
    exact h (fun a ↦ (σ a).realize v)
  | neq t₁ t₂ =>
    intro v
    simp only [subst_neq, realizeAt_neq, Term.realize_subst]
    exact h (fun a ↦ (σ a).realize v)
  | bot =>
    intro v
    exact h (fun a ↦ (σ a).realize v)

theorem not_realize_bot {M : Type*} [L.Structure M] [Nonempty M] :
    ¬ (bot : UnitClause L α).Realize M := by
  intro h
  obtain ⟨m⟩ := ‹Nonempty M›
  exact h (fun _ ↦ m)

end UnitClause

/-! ### Single-Hole and Multi-Hole Term Contexts -/

/-- A single-hole first-order term context `s[ ]` over language `L` and variables `α`
(Section 2.1, standard superposition). -/
inductive TermContext (L : Language.{u, v}) (α : Type w) : Type (max u w) where
  /-- The hole `[ ]`. -/
  | hole
  /-- A function application with the hole inside argument `idx`, and sibling terms `args`. -/
  | func {l : ℕ} (f : L.Functions l) (idx : Fin l)
      (ctx : TermContext L α) (args : Fin l → L.Term α)

namespace TermContext

variable {L : Language.{u, v}} {α : Type w} {β : Type w'}

/-- Fills the unique hole in `c` with term `u`, yielding `s[u]`. -/
def fill : TermContext L α → L.Term α → L.Term α
  | hole, u => u
  | func f idx ctx args, u => Term.func f (Function.update args idx (ctx.fill u))

@[simp]
theorem fill_hole (u : L.Term α) : (hole : TermContext L α).fill u = u := by
  rfl

@[simp]
theorem fill_func {l : ℕ} (f : L.Functions l) (idx : Fin l)
    (ctx : TermContext L α) (args : Fin l → L.Term α) (u : L.Term α) :
    (func f idx ctx args).fill u = Term.func f (Function.update args idx (ctx.fill u)) := by
  rfl

/-- Renames variables in a single-hole context along `g : α → β`. -/
def relabel (g : α → β) : TermContext L α → TermContext L β
  | hole => hole
  | func f idx ctx args => func f idx (ctx.relabel g) (fun i ↦ (args i).relabel g)

@[simp]
theorem relabel_hole (g : α → β) : (hole : TermContext L α).relabel g = hole := by
  rfl

@[simp]
theorem relabel_func (g : α → β) {l : ℕ} (f : L.Functions l) (idx : Fin l)
    (ctx : TermContext L α) (args : Fin l → L.Term α) :
    (func f idx ctx args).relabel g = func f idx (ctx.relabel g) (fun i ↦ (args i).relabel g) := by
  rfl

/-- Applies a term substitution `σ : α → L.Term β` to all sibling terms in a context. -/
def subst (σ : α → L.Term β) : TermContext L α → TermContext L β
  | hole => hole
  | func f idx ctx args => func f idx (ctx.subst σ) (fun i ↦ (args i).subst σ)

theorem relabel_fill (g : α → β) (c : TermContext L α) (u : L.Term α) :
    (c.fill u).relabel g = (c.relabel g).fill (u.relabel g) := by
  induction c with
  | hole => rfl
  | func f idx ctx args ih =>
    simp only [fill_func, relabel, Term.relabel]
    congr 1
    funext i
    by_cases h : i = idx
    · subst h
      simp only [Function.update_self, ih]
    · simp only [Function.update_of_ne h]

theorem subst_fill (σ : α → L.Term β) (c : TermContext L α) (u : L.Term α) :
    (c.fill u).subst σ = (c.subst σ).fill (u.subst σ) := by
  induction c with
  | hole => rfl
  | func f idx ctx args ih =>
    simp only [fill_func, subst, Term.subst]
    congr 1
    funext i
    by_cases h : i = idx
    · subst h
      simp only [Function.update_self, ih]
    · simp only [Function.update_of_ne h]

/-- Congruence of term realization under single-hole context filling. -/
theorem realize_fill_congr {M : Type*} [L.Structure M] (v : α → M)
    (c : TermContext L α) {u₁ u₂ : L.Term α} (h : u₁.realize v = u₂.realize v) :
    (c.fill u₁).realize v = (c.fill u₂).realize v := by
  induction c with
  | hole => exact h
  | func f idx ctx args ih =>
    simp only [fill_func, Term.realize_func]
    congr 1
    funext i
    by_cases hi : i = idx
    · subst hi
      simp only [Function.update_self, ih]
    · simp only [Function.update_of_ne hi]

end TermContext

/-- A multi-hole first-order term context allowing simultaneous replacement of every marked
position in parallel superposition (Section 2.1, Example 2). -/
inductive ParallelContext (L : Language.{u, v}) (α : Type w) : Type (max u w) where
  /-- A hole `[ ]` to be filled simultaneously with the target subterm. -/
  | hole
  /-- A fixed variable leaf unaffected by hole filling. -/
  | var (a : α)
  /-- A function application whose arguments are parallel contexts. -/
  | func {l : ℕ} (f : L.Functions l) (args : Fin l → ParallelContext L α)

namespace ParallelContext

variable {L : Language.{u, v}} {α : Type w} {β : Type w'}

/-- Fills every hole in `c` simultaneously with term `u`. -/
def fillAll : ParallelContext L α → L.Term α → L.Term α
  | hole, u => u
  | var a, _ => Term.var a
  | func f args, u => Term.func f (fun i ↦ (args i).fillAll u)

@[simp]
theorem fillAll_hole (u : L.Term α) : (hole : ParallelContext L α).fillAll u = u := by
  rfl

@[simp]
theorem fillAll_var (a : α) (u : L.Term α) :
    (var a : ParallelContext L α).fillAll u = Term.var a := by
  rfl

@[simp]
theorem fillAll_func {l : ℕ} (f : L.Functions l) (args : Fin l → ParallelContext L α)
    (u : L.Term α) :
    (func f args).fillAll u = Term.func f (fun i ↦ (args i).fillAll u) := by
  rfl

/-- Embeds a plain term as a hole-free `ParallelContext`. -/
def ofTerm : L.Term α → ParallelContext L α
  | Term.var a => var a
  | Term.func f ts => func f (fun i ↦ ofTerm (ts i))

@[simp]
theorem ofTerm_var (a : α) : (ofTerm (Term.var a) : ParallelContext L α) = var a := by
  rfl

@[simp]
theorem ofTerm_func {l : ℕ} (f : L.Functions l) (ts : Fin l → L.Term α) :
    ofTerm (Term.func f ts) = func f (fun i ↦ ofTerm (ts i)) := by
  rfl

@[simp]
theorem fillAll_ofTerm (t u : L.Term α) : (ofTerm t).fillAll u = t := by
  induction t with
  | var a => rfl
  | func f ts ih =>
    simp only [ofTerm, fillAll_func]
    congr 1
    funext i
    exact ih i

/-- Embeds a single-hole `TermContext` into `ParallelContext`. -/
def ofTermContext : TermContext L α → ParallelContext L α
  | TermContext.hole => hole
  | TermContext.func f idx ctx args =>
    func f (Function.update (fun i ↦ ofTerm (args i)) idx (ofTermContext ctx))

theorem fillAll_ofTermContext (c : TermContext L α) (u : L.Term α) :
    (ofTermContext c).fillAll u = c.fill u := by
  induction c with
  | hole => rfl
  | func f idx ctx args ih =>
    simp only [ofTermContext, fillAll_func, TermContext.fill_func]
    congr 1
    funext i
    by_cases hi : i = idx
    · subst hi
      simp only [Function.update_self, ih]
    · simp only [Function.update_of_ne hi, fillAll_ofTerm]

/-- Renames variables in a multi-hole context along `g : α → β`. -/
def relabel (g : α → β) : ParallelContext L α → ParallelContext L β
  | hole => hole
  | var a => var (g a)
  | func f args => func f (fun i ↦ (args i).relabel g)

@[simp]
theorem relabel_hole (g : α → β) : (hole : ParallelContext L α).relabel g = hole := by
  rfl

@[simp]
theorem relabel_var (g : α → β) (a : α) : (var a : ParallelContext L α).relabel g = var (g a) := by
  rfl

@[simp]
theorem relabel_func (g : α → β) {l : ℕ} (f : L.Functions l)
    (args : Fin l → ParallelContext L α) :
    (func f args).relabel g = func f (fun i ↦ (args i).relabel g) := by
  rfl

theorem relabel_fillAll (g : α → β) (c : ParallelContext L α) (u : L.Term α) :
    (c.fillAll u).relabel g = (c.relabel g).fillAll (u.relabel g) := by
  induction c with
  | hole => rfl
  | var a => rfl
  | func f args ih =>
    simp only [fillAll_func, relabel, Term.relabel]
    congr 1
    funext i
    exact ih i

/-- Applies a term substitution `σ : α → L.Term β` to a multi-hole context. -/
def subst (σ : α → L.Term β) : ParallelContext L α → ParallelContext L β
  | hole => hole
  | var a => ofTerm (σ a)
  | func f args => func f (fun i ↦ (args i).subst σ)

theorem subst_fillAll (σ : α → L.Term β) (c : ParallelContext L α) (u : L.Term α) :
    (c.fillAll u).subst σ = (c.subst σ).fillAll (u.subst σ) := by
  induction c with
  | hole => rfl
  | var a => simp [subst]
  | func f args ih =>
    simp only [fillAll_func, subst, Term.subst]
    congr 1
    funext i
    exact ih i

/-- Congruence of term realization under simultaneous multi-hole filling. -/
theorem realize_fillAll_congr {M : Type*} [L.Structure M] (v : α → M)
    (c : ParallelContext L α) {u₁ u₂ : L.Term α} (h : u₁.realize v = u₂.realize v) :
    (c.fillAll u₁).realize v = (c.fillAll u₂).realize v := by
  induction c with
  | hole => exact h
  | var _ => rfl
  | func f args ih =>
    simp only [fillAll_func, Term.realize_func]
    congr 1
    funext i
    exact ih i

end ParallelContext

/-! ### Unifiers and Most General Unifiers -/

/-- Substitution `μ` unifies first-order terms `t` and `u` (Section 2.1). -/
def IsUnifier {L : Language.{u, v}} {α : Type w} {β : Type w'}
    (μ : α → L.Term β) (t u : L.Term α) : Prop :=
  t.subst μ = u.subst μ

/-- Terms `t` and `u` are unifiable if there exists a unifying substitution. -/
def Unifiable {L : Language.{u, v}} {α : Type w} (t u : L.Term α) : Prop :=
  ∃ μ : α → L.Term α, IsUnifier μ t u

/-- Substitution `μ` is a most general unifier (MGU) of `t` and `u` if it unifies them and
every other unifier factors through `μ` (Section 2.1). -/
def IsMGU {L : Language.{u, v}} {α : Type w} {β : Type w'}
    (μ : α → L.Term β) (t u : L.Term α) : Prop :=
  IsUnifier μ t u ∧
    ∀ (σ : α → L.Term β), IsUnifier σ t u →
      ∃ τ : β → L.Term β, ∀ x : α, σ x = (μ x).subst τ

theorem isUnifier_iff {L : Language.{u, v}} {α : Type w} {β : Type w'}
    (μ : α → L.Term β) (t u : L.Term α) :
    IsUnifier μ t u ↔ t.subst μ = u.subst μ := by
  rfl

theorem unifiable_iff {L : Language.{u, v}} {α : Type w} (t u : L.Term α) :
    Unifiable t u ↔ ∃ μ : α → L.Term α, IsUnifier μ t u := by
  rfl

theorem isMGU_iff {L : Language.{u, v}} {α : Type w} {β : Type w'}
    (μ : α → L.Term β) (t u : L.Term α) :
    IsMGU μ t u ↔ IsUnifier μ t u ∧
      ∀ (σ : α → L.Term β), IsUnifier σ t u →
        ∃ τ : β → L.Term β, ∀ x : α, σ x = (μ x).subst τ := by
  rfl

theorem IsUnifier.realize_eq {L : Language.{u, v}} {α : Type w} {β : Type w'}
    {M : Type*} [L.Structure M] {μ : α → L.Term β} {t u : L.Term α}
    (hμ : IsUnifier μ t u) (v : β → M) :
    t.realize (fun a ↦ (μ a).realize v) = u.realize (fun a ↦ (μ a).realize v) := by
  have h := congrArg (Term.realize v) hμ
  simpa only [Term.realize_subst] using h

theorem IsUnifier.symm {L : Language.{u, v}} {α : Type w} {β : Type w'}
    {μ : α → L.Term β} {t u : L.Term α} (hμ : IsUnifier μ t u) : IsUnifier μ u t :=
  Eq.symm hμ

/-! ### The First-Order Language of Magmas -/

/-- Symbol type for the single binary magma operation `◇`. -/
inductive MagmaBinOp : Type where
  /-- The binary magma operation `◇`. -/
  | mul
  deriving DecidableEq

/-- The first-order language of magmas, equipped with a single binary operation `◇`
and no relation symbols (Section 1). -/
@[expose]
def magmaLanguage : Language.{0, 0} where
  Functions
    | 2 => MagmaBinOp
    | _ => PEmpty
  Relations _ := PEmpty

/-- The binary magma operation symbol `◇` in `magmaLanguage`. -/
@[expose]
def magmaOp : magmaLanguage.Functions 2 :=
  MagmaBinOp.mul

/-- Applies the binary magma operation symbol `◇` to two terms. -/
def mOp {α : Type w} (t₁ t₂ : magmaLanguage.Term α) : magmaLanguage.Term α :=
  magmaOp.apply₂ t₁ t₂

theorem mOp_eq_func {α : Type w} (t₁ t₂ : magmaLanguage.Term α) :
    mOp t₁ t₂ = Term.func magmaOp ![t₁, t₂] := by
  rfl

@[simp]
theorem mOp_relabel {α : Type w} {β : Type w'} (g : α → β)
    (t₁ t₂ : magmaLanguage.Term α) :
    (mOp t₁ t₂).relabel g = mOp (t₁.relabel g) (t₂.relabel g) := by
  simp only [mOp, Functions.apply₂, Term.relabel]
  congr 1
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j =>
    cases j using Fin.cases with
    | zero => rfl
    | succ k => exact Fin.elim0 k

@[simp]
theorem mOp_subst {α : Type w} {β : Type w'} (σ : α → magmaLanguage.Term β)
    (t₁ t₂ : magmaLanguage.Term α) :
    (mOp t₁ t₂).subst σ = mOp (t₁.subst σ) (t₂.subst σ) := by
  simp only [mOp, Functions.apply₂, Term.subst]
  congr 1
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j =>
    cases j using Fin.cases with
    | zero => rfl
    | succ k => exact Fin.elim0 k

/-- The canonical `magmaLanguage.Structure` associated with any Mathlib magma `[Mul G]`. -/
@[instance_reducible]
def magmaStructure (G : Type u) [Mul G] : magmaLanguage.Structure G where
  funMap {n} f v :=
    match n, f with
    | 2, MagmaBinOp.mul => v 0 * v 1
  RelMap {n} r _ :=
    match n, r with
    | _, r => r.elim

theorem realize_mOp {G : Type u} [Mul G] {α : Type w} (v : α → G)
    (t₁ t₂ : magmaLanguage.Term α) :
    @Term.realize magmaLanguage G (magmaStructure G) α v (mOp t₁ t₂) =
      @Term.realize magmaLanguage G (magmaStructure G) α v t₁ *
        @Term.realize magmaLanguage G (magmaStructure G) α v t₂ := by
  let _ : magmaLanguage.Structure G := magmaStructure G
  rw [mOp, Term.realize_functions_apply₂]
  rfl

end

end Papers.arxiv_2605_21200
