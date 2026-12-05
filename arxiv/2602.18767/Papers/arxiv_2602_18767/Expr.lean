module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leni Aniva, Iori Oikawa, David Dill, Clark
   Barrett, "Nazrin: An Atomic Neural Proof Automation Tactic in Lean 4", arXiv:2602.18767v1,
   https://arxiv.org/abs/2602.18767v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Syntax.HasAlphaEquiv
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Insert
import Mathlib.Data.List.Basic

/-!
# Nazrin Expressions, Unfolding, Alpha-Equivalence, and Subexpression Loci

This module formalizes the elementary Lean expression AST (`NExpr`) covering all 12 constructors
in Table 1 of Leni Aniva, Iori Oikawa, David Dill, and Clark Barrett, *Nazrin: An Atomic Neural
Proof Automation Tactic in Lean 4* (`arXiv:2602.18767`, `main.tex`,
Table 1, lines 461–488), together with:

- Capture-avoiding de Bruijn lifting (`lift`) and bound-variable opening (`openRec`), free-variable
  substitution (`substFVar`), and metavariable instantiation (`instantiateOnce`, `maxInstantiate`).
- Table 1 unfolding (`unfold`) eliminating `.letE` and `.mdata` constructors, with the theorem
  that every closed, metavariable-free unfolded expression has one of the 8 atomic-tactic-covered
  top-level constructors (`unfold_topLevel_atomic`).
- Binder-name erasure (`eraseNames`) and an `AlphaEquiv` instance of `Cslib.HasAlphaEquiv`
  (`main.tex:1051–1055`).
- Subexpression positions (`Locus`), subexpression lookup (`subexprAt`), replacement (`replaceAt`),
  disjoint-locus rewriting commutation (`replaceAt_comm_of_disjoint`, `main.tex:923–926`), and
  generalization inversion (`generalizeAt_subst_inverse`, `main.tex:708–716`).
-/

public section

namespace Papers.arxiv_2602_18767

/-- Elementary Lean expression constructors following Table 1 (`main.tex:461–488`).
Bound variables use de Bruijn indices (`bvar`), while `lam`, `forallE`, and `letE` carry
presentational binder names erased during essentialization (`main.tex:1051–1055`). -/
inductive NExpr : Type
  /-- Bound variable (de Bruijn index; Table 1: Invalid at top-level of a proof term). -/
  | bvar (idx : ℕ) : NExpr
  /-- Metavariable identifier (Table 1: Invalid in completed proof solutions). -/
  | mvar (id : ℕ) : NExpr
  /-- Universe sort `Sort lvl` (Table 1: `inhabit`). -/
  | sort (lvl : ℕ) : NExpr
  /-- Lambda abstraction `λ x : dom, body` (Table 1: `intro`). -/
  | lam (binderName : String) (dom body : NExpr) : NExpr
  /-- Local free variable identifier (Table 1: `exact`/`apply`). -/
  | fvar (id : ℕ) : NExpr
  /-- Literal value (Table 1: `inhabit`). -/
  | lit (val : ℕ) : NExpr
  /-- Global environment constant identifier (Table 1: `exact`/`apply`). -/
  | const (id : ℕ) : NExpr
  /-- Dependent function type `∀ x : dom, body` (Table 1: `pi`). -/
  | forallE (binderName : String) (dom body : NExpr) : NExpr
  /-- Function application `fn arg` (Table 1: `tailArg`). -/
  | app (fn arg : NExpr) : NExpr
  /-- Local let-binding `let x : ty := val in body` (Table 1: Unfold). -/
  | letE (binderName : String) (ty val body : NExpr) : NExpr
  /-- Metadata wrapper (Table 1: Unfold). -/
  | mdata (tag : ℕ) (body : NExpr) : NExpr
  /-- Structure projection `body.fieldIdx` for structure `structId` (Table 1: `apply`/`cases`). -/
  | proj (structId fieldIdx : ℕ) (body : NExpr) : NExpr
  deriving DecidableEq, Repr

/-- Top-level expression constructor classification matching Table 1 (`main.tex:461–488`). -/
inductive ExprKind : Type
  /-- Bound variable constructor. -/
  | bvar
  /-- Metavariable constructor. -/
  | mvar
  /-- Sort constructor. -/
  | sort
  /-- Lambda constructor. -/
  | lam
  /-- Free variable constructor. -/
  | fvar
  /-- Literal constructor. -/
  | lit
  /-- Constant constructor. -/
  | const
  /-- Dependent function type constructor. -/
  | forallE
  /-- Application constructor. -/
  | app
  /-- Let-binding constructor. -/
  | letE
  /-- Metadata constructor. -/
  | mdata
  /-- Structure projection constructor. -/
  | proj
  deriving DecidableEq, Repr

/-- Extract the top-level constructor kind of an `NExpr`. -/
@[expose] def NExpr.kind : NExpr → ExprKind
  | .bvar _ => .bvar
  | .mvar _ => .mvar
  | .sort _ => .sort
  | .lam _ _ _ => .lam
  | .fvar _ => .fvar
  | .lit _ => .lit
  | .const _ => .const
  | .forallE _ _ _ => .forallE
  | .app _ _ => .app
  | .letE _ _ _ _ => .letE
  | .mdata _ _ => .mdata
  | .proj _ _ _ => .proj

/-- Whether an `ExprKind` is directly handled by a Table 1 atomic tactic
(i.e., neither Invalid `.bvar`/`.mvar` nor Unfold `.letE`/`.mdata`). -/
@[expose] def ExprKind.isAtomicCovered : ExprKind → Prop
  | .sort | .lam | .fvar | .lit | .const | .forallE | .app | .proj => True
  | .bvar | .mvar | .letE | .mdata => False

instance (k : ExprKind) : Decidable k.isAtomicCovered := by
  cases k <;> unfold ExprKind.isAtomicCovered <;> infer_instance

/-- Structural size of an `NExpr`. -/
@[expose] def NExpr.size : NExpr → ℕ
  | .bvar _ | .mvar _ | .sort _ | .fvar _ | .lit _ | .const _ => 1
  | .lam _ d b | .forallE _ d b | .app d b => 1 + d.size + b.size
  | .letE _ t v b => 1 + t.size + v.size + b.size
  | .mdata _ b | .proj _ _ b => 1 + b.size

/-- Every `NExpr` has strictly positive structural size. -/
theorem NExpr.size_pos (e : NExpr) : 0 < e.size := by
  cases e <;> simp only [NExpr.size] <;> omega

/-- Finite set of metavariable identifiers occurring in an expression. -/
@[expose] def NExpr.mvars : NExpr → Finset ℕ
  | .mvar m => {m}
  | .bvar _ | .sort _ | .fvar _ | .lit _ | .const _ => ∅
  | .lam _ d b | .forallE _ d b | .app d b => d.mvars ∪ b.mvars
  | .letE _ t v b => t.mvars ∪ v.mvars ∪ b.mvars
  | .mdata _ b | .proj _ _ b => b.mvars

/-- Finite set of free variable identifiers occurring in an expression. -/
@[expose] def NExpr.fvars : NExpr → Finset ℕ
  | .fvar x => {x}
  | .bvar _ | .mvar _ | .sort _ | .lit _ | .const _ => ∅
  | .lam _ d b | .forallE _ d b | .app d b => d.fvars ∪ b.fvars
  | .letE _ t v b => t.fvars ∪ v.fvars ∪ b.fvars
  | .mdata _ b | .proj _ _ b => b.fvars

/-- Finite set of global constant identifiers occurring in an expression. -/
@[expose] def NExpr.consts : NExpr → Finset ℕ
  | .const c => {c}
  | .bvar _ | .mvar _ | .sort _ | .fvar _ | .lit _ => ∅
  | .lam _ d b | .forallE _ d b | .app d b => d.consts ∪ b.consts
  | .letE _ t v b => t.consts ∪ v.consts ∪ b.consts
  | .mdata _ b | .proj _ _ b => b.consts

/-- Finite set of sort universe levels occurring in an expression. -/
@[expose] def NExpr.sorts : NExpr → Finset ℕ
  | .sort u => {u}
  | .bvar _ | .mvar _ | .fvar _ | .lit _ | .const _ => ∅
  | .lam _ d b | .forallE _ d b | .app d b => d.sorts ∪ b.sorts
  | .letE _ t v b => t.sorts ∪ v.sorts ∪ b.sorts
  | .mdata _ b | .proj _ _ b => b.sorts

/-- Finite set of numeric literals occurring in an expression. -/
@[expose] def NExpr.lits : NExpr → Finset ℕ
  | .lit n => {n}
  | .bvar _ | .mvar _ | .sort _ | .fvar _ | .const _ => ∅
  | .lam _ d b | .forallE _ d b | .app d b => d.lits ∪ b.lits
  | .letE _ t v b => t.lits ∪ v.lits ∪ b.lits
  | .mdata _ b | .proj _ _ b => b.lits

/-- An expression has no metavariables (`mvars e = ∅`). -/
@[expose] def NExpr.HasNoMVar (e : NExpr) : Prop :=
  e.mvars = ∅

/-- An expression is unfolded (contains no `.letE` or `.mdata` constructors; Table 1). -/
@[expose] def NExpr.IsUnfolded : NExpr → Prop
  | .bvar _ | .mvar _ | .sort _ | .fvar _ | .lit _ | .const _ => True
  | .lam _ d b | .forallE _ d b | .app d b => d.IsUnfolded ∧ b.IsUnfolded
  | .letE _ _ _ _ | .mdata _ _ => False
  | .proj _ _ b => b.IsUnfolded

/-- Computable decidability of `NExpr.IsUnfolded`. -/
def NExpr.decidableIsUnfolded : (e : NExpr) → Decidable e.IsUnfolded
  | .bvar _ | .mvar _ | .sort _ | .fvar _ | .lit _ | .const _ => isTrue trivial
  | .letE _ _ _ _ | .mdata _ _ => isFalse (fun h => h)
  | .lam _ d b =>
    have := d.decidableIsUnfolded
    have := b.decidableIsUnfolded
    instDecidableAnd
  | .forallE _ d b =>
    have := d.decidableIsUnfolded
    have := b.decidableIsUnfolded
    instDecidableAnd
  | .app f a =>
    have := f.decidableIsUnfolded
    have := a.decidableIsUnfolded
    instDecidableAnd
  | .proj _ _ b => b.decidableIsUnfolded

instance (e : NExpr) : Decidable e.IsUnfolded := e.decidableIsUnfolded

/-- Bound-variable closure at depth `k`: every `.bvar i` satisfies `i < k`. -/
@[expose] def NExpr.IsClosedAt : NExpr → ℕ → Prop
  | .bvar i, k => i < k
  | .mvar _, _ | .sort _, _ | .fvar _, _ | .lit _, _ | .const _, _ => True
  | .lam _ d b, k => d.IsClosedAt k ∧ b.IsClosedAt (k + 1)
  | .forallE _ d b, k => d.IsClosedAt k ∧ b.IsClosedAt (k + 1)
  | .app f a, k => f.IsClosedAt k ∧ a.IsClosedAt k
  | .letE _ t v b, k => t.IsClosedAt k ∧ v.IsClosedAt k ∧ b.IsClosedAt (k + 1)
  | .mdata _ b, k | .proj _ _ b, k => b.IsClosedAt k

/-- An expression is closed (no dangling bound variables). -/
@[expose] def NExpr.IsClosed (e : NExpr) : Prop :=
  e.IsClosedAt 0

/-- Bound-variable closure is monotone in binder depth `k`. -/
theorem NExpr.IsClosedAt.mono {e : NExpr} {k₁ k₂ : ℕ} (h : e.IsClosedAt k₁) (hle : k₁ ≤ k₂) :
    e.IsClosedAt k₂ := by
  induction e generalizing k₁ k₂ with
  | bvar i => exact Nat.lt_of_lt_of_le h hle
  | mvar _ | sort _ | fvar _ | lit _ | const _ => trivial
  | lam _ _ _ ihd ihb => exact ⟨ihd h.1 hle, ihb h.2 (Nat.add_le_add_right hle 1)⟩
  | forallE _ _ _ ihd ihb => exact ⟨ihd h.1 hle, ihb h.2 (Nat.add_le_add_right hle 1)⟩
  | app _ _ ihf iha => exact ⟨ihf h.1 hle, iha h.2 hle⟩
  | letE _ _ _ _ iht ihv ihb =>
    exact ⟨iht h.1 hle, ihv h.2.1 hle, ihb h.2.2 (Nat.add_le_add_right hle 1)⟩
  | mdata _ _ ihb => exact ihb h hle
  | proj _ _ _ ihb => exact ihb h hle

/-- Shift all de Bruijn indices `≥ cutoff` upward by `d`. -/
@[expose] def NExpr.lift : NExpr → ℕ → ℕ → NExpr
  | .bvar i, d, cutoff => if cutoff ≤ i then .bvar (i + d) else .bvar i
  | .mvar m, _, _ => .mvar m
  | .sort u, _, _ => .sort u
  | .lam n dom b, d, cutoff => .lam n (dom.lift d cutoff) (b.lift d (cutoff + 1))
  | .fvar x, _, _ => .fvar x
  | .lit v, _, _ => .lit v
  | .const c, _, _ => .const c
  | .forallE n dom b, d, cutoff => .forallE n (dom.lift d cutoff) (b.lift d (cutoff + 1))
  | .app f a, d, cutoff => .app (f.lift d cutoff) (a.lift d cutoff)
  | .letE n t v b, d, cutoff =>
    .letE n (t.lift d cutoff) (v.lift d cutoff) (b.lift d (cutoff + 1))
  | .mdata md b, d, cutoff => .mdata md (b.lift d cutoff)
  | .proj s i b, d, cutoff => .proj s i (b.lift d cutoff)

/-- Shifting preserves unfoldedness. -/
theorem NExpr.IsUnfolded.lift {e : NExpr} {d cutoff : ℕ} (h : e.IsUnfolded) :
    (e.lift d cutoff).IsUnfolded := by
  induction e generalizing cutoff with
  | bvar i => simp only [NExpr.lift]; split_ifs <;> trivial
  | mvar _ | sort _ | fvar _ | lit _ | const _ => trivial
  | lam _ _ _ ihd ihb => exact ⟨ihd h.1, ihb h.2⟩
  | forallE _ _ _ ihd ihb => exact ⟨ihd h.1, ihb h.2⟩
  | app _ _ ihf iha => exact ⟨ihf h.1, iha h.2⟩
  | letE _ _ _ _ | mdata _ _ => exact False.elim h
  | proj _ _ _ ihb => exact ihb h

/-- Shifting a `k`-closed expression raises its closure bound to `k + d`. -/
theorem NExpr.IsClosedAt.lift {e : NExpr} {k d cutoff : ℕ} (h : e.IsClosedAt k) :
    (e.lift d cutoff).IsClosedAt (k + d) := by
  induction e generalizing k cutoff with
  | bvar i =>
    simp only [NExpr.lift]
    simp only [NExpr.IsClosedAt] at h
    split_ifs <;> simp only [NExpr.IsClosedAt] <;> omega
  | mvar _ | sort _ | fvar _ | lit _ | const _ => trivial
  | lam _ _ _ ihd ihb =>
    refine ⟨ihd h.1, ?_⟩
    have := ihb (k := k + 1) (cutoff := cutoff + 1) h.2
    rwa [Nat.add_right_comm] at this
  | forallE _ _ _ ihd ihb =>
    refine ⟨ihd h.1, ?_⟩
    have := ihb (k := k + 1) (cutoff := cutoff + 1) h.2
    rwa [Nat.add_right_comm] at this
  | app _ _ ihf iha => exact ⟨ihf h.1, iha h.2⟩
  | letE _ _ _ _ iht ihv ihb =>
    refine ⟨iht h.1, ihv h.2.1, ?_⟩
    have := ihb (k := k + 1) (cutoff := cutoff + 1) h.2.2
    rwa [Nat.add_right_comm] at this
  | mdata _ _ ihb => exact ihb h
  | proj _ _ _ ihb => exact ihb h

/-- Shifting preserves the metavariable set. -/
theorem NExpr.mvars_lift (e : NExpr) (d cutoff : ℕ) : (e.lift d cutoff).mvars = e.mvars := by
  induction e generalizing cutoff with
  | bvar i => simp only [NExpr.lift]; split_ifs <;> rfl
  | mvar _ | sort _ | fvar _ | lit _ | const _ => rfl
  | lam _ _ _ ihd ihb => simp [NExpr.lift, NExpr.mvars, ihd, ihb]
  | forallE _ _ _ ihd ihb => simp [NExpr.lift, NExpr.mvars, ihd, ihb]
  | app _ _ ihf iha => simp [NExpr.lift, NExpr.mvars, ihf, iha]
  | letE _ _ _ _ iht ihv ihb => simp [NExpr.lift, NExpr.mvars, iht, ihv, ihb]
  | mdata _ _ ihb => simp [NExpr.lift, NExpr.mvars, ihb]
  | proj _ _ _ ihb => simp [NExpr.lift, NExpr.mvars, ihb]

/-- Capture-avoiding de Bruijn substitution of `sub` for bound variable `k`. -/
@[expose] def NExpr.openRec : NExpr → ℕ → NExpr → NExpr
  | .bvar i, k, sub => if i = k then sub else if k < i then .bvar (i - 1) else .bvar i
  | .mvar m, _, _ => .mvar m
  | .sort u, _, _ => .sort u
  | .lam n d b, k, sub => .lam n (d.openRec k sub) (b.openRec (k + 1) (sub.lift 1 0))
  | .fvar x, _, _ => .fvar x
  | .lit v, _, _ => .lit v
  | .const c, _, _ => .const c
  | .forallE n d b, k, sub => .forallE n (d.openRec k sub) (b.openRec (k + 1) (sub.lift 1 0))
  | .app f a, k, sub => .app (f.openRec k sub) (a.openRec k sub)
  | .letE n t v b, k, sub =>
    .letE n (t.openRec k sub) (v.openRec k sub) (b.openRec (k + 1) (sub.lift 1 0))
  | .mdata md b, k, sub => .mdata md (b.openRec k sub)
  | .proj s i b, k, sub => .proj s i (b.openRec k sub)

/-- Open the outermost bound variable `bvar 0` with `sub`. -/
@[expose] def NExpr.open' (e sub : NExpr) : NExpr :=
  e.openRec 0 sub

/-- Opening a bound variable preserves unfoldedness when the replacement is unfolded. -/
theorem NExpr.IsUnfolded.openRec {e sub : NExpr} {k : ℕ}
    (he : e.IsUnfolded) (hs : sub.IsUnfolded) : (e.openRec k sub).IsUnfolded := by
  induction e generalizing k sub with
  | bvar i =>
    simp only [NExpr.openRec]
    split_ifs
    · exact hs
    · trivial
    · trivial
  | mvar _ | sort _ | fvar _ | lit _ | const _ => trivial
  | lam _ _ _ ihd ihb => exact ⟨ihd he.1 hs, ihb he.2 hs.lift⟩
  | forallE _ _ _ ihd ihb => exact ⟨ihd he.1 hs, ihb he.2 hs.lift⟩
  | app _ _ ihf iha => exact ⟨ihf he.1 hs, iha he.2 hs⟩
  | letE _ _ _ _ | mdata _ _ => exact False.elim he
  | proj _ _ _ ihb => exact ihb he hs

/-- Capture-avoiding opening maps `(k + 1)`-closed expressions to `k`-closed expressions. -/
theorem NExpr.IsClosedAt.openRec {e sub : NExpr} {j k : ℕ}
    (hjk : j ≤ k) (he : e.IsClosedAt (k + 1)) (hs : sub.IsClosedAt k) :
    (e.openRec j sub).IsClosedAt k := by
  induction e generalizing j k sub with
  | bvar i =>
    simp only [NExpr.openRec]
    simp only [NExpr.IsClosedAt] at he
    split_ifs with h1 h2
    · exact hs
    · simp only [NExpr.IsClosedAt]; omega
    · simp only [NExpr.IsClosedAt]; omega
  | mvar _ | sort _ | fvar _ | lit _ | const _ => trivial
  | lam _ _ _ ihd ihb =>
    exact ⟨ihd hjk he.1 hs, ihb (Nat.add_le_add_right hjk 1) he.2 hs.lift⟩
  | forallE _ _ _ ihd ihb =>
    exact ⟨ihd hjk he.1 hs, ihb (Nat.add_le_add_right hjk 1) he.2 hs.lift⟩
  | app _ _ ihf iha => exact ⟨ihf hjk he.1 hs, iha hjk he.2 hs⟩
  | letE _ _ _ _ iht ihv ihb =>
    exact ⟨iht hjk he.1 hs, ihv hjk he.2.1 hs, ihb (Nat.add_le_add_right hjk 1) he.2.2 hs.lift⟩
  | mdata _ _ ihb => exact ihb hjk he hs
  | proj _ _ _ ihb => exact ihb hjk he hs

/-- Metavariables of `e.openRec k sub` are contained in `e.mvars ∪ sub.mvars`. -/
theorem NExpr.mvars_openRec_subset (e : NExpr) (k : ℕ) (sub : NExpr) :
    (e.openRec k sub).mvars ⊆ e.mvars ∪ sub.mvars := by
  induction e generalizing k sub with
  | bvar i =>
    simp only [NExpr.openRec]
    split_ifs <;> simp [NExpr.mvars]
  | mvar _ | sort _ | fvar _ | lit _ | const _ =>
    simp [NExpr.openRec, NExpr.mvars]
  | lam _ d b ihd ihb =>
    intro x hx
    simp only [NExpr.openRec, NExpr.mvars, Finset.mem_union] at hx ⊢
    rcases hx with hx | hx
    · rcases Finset.mem_union.mp (ihd k sub hx) with h1 | h2
      · exact Or.inl (Or.inl h1)
      · exact Or.inr h2
    · have hsub := ihb (k + 1) (sub.lift 1 0) hx
      rw [NExpr.mvars_lift] at hsub
      rcases Finset.mem_union.mp hsub with h1 | h2
      · exact Or.inl (Or.inr h1)
      · exact Or.inr h2
  | forallE _ d b ihd ihb =>
    intro x hx
    simp only [NExpr.openRec, NExpr.mvars, Finset.mem_union] at hx ⊢
    rcases hx with hx | hx
    · rcases Finset.mem_union.mp (ihd k sub hx) with h1 | h2
      · exact Or.inl (Or.inl h1)
      · exact Or.inr h2
    · have hsub := ihb (k + 1) (sub.lift 1 0) hx
      rw [NExpr.mvars_lift] at hsub
      rcases Finset.mem_union.mp hsub with h1 | h2
      · exact Or.inl (Or.inr h1)
      · exact Or.inr h2
  | app f a ihf iha =>
    intro x hx
    simp only [NExpr.openRec, NExpr.mvars, Finset.mem_union] at hx ⊢
    rcases hx with hx | hx
    · rcases Finset.mem_union.mp (ihf k sub hx) with h1 | h2
      · exact Or.inl (Or.inl h1)
      · exact Or.inr h2
    · rcases Finset.mem_union.mp (iha k sub hx) with h1 | h2
      · exact Or.inl (Or.inr h1)
      · exact Or.inr h2
  | letE _ t v b iht ihv ihb =>
    intro x hx
    simp only [NExpr.openRec, NExpr.mvars, Finset.mem_union] at hx ⊢
    rcases hx with (hx | hx) | hx
    · rcases Finset.mem_union.mp (iht k sub hx) with h1 | h2
      · exact Or.inl (Or.inl (Or.inl h1))
      · exact Or.inr h2
    · rcases Finset.mem_union.mp (ihv k sub hx) with h1 | h2
      · exact Or.inl (Or.inl (Or.inr h1))
      · exact Or.inr h2
    · have hsub := ihb (k + 1) (sub.lift 1 0) hx
      rw [NExpr.mvars_lift] at hsub
      rcases Finset.mem_union.mp hsub with h1 | h2
      · exact Or.inl (Or.inr h1)
      · exact Or.inr h2
  | mdata _ _ ihb => exact ihb k sub
  | proj _ _ _ ihb => exact ihb k sub

/-- Opening preserves `HasNoMVar` when both operands are metavariable-free. -/
theorem NExpr.HasNoMVar.openRec {e sub : NExpr} {k : ℕ}
    (he : e.HasNoMVar) (hs : sub.HasNoMVar) : (e.openRec k sub).HasNoMVar := by
  unfold NExpr.HasNoMVar at *
  apply Finset.subset_empty.mp
  calc (e.openRec k sub).mvars ⊆ e.mvars ∪ sub.mvars := e.mvars_openRec_subset k sub
    _ = ∅ := by simp [he, hs]

/-- Opening with a free variable preserves exact structural size. -/
theorem NExpr.size_openRec_fvar (e : NExpr) (k x : ℕ) :
    (e.openRec k (.fvar x)).size = e.size := by
  induction e generalizing k with
  | bvar i =>
    simp only [NExpr.openRec]
    split_ifs <;> simp [NExpr.size]
  | mvar _ | sort _ | fvar _ | lit _ | const _ => rfl
  | lam _ _ _ ihd ihb => simp [NExpr.openRec, NExpr.lift, NExpr.size, ihd, ihb]
  | forallE _ _ _ ihd ihb => simp [NExpr.openRec, NExpr.lift, NExpr.size, ihd, ihb]
  | app _ _ ihf iha => simp [NExpr.openRec, NExpr.size, ihf, iha]
  | letE _ _ _ _ iht ihv ihb => simp [NExpr.openRec, NExpr.lift, NExpr.size, iht, ihv, ihb]
  | mdata _ _ ihb => simp [NExpr.openRec, NExpr.size, ihb]
  | proj _ _ _ ihb => simp [NExpr.openRec, NExpr.size, ihb]

/-- Close free variable `x` into de Bruijn bound variable `k` (locally nameless abstraction). -/
@[expose] def NExpr.closeRec : NExpr → ℕ → ℕ → NExpr
  | .bvar i, k, _ => if k ≤ i then .bvar (i + 1) else .bvar i
  | .fvar y, k, x => if y = x then .bvar k else .fvar y
  | .mvar m, _, _ => .mvar m
  | .sort u, _, _ => .sort u
  | .lam n d b, k, x => .lam n (d.closeRec k x) (b.closeRec (k + 1) x)
  | .lit v, _, _ => .lit v
  | .const c, _, _ => .const c
  | .forallE n d b, k, x => .forallE n (d.closeRec k x) (b.closeRec (k + 1) x)
  | .app f a, k, x => .app (f.closeRec k x) (a.closeRec k x)
  | .letE n t v b, k, x => .letE n (t.closeRec k x) (v.closeRec k x) (b.closeRec (k + 1) x)
  | .mdata md b, k, x => .mdata md (b.closeRec k x)
  | .proj s i b, k, x => .proj s i (b.closeRec k x)

/-- Closing a fresh free variable opened at `k` recovers the exact original expression. -/
theorem NExpr.closeRec_openRec_fvar {e : NExpr} {k x : ℕ} (hx : x ∉ e.fvars) :
    (e.openRec k (.fvar x)).closeRec k x = e := by
  induction e generalizing k with
  | bvar i =>
    simp only [NExpr.openRec]
    split_ifs with h1 h2
    · subst h1; simp [NExpr.closeRec]
    · simp only [NExpr.closeRec]
      have : k ≤ i - 1 := by omega
      simp [this]; omega
    · simp only [NExpr.closeRec]
      have : ¬ k ≤ i := by omega
      simp [this]
  | fvar y =>
    simp only [NExpr.fvars, Finset.mem_singleton] at hx
    simp [NExpr.openRec, NExpr.closeRec, Ne.symm hx]
  | mvar _ | sort _ | lit _ | const _ => rfl
  | lam _ _ _ ihd ihb =>
    simp only [NExpr.fvars, Finset.mem_union, not_or] at hx
    simp [NExpr.openRec, NExpr.lift, NExpr.closeRec, ihd hx.1, ihb hx.2]
  | forallE _ _ _ ihd ihb =>
    simp only [NExpr.fvars, Finset.mem_union, not_or] at hx
    simp [NExpr.openRec, NExpr.lift, NExpr.closeRec, ihd hx.1, ihb hx.2]
  | app _ _ ihf iha =>
    simp only [NExpr.fvars, Finset.mem_union, not_or] at hx
    simp [NExpr.openRec, NExpr.closeRec, ihf hx.1, iha hx.2]
  | letE _ _ _ _ iht ihv ihb =>
    simp only [NExpr.fvars, Finset.mem_union, not_or] at hx
    simp [NExpr.openRec, NExpr.lift, NExpr.closeRec, iht hx.1.1, ihv hx.1.2, ihb hx.2]
  | mdata _ _ ihb => simp [NExpr.openRec, NExpr.closeRec, ihb hx]
  | proj _ _ _ ihb => simp [NExpr.openRec, NExpr.closeRec, ihb hx]

/-- Substitute free variable `x` with `sub`. -/
@[expose] def NExpr.substFVar : NExpr → ℕ → NExpr → NExpr
  | .fvar y, x, sub => if y = x then sub else .fvar y
  | .bvar i, _, _ => .bvar i
  | .mvar m, _, _ => .mvar m
  | .sort u, _, _ => .sort u
  | .lam n d b, x, sub => .lam n (d.substFVar x sub) (b.substFVar x sub)
  | .lit v, _, _ => .lit v
  | .const c, _, _ => .const c
  | .forallE n d b, x, sub => .forallE n (d.substFVar x sub) (b.substFVar x sub)
  | .app f a, x, sub => .app (f.substFVar x sub) (a.substFVar x sub)
  | .letE n t v b, x, sub =>
    .letE n (t.substFVar x sub) (v.substFVar x sub) (b.substFVar x sub)
  | .mdata md b, x, sub => .mdata md (b.substFVar x sub)
  | .proj s i b, x, sub => .proj s i (b.substFVar x sub)

/-- Substituting a free variable that does not occur in `e` leaves `e` unchanged. -/
theorem NExpr.substFVar_of_notMem {e sub : NExpr} {x : ℕ} (hx : x ∉ e.fvars) :
    e.substFVar x sub = e := by
  induction e with
  | fvar y =>
    simp only [NExpr.fvars, Finset.mem_singleton] at hx
    simp [NExpr.substFVar, Ne.symm hx]
  | bvar _ | mvar _ | sort _ | lit _ | const _ => rfl
  | lam _ _ _ ihd ihb =>
    simp only [NExpr.fvars, Finset.mem_union, not_or] at hx
    simp [NExpr.substFVar, ihd hx.1, ihb hx.2]
  | forallE _ _ _ ihd ihb =>
    simp only [NExpr.fvars, Finset.mem_union, not_or] at hx
    simp [NExpr.substFVar, ihd hx.1, ihb hx.2]
  | app _ _ ihf iha =>
    simp only [NExpr.fvars, Finset.mem_union, not_or] at hx
    simp [NExpr.substFVar, ihf hx.1, iha hx.2]
  | letE _ _ _ _ iht ihv ihb =>
    simp only [NExpr.fvars, Finset.mem_union, not_or] at hx
    simp [NExpr.substFVar, iht hx.1.1, ihv hx.1.2, ihb hx.2]
  | mdata _ _ ihb => simp [NExpr.substFVar, ihb hx]
  | proj _ _ _ ihb => simp [NExpr.substFVar, ihb hx]

/-- One-pass metavariable instantiation using assignment map `σ`. -/
@[expose] def NExpr.instantiateOnce : NExpr → (ℕ → Option NExpr) → NExpr
  | .mvar m, σ => match σ m with | some e => e | none => .mvar m
  | .bvar i, _ => .bvar i
  | .sort u, _ => .sort u
  | .lam n d b, σ => .lam n (d.instantiateOnce σ) (b.instantiateOnce σ)
  | .fvar x, _ => .fvar x
  | .lit v, _ => .lit v
  | .const c, _ => .const c
  | .forallE n d b, σ => .forallE n (d.instantiateOnce σ) (b.instantiateOnce σ)
  | .app f a, σ => .app (f.instantiateOnce σ) (a.instantiateOnce σ)
  | .letE n t v b, σ =>
    .letE n (t.instantiateOnce σ) (v.instantiateOnce σ) (b.instantiateOnce σ)
  | .mdata md b, σ => .mdata md (b.instantiateOnce σ)
  | .proj s i b, σ => .proj s i (b.instantiateOnce σ)

/-- Fuel-bounded maximal metavariable instantiation (`main.tex:1010–1025`). -/
@[expose] def NExpr.maxInstantiate (e : NExpr) (σ : ℕ → Option NExpr) : ℕ → NExpr
  | 0 => e
  | k + 1 => (e.instantiateOnce σ).maxInstantiate σ k

/-- If no metavariable in `e` is assigned by `σ`, `instantiateOnce` is the identity. -/
theorem NExpr.instantiateOnce_eq_self {σ : ℕ → Option NExpr} {e : NExpr}
    (h : ∀ m ∈ e.mvars, σ m = none) : e.instantiateOnce σ = e := by
  induction e with
  | mvar m =>
    have hm : σ m = none := h m (by simp [NExpr.mvars])
    simp [NExpr.instantiateOnce, hm]
  | bvar _ | sort _ | fvar _ | lit _ | const _ => rfl
  | lam _ _ _ ihd ihb =>
    simp only [NExpr.instantiateOnce]
    rw [ihd (fun m hm => h m (by simp [NExpr.mvars, hm])),
        ihb (fun m hm => h m (by simp [NExpr.mvars, hm]))]
  | forallE _ _ _ ihd ihb =>
    simp only [NExpr.instantiateOnce]
    rw [ihd (fun m hm => h m (by simp [NExpr.mvars, hm])),
        ihb (fun m hm => h m (by simp [NExpr.mvars, hm]))]
  | app _ _ ihf iha =>
    simp only [NExpr.instantiateOnce]
    rw [ihf (fun m hm => h m (by simp [NExpr.mvars, hm])),
        iha (fun m hm => h m (by simp [NExpr.mvars, hm]))]
  | letE _ _ _ _ iht ihv ihb =>
    simp only [NExpr.instantiateOnce]
    rw [iht (fun m hm => h m (by simp [NExpr.mvars, hm])),
        ihv (fun m hm => h m (by simp [NExpr.mvars, hm])),
        ihb (fun m hm => h m (by simp [NExpr.mvars, hm]))]
  | mdata _ _ ihb => simp only [NExpr.instantiateOnce]; rw [ihb h]
  | proj _ _ _ ihb => simp only [NExpr.instantiateOnce]; rw [ihb h]

/-- If `e` has no metavariables, `maxInstantiate` leaves `e` unchanged for any fuel. -/
theorem NExpr.maxInstantiate_of_hasNoMVar {σ : ℕ → Option NExpr} {e : NExpr}
    (h : e.HasNoMVar) (fuel : ℕ) : e.maxInstantiate σ fuel = e := by
  induction fuel with
  | zero => rfl
  | succ k ih =>
    simp only [NExpr.maxInstantiate]
    rw [NExpr.instantiateOnce_eq_self]
    · exact ih
    · intro m hm; simp only [NExpr.HasNoMVar] at h; simp [h] at hm

/-- Table 1 unfolding (`main.tex:476–477, 483–485`): eliminates all `.letE` and `.mdata`
constructors. -/
@[expose] def NExpr.unfold : NExpr → NExpr
  | .bvar i => .bvar i
  | .mvar m => .mvar m
  | .sort u => .sort u
  | .lam n d b => .lam n d.unfold b.unfold
  | .fvar x => .fvar x
  | .lit v => .lit v
  | .const c => .const c
  | .forallE n d b => .forallE n d.unfold b.unfold
  | .app f a => .app f.unfold a.unfold
  | .letE _ _ v b => b.unfold.open' v.unfold
  | .mdata _ b => b.unfold
  | .proj s i b => .proj s i b.unfold

/-- Unfolding produces a `.letE`-free and `.mdata`-free expression (Table 1). -/
theorem NExpr.unfold_isUnfolded (e : NExpr) : e.unfold.IsUnfolded := by
  induction e with
  | bvar _ | mvar _ | sort _ | fvar _ | lit _ | const _ => trivial
  | lam _ _ _ ihd ihb => exact ⟨ihd, ihb⟩
  | forallE _ _ _ ihd ihb => exact ⟨ihd, ihb⟩
  | app _ _ ihf iha => exact ⟨ihf, iha⟩
  | letE _ _ _ _ _ ihv ihb => exact ihb.openRec ihv
  | mdata _ _ ihb => exact ihb
  | proj _ _ _ ihb => exact ihb

/-- Unfolding is the identity on already-unfolded expressions. -/
theorem NExpr.unfold_of_isUnfolded {e : NExpr} (h : e.IsUnfolded) : e.unfold = e := by
  induction e with
  | bvar _ | mvar _ | sort _ | fvar _ | lit _ | const _ => rfl
  | lam _ _ _ ihd ihb => simp [NExpr.unfold, ihd h.1, ihb h.2]
  | forallE _ _ _ ihd ihb => simp [NExpr.unfold, ihd h.1, ihb h.2]
  | app _ _ ihf iha => simp [NExpr.unfold, ihf h.1, iha h.2]
  | letE _ _ _ _ | mdata _ _ => exact False.elim h
  | proj _ _ _ ihb => simp [NExpr.unfold, ihb h]

/-- Unfolding is idempotent. -/
theorem NExpr.unfold_unfold (e : NExpr) : e.unfold.unfold = e.unfold :=
  NExpr.unfold_of_isUnfolded (NExpr.unfold_isUnfolded e)

/-- Unfolding preserves bound-variable closure at every depth `k`. -/
theorem NExpr.IsClosedAt.unfold {e : NExpr} {k : ℕ} (h : e.IsClosedAt k) :
    e.unfold.IsClosedAt k := by
  induction e generalizing k with
  | bvar _ => exact h
  | mvar _ | sort _ | fvar _ | lit _ | const _ => trivial
  | lam _ _ _ ihd ihb => exact ⟨ihd h.1, ihb h.2⟩
  | forallE _ _ _ ihd ihb => exact ⟨ihd h.1, ihb h.2⟩
  | app _ _ ihf iha => exact ⟨ihf h.1, iha h.2⟩
  | letE _ _ _ _ _ ihv ihb => exact (ihb h.2.2).openRec (Nat.zero_le k) (ihv h.2.1)
  | mdata _ _ ihb => exact ihb h
  | proj _ _ _ ihb => exact ihb h

/-- Unfolding preserves metavariable-freeness. -/
theorem NExpr.HasNoMVar.unfold {e : NExpr} (h : e.HasNoMVar) : e.unfold.HasNoMVar := by
  induction e with
  | bvar _ | mvar _ | sort _ | fvar _ | lit _ | const _ => exact h
  | lam _ _ _ ihd ihb =>
    simp only [NExpr.HasNoMVar, NExpr.mvars, Finset.union_eq_empty] at h
    simp only [NExpr.HasNoMVar, NExpr.unfold, NExpr.mvars, Finset.union_eq_empty]
    exact ⟨ihd h.1, ihb h.2⟩
  | forallE _ _ _ ihd ihb =>
    simp only [NExpr.HasNoMVar, NExpr.mvars, Finset.union_eq_empty] at h
    simp only [NExpr.HasNoMVar, NExpr.unfold, NExpr.mvars, Finset.union_eq_empty]
    exact ⟨ihd h.1, ihb h.2⟩
  | app _ _ ihf iha =>
    simp only [NExpr.HasNoMVar, NExpr.mvars, Finset.union_eq_empty] at h
    simp only [NExpr.HasNoMVar, NExpr.unfold, NExpr.mvars, Finset.union_eq_empty]
    exact ⟨ihf h.1, iha h.2⟩
  | letE _ _ _ _ _ ihv ihb =>
    simp only [NExpr.HasNoMVar, NExpr.mvars, Finset.union_eq_empty] at h
    exact (ihb h.2).openRec (ihv h.1.2)
  | mdata _ _ ihb => exact ihb h
  | proj _ _ _ ihb => exact ihb h

/-- Table 1 top-level completeness (`main.tex:461–488, 522–529`): every closed, metavariable-free
expression, after Table 1 unfolding, has a top-level constructor directly covered by an atomic
tactic (neither Invalid `.bvar`/`.mvar` nor Unfold `.letE`/`.mdata`). -/
theorem NExpr.unfold_topLevel_atomic {e : NExpr} (hc : e.IsClosed) (hm : e.HasNoMVar) :
    e.unfold.kind.isAtomicCovered := by
  have hu := e.unfold_isUnfolded
  have hcu : e.unfold.IsClosed := hc.unfold
  have hmu : e.unfold.HasNoMVar := hm.unfold
  cases he : e.unfold with
  | bvar i =>
    rw [he] at hcu
    exact absurd hcu (Nat.not_lt_zero i)
  | mvar m =>
    rw [he] at hmu
    simp [NExpr.HasNoMVar, NExpr.mvars] at hmu
  | letE _ _ _ _ => rw [he] at hu; exact False.elim hu
  | mdata _ _ => rw [he] at hu; exact False.elim hu
  | sort _ | lam _ _ _ | fvar _ | lit _ | const _ | forallE _ _ _ | app _ _ | proj _ _ _ =>
    trivial

/-! ### Binder-Name Erasure and Alpha-Equivalence (`Cslib.HasAlphaEquiv`) -/

/-- Erase presentational binder names while keeping de Bruijn structure (`main.tex:1051–1055`). -/
@[expose] def NExpr.eraseNames : NExpr → NExpr
  | .bvar i => .bvar i
  | .mvar m => .mvar m
  | .sort u => .sort u
  | .lam _ d b => .lam "" d.eraseNames b.eraseNames
  | .fvar x => .fvar x
  | .lit v => .lit v
  | .const c => .const c
  | .forallE _ d b => .forallE "" d.eraseNames b.eraseNames
  | .app f a => .app f.eraseNames a.eraseNames
  | .letE _ t v b => .letE "" t.eraseNames v.eraseNames b.eraseNames
  | .mdata md b => .mdata md b.eraseNames
  | .proj s i b => .proj s i b.eraseNames

/-- Binder-name erasure is idempotent. -/
theorem NExpr.eraseNames_eraseNames (e : NExpr) : e.eraseNames.eraseNames = e.eraseNames := by
  induction e with
  | bvar _ | mvar _ | sort _ | fvar _ | lit _ | const _ => rfl
  | lam _ _ _ ihd ihb => simp [NExpr.eraseNames, ihd, ihb]
  | forallE _ _ _ ihd ihb => simp [NExpr.eraseNames, ihd, ihb]
  | app _ _ ihf iha => simp [NExpr.eraseNames, ihf, iha]
  | letE _ _ _ _ iht ihv ihb => simp [NExpr.eraseNames, iht, ihv, ihb]
  | mdata _ _ ihb => simp [NExpr.eraseNames, ihb]
  | proj _ _ _ ihb => simp [NExpr.eraseNames, ihb]

/-- Binder-name erasure commutes with `lift`. -/
theorem NExpr.eraseNames_lift (e : NExpr) (d cutoff : ℕ) :
    (e.lift d cutoff).eraseNames = e.eraseNames.lift d cutoff := by
  induction e generalizing cutoff with
  | bvar i => simp only [NExpr.lift, NExpr.eraseNames]; split_ifs <;> rfl
  | mvar _ | sort _ | fvar _ | lit _ | const _ => rfl
  | lam _ _ _ ihd ihb => simp [NExpr.lift, NExpr.eraseNames, ihd, ihb]
  | forallE _ _ _ ihd ihb => simp [NExpr.lift, NExpr.eraseNames, ihd, ihb]
  | app _ _ ihf iha => simp [NExpr.lift, NExpr.eraseNames, ihf, iha]
  | letE _ _ _ _ iht ihv ihb => simp [NExpr.lift, NExpr.eraseNames, iht, ihv, ihb]
  | mdata _ _ ihb => simp [NExpr.lift, NExpr.eraseNames, ihb]
  | proj _ _ _ ihb => simp [NExpr.lift, NExpr.eraseNames, ihb]

/-- Binder-name erasure commutes with `openRec`. -/
theorem NExpr.eraseNames_openRec (e : NExpr) (k : ℕ) (sub : NExpr) :
    (e.openRec k sub).eraseNames = e.eraseNames.openRec k sub.eraseNames := by
  induction e generalizing k sub with
  | bvar i => simp only [NExpr.openRec, NExpr.eraseNames]; split_ifs <;> rfl
  | mvar _ | sort _ | fvar _ | lit _ | const _ => rfl
  | lam _ _ _ ihd ihb =>
    simp [NExpr.openRec, NExpr.eraseNames, ihd, ihb, NExpr.eraseNames_lift]
  | forallE _ _ _ ihd ihb =>
    simp [NExpr.openRec, NExpr.eraseNames, ihd, ihb, NExpr.eraseNames_lift]
  | app _ _ ihf iha => simp [NExpr.openRec, NExpr.eraseNames, ihf, iha]
  | letE _ _ _ _ iht ihv ihb =>
    simp [NExpr.openRec, NExpr.eraseNames, iht, ihv, ihb, NExpr.eraseNames_lift]
  | mdata _ _ ihb => simp [NExpr.openRec, NExpr.eraseNames, ihb]
  | proj _ _ _ ihb => simp [NExpr.openRec, NExpr.eraseNames, ihb]

/-- Binder-name erasure commutes with Table 1 unfolding. -/
theorem NExpr.eraseNames_unfold (e : NExpr) : e.unfold.eraseNames = e.eraseNames.unfold := by
  induction e with
  | bvar _ | mvar _ | sort _ | fvar _ | lit _ | const _ => rfl
  | lam _ _ _ ihd ihb => simp [NExpr.unfold, NExpr.eraseNames, ihd, ihb]
  | forallE _ _ _ ihd ihb => simp [NExpr.unfold, NExpr.eraseNames, ihd, ihb]
  | app _ _ ihf iha => simp [NExpr.unfold, NExpr.eraseNames, ihf, iha]
  | letE _ _ _ _ _ ihv ihb =>
    simp [NExpr.unfold, NExpr.open', NExpr.eraseNames, NExpr.eraseNames_openRec, ihv, ihb]
  | mdata _ _ ihb => simp [NExpr.unfold, NExpr.eraseNames, ihb]
  | proj _ _ _ ihb => simp [NExpr.unfold, NExpr.eraseNames, ihb]

/-- Alpha-equivalence of `NExpr`: structural equality up to bound variable names
(`main.tex:1051–1055`). -/
@[expose] def NExpr.AlphaEquiv (e₁ e₂ : NExpr) : Prop :=
  e₁.eraseNames = e₂.eraseNames

instance instHasAlphaEquivNExpr : Cslib.HasAlphaEquiv NExpr where
  AlphaEquiv := NExpr.AlphaEquiv

/-- Alpha-equivalence on `NExpr` is an equivalence relation. -/
theorem NExpr.alphaEquiv_equivalence : Equivalence NExpr.AlphaEquiv :=
  ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩

/-- Renaming a lambda binder produces an alpha-equivalent expression. -/
theorem NExpr.alphaEquiv_lam_rename (n₁ n₂ : String) (d b : NExpr) :
    Cslib.HasAlphaEquiv.AlphaEquiv (NExpr.lam n₁ d b) (NExpr.lam n₂ d b) :=
  rfl

/-- Renaming a forall binder produces an alpha-equivalent expression. -/
theorem NExpr.alphaEquiv_forallE_rename (n₁ n₂ : String) (d b : NExpr) :
    Cslib.HasAlphaEquiv.AlphaEquiv (NExpr.forallE n₁ d b) (NExpr.forallE n₂ d b) :=
  rfl

/-- Unfolding preserves alpha-equivalence. -/
theorem NExpr.AlphaEquiv.unfold {e₁ e₂ : NExpr} (h : e₁.AlphaEquiv e₂) :
    e₁.unfold.AlphaEquiv e₂.unfold := by
  unfold NExpr.AlphaEquiv at *
  rw [NExpr.eraseNames_unfold, NExpr.eraseNames_unfold, h]

/-! ### Subexpression Loci, Rewriting, Disjoint Commutation, and Generalization -/

/-- Single child-step direction inside an `NExpr` tree (for positional tactics `rewritePos`
and `generalizeAt`; `main.tex:697–725`). -/
inductive Dir : Type
  /-- Domain child of `lam` or `forallE`. -/
  | dom
  /-- Body child of `lam` or `forallE`. -/
  | body
  /-- Function child of `app`. -/
  | fn
  /-- Argument child of `app`. -/
  | arg
  /-- Type child of `letE`. -/
  | letTy
  /-- Value child of `letE`. -/
  | letVal
  /-- Body child of `letE`. -/
  | letBody
  /-- Inner expression of `mdata`. -/
  | mdataBody
  /-- Target expression of `proj`. -/
  | projBody
  deriving DecidableEq, Repr

/-- A subexpression position (locus) in an expression tree (`main.tex:698–725, 1060–1061`). -/
abbrev Locus : Type := List Dir

/-- Two loci have disjoint areas of effect when neither is a prefix of the other
(`main.tex:919–926`). -/
@[expose] def DisjointLoci (p q : Locus) : Prop :=
  ¬ p <+: q ∧ ¬ q <+: p

/-- Retrieve the subexpression at locus `p`, or `none` if `p` is invalid in `e`. -/
@[expose] def NExpr.subexprAt (e : NExpr) : Locus → Option NExpr
  | [] => some e
  | dir :: ps =>
    match e, dir with
    | .lam _ d _, .dom => d.subexprAt ps
    | .lam _ _ b, .body => b.subexprAt ps
    | .forallE _ d _, .dom => d.subexprAt ps
    | .forallE _ _ b, .body => b.subexprAt ps
    | .app f _, .fn => f.subexprAt ps
    | .app _ a, .arg => a.subexprAt ps
    | .letE _ t _ _, .letTy => t.subexprAt ps
    | .letE _ _ v _, .letVal => v.subexprAt ps
    | .letE _ _ _ b, .letBody => b.subexprAt ps
    | .mdata _ b, .mdataBody => b.subexprAt ps
    | .proj _ _ b, .projBody => b.subexprAt ps
    | _, _ => none

/-- Replace the subexpression at locus `p` with `r`, returning `none` if `p` is invalid in `e`. -/
@[expose] def NExpr.replaceAt (e : NExpr) : Locus → NExpr → Option NExpr
  | [], r => some r
  | dir :: ps, r =>
    match e, dir with
    | .lam n d b, .dom => (d.replaceAt ps r).map (fun d' => .lam n d' b)
    | .lam n d b, .body => (b.replaceAt ps r).map (fun b' => .lam n d b')
    | .forallE n d b, .dom => (d.replaceAt ps r).map (fun d' => .forallE n d' b)
    | .forallE n d b, .body => (b.replaceAt ps r).map (fun b' => .forallE n d b')
    | .app f a, .fn => (f.replaceAt ps r).map (fun f' => .app f' a)
    | .app f a, .arg => (a.replaceAt ps r).map (fun a' => .app f a')
    | .letE n t v b, .letTy => (t.replaceAt ps r).map (fun t' => .letE n t' v b)
    | .letE n t v b, .letVal => (v.replaceAt ps r).map (fun v' => .letE n t v' b)
    | .letE n t v b, .letBody => (b.replaceAt ps r).map (fun b' => .letE n t v b')
    | .mdata md b, .mdataBody => (b.replaceAt ps r).map (fun b' => .mdata md b')
    | .proj s i b, .projBody => (b.replaceAt ps r).map (fun b' => .proj s i b')
    | _, _ => none

/-- Finite set of all valid subexpression loci in `e`. -/
@[expose] def NExpr.loci : NExpr → Finset Locus
  | .bvar _ | .mvar _ | .sort _ | .fvar _ | .lit _ | .const _ => {[]}
  | .lam _ d b | .forallE _ d b =>
    insert [] ((d.loci.image (.dom :: ·)) ∪ (b.loci.image (.body :: ·)))
  | .app f a =>
    insert [] ((f.loci.image (.fn :: ·)) ∪ (a.loci.image (.arg :: ·)))
  | .letE _ t v b =>
    insert [] ((t.loci.image (.letTy :: ·)) ∪
      ((v.loci.image (.letVal :: ·)) ∪ (b.loci.image (.letBody :: ·))))
  | .mdata _ b => insert [] (b.loci.image (.mdataBody :: ·))
  | .proj _ _ b => insert [] (b.loci.image (.projBody :: ·))

/-- Membership in `e.loci` characterizes exact validity of `e.subexprAt p`. -/
theorem NExpr.mem_loci_iff (e : NExpr) (p : Locus) :
    p ∈ e.loci ↔ (e.subexprAt p).isSome := by
  induction e generalizing p with
  | bvar _ | mvar _ | sort _ | fvar _ | lit _ | const _ =>
    cases p with
    | nil => simp [NExpr.loci, NExpr.subexprAt]
    | cons _ _ => simp [NExpr.loci, NExpr.subexprAt]
  | lam _ _ _ ihd ihb =>
    cases p with
    | nil => simp [NExpr.loci, NExpr.subexprAt]
    | cons dir ps => cases dir <;> simp [NExpr.loci, NExpr.subexprAt, ihd, ihb]
  | forallE _ _ _ ihd ihb =>
    cases p with
    | nil => simp [NExpr.loci, NExpr.subexprAt]
    | cons dir ps => cases dir <;> simp [NExpr.loci, NExpr.subexprAt, ihd, ihb]
  | app _ _ ihf iha =>
    cases p with
    | nil => simp [NExpr.loci, NExpr.subexprAt]
    | cons dir ps => cases dir <;> simp [NExpr.loci, NExpr.subexprAt, ihf, iha]
  | letE _ _ _ _ iht ihv ihb =>
    cases p with
    | nil => simp [NExpr.loci, NExpr.subexprAt]
    | cons dir ps => cases dir <;> simp [NExpr.loci, NExpr.subexprAt, iht, ihv, ihb]
  | mdata _ _ ihb =>
    cases p with
    | nil => simp [NExpr.loci, NExpr.subexprAt]
    | cons dir ps => cases dir <;> simp [NExpr.loci, NExpr.subexprAt, ihb]
  | proj _ _ _ ihb =>
    cases p with
    | nil => simp [NExpr.loci, NExpr.subexprAt]
    | cons dir ps => cases dir <;> simp [NExpr.loci, NExpr.subexprAt, ihb]

/-- `replaceAt` succeeds if and only if `p` is a valid locus of `e`. -/
theorem NExpr.replaceAt_isSome_iff (e : NExpr) (p : Locus) (r : NExpr) :
    (e.replaceAt p r).isSome ↔ p ∈ e.loci := by
  rw [NExpr.mem_loci_iff]
  induction e generalizing p with
  | bvar _ | mvar _ | sort _ | fvar _ | lit _ | const _ =>
    cases p <;> simp [NExpr.replaceAt, NExpr.subexprAt]
  | lam _ _ _ ihd ihb =>
    cases p with
    | nil => simp [NExpr.replaceAt, NExpr.subexprAt]
    | cons dir ps => cases dir <;> simp [NExpr.replaceAt, NExpr.subexprAt, ihd, ihb]
  | forallE _ _ _ ihd ihb =>
    cases p with
    | nil => simp [NExpr.replaceAt, NExpr.subexprAt]
    | cons dir ps => cases dir <;> simp [NExpr.replaceAt, NExpr.subexprAt, ihd, ihb]
  | app _ _ ihf iha =>
    cases p with
    | nil => simp [NExpr.replaceAt, NExpr.subexprAt]
    | cons dir ps => cases dir <;> simp [NExpr.replaceAt, NExpr.subexprAt, ihf, iha]
  | letE _ _ _ _ iht ihv ihb =>
    cases p with
    | nil => simp [NExpr.replaceAt, NExpr.subexprAt]
    | cons dir ps => cases dir <;> simp [NExpr.replaceAt, NExpr.subexprAt, iht, ihv, ihb]
  | mdata _ _ ihb =>
    cases p with
    | nil => simp [NExpr.replaceAt, NExpr.subexprAt]
    | cons dir ps => cases dir <;> simp [NExpr.replaceAt, NExpr.subexprAt, ihb]
  | proj _ _ _ ihb =>
    cases p with
    | nil => simp [NExpr.replaceAt, NExpr.subexprAt]
    | cons dir ps => cases dir <;> simp [NExpr.replaceAt, NExpr.subexprAt, ihb]

/-- Replacing at a valid locus `p` installs `r` at `p`. -/
theorem NExpr.subexprAt_replaceAt_self {e r e' : NExpr} {p : Locus}
    (h : e.replaceAt p r = some e') : e'.subexprAt p = some r := by
  induction p generalizing e e' with
  | nil =>
    simp only [NExpr.replaceAt, Option.some.injEq] at h
    subst h; simp [NExpr.subexprAt]
  | cons dir ps ih =>
    cases e <;> cases dir <;>
      simp only [NExpr.replaceAt, Option.map_eq_some_iff, reduceCtorEq] at h
    all_goals
      rcases h with ⟨x, hx, rfl⟩
      exact ih hx

/-- Replacing a subexpression by itself leaves the expression unchanged. -/
theorem NExpr.replaceAt_subexprAt_eq {e s : NExpr} {p : Locus}
    (h : e.subexprAt p = some s) : e.replaceAt p s = some e := by
  induction p generalizing e with
  | nil =>
    simp only [NExpr.subexprAt, Option.some.injEq] at h
    subst h; simp [NExpr.replaceAt]
  | cons dir ps ih =>
    cases e <;> cases dir <;> simp only [NExpr.subexprAt, reduceCtorEq] at h
    all_goals simp only [NExpr.replaceAt, ih h, Option.map_some]

/-- `generalizeAt` inversion (`main.tex:708–716`): replacing a subexpression `s` at valid locus
`p` with a fresh free variable `fvar y` (`y ∉ e.fvars`) and substituting `y := s` recovers `e`. -/
theorem NExpr.generalizeAt_subst_inverse {e s e' : NExpr} {p : Locus} {y : ℕ}
    (hsub : e.subexprAt p = some s) (hfresh : y ∉ e.fvars)
    (hrep : e.replaceAt p (.fvar y) = some e') :
    e'.substFVar y s = e := by
  induction p generalizing e e' with
  | nil =>
    simp only [NExpr.subexprAt, Option.some.injEq] at hsub
    simp only [NExpr.replaceAt, Option.some.injEq] at hrep
    subst hsub hrep
    simp [NExpr.substFVar]
  | cons dir ps ih =>
    cases e <;> cases dir <;>
      simp only [NExpr.subexprAt, NExpr.replaceAt,
        Option.map_eq_some_iff, reduceCtorEq] at hsub hrep
    all_goals
      rcases hrep with ⟨x, hx, rfl⟩
      simp only [NExpr.fvars, Finset.mem_union, not_or] at hfresh
      simp only [NExpr.substFVar]
      first
      | rw [ih hsub hfresh.1 hx, NExpr.substFVar_of_notMem hfresh.2]
      | rw [NExpr.substFVar_of_notMem hfresh.1, ih hsub hfresh.2 hx]
      | rw [ih hsub hfresh.1.1 hx, NExpr.substFVar_of_notMem hfresh.1.2,
            NExpr.substFVar_of_notMem hfresh.2]
      | rw [NExpr.substFVar_of_notMem hfresh.1.1, ih hsub hfresh.1.2 hx,
            NExpr.substFVar_of_notMem hfresh.2]
      | rw [NExpr.substFVar_of_notMem hfresh.1.1, NExpr.substFVar_of_notMem hfresh.1.2,
            ih hsub hfresh.2 hx]
      | rw [ih hsub hfresh hx]

private lemma disjointLoci_cons_cancel {d : Dir} {p₁ p₂ : Locus}
    (h : DisjointLoci (d :: p₁) (d :: p₂)) : DisjointLoci p₁ p₂ := by
  refine ⟨fun hp => h.1 ?_, fun hp => h.2 ?_⟩
  · rcases hp with ⟨t, ht⟩; exact ⟨t, by simp [ht]⟩
  · rcases hp with ⟨t, ht⟩; exact ⟨t, by simp [ht]⟩

private lemma not_disjointLoci_nil_left (q : Locus) : ¬ DisjointLoci [] q :=
  fun h => h.1 List.nil_prefix

private lemma not_disjointLoci_nil_right (p : Locus) : ¬ DisjointLoci p [] :=
  fun h => h.2 List.nil_prefix

private lemma option_map_bind_eq {α β γ : Type*} (o : Option α) (f : α → β) (g : β → Option γ) :
    (o.map f).bind g = o.bind (fun x => g (f x)) := by
  cases o <;> rfl

private lemma option_bind_map_eq {α β γ : Type*} (o : Option α) (f : α → Option β) (g : β → γ) :
    o.bind (fun x => (f x).map g) = (o.bind f).map g := by
  cases o <;> rfl

private lemma option_map_comm_two {α β γ : Type*}
    (o₁ : Option α) (o₂ : Option β) (f : α → β → γ) :
    o₁.bind (fun x => o₂.map (f x)) = o₂.bind (fun y => o₁.map (fun x => f x y)) := by
  cases o₁ <;> cases o₂ <;> rfl

private def validChildDir : ExprKind → Dir → Bool
  | .lam, .dom | .lam, .body => true
  | .forallE, .dom | .forallE, .body => true
  | .app, .fn | .app, .arg => true
  | .letE, .letTy | .letE, .letVal | .letE, .letBody => true
  | .mdata, .mdataBody => true
  | .proj, .projBody => true
  | _, _ => false

private lemma replaceAt_cons_none_of_invalid {e r : NExpr} {d : Dir} {ps : Locus}
    (h : validChildDir e.kind d = false) : e.replaceAt (d :: ps) r = none := by
  cases e <;> cases d <;> simp_all [validChildDir, NExpr.kind, NExpr.replaceAt]

private lemma kind_of_replaceAt_cons {e r e' : NExpr} {d : Dir} {ps : Locus}
    (h : e.replaceAt (d :: ps) r = some e') : e'.kind = e.kind := by
  cases e <;> cases d <;> simp only [NExpr.replaceAt, Option.map_eq_some_iff, reduceCtorEq] at h
  all_goals rcases h with ⟨_, _, rfl⟩; rfl

private lemma replaceAt_comm_of_invalid_left {e r₁ r₂ : NExpr} {d₁ d₂ : Dir} {ps₁ ps₂ : Locus}
    (h : validChildDir e.kind d₁ = false) :
    (e.replaceAt (d₁ :: ps₁) r₁).bind (·.replaceAt (d₂ :: ps₂) r₂) =
      (e.replaceAt (d₂ :: ps₂) r₂).bind (·.replaceAt (d₁ :: ps₁) r₁) := by
  rw [replaceAt_cons_none_of_invalid h]
  change none = _
  cases h2 : e.replaceAt (d₂ :: ps₂) r₂ with
  | none => rfl
  | some e' =>
    have hk := kind_of_replaceAt_cons h2
    exact (replaceAt_cons_none_of_invalid (hk.symm ▸ h)).symm

/-- Goal-level semigrade commutation (`main.tex:923–926`): replacing subexpressions at two
disjoint loci commutes, regardless of execution order. -/
theorem NExpr.replaceAt_comm_of_disjoint (e r₁ r₂ : NExpr) {p₁ p₂ : Locus}
    (hdisj : DisjointLoci p₁ p₂) :
    (e.replaceAt p₁ r₁).bind (·.replaceAt p₂ r₂) =
      (e.replaceAt p₂ r₂).bind (·.replaceAt p₁ r₁) := by
  induction p₁ generalizing e p₂ with
  | nil => exact absurd hdisj (not_disjointLoci_nil_left p₂)
  | cons d₁ ps₁ ih =>
    cases p₂ with
    | nil => exact absurd hdisj (not_disjointLoci_nil_right _)
    | cons d₂ ps₂ =>
      by_cases hv1 : validChildDir e.kind d₁ = false
      · exact replaceAt_comm_of_invalid_left hv1
      · by_cases hv2 : validChildDir e.kind d₂ = false
        · exact (replaceAt_comm_of_invalid_left hv2).symm
        · cases e <;> cases d₁ <;> cases d₂ <;>
            simp only [validChildDir, NExpr.kind, not_true_eq_false] at hv1 hv2
          · simp only [NExpr.replaceAt, option_map_bind_eq, option_bind_map_eq,
              ih _ (disjointLoci_cons_cancel hdisj)]
          · simp only [NExpr.replaceAt, option_map_bind_eq]
            exact option_map_comm_two _ _ (fun d' b' => NExpr.lam _ d' b')
          · simp only [NExpr.replaceAt, option_map_bind_eq]
            exact (option_map_comm_two _ _ (fun d' b' => NExpr.lam _ d' b')).symm
          · simp only [NExpr.replaceAt, option_map_bind_eq, option_bind_map_eq,
              ih _ (disjointLoci_cons_cancel hdisj)]
          · simp only [NExpr.replaceAt, option_map_bind_eq, option_bind_map_eq,
              ih _ (disjointLoci_cons_cancel hdisj)]
          · simp only [NExpr.replaceAt, option_map_bind_eq]
            exact option_map_comm_two _ _ (fun d' b' => NExpr.forallE _ d' b')
          · simp only [NExpr.replaceAt, option_map_bind_eq]
            exact (option_map_comm_two _ _ (fun d' b' => NExpr.forallE _ d' b')).symm
          · simp only [NExpr.replaceAt, option_map_bind_eq, option_bind_map_eq,
              ih _ (disjointLoci_cons_cancel hdisj)]
          · simp only [NExpr.replaceAt, option_map_bind_eq, option_bind_map_eq,
              ih _ (disjointLoci_cons_cancel hdisj)]
          · simp only [NExpr.replaceAt, option_map_bind_eq]
            exact option_map_comm_two _ _ NExpr.app
          · simp only [NExpr.replaceAt, option_map_bind_eq]
            exact (option_map_comm_two _ _ NExpr.app).symm
          · simp only [NExpr.replaceAt, option_map_bind_eq, option_bind_map_eq,
              ih _ (disjointLoci_cons_cancel hdisj)]
          · simp only [NExpr.replaceAt, option_map_bind_eq, option_bind_map_eq,
              ih _ (disjointLoci_cons_cancel hdisj)]
          · simp only [NExpr.replaceAt, option_map_bind_eq]
            exact option_map_comm_two _ _ (fun t' v' => NExpr.letE _ t' v' _)
          · simp only [NExpr.replaceAt, option_map_bind_eq]
            exact option_map_comm_two _ _ (fun t' b' => NExpr.letE _ t' _ b')
          · simp only [NExpr.replaceAt, option_map_bind_eq]
            exact (option_map_comm_two _ _ (fun t' v' => NExpr.letE _ t' v' _)).symm
          · simp only [NExpr.replaceAt, option_map_bind_eq, option_bind_map_eq,
              ih _ (disjointLoci_cons_cancel hdisj)]
          · simp only [NExpr.replaceAt, option_map_bind_eq]
            exact option_map_comm_two _ _ (fun v' b' => NExpr.letE _ _ v' b')
          · simp only [NExpr.replaceAt, option_map_bind_eq]
            exact (option_map_comm_two _ _ (fun t' b' => NExpr.letE _ t' _ b')).symm
          · simp only [NExpr.replaceAt, option_map_bind_eq]
            exact (option_map_comm_two _ _ (fun v' b' => NExpr.letE _ _ v' b')).symm
          · simp only [NExpr.replaceAt, option_map_bind_eq, option_bind_map_eq,
              ih _ (disjointLoci_cons_cancel hdisj)]
          · simp only [NExpr.replaceAt, option_map_bind_eq, option_bind_map_eq,
              ih _ (disjointLoci_cons_cancel hdisj)]
          · simp only [NExpr.replaceAt, option_map_bind_eq, option_bind_map_eq,
              ih _ (disjointLoci_cons_cancel hdisj)]

/-- Replacing at a valid locus `p₁` preserves the subexpression at any disjoint locus `p₂`. -/
theorem NExpr.subexprAt_replaceAt_of_disjoint {e r₁ e' : NExpr} {p₁ p₂ : Locus}
    (hdisj : DisjointLoci p₁ p₂) (hrep : e.replaceAt p₁ r₁ = some e') :
    e'.subexprAt p₂ = e.subexprAt p₂ := by
  induction p₁ generalizing e p₂ e' with
  | nil => exact absurd hdisj (not_disjointLoci_nil_left p₂)
  | cons d₁ ps₁ ih =>
    cases p₂ with
    | nil => exact absurd hdisj (not_disjointLoci_nil_right _)
    | cons d₂ ps₂ =>
      cases e <;> cases d₁ <;>
        simp only [NExpr.replaceAt, Option.map_eq_some_iff, reduceCtorEq] at hrep
      all_goals
        rcases hrep with ⟨x, hx, rfl⟩
        cases d₂ <;> simp only [NExpr.subexprAt]
        exact ih (disjointLoci_cons_cancel hdisj) hx

/-! ### Semantic API Lemmas for Downstream Modules -/

/-- `subexprAt` at the empty locus returns the root expression. -/
theorem NExpr.subexprAt_nil (e : NExpr) : e.subexprAt [] = some e := by
  simp [NExpr.subexprAt]

/-- `replaceAt` at the empty locus replaces the root expression. -/
theorem NExpr.replaceAt_nil (e r : NExpr) : e.replaceAt [] r = some r := by
  simp [NExpr.replaceAt]

/-- Metavariables of a metavariable leaf. -/
theorem NExpr.mvars_mvar (m : ℕ) : (NExpr.mvar m).mvars = {m} := rfl

/-- Metavariables of a constant leaf. -/
theorem NExpr.mvars_const (c : ℕ) : (NExpr.const c).mvars = ∅ := rfl

/-- Metavariables of a literal leaf. -/
theorem NExpr.mvars_lit (n : ℕ) : (NExpr.lit n).mvars = ∅ := rfl

/-- Metavariables of an application node. -/
theorem NExpr.mvars_app (f a : NExpr) : (NExpr.app f a).mvars = f.mvars ∪ a.mvars := rfl

/-- Free variables have no metavariables. -/
theorem NExpr.hasNoMVar_fvar (x : ℕ) : (NExpr.fvar x).HasNoMVar := rfl

/-- Constants have no metavariables. -/
theorem NExpr.hasNoMVar_const (c : ℕ) : (NExpr.const c).HasNoMVar := rfl

/-- Projections inherit `HasNoMVar` from their body. -/
theorem NExpr.hasNoMVar_proj {s i : ℕ} {b : NExpr} (hb : b.HasNoMVar) :
    (NExpr.proj s i b).HasNoMVar := hb

/-- Applications inherit `HasNoMVar` from both subexpressions. -/
theorem NExpr.hasNoMVar_app {f a : NExpr} (hf : f.HasNoMVar) (ha : a.HasNoMVar) :
    (NExpr.app f a).HasNoMVar := by
  simp only [NExpr.HasNoMVar, NExpr.mvars, Finset.union_eq_empty]
  exact ⟨hf, ha⟩

/-- Size of a free variable expression is `1`. -/
theorem NExpr.size_fvar (x : ℕ) : (NExpr.fvar x).size = 1 := rfl

/-- Size of a constant expression is `1`. -/
theorem NExpr.size_const (c : ℕ) : (NExpr.const c).size = 1 := rfl

/-- Size of a projection expression is `b.size + 1`. -/
theorem NExpr.size_proj (s i : ℕ) (b : NExpr) : (NExpr.proj s i b).size = b.size + 1 := by
  simp only [NExpr.size]; omega

/-- Size of an application expression is `f.size + a.size + 1`. -/
theorem NExpr.size_app (f a : NExpr) : (NExpr.app f a).size = (f.size + a.size) + 1 := by
  simp only [NExpr.size]; omega

/-- `subexprAt` commutes with `eraseNames`. -/
theorem NExpr.subexprAt_eraseNames (e : NExpr) (p : Locus) :
    e.eraseNames.subexprAt p = (e.subexprAt p).map NExpr.eraseNames := by
  induction p generalizing e with
  | nil => simp [NExpr.subexprAt]
  | cons d ps ih =>
    cases e <;> cases d <;> simp only [NExpr.eraseNames, NExpr.subexprAt, Option.map_none]
    all_goals exact ih _

/-- Binder-name erasure preserves the set of valid subexpression loci. -/
theorem NExpr.loci_eraseNames (e : NExpr) : e.eraseNames.loci = e.loci := by
  ext p
  rw [NExpr.mem_loci_iff, NExpr.mem_loci_iff, NExpr.subexprAt_eraseNames, Option.isSome_map]

/-- Navigating a concatenated locus `p ++ q` composes `subexprAt` via `Option.bind`. -/
theorem NExpr.subexprAt_append (e : NExpr) (p q : Locus) :
    e.subexprAt (p ++ q) = (e.subexprAt p).bind (·.subexprAt q) := by
  induction p generalizing e with
  | nil => simp [NExpr.subexprAt]
  | cons d ps ih =>
    cases e <;> cases d <;> simp only [List.cons_append, NExpr.subexprAt, Option.bind_none]
    all_goals exact ih _

/-- Every subexpression of an unfolded expression (`IsUnfolded`) is itself unfolded. -/
theorem NExpr.isUnfolded_of_subexprAt {e sub : NExpr} {p : Locus}
    (hu : e.IsUnfolded) (h : e.subexprAt p = some sub) : sub.IsUnfolded := by
  induction p generalizing e with
  | nil =>
    simp only [NExpr.subexprAt, Option.some.injEq] at h
    exact h ▸ hu
  | cons d ps ih =>
    cases e with
    | lam _ _ _ | forallE _ _ _ | app _ _ =>
      cases d <;> simp only [NExpr.subexprAt, reduceCtorEq] at h
      · exact ih hu.1 h
      · exact ih hu.2 h
    | proj _ _ b =>
      cases d <;> simp only [NExpr.subexprAt, reduceCtorEq] at h
      exact ih (e := b) hu h
    | letE _ _ _ _ | mdata _ _ => exact False.elim hu
    | bvar _ | mvar _ | sort _ | fvar _ | lit _ | const _ =>
      cases d <;> simp only [NExpr.subexprAt, reduceCtorEq] at h

private lemma subexprAt_collect_subset {α : Type*} (col : NExpr → Finset α)
    (hstep : ∀ (e child : NExpr) (d : Dir), e.subexprAt [d] = some child → col child ⊆ col e)
    {e sub : NExpr} {p : Locus} (h : e.subexprAt p = some sub) :
    col sub ⊆ col e := by
  induction p generalizing e with
  | nil =>
    simp only [NExpr.subexprAt, Option.some.injEq] at h
    exact h ▸ Finset.Subset.rfl
  | cons d ps ih =>
    have happ := NExpr.subexprAt_append e [d] ps
    simp only [List.singleton_append] at happ
    rw [happ] at h
    cases h1 : e.subexprAt [d] with
    | none => simp only [h1, Option.bind_none, reduceCtorEq] at h
    | some mid =>
      simp only [h1, Option.bind_some] at h
      exact Finset.Subset.trans (ih h) (hstep e mid d h1)

/-- Constants of any subexpression form a subset of the parent expression's constants. -/
theorem NExpr.consts_subexprAt_subset {e sub : NExpr} {p : Locus}
    (h : e.subexprAt p = some sub) : sub.consts ⊆ e.consts :=
  subexprAt_collect_subset NExpr.consts (fun e child d hd => by
    cases e <;> cases d <;> simp only [NExpr.subexprAt, Option.some.injEq, reduceCtorEq] at hd
    all_goals subst hd; intro x hx; simp [NExpr.consts, hx]) h

/-- Sorts of any subexpression form a subset of the parent expression's sorts. -/
theorem NExpr.sorts_subexprAt_subset {e sub : NExpr} {p : Locus}
    (h : e.subexprAt p = some sub) : sub.sorts ⊆ e.sorts :=
  subexprAt_collect_subset NExpr.sorts (fun e child d hd => by
    cases e <;> cases d <;> simp only [NExpr.subexprAt, Option.some.injEq, reduceCtorEq] at hd
    all_goals subst hd; intro x hx; simp [NExpr.sorts, hx]) h

/-- Literals of any subexpression form a subset of the parent expression's literals. -/
theorem NExpr.lits_subexprAt_subset {e sub : NExpr} {p : Locus}
    (h : e.subexprAt p = some sub) : sub.lits ⊆ e.lits :=
  subexprAt_collect_subset NExpr.lits (fun e child d hd => by
    cases e <;> cases d <;> simp only [NExpr.subexprAt, Option.some.injEq, reduceCtorEq] at hd
    all_goals subst hd; intro x hx; simp [NExpr.lits, hx]) h

/-- Free variables of any subexpression form a subset of the parent expression's free variables. -/
theorem NExpr.fvars_subexprAt_subset {e sub : NExpr} {p : Locus}
    (h : e.subexprAt p = some sub) : sub.fvars ⊆ e.fvars :=
  subexprAt_collect_subset NExpr.fvars (fun e child d hd => by
    cases e <;> cases d <;> simp only [NExpr.subexprAt, Option.some.injEq, reduceCtorEq] at hd
    all_goals subst hd; intro x hx; simp [NExpr.fvars, hx]) h

/-- Metavariables of any subexpression form a subset of the parent expression's metavariables. -/
theorem NExpr.mvars_subexprAt_subset {e sub : NExpr} {p : Locus}
    (h : e.subexprAt p = some sub) : sub.mvars ⊆ e.mvars :=
  subexprAt_collect_subset NExpr.mvars (fun e child d hd => by
    cases e <;> cases d <;> simp only [NExpr.subexprAt, Option.some.injEq, reduceCtorEq] at hd
    all_goals subst hd; intro x hx; simp [NExpr.mvars, hx]) h

/-- `maxInstantiate` is additive in the fuel parameter. -/
theorem NExpr.maxInstantiate_step_add (σ : ℕ → Option NExpr) (k₁ k₂ : ℕ) (e : NExpr) :
    e.maxInstantiate σ (k₁ + k₂) = (e.maxInstantiate σ k₁).maxInstantiate σ k₂ := by
  induction k₁ generalizing e with
  | zero => simp [NExpr.maxInstantiate]
  | succ n ih =>
    rw [Nat.succ_add]
    simp only [NExpr.maxInstantiate]
    exact ih (e.instantiateOnce σ)

/-- One step of `maxInstantiate` on an assigned metavariable unfolds to the assigned term. -/
theorem NExpr.maxInstantiate_mvar_succ {σ : ℕ → Option NExpr} {m k : ℕ} {v : NExpr}
    (h : σ m = some v) :
    (NExpr.mvar m).maxInstantiate σ (k + 1) = v.maxInstantiate σ k := by
  simp [NExpr.maxInstantiate, NExpr.instantiateOnce, h]

/-- `maxInstantiate` at fuel `1` on a metavariable assigned to `v` equals `v`. -/
theorem NExpr.maxInstantiate_mvar_one {σ : ℕ → Option NExpr} {m : ℕ} {v : NExpr}
    (h : σ m = some v) :
    (NExpr.mvar m).maxInstantiate σ 1 = v := by
  simp [NExpr.maxInstantiate, NExpr.instantiateOnce, h]

/-- `maxInstantiate` distributes over `.app`. -/
theorem NExpr.maxInstantiate_app (σ : ℕ → Option NExpr) (k : ℕ) (f a : NExpr) :
    (NExpr.app f a).maxInstantiate σ k = .app (f.maxInstantiate σ k) (a.maxInstantiate σ k) := by
  induction k generalizing f a with
  | zero => rfl
  | succ n ih =>
    simp only [NExpr.maxInstantiate, NExpr.instantiateOnce]
    exact ih _ _

/-- `maxInstantiate` distributes over `.proj`. -/
theorem NExpr.maxInstantiate_proj (σ : ℕ → Option NExpr) (k s i : ℕ) (b : NExpr) :
    (NExpr.proj s i b).maxInstantiate σ k = .proj s i (b.maxInstantiate σ k) := by
  induction k generalizing b with
  | zero => rfl
  | succ n ih =>
    simp only [NExpr.maxInstantiate, NExpr.instantiateOnce]
    exact ih _

private lemma mem_mvars_instantiateOnce_of_none {σ : ℕ → Option NExpr} {e : NExpr} {m : ℕ}
    (hm : m ∈ e.mvars) (hnone : σ m = none) : m ∈ (e.instantiateOnce σ).mvars := by
  induction e with
  | mvar k =>
    simp only [NExpr.mvars, Finset.mem_singleton] at hm
    subst hm
    simp [NExpr.instantiateOnce, hnone, NExpr.mvars]
  | bvar _ | sort _ | fvar _ | lit _ | const _ =>
    simp [NExpr.mvars] at hm
  | lam _ _ _ ihd ihb =>
    simp only [NExpr.mvars, Finset.mem_union] at hm
    simp only [NExpr.instantiateOnce, NExpr.mvars, Finset.mem_union]
    exact hm.imp ihd ihb
  | forallE _ _ _ ihd ihb =>
    simp only [NExpr.mvars, Finset.mem_union] at hm
    simp only [NExpr.instantiateOnce, NExpr.mvars, Finset.mem_union]
    exact hm.imp ihd ihb
  | app _ _ ihf iha =>
    simp only [NExpr.mvars, Finset.mem_union] at hm
    simp only [NExpr.instantiateOnce, NExpr.mvars, Finset.mem_union]
    exact hm.imp ihf iha
  | letE _ _ _ _ iht ihv ihb =>
    simp only [NExpr.mvars, Finset.mem_union] at hm
    simp only [NExpr.instantiateOnce, NExpr.mvars, Finset.mem_union]
    rcases hm with (h1 | h2) | h3
    · exact Or.inl (Or.inl (iht h1))
    · exact Or.inl (Or.inr (ihv h2))
    · exact Or.inr (ihb h3)
  | mdata _ _ ihb => exact ihb hm
  | proj _ _ _ ihb => exact ihb hm

private lemma mem_mvars_maxInstantiate_of_none {σ : ℕ → Option NExpr} {e : NExpr} {m : ℕ}
    (k : ℕ) (hm : m ∈ e.mvars) (hnone : σ m = none) : m ∈ (e.maxInstantiate σ k).mvars := by
  induction k generalizing e with
  | zero => exact hm
  | succ n ih => exact ih (mem_mvars_instantiateOnce_of_none hm hnone)

private lemma instantiateOnce_congr_on_mvars {σ₁ σ₂ : ℕ → Option NExpr} {e : NExpr}
    (h : ∀ m ∈ e.mvars, σ₁ m = σ₂ m) : e.instantiateOnce σ₁ = e.instantiateOnce σ₂ := by
  induction e with
  | mvar m =>
    have hm := h m (by simp [NExpr.mvars])
    simp [NExpr.instantiateOnce, hm]
  | bvar _ | sort _ | fvar _ | lit _ | const _ => rfl
  | lam _ _ _ ihd ihb =>
    simp only [NExpr.instantiateOnce]
    rw [ihd (fun m hm => h m (by simp [NExpr.mvars, hm])),
      ihb (fun m hm => h m (by simp [NExpr.mvars, hm]))]
  | forallE _ _ _ ihd ihb =>
    simp only [NExpr.instantiateOnce]
    rw [ihd (fun m hm => h m (by simp [NExpr.mvars, hm])),
      ihb (fun m hm => h m (by simp [NExpr.mvars, hm]))]
  | app _ _ ihf iha =>
    simp only [NExpr.instantiateOnce]
    rw [ihf (fun m hm => h m (by simp [NExpr.mvars, hm])),
      iha (fun m hm => h m (by simp [NExpr.mvars, hm]))]
  | letE _ _ _ _ iht ihv ihb =>
    simp only [NExpr.instantiateOnce]
    rw [iht (fun m hm => h m (by simp [NExpr.mvars, hm])),
      ihv (fun m hm => h m (by simp [NExpr.mvars, hm])),
      ihb (fun m hm => h m (by simp [NExpr.mvars, hm]))]
  | mdata _ _ ihb => simp only [NExpr.instantiateOnce]; rw [ihb h]
  | proj _ _ _ ihb => simp only [NExpr.instantiateOnce]; rw [ihb h]

/-- Monotonicity of `maxInstantiate`: extending an assignment map preserves any metavariable-free
instantiation result. -/
theorem NExpr.maxInstantiate_mono_of_hasNoMVar {σ₁ σ₂ : ℕ → Option NExpr} {e res : NExpr}
    {k : ℕ} (hinv : ∀ m v, σ₁ m = some v → σ₂ m = some v)
    (heq : e.maxInstantiate σ₁ k = res) (hno : res.HasNoMVar) :
    e.maxInstantiate σ₂ k = res := by
  induction k generalizing e with
  | zero => exact heq
  | succ n ih =>
    have hagree : e.instantiateOnce σ₁ = e.instantiateOnce σ₂ := by
      apply instantiateOnce_congr_on_mvars
      intro m hm
      cases h1 : σ₁ m with
      | none =>
        have hmem := mem_mvars_maxInstantiate_of_none (n + 1) hm h1
        rw [heq] at hmem
        simp only [NExpr.HasNoMVar] at hno
        rw [hno] at hmem
        exact absurd hmem (Finset.notMem_empty m)
      | some v => exact (hinv m v h1).symm
    simp only [NExpr.maxInstantiate] at heq ⊢
    rw [← hagree]
    exact ih heq

/-- Increasing fuel beyond `k₁` preserves a metavariable-free `maxInstantiate` result. -/
theorem NExpr.maxInstantiate_ge_of_hasNoMVar {σ : ℕ → Option NExpr} {e res : NExpr}
    {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) (heq : e.maxInstantiate σ k₁ = res) (hno : res.HasNoMVar) :
    e.maxInstantiate σ k₂ = res := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [NExpr.maxInstantiate_step_add, heq]
  exact NExpr.maxInstantiate_of_hasNoMVar hno d

end Papers.arxiv_2602_18767
