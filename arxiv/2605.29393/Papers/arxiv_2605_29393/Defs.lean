module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Teppei Saito, Nao Hirokawa, "Unifying
   Semantic Path Order and Weighted Path Order", arXiv:2605.29393,
   https://arxiv.org/abs/2605.29393. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Relation.Termination
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.List.Lex
public import Mathlib.ModelTheory.Semantics
public import Mathlib.ModelTheory.Syntax

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin

/-!
# Core Rewriting and Order Infrastructure for Unifying SPO and WPO

This module defines the term-rewriting and order-theoretic foundations used throughout the
formalization of Saito and Hirokawa, *Unifying Semantic Path Order and Weighted Path Order*
(`arXiv:2605.29393`).

Terms over a first-order signature `L : FirstOrder.Language` and variable type `α` are represented
by Mathlib's canonical `FirstOrder.Language.Term`, and termination (well-foundedness of the reverse
relation) is represented by Cslib's `Relation.Terminating` and `Relation.SN`.

## Main definitions

- `Context`, `Context.fill`, `ClosedUnderContext`, `ClosedUnderSubst`: single-hole term contexts
  and closure properties of term relations.
- `TRS`, `RewriteStep`: term rewrite systems and one-step rewrite relations.
- `IsOrderPair`, `IsRewritePreorder`, `IsReductionOrder`, `IsReductionPair`,
  `IsReductionTriple`, `IsHarmonious`: order-theoretic structures from Sections 2 and 3.
- `LexGe`, `LexGt`, `LexRel`: lexicographic extensions on lists (with bounded-length
  well-foundedness).
- `lexCombGe`, `lexCombGt`: lexicographic combination of two order pairs / reduction triples.
- `PartialStatus`, `PartialStatus.IsTotal`, `PartialStatus.IsSimple`: partial statuses (Section 3).
- Canonical reduction triples from reduction pairs, weakly monotone well-founded algebras,
  fresh-root-symbol `t^!` algebras, and precedences.

## Main results

- `closedUnderContext_iff_arg`: equivalence of arbitrary-context closure and single-argument
  replacement closure.
- `terminating_iff_exists_reductionOrder`: a TRS is terminating iff it is contained in a reduction
  order.
- `IsReductionTriple.lexComb`: the lexicographic combination of two reduction triples is a
  reduction triple.
- `acc_lexGt_of_length_le`: bounded-length accessibility of `LexGt` on `SN` elements.
-/

public section

namespace Papers.arxiv_2605_29393

open FirstOrder Language Relation

universe u v w

/-! ### Term Size, Variables, Subterms, and Bounded Arity -/

section TermBasics

variable {L : Language.{u, v}} {α : Type w}

/-- The syntactic size of a term (number of variable and function-symbol nodes). -/
def termSize : L.Term α → ℕ
  | .var _ => 1
  | .func _ ts => 1 + ∑ i, termSize (ts i)

/-- The syntactic size of a variable term is `1`. -/
@[simp]
theorem termSize_var (x : α) : termSize (.var x : L.Term α) = 1 := by rfl

/-- The syntactic size of a compound term is `1` plus the sum of its argument sizes. -/
@[simp]
theorem termSize_func {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term α) :
    termSize (.func f ts) = 1 + ∑ i, termSize (ts i) := by rfl

/-- Every term has positive syntactic size. -/
theorem termSize_pos (t : L.Term α) : 0 < termSize t := by
  cases t <;> simp

/-- Every immediate argument of a compound term has strictly smaller syntactic size. -/
theorem termSize_arg_lt {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term α) (i : Fin n) :
    termSize (ts i) < termSize (.func f ts) := by
  rw [termSize_func]
  have hle : termSize (ts i) ≤ ∑ j, termSize (ts j) :=
    Finset.single_le_sum (f := fun j ↦ termSize (ts j)) (fun j _ ↦ Nat.zero_le _)
      (Finset.mem_univ i)
  omega

/-- `HasVar x t` holds if the variable `x` occurs in the term `t`. -/
def HasVar (x : α) : L.Term α → Prop
  | .var y => x = y
  | .func _ ts => ∃ i, HasVar x (ts i)

/-- A variable `x` occurs in `.var y` iff `x = y`. -/
@[simp]
theorem hasVar_var (x y : α) : HasVar x (.var y : L.Term α) ↔ x = y := Iff.rfl

/-- A variable `x` occurs in `.func f ts` iff it occurs in some argument `ts i`. -/
theorem hasVar_func (x : α) {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term α) :
    HasVar x (.func f ts) ↔ ∃ i, HasVar x (ts i) := Iff.rfl

/-- Substitution by the identity variable map leaves every term unchanged. -/
@[simp]
theorem term_subst_var (t : L.Term α) : t.subst Term.var = t := by
  induction t with
  | var x => rfl
  | func f ts ih =>
    simp only [Term.subst]
    congr 1
    funext i
    exact ih i

/-- Composition of two term substitutions. -/
theorem term_subst_subst {β γ : Type*} (t : L.Term α) (σ : α → L.Term β) (τ : β → L.Term γ) :
    (t.subst σ).subst τ = t.subst (fun x ↦ (σ x).subst τ) := by
  induction t with
  | var x => rfl
  | func f ts ih =>
    simp only [Term.subst]
    congr 1
    funext i
    exact ih i

/-- Two substitutions that agree on every variable occurring in `t` produce the same term. -/
theorem term_subst_congr {β : Type*} {t : L.Term α} {σ τ : α → L.Term β}
    (h : ∀ x, HasVar x t → σ x = τ x) : t.subst σ = t.subst τ := by
  induction t with
  | var y => exact h y rfl
  | func f ts ih =>
    simp only [Term.subst]
    congr 1
    funext i
    exact ih i (fun x hx ↦ h x ⟨i, hx⟩)

/-- Substituting a single variable that does not occur in `t` leaves `t` unchanged. -/
theorem term_subst_eq_self_of_not_hasVar {t : L.Term α} {x : α} (hx : ¬ HasVar x t)
    {σ : α → L.Term α} (hσ : ∀ y, y ≠ x → σ y = .var y) : t.subst σ = t := by
  conv_rhs => rw [← term_subst_var t]
  refine term_subst_congr (fun y hy ↦ ?_)
  refine hσ y (fun hyx ↦ hx ?_)
  rwa [← hyx]

/-- `ProperSubterm t s` holds if `t` is a proper subterm of `s`. -/
inductive ProperSubterm : L.Term α → L.Term α → Prop
  /-- Every immediate argument of a compound term is a proper subterm. -/
  | immediate {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term α) (i : Fin n) :
      ProperSubterm (ts i) (.func f ts)
  /-- A proper subterm of an immediate argument is a proper subterm of the compound term. -/
  | step {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term α) (i : Fin n) {t : L.Term α} :
      ProperSubterm t (ts i) → ProperSubterm t (.func f ts)

/-- Every proper subterm has strictly smaller syntactic size. -/
theorem ProperSubterm.termSize_lt {s t : L.Term α} (h : ProperSubterm t s) :
    termSize t < termSize s := by
  induction h with
  | immediate f ts i => exact termSize_arg_lt f ts i
  | step f ts i _ ih => exact lt_trans ih (termSize_arg_lt f ts i)

/-- The proper-subterm relation is transitive. -/
theorem ProperSubterm.trans {s t u : L.Term α} (h1 : ProperSubterm u t) (h2 : ProperSubterm t s) :
    ProperSubterm u s := by
  induction h2 with
  | immediate f ts i => exact .step f ts i h1
  | step f ts i _ ih => exact .step f ts i (ih h1)

/-- If variable `x` occurs in a compound term `f(ts)`, then `.var x` is a proper subterm of it. -/
theorem properSubterm_var_of_hasVar_func {x : α} {n : ℕ} (f : L.Functions n)
    (ts : Fin n → L.Term α) (hx : HasVar x (.func f ts)) :
    ProperSubterm (.var x) (.func f ts) := by
  obtain ⟨i, hi⟩ := hx
  suffices ∀ (u : L.Term α), HasVar x u → u = .var x ∨ ProperSubterm (.var x) u by
    rcases this (ts i) hi with heq | hsub
    · rw [← heq]
      exact .immediate f ts i
    · exact .step f ts i hsub
  intro u hu
  induction u with
  | var y =>
    left
    exact congrArg Term.var hu.symm
  | func g us ih =>
    right
    obtain ⟨j, hj⟩ := hu
    rcases ih j hj with heq | hsub
    · rw [← heq]
      exact .immediate g us j
    · exact .step g us j hsub

/-- A relation `r` on terms has the *subterm property* if `r s t` holds whenever `t` is a proper
subterm of `s`. -/
def HasSubtermProperty (r : L.Term α → L.Term α → Prop) : Prop :=
  ∀ ⦃s t : L.Term α⦄, ProperSubterm t s → r s t

/-- Elimination principle for `HasSubtermProperty`. -/
theorem HasSubtermProperty.rel {r : L.Term α → L.Term α → Prop}
    (h : HasSubtermProperty r) {s t : L.Term α} (hsub : ProperSubterm t s) : r s t :=
  h hsub

/-- A transitive relation relating every compound term to each of its immediate arguments has the
subterm property. -/
theorem hasSubtermProperty_of_trans_arg {r : L.Term α → L.Term α → Prop}
    (htrans : ∀ ⦃a b c⦄, r a b → r b c → r a c)
    (harg : ∀ {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term α) (i : Fin n),
      r (.func f ts) (ts i)) : HasSubtermProperty r := by
  intro s t hsub
  induction hsub with
  | immediate f ts i => exact harg f ts i
  | step f ts i _ ih => exact htrans (harg f ts i) ih

/-- A signature `L` has bounded arity if there is a global upper bound `K` on the arities of all
function symbols in `L`. -/
def HasBoundedArity (L : Language.{u, v}) : Prop :=
  ∃ K : ℕ, ∀ {n : ℕ}, L.Functions n → n ≤ K

/-- Characterization of `HasBoundedArity`. -/
theorem hasBoundedArity_iff {L : Language.{u, v}} :
    HasBoundedArity L ↔ ∃ K : ℕ, ∀ {n : ℕ}, L.Functions n → n ≤ K := Iff.rfl

/-- Every finite signature (having finitely many function symbols across all arities) has bounded
arity. -/
theorem HasBoundedArity.of_finite (L : Language.{u, v}) [Finite (Σ n, L.Functions n)] :
    HasBoundedArity L := by
  classical
  have : Fintype (Σ n, L.Functions n) := Fintype.ofFinite _
  refine ⟨Finset.univ.sup (fun p : Σ n, L.Functions n ↦ p.1), fun {n} f ↦ ?_⟩
  exact Finset.le_sup (f := fun p : Σ k, L.Functions k ↦ p.1) (Finset.mem_univ ⟨n, f⟩)

end TermBasics

/-! ### Contexts, Substitutions, and Term Rewrite Systems -/

section Rewriting

variable {L : Language.{u, v}} {α : Type w}

/-- A single-hole term context over signature `L` and variable type `α`. -/
inductive Context (L : Language.{u, v}) (α : Type w) : Type max u w
  /-- The empty context `□`. -/
  | hole : Context L α
  /-- A compound context `f(t_1, ..., C, ..., t_n)` placing a subcontext at argument `i`. -/
  | func {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term α) (i : Fin n) (c : Context L α) :
      Context L α

/-- Fills the hole of a context `C` with a term `t`, written `C[t]`. -/
def Context.fill : Context L α → L.Term α → L.Term α
  | .hole, t => t
  | .func f ts i c, t => .func f (Function.update ts i (c.fill t))

/-- Filling the empty context returns the term unchanged. -/
@[simp]
theorem Context.fill_hole (t : L.Term α) : (Context.hole : Context L α).fill t = t := by rfl

/-- Filling a compound context updates argument `i` with the recursively filled subcontext. -/
@[simp]
theorem Context.fill_func {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term α) (i : Fin n)
    (c : Context L α) (t : L.Term α) :
    (Context.func f ts i c).fill t = .func f (Function.update ts i (c.fill t)) := by rfl

/-- A relation on terms is closed under substitutions (stable). -/
def ClosedUnderSubst (r : L.Term α → L.Term α → Prop) : Prop :=
  ∀ ⦃s t : L.Term α⦄ (σ : α → L.Term α), r s t → r (s.subst σ) (t.subst σ)

/-- Characterization of `ClosedUnderSubst`. -/
theorem closedUnderSubst_iff {r : L.Term α → L.Term α → Prop} :
    ClosedUnderSubst r ↔
      ∀ ⦃s t : L.Term α⦄ (σ : α → L.Term α), r s t → r (s.subst σ) (t.subst σ) := Iff.rfl

/-- Applying substitution closure to a related pair of terms. -/
theorem ClosedUnderSubst.apply {r : L.Term α → L.Term α → Prop} (h : ClosedUnderSubst r)
    {s t : L.Term α} (σ : α → L.Term α) (hst : r s t) : r (s.subst σ) (t.subst σ) :=
  h σ hst

/-- A relation on terms is closed under all single-hole contexts. -/
def ClosedUnderContext (r : L.Term α → L.Term α → Prop) : Prop :=
  ∀ (C : Context L α) ⦃s t : L.Term α⦄, r s t → r (C.fill s) (C.fill t)

/-- Applying context closure to a related pair of terms. -/
theorem ClosedUnderContext.apply {r : L.Term α → L.Term α → Prop} (h : ClosedUnderContext r)
    (C : Context L α) {s t : L.Term α} (hst : r s t) : r (C.fill s) (C.fill t) :=
  h C hst

/-- A relation is closed under arbitrary contexts iff it is closed under replacing a single
argument of any compound term. -/
theorem closedUnderContext_iff_arg {r : L.Term α → L.Term α → Prop} :
    ClosedUnderContext r ↔
      ∀ {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term α) (i : Fin n) {u : L.Term α},
        r (ts i) u → r (.func f ts) (.func f (Function.update ts i u)) := by
  constructor
  · intro hC n f ts i u hru
    have hstep := hC (.func f ts i .hole) hru
    simpa only [Context.fill_func, Context.fill_hole, Function.update_eq_self] using hstep
  · intro harg C s t hst
    induction C with
    | hole => exact hst
    | func f ts i c ih =>
      simp only [Context.fill_func]
      have hupd : Function.update (Function.update ts i (c.fill s)) i (c.fill t) =
          Function.update ts i (c.fill t) := Function.update_idem _ _ _
      rw [← hupd]
      refine harg f (Function.update ts i (c.fill s)) i ?_
      rw [Function.update_self]
      exact ih

/-- A relation on terms `sqge` is *harmonious* to `ge` if replacing a single argument `t_i` by
`u` with `ge t_i u` yields `sqge f(..., t_i, ...) f(..., u, ...)`. -/
def IsHarmonious (sqge ge : L.Term α → L.Term α → Prop) : Prop :=
  ∀ {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term α) (i : Fin n) {u : L.Term α},
    ge (ts i) u → sqge (.func f ts) (.func f (Function.update ts i u))

/-- Applying harmony to a single-argument update. -/
theorem IsHarmonious.apply {sqge ge : L.Term α → L.Term α → Prop} (h : IsHarmonious sqge ge)
    {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term α) (i : Fin n) {u : L.Term α}
    (hge : ge (ts i) u) : sqge (.func f ts) (.func f (Function.update ts i u)) :=
  h f ts i hge

/-- A term rewrite system (TRS) over signature `L` and variables `α` is a set of rewrite rules
`(l, r)`. -/
abbrev TRS (L : Language.{u, v}) (α : Type w) := Set (L.Term α × L.Term α)

/-- One-step rewrite relation `→_R` induced by a TRS `R`: closure of `R` under substitutions and
contexts. -/
def RewriteStep (R : TRS L α) (s t : L.Term α) : Prop :=
  ∃ (C : Context L α) (σ : α → L.Term α) (l r : L.Term α),
    (l, r) ∈ R ∧ s = C.fill (l.subst σ) ∧ t = C.fill (r.subst σ)

/-- Characterization of `RewriteStep`. -/
theorem rewriteStep_iff {R : TRS L α} {s t : L.Term α} :
    RewriteStep R s t ↔
      ∃ (C : Context L α) (σ : α → L.Term α) (l r : L.Term α),
        (l, r) ∈ R ∧ s = C.fill (l.subst σ) ∧ t = C.fill (r.subst σ) := Iff.rfl

/-- Every rule `(l, r) ∈ R` gives a one-step rewrite `l →_R r`. -/
theorem rewriteStep_of_mem {R : TRS L α} {l r : L.Term α} (h : (l, r) ∈ R) :
    RewriteStep R l r :=
  ⟨.hole, Term.var, l, r, h, (term_subst_var l).symm, (term_subst_var r).symm⟩

/-- Composing two single-hole contexts. -/
def Context.comp : Context L α → Context L α → Context L α
  | .hole, C₂ => C₂
  | .func f ts i c, C₂ => .func f ts i (c.comp C₂)

/-- Filling a composed context equals filling the inner then the outer context. -/
@[simp]
theorem Context.fill_comp (C₁ C₂ : Context L α) (t : L.Term α) :
    (C₁.comp C₂).fill t = C₁.fill (C₂.fill t) := by
  induction C₁ with
  | hole => rfl
  | func f ts i c ih => simp only [Context.comp, Context.fill_func, ih]

/-- Applying a substitution to a context. -/
def Context.subst (σ : α → L.Term α) : Context L α → Context L α
  | .hole => .hole
  | .func f ts i c => .func f (fun j ↦ (ts j).subst σ) i (c.subst σ)

/-- Substituting into a filled context distributes over the context and its filler. -/
theorem Context.fill_subst (C : Context L α) (t : L.Term α) (σ : α → L.Term α) :
    (C.fill t).subst σ = (C.subst σ).fill (t.subst σ) := by
  induction C with
  | hole => rfl
  | func f ts i c ih =>
    simp only [Context.fill_func, Term.subst, Context.subst]
    congr 1
    funext j
    by_cases hji : j = i
    · subst hji
      simp only [Function.update_self, ih]
    · simp only [Function.update_of_ne hji]

/-- `RewriteStep R` is closed under contexts. -/
theorem rewriteStep_closedUnderContext (R : TRS L α) : ClosedUnderContext (RewriteStep R) := by
  rintro C s t ⟨C', σ, l, r, hmem, rfl, rfl⟩
  exact ⟨C.comp C', σ, l, r, hmem, (C.fill_comp C' _).symm, (C.fill_comp C' _).symm⟩

/-- `RewriteStep R` is closed under substitutions. -/
theorem rewriteStep_closedUnderSubst (R : TRS L α) : ClosedUnderSubst (RewriteStep R) := by
  rintro s t τ ⟨C, σ, l, r, hmem, rfl, rfl⟩
  refine ⟨C.subst τ, fun x ↦ (σ x).subst τ, l, r, hmem, ?_, ?_⟩
  · rw [C.fill_subst, term_subst_subst]
  · rw [C.fill_subst, term_subst_subst]

/-- Every relation closed under contexts and substitutions that contains `R` contains
`RewriteStep R`. -/
theorem rewriteStep_le_of_closed {R : TRS L α} {gt : L.Term α → L.Term α → Prop}
    (hC : ClosedUnderContext gt) (hS : ClosedUnderSubst gt)
    (hR : ∀ ⦃l r⦄, (l, r) ∈ R → gt l r) :
    ∀ ⦃s t⦄, RewriteStep R s t → gt s t := by
  rintro s t ⟨C, σ, l, r, hmem, rfl, rfl⟩
  exact hC C (hS σ (hR hmem))

end Rewriting

/-! ### Order Pairs, Rewrite Preorders, Reduction Orders, Pairs, and Triples -/

section OrderStructures

variable {L : Language.{u, v}} {α : Type w} {β : Type*}

/-- An *order pair* `(ge, gt)` consists of a preorder `ge` and a strict order `gt` that are
compatible (`ge · gt ⊆ gt` and `gt · ge ⊆ gt`). -/
structure IsOrderPair (ge gt : β → β → Prop) : Prop where
  /-- `ge` is reflexive. -/
  ge_refl : ∀ x, ge x x
  /-- `ge` is transitive. -/
  ge_trans : ∀ ⦃x y z⦄, ge x y → ge y z → ge x z
  /-- `gt` is irreflexive. -/
  gt_irrefl : ∀ x, ¬ gt x x
  /-- `gt` is transitive. -/
  gt_trans : ∀ ⦃x y z⦄, gt x y → gt y z → gt x z
  /-- Left compatibility: `x ≳ y` and `y ≻ z` imply `x ≻ z`. -/
  ge_gt_trans : ∀ ⦃x y z⦄, ge x y → gt y z → gt x z
  /-- Right compatibility: `x ≻ y` and `y ≳ z` imply `x ≻ z`. -/
  gt_ge_trans : ∀ ⦃x y z⦄, gt x y → ge y z → gt x z

/-- A *rewrite preorder* is a preorder on terms closed under substitutions and contexts. -/
structure IsRewritePreorder (ge : L.Term α → L.Term α → Prop) : Prop where
  /-- Reflexivity. -/
  refl : ∀ s, ge s s
  /-- Transitivity. -/
  trans : ∀ ⦃s t u⦄, ge s t → ge t u → ge s u
  /-- Closure under substitutions. -/
  closedUnderSubst : ClosedUnderSubst ge
  /-- Closure under contexts. -/
  closedUnderContext : ClosedUnderContext ge

/-- A *reduction order* is a well-founded strict order on terms closed under substitutions and
contexts. -/
structure IsReductionOrder (gt : L.Term α → L.Term α → Prop) : Prop where
  /-- Irreflexivity. -/
  irrefl : ∀ s, ¬ gt s s
  /-- Transitivity. -/
  trans : ∀ ⦃s t u⦄, gt s t → gt t u → gt s u
  /-- Well-foundedness (no infinite descending chains `s₀ > s₁ > ...`). -/
  terminating : Terminating gt
  /-- Closure under substitutions. -/
  closedUnderSubst : ClosedUnderSubst gt
  /-- Closure under contexts. -/
  closedUnderContext : ClosedUnderContext gt

/-- A *reduction pair* `(ge, gt)` is an order pair on terms such that `ge` is a rewrite preorder
and `gt` is a well-founded strict order closed under substitutions. -/
structure IsReductionPair (ge gt : L.Term α → L.Term α → Prop) : Prop where
  /-- `(ge, gt)` is a compatible order pair. -/
  orderPair : IsOrderPair ge gt
  /-- `ge` is a rewrite preorder. -/
  rewritePreorder : IsRewritePreorder ge
  /-- `gt` is well-founded (terminating). -/
  terminating : Terminating gt
  /-- `gt` is closed under substitutions. -/
  gt_closedUnderSubst : ClosedUnderSubst gt

/-- A *reduction triple* `(ge, sqge, sqgt)` consists of a rewrite preorder `ge`, a stable
well-founded order pair `(sqge, sqgt)`, and harmony of `sqge` to `ge`. -/
structure IsReductionTriple (ge sqge sqgt : L.Term α → L.Term α → Prop) : Prop where
  /-- `ge` is a rewrite preorder. -/
  rewritePreorder : IsRewritePreorder ge
  /-- `(sqge, sqgt)` is an order pair. -/
  orderPair : IsOrderPair sqge sqgt
  /-- `sqge` is closed under substitutions. -/
  sqge_closedUnderSubst : ClosedUnderSubst sqge
  /-- `sqgt` is closed under substitutions. -/
  sqgt_closedUnderSubst : ClosedUnderSubst sqgt
  /-- `sqgt` is well-founded (terminating). -/
  terminating : Terminating sqgt
  /-- `sqge` is harmonious to `ge`. -/
  harmonious : IsHarmonious sqge ge

/-- Any stable well-founded relation on terms never relates a variable to any term. -/
theorem not_rel_of_var_of_stable_terminating {r : L.Term α → L.Term α → Prop}
    (hS : ClosedUnderSubst r) (hT : Terminating r) (x : α) (t : L.Term α) :
    ¬ r (.var x) t := by
  classical
  intro hxt
  let σ : α → L.Term α := fun y ↦ if y = x then t else .var y
  let seq : ℕ → L.Term α := fun n ↦ Nat.rec (.var x) (fun _ acc ↦ acc.subst σ) n
  have hchain : ∀ n, r (seq n) (seq (n + 1)) := by
    intro n
    induction n with
    | zero =>
      change r (.var x) ((.var x : L.Term α).subst σ)
      simpa only [Term.subst, σ, ↓reduceIte] using hxt
    | succ k ih =>
      exact hS σ ih
  exact (Terminating.iff_isEmpty_chain.mp hT).false ⟨seq, hchain⟩

/-- Any stable order pair whose strict relation is irreflexive never relates a term `s` to a
variable `y` not occurring in `s`. -/
theorem hasVar_of_stable_irrefl_rel_var {r : L.Term α → L.Term α → Prop}
    (hS : ClosedUnderSubst r) (hirr : ∀ s, ¬ r s s) {s : L.Term α} {y : α}
    (h : r s (.var y)) : HasVar y s := by
  classical
  by_contra hnot
  let σ : α → L.Term α := fun z ↦ if z = y then s else .var z
  have hs : s.subst σ = s := term_subst_eq_self_of_not_hasVar hnot (fun z hz ↦ by simp [σ, hz])
  have hy : (.var y : L.Term α).subst σ = s := by simp [σ]
  have hself : r (s.subst σ) ((.var y : L.Term α).subst σ) := hS σ h
  rw [hs, hy] at hself
  exact hirr s hself

/-- A TRS `R` is terminating if and only if there exists a reduction order containing `R`. -/
theorem terminating_iff_exists_reductionOrder (R : TRS L α) :
    Terminating (RewriteStep R) ↔
      ∃ gt : L.Term α → L.Term α → Prop, IsReductionOrder gt ∧ ∀ ⦃l r⦄, (l, r) ∈ R → gt l r := by
  constructor
  · intro hterm
    refine ⟨TransGen (RewriteStep R), ?_, fun l r hmem ↦ TransGen.single (rewriteStep_of_mem hmem)⟩
    have ht : Terminating (TransGen (RewriteStep R)) := hterm.to_transGen
    refine
      { irrefl := fun s hs ↦ ht.to_acyclic.irrefl s (TransGen.single hs)
        trans := fun _ _ _ h1 h2 ↦ h1.trans h2
        terminating := ht
        closedUnderSubst := fun s t σ h ↦ by
          induction h with
          | single hstep => exact TransGen.single (rewriteStep_closedUnderSubst R σ hstep)
          | tail _ hstep ih =>
            exact ih.tail (rewriteStep_closedUnderSubst R σ hstep)
        closedUnderContext := fun C s t h ↦ by
          induction h with
          | single hstep => exact TransGen.single (rewriteStep_closedUnderContext R C hstep)
          | tail _ hstep ih =>
            exact ih.tail (rewriteStep_closedUnderContext R C hstep) }
  · rintro ⟨gt, hro, hR⟩
    exact hro.terminating.of_le (fun _ _ hstep ↦
      rewriteStep_le_of_closed hro.closedUnderContext hro.closedUnderSubst hR hstep)

/-- Intersection of two rewrite preorders is a rewrite preorder. -/
theorem IsRewritePreorder.inter {geA geB : L.Term α → L.Term α → Prop}
    (hA : IsRewritePreorder geA) (hB : IsRewritePreorder geB) :
    IsRewritePreorder (fun s t ↦ geA s t ∧ geB s t) where
  refl s := ⟨hA.refl s, hB.refl s⟩
  trans _ _ _ h1 h2 := ⟨hA.trans h1.1 h2.1, hB.trans h1.2 h2.2⟩
  closedUnderSubst _ _ σ h := ⟨hA.closedUnderSubst σ h.1, hB.closedUnderSubst σ h.2⟩
  closedUnderContext C _ _ h := ⟨hA.closedUnderContext C h.1, hB.closedUnderContext C h.2⟩

/-- The trivial reduction triple `(T × T, T × T, ∅)`. -/
theorem isReductionTriple_trivial :
    IsReductionTriple (L := L) (α := α) (fun _ _ ↦ True) (fun _ _ ↦ True) (fun _ _ ↦ False) where
  rewritePreorder :=
    { refl := fun _ ↦ trivial
      trans := fun _ _ _ _ _ ↦ trivial
      closedUnderSubst := fun _ _ _ _ ↦ trivial
      closedUnderContext := fun _ _ _ _ ↦ trivial }
  orderPair :=
    { ge_refl := fun _ ↦ trivial
      ge_trans := fun _ _ _ _ _ ↦ trivial
      gt_irrefl := fun _ h ↦ h
      gt_trans := fun _ _ _ h _ ↦ h.elim
      ge_gt_trans := fun _ _ _ _ h ↦ h.elim
      gt_ge_trans := fun _ _ _ h _ ↦ h.elim }
  sqge_closedUnderSubst := fun _ _ _ _ ↦ trivial
  sqgt_closedUnderSubst := fun _ _ _ h ↦ h.elim
  terminating := WellFounded.intro fun _ ↦ Acc.intro _ fun _ h ↦ h.elim
  harmonious := fun _ _ _ _ _ ↦ trivial

/-- Every reduction pair `(ge, gt)` yields a reduction triple `(ge, ge, gt)`. -/
theorem IsReductionPair.toReductionTriple {ge gt : L.Term α → L.Term α → Prop}
    (h : IsReductionPair ge gt) : IsReductionTriple ge ge gt where
  rewritePreorder := h.rewritePreorder
  orderPair := h.orderPair
  sqge_closedUnderSubst := h.rewritePreorder.closedUnderSubst
  sqgt_closedUnderSubst := h.gt_closedUnderSubst
  terminating := h.terminating
  harmonious := fun f ts i _ hge ↦
    closedUnderContext_iff_arg.mp h.rewritePreorder.closedUnderContext f ts i hge

/-- Weak relation of the lexicographic combination of two order pairs `(geA, gtA)` and
`(geB, gtB)`. -/
def lexCombGe (geA gtA geB : β → β → Prop) (x y : β) : Prop :=
  gtA x y ∨ (geA x y ∧ geB x y)

/-- Strict relation of the lexicographic combination of two order pairs `(geA, gtA)` and
`(geB, gtB)`. -/
def lexCombGt (geA gtA gtB : β → β → Prop) (x y : β) : Prop :=
  gtA x y ∨ (geA x y ∧ gtB x y)

/-- Unfolding characterization of `lexCombGe`. -/
theorem lexCombGe_iff {geA gtA geB : β → β → Prop} {x y : β} :
    lexCombGe geA gtA geB x y ↔ gtA x y ∨ (geA x y ∧ geB x y) := Iff.rfl

/-- Unfolding characterization of `lexCombGt`. -/
theorem lexCombGt_iff {geA gtA gtB : β → β → Prop} {x y : β} :
    lexCombGt geA gtA gtB x y ↔ gtA x y ∨ (geA x y ∧ gtB x y) := Iff.rfl

/-- The lexicographic combination of two order pairs is an order pair. -/
theorem IsOrderPair.lexComb {geA gtA geB gtB : β → β → Prop}
    (hA : IsOrderPair geA gtA) (hB : IsOrderPair geB gtB) :
    IsOrderPair (lexCombGe geA gtA geB) (lexCombGt geA gtA gtB) where
  ge_refl x := Or.inr ⟨hA.ge_refl x, hB.ge_refl x⟩
  ge_trans x y z h1 h2 := by
    rcases h1 with h1 | ⟨h1A, h1B⟩ <;> rcases h2 with h2 | ⟨h2A, h2B⟩
    · exact Or.inl (hA.gt_trans h1 h2)
    · exact Or.inl (hA.gt_ge_trans h1 h2A)
    · exact Or.inl (hA.ge_gt_trans h1A h2)
    · exact Or.inr ⟨hA.ge_trans h1A h2A, hB.ge_trans h1B h2B⟩
  gt_irrefl x h := by
    rcases h with h | ⟨_, h⟩
    · exact hA.gt_irrefl x h
    · exact hB.gt_irrefl x h
  gt_trans x y z h1 h2 := by
    rcases h1 with h1 | ⟨h1A, h1B⟩ <;> rcases h2 with h2 | ⟨h2A, h2B⟩
    · exact Or.inl (hA.gt_trans h1 h2)
    · exact Or.inl (hA.gt_ge_trans h1 h2A)
    · exact Or.inl (hA.ge_gt_trans h1A h2)
    · exact Or.inr ⟨hA.ge_trans h1A h2A, hB.gt_trans h1B h2B⟩
  ge_gt_trans x y z h1 h2 := by
    rcases h1 with h1 | ⟨h1A, h1B⟩ <;> rcases h2 with h2 | ⟨h2A, h2B⟩
    · exact Or.inl (hA.gt_trans h1 h2)
    · exact Or.inl (hA.gt_ge_trans h1 h2A)
    · exact Or.inl (hA.ge_gt_trans h1A h2)
    · exact Or.inr ⟨hA.ge_trans h1A h2A, hB.ge_gt_trans h1B h2B⟩
  gt_ge_trans x y z h1 h2 := by
    rcases h1 with h1 | ⟨h1A, h1B⟩ <;> rcases h2 with h2 | ⟨h2A, h2B⟩
    · exact Or.inl (hA.gt_trans h1 h2)
    · exact Or.inl (hA.gt_ge_trans h1 h2A)
    · exact Or.inl (hA.ge_gt_trans h1A h2)
    · exact Or.inr ⟨hA.ge_trans h1A h2A, hB.gt_ge_trans h1B h2B⟩

/-- Well-foundedness of the strict lexicographic combination of two order pairs. -/
theorem terminating_lexCombGt {geA gtA gtB : β → β → Prop}
    (hA : IsOrderPair geA gtA) (htA : Terminating gtA) (htB : Terminating gtB) :
    Terminating (lexCombGt geA gtA gtB) := by
  have aux : ∀ x : β, SN gtA x → ∀ y : β, geA x y → SN gtB y → SN (lexCombGt geA gtA gtB) y := by
    intro x hx
    induction hx with
    | intro x _ ihx =>
      intro y hxy hy
      induction hy with
      | intro y _ ihy =>
        refine SN.intro fun z hyz ↦ ?_
        rcases hyz with hyzA | ⟨hyzA, hyzB⟩
        · exact ihx z (hA.ge_gt_trans hxy hyzA) z (hA.ge_refl z) (htB.apply z)
        · exact ihy z hyzB (hA.ge_trans hxy hyzA)
  exact Terminating.iff_forall_sn.mpr fun x ↦ aux x (htA.apply x) x (hA.ge_refl x) (htB.apply x)

/-- The lexicographic combination of two reduction triples is a reduction triple. -/
theorem IsReductionTriple.lexComb {geA sqgeA sqgtA geB sqgeB sqgtB : L.Term α → L.Term α → Prop}
    (hA : IsReductionTriple geA sqgeA sqgtA) (hB : IsReductionTriple geB sqgeB sqgtB) :
    IsReductionTriple (fun s t ↦ geA s t ∧ geB s t)
      (lexCombGe sqgeA sqgtA sqgeB) (lexCombGt sqgeA sqgtA sqgtB) where
  rewritePreorder := hA.rewritePreorder.inter hB.rewritePreorder
  orderPair := hA.orderPair.lexComb hB.orderPair
  sqge_closedUnderSubst _ _ σ h := by
    rcases h with h | ⟨h1, h2⟩
    · exact Or.inl (hA.sqgt_closedUnderSubst σ h)
    · exact Or.inr ⟨hA.sqge_closedUnderSubst σ h1, hB.sqge_closedUnderSubst σ h2⟩
  sqgt_closedUnderSubst _ _ σ h := by
    rcases h with h | ⟨h1, h2⟩
    · exact Or.inl (hA.sqgt_closedUnderSubst σ h)
    · exact Or.inr ⟨hA.sqge_closedUnderSubst σ h1, hB.sqgt_closedUnderSubst σ h2⟩
  terminating := terminating_lexCombGt hA.orderPair hA.terminating hB.terminating
  harmonious f ts i _ hge := Or.inr ⟨hA.harmonious f ts i hge.1, hB.harmonious f ts i hge.2⟩

end OrderStructures

/-! ### Lexicographic Extensions on Lists -/

section Lexicographic

variable {β : Type*}

/-- Weak lexicographic extension `ge^lex` of an order pair `(ge, gt)` on lists:
`l₁ ≥^lex l₂` holds if `l₂ = []`, or at the first differing head `gt a b`, or `ge a b` and the
tails satisfy `ge^lex`. -/
inductive LexGe (ge gt : β → β → Prop) : List β → List β → Prop
  /-- Any list is weakly lexicographically above the empty list. -/
  | nil (l : List β) : LexGe ge gt l []
  /-- A strict head decrease yields a weak lexicographic decrease. -/
  | head {a b : β} {l₁ l₂ : List β} : gt a b → LexGe ge gt (a :: l₁) (b :: l₂)
  /-- A weak head decrease with a weak tail decrease yields a weak lexicographic decrease. -/
  | tail {a b : β} {l₁ l₂ : List β} :
      ge a b → LexGe ge gt l₁ l₂ → LexGe ge gt (a :: l₁) (b :: l₂)

/-- Strict lexicographic extension `gt^lex` of an order pair `(ge, gt)` on lists:
`l₁ >^lex l₂` holds if `l₁` is nonempty and `l₂ = []`, or at the head `gt a b`, or `ge a b` and
the tails satisfy `gt^lex`. -/
inductive LexGt (ge gt : β → β → Prop) : List β → List β → Prop
  /-- Any nonempty list is strictly lexicographically above the empty list. -/
  | nil {a : β} (l : List β) : LexGt ge gt (a :: l) []
  /-- A strict head decrease yields a strict lexicographic decrease. -/
  | head {a b : β} {l₁ l₂ : List β} : gt a b → LexGt ge gt (a :: l₁) (b :: l₂)
  /-- A weak head decrease with a strict tail decrease yields a strict lexicographic decrease. -/
  | tail {a b : β} {l₁ l₂ : List β} :
      ge a b → LexGt ge gt l₁ l₂ → LexGt ge gt (a :: l₁) (b :: l₂)

/-- Strict lexicographic extension of a single relation `r` (Section 2), reusing Mathlib's
`List.Lex` on the flipped relation. -/
abbrev LexRel (r : β → β → Prop) (l₁ l₂ : List β) : Prop :=
  List.Lex (fun x y ↦ r y x) l₂ l₁

/-- `LexRel r` coincides with `LexGt Eq r`. -/
theorem lexRel_iff_lexGt_eq {r : β → β → Prop} {l₁ l₂ : List β} :
    LexRel r l₁ l₂ ↔ LexGt Eq r l₁ l₂ := by
  constructor
  · intro h
    induction h with
    | nil => exact .nil _
    | rel hab => exact .head hab
    | cons _ ih => exact .tail rfl ih
  · intro h
    induction h with
    | nil _ => exact .nil
    | head hab => exact .rel hab
    | tail heq _ ih =>
      subst heq
      exact .cons ih

/-- Strict lexicographic comparison implies weak lexicographic comparison. -/
theorem LexGt.to_lexGe {ge gt : β → β → Prop} {l₁ l₂ : List β} (h : LexGt ge gt l₁ l₂) :
    LexGe ge gt l₁ l₂ := by
  induction h with
  | nil _ => exact .nil _
  | head hab => exact .head hab
  | tail hab _ ih => exact .tail hab ih

/-- Monotonicity of `LexGe` in its underlying relations. -/
theorem LexGe.imp {ge₁ gt₁ ge₂ gt₂ : β → β → Prop} {l₁ l₂ : List β}
    (hge : ∀ a ∈ l₁, ∀ b ∈ l₂, ge₁ a b → ge₂ a b)
    (hgt : ∀ a ∈ l₁, ∀ b ∈ l₂, gt₁ a b → gt₂ a b)
    (h : LexGe ge₁ gt₁ l₁ l₂) : LexGe ge₂ gt₂ l₁ l₂ := by
  induction h with
  | nil _ => exact .nil _
  | head hab => exact .head (hgt _ List.mem_cons_self _ List.mem_cons_self hab)
  | tail hab _ ih =>
    refine .tail (hge _ List.mem_cons_self _ List.mem_cons_self hab) ?_
    exact ih (fun a ha b hb ↦ hge a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
      (fun a ha b hb ↦ hgt a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))

/-- Monotonicity of `LexGt` in its underlying relations. -/
theorem LexGt.imp {ge₁ gt₁ ge₂ gt₂ : β → β → Prop} {l₁ l₂ : List β}
    (hge : ∀ a ∈ l₁, ∀ b ∈ l₂, ge₁ a b → ge₂ a b)
    (hgt : ∀ a ∈ l₁, ∀ b ∈ l₂, gt₁ a b → gt₂ a b)
    (h : LexGt ge₁ gt₁ l₁ l₂) : LexGt ge₂ gt₂ l₁ l₂ := by
  induction h with
  | nil _ => exact .nil _
  | head hab => exact .head (hgt _ List.mem_cons_self _ List.mem_cons_self hab)
  | tail hab _ ih =>
    refine .tail (hge _ List.mem_cons_self _ List.mem_cons_self hab) ?_
    exact ih (fun a ha b hb ↦ hge a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
      (fun a ha b hb ↦ hgt a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))

/-- Pointwise reflexivity yields reflexivity of `LexGe`. -/
theorem lexGe_refl_of_forall {ge gt : β → β → Prop} {l : List β} (h : ∀ x ∈ l, ge x x) :
    LexGe ge gt l l := by
  induction l with
  | nil => exact .nil []
  | cons a tl ih =>
    exact .tail (h a List.mem_cons_self) (ih fun x hx ↦ h x (List.mem_cons_of_mem _ hx))

/-- Pointwise weak comparison on equal-length lists yields `LexGe`. -/
theorem lexGe_of_forall₂ {ge gt : β → β → Prop} {l₁ l₂ : List β} (h : List.Forall₂ ge l₁ l₂) :
    LexGe ge gt l₁ l₂ := by
  induction h with
  | nil => exact .nil []
  | cons hab _ ih => exact .tail hab ih

/-- Mapping a function preserving `(ge, gt)` preserves `LexGe`. -/
theorem LexGe.map {γ : Type*} {ge gt : β → β → Prop} {ge' gt' : γ → γ → Prop}
    (f : β → γ) {l₁ l₂ : List β}
    (hge : ∀ a ∈ l₁, ∀ b ∈ l₂, ge a b → ge' (f a) (f b))
    (hgt : ∀ a ∈ l₁, ∀ b ∈ l₂, gt a b → gt' (f a) (f b))
    (h : LexGe ge gt l₁ l₂) : LexGe ge' gt' (l₁.map f) (l₂.map f) := by
  induction h with
  | nil _ => exact .nil _
  | head hab => exact .head (hgt _ List.mem_cons_self _ List.mem_cons_self hab)
  | tail hab _ ih =>
    refine .tail (hge _ List.mem_cons_self _ List.mem_cons_self hab) ?_
    exact ih (fun a ha b hb ↦ hge a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
      (fun a ha b hb ↦ hgt a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))

/-- Mapping a function preserving `(ge, gt)` preserves `LexGt`. -/
theorem LexGt.map {γ : Type*} {ge gt : β → β → Prop} {ge' gt' : γ → γ → Prop}
    (f : β → γ) {l₁ l₂ : List β}
    (hge : ∀ a ∈ l₁, ∀ b ∈ l₂, ge a b → ge' (f a) (f b))
    (hgt : ∀ a ∈ l₁, ∀ b ∈ l₂, gt a b → gt' (f a) (f b))
    (h : LexGt ge gt l₁ l₂) : LexGt ge' gt' (l₁.map f) (l₂.map f) := by
  induction h with
  | nil _ => exact .nil _
  | head hab => exact .head (hgt _ List.mem_cons_self _ List.mem_cons_self hab)
  | tail hab _ ih =>
    refine .tail (hge _ List.mem_cons_self _ List.mem_cons_self hab) ?_
    exact ih (fun a ha b hb ↦ hge a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
      (fun a ha b hb ↦ hgt a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))

private lemma lex_trans_joint {ge gt : β → β → Prop} :
    ∀ {l₁ l₂ l₃ : List β},
      (∀ a ∈ l₁, ∀ b ∈ l₂, ∀ c ∈ l₃, ge a b → ge b c → ge a c) →
      (∀ a ∈ l₁, ∀ b ∈ l₂, ∀ c ∈ l₃, gt a b → gt b c → gt a c) →
      (∀ a ∈ l₁, ∀ b ∈ l₂, ∀ c ∈ l₃, ge a b → gt b c → gt a c) →
      (∀ a ∈ l₁, ∀ b ∈ l₂, ∀ c ∈ l₃, gt a b → ge b c → gt a c) →
      (LexGe ge gt l₁ l₂ → LexGe ge gt l₂ l₃ → LexGe ge gt l₁ l₃) ∧
      (LexGe ge gt l₁ l₂ → LexGt ge gt l₂ l₃ → LexGt ge gt l₁ l₃) ∧
      (LexGt ge gt l₁ l₂ → LexGe ge gt l₂ l₃ → LexGt ge gt l₁ l₃)
  | [], _, _, _, _, _, _ => by
    refine ⟨fun h12 h23 ↦ ?_, fun h12 h23 ↦ ?_, fun h12 _ ↦ by cases h12⟩
    · cases h12; cases h23; exact .nil []
    · cases h12; cases h23
  | a :: tl₁, l₂, l₃, hge_ge, hgt_gt, hge_gt, hgt_ge => by
    cases l₃ with
    | nil =>
      refine ⟨fun _ _ ↦ .nil _, fun h12 h23 ↦ ?_, fun _ _ ↦ .nil _⟩
      cases h12 with
      | nil => cases h23
      | head _ | tail _ _ => exact .nil _
    | cons c tl₃ =>
      cases l₂ with
      | nil =>
        refine ⟨(fun _ h23 ↦ by cases h23), (fun _ h23 ↦ by cases h23),
          (fun _ h23 ↦ by cases h23)⟩
      | cons b tl₂ =>
        have htl := lex_trans_joint (l₁ := tl₁) (l₂ := tl₂) (l₃ := tl₃)
          (fun x hx y hy z hz ↦ hge_ge x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)
            z (List.mem_cons_of_mem _ hz))
          (fun x hx y hy z hz ↦ hgt_gt x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)
            z (List.mem_cons_of_mem _ hz))
          (fun x hx y hy z hz ↦ hge_gt x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)
            z (List.mem_cons_of_mem _ hz))
          (fun x hx y hy z hz ↦ hgt_ge x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)
            z (List.mem_cons_of_mem _ hz))
        have ha : a ∈ a :: tl₁ := List.mem_cons_self
        have hb : b ∈ b :: tl₂ := List.mem_cons_self
        have hc : c ∈ c :: tl₃ := List.mem_cons_self
        refine ⟨fun h12 h23 ↦ ?_, fun h12 h23 ↦ ?_, fun h12 h23 ↦ ?_⟩
        · cases h12 with
          | head hab =>
            cases h23 with
            | head hbc => exact .head (hgt_gt a ha b hb c hc hab hbc)
            | tail hbc _ => exact .head (hgt_ge a ha b hb c hc hab hbc)
          | tail hab h1 =>
            cases h23 with
            | head hbc => exact .head (hge_gt a ha b hb c hc hab hbc)
            | tail hbc h2 => exact .tail (hge_ge a ha b hb c hc hab hbc) (htl.1 h1 h2)
        · cases h12 with
          | head hab =>
            cases h23 with
            | head hbc => exact .head (hgt_gt a ha b hb c hc hab hbc)
            | tail hbc _ => exact .head (hgt_ge a ha b hb c hc hab hbc)
          | tail hab h1 =>
            cases h23 with
            | head hbc => exact .head (hge_gt a ha b hb c hc hab hbc)
            | tail hbc h2 => exact .tail (hge_ge a ha b hb c hc hab hbc) (htl.2.1 h1 h2)
        · cases h12 with
          | head hab =>
            cases h23 with
            | head hbc => exact .head (hgt_gt a ha b hb c hc hab hbc)
            | tail hbc _ => exact .head (hgt_ge a ha b hb c hc hab hbc)
          | tail hab h1 =>
            cases h23 with
            | head hbc => exact .head (hge_gt a ha b hb c hc hab hbc)
            | tail hbc h2 => exact .tail (hge_ge a ha b hb c hc hab hbc) (htl.2.2 h1 h2)

/-- Local transitivity of `LexGe` given transitivity and compatibility on list elements. -/
theorem LexGe.trans_of_mem {ge gt : β → β → Prop} {l₁ l₂ l₃ : List β}
    (hge_ge : ∀ a ∈ l₁, ∀ b ∈ l₂, ∀ c ∈ l₃, ge a b → ge b c → ge a c)
    (hgt_gt : ∀ a ∈ l₁, ∀ b ∈ l₂, ∀ c ∈ l₃, gt a b → gt b c → gt a c)
    (hge_gt : ∀ a ∈ l₁, ∀ b ∈ l₂, ∀ c ∈ l₃, ge a b → gt b c → gt a c)
    (hgt_ge : ∀ a ∈ l₁, ∀ b ∈ l₂, ∀ c ∈ l₃, gt a b → ge b c → gt a c)
    (h12 : LexGe ge gt l₁ l₂) (h23 : LexGe ge gt l₂ l₃) : LexGe ge gt l₁ l₃ :=
  (lex_trans_joint hge_ge hgt_gt hge_gt hgt_ge).1 h12 h23

/-- Local left compatibility `LexGe · LexGt ⊆ LexGt` on list elements. -/
theorem LexGe.trans_lexGt_of_mem {ge gt : β → β → Prop} {l₁ l₂ l₃ : List β}
    (hge_ge : ∀ a ∈ l₁, ∀ b ∈ l₂, ∀ c ∈ l₃, ge a b → ge b c → ge a c)
    (hgt_gt : ∀ a ∈ l₁, ∀ b ∈ l₂, ∀ c ∈ l₃, gt a b → gt b c → gt a c)
    (hge_gt : ∀ a ∈ l₁, ∀ b ∈ l₂, ∀ c ∈ l₃, ge a b → gt b c → gt a c)
    (hgt_ge : ∀ a ∈ l₁, ∀ b ∈ l₂, ∀ c ∈ l₃, gt a b → ge b c → gt a c)
    (h12 : LexGe ge gt l₁ l₂) (h23 : LexGt ge gt l₂ l₃) : LexGt ge gt l₁ l₃ :=
  (lex_trans_joint hge_ge hgt_gt hge_gt hgt_ge).2.1 h12 h23

/-- Local right compatibility `LexGt · LexGe ⊆ LexGt` on list elements. -/
theorem LexGt.trans_lexGe_of_mem {ge gt : β → β → Prop} {l₁ l₂ l₃ : List β}
    (hge_ge : ∀ a ∈ l₁, ∀ b ∈ l₂, ∀ c ∈ l₃, ge a b → ge b c → ge a c)
    (hgt_gt : ∀ a ∈ l₁, ∀ b ∈ l₂, ∀ c ∈ l₃, gt a b → gt b c → gt a c)
    (hge_gt : ∀ a ∈ l₁, ∀ b ∈ l₂, ∀ c ∈ l₃, ge a b → gt b c → gt a c)
    (hgt_ge : ∀ a ∈ l₁, ∀ b ∈ l₂, ∀ c ∈ l₃, gt a b → ge b c → gt a c)
    (h12 : LexGt ge gt l₁ l₂) (h23 : LexGe ge gt l₂ l₃) : LexGt ge gt l₁ l₃ :=
  (lex_trans_joint hge_ge hgt_gt hge_gt hgt_ge).2.2 h12 h23

/-- Local irreflexivity of `LexGt`. -/
theorem not_lexGt_self {ge gt : β → β → Prop} {l : List β}
    (hirr : ∀ x ∈ l, ¬ gt x x) : ¬ LexGt ge gt l l := by
  induction l with
  | nil =>
    intro h
    cases h
  | cons a tl ih =>
    intro h
    cases h with
    | head haa => exact hirr a List.mem_cons_self haa
    | tail _ htl => exact ih (fun x hx ↦ hirr x (List.mem_cons_of_mem _ hx)) htl

/-- If `a` is strongly normalizing under `gt` and `ge a b` for an order pair `(ge, gt)`, then `b`
is strongly normalizing under `gt`. -/
theorem sn_of_ge {ge gt : β → β → Prop} (hop : IsOrderPair ge gt) {a b : β}
    (ha : SN gt a) (hab : ge a b) : SN gt b :=
  SN.intro fun _ hbc ↦ ha.of_rel (hop.ge_gt_trans hab hbc)

/-- Bounded-length `LexGt` on the subtype of `SN gt` elements is well-founded whenever `(ge, gt)`
is an order pair. -/
theorem acc_lexGt_of_length_le {ge gt : β → β → Prop} (hop : IsOrderPair ge gt) (K : ℕ) :
    ∀ l : List {x : β // SN gt x}, l.length ≤ K →
      Acc (fun l' l : List {x : β // SN gt x} ↦
        l'.length ≤ K ∧ LexGt ge gt (l.map Subtype.val) (l'.map Subtype.val)) l := by
  induction K with
  | zero =>
    intro l hl
    have hl' : l = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hl)
    subst hl'
    refine Acc.intro [] fun l' h ↦ ?_
    cases h.2
  | succ K ihK =>
    have hnil : Acc (fun l' l : List {x : β // SN gt x} ↦
        l'.length ≤ K + 1 ∧ LexGt ge gt (l.map Subtype.val) (l'.map Subtype.val)) [] :=
      Acc.intro [] fun _ h ↦ by cases h.2
    have hcons : ∀ (a : {x : β // SN gt x}) (a' : {x : β // SN gt x}),
        ge a.val a'.val → ∀ (tl : List {x : β // SN gt x}), tl.length ≤ K →
        Acc (fun l' l : List {x : β // SN gt x} ↦
          l'.length ≤ K + 1 ∧ LexGt ge gt (l.map Subtype.val) (l'.map Subtype.val)) (a' :: tl) := by
      intro a
      obtain ⟨av, ha⟩ := a
      induction ha with
      | intro av _ ihav =>
        intro a' haa' tl htl
        have htlAcc := ihK tl htl
        induction htlAcc generalizing a' with
        | intro tl _ ihtl =>
          refine Acc.intro (a' :: tl) fun l' hl' ↦ ?_
          rcases hl' with ⟨hl'len, hlex⟩
          cases l' with
          | nil => exact hnil
          | cons b tl' =>
            have htl'len : tl'.length ≤ K := Nat.le_of_succ_le_succ hl'len
            cases hlex with
            | head hab =>
              exact ihav b.val (hop.ge_gt_trans haa' hab) b (hop.ge_refl b.val) tl' htl'len
            | tail hab hlextl =>
              exact ihtl tl' ⟨htl'len, hlextl⟩ b (hop.ge_trans haa' hab) htl'len
    intro l hl
    cases l with
    | nil => exact hnil
    | cons a tl =>
      exact hcons a a (hop.ge_refl a.val) tl (Nat.le_of_succ_le_succ hl)

end Lexicographic

/-! ### Partial Statuses (Section 3) -/

section PartialStatus

variable {L : Language.{u, v}} {α : Type w}

/-- A *partial status* `π` assigns to each `n`-ary function symbol `f` a strictly increasing list
of argument indices in `Fin n` (representing `[i_1, ..., i_m]` with `1 ≤ i_1 < ... < i_m ≤ n`). -/
@[ext]
structure PartialStatus (L : Language.{u, v}) where
  /-- The ordered list of selected argument positions for each function symbol. -/
  positions : ∀ {n : ℕ}, L.Functions n → List (Fin n)
  /-- Selected argument positions are strictly increasing. -/
  strictlyIncreasing : ∀ {n : ℕ} (f : L.Functions n), (positions f).Pairwise (· < ·)

/-- Applies a partial status `π` at function symbol `f` to an argument tuple `ts`, returning
`[ts i_1, ..., ts i_m]`. -/
def PartialStatus.apply {γ : Type*} (π : PartialStatus L) {n : ℕ} (f : L.Functions n)
    (ts : Fin n → γ) : List γ :=
  (π.positions f).map ts

/-- Formula for `PartialStatus.apply`. -/
theorem PartialStatus.apply_eq_map {γ : Type*} (π : PartialStatus L) {n : ℕ} (f : L.Functions n)
    (ts : Fin n → γ) : π.apply f ts = (π.positions f).map ts := by rfl

/-- The length of `π.apply f ts` equals the length of `π.positions f`. -/
@[simp]
theorem PartialStatus.length_apply {γ : Type*} (π : PartialStatus L) {n : ℕ} (f : L.Functions n)
    (ts : Fin n → γ) : (π.apply f ts).length = (π.positions f).length :=
  List.length_map _

/-- Mapping a function over `π.apply f ts` equals applying `π` to `g ∘ ts`. -/
theorem PartialStatus.map_apply {γ δ : Type*} (π : PartialStatus L) {n : ℕ} (f : L.Functions n)
    (ts : Fin n → γ) (g : γ → δ) : (π.apply f ts).map g = π.apply f (fun i ↦ g (ts i)) := by
  simp only [PartialStatus.apply, List.map_map, Function.comp_def]

/-- Membership in `π.apply f ts`. -/
theorem PartialStatus.mem_apply_iff {γ : Type*} {π : PartialStatus L} {n : ℕ}
    {f : L.Functions n} {ts : Fin n → γ} {y : γ} :
    y ∈ π.apply f ts ↔ ∃ i ∈ π.positions f, ts i = y := by
  simp only [PartialStatus.apply, List.mem_map]

/-- The number of selected argument positions for an `n`-ary symbol is at most `n`. -/
theorem PartialStatus.length_positions_le (π : PartialStatus L) {n : ℕ} (f : L.Functions n) :
    (π.positions f).length ≤ n := by
  have hnodup : (π.positions f).Nodup := (π.strictlyIncreasing f).imp (fun h ↦ ne_of_lt h)
  simpa only [Fintype.card_fin] using hnodup.length_le_card

/-- A partial status `π` is *total* if it selects `[0, ..., n - 1]` (i.e. all arguments in order)
for every `n`-ary function symbol `f`. -/
def PartialStatus.IsTotal (π : PartialStatus L) : Prop :=
  ∀ {n : ℕ} (f : L.Functions n), π.positions f = List.finRange n

/-- Characterization of `PartialStatus.IsTotal`. -/
theorem PartialStatus.isTotal_iff {π : PartialStatus L} :
    π.IsTotal ↔ ∀ {n : ℕ} (f : L.Functions n), π.positions f = List.finRange n := Iff.rfl

/-- The canonical total partial status selecting all argument positions in order. -/
def PartialStatus.total (L : Language.{u, v}) : PartialStatus L where
  positions _ := List.finRange _
  strictlyIncreasing _ := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simpa only [List.getElem_finRange, Fin.lt_def, Fin.val_cast] using hij

/-- `PartialStatus.total L` is total. -/
theorem PartialStatus.isTotal_total (L : Language.{u, v}) : (PartialStatus.total L).IsTotal :=
  fun _ ↦ rfl

/-- If `π` is total, then every argument index `i : Fin n` belongs to `π.positions f`. -/
theorem PartialStatus.mem_positions_of_isTotal {π : PartialStatus L} (hπ : π.IsTotal)
    {n : ℕ} (f : L.Functions n) (i : Fin n) : i ∈ π.positions f := by
  rw [hπ f]
  exact List.mem_finRange i

/-- A relation `r` on terms is *simple with respect to `π`* if `r (f(t_1, ..., t_n)) t_i` holds
for every `n`-ary symbol `f`, arguments `ts`, and `i ∈ π(f)`. -/
def PartialStatus.IsSimple (π : PartialStatus L) (r : L.Term α → L.Term α → Prop) : Prop :=
  ∀ {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term α) (i : Fin n),
    i ∈ π.positions f → r (.func f ts) (ts i)

/-- Characterization of `PartialStatus.IsSimple`. -/
theorem PartialStatus.isSimple_iff {π : PartialStatus L} {r : L.Term α → L.Term α → Prop} :
    π.IsSimple r ↔
      ∀ {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term α) (i : Fin n),
        i ∈ π.positions f → r (.func f ts) (ts i) := Iff.rfl

/-- Elimination principle for `PartialStatus.IsSimple`. -/
theorem PartialStatus.IsSimple.rel {π : PartialStatus L} {r : L.Term α → L.Term α → Prop}
    (h : π.IsSimple r) {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term α) (i : Fin n)
    (hi : i ∈ π.positions f) : r (.func f ts) (ts i) :=
  h f ts i hi

/-- Every relation with the subterm property is simple with respect to every partial status `π`. -/
theorem HasSubtermProperty.isSimple {r : L.Term α → L.Term α → Prop}
    (hsub : HasSubtermProperty r) (π : PartialStatus L) : π.IsSimple r :=
  fun f ts i _ ↦ hsub (.immediate f ts i)

/-- If `π` is total and `r` is transitive and `π`-simple, then `r` has the subterm property. -/
theorem PartialStatus.hasSubtermProperty_of_isTotal {π : PartialStatus L} (hπ : π.IsTotal)
    {r : L.Term α → L.Term α → Prop} (htrans : ∀ ⦃a b c⦄, r a b → r b c → r a c)
    (hsimp : π.IsSimple r) : HasSubtermProperty r :=
  hasSubtermProperty_of_trans_arg htrans
    (fun f ts i ↦ hsimp f ts i (PartialStatus.mem_positions_of_isTotal hπ f i))

end PartialStatus

/-! ### Canonical Reduction Triples: Algebras, Fresh-Root Algebras, and Precedences -/

section CanonicalTriples

variable {L : Language.{u, v}} {α : Type w}

/-- Weak relation `s ≥_A t` induced by an ordered `L`-algebra `M`: `s.realize v ≥ t.realize v`
for all variable assignments `v : α → M`. -/
def algebraGe (M : Type*) [L.Structure M] [Preorder M] (s t : L.Term α) : Prop :=
  ∀ v : α → M, t.realize v ≤ s.realize v

/-- Characterization of `algebraGe`. -/
theorem algebraGe_iff {M : Type*} [L.Structure M] [Preorder M] {s t : L.Term α} :
    algebraGe M s t ↔ ∀ v : α → M, t.realize v ≤ s.realize v := Iff.rfl

/-- Strict relation `s >_A t` induced by an ordered `L`-algebra `M`: `s.realize v > t.realize v`
for all variable assignments `v : α → M`. -/
def algebraGt (M : Type*) [L.Structure M] [Preorder M] (s t : L.Term α) : Prop :=
  ∀ v : α → M, t.realize v < s.realize v

/-- Characterization of `algebraGt`. -/
theorem algebraGt_iff {M : Type*} [L.Structure M] [Preorder M] {s t : L.Term α} :
    algebraGt M s t ↔ ∀ v : α → M, t.realize v < s.realize v := Iff.rfl

/-- Weak monotonicity of an ordered `L`-algebra `M`: every operation is monotone in each
argument. -/
def IsWeaklyMonotoneAlgebra (L : Language.{u, v}) (M : Type*) [L.Structure M] [Preorder M] :
    Prop :=
  ∀ {n : ℕ} (f : L.Functions n) (xs ys : Fin n → M),
    (∀ i, xs i ≤ ys i) → Structure.funMap f xs ≤ Structure.funMap f ys

/-- Characterization of `IsWeaklyMonotoneAlgebra`. -/
theorem isWeaklyMonotoneAlgebra_iff {M : Type*} [L.Structure M] [Preorder M] :
    IsWeaklyMonotoneAlgebra L M ↔
      ∀ {n : ℕ} (f : L.Functions n) (xs ys : Fin n → M),
        (∀ i, xs i ≤ ys i) → Structure.funMap f xs ≤ Structure.funMap f ys := Iff.rfl

/-- Every weakly monotone, well-founded, nonempty ordered algebra `M` induces a reduction triple
`(≥_M, ≥_M, >_M)`. -/
theorem isReductionTriple_algebra (M : Type*) [L.Structure M] [Preorder M] [Nonempty M]
    (hmono : IsWeaklyMonotoneAlgebra L M) (hwf : WellFounded ((· < ·) : M → M → Prop)) :
    IsReductionTriple (L := L) (α := α) (algebraGe M) (algebraGe M) (algebraGt M) := by
  have hge_ctx : ClosedUnderContext (algebraGe (L := L) (α := α) M) := by
    rw [closedUnderContext_iff_arg]
    intro n f ts i u hru v
    simp only [Term.realize_func]
    refine hmono f _ _ fun j ↦ ?_
    by_cases hji : j = i
    · subst hji
      simp only [Function.update_self]
      exact hru v
    · simp only [Function.update_of_ne hji, le_refl]
  have hge_subst : ClosedUnderSubst (algebraGe (L := L) (α := α) M) := by
    intro s t σ hst v
    simp only [Term.realize_subst]
    exact hst (fun x ↦ (σ x).realize v)
  have hgt_subst : ClosedUnderSubst (algebraGt (L := L) (α := α) M) := by
    intro s t σ hst v
    simp only [Term.realize_subst]
    exact hst (fun x ↦ (σ x).realize v)
  refine
    { rewritePreorder :=
        { refl := fun s v ↦ le_refl _
          trans := fun _ _ _ h1 h2 v ↦ le_trans (h2 v) (h1 v)
          closedUnderSubst := hge_subst
          closedUnderContext := hge_ctx }
      orderPair :=
        { ge_refl := fun s v ↦ le_refl _
          ge_trans := fun _ _ _ h1 h2 v ↦ le_trans (h2 v) (h1 v)
          gt_irrefl := fun s hs ↦ by
            obtain ⟨m₀⟩ := ‹Nonempty M›
            exact lt_irrefl _ (hs fun _ ↦ m₀)
          gt_trans := fun _ _ _ h1 h2 v ↦ lt_trans (h2 v) (h1 v)
          ge_gt_trans := fun _ _ _ h1 h2 v ↦ lt_of_lt_of_le (h2 v) (h1 v)
          gt_ge_trans := fun _ _ _ h1 h2 v ↦ lt_of_le_of_lt (h2 v) (h1 v) }
      sqge_closedUnderSubst := hge_subst
      sqgt_closedUnderSubst := hgt_subst
      terminating := by
        obtain ⟨m₀⟩ := ‹Nonempty M›
        refine WellFounded.mono (hwf.onFun (f := fun t : L.Term α ↦ t.realize fun _ ↦ m₀)) ?_
        intro t s hst
        exact hst (fun _ ↦ m₀)
      harmonious := fun f ts i _ hge ↦ closedUnderContext_iff_arg.mp hge_ctx f ts i hge }

/-- Evaluation of the fresh-root-symbol term `t^! = f^!(t_1, ..., t_n)` for a compound term
`t = f(t_1, ..., t_n)`, using an interpretation `funMapBang` for the fresh symbols `f^!`
(Section 3, before Example `ex:spo`). -/
def realizeBang {M : Type*} [L.Structure M]
    (funMapBang : ∀ {n : ℕ}, L.Functions n → (Fin n → M) → M)
    (v : α → M) : L.Term α → Option M
  | .var _ => none
  | .func f ts => some (funMapBang f fun i ↦ (ts i).realize v)

/-- Weak relation `s ⊒_A t` for the fresh-root-symbol reduction triple: either `s` and `t` are
the same variable, or both are non-variables with `s^! ≥_A t^!`. -/
def algebraBangSqge (M : Type*) [L.Structure M] [Preorder M]
    (funMapBang : ∀ {n : ℕ}, L.Functions n → (Fin n → M) → M)
    (s t : L.Term α) : Prop :=
  (∃ x : α, s = .var x ∧ t = .var x) ∨
    (∃ (m n : ℕ) (f : L.Functions m) (ss : Fin m → L.Term α)
      (g : L.Functions n) (ts : Fin n → L.Term α),
      s = .func f ss ∧ t = .func g ts ∧
        ∀ v : α → M, funMapBang g (fun j ↦ (ts j).realize v) ≤
          funMapBang f (fun i ↦ (ss i).realize v))

/-- Strict relation `s ⊐_A t` for the fresh-root-symbol reduction triple: both `s` and `t` are
non-variables with `s^! >_A t^!`. -/
def algebraBangSqgt (M : Type*) [L.Structure M] [Preorder M]
    (funMapBang : ∀ {n : ℕ}, L.Functions n → (Fin n → M) → M)
    (s t : L.Term α) : Prop :=
  ∃ (m n : ℕ) (f : L.Functions m) (ss : Fin m → L.Term α)
    (g : L.Functions n) (ts : Fin n → L.Term α),
    s = .func f ss ∧ t = .func g ts ∧
      ∀ v : α → M, funMapBang g (fun j ↦ (ts j).realize v) <
        funMapBang f (fun i ↦ (ss i).realize v)

/-- Characterization of `algebraBangSqge`. -/
theorem algebraBangSqge_iff {M : Type*} [L.Structure M] [Preorder M]
    {funMapBang : ∀ {n : ℕ}, L.Functions n → (Fin n → M) → M} {s t : L.Term α} :
    algebraBangSqge M funMapBang s t ↔
      (∃ x : α, s = .var x ∧ t = .var x) ∨
        (∃ (m n : ℕ) (f : L.Functions m) (ss : Fin m → L.Term α)
          (g : L.Functions n) (ts : Fin n → L.Term α),
          s = .func f ss ∧ t = .func g ts ∧
            ∀ v : α → M, funMapBang g (fun j ↦ (ts j).realize v) ≤
              funMapBang f (fun i ↦ (ss i).realize v)) := Iff.rfl

/-- Characterization of `algebraBangSqgt`. -/
theorem algebraBangSqgt_iff {M : Type*} [L.Structure M] [Preorder M]
    {funMapBang : ∀ {n : ℕ}, L.Functions n → (Fin n → M) → M} {s t : L.Term α} :
    algebraBangSqgt M funMapBang s t ↔
      ∃ (m n : ℕ) (f : L.Functions m) (ss : Fin m → L.Term α)
        (g : L.Functions n) (ts : Fin n → L.Term α),
        s = .func f ss ∧ t = .func g ts ∧
          ∀ v : α → M, funMapBang g (fun j ↦ (ts j).realize v) <
            funMapBang f (fun i ↦ (ss i).realize v) := Iff.rfl

/-- If both `funMap` and `funMapBang` are weakly monotone on a well-founded nonempty ordered
algebra `M`, then `(≥_M, ⊒_M^!, ⊐_M^!)` is a reduction triple (Section 3, before `ex:spo`). -/
theorem isReductionTriple_algebraBang (M : Type*) [L.Structure M] [Preorder M] [Nonempty M]
    (funMapBang : ∀ {n : ℕ}, L.Functions n → (Fin n → M) → M)
    (hmono : IsWeaklyMonotoneAlgebra L M)
    (hmonoBang : ∀ {n : ℕ} (f : L.Functions n) (xs ys : Fin n → M),
      (∀ i, xs i ≤ ys i) → funMapBang f xs ≤ funMapBang f ys)
    (hwf : WellFounded ((· < ·) : M → M → Prop)) :
    IsReductionTriple (L := L) (α := α) (algebraGe M)
      (algebraBangSqge M funMapBang) (algebraBangSqgt M funMapBang) := by
  have hbase := isReductionTriple_algebra (L := L) (α := α) M hmono hwf
  have hsqge_refl : ∀ s : L.Term α, algebraBangSqge M funMapBang s s := by
    intro s
    cases s with
    | var x => exact Or.inl ⟨x, rfl, rfl⟩
    | func f ss => exact Or.inr ⟨_, _, f, ss, f, ss, rfl, rfl, fun _ ↦ le_refl _⟩
  refine
    { rewritePreorder := hbase.rewritePreorder
      orderPair :=
        { ge_refl := hsqge_refl
          ge_trans := fun x y z h1 h2 ↦ by
            rcases h1 with ⟨a, rfl, rfl⟩ | ⟨m, n, f, ss, g, ts, rfl, rfl, h1⟩
            · exact h2
            · rcases h2 with ⟨a, hEq, _⟩ | ⟨n', k, g', ts', h, us, hEq, rfl, h2⟩
              · cases hEq
              · cases hEq
                exact Or.inr ⟨m, k, f, ss, h, us, rfl, rfl, fun v ↦ le_trans (h2 v) (h1 v)⟩
          gt_irrefl := fun s h ↦ by
            obtain ⟨m₀⟩ := ‹Nonempty M›
            rcases h with ⟨m, n, f, ss, g, ts, h1, h2, hlt⟩
            rw [h1] at h2
            cases h2
            exact lt_irrefl _ (hlt fun _ ↦ m₀)
          gt_trans := fun x y z h1 h2 ↦ by
            rcases h1 with ⟨m, n, f, ss, g, ts, rfl, rfl, h1⟩
            rcases h2 with ⟨n', k, g', ts', h, us, hEq, rfl, h2⟩
            cases hEq
            exact ⟨m, k, f, ss, h, us, rfl, rfl, fun v ↦ lt_trans (h2 v) (h1 v)⟩
          ge_gt_trans := fun x y z h1 h2 ↦ by
            rcases h1 with ⟨a, rfl, rfl⟩ | ⟨m, n, f, ss, g, ts, rfl, rfl, h1⟩
            · exact h2
            · rcases h2 with ⟨n', k, g', ts', h, us, hEq, rfl, h2⟩
              cases hEq
              exact ⟨m, k, f, ss, h, us, rfl, rfl, fun v ↦ lt_of_lt_of_le (h2 v) (h1 v)⟩
          gt_ge_trans := fun x y z h1 h2 ↦ by
            rcases h1 with ⟨m, n, f, ss, g, ts, rfl, rfl, h1⟩
            rcases h2 with ⟨a, hEq, rfl⟩ | ⟨n', k, g', ts', h, us, hEq, rfl, h2⟩
            · cases hEq
            · cases hEq
              exact ⟨m, k, f, ss, h, us, rfl, rfl, fun v ↦ lt_of_le_of_lt (h2 v) (h1 v)⟩ }
      sqge_closedUnderSubst := fun s t σ h ↦ by
        rcases h with ⟨x, rfl, rfl⟩ | ⟨m, n, f, ss, g, ts, rfl, rfl, hle⟩
        · exact hsqge_refl _
        · refine Or.inr ⟨m, n, f, fun i ↦ (ss i).subst σ, g, fun j ↦ (ts j).subst σ,
            rfl, rfl, fun v ↦ ?_⟩
          simpa only [Term.realize_subst] using hle (fun x ↦ (σ x).realize v)
      sqgt_closedUnderSubst := fun s t σ h ↦ by
        rcases h with ⟨m, n, f, ss, g, ts, rfl, rfl, hlt⟩
        refine ⟨m, n, f, fun i ↦ (ss i).subst σ, g, fun j ↦ (ts j).subst σ,
          rfl, rfl, fun v ↦ ?_⟩
        simpa only [Term.realize_subst] using hlt (fun x ↦ (σ x).realize v)
      terminating := by
        obtain ⟨m₀⟩ := ‹Nonempty M›
        let meas : L.Term α → M := fun t ↦
          match t with
          | .var _ => m₀
          | .func f ts => funMapBang f fun i ↦ (ts i).realize (fun _ ↦ m₀)
        refine WellFounded.mono (hwf.onFun (f := meas)) ?_
        rintro t s ⟨m, n, f, ss, g, ts, rfl, rfl, hlt⟩
        exact hlt (fun _ ↦ m₀)
      harmonious := fun f ts i u hge ↦ by
        refine Or.inr ⟨_, _, f, ts, f, Function.update ts i u, rfl, rfl, fun v ↦ ?_⟩
        refine hmonoBang f _ _ fun j ↦ ?_
        by_cases hji : j = i
        · subst hji
          simp only [Function.update_self]
          exact hge v
        · simp only [Function.update_of_ne hji, le_refl] }

/-- Weak head-symbol relation induced by a precedence `(precGe, precGt)` on function symbols
`Σ n, L.Functions n`. -/
def precSqge (precGe : (Σ n, L.Functions n) → (Σ n, L.Functions n) → Prop)
    (s t : L.Term α) : Prop :=
  (∃ x : α, s = .var x ∧ t = .var x) ∨
    (∃ (m n : ℕ) (f : L.Functions m) (ss : Fin m → L.Term α)
      (g : L.Functions n) (ts : Fin n → L.Term α),
      s = .func f ss ∧ t = .func g ts ∧ precGe ⟨m, f⟩ ⟨n, g⟩)

/-- Strict head-symbol relation induced by a precedence `(precGe, precGt)` on function symbols. -/
def precSqgt (precGt : (Σ n, L.Functions n) → (Σ n, L.Functions n) → Prop)
    (s t : L.Term α) : Prop :=
  ∃ (m n : ℕ) (f : L.Functions m) (ss : Fin m → L.Term α)
    (g : L.Functions n) (ts : Fin n → L.Term α),
    s = .func f ss ∧ t = .func g ts ∧ precGt ⟨m, f⟩ ⟨n, g⟩

/-- Characterization of `precSqge`. -/
theorem precSqge_iff {precGe : (Σ n, L.Functions n) → (Σ n, L.Functions n) → Prop}
    {s t : L.Term α} :
    precSqge precGe s t ↔
      (∃ x : α, s = .var x ∧ t = .var x) ∨
        (∃ (m n : ℕ) (f : L.Functions m) (ss : Fin m → L.Term α)
          (g : L.Functions n) (ts : Fin n → L.Term α),
          s = .func f ss ∧ t = .func g ts ∧ precGe ⟨m, f⟩ ⟨n, g⟩) := Iff.rfl

/-- Characterization of `precSqgt`. -/
theorem precSqgt_iff {precGt : (Σ n, L.Functions n) → (Σ n, L.Functions n) → Prop}
    {s t : L.Term α} :
    precSqgt precGt s t ↔
      ∃ (m n : ℕ) (f : L.Functions m) (ss : Fin m → L.Term α)
        (g : L.Functions n) (ts : Fin n → L.Term α),
        s = .func f ss ∧ t = .func g ts ∧ precGt ⟨m, f⟩ ⟨n, g⟩ := Iff.rfl

/-- Every well-founded precedence order pair `(precGe, precGt)` on function symbols induces a
reduction triple `(T × T, precSqge, precSqgt)` (Section 2). -/
theorem isReductionTriple_precedence
    {precGe precGt : (Σ n, L.Functions n) → (Σ n, L.Functions n) → Prop}
    (hop : IsOrderPair precGe precGt) (hwf : Terminating precGt) :
    IsReductionTriple (L := L) (α := α) (fun _ _ ↦ True) (precSqge precGe) (precSqgt precGt) := by
  have hrefl : ∀ s : L.Term α, precSqge precGe s s := by
    intro s
    cases s with
    | var x => exact Or.inl ⟨x, rfl, rfl⟩
    | func f ss => exact Or.inr ⟨_, _, f, ss, f, ss, rfl, rfl, hop.ge_refl _⟩
  refine
    { rewritePreorder := (isReductionTriple_trivial (L := L) (α := α)).rewritePreorder
      orderPair :=
        { ge_refl := hrefl
          ge_trans := fun x y z h1 h2 ↦ by
            rcases h1 with ⟨a, rfl, rfl⟩ | ⟨m, n, f, ss, g, ts, rfl, rfl, h1⟩
            · exact h2
            · rcases h2 with ⟨a, hEq, _⟩ | ⟨n', k, g', ts', h, us, hEq, rfl, h2⟩
              · cases hEq
              · cases hEq
                exact Or.inr ⟨m, k, f, ss, h, us, rfl, rfl, hop.ge_trans h1 h2⟩
          gt_irrefl := fun s h ↦ by
            rcases h with ⟨m, n, f, ss, g, ts, h1, h2, hgt⟩
            rw [h1] at h2
            cases h2
            exact hop.gt_irrefl _ hgt
          gt_trans := fun x y z h1 h2 ↦ by
            rcases h1 with ⟨m, n, f, ss, g, ts, rfl, rfl, h1⟩
            rcases h2 with ⟨n', k, g', ts', h, us, hEq, rfl, h2⟩
            cases hEq
            exact ⟨m, k, f, ss, h, us, rfl, rfl, hop.gt_trans h1 h2⟩
          ge_gt_trans := fun x y z h1 h2 ↦ by
            rcases h1 with ⟨a, rfl, rfl⟩ | ⟨m, n, f, ss, g, ts, rfl, rfl, h1⟩
            · exact h2
            · rcases h2 with ⟨n', k, g', ts', h, us, hEq, rfl, h2⟩
              cases hEq
              exact ⟨m, k, f, ss, h, us, rfl, rfl, hop.ge_gt_trans h1 h2⟩
          gt_ge_trans := fun x y z h1 h2 ↦ by
            rcases h1 with ⟨m, n, f, ss, g, ts, rfl, rfl, h1⟩
            rcases h2 with ⟨a, hEq, rfl⟩ | ⟨n', k, g', ts', h, us, hEq, rfl, h2⟩
            · cases hEq
            · cases hEq
              exact ⟨m, k, f, ss, h, us, rfl, rfl, hop.gt_ge_trans h1 h2⟩ }
      sqge_closedUnderSubst := fun s t σ h ↦ by
        rcases h with ⟨x, rfl, rfl⟩ | ⟨m, n, f, ss, g, ts, rfl, rfl, hfg⟩
        · exact hrefl _
        · exact Or.inr ⟨m, n, f, fun i ↦ (ss i).subst σ, g, fun j ↦ (ts j).subst σ, rfl, rfl, hfg⟩
      sqgt_closedUnderSubst := fun s t σ h ↦ by
        rcases h with ⟨m, n, f, ss, g, ts, rfl, rfl, hfg⟩
        exact ⟨m, n, f, fun i ↦ (ss i).subst σ, g, fun j ↦ (ts j).subst σ, rfl, rfl, hfg⟩
      terminating := by
        refine Terminating.iff_forall_sn.mpr fun s ↦ ?_
        cases s with
        | var x =>
          refine SN.intro fun t ht ↦ ?_
          rcases ht with ⟨_, _, _, _, _, _, hEq, _, _⟩
          cases hEq
        | func f ss =>
          have hacc : ∀ p : Σ n, L.Functions n, SN precGt p →
              ∀ (s : L.Term α), (∃ (ss : Fin p.1 → L.Term α), s = .func p.2 ss) →
              SN (precSqgt precGt) s := by
            intro p hp
            induction hp with
            | intro p _ ihp =>
              rintro s ⟨ss, rfl⟩
              refine SN.intro fun t ht ↦ ?_
              rcases ht with ⟨m, n, f', ss', g, ts, h1, rfl, hfg⟩
              cases h1
              exact ihp ⟨n, g⟩ hfg (.func g ts) ⟨ts, rfl⟩
          exact hacc ⟨_, f⟩ (hwf.apply ⟨_, f⟩) (.func f ss) ⟨ss, rfl⟩
      harmonious := fun f ts i u _ ↦
        Or.inr ⟨_, _, f, ts, f, Function.update ts i u, rfl, rfl, hop.ge_refl _⟩ }

end CanonicalTriples

end Papers.arxiv_2605_29393

end
