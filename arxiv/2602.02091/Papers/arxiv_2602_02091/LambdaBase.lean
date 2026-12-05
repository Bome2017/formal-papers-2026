module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrej Dudenhefner, "Mechanized
   Undecidability of Higher-order beta-Matching (Extended Version)", arXiv:2602.02091,
   https://arxiv.org/abs/2602.02091. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Relation.Confluence
public import Cslib.Languages.LambdaCalculus.LocallyNameless.Stlc.Basic
public import Cslib.Languages.LambdaCalculus.LocallyNameless.Stlc.Safety
public import Cslib.Languages.LambdaCalculus.LocallyNameless.Stlc.StrongNorm
public import Cslib.Languages.LambdaCalculus.LocallyNameless.Untyped.FullBetaConfluence
import Cslib.Foundations.Relation.Termination

/-!
# Simply Typed $\lambda$-Calculus Infrastructure and Higher-Order $\beta$-Matching

This module wraps the canonical locally nameless untyped and simply typed $\lambda$-calculus from
`Cslib.Languages.LambdaCalculus.LocallyNameless` (`Term`, `FullBeta`, `Ty`, `Typing`, confluence,
type preservation, and strong normalization), proves normal-form decomposition, neutral
multi-application inversion, and substitution congruence lemmas, and formalizes Problem `prb:hom`
(Higher-order $\beta$-Matching) together with Examples `xmp:derive` and `xmp:hom` from
`arXiv:2602.02091`.

## Main definitions

* `Papers.arxiv_2602_02091.STy`, `iota`, `arrN`: simple types with single ground atom $\iota$.
* `Papers.arxiv_2602_02091.LTerm`, `absN`, `termI`: locally nameless $\lambda$-terms over `ℕ`.
* `Papers.arxiv_2602_02091.BetaStep`, `BetaSteps`, `BetaEq`, `IsNormal`: full $\beta$-reduction,
  multi-step reduction, $\beta$-equivalence, and normal forms.
* `Papers.arxiv_2602_02091.HasType`: simple typing judgment $\Gamma \vdash M : \tau$.
* `Papers.arxiv_2602_02091.RawHOMInstance`, `HOMInstance`, `HOMbeta`: higher-order
  $\beta$-matching (Problem `prb:hom`).

## Main results

* `Papers.arxiv_2602_02091.HasType.exists_normal`: every well-typed term $\beta$-reduces to a
  well-typed normal form.
* `Papers.arxiv_2602_02091.IsNormal.cases`: structural decomposition of locally closed normal
  forms into abstractions and neutral multi-applications.
* `Papers.arxiv_2602_02091.betaSteps_neutral_multiApp_inv`: inversion of multi-step reduction on
  neutral multi-applications.
* `Papers.arxiv_2602_02091.exampleDerive_typing`, `exampleHOM_solvable`: Examples `xmp:derive`
  and `xmp:hom`.
-/

public section

namespace Papers.arxiv_2602_02091

open Cslib Cslib.LambdaCalculus.LocallyNameless
open Cslib.LambdaCalculus.LocallyNameless.Untyped
open Cslib.LambdaCalculus.LocallyNameless.Untyped.Term
open Cslib.LambdaCalculus.LocallyNameless.Stlc
open scoped Cslib.LambdaCalculus.LocallyNameless.Untyped.Term
open scoped Cslib.LambdaCalculus.LocallyNameless.Stlc
open scoped Cslib.LambdaCalculus.LocallyNameless.Context

/-! ### Core abbreviations on Cslib carriers -/

/-- Simple types over a single ground atom `ι = .base ()` (Section 2, `arXiv:2602.02091`). -/
public abbrev STy := Ty Unit

/-- The unique ground atom `ι`. -/
@[expose] def iota : STy := Ty.base ()

@[simp] theorem iota_ne_arrow (σ τ : STy) : iota ≠ (σ ⤳ τ) := by
  intro h; cases h

@[simp] theorem arrow_ne_iota (σ τ : STy) : (σ ⤳ τ) ≠ iota := by
  intro h; cases h

theorem base_unit_eq_iota : Ty.base () = iota := rfl

/-- Decidable equality on simple types `STy`. -/
@[expose] def decEqSTy : (a b : STy) → Decidable (a = b)
  | .base (), .base () => isTrue rfl
  | .base (), .arrow _ _ => isFalse (by intro h; cases h)
  | .arrow _ _, .base () => isFalse (by intro h; cases h)
  | .arrow a₁ a₂, .arrow b₁ b₂ =>
      match decEqSTy a₁ b₁, decEqSTy a₂ b₂ with
      | isTrue h₁, isTrue h₂ => isTrue (by subst h₁; subst h₂; rfl)
      | isFalse h₁, _ => isFalse (fun h ↦ h₁ (by cases h; rfl))
      | _, isFalse h₂ => isFalse (fun h ↦ h₂ (by cases h; rfl))

/-- Locally nameless untyped `λ`-terms with free variables in `ℕ` (Definition `def:terms`). -/
public abbrev LTerm := Term ℕ

/-- Simple typing environments `Γ` (Section 2). -/
public abbrev Ctx := Context ℕ STy

/-- Single-step full `β`-reduction `→_β`. -/
public abbrev BetaStep : LTerm → LTerm → Prop := Term.FullBeta

/-- Multi-step full `β`-reduction `↠_β`. -/
public abbrev BetaSteps : LTerm → LTerm → Prop := Relation.ReflTransGen BetaStep

/-- `β`-equivalence `=_β` (reflexive, symmetric, transitive closure of `→_β`). -/
public abbrev BetaEq : LTerm → LTerm → Prop := Relation.EqvGen BetaStep

/-- A term is in `β`-normal form if no `β`-reduction step applies to it. -/
public abbrev IsNormal (M : LTerm) : Prop := Relation.Normal BetaStep M

/-- Simple typing judgment `Γ ⊢ M : τ` (Definition `def:stlc`). -/
public abbrev HasType (Γ : Ctx) (M : LTerm) (τ : STy) : Prop := Typing Γ M τ

/-! ### Iterated arrows, abstractions, identity term, and term size -/

/-- Right-associated `n`-fold function type `α → ⋯ → α → β`. -/
@[expose] def arrN : ℕ → STy → STy → STy
  | 0, _, β => β
  | n + 1, α, β => α ⤳ arrN n α β

@[simp] theorem arrN_zero (α β : STy) : arrN 0 α β = β := rfl
@[simp] theorem arrN_succ (n : ℕ) (α β : STy) : arrN (n + 1) α β = (α ⤳ arrN n α β) := rfl

/-- Right-associated arrow type over a list of argument types `σs` to return type `τ`. -/
@[expose] def arrList : List STy → STy → STy
  | [], τ => τ
  | σ :: σs, τ => σ ⤳ arrList σs τ

@[simp] theorem arrList_nil (τ : STy) : arrList [] τ = τ := rfl
@[simp] theorem arrList_cons (σ : STy) (σs : List STy) (τ : STy) :
    arrList (σ :: σs) τ = (σ ⤳ arrList σs τ) := rfl

theorem arrList_append (σs τs : List STy) (ρ : STy) :
    arrList (σs ++ τs) ρ = arrList σs (arrList τs ρ) := by
  induction σs with
  | nil => rfl
  | cons σ σs ih => simp [ih]

/-- `n` nested `λ`-abstractions. -/
@[expose] def absN : ℕ → LTerm → LTerm
  | 0, t => t
  | n + 1, t => (absN n t).abs

@[simp] theorem absN_zero (t : LTerm) : absN 0 t = t := rfl
@[simp] theorem absN_succ (n : ℕ) (t : LTerm) : absN (n + 1) t = (absN n t).abs := rfl

/-- The identity combinator `I := λ x. x`. -/
@[expose] def termI : LTerm := Term.abs (Term.bvar 0)

theorem termI_eq_abs_bvar : termI = Term.abs (Term.bvar 0) := rfl

@[simp] theorem subst_termI (x : ℕ) (u : LTerm) : termI[x := u] = termI := by
  simp [termI, subst_abs, subst_bvar]

@[simp] theorem openRec_termI (k : ℕ) (u : LTerm) : termI⟦k ↝ u⟧ = termI := by
  simp [termI, openRec_abs, openRec_bvar]

@[simp] theorem closeRec_termI (k x : ℕ) : termI⟦k ↜ x⟧ = termI := by
  simp [termI, closeRec_abs, closeRec_bvar]

/-- Structural size of a `λ`-term (invariant under free-variable opening). -/
@[expose] def termSize : LTerm → ℕ
  | .bvar _ => 1
  | .fvar _ => 1
  | .abs t => termSize t + 1
  | .app l r => termSize l + termSize r + 1

@[simp] theorem termSize_bvar (n : ℕ) : termSize (.bvar n) = 1 := rfl
@[simp] theorem termSize_fvar (x : ℕ) : termSize (fvar x) = 1 := rfl
@[simp] theorem termSize_abs (t : LTerm) : termSize t.abs = termSize t + 1 := rfl
@[simp] theorem termSize_app (l r : LTerm) : termSize (.app l r) = termSize l + termSize r + 1 :=
  rfl

/-- Opening with a free variable preserves `termSize`. -/
theorem termSize_openRec_fvar (M : LTerm) (k x : ℕ) :
    termSize (M⟦k ↝ fvar x⟧) = termSize M := by
  induction M generalizing k with
  | bvar i =>
    simp only [openRec_bvar]
    split_ifs <;> rfl
  | fvar _ => rfl
  | abs t ih => simp only [openRec_abs, termSize, ih]
  | app l r ihl ihr => simp only [openRec_app, termSize, ihl, ihr]

/-- Opening index `0` with a free variable preserves `termSize`. -/
theorem termSize_open_fvar (M : LTerm) (x : ℕ) : termSize (M ^ fvar x) = termSize M :=
  termSize_openRec_fvar M 0 x

/-- `absN` commutes with `openRec`. -/
theorem openRec_absN (n k : ℕ) (sub t : LTerm) :
    (absN n t)⟦k ↝ sub⟧ = absN n (t⟦k + n ↝ sub⟧) := by
  induction n generalizing k with
  | zero => simp [absN]
  | succ n ih =>
    simp only [absN, openRec_abs, ih]
    have hidx : k + 1 + n = k + (n + 1) := by omega
    rw [hidx]

/-- `absN` commutes with `subst`. -/
theorem subst_absN (n : ℕ) (t sub : LTerm) (x : ℕ) :
    (absN n t)[x := sub] = absN n (t[x := sub]) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [absN, subst_abs, ih]

/-- `absN` commutes with `multiSubst`. -/
theorem multiSubst_absN (n : ℕ) (E : Term.Env ℕ) (t : LTerm) :
    multiSubst E (absN n t) = absN n (multiSubst E t) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [absN, multiSubst_abs, ih]

/-- Free variables of `absN n t` equal `t.fv`. -/
theorem fv_absN (n : ℕ) (t : LTerm) : (absN n t).fv = t.fv := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [absN, Term.fv, ih]

/-- `absN` commutes with `closeRec`. -/
theorem closeRec_absN (n k x : ℕ) (t : LTerm) :
    (absN n t)⟦k ↜ x⟧ = absN n (t⟦k + n ↜ x⟧) := by
  induction n generalizing k with
  | zero => simp [absN]
  | succ n ih =>
    simp only [absN, closeRec_abs, ih]
    have hidx : k + 1 + n = k + (n + 1) := by omega
    rw [hidx]

/-- `arrN` size strictly increases with `n`. -/
theorem arrN_ne_of_ne {n m : ℕ} {α : STy} (h : n ≠ m) :
    arrN n α iota ≠ arrN m α iota := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => exact absurd rfl h
    | succ m' => simp [arrN, iota]
  | succ n ih =>
    cases m with
    | zero => simp [arrN, iota]
    | succ m' =>
      intro heq
      simp only [arrN, Ty.arrow.injEq] at heq
      exact ih (by omega) heq.2

/-! ### Basic properties of `termI` -/

/-- `termI` has no free variables. -/
theorem termI_fv : termI.fv = ∅ := rfl

/-- `termI` is locally closed. -/
theorem termI_lc : termI.LC :=
  LC.abs ∅ _ fun x _ ↦ LC.fvar x

/-- `termI` is in normal form. -/
theorem termI_normal : IsNormal termI := by
  rintro ⟨N, hstep⟩
  cases hstep with
  | base h => cases h
  | abs xs h =>
    obtain ⟨x, hx⟩ := HasFresh.fresh_exists xs
    have hx' := h x hx
    simp only [open', openRec_bvar, ↓reduceIte] at hx'
    cases hx' with
    | base hb => cases hb

/-- `termI` has type `σ ⤳ σ` in any well-formed context. -/
theorem termI_typing {Γ : Ctx} (hΓ : Γ✓) (σ : STy) : HasType Γ termI (σ ⤳ σ) := by
  refine Typing.abs Γ.dom fun x hx ↦ ?_
  simp only [open', openRec_bvar, ↓reduceIte]
  exact Typing.var (List.nodupKeys_cons.mpr ⟨by simpa [Context.dom] using hx, hΓ⟩)
    List.mem_cons_self

/-- `termI` applied to a locally closed term steps to that term. -/
theorem termI_app_step {M : LTerm} (hM : M.LC) : BetaStep (.app termI M) M := by
  have h := Xi.base (Beta.beta termI_lc hM)
  simpa [termI, open', openRec_bvar] using h

/-! ### Congruence and confluence lemmas for `BetaSteps` and `BetaEq` -/

/-- `BetaSteps` implies `BetaEq`. -/
theorem betaSteps_to_betaEq {M N : LTerm} (h : BetaSteps M N) : BetaEq M N :=
  Relation.ReflTransGen.to_eqvGen h

/-- If `M =_β N` and `N` is normal, then `M ↠_β N`. -/
theorem betaEq_normal_to_steps {M N : LTerm} (hN : IsNormal N) (heq : BetaEq M N) :
    BetaSteps M N :=
  Relation.ChurchRosser.normal_eqvGen_reflTransGen
    (Relation.Confluent.to_churchRosser (confluent_fullBeta (Var := ℕ))) hN heq

/-- Two `β`-equivalent normal forms are syntactically equal. -/
theorem betaEq_normal_eq {M N : LTerm} (hM : IsNormal M) (hN : IsNormal N) (heq : BetaEq M N) :
    M = N :=
  Relation.ChurchRosser.normal_eq
    (Relation.Confluent.to_churchRosser (confluent_fullBeta (Var := ℕ))) hM hN heq

/-- `BetaEq` is preserved by left application with a locally closed right argument. -/
theorem betaEq_app_l {M M' N : LTerm} (h : BetaEq M M') (hN : N.LC) :
    BetaEq (.app M N) (.app M' N) := by
  induction h with
  | rel _ _ hr => exact Relation.EqvGen.rel _ _ (Xi.appR hN hr)
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

/-- `BetaEq` is preserved by right application with a locally closed left argument. -/
theorem betaEq_app_r {M N N' : LTerm} (hM : M.LC) (h : BetaEq N N') :
    BetaEq (.app M N) (.app M N') := by
  induction h with
  | rel _ _ hr => exact Relation.EqvGen.rel _ _ (Xi.appL hM hr)
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

/-- `BetaEq` is congruent under application of locally closed terms. -/
theorem betaEq_app {M M' N N' : LTerm} (hM : M.LC) (hN' : N'.LC)
    (heqM : BetaEq M M') (heqN : BetaEq N N') :
    BetaEq (.app M N) (.app M' N') :=
  Relation.EqvGen.trans _ _ _ (betaEq_app_r hM heqN) (betaEq_app_l heqM hN')

/-- `BetaEq` is congruent under abstraction via cofinite opening. -/
theorem betaEq_abs {M N : LTerm} (L : Finset ℕ)
    (h : ∀ x ∉ L, BetaEq (M ^ fvar x) (N ^ fvar x)) :
    BetaEq M.abs N.abs := by
  obtain ⟨x, hx⟩ := HasFresh.fresh_exists (L ∪ M.fv ∪ N.fv)
  have hxL : x ∉ L := fun hc ↦ hx (Finset.mem_union_left _ (Finset.mem_union_left _ hc))
  have hxM : x ∉ M.fv := fun hc ↦ hx (Finset.mem_union_left _ (Finset.mem_union_right _ hc))
  have hxN : x ∉ N.fv := fun hc ↦ hx (Finset.mem_union_right _ hc)
  have hclose : ∀ {A B : LTerm}, BetaEq A B → BetaEq (A ^* x).abs (B ^* x).abs := by
    intro A B hab
    induction hab with
    | rel _ _ hr => exact Relation.EqvGen.rel _ _ (FullBeta.step_abs_close hr)
    | refl => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  have hres := hclose (h x hxL)
  rwa [← open_close_var x M hxM, ← open_close_var x N hxN] at hres

/-- `BetaSteps` is preserved by substituting a locally closed term on the left. -/
theorem betaSteps_subst_l {s s' t : LTerm} (x : ℕ) (h : BetaSteps s s') (ht : t.LC) :
    BetaSteps (s[x := t]) (s'[x := t]) := by
  induction h with
  | refl => exact .refl
  | tail _ step ih => exact ih.tail (FullBeta.redex_subst_cong_lc _ _ t x step ht)

/-- `BetaEq` is preserved by substituting a locally closed term on the left. -/
theorem betaEq_subst_l {s s' t : LTerm} (x : ℕ) (h : BetaEq s s') (ht : t.LC) :
    BetaEq (s[x := t]) (s'[x := t]) := by
  induction h with
  | rel _ _ hr => exact Relation.EqvGen.rel _ _ (FullBeta.redex_subst_cong_lc _ _ t x hr ht)
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

/-- `BetaEq` is preserved by substituting `β`-equivalent terms into a locally closed term. -/
theorem betaEq_subst_r {s t t' : LTerm} (x : ℕ) (hs : s.LC) (h : BetaEq t t') :
    BetaEq (s[x := t]) (s[x := t']) := by
  induction h with
  | rel _ _ hr => exact betaSteps_to_betaEq (FullBeta.step_subst_cong_r s _ _ hr hs)
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

/-- `BetaSteps` is preserved by `multiSubst` with a locally closed environment. -/
theorem betaSteps_multiSubst_l {E : Term.Env ℕ} (hE : envLC E) {s s' : LTerm}
    (h : BetaSteps s s') : BetaSteps (multiSubst E s) (multiSubst E s') := by
  induction E with
  | nil => exact h
  | cons p E ih =>
    rcases p with ⟨x, sub⟩
    exact betaSteps_subst_l x (ih fun hm ↦ hE (List.mem_cons_of_mem _ hm))
      (hE List.mem_cons_self)

/-- `BetaEq` is preserved by `multiSubst` with a locally closed environment. -/
theorem betaEq_multiSubst_l {E : Term.Env ℕ} (hE : envLC E) {s s' : LTerm}
    (h : BetaEq s s') : BetaEq (multiSubst E s) (multiSubst E s') := by
  induction E with
  | nil => exact h
  | cons p E ih =>
    rcases p with ⟨x, sub⟩
    exact betaEq_subst_l x (ih fun hm ↦ hE (List.mem_cons_of_mem _ hm))
      (hE List.mem_cons_self)

/-- `BetaSteps` preserves local closure of `multiSubst`. -/
theorem multiSubst_lc {E : Term.Env ℕ} (hE : envLC E) {M : LTerm} (hM : M.LC) :
    (multiSubst E M).LC := by
  induction E with
  | nil => exact hM
  | cons p E ih =>
    rcases p with ⟨x, sub⟩
    exact subst_lc (ih fun hm ↦ hE (List.mem_cons_of_mem _ hm)) (hE List.mem_cons_self)

/-- `multiSubst` distributes over `multiApp`. -/
theorem multiSubst_multiApp (E : Term.Env ℕ) (M : LTerm) (args : List LTerm) :
    multiSubst E (M.multiApp args) = (multiSubst E M).multiApp (args.map (multiSubst E)) := by
  induction args generalizing M with
  | nil => rfl
  | cons a args ih =>
    simp only [multiApp, List.map_cons, ih, multiSubst_app]

/-- `multiSubst` of an environment over a term with no free variables in `E` leaves it unchanged. -/
theorem multiSubst_fresh {E : Term.Env ℕ} {M : LTerm} (h : ∀ x ∈ M.fv, x ∉ E.dom) :
    multiSubst E M = M := by
  induction E with
  | nil => rfl
  | cons p E ih =>
    rcases p with ⟨y, sub⟩
    have h1 : multiSubst E M = M := by
      refine ih fun x hx hmem ↦ h x hx ?_
      simp only [Context.dom, List.keys_cons, List.mem_toFinset, List.mem_cons] at hmem ⊢
      exact Or.inr hmem
    rw [multiSubst, h1]
    exact subst_fresh y M sub fun hy ↦ h y hy (by simp [Context.dom])

/-- `multiSubst` on a closed term (`M.fv = ∅`) leaves it unchanged. -/
theorem multiSubst_closed (E : Term.Env ℕ) {M : LTerm} (hM : M.fv = ∅) :
    multiSubst E M = M :=
  multiSubst_fresh fun x hx ↦ by simp [hM] at hx

/-- `multiSubst` distributes over `open'` when all environment entries are locally closed. -/
theorem multiSubst_open_closed {E : Term.Env ℕ} (hE : envLC E) (M N : LTerm) :
    multiSubst E (M ^ N) = (multiSubst E M) ^ (multiSubst E N) := by
  induction E with
  | nil => rfl
  | cons p E ih =>
    rcases p with ⟨x, sub⟩
    have hsub : sub.LC := hE List.mem_cons_self
    have ih' := ih fun hm ↦ hE (List.mem_cons_of_mem _ hm)
    simp only [multiSubst, ih', subst_open x sub _ _ hsub]

/-- `multiSubst` of a concatenated environment equals composed `multiSubst`. -/
theorem multiSubst_append (E₁ E₂ : Term.Env ℕ) (M : LTerm) :
    multiSubst (E₁ ++ E₂) M = multiSubst E₁ (multiSubst E₂ M) := by
  induction E₁ with
  | nil => rfl
  | cons p E₁ ih =>
    rcases p with ⟨x, sub⟩
    simp only [List.cons_append, multiSubst, ih]

/-- Looking up a key in `multiSubst` when all entries are closed (`fv = ∅`). -/
theorem multiSubst_fvar_of_closed {E : Term.Env ℕ} (hclosed : ∀ p ∈ E, p.2.fv = ∅)
    (hnd : E✓) {x : ℕ} {val : LTerm} (hmem : ⟨x, val⟩ ∈ E) :
    multiSubst E (fvar x) = val := by
  induction E with
  | nil => cases hmem
  | cons p E ih =>
    rcases p with ⟨y, sub⟩
    have ⟨hy_not_dom, hndE⟩ := List.nodupKeys_cons.mp hnd
    rw [List.mem_cons] at hmem
    rcases hmem with hEq | hmemE
    · obtain ⟨hxy, hval⟩ := Sigma.mk.inj_iff.mp hEq
      have hval' : val = sub := eq_of_heq hval
      subst hxy; subst hval'
      have hfresh : multiSubst E (fvar x) = fvar x :=
        multiSubst_fvar_fresh E x (by simpa [Context.dom] using hy_not_dom)
      rw [multiSubst, hfresh, subst_fvar]
      simp
    · have hih := ih (fun q hq ↦ hclosed q (List.mem_cons_of_mem _ hq)) hndE hmemE
      rw [multiSubst, hih]
      have hval_cl : val.fv = ∅ := hclosed ⟨x, val⟩ (List.mem_cons_of_mem _ hmemE)
      exact subst_fresh y val sub (by simp [hval_cl])

/-! ### Typing inversion, renaming, substitution, and strong normalization -/

/-- Every typing derivation has a well-formed context. -/
theorem HasType.wf {Γ : Ctx} {M : LTerm} {τ : STy} (h : HasType Γ M τ) : Γ✓ := by
  induction h with
  | var hΓ _ => exact hΓ
  | abs L _ ih =>
    obtain ⟨x, hx⟩ := HasFresh.fresh_exists L
    exact (List.nodupKeys_cons.mp (ih x hx)).2
  | app _ _ ih _ => exact ih

/-- All free variables of a typed term lie in the domain of its context. -/
theorem HasType.fv_subset {Γ : Ctx} {M : LTerm} {τ : STy} (h : HasType Γ M τ) :
    M.fv ⊆ Γ.dom := by
  induction h with
  | var _ hmem =>
    intro y hy
    simp only [Term.fv, Finset.mem_singleton] at hy
    subst hy
    simp only [Context.dom, List.mem_toFinset]
    exact List.mem_keys_of_mem hmem
  | @abs Γ σ M₀ τ L _ ih =>
    intro y hy
    obtain ⟨x, hx⟩ := HasFresh.fresh_exists (L ∪ {y})
    have hxL : x ∉ L := fun hc ↦ hx (Finset.mem_union_left _ hc)
    have hxy : x ≠ y := fun hc ↦ hx (Finset.mem_union_right _ (Finset.mem_singleton.mpr hc))
    have hy_open : y ∈ (M₀ ^ fvar x).fv := by
      rcases open_preserve_not_fvar 0 M₀ (fvar x) with heq | heq
      · rw [open', heq]; exact Finset.mem_union_left _ hy
      · rw [open', heq]; exact hy
    have hmem := ih x hxL hy_open
    simp only [Context.dom, List.keys_cons, List.mem_toFinset, List.mem_cons] at hmem
    rcases hmem with rfl | hrest
    · exact absurd rfl hxy
    · simpa [Context.dom] using hrest
  | app _ _ ihl ihr =>
    simp only [Term.fv]
    exact Finset.union_subset ihl ihr

/-- Variable inversion for typing. -/
theorem HasType.var_inv {Γ : Ctx} {x : ℕ} {τ : STy} (h : HasType Γ (fvar x) τ) :
    ⟨x, τ⟩ ∈ Γ := by
  cases h with
  | var _ hmem => exact hmem

/-- Bound variables are never typed. -/
theorem HasType.bvar_false {Γ : Ctx} {i : ℕ} {τ : STy} (h : HasType Γ (bvar i) τ) : False := by
  cases h

/-- Application inversion for typing. -/
theorem HasType.app_inv {Γ : Ctx} {M N : LTerm} {τ : STy} (h : HasType Γ (.app M N) τ) :
    ∃ σ : STy, HasType Γ M (σ ⤳ τ) ∧ HasType Γ N σ := by
  cases h with
  | app hM hN => exact ⟨_, hM, hN⟩

/-- Abstraction inversion for typing: `abs M` must have an arrow type. -/
theorem HasType.abs_arrow_inv {Γ : Ctx} {M : LTerm} {τ : STy} (h : HasType Γ M.abs τ) :
    ∃ σ₁ σ₂ : STy, τ = σ₁ ⤳ σ₂ ∧
      ∃ L : Finset ℕ, ∀ x ∉ L, HasType (⟨x, σ₁⟩ :: Γ) (M ^ fvar x) σ₂ := by
  cases h with
  | abs L hbody => exact ⟨_, _, rfl, L, hbody⟩

/-- Renaming lemma: typing `M ^ fvar x` for a fresh `x` implies typing for every fresh `y`. -/
theorem HasType.rename_open {Γ : Ctx} {M : LTerm} {σ τ : STy} {x y : ℕ}
    (hx : x ∉ Γ.dom ∪ M.fv) (hy : y ∉ Γ.dom)
    (h : HasType (⟨x, σ⟩ :: Γ) (M ^ fvar x) τ) :
    HasType (⟨y, σ⟩ :: Γ) (M ^ fvar y) τ := by
  by_cases hxy : x = y
  · subst hxy; exact h
  · have hΓ : Γ✓ := (List.nodupKeys_cons.mp h.wf).2
    have hΓy : (⟨y, σ⟩ :: Γ)✓ := List.nodupKeys_cons.mpr ⟨by simpa [Context.dom] using hy, hΓ⟩
    have hxΓ : x ∉ Γ.dom := fun hc ↦ hx (Finset.mem_union_left _ hc)
    have hxM : x ∉ M.fv := fun hc ↦ hx (Finset.mem_union_right _ hc)
    have hweak : HasType ([⟨x, σ⟩] ++ ⟨y, σ⟩ :: Γ) (M ^ fvar x) τ := by
      have h1 : HasType (⟨x, σ⟩ :: Γ ++ [⟨y, σ⟩]) (M ^ fvar x) τ :=
        Typing.weaken h (by
          rw [List.cons_append]
          refine List.nodupKeys_cons.mpr ⟨?_, ?_⟩
          · simp only [List.keys_append, List.keys_cons, List.keys_nil, List.mem_append,
              List.mem_cons, List.not_mem_nil, or_false, not_or]
            exact ⟨by simpa [Context.dom] using hxΓ, hxy⟩
          · exact (List.perm_nodupKeys (List.perm_append_singleton (⟨y, σ⟩ : (_ : ℕ) × STy) Γ)).mpr
              hΓy)
      have hperm2 : ((⟨x, σ⟩ :: Γ ++ [⟨y, σ⟩]) : Ctx).Perm ([⟨x, σ⟩] ++ ⟨y, σ⟩ :: Γ) := by
        simp
      exact h1.perm hperm2
    have hsub := Typing.subst_aux (Δ := []) (Γ := ⟨y, σ⟩ :: Γ)
      (by exact hweak) (Typing.var hΓy List.mem_cons_self)
    rw [subst_intro x (fvar y) M hxM]
    exact hsub

/-- Existential-to-cofinite abstraction typing rule. -/
theorem HasType.abs_of_fresh {Γ : Ctx} {M : LTerm} {σ τ : STy} {x : ℕ}
    (hx : x ∉ Γ.dom ∪ M.fv) (h : HasType (⟨x, σ⟩ :: Γ) (M ^ fvar x) τ) :
    HasType Γ M.abs (σ ⤳ τ) :=
  Typing.abs Γ.dom fun _ hy ↦ HasType.rename_open hx hy h

/-- Opening an abstraction with ANY variable `y ∉ Γ.dom` preserves typing. -/
theorem HasType.abs_open_fresh {Γ : Ctx} {M : LTerm} {σ τ : STy}
    (h : HasType Γ M.abs (σ ⤳ τ)) {y : ℕ} (hy : y ∉ Γ.dom) :
    HasType (⟨y, σ⟩ :: Γ) (M ^ fvar y) τ := by
  cases h with
  | abs L hbody =>
    obtain ⟨x, hx⟩ := HasFresh.fresh_exists (L ∪ Γ.dom ∪ M.fv)
    have hxL : x ∉ L := fun hc ↦ hx (Finset.mem_union_left _ (Finset.mem_union_left _ hc))
    have hxΓM : x ∉ Γ.dom ∪ M.fv := fun hc ↦ by
      rw [Finset.mem_union] at hc
      rcases hc with h1 | h2
      · exact hx (Finset.mem_union_left _ (Finset.mem_union_right _ h1))
      · exact hx (Finset.mem_union_right _ h2)
    exact HasType.rename_open hxΓM hy (hbody x hxL)

/-- Multi-step `β`-reduction preserves typing. -/
theorem HasType.preservation_steps {Γ : Ctx} {M N : LTerm} {τ : STy}
    (hred : BetaSteps M N) (h : HasType Γ M τ) : HasType Γ N τ := by
  induction hred with
  | refl => exact h
  | tail _ step ih => exact Stlc.FullBeta.preservation step ih

/-- Strong normalization yields a well-typed normal form for every well-typed term. -/
theorem HasType.exists_normal {Γ : Ctx} {M : LTerm} {τ : STy} (h : HasType Γ M τ) :
    ∃ N : LTerm, BetaSteps M N ∧ IsNormal N ∧ HasType Γ N τ := by
  have hsn : Relation.SN BetaStep M := Stlc.strong_norm h
  have haux : ∀ t : LTerm, Relation.SN BetaStep t → ∃ n : LTerm, BetaSteps t n ∧ IsNormal n := by
    intro t ht
    induction ht with
    | intro t _ ih =>
      by_cases hred : ∃ t', BetaStep t t'
      · obtain ⟨t', ht'⟩ := hred
        obtain ⟨n, hsteps, hnorm⟩ := ih t' ht'
        exact ⟨n, Relation.ReflTransGen.head ht' hsteps, hnorm⟩
      · exact ⟨t, .refl, hred⟩
  obtain ⟨N, hsteps, hnorm⟩ := haux M hsn
  exact ⟨N, hsteps, hnorm, h.preservation_steps hsteps⟩

/-- Typing inversion for a multi-application. -/
theorem HasType.multiApp_inv {Γ : Ctx} {M : LTerm} {args : List LTerm} {τ : STy}
    (h : HasType Γ (M.multiApp args) τ) :
    ∃ σs : List STy, ∃ hlen : σs.length = args.length,
      HasType Γ M (arrList σs τ) ∧
      ∀ (i : ℕ) (hi : i < args.length), HasType Γ args[i] (σs[i]'(hlen.symm ▸ hi)) := by
  induction args using List.reverseRecOn generalizing τ with
  | nil => exact ⟨[], rfl, h, fun _ hi ↦ by simp at hi⟩
  | append_singleton args a ih =>
    rw [multiApp_tail] at h
    obtain ⟨σ, hM, ha⟩ := h.app_inv
    obtain ⟨σs, hlen, hhead, hargs⟩ := ih hM
    refine ⟨σs ++ [σ], by simp [hlen], ?_, ?_⟩
    · have harr : ∀ (l : List STy) (α β : STy), arrList (l ++ [α]) β = arrList l (α ⤳ β) := by
        intro l α β
        induction l with
        | nil => rfl
        | cons x xs ihl => simp [arrList, ihl]
      rw [harr]
      exact hhead
    · intro i hi
      by_cases hlt : i < args.length
      · have h1 := hargs i hlt
        have hlt' : i < σs.length := hlen.symm ▸ hlt
        rw [List.getElem_append_left hlt, List.getElem_append_left hlt']
        exact h1
      · have heq : i = args.length := by simp at hi; omega
        subst heq
        have h1 : (args ++ [a])[args.length]'(by simp) = a := by simp
        have h2 : (σs ++ [σ])[args.length]'(by simp [hlen]) = σ := by simp [hlen]
        rw [h1, h2]
        exact ha

/-- Typing introduction for a multi-application. -/
theorem HasType.multiApp {Γ : Ctx} {M : LTerm} {args : List LTerm} {σs : List STy} {τ : STy}
    (hlen : σs.length = args.length) (hM : HasType Γ M (arrList σs τ))
    (hargs : ∀ (i : ℕ) (hi : i < args.length), HasType Γ args[i] (σs[i]'(hlen.symm ▸ hi))) :
    HasType Γ (M.multiApp args) τ := by
  induction args generalizing M σs with
  | nil =>
    cases σs with
    | nil => exact hM
    | cons _ _ => simp at hlen
  | cons a args ih =>
    cases σs with
    | nil => simp at hlen
    | cons σ σs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      refine ih hlen (Typing.app hM (hargs 0 (by simp))) fun i hi ↦ ?_
      have hstep := hargs (i + 1) (Nat.succ_lt_succ hi)
      exact hstep

/-- Typing preservation under `multiSubst` when every environment entry has the matching type. -/
theorem HasType.multiSubst_closed {Γ Δ : Ctx} {E : Term.Env ℕ} {M : LTerm} {τ : STy}
    (hM : HasType (Γ ++ Δ) M τ)
    (hE_keys : E.keys = Γ.keys)
    (hE_ty : ∀ x σ t, ⟨x, σ⟩ ∈ Γ → ⟨x, t⟩ ∈ E → HasType Δ t σ) :
    HasType Δ (multiSubst E M) τ := by
  induction Γ generalizing E Δ with
  | nil =>
    cases E with
    | nil => exact hM
    | cons _ _ => simp at hE_keys
  | cons p Γ ih =>
    cases E with
    | nil => simp at hE_keys
    | cons q E =>
      rcases p with ⟨x, σ⟩
      rcases q with ⟨y, t⟩
      simp only [List.keys_cons, List.cons.injEq] at hE_keys
      obtain ⟨hyx, hkeys'⟩ := hE_keys
      subst hyx
      have hM' : HasType (Γ ++ (⟨y, σ⟩ :: Δ)) M τ := by
        have hperm : (⟨y, σ⟩ :: Γ ++ Δ).Perm (Γ ++ (⟨y, σ⟩ :: Δ)) :=
          List.perm_middle.symm
        exact hM.perm hperm
      have ht : HasType Δ t σ := hE_ty y σ t List.mem_cons_self List.mem_cons_self
      have hΓΔ : (⟨y, σ⟩ :: Δ)✓ := by
        have hwf : (Γ ++ (⟨y, σ⟩ :: Δ)).NodupKeys := hM'.wf
        exact List.NodupKeys.sublist (List.sublist_append_right Γ _) hwf
      have hih := ih (Δ := ⟨y, σ⟩ :: Δ) hM' hkeys' fun z σ' t' hz ht'mem ↦ by
        have htz := hE_ty z σ' t' (List.mem_cons_of_mem _ hz) (List.mem_cons_of_mem _ ht'mem)
        have hperm : (Δ ++ [(⟨y, σ⟩ : (_ : ℕ) × STy)]).Perm (⟨y, σ⟩ :: Δ) :=
          List.perm_append_singleton (⟨y, σ⟩ : (_ : ℕ) × STy) Δ
        exact (Typing.weaken htz ((List.perm_nodupKeys hperm).mpr hΓΔ)).perm hperm
      exact Typing.typing_subst_head hih ht

/-! ### Normal-form decomposition and inversion lemmas -/

/-- Opening an abstraction normal form with a fresh variable yields a normal form. -/
theorem IsNormal.open_abs {M : LTerm} (h : IsNormal M.abs) {x : ℕ} (hx : x ∉ M.fv) :
    IsNormal (M ^ fvar x) := by
  rintro ⟨N, hstep⟩
  have habs := FullBeta.step_abs_close (x := x) hstep
  have heq : (M ^ fvar x)⟦0 ↜ x⟧ = M := (open_close_var x M hx).symm
  rw [heq] at habs
  exact h ⟨_, habs⟩

/-- Every locally closed normal form is either an abstraction of normal-form body or a neutral
multi-application `(fvar x).multiApp args` with all arguments normal. -/
theorem IsNormal.cases {M : LTerm} (hLC : M.LC) (hNorm : IsNormal M) :
    (∃ M₀ : LTerm, M = M₀.abs ∧ ∀ x ∉ M₀.fv, IsNormal (M₀ ^ fvar x)) ∨
    (∃ x : ℕ, ∃ args : List LTerm, M = (fvar x).multiApp args ∧
      ∀ A ∈ args, IsNormal A) := by
  induction hLC with
  | fvar x =>
    exact Or.inr ⟨x, [], rfl, fun _ h ↦ nomatch h⟩
  | abs L M₀ _ _ =>
    exact Or.inl ⟨M₀, rfl, fun x hx ↦ hNorm.open_abs hx⟩
  | @app l r hl hr ihl ihr =>
    have hnl : IsNormal l := fun ⟨l', hl'⟩ ↦ hNorm ⟨.app l' r, Xi.appR hr hl'⟩
    have hnr : IsNormal r := fun ⟨r', hr'⟩ ↦ hNorm ⟨.app l r', Xi.appL hl hr'⟩
    rcases ihl hnl with ⟨l₀, rfl, _⟩ | ⟨x, args, rfl, hargs⟩
    · exact absurd ⟨l₀ ^ r, Xi.base (Beta.beta hl hr)⟩ hNorm
    · refine Or.inr ⟨x, args ++ [r], by rw [multiApp_tail], fun A hA ↦ ?_⟩
      simp only [List.mem_append, List.mem_singleton] at hA
      rcases hA with h1 | rfl
      · exact hargs A h1
      · exact hnr

private theorem multiApp_fvar_ne_abs (x : ℕ) (args : List LTerm) (M : LTerm) :
    (fvar x).multiApp args ≠ M.abs := by
  induction args using List.reverseRecOn with
  | nil => intro h; cases h
  | append_singleton args a _ =>
    rw [multiApp_tail]; intro h; cases h

/-- Single-step inversion on a neutral multi-application `(fvar x).multiApp args`. -/
theorem betaStep_neutral_multiApp_inv {x : ℕ} {args : List LTerm} {N : LTerm}
    (h : BetaStep ((fvar x).multiApp args) N) :
    ∃ args' : List LTerm, ∃ hlen : args.length = args'.length,
      (∃ i : ℕ, ∃ hi : i < args.length,
        BetaStep args[i] (args'[i]'(hlen ▸ hi)) ∧
        ∀ j : ℕ, (hj : j < args.length) → j ≠ i → args[j] = args'[j]'(hlen ▸ hj)) ∧
      N = (fvar x).multiApp args' := by
  induction args using List.reverseRecOn generalizing N with
  | nil =>
    simp only [multiApp] at h
    cases h with
    | base hb => cases hb
  | append_singleton args a ih =>
    rw [multiApp_tail] at h
    cases h with
    | base hb =>
      have hbeta : ∀ {P Q : LTerm}, Beta P Q → ∀ l r, P = Term.app l r → ∃ b, l = Term.abs b := by
        intro P Q hP l r heq
        cases hP with
        | beta => cases heq; exact ⟨_, rfl⟩
      obtain ⟨b, hb'⟩ := hbeta hb _ _ rfl
      exact absurd hb' (multiApp_fvar_ne_abs x args b)
    | @appL _ _ a' _ ha =>
      refine ⟨args ++ [a'], by simp, ⟨args.length, by simp, ?_, ?_⟩, by rw [multiApp_tail]⟩
      · simpa using ha
      · intro j hj hne
        have hlt : j < args.length := by simp at hj; omega
        rw [List.getElem_append_left hlt, List.getElem_append_left hlt]
    | appR _ hl =>
      obtain ⟨args', hlen, ⟨i, hi, hstep, hrest⟩, rfl⟩ := ih hl
      refine ⟨args' ++ [a], by simp [hlen], ⟨i, by simp; omega, ?_, ?_⟩, by rw [multiApp_tail]⟩
      · have hi' : i < args'.length := hlen ▸ hi
        rw [List.getElem_append_left hi, List.getElem_append_left hi']
        exact hstep
      · intro j hj hne
        by_cases hlt : j < args.length
        · have hlt' : j < args'.length := hlen ▸ hlt
          rw [List.getElem_append_left hlt, List.getElem_append_left hlt']
          exact hrest j hlt hne
        · have heq : j = args.length := by simp at hj; omega
          subst heq
          have h1 : (args ++ [a])[args.length]'(by simp) = a := by simp
          have h2 : (args' ++ [a])[args.length]'(by simp [hlen]) = a := by simp [hlen]
          rw [h1, h2]

/-- Multi-step inversion on a neutral multi-application `(fvar x).multiApp args`. -/
theorem betaSteps_neutral_multiApp_inv {x : ℕ} {args : List LTerm} {N : LTerm}
    (h : BetaSteps ((fvar x).multiApp args) N) :
    ∃ args' : List LTerm, ∃ hlen : args.length = args'.length,
      (∀ (i : ℕ) (hi : i < args.length), BetaSteps args[i] (args'[i]'(hlen ▸ hi))) ∧
      N = (fvar x).multiApp args' := by
  have haux : ∀ M N : LTerm, BetaSteps M N → ∀ args : List LTerm, M = (fvar x).multiApp args →
      ∃ args' : List LTerm, ∃ hlen : args.length = args'.length,
        (∀ (i : ℕ) (hi : i < args.length), BetaSteps args[i] (args'[i]'(hlen ▸ hi))) ∧
        N = (fvar x).multiApp args' := by
    intro M N hM
    induction hM with
    | refl =>
      intro args rfl
      exact ⟨args, rfl, fun _ _ ↦ .refl, rfl⟩
    | tail _ step ih =>
      intro args heq
      obtain ⟨args₁, hlen₁, hsteps₁, rfl⟩ := ih args heq
      obtain ⟨args₂, hlen₂, ⟨k, hk, hstepk, hrestk⟩, rfl⟩ := betaStep_neutral_multiApp_inv step
      refine ⟨args₂, hlen₁.trans hlen₂, fun i hi ↦ ?_, rfl⟩
      by_cases hik : i = k
      · subst hik
        exact (hsteps₁ i hi).tail hstepk
      · have hi1 : i < args₁.length := hlen₁ ▸ hi
        have hEq := hrestk i hi1 hik
        rw [← hEq]
        exact hsteps₁ i hi
  exact haux _ _ h args rfl

/-- Multi-step reduction between abstractions yields multi-step reduction of opened bodies. -/
theorem betaSteps_abs_inv {M N : LTerm} (h : BetaSteps M.abs N.abs) (x : ℕ) :
    BetaSteps (M ^ fvar x) (N ^ fvar x) :=
  FullBeta.steps_open_cong_l_abs M N (fvar x) h (LC.fvar x)

/-- Single `β`-step at the head of a `multiApp`:
`((abs M).app N).multiApp args ↠ (M ^ N).multiApp args`. -/
theorem betaSteps_head_multiApp {M N : LTerm} {args : List LTerm}
    (hM : M.abs.LC) (hN : N.LC) (hargs : ∀ a ∈ args, a.LC) :
    BetaSteps (((M.abs).app N).multiApp args) ((M ^ N).multiApp args) :=
  Relation.ReflTransGen.single (step_multiApp_l (Xi.base (Beta.beta hM hN)) hargs)

/-- Left-congruence of `BetaSteps` for `multiApp`. -/
theorem betaSteps_multiApp_l {M M' : LTerm} {args : List LTerm}
    (h : BetaSteps M M') (hargs : ∀ a ∈ args, a.LC) :
    BetaSteps (M.multiApp args) (M'.multiApp args) :=
  steps_multiApp_l h hargs

/-- Componentwise `BetaSteps` on arguments of `multiApp`. -/
theorem betaSteps_multiApp_r {M : LTerm} {args args' : List LTerm}
    (hM : M.LC) (hlen : args.length = args'.length)
    (hLC : ∀ a ∈ args, a.LC)
    (hsteps : ∀ (i : ℕ) (hi : i < args.length), BetaSteps args[i] (args'[i]'(hlen ▸ hi))) :
    BetaSteps (M.multiApp args) (M.multiApp args') := by
  induction args generalizing M args' with
  | nil =>
    cases args' with
    | nil => exact .refl
    | cons _ _ => simp at hlen
  | cons a args ih =>
    cases args' with
    | nil => simp at hlen
    | cons a' args' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have ha : BetaSteps a a' := hsteps 0 (by simp)
      have h1 : BetaSteps (M.app a) (M.app a') := FullBeta.redex_app_r_cong ha hM
      have h1' : BetaSteps ((M.app a).multiApp args) ((M.app a').multiApp args) :=
        steps_multiApp_l h1 fun x hx ↦ hLC x (List.mem_cons_of_mem _ hx)
      have ha'_lc : a'.LC := by
        rcases FullBeta.steps_lc_or_rfl ha with ⟨_, h'⟩ | rfl
        · exact h'
        · exact hLC a List.mem_cons_self
      have h2 := ih (M := M.app a') (LC.app hM ha'_lc) hlen
        (fun x hx ↦ hLC x (List.mem_cons_of_mem _ hx))
        (fun i hi ↦ hsteps (i + 1) (Nat.succ_lt_succ hi))
      exact h1'.trans h2

/-- Closing a locally closed term with a list of distinct variables produces a closed `absN`. -/
@[expose] def closeList : List ℕ → LTerm → LTerm
  | [], M => M
  | x :: xs, M => ((closeList xs M) ^* x).abs

@[simp] theorem closeList_nil (M : LTerm) : closeList [] M = M := rfl
@[simp] theorem closeList_cons (x : ℕ) (xs : List ℕ) (M : LTerm) :
    closeList (x :: xs) M = ((closeList xs M) ^* x).abs := rfl

theorem closeList_append (xs ys : List ℕ) (M : LTerm) :
    closeList (xs ++ ys) M = closeList xs (closeList ys M) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

/-- Local closure of `closeList xs M`. -/
theorem closeList_lc (xs : List ℕ) {M : LTerm} (hM : M.LC) : (closeList xs M).LC := by
  induction xs with
  | nil => exact hM
  | cons y ys ih =>
    refine LC.abs ∅ _ fun z _ ↦ ?_
    rw [close_open_to_subst _ _ _ ih (LC.fvar z)]
    exact subst_lc ih (LC.fvar z)

/-- Free variables of `closeList xs M`. -/
theorem fv_closeList (xs : List ℕ) (M : LTerm) :
    (closeList xs M).fv = M.fv \ xs.toFinset := by
  induction xs with
  | nil => simp [closeList]
  | cons x xs ih =>
    simp only [closeList, Term.fv, close_var_not_fvar, ih, List.toFinset_cons]
    ext y
    simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert, not_or]
    tauto

private theorem closeRec_fresh (k y : ℕ) {t : LTerm} (hy : y ∉ t.fv) : t⟦k ↜ y⟧ = t := by
  induction t generalizing k with
  | bvar _ => rfl
  | fvar w =>
    simp only [Term.fv, Finset.mem_singleton] at hy
    have hne : y ≠ w := hy
    simp only [closeRec_fvar, hne, ↓reduceIte]
  | abs b ih =>
    simp only [Term.fv] at hy
    simp only [closeRec_abs, ih (k + 1) hy]
  | app l r ihl ihr =>
    simp only [Term.fv, Finset.mem_union, not_or] at hy
    simp only [closeRec_app, ihl k hy.1, ihr k hy.2]

private theorem subst_closeRec_comm (k x y : ℕ) (hxy : x ≠ y) {v : LTerm} (hv : v.fv = ∅)
    (t : LTerm) : (t⟦k ↜ y⟧)[x := v] = (t[x := v])⟦k ↜ y⟧ := by
  induction t generalizing k with
  | bvar _ => rfl
  | fvar z =>
    simp only [closeRec_fvar, subst_fvar]
    by_cases hyz : y = z
    · subst hyz
      simp [subst_bvar, closeRec_fvar, hxy]
    · by_cases hxz : x = z
      · subst hxz
        simp only [hyz, ↓reduceIte, subst_fvar]
        exact (closeRec_fresh k y (by simp [hv])).symm
      · simp [subst_fvar, closeRec_fvar, hyz, hxz]
  | abs b ih => simp only [closeRec_abs, subst_abs, ih]
  | app l r ihl ihr => simp only [closeRec_app, subst_app, ihl, ihr]

private theorem subst_closeList_comm (xs : List ℕ) {x : ℕ} (hx : x ∉ xs) {v : LTerm}
    (hv : v.fv = ∅) (M : LTerm) :
    (closeList xs M)[x := v] = closeList xs (M[x := v]) := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.mem_cons, not_or] at hx
    simp only [closeList, subst_abs, ← ih hx.2]
    congr 1
    exact subst_closeRec_comm 0 x y hx.1 hv (closeList ys M)

/-- Applying `closeList xs M` to locally closed closed terms `vals` reduces to `multiSubst`. -/
theorem betaSteps_multiApp_closeList {xs : List ℕ} {vals : List LTerm} {M : LTerm}
    (hlen : xs.length = vals.length) (hnd : xs.Nodup)
    (hLC_M : M.LC) (hLC_vals : ∀ v ∈ vals, v.LC) (hclosed_vals : ∀ v ∈ vals, v.fv = ∅) :
    BetaSteps ((closeList xs M).multiApp vals)
      (multiSubst ((xs.zip vals).map fun p ↦ ⟨p.1, p.2⟩) M) := by
  induction xs generalizing vals M with
  | nil =>
    cases vals with
    | nil => exact .refl
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases vals with
    | nil => simp at hlen
    | cons v vals =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      obtain ⟨hx_not_xs, hnd_xs⟩ := List.nodup_cons.mp hnd
      have hLC_cl : (closeList xs M).LC := closeList_lc xs hLC_M
      have hLC_abs : ((closeList xs M) ^* x).abs.LC := closeList_lc (x :: xs) hLC_M
      have hv_lc : v.LC := hLC_vals v List.mem_cons_self
      have hv_cl : v.fv = ∅ := hclosed_vals v List.mem_cons_self
      have hvals_lc : ∀ w ∈ vals, w.LC := fun w hw ↦ hLC_vals w (List.mem_cons_of_mem _ hw)
      have hvals_cl : ∀ w ∈ vals, w.fv = ∅ := fun w hw ↦ hclosed_vals w (List.mem_cons_of_mem _ hw)
      have hstep1 : BetaSteps ((((closeList xs M) ^* x).abs.app v).multiApp vals)
          (((closeList xs M)[x := v]).multiApp vals) := by
        have h := betaSteps_head_multiApp (args := vals) hLC_abs hv_lc hvals_lc
        rwa [close_open_to_subst _ _ _ hLC_cl hv_lc] at h
      rw [subst_closeList_comm xs hx_not_xs hv_cl M] at hstep1
      have hih := ih (M := M[x := v]) hlen hnd_xs (subst_lc hLC_M hv_lc) hvals_lc hvals_cl
      have hms_comm : multiSubst ((xs.zip vals).map fun p ↦ ⟨p.1, p.2⟩) (M[x := v]) =
          (multiSubst ((xs.zip vals).map fun p ↦ ⟨p.1, p.2⟩) M)[x := v] := by
        let E₀ : Term.Env ℕ := (xs.zip vals).map fun p ↦ ⟨p.1, p.2⟩
        have hdom_x : x ∉ E₀.dom := by
          intro hmem
          simp only [E₀, Context.dom, List.mem_toFinset, List.keys, List.mem_map] at hmem
          obtain ⟨q, ⟨p, hp, rfl⟩, hqx⟩ := hmem
          exact hx_not_xs (hqx ▸ (List.of_mem_zip hp).1)
        have hswap : ∀ (E : Term.Env ℕ) (t : LTerm),
            x ∉ E.dom → (∀ p ∈ E, p.2.fv = ∅) →
            multiSubst E (t[x := v]) = (multiSubst E t)[x := v] := by
          intro E t hxE hEcl
          induction E with
          | nil => rfl
          | cons q E ihE =>
            rcases q with ⟨y, w⟩
            simp only [Context.dom, List.keys_cons, List.toFinset_cons, Finset.mem_insert,
              not_or] at hxE
            obtain ⟨hxy, hxE'⟩ := hxE
            have hw_cl : w.fv = ∅ := hEcl ⟨y, w⟩ List.mem_cons_self
            have hih' := ihE hxE' fun p hp ↦ hEcl p (List.mem_cons_of_mem _ hp)
            simp only [multiSubst, hih']
            generalize multiSubst E t = u
            induction u with
            | bvar _ => rfl
            | fvar z =>
              simp only [subst_fvar]
              by_cases hxz : x = z
              · subst hxz
                have hyx : y ≠ x := Ne.symm hxy
                simp only [hyx, ↓reduceIte, subst_fvar]
                exact subst_fresh y v w (by simp [hv_cl])
              · by_cases hyz : y = z
                · subst hyz
                  simp only [hxz, ↓reduceIte, subst_fvar]
                  exact (subst_fresh x w v (by simp [hw_cl])).symm
                · simp [subst_fvar, hxz, hyz]
            | abs b ihb => simp only [subst_abs, ihb]
            | app l r ihl ihr => simp only [subst_app, ihl, ihr]
        exact hswap _ M hdom_x fun p hp ↦ by
          obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.mp hp
          exact hvals_cl b (List.of_mem_zip hab).2
      rw [hms_comm] at hih
      exact hstep1.trans hih

/-- Typing for `closeList xs M` from typing of `M` in the corresponding extended context. -/
theorem HasType.closeList_typing {Γ : Ctx} {xs : List ℕ} {σs : List STy} {M : LTerm} {τ : STy}
    (hlen : xs.length = σs.length) (hnd : xs.Nodup) (hdisj : ∀ x ∈ xs, x ∉ Γ.dom)
    (h : HasType (((xs.zip σs).map fun p ↦ ⟨p.1, p.2⟩) ++ Γ) M τ) :
    HasType Γ (closeList xs M) (arrList σs τ) := by
  induction xs generalizing σs Γ with
  | nil =>
    cases σs with
    | nil => exact h
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases σs with
    | nil => simp at hlen
    | cons σ σs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      obtain ⟨hx_xs, hnd_xs⟩ := List.nodup_cons.mp hnd
      have hxΓ : x ∉ Γ.dom := hdisj x List.mem_cons_self
      have hperm : (⟨x, σ⟩ :: (((xs.zip σs).map fun p ↦ ⟨p.1, p.2⟩) ++ Γ)).Perm
          (((xs.zip σs).map fun p ↦ ⟨p.1, p.2⟩) ++ (⟨x, σ⟩ :: Γ)) :=
        List.perm_middle.symm
      have hinner : HasType (⟨x, σ⟩ :: Γ) (closeList xs M) (arrList σs τ) := by
        refine ih (Γ := ⟨x, σ⟩ :: Γ) hlen hnd_xs ?_ (h.perm hperm)
        intro y hy
        simp only [Context.dom, List.keys_cons, List.toFinset_cons, Finset.mem_insert, not_or]
        exact ⟨fun hEq ↦ hx_xs (hEq ▸ hy), hdisj y (List.mem_cons_of_mem _ hy)⟩
      refine HasType.abs_of_fresh (x := x) ?_ ?_
      · simp only [Finset.mem_union, close_var_not_fvar, Finset.mem_erase, not_or, not_and]
        exact ⟨hxΓ, fun hc ↦ absurd rfl hc⟩
      · rwa [close_open_to_subst _ _ _ hinner.lc (LC.fvar x), subst_refl]

/-- `closeList xs M` is normal if `M` is locally closed and normal. -/
theorem IsNormal.closeList_normal {xs : List ℕ} {M : LTerm} (hLC : M.LC) (hNorm : IsNormal M) :
    IsNormal (closeList xs M) := by
  induction xs with
  | nil => exact hNorm
  | cons x xs ih =>
    have hLC_cl : (closeList xs M).LC := closeList_lc xs hLC
    rintro ⟨N, hstep⟩
    cases hstep with
    | base hb => cases hb
    | abs L hbody =>
      obtain ⟨z, hz⟩ := HasFresh.fresh_exists (L ∪ (closeList xs M).fv ∪ {x})
      have hzL : z ∉ L := fun hc ↦ hz (Finset.mem_union_left _ (Finset.mem_union_left _ hc))
      have hzfv : z ∉ (closeList xs M).fv :=
        fun hc ↦ hz (Finset.mem_union_left _ (Finset.mem_union_right _ hc))
      have hstepz := hbody z hzL
      rw [close_open_to_subst _ _ _ hLC_cl (LC.fvar z)] at hstepz
      have hback := FullBeta.redex_subst_cong _ _ z x hstepz
      have hsub_back : (closeList xs M)[x := fvar z][z := fvar x] = closeList xs M := by
        generalize closeList xs M = t at hzfv ⊢
        induction t with
        | bvar _ => rfl
        | fvar w =>
          simp only [Term.fv, Finset.mem_singleton] at hzfv
          simp only [subst_fvar]
          by_cases hxw : x = w
          · subst hxw; simp [subst_fvar]
          · simp [subst_fvar, hxw, hzfv]
        | abs b ihb => simp only [Term.fv] at hzfv; simp only [subst_abs, ihb hzfv]
        | app l r ihl ihr =>
          simp only [Term.fv, Finset.mem_union, not_or] at hzfv
          simp only [subst_app, ihl hzfv.1, ihr hzfv.2]
      rw [hsub_back] at hback
      exact ih ⟨_, hback⟩

/-! ### Higher-Order `β`-Matching (Problem `prb:hom`) -/

/-- An untyped candidate instance `(σ, τ, F, N)` of higher-order `β`-matching. -/
@[ext]
public structure RawHOMInstance where
  /-- Argument type `σ`. -/
  σ : STy
  /-- Result type `τ`. -/
  τ : STy
  /-- Function term `F`. -/
  F : LTerm
  /-- Target term `N`. -/
  N : LTerm

instance : DecidableEq RawHOMInstance := fun a b ↦ by
  let _ : DecidableEq STy := decEqSTy
  rcases a with ⟨σ₁, τ₁, F₁, N₁⟩
  rcases b with ⟨σ₂, τ₂, F₂, N₂⟩
  by_cases h1 : σ₁ = σ₂
  · by_cases h2 : τ₁ = τ₂
    · by_cases h3 : F₁ = F₂
      · by_cases h4 : N₁ = N₂
        · subst h1; subst h2; subst h3; subst h4; exact isTrue rfl
        · exact isFalse (fun h ↦ h4 (by cases h; rfl))
      · exact isFalse (fun h ↦ h3 (by cases h; rfl))
    · exact isFalse (fun h ↦ h2 (by cases h; rfl))
  · exact isFalse (fun h ↦ h1 (by cases h; rfl))

/-- Well-typedness condition for a higher-order `β`-matching instance:
`∅ ⊢ F : σ → τ` and `∅ ⊢ N : τ`. -/
@[expose] def RawHOMInstance.WellTyped (inst : RawHOMInstance) : Prop :=
  HasType [] inst.F (inst.σ ⤳ inst.τ) ∧ HasType [] inst.N inst.τ

theorem RawHOMInstance.wellTyped_iff (inst : RawHOMInstance) :
    inst.WellTyped ↔ HasType [] inst.F (inst.σ ⤳ inst.τ) ∧ HasType [] inst.N inst.τ :=
  Iff.rfl

/-- A well-typed instance of higher-order `β`-matching (Problem `prb:hom`, `arXiv:2602.02091`):
simple types `σ, τ` and closed terms `F, N` with `∅ ⊢ F : σ → τ` and `∅ ⊢ N : τ`. -/
@[ext]
public structure HOMInstance where
  /-- Argument type `σ`. -/
  σ : STy
  /-- Result type `τ`. -/
  τ : STy
  /-- Function term `F`. -/
  F : LTerm
  /-- Target term `N`. -/
  N : LTerm
  /-- Typing witness `∅ ⊢ F : σ → τ`. -/
  hF : HasType [] F (σ ⤳ τ)
  /-- Typing witness `∅ ⊢ N : τ`. -/
  hN : HasType [] N τ

/-- Problem `prb:hom` (Higher-order `β`-Matching, `F X = N`):
given `∅ ⊢ F : σ → τ` and `∅ ⊢ N : τ`, does there exist `M` with `∅ ⊢ M : σ` and `F M =_β N`? -/
@[expose] def HOMbeta (inst : HOMInstance) : Prop :=
  ∃ M : LTerm, HasType [] M inst.σ ∧ BetaEq (.app inst.F M) inst.N

/-! ### Examples from Section 2 (`xmp:derive`, `xmp:hom`) -/

/-- The term `λ u. λ f. f u` from Example `xmp:derive`. -/
@[expose] def exampleDeriveTerm : LTerm :=
  Term.abs (Term.abs (Term.app (Term.bvar 0) (Term.bvar 1)))

/-- Example `xmp:derive`: `∅ ⊢ λ u. λ f. f u : ι → (ι → ι) → ι`. -/
theorem exampleDerive_typing :
    HasType [] exampleDeriveTerm (iota ⤳ (iota ⤳ iota) ⤳ iota) := by
  refine Typing.abs ∅ fun u _ ↦ ?_
  change HasType [⟨u, iota⟩] (Term.abs (Term.app (Term.bvar 0) (fvar u))) ((iota ⤳ iota) ⤳ iota)
  refine Typing.abs {u} fun f hf ↦ ?_
  simp only [Finset.mem_singleton] at hf
  change HasType [⟨f, iota ⤳ iota⟩, ⟨u, iota⟩] (Term.app (fvar f) (fvar u)) iota
  have hwf : ([⟨f, iota ⤳ iota⟩, ⟨u, iota⟩] : Ctx)✓ := by
    rw [Context.haswellformed_def, List.nodupKeys_cons]
    refine ⟨?_, List.nodupKeys_singleton _⟩
    simpa using hf
  exact Typing.app (Typing.var hwf List.mem_cons_self)
    (Typing.var hwf (List.mem_cons_of_mem _ List.mem_cons_self))

/-- The positive higher-order `β`-matching instance `F := λ x. λ y. x y I`, `N := I` from
Example `xmp:hom`. -/
@[expose] def exampleHOMInstance : HOMInstance where
  σ := iota ⤳ (iota ⤳ iota) ⤳ iota
  τ := iota ⤳ iota
  F := Term.abs (Term.abs (Term.app (Term.app (Term.bvar 1) (Term.bvar 0)) termI))
  N := termI
  hF := by
    refine Typing.abs ∅ fun x _ ↦ ?_
    change HasType [⟨x, iota ⤳ (iota ⤳ iota) ⤳ iota⟩]
      (Term.abs (Term.app (Term.app (fvar x) (Term.bvar 0)) termI)) (iota ⤳ iota)
    refine Typing.abs {x} fun y hy ↦ ?_
    simp only [Finset.mem_singleton] at hy
    change HasType [⟨y, iota⟩, ⟨x, iota ⤳ (iota ⤳ iota) ⤳ iota⟩]
      (Term.app (Term.app (fvar x) (fvar y)) termI) iota
    have hwf : ([⟨y, iota⟩, ⟨x, iota ⤳ (iota ⤳ iota) ⤳ iota⟩] : Ctx)✓ := by
      rw [Context.haswellformed_def, List.nodupKeys_cons]
      refine ⟨?_, List.nodupKeys_singleton _⟩
      simpa using hy
    exact Typing.app
      (Typing.app (Typing.var hwf (List.mem_cons_of_mem _ List.mem_cons_self))
        (Typing.var hwf List.mem_cons_self))
      (termI_typing hwf iota)
  hN := termI_typing List.nodupKeys_nil iota

/-- Example `xmp:hom`: the matching instance `F X = I` is solved by `λ u. λ f. f u`. -/
theorem exampleHOM_solvable : HOMbeta exampleHOMInstance := by
  refine ⟨exampleDeriveTerm, exampleDerive_typing, ?_⟩
  have h1 : BetaStep (.app exampleHOMInstance.F exampleDeriveTerm)
      (Term.abs (Term.app (Term.app exampleDeriveTerm (Term.bvar 0)) termI)) := by
    have h := Xi.base (Beta.beta exampleHOMInstance.hF.lc exampleDerive_typing.lc)
    have hopenI : termI⟦1 ↝ exampleDeriveTerm⟧ = termI := by
      simp [termI, openRec_abs, openRec_bvar]
    simpa [exampleHOMInstance, open', openRec_abs, openRec_app, openRec_bvar, hopenI] using h
  have h2 : BetaSteps (Term.abs (Term.app (Term.app exampleDeriveTerm (Term.bvar 0)) termI))
      termI := by
    refine FullBeta.redex_abs_cong ∅ fun y _ ↦ ?_
    have hopenI : termI⟦0 ↝ fvar y⟧ = termI := by simp [termI, openRec_abs, openRec_bvar]
    have hopenM : exampleDeriveTerm⟦0 ↝ fvar y⟧ = exampleDeriveTerm :=
      open_lc 0 (fvar y) exampleDeriveTerm exampleDerive_typing.lc
    simp only [open', openRec_app, openRec_bvar, ↓reduceIte, hopenI, hopenM]
    have s1 : BetaStep (.app (.app exampleDeriveTerm (fvar y)) termI)
        (.app (Term.abs (Term.app (Term.bvar 0) (fvar y))) termI) := by
      have hs := Xi.base (Beta.beta exampleDerive_typing.lc (LC.fvar y))
      simpa [exampleDeriveTerm, open', openRec_abs, openRec_app, openRec_bvar] using
        Xi.appR termI_lc hs
    have s2 : BetaStep (.app (Term.abs (Term.app (Term.bvar 0) (fvar y))) termI)
        (.app termI (fvar y)) := by
      have hlc : (Term.abs (Term.app (Term.bvar 0) (fvar y))).LC :=
        LC.abs ∅ _ fun f _ ↦ LC.app (LC.fvar f) (LC.fvar y)
      have hs := Xi.base (Beta.beta hlc termI_lc)
      simpa [open', openRec_app, openRec_bvar, openRec_fvar] using hs
    have s3 : BetaStep (.app termI (fvar y)) (fvar y) := termI_app_step (LC.fvar y)
    exact Relation.ReflTransGen.head s1
      (Relation.ReflTransGen.head s2 (Relation.ReflTransGen.single s3))
  exact betaSteps_to_betaEq (Relation.ReflTransGen.head h1 h2)

end Papers.arxiv_2602_02091
