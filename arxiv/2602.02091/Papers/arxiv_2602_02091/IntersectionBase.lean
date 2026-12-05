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

public import Papers.arxiv_2602_02091.AlphabetGadgets
public import Papers.arxiv_2602_02091.SSTS

/-!
# Bakel (2011) Intersection Type System and Normalization (`def:itypes`)

This module formalizes Bakel's strict intersection type system (`def:itypes`, Section 5 of
`arXiv:2602.02091`) and proves the Approximation Theorem yielding $\beta$-normal inhabitants for
every inhabited intersection type (including derivations using empty intersections $n = 0$).

## Main definitions

* `Papers.arxiv_2602_02091.ITy`, `ICtx`, `ITyping`, `ITyInhabited`: intersection types,
  typing judgments $\Gamma \vdash_\cap M : \varphi$, and inhabitation (`def:itypes`).

## Main results

* `Papers.arxiv_2602_02091.ityping_exists_normal`: every inhabited intersection type has a
  $\beta$-normal inhabitant.
* `Papers.arxiv_2602_02091.ityping_multiApp_fvar_inv`, `isNormal_open_fvar`: inversion and
  normality helpers for normal-form analysis.
-/

public section

namespace Papers.arxiv_2602_02091

open Cslib Cslib.LambdaCalculus.LocallyNameless
open Cslib.LambdaCalculus.LocallyNameless.Untyped
open Cslib.LambdaCalculus.LocallyNameless.Untyped.Term
open scoped Cslib.LambdaCalculus.LocallyNameless.Untyped.Term

/-! ### Bakel (2011) Intersection Type System (`def:itypes`) -/

/-- Strict intersection types `φ ::= a | φ₁ ∩ ... ∩ φₙ → φ` (`n ≥ 0`, `def:itypes`). -/
inductive ITy : Type where
  | atom (a : ℕ) : ITy
  | arrow (dom : List ITy) (cod : ITy) : ITy

mutual
/-- Decidable equality for `ITy`. -/
@[expose] def decEqITy : (a b : ITy) → Decidable (a = b)
  | .atom x, .atom y =>
    if h : x = y then isTrue (h ▸ rfl) else isFalse fun hc ↦ h (by cases hc; rfl)
  | .atom _, .arrow _ _ => isFalse fun hc ↦ by cases hc
  | .arrow _ _, .atom _ => isFalse fun hc ↦ by cases hc
  | .arrow ds₁ c₁, .arrow ds₂ c₂ =>
    match decEqITyList ds₁ ds₂, decEqITy c₁ c₂ with
    | isTrue h1, isTrue h2 => isTrue (h1 ▸ h2 ▸ rfl)
    | isFalse h1, _ => isFalse fun hc ↦ h1 (by cases hc; rfl)
    | _, isFalse h2 => isFalse fun hc ↦ h2 (by cases hc; rfl)

/-- Decidable equality for `List ITy`. -/
@[expose] def decEqITyList : (a b : List ITy) → Decidable (a = b)
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse fun hc ↦ by cases hc
  | _ :: _, [] => isFalse fun hc ↦ by cases hc
  | x :: xs, y :: ys =>
    match decEqITy x y, decEqITyList xs ys with
    | isTrue h1, isTrue h2 => isTrue (h1 ▸ h2 ▸ rfl)
    | isFalse h1, _ => isFalse fun hc ↦ h1 (by cases hc; rfl)
    | _, isFalse h2 => isFalse fun hc ↦ h2 (by cases hc; rfl)
end

instance : DecidableEq ITy := decEqITy

/-- Intersection type context mapping variables to finite intersections (lists) of types. -/
abbrev ICtx := List (ℕ × List ITy)

/-- Iterated intersection arrow `φs₁ → ... → φsₖ → ψ`. -/
@[expose] def iArrList : List (List ITy) → ITy → ITy
  | [], ψ => ψ
  | φs :: φss, ψ => ITy.arrow φs (iArrList φss ψ)

@[simp] theorem iArrList_nil (ψ : ITy) : iArrList [] ψ = ψ := rfl

@[simp] theorem iArrList_cons (φs : List ITy) (φss : List (List ITy)) (ψ : ITy) :
    iArrList (φs :: φss) ψ = ITy.arrow φs (iArrList φss ψ) := rfl

theorem iArrList_append (φss₁ φss₂ : List (List ITy)) (ψ : ITy) :
    iArrList (φss₁ ++ φss₂) ψ = iArrList φss₁ (iArrList φss₂ ψ) := by
  induction φss₁ with
  | nil => rfl
  | cons φs φss₁ ih => simp [ih]

/-- Domain variables of an intersection type context. -/
@[expose] def iCtxDom (Γ : ICtx) : Finset ℕ := (Γ.map Prod.fst).toFinset

@[simp] theorem iCtxDom_nil : iCtxDom [] = ∅ := rfl

@[simp] theorem iCtxDom_cons (p : ℕ × List ITy) (Γ : ICtx) :
    iCtxDom (p :: Γ) = insert p.1 (iCtxDom Γ) := by simp [iCtxDom]

/-- Variable `x` has assumption `φ` in intersection context `Γ`. -/
@[expose] def HasAssump (Γ : ICtx) (x : ℕ) (φ : ITy) : Prop :=
  ∃ φs, Γ.lookup x = some φs ∧ φ ∈ φs

/-- Context inclusion / intersection refinement `Γ ⊆ Δ`. -/
@[expose] def SubICtx (Γ Δ : ICtx) : Prop :=
  ∀ x φ, HasAssump Γ x φ → HasAssump Δ x φ

/-- Intersection type assignment `Γ ⊢_∩ M : φ` (`def:itypes`, Bakel 2011). -/
inductive ITyping : ICtx → LTerm → ITy → Prop where
  | var {Γ : ICtx} {x : ℕ} {φs : List ITy} {φ : ITy}
      (hlu : Γ.lookup x = some φs) (hφ : φ ∈ φs) :
      ITyping Γ (fvar x) φ
  | abs {Γ : ICtx} {M : LTerm} {φs : List ITy} {ψ : ITy} (L : Finset ℕ)
      (hbody : ∀ x ∉ L, ITyping ((x, φs) :: Γ) (M ^ fvar x) ψ) :
      ITyping Γ M.abs (ITy.arrow φs ψ)
  | app {Γ : ICtx} {M N : LTerm} {φs : List ITy} {ψ : ITy}
      (hM : ITyping Γ M (ITy.arrow φs ψ)) (hN_lc : N.LC)
      (hN : ∀ φ ∈ φs, ITyping Γ N φ) :
      ITyping Γ (Term.app M N) ψ

/-- Intersection type inhabitation: `∃ M, ∅ ⊢_∩ M : φ` (`main.tex` L901, `prop:uniform` (3)). -/
@[expose] def ITyInhabited (φ : ITy) : Prop :=
  ∃ M : LTerm, ITyping [] M φ

theorem ITyping.lc {Γ : ICtx} {M : LTerm} {φ : ITy} (h : ITyping Γ M φ) : M.LC := by
  induction h with
  | var _ _ => exact LC.fvar _
  | abs L _ ih => exact LC.abs L _ ih
  | app _ hN_lc _ ihM _ => exact LC.app ihM hN_lc

private lemma subICtx_refl (Γ : ICtx) : SubICtx Γ Γ := fun _ _ h ↦ h

private lemma subICtx_trans {Γ Δ Θ : ICtx} (h1 : SubICtx Γ Δ) (h2 : SubICtx Δ Θ) :
    SubICtx Γ Θ := fun x φ h ↦ h2 x φ (h1 x φ h)

private lemma subICtx_cons_cons (x : ℕ) (φs : List ITy) {Γ Δ : ICtx} (h : SubICtx Γ Δ) :
    SubICtx ((x, φs) :: Γ) ((x, φs) :: Δ) := by
  intro y ψ ⟨ψs, hlu, hψ⟩
  by_cases hyx : y = x
  · subst hyx
    simp only [List.lookup_cons_self, Option.some.injEq] at hlu
    subst hlu; exact ⟨φs, by simp, hψ⟩
  · have hbeq : (y == x) = false := beq_false_of_ne hyx
    simp only [List.lookup_cons, hbeq] at hlu
    obtain ⟨θs, hlu', hθ⟩ := h y ψ ⟨ψs, hlu, hψ⟩
    exact ⟨θs, by simp [List.lookup_cons, hbeq, hlu'], hθ⟩

private lemma subICtx_cons_fresh {Γ : ICtx} {x : ℕ} (hx : x ∉ iCtxDom Γ) (φs : List ITy) :
    SubICtx Γ ((x, φs) :: Γ) := by
  intro y ψ ⟨ψs, hlu, hψ⟩
  have hyx : y ≠ x := by
    intro heq; subst heq
    have hmem := mem_of_lookup_eq_some hlu
    exact hx (List.mem_toFinset.mpr (List.mem_map.mpr ⟨(y, ψs), hmem, rfl⟩))
  exact ⟨ψs, by simp [List.lookup_cons, beq_false_of_ne hyx, hlu], hψ⟩

theorem ITyping.weaken {Γ Δ : ICtx} {M : LTerm} {φ : ITy}
    (hsub : SubICtx Γ Δ) (h : ITyping Γ M φ) : ITyping Δ M φ := by
  induction h generalizing Δ with
  | var hlu hφ =>
    obtain ⟨ψs, hlu', hψ⟩ := hsub _ _ ⟨_, hlu, hφ⟩
    exact ITyping.var hlu' hψ
  | abs L _ ih => exact ITyping.abs L fun x hx ↦ ih x hx (subICtx_cons_cons x _ hsub)
  | app _ hN_lc _ ihM ihN => exact ITyping.app (ihM hsub) hN_lc fun φ hφ ↦ ihN φ hφ hsub

/-! ### Parallel Substitution and Variable Renaming -/

private def psubst (σ : ℕ → LTerm) : LTerm → LTerm
  | .bvar k => .bvar k
  | .fvar x => σ x
  | .abs M => .abs (psubst σ M)
  | .app M N => .app (psubst σ M) (psubst σ N)

private lemma psubst_fvar_id (M : LTerm) : psubst fvar M = M := by
  induction M with
  | bvar _ => rfl
  | fvar _ => rfl
  | abs _ ih => simp [psubst, ih]
  | app _ _ ihl ihr => simp [psubst, ihl, ihr]

private lemma psubst_openRec {σ : ℕ → LTerm} (hσ : ∀ x, (σ x).LC) (k : ℕ) (u M : LTerm) :
    psubst σ (M⟦k ↝ u⟧) = (psubst σ M)⟦k ↝ psubst σ u⟧ := by
  induction M generalizing k with
  | bvar j =>
    simp only [openRec_bvar, psubst]
    split_ifs <;> rfl
  | fvar x => simp only [openRec_fvar, psubst, open_lc k _ _ (hσ x)]
  | abs b ih => simp only [openRec_abs, psubst, ih]
  | app l r ihl ihr => simp only [openRec_app, psubst, ihl, ihr]

private lemma psubst_congr {σ₁ σ₂ : ℕ → LTerm} {M : LTerm}
    (h : ∀ x ∈ M.fv, σ₁ x = σ₂ x) : psubst σ₁ M = psubst σ₂ M := by
  induction M with
  | bvar _ => rfl
  | fvar x => exact h x (by simp [fv])
  | abs b ih => simp only [psubst, ih h]
  | app l r ihl ihr =>
    simp only [psubst, ihl fun x hx ↦ h x (Finset.mem_union_left _ hx),
      ihr fun x hx ↦ h x (Finset.mem_union_right _ hx)]

private lemma psubst_update_open {σ : ℕ → LTerm} (hσ : ∀ x, (σ x).LC) {y : ℕ} {N M : LTerm}
    (hN : N.LC) (hy : y ∉ M.fv) :
    psubst (Function.update σ y N) (M ^ fvar y) = (psubst σ M) ^ N := by
  have hσ' : ∀ x, (Function.update σ y N x).LC := fun x ↦ by
    by_cases hxy : x = y
    · subst hxy; simp [hN]
    · simp [hxy, hσ x]
  rw [open', psubst_openRec hσ', psubst, Function.update_self]
  have hEq : psubst (Function.update σ y N) M = psubst σ M :=
    psubst_congr fun x hx ↦ Function.update_of_ne (fun hxy : x = y ↦ hy (hxy ▸ hx)) N σ
  rw [hEq, open']

private lemma psubst_lc {σ : ℕ → LTerm} (hσ : ∀ x, (σ x).LC) {M : LTerm} (hM : M.LC) :
    (psubst σ M).LC := by
  induction hM generalizing σ with
  | fvar x => exact hσ x
  | abs L b _ ih =>
    refine LC.abs (L ∪ b.fv) _ fun x hx ↦ ?_
    have hxL : x ∉ L := fun c ↦ hx (Finset.mem_union_left _ c)
    have hxb : x ∉ b.fv := fun c ↦ hx (Finset.mem_union_right _ c)
    have hσ' : ∀ z, (Function.update σ x (fvar x) z).LC := fun z ↦ by
      by_cases hzx : z = x
      · subst hzx; simp [LC.fvar]
      · simp [hzx, hσ z]
    have hres := ih x hxL hσ'
    rwa [psubst_update_open hσ (LC.fvar x) hxb] at hres
  | app _ _ ihl ihr => exact LC.app (ihl hσ) (ihr hσ)

private lemma ityping_rename_var {Γ Δ : ICtx} {f : ℕ → ℕ} {M : LTerm} {φ : ITy}
    (h : ITyping Γ M φ) (hf : ∀ x ψ, HasAssump Γ x ψ → HasAssump Δ (f x) ψ) :
    ITyping Δ (psubst (fun x ↦ fvar (f x)) M) φ := by
  induction h generalizing Δ f with
  | var hlu hφ =>
    obtain ⟨ψs, hlu', hψ⟩ := hf _ _ ⟨_, hlu, hφ⟩
    exact ITyping.var hlu' hψ
  | @abs Γ M φs ψ L _ ih =>
    refine ITyping.abs (L ∪ iCtxDom Γ ∪ iCtxDom Δ ∪ M.fv) fun y hy ↦ ?_
    have hyL : y ∉ L := fun c ↦ hy (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ c)))
    have hyΔ : y ∉ iCtxDom Δ := fun c ↦ hy (Finset.mem_union_left _ (Finset.mem_union_right _ c))
    have hyM : y ∉ M.fv := fun c ↦ hy (Finset.mem_union_right _ c)
    have hstep := ih y hyL (Δ := (y, φs) :: Δ) (f := Function.update f y y)
      fun x θ ⟨θs, hlu, hθ⟩ ↦ by
      by_cases hxy : x = y
      · subst hxy
        simp only [List.lookup_cons_self, Option.some.injEq] at hlu
        subst hlu; exact ⟨φs, by simp, hθ⟩
      · have hbeq : (x == y) = false := beq_false_of_ne hxy
        simp only [List.lookup_cons, hbeq] at hlu
        rw [Function.update_of_ne hxy]
        exact subICtx_cons_fresh hyΔ φs _ _ (hf x θ ⟨θs, hlu, hθ⟩)
    have heq : psubst (fun x ↦ fvar (Function.update f y y x)) (M ^ fvar y) =
        (psubst (fun x ↦ fvar (f x)) M) ^ fvar y := by
      have hfn : (fun x ↦ fvar (Function.update f y y x)) =
          Function.update (fun x ↦ fvar (f x)) y (fvar y) := by
        funext x; by_cases hxy : x = y <;> simp [hxy]
      rw [hfn]
      exact psubst_update_open (fun _ ↦ LC.fvar _) (LC.fvar y) hyM
    rwa [heq] at hstep
  | app _ hN_lc _ ihM ihN =>
    exact ITyping.app (ihM hf) (psubst_lc (fun _ ↦ LC.fvar _) hN_lc)
      fun φ hφ ↦ ihN φ hφ hf

private lemma ityping_rename_open {Γ : ICtx} {M : LTerm} {φs : List ITy} {ψ : ITy} {x y : ℕ}
    (hxΓ : x ∉ iCtxDom Γ) (hxM : x ∉ M.fv) (hyΓ : y ∉ iCtxDom Γ)
    (h : ITyping ((x, φs) :: Γ) (M ^ fvar x) ψ) :
    ITyping ((y, φs) :: Γ) (M ^ fvar y) ψ := by
  have hren := ityping_rename_var (Δ := (y, φs) :: Γ) (f := Function.update id x y) h
    fun z θ ⟨θs, hlu, hθ⟩ ↦ by
      by_cases hzx : z = x
      · subst hzx
        simp only [List.lookup_cons_self, Option.some.injEq] at hlu
        subst hlu; exact ⟨φs, by simp, hθ⟩
      · have hbeq : (z == x) = false := beq_false_of_ne hzx
        simp only [List.lookup_cons, hbeq] at hlu
        rw [Function.update_of_ne hzx, id_eq]
        exact subICtx_cons_fresh hyΓ φs z θ ⟨θs, hlu, hθ⟩
  have heq : psubst (fun z ↦ fvar (Function.update id x y z)) (M ^ fvar x) = M ^ fvar y := by
    have hfn : (fun z ↦ fvar (Function.update id x y z)) = Function.update fvar x (fvar y) := by
      funext z; by_cases hzx : z = x <;> simp [hzx]
    rw [hfn, psubst_update_open (fun _ ↦ LC.fvar _) (LC.fvar y) hxM, psubst_fvar_id]
  rwa [heq] at hren

theorem ityping_abs_of_fresh {Γ : ICtx} {M : LTerm} {φs : List ITy} {ψ : ITy} {x : ℕ}
    (hxΓ : x ∉ iCtxDom Γ) (hxM : x ∉ M.fv) (h : ITyping ((x, φs) :: Γ) (M ^ fvar x) ψ) :
    ITyping Γ M.abs (ITy.arrow φs ψ) :=
  ITyping.abs (iCtxDom Γ) fun _ hy ↦ ityping_rename_open hxΓ hxM hy h

theorem ityping_abs_open_fresh {Γ : ICtx} {M : LTerm} {φs : List ITy} {ψ : ITy}
    (h : ITyping Γ M.abs (ITy.arrow φs ψ)) {y : ℕ} (hy : y ∉ iCtxDom Γ) :
    ITyping ((y, φs) :: Γ) (M ^ fvar y) ψ := by
  cases h with
  | abs L hbody =>
    obtain ⟨x, hx⟩ := HasFresh.fresh_exists (L ∪ iCtxDom Γ ∪ M.fv)
    have hxL : x ∉ L := fun c ↦ hx (Finset.mem_union_left _ (Finset.mem_union_left _ c))
    have hxΓ : x ∉ iCtxDom Γ := fun c ↦ hx (Finset.mem_union_left _ (Finset.mem_union_right _ c))
    have hxM : x ∉ M.fv := fun c ↦ hx (Finset.mem_union_right _ c)
    exact ityping_rename_open hxΓ hxM hy (hbody x hxL)

/-! ### Normal Approximants and Tait Reducibility (`ityping_exists_normal`) -/

private inductive ATerm : Type where
  | bvar (k : ℕ) : ATerm
  | fvar (x : ℕ) : ATerm
  | abs (body : ATerm) : ATerm
  | app (l r : ATerm) : ATerm
  | bot : ATerm

private def aOpenRec (k x : ℕ) : ATerm → ATerm
  | .bvar j => if k = j then .fvar x else .bvar j
  | .fvar y => .fvar y
  | .abs b => .abs (aOpenRec (k + 1) x b)
  | .app l r => .app (aOpenRec k x l) (aOpenRec k x r)
  | .bot => .bot

private def aCloseRec (k x : ℕ) : ATerm → ATerm
  | .bvar j => .bvar j
  | .fvar y => if x = y then .bvar k else .fvar y
  | .abs b => .abs (aCloseRec (k + 1) x b)
  | .app l r => .app (aCloseRec k x l) (aCloseRec k x r)
  | .bot => .bot

private def aRename (x y : ℕ) : ATerm → ATerm
  | .bvar j => .bvar j
  | .fvar z => if x = z then .fvar y else .fvar z
  | .abs b => .abs (aRename x y b)
  | .app l r => .app (aRename x y l) (aRename x y r)
  | .bot => .bot

private def aFv : ATerm → Finset ℕ
  | .bvar _ => ∅
  | .fvar x => {x}
  | .abs b => aFv b
  | .app l r => aFv l ∪ aFv r
  | .bot => ∅

private def aJoin : ATerm → ATerm → ATerm
  | .bot, a => a
  | a, .bot => a
  | .bvar k, _ => .bvar k
  | .fvar x, _ => .fvar x
  | .abs b₁, .abs b₂ => .abs (aJoin b₁ b₂)
  | .abs b₁, _ => .abs b₁
  | .app l₁ r₁, .app l₂ r₂ => .app (aJoin l₁ l₂) (aJoin r₁ r₂)
  | .app l₁ r₁, _ => .app l₁ r₁

private def fillBot : ATerm → LTerm
  | .bvar k => .bvar k
  | .fvar x => .fvar x
  | .abs b => .abs (fillBot b)
  | .app l r => .app (fillBot l) (fillBot r)
  | .bot => termI

private inductive ANorm : Bool → ATerm → Prop where
  | fvar (x : ℕ) : ANorm true (.fvar x)
  | app {l r : ATerm} (hl : ANorm true l) (hr : ANorm false r) : ANorm true (.app l r)
  | bot : ANorm false .bot
  | neu {a : ATerm} (h : ANorm true a) : ANorm false a
  | abs {b : ATerm} (L : Finset ℕ) (hb : ∀ x ∉ L, ANorm false (aOpenRec 0 x b)) :
      ANorm false (.abs b)

private inductive ApproxLe : ATerm → LTerm → Prop where
  | bot {M : LTerm} (hM : M.LC) : ApproxLe .bot M
  | fvar (x : ℕ) : ApproxLe (.fvar x) (.fvar x)
  | abs {b : ATerm} {M : LTerm} (L : Finset ℕ)
      (hb : ∀ x ∉ L, ApproxLe (aOpenRec 0 x b) (M ^ fvar x)) :
      ApproxLe (.abs b) (.abs M)
  | app {l r : ATerm} {M N : LTerm} (hl : ApproxLe l M) (hr : ApproxLe r N) :
      ApproxLe (.app l r) (.app M N)

private inductive ACompat : ATerm → ATerm → Prop where
  | botL (a : ATerm) : ACompat .bot a
  | botR (a : ATerm) : ACompat a .bot
  | bvar (k : ℕ) : ACompat (.bvar k) (.bvar k)
  | fvar (x : ℕ) : ACompat (.fvar x) (.fvar x)
  | abs {b₁ b₂ : ATerm} (h : ACompat b₁ b₂) : ACompat (.abs b₁) (.abs b₂)
  | app {l₁ r₁ l₂ r₂ : ATerm} (hl : ACompat l₁ l₂) (hr : ACompat r₁ r₂) :
      ACompat (.app l₁ r₁) (.app l₂ r₂)

private inductive ApproxOrd : ATerm → ATerm → Prop where
  | bot (a : ATerm) : ApproxOrd .bot a
  | fvar (x : ℕ) : ApproxOrd (.fvar x) (.fvar x)
  | abs {b₁ b₂ : ATerm} (L : Finset ℕ)
      (hb : ∀ x ∉ L, ApproxOrd (aOpenRec 0 x b₁) (aOpenRec 0 x b₂)) :
      ApproxOrd (.abs b₁) (.abs b₂)
  | app {l₁ r₁ l₂ r₂ : ATerm} (hl : ApproxOrd l₁ l₂) (hr : ApproxOrd r₁ r₂) :
      ApproxOrd (.app l₁ r₁) (.app l₂ r₂)

private inductive ATyping : ICtx → ATerm → ITy → Prop where
  | var {Γ : ICtx} {x : ℕ} {φs : List ITy} {φ : ITy}
      (hlu : Γ.lookup x = some φs) (hφ : φ ∈ φs) :
      ATyping Γ (.fvar x) φ
  | abs {Γ : ICtx} {b : ATerm} {φs : List ITy} {ψ : ITy} (L : Finset ℕ)
      (hbody : ∀ x ∉ L, ATyping ((x, φs) :: Γ) (aOpenRec 0 x b) ψ) :
      ATyping Γ (.abs b) (ITy.arrow φs ψ)
  | app {Γ : ICtx} {l r : ATerm} {φs : List ITy} {ψ : ITy}
      (hl : ATyping Γ l (ITy.arrow φs ψ)) (hr : ∀ φ ∈ φs, ATyping Γ r φ) :
      ATyping Γ (.app l r) ψ

private lemma fillBot_aOpenRec (k x : ℕ) (a : ATerm) :
    fillBot (aOpenRec k x a) = (fillBot a)⟦k ↝ fvar x⟧ := by
  induction a generalizing k with
  | bvar j => simp only [aOpenRec, fillBot, openRec_bvar]; split_ifs <;> rfl
  | fvar y => rfl
  | abs b ih => simp only [aOpenRec, fillBot, openRec_abs, ih]
  | app l r ihl ihr => simp only [aOpenRec, fillBot, openRec_app, ihl, ihr]
  | bot => simp only [aOpenRec, fillBot, open_lc k _ _ termI_lc]

private lemma aNorm_fillBot :
    ∀ {flag : Bool} {a : ATerm}, ANorm flag a →
      (fillBot a).LC ∧ IsNormal (fillBot a) ∧ (flag = true → ∀ b, fillBot a ≠ Term.abs b) := by
  intro flag a h
  induction h with
  | fvar x =>
    refine ⟨LC.fvar x, (fun ⟨_, hs⟩ ↦ by cases hs with | base hb => cases hb),
      fun _ _ h ↦ by cases h⟩
  | app hl hr ihl ihr =>
    refine ⟨LC.app ihl.1 ihr.1, ?_, fun _ _ h ↦ by cases h⟩
    rintro ⟨N, hs⟩
    cases hs with
    | base hb =>
      have hβ : ∀ {P Q : LTerm}, Beta P Q → ∀ l r, P = Term.app l r → ∃ b, l = Term.abs b := by
        intro P Q hP l r heq; cases hP with | beta => cases heq; exact ⟨_, rfl⟩
      obtain ⟨b, hb'⟩ := hβ hb _ _ rfl
      exact ihl.2.2 rfl b hb'
    | appL _ hr' => exact ihr.2.1 ⟨_, hr'⟩
    | appR _ hl' => exact ihl.2.1 ⟨_, hl'⟩
  | bot =>
    refine ⟨termI_lc, ?_, fun h ↦ by cases h⟩
    rintro ⟨N, hs⟩
    cases hs with
    | base hb => cases hb
    | abs L hL =>
      obtain ⟨x, hx⟩ := HasFresh.fresh_exists L
      have hsx := hL x hx
      simp only [open', openRec_bvar, ↓reduceIte] at hsx
      cases hsx with | base hb => cases hb
  | neu _ ih => exact ⟨ih.1, ih.2.1, fun h ↦ by cases h⟩
  | @abs b L _ ih =>
    refine ⟨LC.abs L _ fun x hx ↦ by simpa [open', fillBot_aOpenRec] using (ih x hx).1, ?_,
      fun h ↦ by cases h⟩
    rintro ⟨N, hs⟩
    cases hs with
    | base hb => cases hb
    | abs L' hL' =>
      obtain ⟨x, hx⟩ := HasFresh.fresh_exists (L ∪ L')
      have hst := hL' x (fun c ↦ hx (Finset.mem_union_right _ c))
      rw [open', ← fillBot_aOpenRec] at hst
      exact (ih x (fun c ↦ hx (Finset.mem_union_left _ c))).2.1 ⟨_, hst⟩

private lemma aTyping_fillBot {Γ : ICtx} {a : ATerm} {φ : ITy} (h : ATyping Γ a φ)
    (hnorm : ANorm false a) : ITyping Γ (fillBot a) φ := by
  induction h with
  | var hlu hφ => exact ITyping.var hlu hφ
  | abs L _ ih =>
    cases hnorm with
    | neu hneu => cases hneu
    | abs L' hL' =>
      refine ITyping.abs (L ∪ L') fun x hx ↦ ?_
      rw [open', ← fillBot_aOpenRec]
      exact ih x (fun c ↦ hx (Finset.mem_union_left _ c))
        (hL' x (fun c ↦ hx (Finset.mem_union_right _ c)))
  | app _ _ ihl ihr =>
    cases hnorm with
    | neu hneu =>
      cases hneu with
      | app hl_n hr_n =>
        exact ITyping.app (ihl (ANorm.neu hl_n)) (aNorm_fillBot hr_n).1 fun φ hφ ↦ ihr φ hφ hr_n

private lemma aTyping_weaken {Γ Δ : ICtx} {a : ATerm} {φ : ITy}
    (hsub : SubICtx Γ Δ) (h : ATyping Γ a φ) : ATyping Δ a φ := by
  induction h generalizing Δ with
  | var hlu hφ =>
    obtain ⟨ψs, hlu', hψ⟩ := hsub _ _ ⟨_, hlu, hφ⟩
    exact ATyping.var hlu' hψ
  | abs L _ ih => exact ATyping.abs L fun x hx ↦ ih x hx (subICtx_cons_cons x _ hsub)
  | app _ _ ihl ihr => exact ATyping.app (ihl hsub) fun φ hφ ↦ ihr φ hφ hsub

private lemma aTyping_mono {Γ : ICtx} {a₁ a₂ : ATerm} {φ : ITy}
    (h : ATyping Γ a₁ φ) (hord : ApproxOrd a₁ a₂) : ATyping Γ a₂ φ := by
  induction h generalizing a₂ with
  | var hlu hφ => cases hord; exact ATyping.var hlu hφ
  | abs L _ ih =>
    cases hord with
    | abs L' hL' =>
      refine ATyping.abs (L ∪ L') fun x hx ↦ ?_
      exact ih x (fun c ↦ hx (Finset.mem_union_left _ c))
        (hL' x (fun c ↦ hx (Finset.mem_union_right _ c)))
  | app _ _ ihl ihr =>
    cases hord with
    | app hl hr => exact ATyping.app (ihl hl) fun φ hφ ↦ ihr φ hφ hr

private lemma approxLe_of_betaStep {flag : Bool} {a : ATerm} {M M' : LTerm}
    (hnorm : ANorm flag a) (hle : ApproxLe a M) (hstep : BetaStep M M') : ApproxLe a M' := by
  induction hle generalizing flag M' with
  | bot _ => exact ApproxLe.bot (betaStep_lc_right hstep)
  | fvar x => cases hstep with | base hb => cases hb
  | abs L _ ih =>
    cases hnorm with
    | neu hneu => cases hneu
    | abs L' hL' =>
      cases hstep with
      | base hb => cases hb
      | abs L'' hM' =>
        refine ApproxLe.abs (L ∪ L' ∪ L'') fun x hx ↦ ?_
        exact ih x (fun c ↦ hx (Finset.mem_union_left _ (Finset.mem_union_left _ c)))
          (hL' x (fun c ↦ hx (Finset.mem_union_left _ (Finset.mem_union_right _ c))))
          (hM' x (fun c ↦ hx (Finset.mem_union_right _ c)))
  | @app l r M N hl hr ihl ihr =>
    have hlr : ANorm true l ∧ ANorm false r := by
      cases hnorm with
      | app h1 h2 => exact ⟨h1, h2⟩
      | neu hneu => cases hneu with | app h1 h2 => exact ⟨h1, h2⟩
    cases hstep with
    | base hb =>
      cases hb with
      | beta => cases hl <;> cases hlr.1
    | appR _ hM' => exact ApproxLe.app (ihl hlr.1 hM') hr
    | appL _ hN' => exact ApproxLe.app hl (ihr hlr.2 hN')

private lemma approxLe_of_betaSteps {flag : Bool} {a : ATerm} {M M' : LTerm}
    (hnorm : ANorm flag a) (hle : ApproxLe a M) (hsteps : BetaSteps M M') : ApproxLe a M' := by
  induction hsteps with
  | refl => exact hle
  | tail _ step ih => exact approxLe_of_betaStep hnorm ih step

private lemma aOpenRec_aJoin {a₁ a₂ : ATerm} (hc : ACompat a₁ a₂) (k x : ℕ) :
    aOpenRec k x (aJoin a₁ a₂) = aJoin (aOpenRec k x a₁) (aOpenRec k x a₂) := by
  induction hc generalizing k with
  | botL a => cases a <;> rfl
  | botR a =>
    cases a with
    | bvar j => simp only [aJoin, aOpenRec]; split_ifs <;> rfl
    | _ => rfl
  | bvar j => simp only [aJoin, aOpenRec]; split_ifs <;> rfl
  | fvar _ => rfl
  | abs _ ih => simp only [aJoin, aOpenRec, ih]
  | app _ _ ihl ihr => simp only [aJoin, aOpenRec, ihl, ihr]

private lemma aCompat_of_aOpenRec {a₁ a₂ : ATerm} {k x : ℕ}
    (hx₁ : x ∉ aFv a₁) (hx₂ : x ∉ aFv a₂)
    (hc : ACompat (aOpenRec k x a₁) (aOpenRec k x a₂)) : ACompat a₁ a₂ := by
  induction a₁ generalizing a₂ k with
  | bot => exact ACompat.botL a₂
  | bvar i =>
    cases a₂ with
    | bot => exact ACompat.botR _
    | bvar j =>
      simp only [aOpenRec] at hc
      by_cases hi : k = i
      · subst hi
        by_cases hj : k = j
        · subst hj; exact ACompat.bvar k
        · simp only [↓reduceIte, hj] at hc; cases hc
      · by_cases hj : k = j
        · subst hj; simp only [↓reduceIte, hi] at hc; cases hc
        · simp only [↓reduceIte, hi, hj] at hc; cases hc; exact ACompat.bvar i
    | fvar y =>
      simp only [aFv, Finset.mem_singleton] at hx₂
      simp only [aOpenRec] at hc
      split_ifs at hc
      · cases hc; exact absurd rfl hx₂
      · cases hc
    | abs _ => simp only [aOpenRec] at hc; split_ifs at hc <;> cases hc
    | app _ _ => simp only [aOpenRec] at hc; split_ifs at hc <;> cases hc
  | fvar y =>
    simp only [aFv, Finset.mem_singleton] at hx₁
    cases a₂ with
    | bot => exact ACompat.botR _
    | bvar j =>
      simp only [aOpenRec] at hc
      split_ifs at hc
      · cases hc; exact absurd rfl hx₁
      · cases hc
    | fvar _ => simp only [aOpenRec] at hc; cases hc; exact ACompat.fvar y
    | abs _ => simp only [aOpenRec] at hc; cases hc
    | app _ _ => simp only [aOpenRec] at hc; cases hc
  | abs _ ih =>
    cases a₂ with
    | bot => exact ACompat.botR _
    | bvar _ => simp only [aOpenRec] at hc; split_ifs at hc <;> cases hc
    | fvar _ => cases hc
    | abs _ => simp only [aOpenRec] at hc; cases hc with | abs h => exact ACompat.abs (ih hx₁ hx₂ h)
    | app _ _ => cases hc
  | app _ _ ihl ihr =>
    simp only [aFv, Finset.mem_union, not_or] at hx₁
    cases a₂ with
    | bot => exact ACompat.botR _
    | bvar _ => simp only [aOpenRec] at hc; split_ifs at hc <;> cases hc
    | fvar _ => cases hc
    | abs _ => cases hc
    | app _ _ =>
      simp only [aFv, Finset.mem_union, not_or] at hx₂
      simp only [aOpenRec] at hc
      cases hc with | app hl hr => exact ACompat.app (ihl hx₁.1 hx₂.1 hl) (ihr hx₁.2 hx₂.2 hr)

private lemma aCompat_of_approxLe {a₁ a₂ : ATerm} {M : LTerm}
    (h1 : ApproxLe a₁ M) (h2 : ApproxLe a₂ M) : ACompat a₁ a₂ := by
  induction h1 generalizing a₂ with
  | bot _ => exact ACompat.botL a₂
  | fvar x => cases h2 <;> first | exact ACompat.botR _ | exact ACompat.fvar x
  | @abs b₁ _ L₁ _ ih =>
    cases h2 with
    | bot => exact ACompat.botR _
    | @abs b₂ _ L₂ hb₂ =>
      obtain ⟨x, hx⟩ := HasFresh.fresh_exists (L₁ ∪ L₂ ∪ aFv b₁ ∪ aFv b₂)
      exact ACompat.abs (aCompat_of_aOpenRec
        (fun c ↦ hx (Finset.mem_union_left _ (Finset.mem_union_right _ c)))
        (fun c ↦ hx (Finset.mem_union_right _ c))
        (ih x (fun c ↦ hx (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ c))))
          (hb₂ x (fun c ↦ hx (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ c)))))))
  | app _ _ ihl ihr =>
    cases h2 with
    | bot => exact ACompat.botR _
    | app hl₂ hr₂ => exact ACompat.app (ihl hl₂) (ihr hr₂)

private lemma approxLe_aJoin {a₁ a₂ : ATerm} {M : LTerm}
    (h1 : ApproxLe a₁ M) (h2 : ApproxLe a₂ M) : ApproxLe (aJoin a₁ a₂) M := by
  induction h1 generalizing a₂ with
  | bot _ => cases a₂ <;> exact h2
  | fvar x => cases h2 <;> exact ApproxLe.fvar x
  | @abs b₁ _ L₁ hb₁ ih =>
    cases h2 with
    | bot => exact ApproxLe.abs L₁ hb₁
    | @abs b₂ _ L₂ hb₂ =>
      cases aCompat_of_approxLe (ApproxLe.abs L₁ hb₁) (ApproxLe.abs L₂ hb₂) with
      | abs hcb =>
        refine ApproxLe.abs (L₁ ∪ L₂) fun x hx ↦ ?_
        rw [aOpenRec_aJoin hcb]
        exact ih x (fun c ↦ hx (Finset.mem_union_left _ c))
          (hb₂ x (fun c ↦ hx (Finset.mem_union_right _ c)))
  | app hl₁ hr₁ ihl ihr =>
    cases h2 with
    | bot => exact ApproxLe.app hl₁ hr₁
    | app hl₂ hr₂ => exact ApproxLe.app (ihl hl₂) (ihr hr₂)

private lemma aNorm_aJoin {a₁ a₂ : ATerm} {M : LTerm}
    (h1 : ApproxLe a₁ M) (h2 : ApproxLe a₂ M) :
    ∀ {f₁ f₂ : Bool}, ANorm f₁ a₁ → ANorm f₂ a₂ → ANorm (f₁ || f₂) (aJoin a₁ a₂) := by
  induction h1 generalizing a₂ with
  | bot _ =>
    intro _ _ hn1 hn2
    cases hn1 with
    | bot => simpa [aJoin] using hn2
    | neu h => cases h
  | fvar x =>
    intro f₁ f₂ hn1 hn2
    cases h2 with
    | bot =>
      cases hn2 with
      | bot => simpa [aJoin] using hn1
      | neu h => cases h
    | fvar => cases f₁ <;> cases f₂ <;> first | exact ANorm.fvar x | exact ANorm.neu (ANorm.fvar x)
  | @abs b₁ _ L₁ hb₁ ih =>
    intro _ _ hn1 hn2
    cases hn1 with
    | neu h => cases h
    | abs Ln₁ hLn₁ =>
      cases h2 with
      | bot =>
        cases hn2 with
        | bot => exact ANorm.abs Ln₁ hLn₁
        | neu h => cases h
      | @abs b₂ _ L₂ hb₂ =>
        cases hn2 with
        | neu h => cases h
        | abs Ln₂ hLn₂ =>
          cases aCompat_of_approxLe (ApproxLe.abs L₁ hb₁) (ApproxLe.abs L₂ hb₂) with
          | abs hcb =>
            refine ANorm.abs (L₁ ∪ L₂ ∪ Ln₁ ∪ Ln₂) fun x hx ↦ ?_
            rw [aOpenRec_aJoin hcb]
            exact ih x
              (fun c ↦ hx (Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_union_left _ c))))
              (hb₂ x (fun c ↦ hx (Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_union_right _ c)))))
              (hLn₁ x (fun c ↦ hx (Finset.mem_union_left _ (Finset.mem_union_right _ c))))
              (hLn₂ x (fun c ↦ hx (Finset.mem_union_right _ c)))
  | @app l₁ r₁ _ _ hl₁ hr₁ ihl ihr =>
    intro f₁ f₂ hn1 hn2
    have hlr₁ : ANorm true l₁ ∧ ANorm false r₁ := by
      cases hn1 with
      | app h1 h2 => exact ⟨h1, h2⟩
      | neu h => cases h with | app h1 h2 => exact ⟨h1, h2⟩
    cases h2 with
    | bot =>
      cases hn2 with
      | bot => simpa [aJoin] using hn1
      | neu h => cases h
    | @app l₂ r₂ _ _ hl₂ hr₂ =>
      have hlr₂ : ANorm true l₂ ∧ ANorm false r₂ := by
        cases hn2 with
        | app h1 h2 => exact ⟨h1, h2⟩
        | neu h => cases h with | app h1 h2 => exact ⟨h1, h2⟩
      have hjoin := ANorm.app (ihl hl₂ hlr₁.1 hlr₂.1) (ihr hr₂ hlr₁.2 hlr₂.2)
      cases f₁ <;> cases f₂ <;> first | exact hjoin | exact ANorm.neu hjoin

private lemma approxOrd_refl {a : ATerm} {M : LTerm} (h : ApproxLe a M) : ApproxOrd a a := by
  induction h with
  | bot _ => exact ApproxOrd.bot _
  | fvar x => exact ApproxOrd.fvar x
  | abs L _ ih => exact ApproxOrd.abs L ih
  | app _ _ ihl ihr => exact ApproxOrd.app ihl ihr

private lemma approxOrd_aJoin_left {a₁ a₂ : ATerm} {M : LTerm}
    (h1 : ApproxLe a₁ M) (h2 : ApproxLe a₂ M) : ApproxOrd a₁ (aJoin a₁ a₂) := by
  induction h1 generalizing a₂ with
  | bot _ => exact ApproxOrd.bot _
  | fvar x => cases h2 <;> exact ApproxOrd.fvar x
  | @abs b₁ _ L₁ hb₁ ih =>
    cases h2 with
    | bot => exact approxOrd_refl (ApproxLe.abs L₁ hb₁)
    | @abs b₂ _ L₂ hb₂ =>
      cases aCompat_of_approxLe (ApproxLe.abs L₁ hb₁) (ApproxLe.abs L₂ hb₂) with
      | abs hcb =>
        refine ApproxOrd.abs (L₁ ∪ L₂) fun x hx ↦ ?_
        rw [aOpenRec_aJoin hcb]
        exact ih x (fun c ↦ hx (Finset.mem_union_left _ c))
          (hb₂ x (fun c ↦ hx (Finset.mem_union_right _ c)))
  | app hl₁ hr₁ ihl ihr =>
    cases h2 with
    | bot => exact approxOrd_refl (ApproxLe.app hl₁ hr₁)
    | app hl₂ hr₂ => exact ApproxOrd.app (ihl hl₂) (ihr hr₂)

private lemma approxOrd_aJoin_right {a₁ a₂ : ATerm} {M : LTerm}
    (h1 : ApproxLe a₁ M) (h2 : ApproxLe a₂ M) : ApproxOrd a₂ (aJoin a₁ a₂) := by
  induction h1 generalizing a₂ with
  | bot _ => cases a₂ <;> exact approxOrd_refl h2
  | fvar x => cases h2 <;> first | exact ApproxOrd.bot _ | exact ApproxOrd.fvar x
  | @abs b₁ _ L₁ hb₁ ih =>
    cases h2 with
    | bot => exact ApproxOrd.bot _
    | @abs b₂ _ L₂ hb₂ =>
      cases aCompat_of_approxLe (ApproxLe.abs L₁ hb₁) (ApproxLe.abs L₂ hb₂) with
      | abs hcb =>
        refine ApproxOrd.abs (L₁ ∪ L₂) fun x hx ↦ ?_
        rw [aOpenRec_aJoin hcb]
        exact ih x (fun c ↦ hx (Finset.mem_union_left _ c))
          (hb₂ x (fun c ↦ hx (Finset.mem_union_right _ c)))
  | app hl₁ hr₁ ihl ihr =>
    cases h2 with
    | bot => exact ApproxOrd.bot _
    | app hl₂ hr₂ => exact ApproxOrd.app (ihl hl₂) (ihr hr₂)

private lemma aFv_aOpenRec_subset (c : ATerm) (m z : ℕ) : aFv (aOpenRec m z c) ⊆ aFv c ∪ {z} := by
  induction c generalizing m with
  | bvar _ => simp only [aOpenRec]; split_ifs <;> simp [aFv]
  | fvar _ => simp [aOpenRec, aFv]
  | abs _ ih => exact ih (m + 1)
  | app _ _ ihl ihr =>
    simp only [aOpenRec, aFv]
    intro u hu
    rcases Finset.mem_union.mp hu with h' | h'
    · rcases Finset.mem_union.mp (ihl m h') with h'' | h''
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ h'')
      · exact Finset.mem_union_right _ h''
    · rcases Finset.mem_union.mp (ihr m h') with h'' | h''
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ h'')
      · exact Finset.mem_union_right _ h''
  | bot => simp [aOpenRec, aFv]

private lemma aOpenRec_comm (c : ATerm) (z x j m : ℕ) (hjm : j ≠ m) :
    aOpenRec j z (aOpenRec m x c) = aOpenRec m x (aOpenRec j z c) := by
  induction c generalizing j m with
  | bvar i =>
    simp only [aOpenRec]
    by_cases h1 : m = i
    · subst h1; simp [aOpenRec, hjm]
    · by_cases h2 : j = i
      · subst h2; simp [aOpenRec, h1]
      · simp [aOpenRec, h1, h2]
  | fvar _ => rfl
  | abs _ ih => simp only [aOpenRec, ih (j + 1) (m + 1) (by omega)]
  | app _ _ ihl ihr => simp only [aOpenRec, ihl j m hjm, ihr j m hjm]
  | bot => rfl

private lemma aOpenRec_inj {c₁ c₂ : ATerm} {m x : ℕ}
    (hx1 : x ∉ aFv c₁) (hx2 : x ∉ aFv c₂) (heq : aOpenRec m x c₁ = aOpenRec m x c₂) :
    c₁ = c₂ := by
  induction c₁ generalizing c₂ m with
  | bvar i =>
    cases c₂ with
    | bvar j =>
      simp only [aOpenRec] at heq
      by_cases hmi : m = i
      · subst hmi
        by_cases hmj : m = j
        · subst hmj; rfl
        · simp only [↓reduceIte, hmj] at heq; cases heq
      · by_cases hmj : m = j
        · subst hmj; simp only [↓reduceIte, hmi] at heq; cases heq
        · simp only [↓reduceIte, hmi, hmj] at heq; exact heq
    | fvar _ =>
      simp only [aFv, Finset.mem_singleton] at hx2
      simp only [aOpenRec] at heq; split_ifs at heq
      · injection heq with hw; exact absurd hw hx2
    | abs _ => simp only [aOpenRec] at heq; split_ifs at heq
    | app _ _ => simp only [aOpenRec] at heq; split_ifs at heq
    | bot => simp only [aOpenRec] at heq; split_ifs at heq
  | fvar _ =>
    simp only [aFv, Finset.mem_singleton] at hx1
    cases c₂ with
    | bvar _ =>
      simp only [aOpenRec] at heq; split_ifs at heq
      · injection heq with hw; exact absurd hw.symm hx1
    | fvar _ => exact heq
    | abs _ => cases heq
    | app _ _ => cases heq
    | bot => cases heq
  | abs _ ih =>
    cases c₂ with
    | bvar _ => simp only [aOpenRec] at heq; split_ifs at heq
    | abs d₂ => simp only [aOpenRec] at heq; injection heq with h'; rw [ih (c₂ := d₂) hx1 hx2 h']
    | _ => cases heq
  | app _ _ ihl ihr =>
    simp only [aFv, Finset.mem_union, not_or] at hx1
    cases c₂ with
    | bvar _ => simp only [aOpenRec] at heq; split_ifs at heq
    | app l₂ r₂ =>
      simp only [aFv, Finset.mem_union, not_or] at hx2
      simp only [aOpenRec] at heq; injection heq with hl hr
      rw [ihl (c₂ := l₂) hx1.1 hx2.1 hl, ihr (c₂ := r₂) hx1.2 hx2.2 hr]
    | _ => cases heq
  | bot =>
    cases c₂ with
    | bvar _ => simp only [aOpenRec] at heq; split_ifs at heq
    | bot => rfl
    | _ => cases heq

private lemma approxLe_aOpenRec_id {a : ATerm} {M : LTerm} (h : ApproxLe a M) :
    ∀ k z, aOpenRec k z a = a := by
  induction h with
  | bot _ => intros; rfl
  | fvar _ => intros; rfl
  | @abs b _ L _ ih =>
    intro k z
    simp only [aOpenRec]; congr 1
    obtain ⟨x, hx⟩ := HasFresh.fresh_exists (L ∪ {z} ∪ aFv b)
    have hxL : x ∉ L := fun c ↦ hx (Finset.mem_union_left _ (Finset.mem_union_left _ c))
    have hxz : x ≠ z := fun c ↦
      hx (Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [c])))
    have hxb : x ∉ aFv b := fun c ↦ hx (Finset.mem_union_right _ c)
    have h1 := ih x hxL (k + 1) z
    rw [aOpenRec_comm b z x (k + 1) 0 (by omega)] at h1
    have hxopen : x ∉ aFv (aOpenRec (k + 1) z b) := fun hc ↦ by
      rcases Finset.mem_union.mp (aFv_aOpenRec_subset b (k + 1) z hc) with h' | h'
      · exact hxb h'
      · exact hxz (Finset.mem_singleton.mp h')
    exact aOpenRec_inj hxopen hxb h1
  | app _ _ ihl ihr => intro k z; simp only [aOpenRec, ihl k z, ihr k z]

private lemma aRename_aOpenRec (x y k z : ℕ) (hzx : z ≠ x) (a : ATerm) :
    aRename x y (aOpenRec k z a) = aOpenRec k z (aRename x y a) := by
  induction a generalizing k with
  | bvar _ =>
    simp only [aOpenRec, aRename]; split_ifs
    · simp only [aRename, Ne.symm hzx, ↓reduceIte]
    · rfl
  | fvar _ => simp only [aOpenRec, aRename]; split_ifs <;> rfl
  | abs _ ih => simp only [aOpenRec, aRename, ih]
  | app _ _ ihl ihr => simp only [aOpenRec, aRename, ihl, ihr]
  | bot => rfl

private lemma aOpenRec_aCloseRec_eq_aRename {k x y : ℕ} {a : ATerm}
    (hlc : ∀ j ≥ k, ∀ z, aOpenRec j z a = a) :
    aOpenRec k y (aCloseRec k x a) = aRename x y a := by
  induction a generalizing k with
  | bvar j =>
    have hlt : j < k := by
      by_contra hge
      have h := hlc j (Nat.le_of_not_lt hge) 0
      simp only [aOpenRec, ↓reduceIte] at h; cases h
    simp only [aCloseRec, aOpenRec, aRename, Nat.ne_of_gt hlt, ↓reduceIte]
  | fvar _ =>
    simp only [aCloseRec, aRename]; split_ifs
    · simp [aOpenRec]
    · rfl
  | abs _ ih =>
    simp only [aCloseRec, aOpenRec, aRename]; congr 1
    refine ih fun j hj z ↦ ?_
    have h := hlc (j - 1) (by omega) z
    have heq : j - 1 + 1 = j := by omega
    simp only [aOpenRec, heq] at h; injection h
  | app _ _ ihl ihr =>
    simp only [aCloseRec, aOpenRec, aRename]; congr 1
    · exact ihl fun j hj z ↦ by have h := hlc j hj z; simp only [aOpenRec] at h; injection h
    · exact ihr fun j hj z ↦ by have h := hlc j hj z; simp only [aOpenRec] at h; injection h
  | bot => rfl

private lemma aNorm_rename {flag : Bool} {a : ATerm} (h : ANorm flag a) (x y : ℕ) :
    ANorm flag (aRename x y a) := by
  induction h with
  | fvar _ => simp only [aRename]; split_ifs <;> exact ANorm.fvar _
  | app _ _ ihl ihr => exact ANorm.app ihl ihr
  | bot => exact ANorm.bot
  | neu _ ih => exact ANorm.neu ih
  | abs L _ ih =>
    refine ANorm.abs (L ∪ {x}) fun z hz ↦ ?_
    rw [← aRename_aOpenRec x y 0 z (fun c ↦ hz (Finset.mem_union_right _ (by simp [c])))]
    exact ih z (fun c ↦ hz (Finset.mem_union_left _ c))

private lemma approxLe_rename {a : ATerm} {M : LTerm} (h : ApproxLe a M) (x y : ℕ) :
    ApproxLe (aRename x y a) (M[x := fvar y]) := by
  induction h with
  | bot hM => exact ApproxLe.bot (subst_lc hM (LC.fvar y))
  | fvar _ => simp only [aRename, subst_fvar]; split_ifs <;> exact ApproxLe.fvar _
  | abs L _ ih =>
    simp only [aRename, subst_abs]
    refine ApproxLe.abs (L ∪ {x}) fun z hz ↦ ?_
    have hzx : z ≠ x := fun c ↦ hz (Finset.mem_union_right _ (by simp [c]))
    rw [← aRename_aOpenRec x y 0 z hzx]
    have hsub := ih z (fun c ↦ hz (Finset.mem_union_left _ c))
    rw [subst_open _ _ _ _ (LC.fvar y), subst_fvar] at hsub
    simpa only [Ne.symm hzx, ↓reduceIte] using hsub
  | app _ _ ihl ihr => exact ApproxLe.app ihl ihr

private lemma aTyping_rename {Γ : ICtx} {x y : ℕ} {φs : List ITy} {a : ATerm} {ψ : ITy}
    (_hyΓ : y ∉ iCtxDom Γ) (hya : y ∉ aFv a) (h : ATyping ((x, φs) :: Γ) a ψ) :
    ATyping ((y, φs) :: Γ) (aRename x y a) ψ := by
  by_cases hxy : x = y
  · subst hxy
    have hid : ∀ c : ATerm, aRename x x c = c := by
      intro c; induction c with
      | bvar _ => rfl
      | fvar _ => simp only [aRename]; split_ifs with hw <;> simp [hw]
      | abs _ ih => simp [aRename, ih]
      | app _ _ ihl ihr => simp [aRename, ihl, ihr]
      | bot => rfl
    rwa [hid]
  · have hgen : ∀ {Δ : ICtx} {c : ATerm} {θ : ITy}, ATyping Δ c θ →
        ∀ {Δ' : ICtx},
          (∀ w α, w ∈ aFv c → HasAssump Δ w α →
            HasAssump Δ' (if x = w then y else w) α) →
          ATyping Δ' (aRename x y c) θ := by
      intro Δ c θ hc
      induction hc with
      | @var Δ w ψs θ hlu hθ =>
        intro Δ' hmap
        obtain ⟨χs, hlu', hχ⟩ := hmap w θ (by simp [aFv]) ⟨ψs, hlu, hθ⟩
        simp only [aRename]; split_ifs at hlu' ⊢ <;> exact ATyping.var hlu' hχ
      | @abs Δ b χs θ L _ ih =>
        intro Δ' hmap
        refine ATyping.abs (L ∪ {x, y}) fun z hz ↦ ?_
        have hzL : z ∉ L := fun c ↦ hz (Finset.mem_union_left _ c)
        have hzx : z ≠ x := fun c ↦ hz (Finset.mem_union_right _ (by simp [c]))
        have hzy : z ≠ y := fun c ↦ hz (Finset.mem_union_right _ (by simp [c]))
        rw [← aRename_aOpenRec x y 0 z hzx]
        refine ih z hzL fun w α hw ⟨ψs, hlu, hα⟩ ↦ ?_
        by_cases hwz : w = z
        · subst hwz
          simp only [List.lookup_cons_self, Option.some.injEq] at hlu
          subst hlu; simp only [Ne.symm hzx, ↓reduceIte]; exact ⟨χs, by simp, hα⟩
        · have hbeq : (w == z) = false := beq_false_of_ne hwz
          simp only [List.lookup_cons, hbeq] at hlu
          have hwb : w ∈ aFv b := by
            rcases Finset.mem_union.mp (aFv_aOpenRec_subset b 0 z hw) with h' | h'
            · exact h'
            · exact absurd (Finset.mem_singleton.mp h') hwz
          obtain ⟨θs, hlu', hθ'⟩ := hmap w α hwb ⟨ψs, hlu, hα⟩
          have hne_z : (if x = w then y else w) ≠ z := by
            split_ifs <;> first | exact Ne.symm hzy | exact hwz
          exact ⟨θs, by simp [List.lookup_cons, beq_false_of_ne hne_z, hlu'], hθ'⟩
      | app _ _ ihl ihr =>
        intro Δ' hmap
        refine ATyping.app (ihl fun w α hw ↦ hmap w α (Finset.mem_union_left _ hw))
          fun φ hφ ↦ ihr φ hφ fun w α hw ↦ hmap w α (Finset.mem_union_right _ hw)
    refine hgen h fun w α hwa ⟨ψs, hlu, hα⟩ ↦ ?_
    by_cases hxw : x = w
    · subst hxw
      simp only [List.lookup_cons_self, Option.some.injEq] at hlu
      subst hlu; simp only [↓reduceIte]; exact ⟨φs, by simp, hα⟩
    · have hwy : w ≠ y := fun c ↦ hya (c ▸ hwa)
      simp only [List.lookup_cons, beq_false_of_ne (Ne.symm hxw)] at hlu
      simp only [hxw, ↓reduceIte]
      exact ⟨ψs, by simp [List.lookup_cons, beq_false_of_ne hwy, hlu], hα⟩

private lemma approxLe_lc_right {a : ATerm} {M : LTerm} (h : ApproxLe a M) : M.LC := by
  induction h with
  | bot hM => exact hM
  | fvar x => exact LC.fvar x
  | abs L _ ih => exact LC.abs L _ ih
  | app _ _ ihl ihr => exact LC.app ihl ihr

private lemma betaSteps_abs_close {x : ℕ} {M N : LTerm} (h : BetaSteps M N) :
    BetaSteps (M ^* x).abs (N ^* x).abs := by
  induction h with
  | refl => exact .refl
  | tail _ step ih => exact ih.tail (FullBeta.step_abs_close step)

private def Red : ITy → ICtx → LTerm → Prop
  | .atom a, Γ, M =>
      M.LC ∧ ∃ t u, BetaSteps M t ∧ ANorm false u ∧ ApproxLe u t ∧ ATyping Γ u (.atom a)
  | .arrow φs ψ, Γ, M =>
      M.LC ∧
      (∃ t u, BetaSteps M t ∧ ANorm false u ∧ ApproxLe u t ∧ ATyping Γ u (.arrow φs ψ)) ∧
      ∀ Δ, SubICtx Γ Δ → ∀ N, N.LC → (∀ φ ∈ φs, Red φ Δ N) → Red ψ Δ (.app M N)

private lemma red_approx {φ : ITy} {Γ : ICtx} {M : LTerm} (h : Red φ Γ M) :
    ∃ t u, BetaSteps M t ∧ ANorm false u ∧ ApproxLe u t ∧ ATyping Γ u φ := by
  cases φ with
  | atom _ => unfold Red at h; exact h.2
  | arrow _ _ => unfold Red at h; exact h.2.1

private lemma red_weaken {φ : ITy} {Γ Δ : ICtx} {M : LTerm} (hsub : SubICtx Γ Δ)
    (h : Red φ Γ M) : Red φ Δ M := by
  cases φ with
  | atom _ =>
    unfold Red at h ⊢
    obtain ⟨hlc, t, u, hst, hn, hle, hty⟩ := h
    exact ⟨hlc, t, u, hst, hn, hle, aTyping_weaken hsub hty⟩
  | arrow _ _ =>
    unfold Red at h ⊢
    obtain ⟨hlc, ⟨t, u, hst, hn, hle, hty⟩, happ⟩ := h
    exact ⟨hlc, ⟨t, u, hst, hn, hle, aTyping_weaken hsub hty⟩,
      fun Θ hsub' N hN hred ↦ happ Θ (subICtx_trans hsub hsub') N hN hred⟩

private lemma red_of_betaStep {φ : ITy} {Γ : ICtx} {M M' : LTerm}
    (hM : M.LC) (hstep : BetaStep M M') (h : Red φ Γ M') : Red φ Γ M := by
  cases φ with
  | atom _ =>
    unfold Red at h ⊢
    obtain ⟨_, t, u, hst, hn, hle, hty⟩ := h
    exact ⟨hM, t, u, Relation.ReflTransGen.head hstep hst, hn, hle, hty⟩
  | arrow _ _ =>
    unfold Red at h ⊢
    obtain ⟨_, ⟨t, u, hst, hn, hle, hty⟩, happ⟩ := h
    exact ⟨hM, ⟨t, u, Relation.ReflTransGen.head hstep hst, hn, hle, hty⟩,
      fun Δ hsub N hN hred ↦
        red_of_betaStep (LC.app hM hN) (Xi.appR hN hstep) (happ Δ hsub N hN hred)⟩

private lemma exists_common_approx {φs : List ITy} {Γ : ICtx} {N : LTerm}
    (hN : N.LC) (hred : ∀ φ ∈ φs, Red φ Γ N) :
    ∃ t u, BetaSteps N t ∧ ANorm false u ∧ ApproxLe u t ∧ ∀ φ ∈ φs, ATyping Γ u φ := by
  induction φs with
  | nil => exact ⟨N, .bot, .refl, ANorm.bot, ApproxLe.bot hN, fun _ h ↦ nomatch h⟩
  | cons φ φs ih =>
    obtain ⟨t₁, u₁, hst₁, hn₁, hle₁, hty₁⟩ := red_approx (hred φ List.mem_cons_self)
    obtain ⟨t₂, u₂, hst₂, hn₂, hle₂, hty₂⟩ := ih fun ψ hψ ↦ hred ψ (List.mem_cons_of_mem _ hψ)
    obtain ⟨t₃, h13, h23⟩ := confluent_fullBeta (Var := ℕ) hst₁ hst₂
    have hle₁' := approxLe_of_betaSteps hn₁ hle₁ h13
    have hle₂' := approxLe_of_betaSteps hn₂ hle₂ h23
    refine ⟨t₃, aJoin u₁ u₂, hst₁.trans h13, aNorm_aJoin hle₁' hle₂' hn₁ hn₂,
      approxLe_aJoin hle₁' hle₂', fun ψ hψ ↦ ?_⟩
    rcases List.mem_cons.mp hψ with rfl | hmem
    · exact aTyping_mono hty₁ (approxOrd_aJoin_left hle₁' hle₂')
    · exact aTyping_mono (hty₂ ψ hmem) (approxOrd_aJoin_right hle₁' hle₂')

private lemma red_of_neutral :
    ∀ {φ : ITy} {Γ : ICtx} {M t : LTerm} {u : ATerm},
      M.LC → BetaSteps M t → ANorm true u → ApproxLe u t → ATyping Γ u φ → Red φ Γ M
  | .atom _, _, _, t, u, hM, hst, hn, hle, hty => by
    unfold Red; exact ⟨hM, t, u, hst, ANorm.neu hn, hle, hty⟩
  | .arrow φs ψ, _, M, t, u, hM, hst, hn, hle, hty => by
    unfold Red
    refine ⟨hM, ⟨t, u, hst, ANorm.neu hn, hle, hty⟩, fun Δ hsub N hN hred ↦ ?_⟩
    obtain ⟨tN, uN, hstN, hnN, hleN, htyN⟩ := exists_common_approx hN hred
    have hsteps : BetaSteps (.app M N) (.app t tN) :=
      (FullBeta.redex_app_l_cong hst hN).trans
        (FullBeta.redex_app_r_cong hstN (approxLe_lc_right hle))
    exact red_of_neutral (LC.app hM hN) hsteps (ANorm.app hn hnN) (ApproxLe.app hle hleN)
      (ATyping.app (aTyping_weaken hsub hty) htyN)

private lemma fundamental_red {Γ : ICtx} {M : LTerm} {φ : ITy} (h : ITyping Γ M φ) :
    ∀ {Δ : ICtx} {σ : ℕ → LTerm},
      (∀ x, (σ x).LC) →
      (∀ x ψ, HasAssump Γ x ψ → Red ψ Δ (σ x)) →
      Red φ Δ (psubst σ M) := by
  induction h with
  | var hlu hφ => intro _ _ _ hσ; exact hσ _ _ ⟨_, hlu, hφ⟩
  | @abs Γ M φs ψ L hbody ih =>
    intro Δ σ hσ_lc hσ
    have hM_lc : (psubst σ M).abs.LC :=
      psubst_lc hσ_lc (ITyping.abs L hbody).lc
    have happrox : ∃ t u, BetaSteps (psubst σ M).abs t ∧
        ANorm false u ∧ ApproxLe u t ∧ ATyping Δ u (.arrow φs ψ) := by
      obtain ⟨y, hy⟩ := HasFresh.fresh_exists (L ∪ iCtxDom Δ ∪ M.fv ∪ (psubst σ M).fv)
      have hyL : y ∉ L := fun c ↦ hy (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ c)))
      have hyΔ : y ∉ iCtxDom Δ := fun c ↦ hy (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ c)))
      have hyM : y ∉ M.fv := fun c ↦ hy (Finset.mem_union_left _ (Finset.mem_union_right _ c))
      have hyσM : y ∉ (psubst σ M).fv := fun c ↦ hy (Finset.mem_union_right _ c)
      have hσ'_lc : ∀ x, (Function.update σ y (fvar y) x).LC := fun x ↦ by
        by_cases hxy : x = y
        · subst hxy; simp [LC.fvar]
        · simp [hxy, hσ_lc x]
      have hred_y := ih y hyL (Δ := (y, φs) :: Δ) (σ := Function.update σ y (fvar y)) hσ'_lc
        fun x θ ⟨θs, hlu, hθ⟩ ↦ by
          by_cases hxy : x = y
          · subst hxy
            simp only [List.lookup_cons_self, Option.some.injEq] at hlu
            subst hlu; simp only [Function.update_self]
            exact red_of_neutral (LC.fvar x) .refl (ANorm.fvar x) (ApproxLe.fvar x)
              (ATyping.var (by simp) hθ)
          · simp only [List.lookup_cons, beq_false_of_ne hxy] at hlu
            rw [Function.update_of_ne hxy]
            exact red_weaken (subICtx_cons_fresh hyΔ φs) (hσ x θ ⟨θs, hlu, hθ⟩)
      rw [psubst_update_open hσ_lc (LC.fvar y) hyM] at hred_y
      obtain ⟨t₀, u₀, hst₀, hn₀, hle₀, hty₀⟩ := red_approx hred_y
      have hst_abs : BetaSteps (psubst σ M).abs (t₀ ^* y).abs := by
        have h1 := betaSteps_abs_close (x := y) hst₀
        rwa [← open_close_var y (psubst σ M) hyσM] at h1
      have hopen_t₀ : ∀ z, (t₀ ^* y) ^ fvar z = t₀[y := fvar z] := fun z ↦
        close_open_to_subst t₀ (fvar z) y (approxLe_lc_right hle₀) (LC.fvar z)
      have hopen_u₀ : ∀ z, aOpenRec 0 z (aCloseRec 0 y u₀) = aRename y z u₀ := fun z ↦
        aOpenRec_aCloseRec_eq_aRename fun j _ w ↦ approxLe_aOpenRec_id hle₀ j w
      refine ⟨(t₀ ^* y).abs, .abs (aCloseRec 0 y u₀), hst_abs, ?_, ?_, ?_⟩
      · exact ANorm.abs ∅ fun z _ ↦ by rw [hopen_u₀ z]; exact aNorm_rename hn₀ y z
      · exact ApproxLe.abs ∅ fun z _ ↦ by
          rw [hopen_u₀ z, hopen_t₀ z]; exact approxLe_rename hle₀ y z
      · exact ATyping.abs (iCtxDom Δ ∪ aFv u₀) fun z hz ↦ by
          rw [hopen_u₀ z]
          exact aTyping_rename (fun c ↦ hz (Finset.mem_union_left _ c))
            (fun c ↦ hz (Finset.mem_union_right _ c)) hty₀
    unfold Red
    refine ⟨hM_lc, happrox, fun Δ' hsub N hN hredN ↦ ?_⟩
    have hstep : BetaStep (.app (psubst σ M).abs N) ((psubst σ M) ^ N) :=
      Xi.base (Beta.beta hM_lc hN)
    refine red_of_betaStep (LC.app hM_lc hN) hstep ?_
    obtain ⟨y, hy⟩ := HasFresh.fresh_exists (L ∪ M.fv)
    have hyL : y ∉ L := fun c ↦ hy (Finset.mem_union_left _ c)
    have hyM : y ∉ M.fv := fun c ↦ hy (Finset.mem_union_right _ c)
    have hσ'_lc : ∀ x, (Function.update σ y N x).LC := fun x ↦ by
      by_cases hxy : x = y
      · subst hxy; simp [hN]
      · simp [hxy, hσ_lc x]
    have hred_y := ih y hyL (Δ := Δ') (σ := Function.update σ y N) hσ'_lc
      fun x θ ⟨θs, hlu, hθ⟩ ↦ by
        by_cases hxy : x = y
        · subst hxy
          simp only [List.lookup_cons_self, Option.some.injEq] at hlu
          subst hlu; simp only [Function.update_self]; exact hredN θ hθ
        · simp only [List.lookup_cons, beq_false_of_ne hxy] at hlu
          rw [Function.update_of_ne hxy]
          exact red_weaken hsub (hσ x θ ⟨θs, hlu, hθ⟩)
    rwa [psubst_update_open hσ_lc hN hyM] at hred_y
  | app _ hN_lc _ ihM ihN =>
    intro Δ σ hσ_lc hσ
    have hM := ihM hσ_lc hσ
    unfold Red at hM
    exact hM.2.2 Δ (subICtx_refl Δ) _ (psubst_lc hσ_lc hN_lc)
      fun φ hφ ↦ ihN φ hφ hσ_lc hσ

/-- Every inhabited intersection type in Bakel's system (`n ≥ 0`) has a `β`-normal inhabitant. -/
theorem ityping_exists_normal {M : LTerm} {φ : ITy} (h : ITyping [] M φ) :
    ∃ N : LTerm, IsNormal N ∧ ITyping [] N φ := by
  have hred := fundamental_red h (Δ := []) (σ := fvar) (fun _ ↦ LC.fvar _)
    fun _ _ ⟨_, hlu, _⟩ ↦ by cases hlu
  obtain ⟨_, u, _, hn, _, hty⟩ := red_approx hred
  exact ⟨fillBot u, (aNorm_fillBot hn).2.1, aTyping_fillBot hty hn⟩


theorem ityping_multiApp_fvar_inv {Γ : ICtx} {x : ℕ} {args : List LTerm} {ψ : ITy}
    (h : ITyping Γ ((fvar x).multiApp args) ψ) :
    ∃ φss : List (List ITy), ∃ hlen : φss.length = args.length,
      HasAssump Γ x (iArrList φss ψ) ∧
      ∀ (i : ℕ) (hi : i < args.length), ∀ φ ∈ φss[i]'(hlen.symm ▸ hi), ITyping Γ args[i] φ := by
  induction args using List.reverseRecOn generalizing ψ with
  | nil =>
    cases h with
    | var hlu hφ => exact ⟨[], rfl, ⟨_, hlu, hφ⟩, fun _ hi ↦ by simp at hi⟩
  | append_singleton args a ih =>
    rw [multiApp_tail] at h
    cases h with
    | @app _ _ _ φs _ hM _ ha =>
      obtain ⟨φss, hlen, hx, hargs⟩ := ih hM
      refine ⟨φss ++ [φs], by simp [hlen], ?_, ?_⟩
      · have harr : ∀ (l : List (List ITy)) (α : List ITy) (β : ITy),
            iArrList (l ++ [α]) β = iArrList l (ITy.arrow α β) := by
          intro l α β; induction l with
          | nil => rfl
          | cons _ _ ihl => simp [iArrList, ihl]
        rwa [harr]
      · intro i hi φ hφ
        by_cases hlt : i < args.length
        · have hlt' : i < φss.length := hlen.symm ▸ hlt
          rw [List.getElem_append_left hlt]
          rw [List.getElem_append_left hlt'] at hφ
          exact hargs i hlt φ hφ
        · have heq : i = args.length := by simp at hi; omega
          subst heq
          simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
            List.getElem_cons_zero]
          have hge : φss.length ≤ args.length := hlen.le
          rw [List.getElem_append_right hge] at hφ
          simp only [hlen, Nat.sub_self, List.getElem_cons_zero] at hφ
          exact ha φ hφ

private lemma betaStep_of_subst_fvar {x y : ℕ} :
    ∀ {A B : LTerm}, A.LC → BetaStep (A[x := fvar y]) B → ∃ A', BetaStep A A' := by
  intro A B hLC
  induction hLC generalizing B with
  | fvar z =>
    intro hstep
    simp only [subst_fvar] at hstep
    split_ifs at hstep <;> cases hstep with | base hb => cases hb
  | abs L body _ ih =>
    intro hstep
    simp only [subst_abs] at hstep
    cases hstep with
    | base hb => cases hb
    | abs L' hL' =>
      obtain ⟨z, hz⟩ := HasFresh.fresh_exists (L ∪ L' ∪ body.fv ∪ {x, y})
      have hzL : z ∉ L := fun c ↦ hz (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ c)))
      have hzL' : z ∉ L' := fun c ↦ hz (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ c)))
      have hzfv : z ∉ body.fv := fun c ↦ hz (Finset.mem_union_left _ (Finset.mem_union_right _ c))
      have hzx : z ≠ x := fun c ↦ hz (Finset.mem_union_right _ (by simp [c]))
      have hstz := hL' z hzL'
      have hsub : (body[x := fvar y]) ^ fvar z = (body ^ fvar z)[x := fvar y] := by
        rw [subst_open _ _ _ _ (LC.fvar y), subst_fvar]
        simp only [Ne.symm hzx, ↓reduceIte]
      rw [hsub] at hstz
      obtain ⟨C, hC⟩ := ih z hzL hstz
      have hcl : BetaStep ((body ^ fvar z) ^* z).abs (C ^* z).abs :=
        FullBeta.step_abs_close (x := z) hC
      rw [← open_close_var z body hzfv] at hcl
      exact ⟨_, hcl⟩
  | @app l r hl hr ihl ihr =>
    intro hstep
    simp only [subst_app] at hstep
    cases hstep with
    | base hb =>
      have hβ : ∀ {P Q : LTerm}, Beta P Q → ∀ u v, P = Term.app u v → ∃ b, u = Term.abs b := by
        intro P Q hP u v heq; cases hP with | beta => cases heq; exact ⟨_, rfl⟩
      obtain ⟨b₀, hb₀⟩ := hβ hb _ _ rfl
      cases l with
      | bvar _ => cases hl
      | fvar z =>
        simp only [subst_fvar] at hb₀
        split_ifs at hb₀
      | app _ _ => simp only [subst_app] at hb₀; cases hb₀
      | abs l₀ => exact ⟨l₀ ^ r, Xi.base (Beta.beta hl hr)⟩
    | appR _ hl' =>
      obtain ⟨l', hl''⟩ := ihl hl'
      exact ⟨.app l' r, Xi.appR hr hl''⟩
    | appL _ hr' =>
      obtain ⟨r', hr''⟩ := ihr hr'
      exact ⟨.app l r', Xi.appL hl hr''⟩

theorem isNormal_open_fvar {M : LTerm} (hLC : M.abs.LC) (hnorm : IsNormal M.abs) (y : ℕ) :
    IsNormal (M ^ fvar y) := by
  cases hLC with
  | abs L _ hL =>
    obtain ⟨x, hx⟩ := HasFresh.fresh_exists (L ∪ M.fv)
    have hxL : x ∉ L := fun c ↦ hx (Finset.mem_union_left _ c)
    have hxfv : x ∉ M.fv := fun c ↦ hx (Finset.mem_union_right _ c)
    have hnormx : IsNormal (M ^ fvar x) := hnorm.open_abs hxfv
    have hLCx : (M ^ fvar x).LC := hL x hxL
    rw [subst_intro x (fvar y) M hxfv]
    rintro ⟨B, hstep⟩
    exact hnormx (betaStep_of_subst_fvar hLCx hstep)


end Papers.arxiv_2602_02091
