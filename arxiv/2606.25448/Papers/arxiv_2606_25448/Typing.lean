module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Niederhauser, Aart Middeldorp,
   "Towards an HRS Category in TermCOMP", arXiv:2606.25448, https://arxiv.org/abs/2606.25448.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Relation.Defs
public import Cslib.Languages.LambdaCalculus.LocallyNameless.Untyped.FullBeta
public import Cslib.Languages.LambdaCalculus.LocallyNameless.Untyped.FullEta
public import Papers.arxiv_2606_25448.Syntax

import Cslib.Foundations.Relation.Termination
import Cslib.Languages.LambdaCalculus.LocallyNameless.Stlc.StrongNorm

/-! # Typing, Full β/η-Reduction, Subterms, Contexts, and Simultaneous Substitutions

This module defines Church-style typing `HasType`, full $\beta$- and $\eta$-reduction
(`FullBetaStep`, `FullEtaStep`), spine subterms (`Subterm`, `ProperSubterm`), capturing
single-hole contexts (`Ctx`), and finite simultaneous substitutions (`Subst`) for Section 2
(`sec:preliminaries`) of Niederhauser and Middeldorp, *Towards an HRS Category in TermCOMP*
(`arXiv:2606.25448`).

Strong normalization of `FullBetaStep` on well-typed terms is inherited from `Cslib`'s
`Stlc.strong_norm` via `HasType.to_cslib_typing`.

## Main definitions

* `HasType`: Church-style typing judgment for `TTerm` under a `Signature`.
* `FullBetaStep`, `FullEtaStep`: full $\beta$- and $\eta$-reduction on `TTerm`.
* `Subterm`, `ProperSubterm`: spine subterm relations $\trianglerighteq$ and $\vartriangleright$.
* `Ctx`, `Ctx.fill`: single-hole contexts allowing variable capture.
* `Subst`, `Subst.apply`: finite simultaneous capture-avoiding substitutions.

## Main results

* `HasType.unique`: uniqueness of simple types.
* `HasType.strong_norm`: strong normalization of `FullBetaStep` for well-typed terms.
* `HasType.fullBeta_preserves`, `HasType.fullEta_preserves`: subject reduction.
* `Ctx.fullBeta_steps`, `Ctx.hasType_replace`: context congruence and well-typed replacement.
* `Subst.apply_hasType`, `Subst.fullBeta_steps_l`, `Subst.fullEta_steps_l`: substitution
  typing and reduction congruence.
-/

public section

namespace Papers.arxiv_2606_25448

open Cslib.LambdaCalculus.LocallyNameless
open Cslib.LambdaCalculus.LocallyNameless.Untyped
open Cslib.LambdaCalculus.LocallyNameless.Stlc
open scoped Cslib.LambdaCalculus.LocallyNameless.Untyped.Term
open scoped Cslib.LambdaCalculus.LocallyNameless.Stlc
open scoped Cslib.LambdaCalculus.LocallyNameless.Context

universe u v w

/-! ### Church-Style Typing Judgment `HasType` -/

section HasType

variable {S : Type u} {F : Type v} {V : Type w}

/-- Church-style typing judgment $t : \tau$ for `TTerm` under signature `sig`. -/
inductive HasType (sig : Signature S F V) : TTerm S F V → Ty S → Prop
  /-- Free head $h \in \mathcal{F} \cup \mathcal{V}$. -/
  | fvar (h : F ⊕ V) : HasType sig (.fvar h) (sig.tyHead h)
  /-- Typed lambda abstraction $\lambda (x : \sigma). M : \sigma \to \tau$. -/
  | abs (σ τ : Ty S) (M : TTerm S F V) (L : Finset V) :
      (∀ x : V, sig.tyV x = σ → x ∉ L → HasType sig (M.open' (.fvar (.inr x))) τ) →
      HasType sig (.abs σ M) (σ ⤳ τ)
  /-- Application $M\,N : \tau$. -/
  | app {M N : TTerm S F V} {σ τ : Ty S} :
      HasType sig M (σ ⤳ τ) → HasType sig N σ → HasType sig (.app M N) τ

/-- Well-typed terms are locally closed. -/
theorem HasType.lc {sig : Signature S F V} {t : TTerm S F V} {τ : Ty S}
    (ht : HasType sig t τ) : t.LC := by
  induction ht with
  | fvar h => exact TTerm.lc_fvar h
  | abs σ _ _ L _ ih =>
    obtain ⟨x, hxτ, hxL⟩ := sig.exists_fresh_var σ L
    exact (TTerm.lcAt_open_iff (TTerm.lc_fvar (.inr x))).mp (ih x hxτ hxL)
  | app _ _ ihM ihN => exact (TTerm.lc_app_iff _ _).mpr ⟨ihM, ihN⟩

/-- Uniqueness of types in Church-style simply-typed $\lambda$-calculus. -/
theorem HasType.unique {sig : Signature S F V} {t : TTerm S F V} {τ₁ τ₂ : Ty S}
    (h₁ : HasType sig t τ₁) (h₂ : HasType sig t τ₂) : τ₁ = τ₂ := by
  induction h₁ generalizing τ₂ with
  | fvar _ =>
    cases h₂
    rfl
  | abs σ _ _ L₁ _ ih =>
    cases h₂ with
    | abs _ _ _ L₂ hb₂ =>
      classical
      obtain ⟨x, hxτ, hxL⟩ := sig.exists_fresh_var σ (L₁ ∪ L₂)
      have hx₁ : x ∉ L₁ := fun hm ↦ hxL (Finset.mem_union_left _ hm)
      have hx₂ : x ∉ L₂ := fun hm ↦ hxL (Finset.mem_union_right _ hm)
      rw [ih x hxτ hx₁ (hb₂ x hxτ hx₂)]
  | app _ _ ihM _ =>
    cases h₂ with
    | app hM₂ _ => exact (Ty.arrow.inj (ihM hM₂)).2

/-- Simultaneous well-typed substitution preserves `HasType`. -/
theorem HasType.psubst {sig : Signature S F V} {σ : V → TTerm S F V}
    (hσ : ∀ x, HasType sig (σ x) (sig.tyV x)) {t : TTerm S F V} {τ : Ty S}
    (ht : HasType sig t τ) : HasType sig (t.psubst σ) τ := by
  classical
  have hσlc : ∀ x, (σ x).LC := fun x ↦ (hσ x).lc
  induction ht generalizing σ with
  | fvar h =>
    cases h with
    | inl f => exact HasType.fvar (.inl f)
    | inr x => exact hσ x
  | abs α β M L _ ih =>
    refine HasType.abs α β (M.psubst σ) (L ∪ M.fvVars) fun x hxτ hxnot ↦ ?_
    have hxL : x ∉ L := fun hm ↦ hxnot (Finset.mem_union_left _ hm)
    have hxM : x ∉ M.fvVars := fun hm ↦ hxnot (Finset.mem_union_right _ hm)
    let σ' : V → TTerm S F V := fun y ↦ if y = x then .fvar (.inr x) else σ y
    have hσ' : ∀ y, HasType sig (σ' y) (sig.tyV y) := by
      intro y
      by_cases hyx : y = x
      · subst hyx; simpa [σ'] using HasType.fvar (sig := sig) (.inr y)
      · simpa [σ', hyx] using hσ y
    have hσ'lc : ∀ y, (σ' y).LC := fun y ↦ (hσ' y).lc
    have hstep := ih x hxτ hxL hσ' hσ'lc
    rw [TTerm.psubst_open_var σ' hσ'lc x (by simp [σ']) M] at hstep
    have hcongr : M.psubst σ' = M.psubst σ := by
      refine TTerm.psubst_congr fun y hy ↦ ?_
      have hne : y ≠ x := fun heq ↦ hxM (heq ▸ hy)
      simp [σ', hne]
    rwa [hcongr] at hstep
  | app _ _ ihM ihN =>
    exact HasType.app (ihM hσ hσlc) (ihN hσ hσlc)

/-- Single-variable well-typed substitution preserves `HasType`. -/
theorem HasType.substVar [DecidableEq V] {sig : Signature S F V} {t u : TTerm S F V}
    {x : V} {τ : Ty S} (ht : HasType sig t τ) (hu : HasType sig u (sig.tyV x)) :
    HasType sig (t.substVar x u) τ := by
  refine ht.psubst fun y ↦ ?_
  by_cases hyx : y = x
  · subst hyx; simpa using hu
  · simpa [hyx] using HasType.fvar (sig := sig) (.inr y)

/-- Abstraction inversion for `HasType`: opening with any fresh variable of type `σ` has type
`τ'`. -/
theorem HasType.abs_inv [DecidableEq V] {sig : Signature S F V} {σ τ : Ty S} {M : TTerm S F V}
    (ht : HasType sig (.abs σ M) τ) :
    ∃ τ', τ = (σ ⤳ τ') ∧
      ∀ x : V, sig.tyV x = σ → x ∉ M.fvVars → HasType sig (M.open' (.fvar (.inr x))) τ' := by
  cases ht with
  | abs _ τ' _ L hbody =>
    refine ⟨τ', rfl, fun x hxτ hxM ↦ ?_⟩
    obtain ⟨y, hyτ, hyL⟩ := sig.exists_fresh_var σ (L ∪ M.fvVars)
    have hyL' : y ∉ L := fun hm ↦ hyL (Finset.mem_union_left _ hm)
    have hyM : y ∉ M.fvVars := fun hm ↦ hyL (Finset.mem_union_right _ hm)
    have hsub := (hbody y hyτ hyL').substVar (x := y) (u := .fvar (.inr x))
      (by rw [hyτ, ← hxτ]; exact HasType.fvar (.inr x))
    rwa [← TTerm.open_eq_substVar_open y hyM] at hsub

/-- Abstraction introduction from a single fresh variable of type `σ`. -/
theorem HasType.abs_of_var [DecidableEq V] {sig : Signature S F V} {σ τ : Ty S} {M : TTerm S F V}
    {x : V} (hxτ : sig.tyV x = σ) (hxM : x ∉ M.fvVars)
    (hbody : HasType sig (M.open' (.fvar (.inr x))) τ) :
    HasType sig (.abs σ M) (σ ⤳ τ) := by
  refine HasType.abs σ τ M M.fvVars fun y hyτ _ ↦ ?_
  have hsub := hbody.substVar (x := x) (u := .fvar (.inr y))
    (by rw [hxτ, ← hyτ]; exact HasType.fvar (.inr y))
  rwa [← TTerm.open_eq_substVar_open x hxM] at hsub

/-- Opening a well-typed abstraction body with a term of the domain type preserves typing. -/
theorem HasType.open_of_abs {sig : Signature S F V} {M N : TTerm S F V} {σ τ : Ty S}
    (hM : HasType sig (.abs σ M) (σ ⤳ τ)) (hN : HasType sig N σ) :
    HasType sig (M.open' N) τ := by
  classical
  obtain ⟨τ', heq, hbody⟩ := hM.abs_inv
  cases (Ty.arrow.inj heq).2
  obtain ⟨x, hxτ, hxM⟩ := sig.exists_fresh_var σ M.fvVars
  have hsub := (hbody x hxτ hxM).substVar (x := x) (u := N) (by rwa [hxτ])
  rwa [← TTerm.open_eq_substVar_open x hxM] at hsub

/-- Closing a variable and abstracting over its type preserves typing. -/
theorem HasType.abs_close [DecidableEq F] [DecidableEq V] {sig : Signature S F V}
    {M : TTerm S F V} {x : V} {τ : Ty S} (hM : HasType sig M τ) :
    HasType sig (.abs (sig.tyV x) (M.close (.inr x))) (sig.tyV x ⤳ τ) := by
  refine HasType.abs_of_var (x := x) rfl ?_ ?_
  · rw [TTerm.fvVars_close_var]
    exact Finset.notMem_erase x M.fvVars
  · rwa [TTerm.close_open_var x hM.lc]

/-- Spine typing characterization for `multiApp`. -/
theorem HasType.multiApp_iff {sig : Signature S F V} {M : TTerm S F V}
    {args : List (TTerm S F V)} {τ : Ty S} :
    HasType sig (M.multiApp args) τ ↔
      ∃ σs : List (Ty S), HasType sig M (arrowList σs τ) ∧ List.Forall₂ (HasType sig) args σs := by
  induction args generalizing M with
  | nil =>
    constructor
    · intro h; exact ⟨[], h, .nil⟩
    · rintro ⟨σs, hM, hfa⟩; cases hfa; exact hM
  | cons a as ih =>
    constructor
    · intro h
      obtain ⟨σs, hMa, hfa⟩ := (ih (M := M.app a)).mp h
      cases hMa with
      | app hM ha => exact ⟨_ :: σs, hM, .cons ha hfa⟩
    · rintro ⟨σs, hM, hfa⟩
      cases hfa with
      | cons ha hfa' => exact (ih (M := M.app a)).mpr ⟨_, HasType.app hM ha, hfa'⟩

/-- Iterated abstraction typing characterization. -/
theorem HasType.absList_inv_types {sig : Signature S F V} {σs : List (Ty S)}
    {M : TTerm S F V} {τ : Ty S} (h : HasType sig (TTerm.absList σs M) τ) :
    ∃ τ', τ = arrowList σs τ' := by
  induction σs generalizing M τ with
  | nil => exact ⟨τ, rfl⟩
  | cons σ σs ih =>
    cases h with
    | abs _ β _ L hbody =>
      obtain ⟨x, hxτ, hxL⟩ := sig.exists_fresh_var σ L
      have hopen : ∀ k, (TTerm.absList σs M).openRec k (.fvar (.inr x)) =
          TTerm.absList σs (M.openRec (k + σs.length) (.fvar (.inr x))) := by
        clear hbody hxτ hxL ih
        induction σs with
        | nil => intro k; simp
        | cons _ σs' ih' =>
          intro k
          simp only [TTerm.absList_cons, TTerm.openRec_abs, ih' (k + 1), List.length_cons]
          have hadd : k + 1 + σs'.length = k + (σs'.length + 1) := by omega
          rw [hadd]
      have hb := hbody x hxτ hxL
      rw [TTerm.open'_eq_openRec, hopen 0] at hb
      obtain ⟨τ', rfl⟩ := ih hb
      exact ⟨τ', rfl⟩

/-! ### Bridge to `Cslib`'s `Stlc.Typing` and Strong Normalization -/

/-- Canonical `Cslib` typing context on a finite set of heads `K`. -/
noncomputable def sigContext (sig : Signature S F V)
    (K : Finset (F ⊕ V)) : Context (F ⊕ V) (Ty S) :=
  K.toList.map (fun h ↦ ⟨h, sig.tyHead h⟩)

private theorem sigContext_keys (sig : Signature S F V)
    (K : Finset (F ⊕ V)) : (sigContext sig K).keys = K.toList := by
  simp [sigContext, List.keys, Function.comp_def]

private theorem sigContext_nodupKeys (sig : Signature S F V)
    (K : Finset (F ⊕ V)) : (sigContext sig K)✓ := by
  change (sigContext sig K).NodupKeys
  rw [List.NodupKeys, sigContext_keys]
  exact K.nodup_toList

private theorem mem_sigContext_iff (sig : Signature S F V)
    (K : Finset (F ⊕ V)) (h : F ⊕ V) (σ : Ty S) :
    ⟨h, σ⟩ ∈ sigContext sig K ↔ h ∈ K ∧ σ = sig.tyHead h := by
  simp only [sigContext, List.mem_map, Finset.mem_toList]
  constructor
  · rintro ⟨h', hh', heq⟩; cases heq; exact ⟨hh', rfl⟩
  · rintro ⟨hh, rfl⟩; exact ⟨h, hh, rfl⟩

private theorem sigContext_dom [DecidableEq F] [DecidableEq V] (sig : Signature S F V)
    (K : Finset (F ⊕ V)) : Context.dom (sigContext sig K) = K := by
  ext h
  simp [Context.dom, sigContext_keys]

private theorem typing_of_fv_subset [DecidableEq F] [DecidableEq V]
    {Γ Δ : Context (F ⊕ V) (Ty S)} {t : Term (F ⊕ V)} {τ : Ty S}
    (ht : Γ ⊢ t ∶ τ) (hΔ : Δ✓)
    (hsub : ∀ h σ, h ∈ t.fv → ⟨h, σ⟩ ∈ Γ → ⟨h, σ⟩ ∈ Δ) :
    Δ ⊢ t ∶ τ := by
  induction ht generalizing Δ with
  | @var Γ' h σ _ hmem =>
    exact Stlc.Typing.var hΔ (hsub h σ (by simp) hmem)
  | @app Γ' M σ τ N _ _ ihM ihN =>
    refine Stlc.Typing.app (ihM hΔ fun h σ' hh hmem ↦ hsub h σ' (by simp [hh]) hmem)
      (ihN hΔ fun h σ' hh hmem ↦ hsub h σ' (by simp [hh]) hmem)
  | @abs σ Γ' M τ L _ ih =>
    refine Stlc.Typing.abs (L ∪ Context.dom Γ' ∪ Context.dom Δ ∪ M.fv) fun x hx ↦ ?_
    have hxL : x ∉ L := fun h ↦ hx (by simp only [Finset.mem_union]; left; left; left; exact h)
    have hxΓ : x ∉ Context.dom Γ' := fun h ↦
      hx (by simp only [Finset.mem_union]; left; left; right; exact h)
    have hxΔ : x ∉ Context.dom Δ := fun h ↦
      hx (by simp only [Finset.mem_union]; left; right; exact h)
    have hΔ' : (⟨x, σ⟩ :: Δ)✓ := by
      change (⟨x, σ⟩ :: Δ).NodupKeys
      rw [List.nodupKeys_cons]
      exact ⟨fun hm ↦ hxΔ (by simpa [Context.dom] using hm), hΔ⟩
    refine ih x hxL hΔ' fun h σ' hh hmem ↦ ?_
    rcases List.mem_cons.mp hmem with heq | hmemΓ
    · cases heq; exact List.mem_cons_self
    · have hne : h ≠ x := by
        rintro rfl
        exact hxΓ (by
          simp only [Context.dom, List.mem_toFinset]
          exact List.mem_keys_of_mem hmemΓ)
      have hhM : h ∈ M.fv := by
        change h ∈ (M⟦0 ↝ Term.fvar x⟧).fv at hh
        rcases Term.open_preserve_not_fvar 0 M (Term.fvar x) with heq | heq
        · rw [heq] at hh
          simp only [Finset.mem_union, Term.fv, Finset.mem_singleton] at hh
          exact hh.resolve_right hne
        · rw [heq] at hh; exact hh
      exact List.mem_cons_of_mem _ (hsub h σ' hhM hmemΓ)

/-- Erasing a well-typed `TTerm` yields a `Cslib` `Stlc.Typing` derivation. -/
theorem HasType.to_cslib_typing [DecidableEq F] [DecidableEq V] {sig : Signature S F V}
    {t : TTerm S F V} {τ : Ty S} (ht : HasType sig t τ) :
    Stlc.Typing (sigContext sig t.fv) t.erase τ := by
  have : Infinite (F ⊕ V) := sig.infinite_head
  induction ht with
  | fvar h =>
    exact Stlc.Typing.var (sigContext_nodupKeys sig _)
      ((mem_sigContext_iff ..).mpr ⟨by simp, rfl⟩)
  | app _ _ ihM ihN =>
    refine Stlc.Typing.app
      (typing_of_fv_subset ihM (sigContext_nodupKeys sig _) fun h σ _ hm ↦ ?_)
      (typing_of_fv_subset ihN (sigContext_nodupKeys sig _) fun h σ _ hm ↦ ?_)
    · rw [mem_sigContext_iff] at hm ⊢
      exact ⟨Finset.mem_union_left _ hm.1, hm.2⟩
    · rw [mem_sigContext_iff] at hm ⊢
      exact ⟨Finset.mem_union_right _ hm.1, hm.2⟩
  | abs σ τ M L _ ih =>
    obtain ⟨x, hxτ, hxnot⟩ := sig.exists_fresh_var σ (L ∪ M.fvVars)
    have hxL : x ∉ L := fun hm ↦ hxnot (Finset.mem_union_left _ hm)
    have hxM : Sum.inr x ∉ M.fv := by
      rw [← TTerm.mem_fvVars_iff]
      exact fun hm ↦ hxnot (Finset.mem_union_right _ hm)
    have hbody := ih x hxτ hxL
    rw [TTerm.erase_open, TTerm.erase_fvar] at hbody
    let Γ := sigContext sig M.fv
    have hokx : (⟨Sum.inr x, σ⟩ :: Γ)✓ := by
      change (⟨Sum.inr x, σ⟩ :: Γ).NodupKeys
      rw [List.nodupKeys_cons]
      exact ⟨fun hm ↦ hxM (by rw [← sigContext_dom sig M.fv]; simpa [Context.dom] using hm),
        sigContext_nodupKeys sig M.fv⟩
    have hbody' : ⟨Sum.inr x, σ⟩ :: Γ ⊢ Term.open' M.erase (Term.fvar (Sum.inr x)) ∶ τ := by
      refine typing_of_fv_subset hbody hokx fun h σ' hh hm ↦ ?_
      rw [mem_sigContext_iff] at hm
      rcases hm with ⟨_, rfl⟩
      by_cases hhx : h = Sum.inr x
      · subst hhx; simp [hxτ]
      · have hhM : h ∈ M.fv := by
          rw [← TTerm.fv_erase]
          change h ∈ (M.erase⟦0 ↝ Term.fvar (Sum.inr x)⟧).fv at hh
          rcases Term.open_preserve_not_fvar 0 M.erase (Term.fvar (Sum.inr x)) with heq | heq
          · rw [heq] at hh
            simp only [Finset.mem_union, Term.fv, Finset.mem_singleton] at hh
            exact hh.resolve_right hhx
          · rw [heq] at hh; exact hh
        exact List.mem_cons_of_mem _ ((mem_sigContext_iff ..).mpr ⟨hhM, rfl⟩)
    refine Stlc.Typing.abs (M.fv ∪ {.inr x}) fun h hh ↦ ?_
    have hhM : h ∉ M.fv := fun hm ↦ hh (Finset.mem_union_left _ hm)
    have hhx : h ≠ Sum.inr x := fun heq ↦ hh (Finset.mem_union_right _ (by simp [heq]))
    have hok2 : (⟨Sum.inr x, σ⟩ :: ⟨h, σ⟩ :: Γ)✓ := by
      change (⟨Sum.inr x, σ⟩ :: ⟨h, σ⟩ :: Γ).NodupKeys
      rw [List.nodupKeys_cons, List.nodupKeys_cons]
      refine ⟨fun hm ↦ ?_, fun hm ↦ hhM ?_, sigContext_nodupKeys sig M.fv⟩
      · simp only [List.keys_cons, List.mem_cons] at hm
        rcases hm with heq | hm
        · exact hhx heq.symm
        · exact hxM (by rw [← sigContext_dom sig M.fv]; simpa [Context.dom] using hm)
      · rw [← sigContext_dom sig M.fv]; simpa [Context.dom] using hm
    have hwk : ⟨Sum.inr x, σ⟩ :: ⟨h, σ⟩ :: Γ ⊢ Term.open' M.erase (Term.fvar (Sum.inr x)) ∶ τ := by
      refine typing_of_fv_subset hbody' hok2 fun _ _ _ hk ↦ ?_
      rcases List.mem_cons.mp hk with heq | hkΓ
      · exact heq ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hkΓ)
    have hvar : ⟨h, σ⟩ :: Γ ⊢ Term.fvar h ∶ σ := by
      refine Stlc.Typing.var ?_ List.mem_cons_self
      change (⟨h, σ⟩ :: Γ).NodupKeys
      rw [List.nodupKeys_cons]
      exact ⟨fun hm ↦ hhM (by rw [← sigContext_dom sig M.fv]; simpa [Context.dom] using hm),
        sigContext_nodupKeys sig M.fv⟩
    have hsub := Stlc.Typing.typing_subst_head hwk hvar
    have hxMe : Sum.inr x ∉ M.erase.fv := by rwa [TTerm.fv_erase]
    rwa [← Term.subst_intro (Sum.inr x) (Term.fvar h) M.erase hxMe] at hsub

end HasType

/-! ### Full β- and η-Reduction on `TTerm` -/

section Reduction

variable {S : Type u} {F : Type v} {V : Type w}

/-- Single-step full $\beta$-reduction on Church-style locally nameless `TTerm`s. -/
inductive FullBetaStep : TTerm S F V → TTerm S F V → Prop
  /-- Top-level $\beta$-redex $(\lambda (x : \sigma). M)\,N \to_\beta M[x := N]$. -/
  | beta (σ : Ty S) (M N : TTerm S F V) :
      (TTerm.abs σ M).LC → N.LC → FullBetaStep (.app (.abs σ M) N) (M.open' N)
  /-- Reduction in the function position of an application. -/
  | appL {M M' N : TTerm S F V} : FullBetaStep M M' → N.LC → FullBetaStep (.app M N) (.app M' N)
  /-- Reduction in the argument position of an application. -/
  | appR {M N N' : TTerm S F V} : M.LC → FullBetaStep N N' → FullBetaStep (.app M N) (.app M N')
  /-- Reduction under a lambda abstraction. -/
  | abs (σ : Ty S) {M M' : TTerm S F V} (L : Finset V) :
      (∀ x : V, x ∉ L → FullBetaStep (M.open' (.fvar (.inr x))) (M'.open' (.fvar (.inr x)))) →
      FullBetaStep (.abs σ M) (.abs σ M')

/-- Single-step full $\eta$-reduction on Church-style locally nameless `TTerm`s. -/
inductive FullEtaStep : TTerm S F V → TTerm S F V → Prop
  /-- Top-level $\eta$-redex $\lambda (x : \sigma). M\,x \to_\eta M$ ($x \notin \mathrm{FV}(M)$). -/
  | eta (σ : Ty S) (M : TTerm S F V) :
      M.LC → FullEtaStep (.abs σ (.app M (.bvar 0))) M
  /-- Reduction in the function position of an application. -/
  | appL {M M' N : TTerm S F V} : FullEtaStep M M' → N.LC → FullEtaStep (.app M N) (.app M' N)
  /-- Reduction in the argument position of an application. -/
  | appR {M N N' : TTerm S F V} : M.LC → FullEtaStep N N' → FullEtaStep (.app M N) (.app M N')
  /-- Reduction under a lambda abstraction. -/
  | abs (σ : Ty S) {M M' : TTerm S F V} (L : Finset V) :
      (∀ x : V, x ∉ L → FullEtaStep (M.open' (.fvar (.inr x))) (M'.open' (.fvar (.inr x)))) →
      FullEtaStep (.abs σ M) (.abs σ M')

theorem FullBetaStep.lc_l [Infinite V] {M M' : TTerm S F V} (h : FullBetaStep M M') : M.LC := by
  induction h with
  | beta _ _ _ hM hN => exact (TTerm.lc_app_iff _ _).mpr ⟨hM, hN⟩
  | appL _ hN ih => exact (TTerm.lc_app_iff _ _).mpr ⟨ih, hN⟩
  | appR hM _ ih => exact (TTerm.lc_app_iff _ _).mpr ⟨hM, ih⟩
  | abs _ L _ ih =>
    obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset L
    exact (TTerm.lcAt_open_iff (TTerm.lc_fvar (.inr x))).mp (ih x hx)

theorem FullBetaStep.lc_r [Infinite V] {M M' : TTerm S F V} (h : FullBetaStep M M') : M'.LC := by
  induction h with
  | beta _ _ _ hM hN => exact (TTerm.lcAt_open_iff hN).mpr hM
  | appL _ hN ih => exact (TTerm.lc_app_iff _ _).mpr ⟨ih, hN⟩
  | appR hM _ ih => exact (TTerm.lc_app_iff _ _).mpr ⟨hM, ih⟩
  | abs _ L _ ih =>
    obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset L
    exact (TTerm.lcAt_open_iff (TTerm.lc_fvar (.inr x))).mp (ih x hx)

theorem FullEtaStep.lc_l [Infinite V] {M M' : TTerm S F V} (h : FullEtaStep M M') : M.LC := by
  induction h with
  | eta _ M hM => exact TTerm.lc_abs_app_bvar_zero hM
  | appL _ hN ih => exact (TTerm.lc_app_iff _ _).mpr ⟨ih, hN⟩
  | appR hM _ ih => exact (TTerm.lc_app_iff _ _).mpr ⟨hM, ih⟩
  | abs _ L _ ih =>
    obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset L
    exact (TTerm.lcAt_open_iff (TTerm.lc_fvar (.inr x))).mp (ih x hx)

theorem FullEtaStep.lc_r [Infinite V] {M M' : TTerm S F V} (h : FullEtaStep M M') : M'.LC := by
  induction h with
  | eta _ _ hM => exact hM
  | appL _ hN ih => exact (TTerm.lc_app_iff _ _).mpr ⟨ih, hN⟩
  | appR hM _ ih => exact (TTerm.lc_app_iff _ _).mpr ⟨hM, ih⟩
  | abs _ L _ ih =>
    obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset L
    exact (TTerm.lcAt_open_iff (TTerm.lc_fvar (.inr x))).mp (ih x hx)

/-- Simultaneous substitution of locally closed terms preserves `FullBetaStep`. -/
theorem FullBetaStep.psubst_l {σ : V → TTerm S F V} (hσ : ∀ x, (σ x).LC)
    {M M' : TTerm S F V} (h : FullBetaStep M M') :
    FullBetaStep (M.psubst σ) (M'.psubst σ) := by
  classical
  induction h generalizing σ with
  | beta τ M N hM hN =>
    rw [TTerm.psubst_open σ hσ M N]
    exact FullBetaStep.beta τ (M.psubst σ) (N.psubst σ)
      (TTerm.psubst_lc hσ hM) (TTerm.psubst_lc hσ hN)
  | appL _ hN ih => exact FullBetaStep.appL (ih hσ) (TTerm.psubst_lc hσ hN)
  | appR hM _ ih => exact FullBetaStep.appR (TTerm.psubst_lc hσ hM) (ih hσ)
  | @abs τ M M' L _ ih =>
    refine FullBetaStep.abs τ (L ∪ M.fvVars ∪ M'.fvVars) fun x hx ↦ ?_
    have hxL : x ∉ L := fun hm ↦ hx (by simp [hm])
    have hxM : x ∉ M.fvVars := fun hm ↦ hx (by simp [hm])
    have hxM' : x ∉ M'.fvVars := fun hm ↦ hx (by simp [hm])
    let σ' : V → TTerm S F V := fun y ↦ if y = x then .fvar (.inr x) else σ y
    have hσ' : ∀ y, (σ' y).LC := fun y ↦ by
      by_cases hyx : y = x
      · simp [σ', hyx, TTerm.lc_fvar]
      · simp [σ', hyx, hσ y]
    have hstep := ih x hxL hσ'
    rw [TTerm.psubst_open_var σ' hσ' x (by simp [σ']) M,
        TTerm.psubst_open_var σ' hσ' x (by simp [σ']) M'] at hstep
    have hcM : M.psubst σ' = M.psubst σ :=
      TTerm.psubst_congr fun y hy ↦ by simp [σ', show y ≠ x from fun heq ↦ hxM (heq ▸ hy)]
    have hcM' : M'.psubst σ' = M'.psubst σ :=
      TTerm.psubst_congr fun y hy ↦ by simp [σ', show y ≠ x from fun heq ↦ hxM' (heq ▸ hy)]
    rwa [hcM, hcM'] at hstep

/-- Simultaneous substitution of locally closed terms preserves `FullEtaStep`. -/
theorem FullEtaStep.psubst_l {σ : V → TTerm S F V} (hσ : ∀ x, (σ x).LC)
    {M M' : TTerm S F V} (h : FullEtaStep M M') :
    FullEtaStep (M.psubst σ) (M'.psubst σ) := by
  classical
  induction h generalizing σ with
  | eta τ M hM =>
    exact FullEtaStep.eta τ (M.psubst σ) (TTerm.psubst_lc hσ hM)
  | appL _ hN ih => exact FullEtaStep.appL (ih hσ) (TTerm.psubst_lc hσ hN)
  | appR hM _ ih => exact FullEtaStep.appR (TTerm.psubst_lc hσ hM) (ih hσ)
  | @abs τ M M' L _ ih =>
    refine FullEtaStep.abs τ (L ∪ M.fvVars ∪ M'.fvVars) fun x hx ↦ ?_
    have hxL : x ∉ L := fun hm ↦ hx (by simp [hm])
    have hxM : x ∉ M.fvVars := fun hm ↦ hx (by simp [hm])
    have hxM' : x ∉ M'.fvVars := fun hm ↦ hx (by simp [hm])
    let σ' : V → TTerm S F V := fun y ↦ if y = x then .fvar (.inr x) else σ y
    have hσ' : ∀ y, (σ' y).LC := fun y ↦ by
      by_cases hyx : y = x
      · simp [σ', hyx, TTerm.lc_fvar]
      · simp [σ', hyx, hσ y]
    have hstep := ih x hxL hσ'
    rw [TTerm.psubst_open_var σ' hσ' x (by simp [σ']) M,
        TTerm.psubst_open_var σ' hσ' x (by simp [σ']) M'] at hstep
    have hcM : M.psubst σ' = M.psubst σ :=
      TTerm.psubst_congr fun y hy ↦ by simp [σ', show y ≠ x from fun heq ↦ hxM (heq ▸ hy)]
    have hcM' : M'.psubst σ' = M'.psubst σ :=
      TTerm.psubst_congr fun y hy ↦ by simp [σ', show y ≠ x from fun heq ↦ hxM' (heq ▸ hy)]
    rwa [hcM, hcM'] at hstep

/-- Erasure maps `FullBetaStep` to `Cslib`'s `Untyped.Term.FullBeta`. -/
theorem FullBetaStep.to_erase [Infinite V] {M M' : TTerm S F V} (h : FullBetaStep M M') :
    M.erase ⭢βᶠ M'.erase := by
  classical
  have : Infinite (F ⊕ V) := Infinite.of_injective Sum.inr Sum.inr_injective
  induction h with
  | beta _ M N hM hN =>
    rw [TTerm.erase_app, TTerm.erase_abs, TTerm.erase_open]
    exact Term.Xi.base (Term.Beta.beta (TTerm.lc_erase_of_lc hM) (TTerm.lc_erase_of_lc hN))
  | appL _ hN ih => exact Term.Xi.appR (TTerm.lc_erase_of_lc hN) ih
  | appR hM _ ih => exact Term.Xi.appL (TTerm.lc_erase_of_lc hM) ih
  | @abs _ M M' L _ ih =>
    obtain ⟨x, hxnot⟩ := Infinite.exists_notMem_finset (L ∪ M.fvVars ∪ M'.fvVars)
    have hxL : x ∉ L := fun hm ↦ hxnot (by simp [hm])
    have hxM : Sum.inr x ∉ M.erase.fv := by
      rw [TTerm.fv_erase, ← TTerm.mem_fvVars_iff]; exact fun hm ↦ hxnot (by simp [hm])
    have hxM' : Sum.inr x ∉ M'.erase.fv := by
      rw [TTerm.fv_erase, ← TTerm.mem_fvVars_iff]; exact fun hm ↦ hxnot (by simp [hm])
    have hstep := ih x hxL
    rw [TTerm.erase_open, TTerm.erase_open, TTerm.erase_fvar] at hstep
    rw [TTerm.erase_abs, TTerm.erase_abs]
    rw [Term.open_close_var (.inr x) M.erase hxM, Term.open_close_var (.inr x) M'.erase hxM']
    exact Term.FullBeta.step_abs_close hstep

/-- Strong normalization of `FullBetaStep` for well-typed terms, inherited from `Cslib`'s
`Stlc.strong_norm` via type erasure. -/
theorem HasType.strong_norm {sig : Signature S F V} {t : TTerm S F V} {τ : Ty S}
    (ht : HasType sig t τ) : Relation.SN (@FullBetaStep S F V) t := by
  classical
  have : Infinite V := sig.infinite_var
  have : Infinite (F ⊕ V) := sig.infinite_head
  have hsn : Relation.SN (@Term.FullBeta (F ⊕ V)) t.erase :=
    Stlc.strong_norm ht.to_cslib_typing
  refine (Relation.SN.onFun_of_image (f := TTerm.erase) hsn).of_le ?_
  intro a b hab
  exact hab.to_erase

/-- Subject reduction for `FullBetaStep`. -/
theorem HasType.fullBeta_preserves {sig : Signature S F V} {M M' : TTerm S F V} {τ : Ty S}
    (ht : HasType sig M τ) (hstep : FullBetaStep M M') : HasType sig M' τ := by
  classical
  induction hstep generalizing τ with
  | beta _ _ _ _ _ =>
    cases ht with
    | app hM hN =>
      obtain ⟨_, heq, _⟩ := hM.abs_inv
      cases (Ty.arrow.inj heq).1
      exact hM.open_of_abs hN
  | appL _ _ ih =>
    cases ht with
    | app hM hN => exact HasType.app (ih hM) hN
  | appR _ _ ih =>
    cases ht with
    | app hM hN => exact HasType.app hM (ih hN)
  | @abs σ M _ L _ ih =>
    obtain ⟨τ', rfl, hbody⟩ := ht.abs_inv
    refine HasType.abs σ τ' _ (L ∪ M.fvVars) fun x hxτ hxnot ↦ ?_
    exact ih x (fun hm ↦ hxnot (Finset.mem_union_left _ hm))
      (hbody x hxτ (fun hm ↦ hxnot (Finset.mem_union_right _ hm)))

/-- Subject reduction for multi-step `FullBetaStep`. -/
theorem HasType.fullBeta_steps_preserves {sig : Signature S F V} {M M' : TTerm S F V} {τ : Ty S}
    (ht : HasType sig M τ) (hsteps : Relation.ReflTransGen FullBetaStep M M') :
    HasType sig M' τ := by
  induction hsteps with
  | refl => exact ht
  | tail _ hstep ih => exact ih.fullBeta_preserves hstep

/-- Subject reduction for `FullEtaStep`. -/
theorem HasType.fullEta_preserves {sig : Signature S F V} {M M' : TTerm S F V} {τ : Ty S}
    (ht : HasType sig M τ) (hstep : FullEtaStep M M') : HasType sig M' τ := by
  classical
  induction hstep generalizing τ with
  | eta σ M hM =>
    obtain ⟨τ', rfl, hbody⟩ := ht.abs_inv
    obtain ⟨x, hxτ, hxM⟩ := sig.exists_fresh_var σ M.fvVars
    have hb := hbody x hxτ (by simpa using hxM)
    rw [TTerm.open_app_bvar_zero hM] at hb
    cases hb with
    | app hMt hx' =>
      cases hx'
      simp only [Signature.tyHead_inr, hxτ] at hMt
      exact hMt
  | appL _ _ ih =>
    cases ht with
    | app hM hN => exact HasType.app (ih hM) hN
  | appR _ _ ih =>
    cases ht with
    | app hM hN => exact HasType.app hM (ih hN)
  | @abs σ M _ L _ ih =>
    obtain ⟨τ', rfl, hbody⟩ := ht.abs_inv
    refine HasType.abs σ τ' _ (L ∪ M.fvVars) fun x hxτ hxnot ↦ ?_
    exact ih x (fun hm ↦ hxnot (Finset.mem_union_left _ hm))
      (hbody x hxτ (fun hm ↦ hxnot (Finset.mem_union_right _ hm)))

/-- Subject reduction for multi-step `FullEtaStep`. -/
theorem HasType.fullEta_steps_preserves {sig : Signature S F V} {M M' : TTerm S F V} {τ : Ty S}
    (ht : HasType sig M τ) (hsteps : Relation.ReflTransGen FullEtaStep M M') :
    HasType sig M' τ := by
  induction hsteps with
  | refl => exact ht
  | tail _ hstep ih => exact ih.fullEta_preserves hstep

/-- `FullBetaStep` does not introduce free variables. -/
theorem FullBetaStep.fvVars_subset [Infinite V] [DecidableEq V] {M M' : TTerm S F V}
    (h : FullBetaStep M M') : M'.fvVars ⊆ M.fvVars := by
  induction h with
  | beta _ M N _ _ => exact TTerm.fvVars_open_subset M N
  | appL _ _ ih => exact Finset.union_subset_union_left ih
  | appR _ _ ih => exact Finset.union_subset_union_right ih
  | @abs _ M M' L _ ih =>
    intro y hy
    obtain ⟨x, hxnot⟩ := Infinite.exists_notMem_finset (L ∪ {y})
    have hxL : x ∉ L := fun hm ↦ hxnot (Finset.mem_union_left _ hm)
    have hne : y ≠ x := fun heq ↦ hxnot (Finset.mem_union_right _ (by simp [heq]))
    have hy' : y ∈ (M'.open' (.fvar (.inr x))).fvVars :=
      TTerm.fvVars_subset_openRec M' (.fvar (.inr x)) 0 hy
    have hsub := TTerm.fvVars_openRec_subset M (.fvar (.inr x)) 0 (ih x hxL hy')
    simp only [Finset.mem_union, TTerm.fvVars_var, Finset.mem_singleton] at hsub
    exact hsub.resolve_right hne

/-- Multi-step `FullBetaStep` does not introduce free variables. -/
theorem FullBetaStep.steps_fvVars_subset [Infinite V] [DecidableEq V] {M M' : TTerm S F V}
    (h : Relation.ReflTransGen FullBetaStep M M') : M'.fvVars ⊆ M.fvVars := by
  induction h with
  | refl => exact Finset.Subset.rfl
  | tail _ step ih => exact step.fvVars_subset.trans ih

/-- `FullEtaStep` preserves free variables. -/
theorem FullEtaStep.fvVars_eq [Infinite V] [DecidableEq V] {M M' : TTerm S F V}
    (h : FullEtaStep M M') : M'.fvVars = M.fvVars := by
  induction h with
  | eta _ M _ => simp
  | appL _ _ ih => simp [ih]
  | appR _ _ ih => simp [ih]
  | @abs _ M M' L _ ih =>
    ext y
    obtain ⟨x, hxnot⟩ := Infinite.exists_notMem_finset (L ∪ {y})
    have hxL : x ∉ L := fun hm ↦ hxnot (Finset.mem_union_left _ hm)
    have hne : y ≠ x := fun heq ↦ hxnot (Finset.mem_union_right _ (by simp [heq]))
    have heq := ih x hxL
    constructor
    · intro hy
      have hy' : y ∈ (M.open' (.fvar (.inr x))).fvVars :=
        heq ▸ TTerm.fvVars_subset_openRec M' (.fvar (.inr x)) 0 hy
      have hsub := TTerm.fvVars_openRec_subset M (.fvar (.inr x)) 0 hy'
      simp only [Finset.mem_union, TTerm.fvVars_var, Finset.mem_singleton] at hsub
      exact hsub.resolve_right hne
    · intro hy
      have hy' : y ∈ (M'.open' (.fvar (.inr x))).fvVars :=
        heq.symm ▸ TTerm.fvVars_subset_openRec M (.fvar (.inr x)) 0 hy
      have hsub := TTerm.fvVars_openRec_subset M' (.fvar (.inr x)) 0 hy'
      simp only [Finset.mem_union, TTerm.fvVars_var, Finset.mem_singleton] at hsub
      exact hsub.resolve_right hne

/-- Congruence rules for multi-step `FullBetaStep`. -/
theorem FullBetaStep.steps_appL {M M' N : TTerm S F V}
    (h : Relation.ReflTransGen FullBetaStep M M') (hN : N.LC) :
    Relation.ReflTransGen FullBetaStep (.app M N) (.app M' N) := by
  induction h with
  | refl => exact .refl
  | tail _ step ih => exact .tail ih (FullBetaStep.appL step hN)

theorem FullBetaStep.steps_appR {M N N' : TTerm S F V} (hM : M.LC)
    (h : Relation.ReflTransGen FullBetaStep N N') :
    Relation.ReflTransGen FullBetaStep (.app M N) (.app M N') := by
  induction h with
  | refl => exact .refl
  | tail _ step ih => exact .tail ih (FullBetaStep.appR hM step)

theorem FullBetaStep.steps_app [Infinite V] {M M' N N' : TTerm S F V}
    (hM : Relation.ReflTransGen FullBetaStep M M') (hN : Relation.ReflTransGen FullBetaStep N N')
    (hMlc : M.LC) (hNlc : N.LC) :
    Relation.ReflTransGen FullBetaStep (.app M N) (.app M' N') := by
  have hM'lc : M'.LC := by
    induction hM with
    | refl => exact hMlc
    | tail _ step _ => exact step.lc_r
  exact (steps_appL hM hNlc).trans (steps_appR hM'lc hN)

/-- Closing a variable and abstracting preserves a single `FullBetaStep`. -/
theorem FullBetaStep.abs_close [Infinite V] [DecidableEq F] [DecidableEq V] (σ : Ty S) (x : V)
    {A B : TTerm S F V} (hab : FullBetaStep A B) :
    FullBetaStep (.abs σ (A.close (.inr x))) (.abs σ (B.close (.inr x))) := by
  refine FullBetaStep.abs σ ∅ fun y _ ↦ ?_
  rw [TTerm.close_open_eq_psubst x hab.lc_l, TTerm.close_open_eq_psubst x hab.lc_r]
  exact hab.psubst_l fun z ↦ by split <;> exact TTerm.lc_fvar _

/-- Closing a variable and abstracting preserves multi-step `FullBetaStep`. -/
theorem FullBetaStep.steps_abs_close [Infinite V] [DecidableEq F] [DecidableEq V] (σ : Ty S)
    (x : V) {A B : TTerm S F V} (hab : Relation.ReflTransGen FullBetaStep A B) :
    Relation.ReflTransGen FullBetaStep (.abs σ (A.close (.inr x))) (.abs σ (B.close (.inr x))) := by
  induction hab with
  | refl => exact .refl
  | tail _ step ih => exact .tail ih (step.abs_close σ x)

/-- Opening under `abs` with a fresh variable lifts multi-step `FullBetaStep` back to `abs`. -/
theorem FullBetaStep.steps_abs_of_var [Infinite V] [DecidableEq V] (σ : Ty S) {x : V}
    {M M' : TTerm S F V} (hxM : x ∉ M.fvVars) (hxM' : x ∉ M'.fvVars)
    (h : Relation.ReflTransGen FullBetaStep (M.open' (.fvar (.inr x)))
      (M'.open' (.fvar (.inr x)))) :
    Relation.ReflTransGen FullBetaStep (.abs σ M) (.abs σ M') := by
  classical
  have h1 := steps_abs_close σ x h
  rw [TTerm.open_close_of_notMem (.inr x) M (by rwa [← TTerm.mem_fvVars_iff]),
      TTerm.open_close_of_notMem (.inr x) M' (by rwa [← TTerm.mem_fvVars_iff])] at h1
  exact h1

/-- Multi-step `FullBetaStep` distributes through `multiApp` on the head. -/
theorem FullBetaStep.steps_multiApp_head {M M' : TTerm S F V} {args : List (TTerm S F V)}
    (hM : Relation.ReflTransGen FullBetaStep M M') (hargs : ∀ a ∈ args, a.LC) :
    Relation.ReflTransGen FullBetaStep (M.multiApp args) (M'.multiApp args) := by
  induction args generalizing M M' with
  | nil => exact hM
  | cons a as ih =>
    exact ih (steps_appL hM (hargs a List.mem_cons_self))
      (fun b hb ↦ hargs b (List.mem_cons_of_mem _ hb))

/-- Multi-step `FullBetaStep` distributes through `multiApp` on both head and arguments. -/
theorem FullBetaStep.steps_multiApp [Infinite V] {M M' : TTerm S F V}
    {args args' : List (TTerm S F V)} (hM : Relation.ReflTransGen FullBetaStep M M')
    (hMlc : M.LC) (hargs : List.Forall₂ (Relation.ReflTransGen FullBetaStep) args args')
    (hargslc : ∀ a ∈ args, a.LC) :
    Relation.ReflTransGen FullBetaStep (M.multiApp args) (M'.multiApp args') := by
  induction hargs generalizing M M' with
  | nil => exact hM
  | cons hab _ ih =>
    have ha_lc := hargslc _ List.mem_cons_self
    exact ih (steps_app hM hab hMlc ha_lc) ((TTerm.lc_app_iff _ _).mpr ⟨hMlc, ha_lc⟩)
      (fun b hb ↦ hargslc b (List.mem_cons_of_mem _ hb))

/-- Multi-step `FullBetaStep` preserves left simultaneous substitution. -/
theorem FullBetaStep.steps_psubst_l {σ : V → TTerm S F V} (hσ : ∀ x, (σ x).LC)
    {M M' : TTerm S F V} (h : Relation.ReflTransGen FullBetaStep M M') :
    Relation.ReflTransGen FullBetaStep (M.psubst σ) (M'.psubst σ) := by
  induction h with
  | refl => exact .refl
  | tail _ step ih => exact .tail ih (step.psubst_l hσ)

/-- Multi-step `FullBetaStep` is congruent in the substitution map. -/
theorem FullBetaStep.steps_psubst_r [Infinite V] [DecidableEq V]
    {σ₁ σ₂ : V → TTerm S F V} (hσ₁ : ∀ x, (σ₁ x).LC) (hσ₂ : ∀ x, (σ₂ x).LC)
    {t : TTerm S F V} (ht : t.LC)
    (hred : ∀ x ∈ t.fvVars, Relation.ReflTransGen FullBetaStep (σ₁ x) (σ₂ x)) :
    Relation.ReflTransGen FullBetaStep (t.psubst σ₁) (t.psubst σ₂) := by
  induction hn : t.size using Nat.strong_induction_on generalizing t σ₁ σ₂ with
  | ind n ih =>
    cases t with
    | bvar i => exact (TTerm.not_lc_bvar i ht).elim
    | fvar head =>
      cases head with
      | inl _ => exact .refl
      | inr x => exact hred x (by simp)
    | app M N =>
      rw [TTerm.lc_app_iff] at ht
      simp only [TTerm.psubst_app]
      refine steps_app
        (ih M.size (by rw [← hn]; simp) hσ₁ hσ₂ ht.1
          (fun x hx ↦ hred x (by simp [hx])) rfl)
        (ih N.size (by rw [← hn]; simp) hσ₁ hσ₂ ht.2
          (fun x hx ↦ hred x (by simp [hx])) rfl)
        (TTerm.psubst_lc hσ₁ ht.1) (TTerm.psubst_lc hσ₁ ht.2)
    | abs τ M =>
      obtain ⟨x, hxnot⟩ := Infinite.exists_notMem_finset
        (M.fvVars ∪ (M.psubst σ₁).fvVars ∪ (M.psubst σ₂).fvVars)
      have hxM : x ∉ M.fvVars := fun hm ↦ hxnot (by simp [hm])
      have hxM₁ : x ∉ (M.psubst σ₁).fvVars := fun hm ↦ hxnot (by simp [hm])
      have hxM₂ : x ∉ (M.psubst σ₂).fvVars := fun hm ↦ hxnot (by simp [hm])
      let σ₁' : V → TTerm S F V := fun y ↦ if y = x then .fvar (.inr x) else σ₁ y
      let σ₂' : V → TTerm S F V := fun y ↦ if y = x then .fvar (.inr x) else σ₂ y
      have hσ₁' : ∀ y, (σ₁' y).LC := fun y ↦ by
        by_cases hyx : y = x
        · simp [σ₁', hyx, TTerm.lc_fvar]
        · simp [σ₁', hyx, hσ₁ y]
      have hσ₂' : ∀ y, (σ₂' y).LC := fun y ↦ by
        by_cases hyx : y = x
        · simp [σ₂', hyx, TTerm.lc_fvar]
        · simp [σ₂', hyx, hσ₂ y]
      have hbody_lc : (M.open' (.fvar (.inr x))).LC :=
        (TTerm.lcAt_open_iff (TTerm.lc_fvar (.inr x))).mpr ht
      have hbody_sz : (M.open' (.fvar (.inr x))).size < n := by
        rw [TTerm.size_open_fvar, ← hn]; simp
      have hbody_red : ∀ y ∈ (M.open' (.fvar (.inr x))).fvVars,
          Relation.ReflTransGen FullBetaStep (σ₁' y) (σ₂' y) := by
        intro y hy
        by_cases hyx : y = x
        · subst hyx; simp only [σ₁', σ₂', ↓reduceIte]; exact .refl
        · have hyM : y ∈ M.fvVars := by
            have hsub := TTerm.fvVars_openRec_subset M (.fvar (.inr x)) 0 hy
            simp only [Finset.mem_union, TTerm.fvVars_var, Finset.mem_singleton] at hsub
            exact hsub.resolve_right hyx
          simp only [σ₁', σ₂', hyx, ↓reduceIte]
          exact hred y hyM
      have hstep := ih _ hbody_sz hσ₁' hσ₂' hbody_lc hbody_red rfl
      rw [TTerm.psubst_open_var σ₁' hσ₁' x (by simp [σ₁']) M,
          TTerm.psubst_open_var σ₂' hσ₂' x (by simp [σ₂']) M] at hstep
      have h1 : M.psubst σ₁' = M.psubst σ₁ :=
        TTerm.psubst_congr fun y hy ↦ by simp [σ₁', show y ≠ x from fun heq ↦ hxM (heq ▸ hy)]
      have h2 : M.psubst σ₂' = M.psubst σ₂ :=
        TTerm.psubst_congr fun y hy ↦ by simp [σ₂', show y ≠ x from fun heq ↦ hxM (heq ▸ hy)]
      rw [h1, h2] at hstep
      exact steps_abs_of_var τ hxM₁ hxM₂ hstep

/-- Congruence rules for multi-step `FullEtaStep`. -/
theorem FullEtaStep.steps_appL {M M' N : TTerm S F V}
    (h : Relation.ReflTransGen FullEtaStep M M') (hN : N.LC) :
    Relation.ReflTransGen FullEtaStep (.app M N) (.app M' N) := by
  induction h with
  | refl => exact .refl
  | tail _ step ih => exact .tail ih (FullEtaStep.appL step hN)

theorem FullEtaStep.steps_appR {M N N' : TTerm S F V} (hM : M.LC)
    (h : Relation.ReflTransGen FullEtaStep N N') :
    Relation.ReflTransGen FullEtaStep (.app M N) (.app M N') := by
  induction h with
  | refl => exact .refl
  | tail _ step ih => exact .tail ih (FullEtaStep.appR hM step)

theorem FullEtaStep.steps_app [Infinite V] {M M' N N' : TTerm S F V}
    (hM : Relation.ReflTransGen FullEtaStep M M') (hN : Relation.ReflTransGen FullEtaStep N N')
    (hMlc : M.LC) (hNlc : N.LC) :
    Relation.ReflTransGen FullEtaStep (.app M N) (.app M' N') := by
  have hM'lc : M'.LC := by
    induction hM with
    | refl => exact hMlc
    | tail _ step _ => exact step.lc_r
  exact (steps_appL hM hNlc).trans (steps_appR hM'lc hN)

theorem FullEtaStep.abs_close [Infinite V] [DecidableEq F] [DecidableEq V] (σ : Ty S) (x : V)
    {A B : TTerm S F V} (hab : FullEtaStep A B) :
    FullEtaStep (.abs σ (A.close (.inr x))) (.abs σ (B.close (.inr x))) := by
  refine FullEtaStep.abs σ ∅ fun y _ ↦ ?_
  rw [TTerm.close_open_eq_psubst x hab.lc_l, TTerm.close_open_eq_psubst x hab.lc_r]
  exact hab.psubst_l fun z ↦ by split <;> exact TTerm.lc_fvar _

theorem FullEtaStep.steps_abs_close [Infinite V] [DecidableEq F] [DecidableEq V] (σ : Ty S)
    (x : V) {A B : TTerm S F V} (hab : Relation.ReflTransGen FullEtaStep A B) :
    Relation.ReflTransGen FullEtaStep (.abs σ (A.close (.inr x))) (.abs σ (B.close (.inr x))) := by
  induction hab with
  | refl => exact .refl
  | tail _ step ih => exact .tail ih (step.abs_close σ x)

theorem FullEtaStep.steps_abs_of_var [Infinite V] [DecidableEq V] (σ : Ty S) {x : V}
    {M M' : TTerm S F V} (hxM : x ∉ M.fvVars) (hxM' : x ∉ M'.fvVars)
    (h : Relation.ReflTransGen FullEtaStep (M.open' (.fvar (.inr x)))
      (M'.open' (.fvar (.inr x)))) :
    Relation.ReflTransGen FullEtaStep (.abs σ M) (.abs σ M') := by
  classical
  have h1 := steps_abs_close σ x h
  rw [TTerm.open_close_of_notMem (.inr x) M (by rwa [← TTerm.mem_fvVars_iff]),
      TTerm.open_close_of_notMem (.inr x) M' (by rwa [← TTerm.mem_fvVars_iff])] at h1
  exact h1

theorem FullEtaStep.steps_multiApp [Infinite V] {M M' : TTerm S F V}
    {args args' : List (TTerm S F V)} (hM : Relation.ReflTransGen FullEtaStep M M')
    (hMlc : M.LC) (hargs : List.Forall₂ (Relation.ReflTransGen FullEtaStep) args args')
    (hargslc : ∀ a ∈ args, a.LC) :
    Relation.ReflTransGen FullEtaStep (M.multiApp args) (M'.multiApp args') := by
  induction hargs generalizing M M' with
  | nil => exact hM
  | cons hab _ ih =>
    have ha_lc := hargslc _ List.mem_cons_self
    exact ih (steps_app hM hab hMlc ha_lc) ((TTerm.lc_app_iff _ _).mpr ⟨hMlc, ha_lc⟩)
      (fun b hb ↦ hargslc b (List.mem_cons_of_mem _ hb))

theorem FullEtaStep.steps_psubst_l {σ : V → TTerm S F V} (hσ : ∀ x, (σ x).LC)
    {M M' : TTerm S F V} (h : Relation.ReflTransGen FullEtaStep M M') :
    Relation.ReflTransGen FullEtaStep (M.psubst σ) (M'.psubst σ) := by
  induction h with
  | refl => exact .refl
  | tail _ step ih => exact .tail ih (step.psubst_l hσ)

theorem FullEtaStep.steps_psubst_r [Infinite V] [DecidableEq V]
    {σ₁ σ₂ : V → TTerm S F V} (hσ₁ : ∀ x, (σ₁ x).LC) (hσ₂ : ∀ x, (σ₂ x).LC)
    {t : TTerm S F V} (ht : t.LC)
    (hred : ∀ x ∈ t.fvVars, Relation.ReflTransGen FullEtaStep (σ₁ x) (σ₂ x)) :
    Relation.ReflTransGen FullEtaStep (t.psubst σ₁) (t.psubst σ₂) := by
  induction hn : t.size using Nat.strong_induction_on generalizing t σ₁ σ₂ with
  | ind n ih =>
    cases t with
    | bvar i => exact (TTerm.not_lc_bvar i ht).elim
    | fvar head =>
      cases head with
      | inl _ => exact .refl
      | inr x => exact hred x (by simp)
    | app M N =>
      rw [TTerm.lc_app_iff] at ht
      simp only [TTerm.psubst_app]
      refine steps_app
        (ih M.size (by rw [← hn]; simp) hσ₁ hσ₂ ht.1
          (fun x hx ↦ hred x (by simp [hx])) rfl)
        (ih N.size (by rw [← hn]; simp) hσ₁ hσ₂ ht.2
          (fun x hx ↦ hred x (by simp [hx])) rfl)
        (TTerm.psubst_lc hσ₁ ht.1) (TTerm.psubst_lc hσ₁ ht.2)
    | abs τ M =>
      obtain ⟨x, hxnot⟩ := Infinite.exists_notMem_finset
        (M.fvVars ∪ (M.psubst σ₁).fvVars ∪ (M.psubst σ₂).fvVars)
      have hxM : x ∉ M.fvVars := fun hm ↦ hxnot (by simp [hm])
      have hxM₁ : x ∉ (M.psubst σ₁).fvVars := fun hm ↦ hxnot (by simp [hm])
      have hxM₂ : x ∉ (M.psubst σ₂).fvVars := fun hm ↦ hxnot (by simp [hm])
      let σ₁' : V → TTerm S F V := fun y ↦ if y = x then .fvar (.inr x) else σ₁ y
      let σ₂' : V → TTerm S F V := fun y ↦ if y = x then .fvar (.inr x) else σ₂ y
      have hσ₁' : ∀ y, (σ₁' y).LC := fun y ↦ by
        by_cases hyx : y = x
        · simp [σ₁', hyx, TTerm.lc_fvar]
        · simp [σ₁', hyx, hσ₁ y]
      have hσ₂' : ∀ y, (σ₂' y).LC := fun y ↦ by
        by_cases hyx : y = x
        · simp [σ₂', hyx, TTerm.lc_fvar]
        · simp [σ₂', hyx, hσ₂ y]
      have hbody_lc : (M.open' (.fvar (.inr x))).LC :=
        (TTerm.lcAt_open_iff (TTerm.lc_fvar (.inr x))).mpr ht
      have hbody_sz : (M.open' (.fvar (.inr x))).size < n := by
        rw [TTerm.size_open_fvar, ← hn]; simp
      have hbody_red : ∀ y ∈ (M.open' (.fvar (.inr x))).fvVars,
          Relation.ReflTransGen FullEtaStep (σ₁' y) (σ₂' y) := by
        intro y hy
        by_cases hyx : y = x
        · subst hyx; simp only [σ₁', σ₂', ↓reduceIte]; exact .refl
        · have hyM : y ∈ M.fvVars := by
            have hsub := TTerm.fvVars_openRec_subset M (.fvar (.inr x)) 0 hy
            simp only [Finset.mem_union, TTerm.fvVars_var, Finset.mem_singleton] at hsub
            exact hsub.resolve_right hyx
          simp only [σ₁', σ₂', hyx, ↓reduceIte]
          exact hred y hyM
      have hstep := ih _ hbody_sz hσ₁' hσ₂' hbody_lc hbody_red rfl
      rw [TTerm.psubst_open_var σ₁' hσ₁' x (by simp [σ₁']) M,
          TTerm.psubst_open_var σ₂' hσ₂' x (by simp [σ₂']) M] at hstep
      have h1 : M.psubst σ₁' = M.psubst σ₁ :=
        TTerm.psubst_congr fun y hy ↦ by simp [σ₁', show y ≠ x from fun heq ↦ hxM (heq ▸ hy)]
      have h2 : M.psubst σ₂' = M.psubst σ₂ :=
        TTerm.psubst_congr fun y hy ↦ by simp [σ₂', show y ≠ x from fun heq ↦ hxM (heq ▸ hy)]
      rw [h1, h2] at hstep
      exact steps_abs_of_var τ hxM₁ hxM₂ hstep

end Reduction

/-! ### Spine Subterm Relation, Contexts, and Finite Substitutions -/

section SubtermCtxSubst

variable {S : Type u} {F : Type v} {V : Type w}

/-- Spine subterm relation $s \trianglerighteq u$ from Section 2 (`main.tex:381-385`):
$\lambda x. s \vartriangleright u$ if $s \trianglerighteq u$, and $s\,t_1 \cdots t_n
\vartriangleright u$ (with $s \in H$) if $t_i \trianglerighteq u$ for some $i$. -/
inductive Subterm [DecidableEq V] (sig : Signature S F V) :
    TTerm S F V → TTerm S F V → Prop
  /-- Reflexivity: $s \trianglerighteq s$. -/
  | refl (s : TTerm S F V) : Subterm sig s s
  /-- Subterm under an abstraction, opened with a fresh variable of the binder type. -/
  | abs {σ : Ty S} {M u : TTerm S F V} {x : V} :
      sig.tyV x = σ → x ∉ M.fvVars →
      Subterm sig (M.open' (.fvar (.inr x))) u → Subterm sig (.abs σ M) u
  /-- Subterm inside an argument of a spine application $h\,t_1 \cdots t_n$ ($h \in H$). -/
  | arg {h : TTerm S F V} {args : List (TTerm S F V)} {a u : TTerm S F V} :
      h.IsHeadTerm → a ∈ args → Subterm sig a u → Subterm sig (h.multiApp args) u

/-- Proper spine subterm relation $s \vartriangleright u$. -/
inductive ProperSubterm [DecidableEq V] (sig : Signature S F V) :
    TTerm S F V → TTerm S F V → Prop
  /-- Proper subterm under an abstraction. -/
  | abs {σ : Ty S} {M u : TTerm S F V} {x : V} :
      sig.tyV x = σ → x ∉ M.fvVars →
      Subterm sig (M.open' (.fvar (.inr x))) u → ProperSubterm sig (.abs σ M) u
  /-- Proper subterm inside a spine argument. -/
  | arg {h : TTerm S F V} {args : List (TTerm S F V)} {a u : TTerm S F V} :
      h.IsHeadTerm → a ∈ args → Subterm sig a u → ProperSubterm sig (h.multiApp args) u

theorem Subterm.trans [DecidableEq V] {sig : Signature S F V} {s t u : TTerm S F V}
    (hst : Subterm sig s t) (htu : Subterm sig t u) : Subterm sig s u := by
  induction hst with
  | refl => exact htu
  | abs hxτ hxM _ ih => exact Subterm.abs hxτ hxM (ih htu)
  | arg hh ha _ ih => exact Subterm.arg hh ha (ih htu)

theorem Subterm.of_proper [DecidableEq V] {sig : Signature S F V} {s u : TTerm S F V}
    (h : ProperSubterm sig s u) : Subterm sig s u := by
  cases h with
  | abs hxτ hxM hs => exact Subterm.abs hxτ hxM hs
  | arg hh ha hs => exact Subterm.arg hh ha hs

theorem Subterm.hasType [DecidableEq V] {sig : Signature S F V} {s u : TTerm S F V} {τ : Ty S}
    (hs : HasType sig s τ) (hsub : Subterm sig s u) : ∃ τ', HasType sig u τ' := by
  induction hsub generalizing τ with
  | refl => exact ⟨τ, hs⟩
  | abs hxτ hxM _ ih =>
    obtain ⟨τ', rfl, hbody⟩ := hs.abs_inv
    exact ih (hbody _ hxτ hxM)
  | arg _ ha _ ih =>
    obtain ⟨σs, _, hfa⟩ := HasType.multiApp_iff.mp hs
    obtain ⟨hlen, hget⟩ := List.forall₂_iff_get.mp hfa
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    exact ih (hget i hi (hlen ▸ hi))

/-- Single-hole contexts $C[\square]$ allowing variable capture under binders
(Section 2, `main.tex:386-389`). -/
inductive Ctx (S : Type u) (F : Type v) (V : Type w)
  /-- The hole $\square$. -/
  | hole : Ctx S F V
  /-- Application on the right of a term: $Z\,C[\square]$. -/
  | appL : TTerm S F V → Ctx S F V → Ctx S F V
  /-- Application on the left of a term: $C[\square]\,Z$. -/
  | appR : Ctx S F V → TTerm S F V → Ctx S F V
  /-- Capturing lambda abstraction: $\lambda (x : \tau_V(x)). C[\square]$. -/
  | abs : V → Ctx S F V → Ctx S F V

namespace Ctx

/-- Every side term occurring in `C` is locally closed. -/
@[expose] def LC : Ctx S F V → Prop
  | .hole => True
  | .appL Z C => Z.LC ∧ C.LC
  | .appR C Z => C.LC ∧ Z.LC
  | .abs _ C => C.LC

/-- Plugging a term `s` into a context `C`, capturing free occurrences of variables bound by
enclosing `Ctx.abs` frames. -/
@[expose] def fill [DecidableEq F] [DecidableEq V] (sig : Signature S F V) :
    Ctx S F V → TTerm S F V → TTerm S F V
  | .hole, s => s
  | .appL Z C, s => .app Z (C.fill sig s)
  | .appR C Z, s => .app (C.fill sig s) Z
  | .abs x C, s => .abs (sig.tyV x) ((C.fill sig s).close (.inr x))

@[simp] theorem fill_hole [DecidableEq F] [DecidableEq V] (sig : Signature S F V)
    (s : TTerm S F V) : Ctx.hole.fill sig s = s := rfl

@[simp] theorem fill_appL [DecidableEq F] [DecidableEq V] (sig : Signature S F V)
    (Z : TTerm S F V) (C : Ctx S F V) (s : TTerm S F V) :
    (Ctx.appL Z C).fill sig s = .app Z (C.fill sig s) := rfl

@[simp] theorem fill_appR [DecidableEq F] [DecidableEq V] (sig : Signature S F V)
    (C : Ctx S F V) (Z : TTerm S F V) (s : TTerm S F V) :
    (Ctx.appR C Z).fill sig s = .app (C.fill sig s) Z := rfl

@[simp] theorem fill_abs [DecidableEq F] [DecidableEq V] (sig : Signature S F V)
    (x : V) (C : Ctx S F V) (s : TTerm S F V) :
    (Ctx.abs x C).fill sig s = .abs (sig.tyV x) ((C.fill sig s).close (.inr x)) := rfl

/-- Filling a locally closed context with a locally closed term produces a locally closed term. -/
theorem fill_lc [DecidableEq F] [DecidableEq V] {sig : Signature S F V}
    {C : Ctx S F V} (hC : C.LC) {s : TTerm S F V} (hs : s.LC) :
    (C.fill sig s).LC := by
  induction C with
  | hole => exact hs
  | appL _ _ ih => exact (TTerm.lc_app_iff _ _).mpr ⟨hC.1, ih hC.2⟩
  | appR _ _ ih => exact (TTerm.lc_app_iff _ _).mpr ⟨ih hC.1, hC.2⟩
  | abs x C ih =>
    have hfill : (C.fill sig s).LC := ih hC
    rw [fill_abs, TTerm.lc_abs_iff]
    rw [← TTerm.lcAt_open_iff (u := .fvar (.inr x)) (TTerm.lc_fvar _)]
    rwa [TTerm.close_open_var x hfill]

/-- Multi-step `FullBetaStep` is congruent under locally closed context filling. -/
theorem fullBeta_steps [DecidableEq F] [DecidableEq V] {sig : Signature S F V}
    {C : Ctx S F V} (hC : C.LC) {s t : TTerm S F V}
    (h : Relation.ReflTransGen FullBetaStep s t) :
    Relation.ReflTransGen FullBetaStep (C.fill sig s) (C.fill sig t) := by
  have : Infinite V := sig.infinite_var
  induction C with
  | hole => exact h
  | appL _ _ ih => exact FullBetaStep.steps_appR hC.1 (ih hC.2)
  | appR _ _ ih => exact FullBetaStep.steps_appL (ih hC.1) hC.2
  | abs x _ ih => exact FullBetaStep.steps_abs_close (sig.tyV x) x (ih hC)

/-- Replacing a subterm of type `τ₀` inside a locally closed context by another term of the same
type preserves typing. -/
theorem hasType_replace [DecidableEq F] [DecidableEq V] {sig : Signature S F V}
    {C : Ctx S F V} (hC : C.LC) {u v : TTerm S F V} {τ₀ τ : Ty S}
    (hu : HasType sig u τ₀) (hv : HasType sig v τ₀)
    (hfill : HasType sig (C.fill sig u) τ) :
    HasType sig (C.fill sig v) τ := by
  induction C generalizing τ with
  | hole =>
    have heq := hu.unique hfill
    exact heq ▸ hv
  | appL _ _ ih =>
    cases hfill with
    | app hZ hCfill => exact HasType.app hZ (ih hC.2 hCfill)
  | appR _ _ ih =>
    cases hfill with
    | app hCfill hZ => exact HasType.app (ih hC.1 hCfill) hZ
  | abs x C ih =>
    obtain ⟨τ', rfl, hbody⟩ := hfill.abs_inv
    have hxnot : x ∉ ((C.fill sig u).close (.inr x)).fvVars := by
      rw [TTerm.fvVars_close_var]
      exact Finset.notMem_erase x _
    have hCu := hbody x rfl hxnot
    have hC' : C.LC := hC
    rw [TTerm.close_open_var x (fill_lc hC' hu.lc)] at hCu
    exact HasType.abs_close (ih hC' hCu)

end Ctx

/-- Finite type-preserving simultaneous substitution $\gamma$ from Section 2
(`main.tex:391-409`). -/
@[ext]
structure Subst (sig : Signature S F V) where
  /-- Finite domain $\mathrm{Dom}(\gamma)$. -/
  dom : Finset V
  /-- Mapping on all variables, acting as identity outside `dom`. -/
  toFun : V → TTerm S F V
  /-- Variables outside `dom` are mapped to themselves. -/
  map_notMem : ∀ x, x ∉ dom → toFun x = .fvar (.inr x)
  /-- Type preservation: $\gamma(x) : \tau_V(x)$ for every $x$. -/
  hasType : ∀ x, HasType sig (toFun x) (sig.tyV x)

namespace Subst

variable {sig : Signature S F V}

/-- Image $\mathrm{Im}(\gamma) = \{\gamma(x) \mid x \in \mathrm{Dom}(\gamma)\}$. -/
@[expose] def im (γ : Subst sig) : Set (TTerm S F V) :=
  { t | ∃ x ∈ γ.dom, γ.toFun x = t }

theorem mem_im_iff (γ : Subst sig) (t : TTerm S F V) :
    t ∈ γ.im ↔ ∃ x ∈ γ.dom, γ.toFun x = t := Iff.rfl

/-- Free variables
$\mathrm{FV}(\gamma) = \bigcup_{x \in \mathrm{Dom}(\gamma)} \mathrm{FV}(\gamma(x))$. -/
@[expose] def fv [DecidableEq V] (γ : Subst sig) : Finset V :=
  γ.dom.biUnion (fun x ↦ (γ.toFun x).fvVars)

/-- Capture-avoiding application $s\gamma$ of a substitution $\gamma$ to a term $s$. -/
@[expose] def apply (γ : Subst sig) (s : TTerm S F V) : TTerm S F V :=
  s.psubst γ.toFun

/-- Domain restriction $\gamma|_W$ with $\mathrm{Dom}(\gamma|_W) = \mathrm{Dom}(\gamma) \cap W$. -/
@[expose] def restrict [DecidableEq V] (γ : Subst sig) (W : Finset V) : Subst sig where
  dom := γ.dom ∩ W
  toFun x := if x ∈ W then γ.toFun x else .fvar (.inr x)
  map_notMem x hx := by
    by_cases hxW : x ∈ W
    · simp only [hxW, ↓reduceIte]
      exact γ.map_notMem x fun hxd ↦ hx (Finset.mem_inter.mpr ⟨hxd, hxW⟩)
    · simp [hxW]
  hasType x := by
    by_cases hxW : x ∈ W
    · simp only [hxW, ↓reduceIte]; exact γ.hasType x
    · simp only [hxW, ↓reduceIte]; exact HasType.fvar (.inr x)

theorem toFun_lc (γ : Subst sig) (x : V) : (γ.toFun x).LC := (γ.hasType x).lc

theorem apply_hasType (γ : Subst sig) {s : TTerm S F V} {τ : Ty S} (hs : HasType sig s τ) :
    HasType sig (γ.apply s) τ :=
  hs.psubst γ.hasType

theorem apply_lc (γ : Subst sig) {s : TTerm S F V} (hs : s.LC) : (γ.apply s).LC :=
  TTerm.psubst_lc γ.toFun_lc hs

theorem apply_abs (γ : Subst sig) (σ : Ty S) (M : TTerm S F V) :
    γ.apply (.abs σ M) = .abs σ (γ.apply M) := rfl

theorem apply_app (γ : Subst sig) (M N : TTerm S F V) :
    γ.apply (.app M N) = .app (γ.apply M) (γ.apply N) := rfl

theorem apply_multiApp (γ : Subst sig) (M : TTerm S F V) (args : List (TTerm S F V)) :
    γ.apply (M.multiApp args) = (γ.apply M).multiApp (args.map γ.apply) :=
  TTerm.psubst_multiApp γ.toFun M args

theorem apply_fun (γ : Subst sig) (f : F) :
    γ.apply (.fvar (.inl f)) = .fvar (.inl f) := rfl

theorem apply_var (γ : Subst sig) (x : V) :
    γ.apply (.fvar (.inr x)) = γ.toFun x := rfl

theorem apply_var_of_notMem (γ : Subst sig) {x : V} (hx : x ∉ γ.dom) :
    γ.apply (.fvar (.inr x)) = .fvar (.inr x) :=
  γ.map_notMem x hx

theorem apply_eq_self_of_disjoint [DecidableEq V] (γ : Subst sig) {s : TTerm S F V}
    (hdisj : Disjoint s.fvVars γ.dom) : γ.apply s = s :=
  TTerm.psubst_eq_self_of_id fun x hx ↦
    γ.map_notMem x (Finset.disjoint_left.mp hdisj hx)

theorem apply_open_var (γ : Subst sig) {x : V} (hx : x ∉ γ.dom) (M : TTerm S F V) :
    γ.apply (M.open' (.fvar (.inr x))) = (γ.apply M).open' (.fvar (.inr x)) :=
  TTerm.psubst_open_var γ.toFun γ.toFun_lc x (γ.map_notMem x hx) M

theorem fullBeta_steps_l (γ : Subst sig) {M M' : TTerm S F V}
    (h : Relation.ReflTransGen FullBetaStep M M') :
    Relation.ReflTransGen FullBetaStep (γ.apply M) (γ.apply M') :=
  FullBetaStep.steps_psubst_l γ.toFun_lc h

theorem fullEta_steps_l (γ : Subst sig) {M M' : TTerm S F V}
    (h : Relation.ReflTransGen FullEtaStep M M') :
    Relation.ReflTransGen FullEtaStep (γ.apply M) (γ.apply M') :=
  FullEtaStep.steps_psubst_l γ.toFun_lc h

end Subst

end SubtermCtxSubst

end Papers.arxiv_2606_25448
