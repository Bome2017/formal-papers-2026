module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mateo Sanabria, Carlos Varela, Camilo
   Rocha, Nicolas Cardozo, "Equational and Inductive Reasoning for Maude in Athena",
   arXiv:2604.19475, https://arxiv.org/abs/2604.19475. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Logic.Equiv.Defs
public import Papers.arxiv_2604_19475.Translation

import Mathlib.Data.List.Forall2

/-!
# Equational Provability via Oriented Rewriting Modulo `A` (Theorem 1, Repair A)

This module proves the forward direction of Theorem `theo:correquality` (Equational Provability)
of Sanabria, Varela, Rocha, and Cardozo, *Equational and Inductive Reasoning for Maude in Athena*
(`arXiv:2604.19475`, Section 3.2) for the exact translated equational theory `tr(ℰ)` (without
adding cast injectivity), together with the resulting initial-algebra bijection at every kind.

As demonstrated by the counterexamples in `Counterexamples.lean`, without cast injectivity the
forward direction `t =_ℰ u → tr_T^k(t) =_β tr_T^k(u)` does not hold in general for open terms or
for non-confluent ground theories; it holds sharply:
- on ground terms under the paper's standing Maude functional-module hypotheses (strict
  sensibility, sort-decreasingness, operational termination, and ground confluence modulo `A`);
- on open terms when ground confluence is strengthened to open-term confluence modulo `A`.

## Main definitions

- `osKindSetoid`: equivalence classes of ground order-sorted terms of kind `k` modulo `=_ℰ`.
- `initialAlgebra_kind_equiv`: explicit bijection between ground equivalence classes of
  `T_{Σ/(E ∪ A), k}` and `T_{γ/β_eq, k}`.

## Main results

- `aEquiv_trTermAt`: structural equivalence `=_A` translates to `=_β`.
- `rewriteStepE_trTermAt`, `rewriteModAStar_trTermAt`: sort-decreasing oriented rewriting modulo
  `A` translates to `=_β`.
- `equationalProvability_open_confluent`: `t =_ℰ u ↔ tr_T^k(t) =_β tr_T^k(u)` for open terms
  under confluence modulo `A`.
- `equationalProvability_ground`: `t =_ℰ u ↔ tr_T^k(t) =_β tr_T^k(u)` for ground terms under
  all standing Maude functional-module hypotheses.
-/

namespace Papers.arxiv_2604_19475

public section

universe u v w w'

private theorem forall₂_append_of_eq {α β : Type*} {R : α → β → Prop}
    {l₁ l₂ : List α} {r₁ r₂ : List β}
    (h₁ : List.Forall₂ R l₁ r₁) (h₂ : List.Forall₂ R l₂ r₂) :
    List.Forall₂ R (l₁ ++ l₂) (r₁ ++ r₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons ha _ ih => exact .cons ha ih

private theorem getElem_append_cons_ne {α : Type*} (pre post : List α) (a a' : α)
    {i : ℕ} (hi₁ : i < (pre ++ a :: post).length) (hi₂ : i < (pre ++ a' :: post).length)
    (hne : i ≠ pre.length) :
    (pre ++ a :: post)[i]'hi₁ = (pre ++ a' :: post)[i]'hi₂ := by
  by_cases hlt : i < pre.length
  · rw [List.getElem_append_left hlt, List.getElem_append_left hlt]
  · have hgt : pre.length < i := by omega
    rw [List.getElem_append_right (le_of_lt hgt), List.getElem_append_right (le_of_lt hgt)]
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i - pre.length ≠ 0)
    simp only [hk, List.getElem_cons_succ]

/-- Structural equivalence `AEquiv T varSort s t u` translates to `MSEqProvable (trEqs T hSS hTop)`
at sort `s`. -/
public theorem aEquiv_trTermAt {S : Type u} {Op : Type v} {V : Type w} {W : Type w'}
    [PartialOrder S] (T : OSTheory S Op V) (hSS : T.sig.StrictlySensible) (hTop : HasKindTop S)
    {varSort : W → S} {s : S} {t u : RawTerm Op W} (h : AEquiv T varSort s t u) :
    MSEqProvable (trEqs T hSS hTop) varSort
      (trTermAt T hSS hTop h.hasSort.1) (trTermAt T hSS hTop h.hasSort.2) := by
  have hCore : coreEquations T hSS hTop ⊆ trEqs T hSS hTop :=
    Set.Subset.trans Set.subset_union_left Set.subset_union_left
  induction h with
  | refl _ => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | mono hle _ ih =>
    exact .trans (.symm (trTermAt_mono_provable hCore _ hle))
      (.trans (MSEqProvable.castChain_cong hle ih) (trTermAt_mono_provable hCore _ hle))
  | @cong d hd s si hcod pre post a a' dsPre dsPost hdom hpre hpost heq ih =>
    have h₁ : List.Forall₂ (RawTerm.HasSort T.sig varSort) (pre ++ a :: post) d.dom :=
      hdom.symm ▸ forall₂_append_of_eq hpre (.cons heq.hasSort.1 hpost)
    have h₂ : List.Forall₂ (RawTerm.HasSort T.sig varSort) (pre ++ a' :: post) d.dom :=
      hdom.symm ▸ forall₂_append_of_eq hpre (.cons heq.hasSort.2 hpost)
    rw [trTermAt_proof_irrel T hSS hTop _ (.app hd h₁ hcod),
      trTermAt_proof_irrel T hSS hTop _ (.app hd h₂ hcod),
      trTermAt_app T hSS hTop hd h₁ hcod, trTermAt_app T hSS hTop hd h₂ hcod]
    apply MSEqProvable.castChain_cong
    apply MSEqProvable.cong
    intro i
    have hiD : i.val < d.dom.length := (T.sig.dom_le_maxRep hSS hd).length_eq.symm ▸ i.isLt
    have hi₁ : i.val < (pre ++ a :: post).length := h₁.length_eq.symm ▸ hiD
    have hi₂ : i.val < (pre ++ a' :: post).length := h₂.length_eq.symm ▸ hiD
    by_cases hi : i.val = pre.length
    · have hdomi : d.dom[i.val]'hiD = si := by
        have hlenPre : pre.length = dsPre.length := hpre.length_eq
        simp only [hdom, hi, hlenPre, List.getElem_append_right (le_refl _), Nat.sub_self,
          List.getElem_cons_zero]
      have hleSi : si ≤ (T.sig.maxRep hSS hd).dom[i.val]'i.isLt :=
        hdomi ▸ forall₂_getElem (T.sig.dom_le_maxRep hSS hd) i.val hiD i.isLt
      have hL : trTermAt T hSS hTop
          ((forall₂_getElem h₁ i.val hi₁ hiD).mono
            (forall₂_getElem (T.sig.dom_le_maxRep hSS hd) i.val hiD i.isLt)) =
          trTermAt T hSS hTop (heq.hasSort.1.mono hleSi) := by
        have hget : (pre ++ a :: post)[i.val]'hi₁ = a := by simp [hi]
        have haux : ∀ {x y : RawTerm Op W} (hxy : x = y) {s' : S}
            (hx : x.HasSort T.sig varSort s') (hy : y.HasSort T.sig varSort s'),
            trTermAt T hSS hTop hx = trTermAt T hSS hTop hy := by
          intro _ _ hxy _ _ _; subst hxy; rfl
        exact haux hget _ _
      have hR : trTermAt T hSS hTop
          ((forall₂_getElem h₂ i.val hi₂ hiD).mono
            (forall₂_getElem (T.sig.dom_le_maxRep hSS hd) i.val hiD i.isLt)) =
          trTermAt T hSS hTop (heq.hasSort.2.mono hleSi) := by
        have hget : (pre ++ a' :: post)[i.val]'hi₂ = a' := by simp [hi]
        have haux : ∀ {x y : RawTerm Op W} (hxy : x = y) {s' : S}
            (hx : x.HasSort T.sig varSort s') (hy : y.HasSort T.sig varSort s'),
            trTermAt T hSS hTop hx = trTermAt T hSS hTop hy := by
          intro _ _ hxy _ _ _; subst hxy; rfl
        exact haux hget _ _
      rw [hL, hR]
      exact .trans (.symm (trTermAt_mono_provable hCore heq.hasSort.1 hleSi))
        (.trans (MSEqProvable.castChain_cong hleSi ih)
          (trTermAt_mono_provable hCore heq.hasSort.2 hleSi))
    · have hgetEq := getElem_append_cons_ne pre post a a' hi₁ hi₂ hi
      have haux : ∀ {x y : RawTerm Op W} (hxy : x = y) {s' : S}
          (hx : x.HasSort T.sig varSort s') (hy : y.HasSort T.sig varSort s'),
          trTermAt T hSS hTop hx = trTermAt T hSS hTop hy := by
        intro _ _ hxy _ _ _; subst hxy; rfl
      rw [haux hgetEq _ _]
      exact .refl _
  | @assoc d hd s hdom hcod ha t₁ t₂ t₃ h₁ h₂ h₃ =>
    have h12 : (RawTerm.app d.name [t₁, t₂]).HasSort T.sig varSort s :=
      .app hd.mem (hdom ▸ List.Forall₂.cons h₁ (.cons h₂ .nil)) (le_of_eq hcod)
    have h23 : (RawTerm.app d.name [t₂, t₃]).HasSort T.sig varSort s :=
      .app hd.mem (hdom ▸ List.Forall₂.cons h₂ (.cons h₃ .nil)) (le_of_eq hcod)
    have hL : (RawTerm.app d.name [.app d.name [t₁, t₂], t₃]).HasSort T.sig varSort s :=
      .app hd.mem (hdom ▸ List.Forall₂.cons h12 (.cons h₃ .nil)) (le_of_eq hcod)
    have hR : (RawTerm.app d.name [t₁, .app d.name [t₂, t₃]]).HasSort T.sig varSort s :=
      .app hd.mem (hdom ▸ List.Forall₂.cons h₁ (.cons h23 .nil)) (le_of_eq hcod)
    rw [trTermAt_proof_irrel T hSS hTop _ hL, trTermAt_proof_irrel T hSS hTop _ hR,
      trTermAt_binApp T hSS hTop hd hdom hcod h12 h₃,
      trTermAt_binApp T hSS hTop hd hdom hcod h₁ h23,
      trTermAt_binApp T hSS hTop hd hdom hcod h₁ h₂,
      trTermAt_binApp T hSS hTop hd hdom hcod h₂ h₃]
    let θ : ∀ x : AthenaVar V, MSTerm (trSig T hSS hTop) varSort s := fun x ↦ match x with
      | .inl _ => trTermAt T hSS hTop h₁
      | .inr 0 => trTermAt T hSS hTop h₁
      | .inr 1 => trTermAt T hSS hTop h₂
      | .inr 2 => trTermAt T hSS hTop h₃
    have hmem : (⟨fun _ ↦ s, s,
        binApp hd hdom hcod
          (binApp hd hdom hcod (.var (.inr 0)) (.var (.inr 1))) (.var (.inr 2)),
        binApp hd hdom hcod
          (.var (.inr 0)) (binApp hd hdom hcod (.var (.inr 1)) (.var (.inr 2)))⟩ :
        MSEquation (trSig T hSS hTop) (AthenaVar V)) ∈ trEqs T hSS hTop :=
      Or.inl (Or.inr (Or.inl ⟨d, hd, s, hdom, hcod, ha, rfl⟩))
    have hinst := MSEqProvable.inst (eqs := trEqs T hSS hTop) (varSort := varSort) hmem θ
    simpa only [binApp_subst, MSTerm.subst_var_apply, θ] using hinst
  | @comm d hd s hdom hcod ha t₁ t₂ h₁ h₂ =>
    have hL : (RawTerm.app d.name [t₁, t₂]).HasSort T.sig varSort s :=
      .app hd.mem (hdom ▸ List.Forall₂.cons h₁ (.cons h₂ .nil)) (le_of_eq hcod)
    have hR : (RawTerm.app d.name [t₂, t₁]).HasSort T.sig varSort s :=
      .app hd.mem (hdom ▸ List.Forall₂.cons h₂ (.cons h₁ .nil)) (le_of_eq hcod)
    rw [trTermAt_proof_irrel T hSS hTop _ hL, trTermAt_proof_irrel T hSS hTop _ hR,
      trTermAt_binApp T hSS hTop hd hdom hcod h₁ h₂,
      trTermAt_binApp T hSS hTop hd hdom hcod h₂ h₁]
    let θ : ∀ x : AthenaVar V, MSTerm (trSig T hSS hTop) varSort s := fun x ↦ match x with
      | .inl _ => trTermAt T hSS hTop h₁
      | .inr 0 => trTermAt T hSS hTop h₁
      | .inr 1 => trTermAt T hSS hTop h₂
      | .inr 2 => trTermAt T hSS hTop h₁
    have hmem : (⟨fun _ ↦ s, s,
        binApp hd hdom hcod (.var (.inr 0)) (.var (.inr 1)),
        binApp hd hdom hcod (.var (.inr 1)) (.var (.inr 0))⟩ :
        MSEquation (trSig T hSS hTop) (AthenaVar V)) ∈ trEqs T hSS hTop :=
      Or.inl (Or.inr (Or.inr (Or.inl ⟨d, hd, s, hdom, hcod, ha, rfl⟩)))
    have hinst := MSEqProvable.inst (eqs := trEqs T hSS hTop) (varSort := varSort) hmem θ
    simpa only [binApp_subst, MSTerm.subst_var_apply, θ] using hinst
  | @idLeft d hd s hdom hcod e he ha t ht =>
    have hL : (RawTerm.app d.name [e.liftGround, t]).HasSort T.sig varSort s :=
      .app hd.mem (hdom ▸ List.Forall₂.cons he.liftGround (.cons ht .nil)) (le_of_eq hcod)
    rw [trTermAt_proof_irrel T hSS hTop _ hL,
      trTermAt_binApp T hSS hTop hd hdom hcod he.liftGround ht,
      trTermAt_liftGround T hSS hTop he]
    have hmem : (⟨fun _ ↦ s, s,
        binApp hd hdom hcod (trTermAt T hSS hTop he).liftEmpty (.var (.inr 0)),
        .var (.inr 0)⟩ : MSEquation (trSig T hSS hTop) (AthenaVar V)) ∈ trEqs T hSS hTop :=
      Or.inl (Or.inr (Or.inr (Or.inr ⟨d, hd, s, hdom, hcod, e, he, ha, Or.inl rfl⟩)))
    have hinst := MSEqProvable.inst (eqs := trEqs T hSS hTop) (varSort := varSort)
      hmem (fun _ ↦ trTermAt T hSS hTop ht)
    simpa only [binApp_subst, MSTerm.subst_liftEmpty, MSTerm.subst_var_apply] using hinst
  | @idRight d hd s hdom hcod e he ha t ht =>
    have hL : (RawTerm.app d.name [t, e.liftGround]).HasSort T.sig varSort s :=
      .app hd.mem (hdom ▸ List.Forall₂.cons ht (.cons he.liftGround .nil)) (le_of_eq hcod)
    rw [trTermAt_proof_irrel T hSS hTop _ hL,
      trTermAt_binApp T hSS hTop hd hdom hcod ht he.liftGround,
      trTermAt_liftGround T hSS hTop he]
    have hmem : (⟨fun _ ↦ s, s,
        binApp hd hdom hcod (.var (.inr 0)) (trTermAt T hSS hTop he).liftEmpty,
        .var (.inr 0)⟩ : MSEquation (trSig T hSS hTop) (AthenaVar V)) ∈ trEqs T hSS hTop :=
      Or.inl (Or.inr (Or.inr (Or.inr ⟨d, hd, s, hdom, hcod, e, he, ha, Or.inr rfl⟩)))
    have hinst := MSEqProvable.inst (eqs := trEqs T hSS hTop) (varSort := varSort)
      hmem (fun _ ↦ trTermAt T hSS hTop ht)
    simpa only [binApp_subst, MSTerm.subst_liftEmpty, MSTerm.subst_var_apply] using hinst

/-- One sort-decreasing rewrite step `t →_E u` (with non-variable LHSs) preserves least sort
weakly and translates to `trTermAt ht_least =_β trTermAt hu_at_least`. -/
public theorem rewriteStepE_trTermAt {S : Type u} {Op : Type v} {V : Type w} {W : Type w'}
    [PartialOrder S] (T : OSTheory S Op V) (hSS : T.sig.StrictlySensible) (hTop : HasKindTop S)
    (hSD : T.IsSortDecreasing) (hNonVar : T.HasNonVarLHS)
    {varSort : W → S} {t u : RawTerm Op W} (hstep : RewriteStepE T varSort t u)
    (ht : ∃ s, t.HasSort T.sig varSort s) :
    ∃ (hu : u.HasSort T.sig varSort (t.leastSort hSS.stronglySensible ht)),
      MSEqProvable (trEqs T hSS hTop) varSort
        (trTermAt T hSS hTop (t.hasSort_leastSort hSS.stronglySensible ht))
        (trTermAt T hSS hTop hu) := by
  have hCore : coreEquations T hSS hTop ⊆ trEqs T hSS hTop :=
    Set.Subset.trans Set.subset_union_left Set.subset_union_left
  induction hstep with
  | @root eq heq θ hθ =>
    obtain ⟨op, args, hlhsApp⟩ := hNonVar eq heq
    have hlsEq : (eq.lhs.subst θ).leastSort hSS.stronglySensible ht =
        eq.lhs.leastSort hSS.stronglySensible ⟨eq.lhsSort, eq.lhs_hasSort⟩ := by
      have hls := RawTerm.leastSort_subst_app hSS.stronglySensible hθ (op := op) (args := args)
        (hlhsApp ▸ ⟨eq.lhsSort, eq.lhs_hasSort⟩) (hlhsApp ▸ ht)
      have haux : ∀ {a b : RawTerm Op V} (hab : a = b)
          (ha : ∃ s, a.HasSort T.sig eq.varSort s)
          (hb : ∃ s, b.HasSort T.sig eq.varSort s)
          (ha' : ∃ s, (a.subst θ).HasSort T.sig varSort s)
          (hb' : ∃ s, (b.subst θ).HasSort T.sig varSort s),
          (b.subst θ).leastSort hSS.stronglySensible hb' = b.leastSort hSS.stronglySensible hb →
          (a.subst θ).leastSort hSS.stronglySensible ha' = a.leastSort hSS.stronglySensible ha := by
        intro _ _ hab _ _ _ _ h; subst hab; exact h
      exact haux hlhsApp _ _ _ _ hls
    have hTarget : eqTargetSort hSS.stronglySensible hTop eq =
        eq.lhs.leastSort hSS.stronglySensible ⟨eq.lhsSort, eq.lhs_hasSort⟩ :=
      eqTargetSort_of_sortDecreasing hSS.stronglySensible hTop eq (hSD eq heq)
    have hrhsT : eq.rhs.HasSort T.sig eq.varSort
        (eq.lhs.leastSort hSS.stronglySensible ⟨eq.lhsSort, eq.lhs_hasSort⟩) :=
      hTarget ▸ eqTargetSort_rhs_hasSort hSS.stronglySensible hTop eq
    have hu : (eq.rhs.subst θ).HasSort T.sig varSort
        ((eq.lhs.subst θ).leastSort hSS.stronglySensible ht) :=
      hlsEq.symm ▸ hrhsT.subst hθ
    refine ⟨hu, ?_⟩
    have hmem : (⟨liftVarSort eq.varSort eq.lhsSort, eqTargetSort hSS.stronglySensible hTop eq,
        liftAthenaTerm
          (trTermAt T hSS hTop (eqTargetSort_lhs_hasSort hSS.stronglySensible hTop eq)),
        liftAthenaTerm
          (trTermAt T hSS hTop (eqTargetSort_rhs_hasSort hSS.stronglySensible hTop eq))⟩ :
        MSEquation (trSig T hSS hTop) (AthenaVar V)) ∈ trEqs T hSS hTop :=
      Or.inr ⟨eq, heq, rfl⟩
    let σ : ∀ x : AthenaVar V,
        MSTerm (trSig T hSS hTop) varSort (liftVarSort eq.varSort eq.lhsSort x) := fun x ↦
      match x with
      | .inl v => trTermAt T hSS hTop (hθ v)
      | .inr _ => trTermAt T hSS hTop (eq.lhs_hasSort.subst hθ)
    have hinst := MSEqProvable.inst (eqs := trEqs T hSS hTop) (varSort := varSort) hmem σ
    rw [liftAthenaTerm_subst, liftAthenaTerm_subst] at hinst
    have hSubL :=
      trTermAt_subst_provable hCore hθ (eqTargetSort_lhs_hasSort hSS.stronglySensible hTop eq)
    have hSubR :=
      trTermAt_subst_provable hCore hθ (eqTargetSort_rhs_hasSort hSS.stronglySensible hTop eq)
    have hEqAtTarget : MSEqProvable (trEqs T hSS hTop) varSort
        (trTermAt T hSS hTop ((eqTargetSort_lhs_hasSort hSS.stronglySensible hTop eq).subst hθ))
        (trTermAt T hSS hTop ((eqTargetSort_rhs_hasSort hSS.stronglySensible hTop eq).subst hθ)) :=
      .trans (.symm hSubL) (.trans hinst hSubR)
    have hSortEq : eqTargetSort hSS.stronglySensible hTop eq =
        (eq.lhs.subst θ).leastSort hSS.stronglySensible ht :=
      hTarget.trans hlsEq.symm
    have hCast : ∀ {s₁ s₂ : S} (hs : s₁ = s₂)
        (hl₁ : (eq.lhs.subst θ).HasSort T.sig varSort s₁)
        (hr₁ : (eq.rhs.subst θ).HasSort T.sig varSort s₁)
        (hl₂ : (eq.lhs.subst θ).HasSort T.sig varSort s₂)
        (hr₂ : (eq.rhs.subst θ).HasSort T.sig varSort s₂),
        MSEqProvable (trEqs T hSS hTop) varSort
          (trTermAt T hSS hTop hl₁) (trTermAt T hSS hTop hr₁) →
        MSEqProvable (trEqs T hSS hTop) varSort
          (trTermAt T hSS hTop hl₂) (trTermAt T hSS hTop hr₂) := by
      intro _ _ hs _ _ _ _ h; subst hs; exact h
    exact hCast hSortEq _ _ _ _ hEqAtTarget
  | @cong d hd pre post a a' hargs hargs' hstep ih =>
    have hlsL : (RawTerm.app d.name (pre ++ a :: post)).leastSort hSS.stronglySensible ht = d.cod :=
      RawTerm.leastSort_app hSS.stronglySensible hd hargs ht
    have hu : (RawTerm.app d.name (pre ++ a' :: post)).HasSort T.sig varSort
        ((RawTerm.app d.name (pre ++ a :: post)).leastSort hSS.stronglySensible ht) :=
      hlsL.symm ▸ .app hd hargs' (le_refl _)
    refine ⟨hu, ?_⟩
    have hStepAtCod : MSEqProvable (trEqs T hSS hTop) varSort
        (trTermAt T hSS hTop (.app hd hargs (le_refl d.cod)))
        (trTermAt T hSS hTop (.app hd hargs' (le_refl d.cod))) := by
      rw [trTermAt_app T hSS hTop hd hargs (le_refl d.cod),
        trTermAt_app T hSS hTop hd hargs' (le_refl d.cod)]
      apply MSEqProvable.castChain_cong
      apply MSEqProvable.cong
      intro i
      have hiD : i.val < d.dom.length := (T.sig.dom_le_maxRep hSS hd).length_eq.symm ▸ i.isLt
      have hi₁ : i.val < (pre ++ a :: post).length := hargs.length_eq.symm ▸ hiD
      have hi₂ : i.val < (pre ++ a' :: post).length := hargs'.length_eq.symm ▸ hiD
      by_cases hi : i.val = pre.length
      · have haSort : a.HasSort T.sig varSort (d.dom[i.val]'hiD) := by
          have hget := forall₂_getElem hargs i.val hi₁ hiD
          simpa [hi] using hget
        obtain ⟨ha'Sort, haEq⟩ := ih ⟨_, haSort⟩
        have hleSi : a.leastSort hSS.stronglySensible ⟨_, haSort⟩ ≤
            (T.sig.maxRep hSS hd).dom[i.val]'i.isLt :=
          le_trans (a.leastSort_le hSS.stronglySensible ⟨_, haSort⟩ haSort)
            (forall₂_getElem (T.sig.dom_le_maxRep hSS hd) i.val hiD i.isLt)
        have hL : trTermAt T hSS hTop
            ((forall₂_getElem hargs i.val hi₁ hiD).mono
              (forall₂_getElem (T.sig.dom_le_maxRep hSS hd) i.val hiD i.isLt)) =
            trTermAt T hSS hTop
              ((a.hasSort_leastSort hSS.stronglySensible ⟨_, haSort⟩).mono hleSi) := by
          have hget : (pre ++ a :: post)[i.val]'hi₁ = a := by simp [hi]
          have haux : ∀ {x y : RawTerm Op W} (hxy : x = y) {s' : S}
              (hx : x.HasSort T.sig varSort s') (hy : y.HasSort T.sig varSort s'),
              trTermAt T hSS hTop hx = trTermAt T hSS hTop hy := by
            intro _ _ hxy _ _ _; subst hxy; rfl
          exact haux hget _ _
        have hR : trTermAt T hSS hTop
            ((forall₂_getElem hargs' i.val hi₂ hiD).mono
              (forall₂_getElem (T.sig.dom_le_maxRep hSS hd) i.val hiD i.isLt)) =
            trTermAt T hSS hTop (ha'Sort.mono hleSi) := by
          have hget : (pre ++ a' :: post)[i.val]'hi₂ = a' := by simp [hi]
          have haux : ∀ {x y : RawTerm Op W} (hxy : x = y) {s' : S}
              (hx : x.HasSort T.sig varSort s') (hy : y.HasSort T.sig varSort s'),
              trTermAt T hSS hTop hx = trTermAt T hSS hTop hy := by
            intro _ _ hxy _ _ _; subst hxy; rfl
          exact haux hget _ _
        rw [hL, hR]
        exact .trans (.symm (trTermAt_mono_provable hCore _ hleSi))
          (.trans (MSEqProvable.castChain_cong hleSi haEq) (trTermAt_mono_provable hCore _ hleSi))
      · have hgetEq := getElem_append_cons_ne pre post a a' hi₁ hi₂ hi
        have haux : ∀ {x y : RawTerm Op W} (hxy : x = y) {s' : S}
            (hx : x.HasSort T.sig varSort s') (hy : y.HasSort T.sig varSort s'),
            trTermAt T hSS hTop hx = trTermAt T hSS hTop hy := by
          intro _ _ hxy _ _ _; subst hxy; rfl
        rw [haux hgetEq _ _]
        exact .refl _
    have hCast : ∀ {s₁ s₂ : S} (hs : s₁ = s₂)
        (hl₁ : (RawTerm.app d.name (pre ++ a :: post)).HasSort T.sig varSort s₁)
        (hr₁ : (RawTerm.app d.name (pre ++ a' :: post)).HasSort T.sig varSort s₁)
        (hl₂ : (RawTerm.app d.name (pre ++ a :: post)).HasSort T.sig varSort s₂)
        (hr₂ : (RawTerm.app d.name (pre ++ a' :: post)).HasSort T.sig varSort s₂),
        MSEqProvable (trEqs T hSS hTop) varSort
          (trTermAt T hSS hTop hl₁) (trTermAt T hSS hTop hr₁) →
        MSEqProvable (trEqs T hSS hTop) varSort
          (trTermAt T hSS hTop hl₂) (trTermAt T hSS hTop hr₂) := by
      intro _ _ hs _ _ _ _ h; subst hs; exact h
    exact hCast hlsL.symm _ _ _ _ hStepAtCod

/-- Multi-step rewriting modulo `A` at sort bound `k` preserves `trTermAt` at `k`. -/
public theorem rewriteModAStar_trTermAt {S : Type u} {Op : Type v} {V : Type w} {W : Type w'}
    [PartialOrder S] (T : OSTheory S Op V) (hSS : T.sig.StrictlySensible) (hTop : HasKindTop S)
    (hSD : T.IsSortDecreasing) (hNonVar : T.HasNonVarLHS)
    {varSort : W → S} {k : S} {t u : RawTerm Op W}
    (hstar : RewriteModAStar T varSort k t u)
    (ht : t.HasSort T.sig varSort k) :
    ∃ (hu : u.HasSort T.sig varSort k),
      MSEqProvable (trEqs T hSS hTop) varSort
        (trTermAt T hSS hTop ht) (trTermAt T hSS hTop hu) := by
  have hCore : coreEquations T hSS hTop ⊆ trEqs T hSS hTop :=
    Set.Subset.trans Set.subset_union_left Set.subset_union_left
  induction hstar with
  | refl => exact ⟨ht, .refl _⟩
  | tail _ hstep ih =>
    obtain ⟨_, htb⟩ := ih
    obtain ⟨t₁, t₂, ha₁, hrew, ha₂⟩ := hstep
    have hEq₁ := aEquiv_trTermAt T hSS hTop ha₁
    obtain ⟨ht₂AtLeast, hEqRew⟩ :=
      rewriteStepE_trTermAt T hSS hTop hSD hNonVar hrew ⟨k, ha₁.hasSort.2⟩
    have hleK : t₁.leastSort hSS.stronglySensible ⟨k, ha₁.hasSort.2⟩ ≤ k :=
      t₁.leastSort_le hSS.stronglySensible ⟨k, ha₁.hasSort.2⟩ ha₁.hasSort.2
    have hEqRewK : MSEqProvable (trEqs T hSS hTop) varSort
        (trTermAt T hSS hTop ha₁.hasSort.2)
        (trTermAt T hSS hTop (ht₂AtLeast.mono hleK)) :=
      .trans (.symm (trTermAt_mono_provable hCore _ hleK))
        (.trans (MSEqProvable.castChain_cong hleK hEqRew) (trTermAt_mono_provable hCore _ hleK))
    have hEq₂ := aEquiv_trTermAt T hSS hTop ha₂
    refine ⟨ha₂.hasSort.2, ?_⟩
    exact .trans htb (.trans hEq₁ (.trans hEqRewK hEq₂))

/-- **Theorem `theo:correquality` (Sharp Repair A' — open terms under confluence modulo `A`)**:
for a strictly sensible, sort-decreasing, non-variable-LHS (e.g., operationally terminating)
theory that is confluent modulo `A` in variable context `varSort`, equational provability in
`ℰ` coincides with many-sorted equational provability in `tr(ℰ)` (and with FOL provability
under `β`). -/
public theorem equationalProvability_open_confluent {S : Type u} {Op : Type v} {V : Type w}
    {W : Type w'} [PartialOrder S] (T : OSTheory S Op V) (hSS : T.sig.StrictlySensible)
    (hTop : HasKindTop S) (hSD : T.IsSortDecreasing) (hNonVar : T.HasNonVarLHS)
    {varSort : W → S} (hConf : T.IsConfluentModA hTop W varSort)
    {t u : RawTerm Op W} {s₁ s₂ : S}
    (ht : t.HasSort T.sig varSort s₁) (hu : u.HasSort T.sig varSort s₂)
    (hkind : SameKind s₁ s₂) :
    OSEqProvable T varSort t u ↔
      MSEqProvable (trEqs T hSS hTop) varSort
        (trTermKind T hSS hTop ht)
        ((kindTop_eq_of_sameKind hTop hkind).symm ▸ trTermKind T hSS hTop hu) := by
  constructor
  · intro hos
    obtain ⟨w₁, w₂, hstar₁, hstar₂, haEq⟩ := hConf ht hu hos
    have huK : u.HasSort T.sig varSort (kindTop hTop s₁) :=
      hu.mono (le_kindTop_of_sameKind hTop hkind)
    obtain ⟨_, hEq₁⟩ := rewriteModAStar_trTermAt T hSS hTop hSD hNonVar hstar₁
      (ht.mono (self_le_kindTop hTop s₁))
    obtain ⟨_, hEq₂⟩ := rewriteModAStar_trTermAt T hSS hTop hSD hNonVar hstar₂ huK
    have hEqW := aEquiv_trTermAt T hSS hTop haEq
    have hcast : ((kindTop_eq_of_sameKind hTop hkind).symm ▸ trTermKind T hSS hTop hu) =
        trTermAt T hSS hTop huK := by
      have haux : ∀ {k₁ k₂ : S} (hk : k₂ = k₁)
          (h₁ : u.HasSort T.sig varSort k₂) (h₂ : u.HasSort T.sig varSort k₁),
          hk ▸ trTermAt T hSS hTop h₁ = trTermAt T hSS hTop h₂ := by
        intro _ _ hk _ _; subst hk; rfl
      exact haux (kindTop_eq_of_sameKind hTop hkind).symm _ _
    rw [hcast]
    exact .trans hEq₁ (.trans hEqW (.symm hEq₂))
  · exact equationalProvability_backward T hSS hTop ht hu hkind

/-- **Theorem `theo:correquality` (Sharp Repair A — ground terms under all standing Maude
functional-module hypotheses)**: for a strictly sensible, sort-decreasing, operationally
terminating, ground-confluent theory `ℰ = (Σ, E ∪ A)`, two ground terms of the same kind are
equal in `ℰ` iff their translations are provably equal in Athena under `tr(ℰ) = (β, γ)`. -/
public theorem equationalProvability_ground {S : Type u} {Op : Type v} {V : Type w}
    [PartialOrder S] (T : OSTheory S Op V) (hSS : T.sig.StrictlySensible) (hTop : HasKindTop S)
    (hSD : T.IsSortDecreasing) (hTerm : T.IsOperationallyTerminating)
    (hGC : T.IsGroundConfluentModA hTop)
    {t u : RawTerm Op Empty} {s₁ s₂ : S}
    (ht : t.HasSort T.sig Empty.elim s₁) (hu : u.HasSort T.sig Empty.elim s₂)
    (hkind : SameKind s₁ s₂) :
    OSEqProvable T Empty.elim t u ↔
      MSEqProvable (trEqs T hSS hTop) Empty.elim
        (trTermKind T hSS hTop ht)
        ((kindTop_eq_of_sameKind hTop hkind).symm ▸ trTermKind T hSS hTop hu) :=
  equationalProvability_open_confluent T hSS hTop hSD
    (T.hasNonVarLHS_of_terminating hSD hTerm) hGC ht hu hkind

/-- Setoid of ground order-sorted terms of sort `k` modulo `OSEqProvable`. -/
@[expose]
public def osKindSetoid {S : Type u} {Op : Type v} {V : Type w} [PartialOrder S]
    (T : OSTheory S Op V) (k : S) :
    Setoid { t : RawTerm Op Empty // t.HasSort T.sig Empty.elim k } where
  r a b := OSEqProvable T Empty.elim a.val b.val
  iseqv := ⟨fun a ↦ .refl a.property, fun h ↦ .symm h, fun h₁ h₂ ↦ .trans h₁ h₂⟩

/-- **Initial algebra bijection at kind `k` (`main.tex:1245-1255`)**: under the standing Maude
hypotheses, the equivalence classes of ground order-sorted terms of kind `k` in `T_{Σ/(E ∪ A)}`
are in explicit bijection with the equivalence classes of ground Athena terms of sort `k` in
`T_{γ/β_eq}`. -/
public noncomputable def initialAlgebra_kind_equiv {S : Type u} {Op : Type v} {V : Type w}
    [PartialOrder S] (T : OSTheory S Op V) (hSS : T.sig.StrictlySensible) (hTop : HasKindTop S)
    (hSD : T.IsSortDecreasing) (hTerm : T.IsOperationallyTerminating)
    (hGC : T.IsGroundConfluentModA hTop) (s : S) :
    Quotient (osKindSetoid T (kindTop hTop s)) ≃
      Quotient (termSetoid (trEqs T hSS hTop) Empty.elim (kindTop hTop s)) where
  toFun := Quotient.lift
    (fun a ↦ Quotient.mk (termSetoid (trEqs T hSS hTop) Empty.elim (kindTop hTop s))
      (trTermAt T hSS hTop a.property))
    (fun a b hab ↦ by
      apply Quotient.sound
      have heq := (equationalProvability_ground T hSS hTop hSD hTerm hGC
        a.property b.property (sameKind_refl _)).mp hab
      have htr : ∀ (x : { t : RawTerm Op Empty // t.HasSort T.sig Empty.elim (kindTop hTop s) }),
          (kindTop_kindTop hTop s) ▸ trTermKind T hSS hTop x.property =
            trTermAt T hSS hTop x.property := by
        intro x
        have haux : ∀ {k₁ k₂ : S} (hk : k₁ = k₂)
            (h₁ : x.val.HasSort T.sig Empty.elim k₁) (h₂ : x.val.HasSort T.sig Empty.elim k₂),
            hk ▸ trTermAt T hSS hTop h₁ = trTermAt T hSS hTop h₂ := by
          intro _ _ hk _ _; subst hk; rfl
        exact haux (kindTop_kindTop hTop s) _ _
      have hcast : ∀ {k₁ k₂ : S} (hk : k₁ = k₂)
          {m₁ m₂ : MSTerm (trSig T hSS hTop) Empty.elim k₁},
          MSEqProvable (trEqs T hSS hTop) Empty.elim m₁ m₂ →
          MSEqProvable (trEqs T hSS hTop) Empty.elim (hk ▸ m₁) (hk ▸ m₂) := by
        intro _ _ hk _ _ h; subst hk; exact h
      have h' := hcast (kindTop_kindTop hTop s) heq
      rw [htr a, htr b] at h'
      exact h')
  invFun := Quotient.lift
    (fun m ↦ Quotient.mk (osKindSetoid T (kindTop hTop s)) ⟨eraseTerm m, eraseTerm_hasSort m⟩)
    (fun _ _ h ↦ Quotient.sound (eraseTerm_of_msEqProvable h))
  left_inv := fun q ↦ Quotient.inductionOn q fun a ↦ by
    apply Quotient.sound
    change OSEqProvable T Empty.elim (eraseTerm (trTermAt T hSS hTop a.property)) a.val
    rw [eraseTerm_trTermAt T hSS hTop a.property]
    exact .refl a.property
  right_inv := fun q ↦ Quotient.inductionOn q fun m ↦ by
    apply Quotient.sound
    have hCore : coreEquations T hSS hTop ⊆ trEqs T hSS hTop :=
      Set.Subset.trans Set.subset_union_left Set.subset_union_left
    exact MSEqProvable.symm (trTermAt_eraseTerm_provable hCore m)

end

end Papers.arxiv_2604_19475
