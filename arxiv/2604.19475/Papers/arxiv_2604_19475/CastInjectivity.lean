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

public import Papers.arxiv_2604_19475.EquationalProvability

/-!
# Unconditional Open-Term Equational Provability via Cast Injectivity (Theorem 1, Repair B)

This module formalizes the first-order cast-injectivity repair of Theorem `theo:correquality`
(Equational Provability) of Sanabria, Varela, Rocha, and Cardozo, *Equational and Inductive
Reasoning for Maude in Athena* (`arXiv:2604.19475`, Section 3.2).

When the translated Athena assumption base `β` is augmented with the universal Horn axioms
asserting injectivity of every strict subsort cast `Cast_{s → s'}` (`β⁺ = β ∪ castInjAxioms`),
the equational provability equivalence
`t =_ℰ u ↔ β⁺ ⊢_FOL tr_T^k(t) = tr_T^k(u)`
holds **unconditionally** for all open terms in every strictly sensible order-sorted equational
theory with kind tops — without requiring confluence, sort-decreasingness, operational
termination, or sufficient completeness.

## Main definitions

- `castInjAxioms`: universal Horn axioms `Cast_{s → s'}(x) = Cast_{s → s'}(y) ⇒ x = y` for all
  `s < s'`.
- `trAxiomsWithCastInj`: the augmented Athena assumption base `β⁺ = β ∪ castInjAxioms`.
- `osOpenSetoid`, `osQuotientMSAlgebra`: the open order-sorted term quotient algebra viewed as
  a many-sorted `trSig`-algebra satisfying `β⁺`.

## Main results

- `castChain_inj_fol`: injectivity of `castChain` inside `MSFOLProvable` over any assumption base
  containing `castInjAxioms`.
- `osQuotientMSAlgebra_satisfies`: `osQuotientMSAlgebra` is a Tarski model of `β⁺`.
- `equationalProvability_with_castInj`: unconditional open-term equivalence
  `t =_ℰ u ↔ β⁺ ⊢_FOL tr_T^k(t) = tr_T^k(u)` (and semantic equivalence over models of `β⁺`).
-/

namespace Papers.arxiv_2604_19475

public section

universe u v w w'

/-! ### Cast-injectivity axioms `castInjAxioms` and augmented base `β⁺` -/

/-- Universal Horn axioms asserting injectivity of every explicit strict subsort cast
`Cast_{src → dst}(x) = Cast_{src → dst}(y) ⇒ x = y`. -/
@[expose]
public def castInjAxioms {S : Type u} {Op : Type v} {V : Type w} [PartialOrder S]
    (T : OSTheory S Op V) (hSS : T.sig.StrictlySensible) (hTop : HasKindTop S) :
    Set (MSOpenAxiom (trSig T hSS hTop) (AthenaVar V)) :=
  { ax | ∃ (src dst : S) (hlt : src < dst),
      ax = ⟨fun _ ↦ src,
        .imp
          (.equal (castApp hlt (MSTerm.var (.inr 0))).toNilCtx
            (castApp hlt (MSTerm.var (.inr 1))).toNilCtx)
          (.equal (MSTerm.var (varSort := fun _ ↦ src) (.inr 0)).toNilCtx
            (MSTerm.var (varSort := fun _ ↦ src) (.inr 1)).toNilCtx)⟩ }

/-- Augmented translated Athena assumption base `β⁺ = β ∪ castInjAxioms`. -/
@[expose]
public noncomputable def trAxiomsWithCastInj {S : Type u} {Op : Type v} {V : Type w}
    [PartialOrder S] (T : OSTheory S Op V) (hSS : T.sig.StrictlySensible) (hTop : HasKindTop S) :
    Set (MSOpenAxiom (trSig T hSS hTop) (AthenaVar V)) :=
  trAxioms T hSS hTop ∪ castInjAxioms T hSS hTop

/-- Injectivity of `castApp` in `MSFOLProvable` whenever `Γ` contains `castInjAxioms`. -/
public theorem castApp_inj_fol {S : Type u} {Op : Type v} {V : Type w} {W : Type w'}
    [PartialOrder S] {T : OSTheory S Op V} {hSS : T.sig.StrictlySensible} {hTop : HasKindTop S}
    {Γ : Set (MSOpenAxiom (trSig T hSS hTop) (AthenaVar V))}
    (hInj : castInjAxioms T hSS hTop ⊆ Γ)
    {varSort : W → S} {src dst : S} (hlt : src < dst)
    {t u : MSTerm (trSig T hSS hTop) varSort src}
    (h : MSFOLProvable Γ varSort (.equal (castApp hlt t).toNilCtx (castApp hlt u).toNilCtx)) :
    MSFOLProvable Γ varSort (.equal t.toNilCtx u.toNilCtx) := by
  let ax : MSOpenAxiom (trSig T hSS hTop) (AthenaVar V) :=
    ⟨fun _ ↦ src,
      .imp
        (.equal (castApp hlt (MSTerm.var (.inr 0))).toNilCtx
          (castApp hlt (MSTerm.var (.inr 1))).toNilCtx)
        (.equal (MSTerm.var (varSort := fun _ ↦ src) (.inr 0)).toNilCtx
          (MSTerm.var (varSort := fun _ ↦ src) (.inr 1)).toNilCtx)⟩
  have hmem : ax ∈ Γ := hInj ⟨src, dst, hlt, rfl⟩
  let θ : ∀ x : AthenaVar V, MSTerm (trSig T hSS hTop) varSort src := fun x ↦ match x with
    | .inl _ => t
    | .inr 0 => t
    | .inr 1 => u
    | .inr 2 => t
  have hinst := MSFOLProvable.instAxiom (Γ := Γ) (varSort := varSort) hmem θ
  have hEq : ax.body.substFree θ =
      .imp (.equal (castApp hlt t).toNilCtx (castApp hlt u).toNilCtx)
        (.equal t.toNilCtx u.toNilCtx) := by
    simp only [ax, MSBoundedFormula.substFree_imp, MSBoundedFormula.substFree_equal,
      castApp_subst, MSTerm.subst_var_apply, θ]
  rw [hEq] at hinst
  exact .mp hinst h

/-- Injectivity of `castChain` in `MSFOLProvable` whenever `Γ` contains `castInjAxioms`. -/
public theorem castChain_inj_fol {S : Type u} {Op : Type v} {V : Type w} {W : Type w'}
    [PartialOrder S] {T : OSTheory S Op V} {hSS : T.sig.StrictlySensible} {hTop : HasKindTop S}
    {Γ : Set (MSOpenAxiom (trSig T hSS hTop) (AthenaVar V))}
    (hInj : castInjAxioms T hSS hTop ⊆ Γ)
    {varSort : W → S} {src dst : S} (hle : src ≤ dst)
    {t u : MSTerm (trSig T hSS hTop) varSort src}
    (h : MSFOLProvable Γ varSort (.equal (castChain hle t).toNilCtx (castChain hle u).toNilCtx)) :
    MSFOLProvable Γ varSort (.equal t.toNilCtx u.toNilCtx) := by
  classical
  by_cases heq : src = dst
  · subst heq
    simpa only [castChain_refl] using h
  · have hlt : src < dst := lt_of_le_of_ne hle heq
    rw [castChain_of_lt hlt, castChain_of_lt hlt] at h
    exact castApp_inj_fol hInj hlt h

/-! ### Open order-sorted quotient algebra as a model of `β⁺` -/

/-- Setoid of well-sorted open terms of sort `s` modulo `OSEqProvable`. -/
@[expose]
public def osOpenSetoid {S : Type u} {Op : Type v} {V : Type w} {W : Type w'} [PartialOrder S]
    (T : OSTheory S Op V) (varSort : W → S) (s : S) :
    Setoid { t : RawTerm Op W // t.HasSort T.sig varSort s } where
  r a b := OSEqProvable T varSort a.val b.val
  iseqv := ⟨fun a ↦ .refl a.property, fun h ↦ .symm h, fun h₁ h₂ ↦ .trans h₁ h₂⟩

/-- The open order-sorted term quotient algebra `T_{Σ/(E ∪ A)}(W)` viewed as a many-sorted
`trSig`-algebra: subsort casts act as the canonical inclusion `[t]_s ↦ [t]_{s'}` (which is
injective because equality in `OSEqProvable` is untyped across subsorts), and membership
predicates are interpreted as `True`. -/
public noncomputable abbrev osQuotientMSAlgebra {S : Type u} {Op : Type v} {V : Type w}
    {W : Type w'} [PartialOrder S]
    (T : OSTheory S Op V) (hSS : T.sig.StrictlySensible) (hTop : HasKindTop S)
    (varSort : W → S) : MSAlgebra (trSig T hSS hTop) where
  carrier s := Quotient (osOpenSetoid T varSort s)
  evalFunc sym args := match sym with
    | .op d hMax =>
      Quotient.mk (osOpenSetoid T varSort d.cod)
        ⟨.app d.name (List.ofFn fun i : Fin d.dom.length ↦ (Quotient.out (args i)).val),
          .app hMax.mem
            (forall₂_of_getElem (by simp) fun i _ hi₂ ↦ by
              simpa using (Quotient.out (args ⟨i, hi₂⟩)).property)
            (le_refl _)⟩
    | .cast _ _ hlt =>
      Quotient.mk (osOpenSetoid T varSort _)
        ⟨(Quotient.out (args ⟨0, Nat.zero_lt_succ 0⟩)).val,
          (Quotient.out (args ⟨0, Nat.zero_lt_succ 0⟩)).property.mono (le_of_lt hlt)⟩
  evalPred _ _ := True

/-- Evaluation in `osQuotientMSAlgebra` under an arbitrary assignment `ρ` yields the equivalence
class of the erased term substituted with `Quotient.out ∘ ρ`. -/
public theorem eval_osQuotientMSAlgebra_gen {S : Type u} {Op : Type v} {V : Type w}
    {W : Type w'} {U : Type*} [PartialOrder S]
    (T : OSTheory S Op V) (hSS : T.sig.StrictlySensible) (hTop : HasKindTop S)
    (varSortW : W → S) (varSortU : U → S)
    (ρ : ∀ x : U, Quotient (osOpenSetoid T varSortW (varSortU x)))
    {s : S} (m : MSTerm (trSig T hSS hTop) varSortU s) :
    m.eval (osQuotientMSAlgebra T hSS hTop varSortW) ρ =
      Quotient.mk (osOpenSetoid T varSortW s)
        ⟨(eraseTerm m).subst (fun x ↦ (Quotient.out (ρ x)).val),
          (eraseTerm_hasSort m).subst (fun x ↦ (Quotient.out (ρ x)).property)⟩ := by
  induction m with
  | var x =>
    simp only [MSTerm.eval_var, eraseTerm_var, RawTerm.subst_var_apply]
    exact (Quotient.out_eq (ρ x)).symm
  | app sym args ih =>
    cases sym with
    | op d hMax =>
      rw [MSTerm.eval_app]
      simp only [osQuotientMSAlgebra, eraseTerm_op, RawTerm.subst_app_apply, List.map_ofFn]
      apply Quotient.sound
      change OSEqProvable T varSortW _ _
      refine OSEqProvable.congList hMax.mem
        (forall₂_of_getElem (by simp) fun i _ hi₂ ↦ by
          simp only [List.getElem_ofFn]
          exact (Quotient.out
            ((args ⟨i, hi₂⟩).eval (osQuotientMSAlgebra T hSS hTop varSortW) ρ)).property)
        (forall₂_of_getElem (by simp) fun i _ hi₂ ↦ by
          simpa using ((eraseTerm_hasSort (args ⟨i, hi₂⟩)).subst
            (fun x ↦ (Quotient.out (ρ x)).property)))
        (forall₂_of_getElem (by simp) fun i hi₁ _ ↦ ?_)
      have hiD : i < d.dom.length := by simpa using hi₁
      simp only [List.getElem_ofFn, Function.comp_apply]
      have harg := ih ⟨i, hiD⟩
      have hq : Quotient.mk (osOpenSetoid T varSortW (d.dom[i]'hiD))
          (Quotient.out ((args ⟨i, hiD⟩).eval (osQuotientMSAlgebra T hSS hTop varSortW) ρ)) =
          Quotient.mk (osOpenSetoid T varSortW (d.dom[i]'hiD))
            ⟨(eraseTerm (args ⟨i, hiD⟩)).subst (fun x ↦ (Quotient.out (ρ x)).val),
              (eraseTerm_hasSort (args ⟨i, hiD⟩)).subst
                (fun x ↦ (Quotient.out (ρ x)).property)⟩ := by
        rw [Quotient.out_eq, harg]
        rfl
      exact Quotient.exact hq
    | cast src dst hlt =>
      rw [MSTerm.eval_app]
      dsimp only [osQuotientMSAlgebra]
      apply Quotient.sound
      change OSEqProvable T varSortW _ _
      dsimp only
      rw [eraseTerm_cast]
      have harg := ih ⟨0, Nat.zero_lt_succ 0⟩
      have hq : Quotient.mk (osOpenSetoid T varSortW src)
          (Quotient.out ((args ⟨0, Nat.zero_lt_succ 0⟩).eval
            (osQuotientMSAlgebra T hSS hTop varSortW) ρ)) =
          Quotient.mk (osOpenSetoid T varSortW src)
            ⟨(eraseTerm (args ⟨0, Nat.zero_lt_succ 0⟩)).subst
                (fun x ↦ (Quotient.out (ρ x)).val),
              (eraseTerm_hasSort (args ⟨0, Nat.zero_lt_succ 0⟩)).subst
                (fun x ↦ (Quotient.out (ρ x)).property)⟩ := by
        rw [Quotient.out_eq, harg]
        rfl
      exact Quotient.exact hq

/-- Evaluation in `osQuotientMSAlgebra` under the canonical variable assignment `x ↦ [.var x]`
yields `[eraseTerm m]`. -/
public theorem eval_osQuotientMSAlgebra {S : Type u} {Op : Type v} {V : Type w} {W : Type w'}
    [PartialOrder S] (T : OSTheory S Op V) (hSS : T.sig.StrictlySensible) (hTop : HasKindTop S)
    (varSort : W → S) {s : S} (m : MSTerm (trSig T hSS hTop) varSort s) :
    m.eval (osQuotientMSAlgebra T hSS hTop varSort)
      (fun x ↦ Quotient.mk (osOpenSetoid T varSort (varSort x)) ⟨.var x, .var (le_refl _)⟩) =
      Quotient.mk (osOpenSetoid T varSort s) ⟨eraseTerm m, eraseTerm_hasSort m⟩ := by
  rw [eval_osQuotientMSAlgebra_gen]
  apply Quotient.sound
  change OSEqProvable T varSort _ _
  have hsub : ∀ {t : RawTerm Op W} {s' : S}, t.HasSort T.sig varSort s' →
      OSEqProvable T varSort
        (t.subst fun x ↦ (Quotient.out (Quotient.mk (osOpenSetoid T varSort (varSort x))
          ⟨.var x, .var (le_refl _)⟩)).val) t := by
    intro t s' ht
    revert s' ht
    refine RawTerm.ind
      (P := fun t ↦ ∀ {s'}, t.HasSort T.sig varSort s' →
        OSEqProvable T varSort
          (t.subst fun x ↦ (Quotient.out (Quotient.mk (osOpenSetoid T varSort (varSort x))
            ⟨.var x, .var (le_refl _)⟩)).val) t)
      (fun x _ _ ↦ ?_) (fun op args ih _ ht ↦ ?_) t
    · simp only [RawTerm.subst_var_apply]
      exact Quotient.exact (Quotient.out_eq
        (Quotient.mk (osOpenSetoid T varSort (varSort x)) ⟨.var x, .var (le_refl _)⟩))
    · have hex : ∃ d ∈ T.sig.ops, d.name = op ∧
          List.Forall₂ (RawTerm.HasSort T.sig varSort) args d.dom := by
        generalize hEq : RawTerm.app op args = u at ht
        cases ht with
        | var => cases hEq
        | @app d hd _ hargs _ _ =>
          injection hEq with hname hargsEq
          subst hargsEq
          exact ⟨d, hd, hname.symm, hargs⟩
      obtain ⟨d, hd, hname, hargs⟩ := hex
      subst hname
      rw [RawTerm.subst_app_apply]
      refine OSEqProvable.congList hd
        (forall₂_of_getElem (by simp [forall₂_length_eq hargs]) fun i hi₁ hi₂ ↦ by
          have hiA : i < args.length := by simpa using hi₁
          simp only [List.getElem_map]
          exact (forall₂_getElem hargs i hiA hi₂).subst fun x ↦
            (Quotient.out (Quotient.mk (osOpenSetoid T varSort (varSort x))
              ⟨.var x, .var (le_refl _)⟩)).property)
        hargs
        (forall₂_of_getElem (by simp) fun i hi₁ hi₂ ↦ by
          simp only [List.getElem_map]
          exact ih _ (List.getElem_mem hi₂)
            (forall₂_getElem hargs i hi₂ ((forall₂_length_eq hargs).symm ▸ hi₂)))
  exact hsub (eraseTerm_hasSort m)

/-- `osQuotientMSAlgebra` satisfies the entire augmented theory `β⁺ = trAxioms ∪ castInjAxioms`. -/
public theorem osQuotientMSAlgebra_satisfies {S : Type u} {Op : Type v} {V : Type w} {W : Type w'}
    [PartialOrder S] (T : OSTheory S Op V) (hSS : T.sig.StrictlySensible) (hTop : HasKindTop S)
    (varSort : W → S) :
    (osQuotientMSAlgebra T hSS hTop varSort).SatisfiesTheory (trAxiomsWithCastInj T hSS hTop) := by
  intro ax hax
  rcases hax with (⟨eq, heq, rfl⟩ | hmem) | ⟨src, dst, hlt, rfl⟩
  · refine MSEquation.realize_toOpenAxiom_of_eq _ eq fun ρ ↦ ?_
    rw [eval_osQuotientMSAlgebra_gen, eval_osQuotientMSAlgebra_gen]
    apply Quotient.sound
    change OSEqProvable T varSort _ _
    let σ : ∀ x : AthenaVar V, MSTerm (trSig T hSS hTop) varSort (eq.varSort x) :=
      fun x ↦ trTermAt T hSS hTop (Quotient.out (ρ x)).property
    have hprov : MSEqProvable (trEqs T hSS hTop) varSort (eq.lhs.subst σ) (eq.rhs.subst σ) :=
      .inst heq σ
    have hos := eraseTerm_of_msEqProvable hprov
    rw [eraseTerm_subst, eraseTerm_subst] at hos
    have hfn : (fun x ↦ eraseTerm (σ x)) = fun x ↦ (Quotient.out (ρ x)).val := by
      funext x
      exact eraseTerm_trTermAt T hSS hTop (Quotient.out (ρ x)).property
    rwa [hfn] at hos
  · exact fun ρ ↦ satisfies_trMemAxioms_of_truePreds T hSS hTop _ (fun _ _ ↦ trivial) ax hmem ρ
  · intro ρ
    dsimp only at ρ ⊢
    simp only [MSBoundedFormula.realize_imp, MSBoundedFormula.realize_equal]
    rw [MSTerm.eval_liftToCtx, MSTerm.eval_liftToCtx,
      MSTerm.eval_liftToCtx, MSTerm.eval_liftToCtx]
    intro hcast
    rw [eval_osQuotientMSAlgebra_gen, eval_osQuotientMSAlgebra_gen] at hcast
    simp only [eraseTerm_castApp, eraseTerm_var, RawTerm.subst_var_apply] at hcast
    rw [MSTerm.eval_var, MSTerm.eval_var]
    have hex : OSEqProvable T varSort
        (Quotient.out (ρ (.inr 0))).val (Quotient.out (ρ (.inr 1))).val :=
      Quotient.exact hcast
    have hq : Quotient.mk (osOpenSetoid T varSort src) (Quotient.out (ρ (.inr 0))) =
        Quotient.mk (osOpenSetoid T varSort src) (Quotient.out (ρ (.inr 1))) :=
      Quotient.sound hex
    rwa [Quotient.out_eq, Quotient.out_eq] at hq

/-! ### Unconditional open-term equational provability under `β⁺` -/

private theorem trTermKind_cast_eq {S : Type u} {Op : Type v} {V : Type w} {W : Type w'}
    [PartialOrder S] (T : OSTheory S Op V) (hSS : T.sig.StrictlySensible) (hTop : HasKindTop S)
    {varSort : W → S} {t : RawTerm Op W} {s₁ s₂ : S}
    (h₁ : t.HasSort T.sig varSort s₁) (h₂ : t.HasSort T.sig varSort s₂)
    (hk : SameKind s₁ s₂) :
    (kindTop_eq_of_sameKind hTop hk).symm ▸ trTermKind T hSS hTop h₂ =
      trTermKind T hSS hTop h₁ := by
  have haux : ∀ {k₁ k₂ : S} (heq : k₂ = k₁)
      (ht₁ : t.HasSort T.sig varSort k₁) (ht₂ : t.HasSort T.sig varSort k₂),
      heq ▸ trTermAt T hSS hTop ht₂ = trTermAt T hSS hTop ht₁ := by
    intro _ _ heq _ _; subst heq; rfl
  exact haux (kindTop_eq_of_sameKind hTop hk).symm _ _

private theorem osEqProvable_to_fol_castInj {S : Type u} {Op : Type v} {V : Type w} {W : Type w'}
    [PartialOrder S] (T : OSTheory S Op V) (hSS : T.sig.StrictlySensible) (hTop : HasKindTop S)
    {varSort : W → S} {t u : RawTerm Op W} (h : OSEqProvable T varSort t u) :
    ∀ {s₁ s₂ : S} (ht : t.HasSort T.sig varSort s₁) (hu : u.HasSort T.sig varSort s₂)
      (hkind : SameKind s₁ s₂),
      MSFOLProvable (trAxiomsWithCastInj T hSS hTop) varSort
        (.equal (trTermKind T hSS hTop ht).toNilCtx
          ((kindTop_eq_of_sameKind hTop hkind).symm ▸ trTermKind T hSS hTop hu).toNilCtx) := by
  have hSubEq : ∀ eq ∈ trEqs T hSS hTop, eq.toOpenAxiom ∈ trAxiomsWithCastInj T hSS hTop :=
    fun eq heq ↦ Or.inl (Or.inl ⟨eq, heq, rfl⟩)
  have hCore : coreEquations T hSS hTop ⊆ trEqs T hSS hTop :=
    Set.Subset.trans Set.subset_union_left Set.subset_union_left
  have hInj : castInjAxioms T hSS hTop ⊆ trAxiomsWithCastInj T hSS hTop := Set.subset_union_right
  induction h with
  | refl _ =>
    intro s₁ s₂ ht hu hkind
    rw [trTermKind_cast_eq T hSS hTop ht hu hkind]
    exact .eqRefl _
  | symm _ ih =>
    intro s₁ s₂ ht hu hkind
    have hrev := ih hu ht (sameKind_symm hkind)
    have haux : ∀ {k₁ k₂ : S} (heq : k₁ = k₂)
        (m₁ : MSTerm (trSig T hSS hTop) varSort k₁)
        (m₂ : MSTerm (trSig T hSS hTop) varSort k₂),
        MSFOLProvable (trAxiomsWithCastInj T hSS hTop) varSort
          (.equal m₂.toNilCtx (heq ▸ m₁).toNilCtx) →
        MSFOLProvable (trAxiomsWithCastInj T hSS hTop) varSort
          (.equal m₁.toNilCtx (heq.symm ▸ m₂).toNilCtx) := by
      intro _ _ heq _ _ h'; subst heq; exact .eqSymm h'
    exact haux (kindTop_eq_of_sameKind hTop hkind) _ _ hrev
  | trans h₁ _ ih₁ ih₂ =>
    intro s₁ s₃ ht hv hkind
    obtain ⟨s₁', s₂, ht', hu, hk₁₂⟩ := h₁.wellSorted_sameKind hSS.stronglySensible
    have hks₁ : SameKind s₁ s₁' := ht.sameKind hSS.stronglySensible ht'
    have hks₁₂ : SameKind s₁ s₂ := sameKind_trans hks₁ hk₁₂
    have hks₂₃ : SameKind s₂ s₃ := sameKind_trans (sameKind_symm hks₁₂) hkind
    have hstep₁ := ih₁ ht hu hks₁₂
    have hstep₂ := ih₂ hu hv hks₂₃
    have hcast : ∀ {k₁ k₂ k₃ : S} (heq₁₂ : k₁ = k₂) (heq₂₃ : k₂ = k₃)
        (m₁ : MSTerm (trSig T hSS hTop) varSort k₁)
        (m₂ : MSTerm (trSig T hSS hTop) varSort k₂)
        (m₃ : MSTerm (trSig T hSS hTop) varSort k₃),
        MSFOLProvable (trAxiomsWithCastInj T hSS hTop) varSort
          (.equal m₁.toNilCtx (heq₁₂.symm ▸ m₂).toNilCtx) →
        MSFOLProvable (trAxiomsWithCastInj T hSS hTop) varSort
          (.equal m₂.toNilCtx (heq₂₃.symm ▸ m₃).toNilCtx) →
        MSFOLProvable (trAxiomsWithCastInj T hSS hTop) varSort
          (.equal m₁.toNilCtx ((heq₁₂.trans heq₂₃).symm ▸ m₃).toNilCtx) := by
      intro _ _ _ heq₁₂ heq₂₃ _ _ _ h1 h2
      subst heq₁₂; subst heq₂₃
      exact .eqTrans h1 h2
    exact hcast (kindTop_eq_of_sameKind hTop hks₁₂) (kindTop_eq_of_sameKind hTop hks₂₃)
      _ _ _ hstep₁ hstep₂
  | @cong d hd pre post a a' hargs₁ hargs₂ heq ih =>
    intro s₁ s₂ ht hu hkind
    have hApp : MSFOLProvable (trAxiomsWithCastInj T hSS hTop) varSort
        (.equal
          (trTermAt T hSS hTop (.app hd hargs₁ (le_refl d.cod))).toNilCtx
          (trTermAt T hSS hTop (.app hd hargs₂ (le_refl d.cod))).toNilCtx) := by
      rw [trTermAt_app T hSS hTop hd hargs₁ (le_refl d.cod),
        trTermAt_app T hSS hTop hd hargs₂ (le_refl d.cod)]
      apply MSFOLProvable.castChain_cong
      apply MSFOLProvable.eqCongFunc
      intro i
      have hiD : i.val < d.dom.length :=
        (forall₂_length_eq (T.sig.dom_le_maxRep hSS hd)).symm ▸ i.isLt
      have hi₁ : i.val < (pre ++ a :: post).length := (forall₂_length_eq hargs₁).symm ▸ hiD
      have hi₂ : i.val < (pre ++ a' :: post).length := (forall₂_length_eq hargs₂).symm ▸ hiD
      let sf := (T.sig.maxRep hSS hd).dom[i.val]'i.isLt
      by_cases hi : i.val = pre.length
      · have ha : a.HasSort T.sig varSort sf := by
          have hget := (forall₂_getElem hargs₁ i.val hi₁ hiD).mono
            (forall₂_getElem (T.sig.dom_le_maxRep hSS hd) i.val hiD i.isLt)
          have hidx : (pre ++ a :: post)[i.val]'hi₁ = a := by simp [hi]
          rwa [hidx] at hget
        have ha' : a'.HasSort T.sig varSort sf := by
          have hget := (forall₂_getElem hargs₂ i.val hi₂ hiD).mono
            (forall₂_getElem (T.sig.dom_le_maxRep hSS hd) i.val hiD i.isLt)
          have hidx : (pre ++ a' :: post)[i.val]'hi₂ = a' := by simp [hi]
          rwa [hidx] at hget
        have hL : trTermAt T hSS hTop
            ((forall₂_getElem hargs₁ i.val hi₁ hiD).mono
              (forall₂_getElem (T.sig.dom_le_maxRep hSS hd) i.val hiD i.isLt)) =
            trTermAt T hSS hTop ha := by
          have hget : (pre ++ a :: post)[i.val]'hi₁ = a := by simp [hi]
          have haux : ∀ {x y : RawTerm Op W} (hxy : x = y)
              (hx : x.HasSort T.sig varSort sf) (hy : y.HasSort T.sig varSort sf),
              trTermAt T hSS hTop hx = trTermAt T hSS hTop hy := by
            intro _ _ hxy _ _; subst hxy; rfl
          exact haux hget _ _
        have hR : trTermAt T hSS hTop
            ((forall₂_getElem hargs₂ i.val hi₂ hiD).mono
              (forall₂_getElem (T.sig.dom_le_maxRep hSS hd) i.val hiD i.isLt)) =
            trTermAt T hSS hTop ha' := by
          have hget : (pre ++ a' :: post)[i.val]'hi₂ = a' := by simp [hi]
          have haux : ∀ {x y : RawTerm Op W} (hxy : x = y)
              (hx : x.HasSort T.sig varSort sf) (hy : y.HasSort T.sig varSort sf),
              trTermAt T hSS hTop hx = trTermAt T hSS hTop hy := by
            intro _ _ hxy _ _; subst hxy; rfl
          exact haux hget _ _
        rw [hL, hR]
        have hKindEq := ih ha ha' (sameKind_refl sf)
        have hLift₁ : MSFOLProvable (trAxiomsWithCastInj T hSS hTop) varSort
            (.equal
              (castChain (self_le_kindTop hTop sf) (trTermAt T hSS hTop ha)).toNilCtx
              (trTermKind T hSS hTop ha).toNilCtx) :=
          MSFOLProvable.ofMSEqProvable hSubEq
            (trTermAt_mono_provable hCore ha (self_le_kindTop hTop sf))
        have hLift₂ : MSFOLProvable (trAxiomsWithCastInj T hSS hTop) varSort
            (.equal
              (castChain (self_le_kindTop hTop sf) (trTermAt T hSS hTop ha')).toNilCtx
              (trTermKind T hSS hTop ha').toNilCtx) :=
          MSFOLProvable.ofMSEqProvable hSubEq
            (trTermAt_mono_provable hCore ha' (self_le_kindTop hTop sf))
        have hCastEq : MSFOLProvable (trAxiomsWithCastInj T hSS hTop) varSort
            (.equal
              (castChain (self_le_kindTop hTop sf) (trTermAt T hSS hTop ha)).toNilCtx
              (castChain (self_le_kindTop hTop sf) (trTermAt T hSS hTop ha')).toNilCtx) :=
          .eqTrans hLift₁ (.eqTrans hKindEq (.eqSymm hLift₂))
        exact castChain_inj_fol hInj (self_le_kindTop hTop sf) hCastEq
      · have hgetEq : (pre ++ a :: post)[i.val]'hi₁ = (pre ++ a' :: post)[i.val]'hi₂ := by
          by_cases hlt : i.val < pre.length
          · rw [List.getElem_append_left hlt, List.getElem_append_left hlt]
          · have hgt : pre.length < i.val := by omega
            rw [List.getElem_append_right (le_of_lt hgt), List.getElem_append_right (le_of_lt hgt)]
            obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i.val - pre.length ≠ 0)
            simp only [hk, List.getElem_cons_succ]
        have haux : ∀ {x y : RawTerm Op W} (hxy : x = y)
            (hx : x.HasSort T.sig varSort sf) (hy : y.HasSort T.sig varSort sf),
            trTermAt T hSS hTop hx = trTermAt T hSS hTop hy := by
          intro _ _ hxy _ _; subst hxy; rfl
        rw [haux hgetEq _ _]
        exact .eqRefl _
    have hkd : SameKind s₁ d.cod :=
      ht.sameKind hSS.stronglySensible (RawTerm.HasSort.app hd hargs₁ (le_refl d.cod))
    have hleK : d.cod ≤ kindTop hTop s₁ := le_kindTop_of_sameKind hTop hkd
    have hLift := MSFOLProvable.castChain_cong hleK hApp
    have hMono₁ := MSFOLProvable.ofMSEqProvable hSubEq
      (trTermAt_mono_provable hCore (.app hd hargs₁ (le_refl d.cod)) hleK)
    have hMono₂ := MSFOLProvable.ofMSEqProvable hSubEq
      (trTermAt_mono_provable hCore (.app hd hargs₂ (le_refl d.cod)) hleK)
    have hR : (kindTop_eq_of_sameKind hTop hkind).symm ▸ trTermKind T hSS hTop hu =
        trTermAt T hSS hTop ((RawTerm.HasSort.app hd hargs₂ (le_refl d.cod)).mono hleK) := by
      have haux : ∀ {k₁ k₂ : S} (heq : k₂ = k₁)
          (h₁ : (RawTerm.app d.name (pre ++ a' :: post)).HasSort T.sig varSort k₂)
          (h₂ : (RawTerm.app d.name (pre ++ a' :: post)).HasSort T.sig varSort k₁),
          heq ▸ trTermAt T hSS hTop h₁ = trTermAt T hSS hTop h₂ := by
        intro _ _ heq _ _; subst heq; rfl
      exact haux (kindTop_eq_of_sameKind hTop hkind).symm _ _
    rw [hR]
    exact .eqTrans (.eqSymm hMono₁) (.eqTrans hLift hMono₂)
  | @instEq eq heq θ hθ =>
    intro s₁ s₂ ht hu hkind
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
    have hkT : SameKind s₁ (eqTargetSort hSS.stronglySensible hTop eq) :=
      ht.sameKind hSS.stronglySensible
        ((eqTargetSort_lhs_hasSort hSS.stronglySensible hTop eq).subst hθ)
    have hleK : eqTargetSort hSS.stronglySensible hTop eq ≤ kindTop hTop s₁ :=
      le_kindTop_of_sameKind hTop hkT
    have hEqK : MSEqProvable (trEqs T hSS hTop) varSort
        (trTermKind T hSS hTop ht)
        (trTermAt T hSS hTop
          (((eqTargetSort_rhs_hasSort hSS.stronglySensible hTop eq).subst hθ).mono hleK)) :=
      .trans (.symm (trTermAt_mono_provable hCore _ hleK))
        (.trans (MSEqProvable.castChain_cong hleK hEqAtTarget)
          (trTermAt_mono_provable hCore _ hleK))
    have hR : (kindTop_eq_of_sameKind hTop hkind).symm ▸ trTermKind T hSS hTop hu =
        trTermAt T hSS hTop
          (((eqTargetSort_rhs_hasSort hSS.stronglySensible hTop eq).subst hθ).mono hleK) := by
      have haux : ∀ {k₁ k₂ : S} (heq : k₂ = k₁)
          (h₁ : (eq.rhs.subst θ).HasSort T.sig varSort k₂)
          (h₂ : (eq.rhs.subst θ).HasSort T.sig varSort k₁),
          heq ▸ trTermAt T hSS hTop h₁ = trTermAt T hSS hTop h₂ := by
        intro _ _ heq _ _; subst heq; rfl
      exact haux (kindTop_eq_of_sameKind hTop hkind).symm _ _
    rw [hR]
    exact MSFOLProvable.ofMSEqProvable hSubEq hEqK
  | @assoc d hd s hdom hcod ha t₁ t₂ t₃ h₁ h₂ h₃ =>
    intro s₁ s₂ ht hu hkind
    have haEq := AEquiv.assoc ha h₁ h₂ h₃
    have hkS : SameKind s₁ s := ht.sameKind hSS.stronglySensible haEq.hasSort.1
    have hleK : s ≤ kindTop hTop s₁ := le_kindTop_of_sameKind hTop hkS
    have hEqK := aEquiv_trTermAt T hSS hTop (haEq.mono hleK)
    have hR : (kindTop_eq_of_sameKind hTop hkind).symm ▸ trTermKind T hSS hTop hu =
        trTermAt T hSS hTop (haEq.mono hleK).hasSort.2 := by
      have haux : ∀ {k₁ k₂ : S} (heq : k₂ = k₁)
          (h₁ : (RawTerm.app d.name [t₁, .app d.name [t₂, t₃]]).HasSort T.sig varSort k₂)
          (h₂ : (RawTerm.app d.name [t₁, .app d.name [t₂, t₃]]).HasSort T.sig varSort k₁),
          heq ▸ trTermAt T hSS hTop h₁ = trTermAt T hSS hTop h₂ := by
        intro _ _ heq _ _; subst heq; rfl
      exact haux (kindTop_eq_of_sameKind hTop hkind).symm _ _
    rw [hR]
    exact MSFOLProvable.ofMSEqProvable hSubEq hEqK
  | @comm d hd s hdom hcod ha t₁ t₂ h₁ h₂ =>
    intro s₁ s₂ ht hu hkind
    have haEq := AEquiv.comm ha h₁ h₂
    have hkS : SameKind s₁ s := ht.sameKind hSS.stronglySensible haEq.hasSort.1
    have hleK : s ≤ kindTop hTop s₁ := le_kindTop_of_sameKind hTop hkS
    have hEqK := aEquiv_trTermAt T hSS hTop (haEq.mono hleK)
    have hR : (kindTop_eq_of_sameKind hTop hkind).symm ▸ trTermKind T hSS hTop hu =
        trTermAt T hSS hTop (haEq.mono hleK).hasSort.2 := by
      have haux : ∀ {k₁ k₂ : S} (heq : k₂ = k₁)
          (h₁ : (RawTerm.app d.name [t₂, t₁]).HasSort T.sig varSort k₂)
          (h₂ : (RawTerm.app d.name [t₂, t₁]).HasSort T.sig varSort k₁),
          heq ▸ trTermAt T hSS hTop h₁ = trTermAt T hSS hTop h₂ := by
        intro _ _ heq _ _; subst heq; rfl
      exact haux (kindTop_eq_of_sameKind hTop hkind).symm _ _
    rw [hR]
    exact MSFOLProvable.ofMSEqProvable hSubEq hEqK
  | @idLeft d hd s hdom hcod e he ha t ht₀ =>
    intro s₁ s₂ ht hu hkind
    have haEq := AEquiv.idLeft ha ht₀
    have hkS : SameKind s₁ s := ht.sameKind hSS.stronglySensible haEq.hasSort.1
    have hleK : s ≤ kindTop hTop s₁ := le_kindTop_of_sameKind hTop hkS
    have hEqK := aEquiv_trTermAt T hSS hTop (haEq.mono hleK)
    have hR : (kindTop_eq_of_sameKind hTop hkind).symm ▸ trTermKind T hSS hTop hu =
        trTermAt T hSS hTop (haEq.mono hleK).hasSort.2 := by
      have haux : ∀ {k₁ k₂ : S} (heq : k₂ = k₁)
          (h₁ : t.HasSort T.sig varSort k₂) (h₂ : t.HasSort T.sig varSort k₁),
          heq ▸ trTermAt T hSS hTop h₁ = trTermAt T hSS hTop h₂ := by
        intro _ _ heq _ _; subst heq; rfl
      exact haux (kindTop_eq_of_sameKind hTop hkind).symm _ _
    rw [hR]
    exact MSFOLProvable.ofMSEqProvable hSubEq hEqK
  | @idRight d hd s hdom hcod e he ha t ht₀ =>
    intro s₁ s₂ ht hu hkind
    have haEq := AEquiv.idRight ha ht₀
    have hkS : SameKind s₁ s := ht.sameKind hSS.stronglySensible haEq.hasSort.1
    have hleK : s ≤ kindTop hTop s₁ := le_kindTop_of_sameKind hTop hkS
    have hEqK := aEquiv_trTermAt T hSS hTop (haEq.mono hleK)
    have hR : (kindTop_eq_of_sameKind hTop hkind).symm ▸ trTermKind T hSS hTop hu =
        trTermAt T hSS hTop (haEq.mono hleK).hasSort.2 := by
      have haux : ∀ {k₁ k₂ : S} (heq : k₂ = k₁)
          (h₁ : t.HasSort T.sig varSort k₂) (h₂ : t.HasSort T.sig varSort k₁),
          heq ▸ trTermAt T hSS hTop h₁ = trTermAt T hSS hTop h₂ := by
        intro _ _ heq _ _; subst heq; rfl
      exact haux (kindTop_eq_of_sameKind hTop hkind).symm _ _
    rw [hR]
    exact MSFOLProvable.ofMSEqProvable hSubEq hEqK

/-- **Theorem `theo:correquality` (Sharp Repair B — unconditional open-term equational
provability under cast injectivity `β⁺`)**: for any strictly sensible order-sorted equational
theory `ℰ` with kind tops and any variable context `varSort : W → S`, two open terms of the
same kind are provably equal in `ℰ` iff their translations are provably equal (and semantically
equal in all models) under `β⁺ = β ∪ castInjAxioms`. -/
public theorem equationalProvability_with_castInj {S : Type u} {Op : Type v} {V : Type w}
    {W : Type w'} [PartialOrder S] (T : OSTheory S Op V) (hSS : T.sig.StrictlySensible)
    (hTop : HasKindTop S) {varSort : W → S} {t u : RawTerm Op W} {s₁ s₂ : S}
    (ht : t.HasSort T.sig varSort s₁) (hu : u.HasSort T.sig varSort s₂)
    (hkind : SameKind s₁ s₂) :
    (OSEqProvable T varSort t u ↔
      MSFOLProvable (trAxiomsWithCastInj T hSS hTop) varSort
        (.equal (trTermKind T hSS hTop ht).toNilCtx
          ((kindTop_eq_of_sameKind hTop hkind).symm ▸ trTermKind T hSS hTop hu).toNilCtx)) ∧
    (OSEqProvable T varSort t u ↔
      ∀ (M : MSAlgebra.{u, max u v, u, max v w'} (trSig T hSS hTop)),
        M.SatisfiesTheory (trAxiomsWithCastInj T hSS hTop) →
        ∀ ρ : ∀ y : W, M.carrier (varSort y),
          (trTermKind T hSS hTop ht).eval M ρ =
            ((kindTop_eq_of_sameKind hTop hkind).symm ▸ trTermKind T hSS hTop hu).eval M ρ) := by
  have h1 : OSEqProvable T varSort t u →
      MSFOLProvable (trAxiomsWithCastInj T hSS hTop) varSort
        (.equal (trTermKind T hSS hTop ht).toNilCtx
          ((kindTop_eq_of_sameKind hTop hkind).symm ▸ trTermKind T hSS hTop hu).toNilCtx) :=
    fun h ↦ osEqProvable_to_fol_castInj T hSS hTop h ht hu hkind
  have h2 : MSFOLProvable (trAxiomsWithCastInj T hSS hTop) varSort
        (.equal (trTermKind T hSS hTop ht).toNilCtx
          ((kindTop_eq_of_sameKind hTop hkind).symm ▸ trTermKind T hSS hTop hu).toNilCtx) →
      ∀ (M : MSAlgebra.{u, max u v, u, max v w'} (trSig T hSS hTop)),
        M.SatisfiesTheory (trAxiomsWithCastInj T hSS hTop) →
        ∀ ρ : ∀ y : W, M.carrier (varSort y),
          (trTermKind T hSS hTop ht).eval M ρ =
            ((kindTop_eq_of_sameKind hTop hkind).symm ▸ trTermKind T hSS hTop hu).eval M ρ := by
    intro hfol M hM ρ
    have hsat := MSFOLProvable.sound hfol M hM ρ
    simp only [MSBoundedFormula.realize_equal] at hsat
    rw [MSTerm.eval_liftToCtx, MSTerm.eval_liftToCtx] at hsat
    exact hsat
  have h3 : (∀ (M : MSAlgebra.{u, max u v, u, max v w'} (trSig T hSS hTop)),
        M.SatisfiesTheory (trAxiomsWithCastInj T hSS hTop) →
        ∀ ρ : ∀ y : W, M.carrier (varSort y),
          (trTermKind T hSS hTop ht).eval M ρ =
            ((kindTop_eq_of_sameKind hTop hkind).symm ▸ trTermKind T hSS hTop hu).eval M ρ) →
      OSEqProvable T varSort t u := by
    intro hsem
    let M := osQuotientMSAlgebra T hSS hTop varSort
    have hM := osQuotientMSAlgebra_satisfies T hSS hTop varSort
    have heq := hsem M hM (fun x ↦ Quotient.mk (osOpenSetoid T varSort (varSort x))
      ⟨.var x, .var (le_refl _)⟩)
    rw [eval_osQuotientMSAlgebra, eval_osQuotientMSAlgebra] at heq
    have hex : OSEqProvable T varSort
        (eraseTerm (trTermKind T hSS hTop ht))
        (eraseTerm ((kindTop_eq_of_sameKind hTop hkind).symm ▸ trTermKind T hSS hTop hu)) :=
      Quotient.exact heq
    rw [eraseTerm_trTermAt T hSS hTop] at hex
    have hr : eraseTerm ((kindTop_eq_of_sameKind hTop hkind).symm ▸
        trTermKind T hSS hTop hu) = u := by
      have haux : ∀ {k₁ k₂ : S} (hk : k₂ = k₁) (m : MSTerm (trSig T hSS hTop) varSort k₂),
          eraseTerm (hk ▸ m) = eraseTerm m := by
        intro _ _ hk _; subst hk; rfl
      rw [haux, eraseTerm_trTermAt T hSS hTop]
    rwa [hr] at hex
  exact ⟨⟨h1, fun h ↦ h3 (h2 h)⟩, ⟨fun h ↦ h2 (h1 h), h3⟩⟩

end

end Papers.arxiv_2604_19475
