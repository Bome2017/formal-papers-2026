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

public import Papers.arxiv_2604_19475.Induction
public import Papers.arxiv_2604_19475.PeanoExample

/-!
# Inductive Non-Vacuity Witnesses on `PEANO` (`lst:athena_primitive_induction`)

This module exhibits unconditional, non-degenerate joint non-vacuity witnesses exercising every
variant of Theorem `theo:soundness_induction` on the `PEANO` order-sorted functional module:

- `peano_witness_induction_componentRec`: instantiates `soundness_induction_componentRec`
  (matching Listing `lst:athena_primitive_induction`, `nat-induction`) on the genuinely inductive
  right-identity predicate `P(x) := (plus(x, Cast_{Even → Nat}(zero)) = x)`, syntactically
  discharging both `basis` and `ic` (using the inductive hypothesis `P(x)` via `eqSubstImp` and
  `allGen`) in `MSFOLProvable (trAxioms peanoTheory)`.
- `peano_witness_induction_literal`: instantiates `soundness_induction`,
  `soundness_induction_semantic` (in `peanoNatModel`), and `soundness_induction_with_castInj` on
  `Q(x) := (plus(Cast_{Even → Nat}(zero), x) = x)`.
-/

namespace Papers.arxiv_2604_19475

public section

/-! ### Joint Non-Vacuity Witnesses for Theorem `theo:soundness_induction` on `PEANO` -/

private noncomputable def peanoPlusMSTerm {W : Type*} {varSort : W → PeanoSort}
    (t₁ t₂ : MSTerm (trSig peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop)
      varSort .nat) :
    MSTerm (trSig peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop) varSort .nat :=
  MSTerm.app (AthenaSym.op peanoDeclPlus (peano_isMaxRep (Or.inr (Or.inr rfl)))) fun i ↦
    match i with
    | ⟨0, _⟩ => t₁
    | ⟨1, _⟩ => t₂

private noncomputable def peanoSMSTerm {W : Type*} {varSort : W → PeanoSort}
    (t : MSTerm (trSig peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop) varSort .nat) :
    MSTerm (trSig peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop) varSort .nat :=
  castChain (peanoSort_le_nat .nzNat)
    (MSTerm.app (AthenaSym.op peanoDeclS (peano_isMaxRep (Or.inr (Or.inl rfl)))) fun i ↦
      match i with | ⟨0, _⟩ => t)

private noncomputable def peanoZeroNatTerm :
    MSTerm (trSig peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop) Empty.elim .nat :=
  trTermAt peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop
    (RawTerm.HasSort.app (d := peanoDeclZero) (Or.inl rfl) .nil (peanoSort_le_nat .even))

private theorem peanoPlusMSTerm_subst {W₁ W₂ : Type*} {varSort₁ : W₁ → PeanoSort}
    {varSort₂ : W₂ → PeanoSort}
    (θ : ∀ x : W₁, MSTerm (trSig peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop)
      varSort₂ (varSort₁ x))
    (t₁ t₂ : MSTerm (trSig peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop)
      varSort₁ .nat) :
    (peanoPlusMSTerm t₁ t₂).subst θ = peanoPlusMSTerm (t₁.subst θ) (t₂.subst θ) := by
  simp only [peanoPlusMSTerm, MSTerm.subst_app_apply]
  congr 1; funext ⟨i, hi⟩
  cases i with
  | zero => rfl
  | succ j =>
    cases j with
    | zero => rfl
    | succ k =>
      exact absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi)) (Nat.not_lt_zero k)

private theorem peanoZeroNatTerm_liftToCtx_subst {W : Type*} {varSort : W → PeanoSort}
    {ctx₁ ctx₂ : List PeanoSort}
    (σ : ∀ y : Empty ⊕ Fin ctx₁.length,
      MSTerm (trSig peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop)
        (ctxSort varSort ctx₂) (ctxSort Empty.elim ctx₁ y)) :
    (peanoZeroNatTerm.liftToCtx (ctx := ctx₁)).subst σ =
      peanoZeroNatTerm.liftEmpty.liftToCtx (ctx := ctx₂) := by
  have haux : ∀ {s : PeanoSort}
      (m : MSTerm (trSig peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop) Empty.elim s),
      (m.liftToCtx (ctx := ctx₁)).subst σ = m.liftEmpty.liftToCtx (ctx := ctx₂) := by
    intro s m
    induction m with
    | var x => exact x.elim
    | app f args ih =>
      simp only [MSTerm.liftEmpty_eq_subst, MSTerm.liftToCtx_app, MSTerm.subst_app_apply] at ih ⊢
      congr 1; funext i; exact ih i
  exact haux peanoZeroNatTerm

private theorem peanoPlus_trTermAt_eq {W : Type*} {varSort : W → PeanoSort}
    {a b : RawTerm PeanoOp W}
    (ha : a.HasSort peanoSig varSort .nat) (hb : b.HasSort peanoSig varSort .nat)
    (hp : (RawTerm.app PeanoOp.plus [a, b]).HasSort peanoSig varSort .nat) :
    trTermAt peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop hp =
      peanoPlusMSTerm
        (trTermAt peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop ha)
        (trTermAt peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop hb) := by
  have hd : peanoDeclPlus ∈ peanoSig.ops := Or.inr (Or.inr rfl)
  have hmax := peano_maxRep_eq hd
  rw [trTermAt_proof_irrel _ _ _ hp (RawTerm.HasSort.app (d := peanoDeclPlus) hd
      (.cons ha (.cons hb .nil)) (le_refl _)),
    trTermAt_app peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop hd
      (.cons ha (.cons hb .nil)) (le_refl _)]
  have haux : ∀ (f : OpDecl PeanoSort PeanoOp) (hf : peanoSig.IsMaxRep f)
      (hfeq : f = peanoDeclPlus) (hle : f.cod ≤ .nat)
      (args : ∀ i : Fin f.dom.length,
        MSTerm (trSig peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop)
          varSort (f.dom[i])),
      HEq (args ⟨0, by simp [hfeq, peanoDeclPlus_dom]⟩)
        (trTermAt peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop ha) →
      HEq (args ⟨1, by simp [hfeq, peanoDeclPlus_dom]⟩)
        (trTermAt peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop hb) →
      castChain hle (MSTerm.app (AthenaSym.op f hf) args) =
        peanoPlusMSTerm
          (trTermAt peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop ha)
          (trTermAt peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop hb) := by
    intro f hf hfeq hle args h0 h1; subst hfeq
    rw [castChain_refl]
    simp only [peanoPlusMSTerm]
    congr 1; funext ⟨i, hi⟩
    cases i with
    | zero => exact eq_of_heq h0
    | succ j =>
      cases j with
      | zero => exact eq_of_heq h1
      | succ k =>
        exact absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi)) (Nat.not_lt_zero k)
  refine haux _ _ hmax _ _ ?_ ?_
  · have hd0 : (peanoSig.maxRep peanoSig_strictlySensible hd).dom[0]'(by
        simp [hmax, peanoDeclPlus_dom]) = .nat := by simp [hmax, peanoDeclPlus_dom]
    have hc : ∀ {s' : PeanoSort} (hs' : s' = .nat) (ha' : a.HasSort peanoSig varSort s'),
        HEq (trTermAt peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop ha')
          (trTermAt peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop ha) := by
      intro s' hs' ha'; subst hs'; exact HEq.rfl
    exact hc hd0 _
  · have hd1 : (peanoSig.maxRep peanoSig_strictlySensible hd).dom[1]'(by
        simp [hmax, peanoDeclPlus_dom]) = .nat := by simp [hmax, peanoDeclPlus_dom]
    have hc : ∀ {s' : PeanoSort} (hs' : s' = .nat) (hb' : b.HasSort peanoSig varSort s'),
        HEq (trTermAt peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop hb')
          (trTermAt peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop hb) := by
      intro s' hs' hb'; subst hs'; exact HEq.rfl
    exact hc hd1 _

private theorem peanoZero_liftEmpty_eq_trTermAt {W : Type*} {varSort : W → PeanoSort}
    (hz : (RawTerm.app (V := W) PeanoOp.zero []).HasSort peanoSig varSort .nat) :
    peanoZeroNatTerm.liftEmpty (varSortW := varSort) =
      trTermAt peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop hz := by
  have hd : peanoDeclZero ∈ peanoSig.ops := Or.inl rfl
  have hL := trTermAt_app peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop
    (varSort := Empty.elim) hd .nil (peanoSort_le_nat .even)
  have hR := trTermAt_app peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop
    (varSort := varSort) hd .nil (peanoSort_le_nat .even)
  unfold peanoZeroNatTerm
  rw [hL, trTermAt_proof_irrel _ _ _ hz (RawTerm.HasSort.app (d := peanoDeclZero) hd .nil
      (peanoSort_le_nat .even)), hR,
    MSTerm.liftEmpty_eq_subst, castChain_subst, MSTerm.subst_app_apply]
  congr 2; funext i
  have hi0 : i.val < 0 := by
    have hlen := forall₂_length_eq (peanoSig.dom_le_maxRep peanoSig_strictlySensible hd)
    exact Nat.lt_of_lt_of_eq i.isLt hlen.symm
  exact absurd hi0 (Nat.not_lt_zero _)

private theorem peanoS_trTermAt_eq {W : Type*} {varSort : W → PeanoSort}
    {a : RawTerm PeanoOp W} (ha : a.HasSort peanoSig varSort .nat)
    (hs : (RawTerm.app PeanoOp.s [a]).HasSort peanoSig varSort .nat) :
    trTermAt peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop hs =
      peanoSMSTerm (trTermAt peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop ha) := by
  have hd : peanoDeclS ∈ peanoSig.ops := Or.inr (Or.inl rfl)
  have hmax := peano_maxRep_eq hd
  rw [trTermAt_proof_irrel _ _ _ hs (RawTerm.HasSort.app (d := peanoDeclS) hd
      (.cons ha .nil) (peanoSort_le_nat .nzNat)),
    trTermAt_app peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop hd
      (.cons ha .nil) (peanoSort_le_nat .nzNat)]
  have haux : ∀ (f : OpDecl PeanoSort PeanoOp) (hf : peanoSig.IsMaxRep f)
      (hfeq : f = peanoDeclS) (hle : f.cod ≤ .nat)
      (args : ∀ i : Fin f.dom.length,
        MSTerm (trSig peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop)
          varSort (f.dom[i])),
      HEq (args ⟨0, by simp [hfeq, peanoDeclS_dom]⟩)
        (trTermAt peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop ha) →
      castChain hle (MSTerm.app (AthenaSym.op f hf) args) =
        peanoSMSTerm (trTermAt peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop ha) := by
    intro f hf hfeq hle args h0; subst hfeq
    simp only [peanoSMSTerm]
    congr 2; funext ⟨i, hi⟩
    cases i with
    | zero => exact eq_of_heq h0
    | succ k => exact absurd (Nat.lt_of_succ_lt_succ hi) (Nat.not_lt_zero k)
  refine haux _ _ hmax _ _ ?_
  have hd0 : (peanoSig.maxRep peanoSig_strictlySensible hd).dom[0]'(by
      simp [hmax, peanoDeclS_dom]) = .nat := by simp [hmax, peanoDeclS_dom]
  have hc : ∀ {s' : PeanoSort} (hs' : s' = .nat) (ha' : a.HasSort peanoSig varSort s'),
      HEq (trTermAt peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop ha')
        (trTermAt peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop ha) := by
    intro s' hs' ha'; subst hs'; exact HEq.rfl
  exact hc hd0 _

/-- **Joint Non-Vacuity Witness 2 (Theorem `theo:soundness_induction`, component-wide variant
matching Listing `lst:athena_primitive_induction`)**: for the genuinely inductive property
`P(x) := (plus(x, Cast_{Even → Nat}(zero)) = x)`, the `nat-induction` primitive method checks
both obligations (`basis` and `ic`, where `ic` uses the induction hypothesis `P(x)` via
`eqSubstImp` and `allGen`) in `MSFOLProvable (trAxioms peanoTheory)`, concludes `∀ x : Nat, P(x)`,
and `soundness_induction_componentRec` proves `P(tr_T(t))` for every ground `Nat` term `t`. -/
public theorem peano_witness_induction_componentRec :
    ∃ (P : MSUnaryPred
        (trSig peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop)
        (kindTop peanoSort_hasKindTop .nat))
      (obligations : List (MSSentence
        (trSig peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop))),
      CoversEffectiveCtors peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop
        (SameKind · .nat) (fun _ h ↦ h) P obligations ∧
      trInductionMethod peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop
        (MSFOLProvable (trAxioms peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop)
          Empty.elim)
        obligations P = .concluded (.all (kindTop peanoSort_hasKindTop .nat) P) ∧
      ∀ (t : RawTerm PeanoOp Empty) (ht : t.HasSort peanoSig Empty.elim .nat),
        MSFOLProvable (trAxioms peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop)
          Empty.elim
          (P.applyTerm (trTermAt peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop
            (ht.mono (le_kindTop_of_sameKind peanoSort_hasKindTop
              (sameKind_refl PeanoSort.nat))))) := by
  let k := kindTop peanoSort_hasKindTop .nat
  have hk : k = .nat := peanoSort_kindTop .nat
  let leK : k ≤ .nat := le_of_eq hk
  let leK' : .nat ≤ k := le_of_eq hk.symm
  let P : MSUnaryPred (trSig peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop) k :=
    .equal
      (castChain leK' (peanoPlusMSTerm
        (castChain leK (MSTerm.var (varSort := ctxSort Empty.elim [k])
          (Sum.inr ⟨0, Nat.zero_lt_succ 0⟩)))
        (peanoZeroNatTerm.liftToCtx (ctx := [k]))))
      (MSTerm.var (varSort := ctxSort Empty.elim [k]) (Sum.inr ⟨0, Nat.zero_lt_succ 0⟩))
  have hCtorZ : peanoDeclZero.cod ∈ ctorSorts peanoTheory .nat :=
    ⟨⟨peanoDeclZero, Or.inl rfl, rfl⟩, peanoSort_sameKind_nat .even⟩
  have hCtorS : peanoDeclS.cod ∈ ctorSorts peanoTheory .nat :=
    ⟨⟨peanoDeclS, Or.inr rfl, rfl⟩, peanoSort_sameKind_nat .nzNat⟩
  let ecZ : EffectiveCtor peanoTheory .nat := .ctor peanoDeclZero (Or.inl rfl) hCtorZ
  let ecS : EffectiveCtor peanoTheory .nat := .ctor peanoDeclS (Or.inr rfl) hCtorS
  let obligations := [
    indObligation peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop
      (SameKind · .nat) (fun _ h ↦ h) P ecZ,
    indObligation peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop
      (SameKind · .nat) (fun _ h ↦ h) P ecS]
  have hCov : CoversEffectiveCtors peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop
      (SameKind · .nat) (fun _ h ↦ h) P obligations := by
    intro ec
    cases ec with
    | ctor c hc hcod =>
      rcases hc with rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self
    | cast src dst hnot hdst hlt =>
      have hsrc : src ∈ ctorSorts peanoTheory .nat → False := hnot
      cases src with
      | even => exact False.elim (hsrc hCtorZ)
      | nzNat => exact False.elim (hsrc hCtorS)
      | nat =>
        have h1 : PeanoSort.nat ≤ dst ∧ ¬ dst ≤ .nat := lt_iff_le_not_ge.mp hlt
        exact False.elim (h1.2 (peanoSort_le_nat dst))
  have hApplyP : ∀ {W : Type} {varSort : W → PeanoSort}
      (u : MSTerm (trSig peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop) varSort k),
      P.applyTerm u = .equal
        (castChain leK' (peanoPlusMSTerm (castChain leK u) peanoZeroNatTerm.liftEmpty)).toNilCtx
        u.toNilCtx := by
    intro W varSort u
    dsimp only [P]
    rw [MSUnaryPred.applyTerm_equal, castChain_subst, peanoPlusMSTerm_subst, castChain_subst,
      MSTerm.subst_var_apply, peanoZeroNatTerm_liftToCtx_subst, castChain_toNilCtx]
    congr 2
    simp only [peanoPlusMSTerm, MSTerm.toNilCtx_app]
    congr 1; funext ⟨i, hi⟩
    cases i with
    | zero => exact (castChain_toNilCtx leK u).symm
    | succ j =>
      cases j with
      | zero => rfl
      | succ m =>
        exact absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi)) (Nat.not_lt_zero m)
  have hConcl : trInductionMethod peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop
      (MSFOLProvable (trAxioms peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop)
        Empty.elim)
      obligations P = .concluded (.all k P) := by
    rw [trInductionMethod_eq_concluded_iff]
    intro o ho
    simp only [obligations, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl
    · dsimp only [ecZ]
      rw [indObligation_ctor_nil peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop
        (SameKind · .nat) (fun _ h ↦ h) P peanoDeclZero (Or.inl rfl) hCtorZ rfl]
      have hZ : (RawTerm.app (V := Empty) PeanoOp.zero []).HasSort peanoSig Empty.elim k :=
        RawTerm.HasSort.app (d := peanoDeclZero) (Or.inl rfl) .nil
          (le_kindTop_of_sameKind peanoSort_hasKindTop
            (sameKind_symm (peanoSort_sameKind_nat .even)))
      rw [effectiveCtorConstTerm_eq_trTermAt peanoTheory peanoSig_strictlySensible
        peanoSort_hasKindTop peanoDeclZero (Or.inl rfl) hCtorZ rfl hZ, hApplyP]
      have hSubEq : ∀ eq ∈ trEqs peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop,
          eq.toOpenAxiom ∈ trAxioms peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop :=
        fun eq heq ↦ Or.inl ⟨eq, heq, rfl⟩
      have h0Nat : (RawTerm.app (V := Empty) PeanoOp.zero []).HasSort peanoSig Empty.elim .nat :=
        RawTerm.HasSort.app (d := peanoDeclZero) (Or.inl rfl) .nil (peanoSort_le_nat .even)
      have hP00 : (RawTerm.app (V := Empty) PeanoOp.plus [.app .zero [], .app .zero []]).HasSort
          peanoSig Empty.elim .nat :=
        RawTerm.HasSort.app (d := peanoDeclPlus) (Or.inr (Or.inr rfl))
          (.cons h0Nat (.cons h0Nat .nil)) (le_refl _)
      have hos00 : OSEqProvable peanoTheory Empty.elim
          (.app .plus [.app .zero [], .app .zero []]) (.app .zero []) :=
        peanoTheory_plus_zero h0Nat
      have hms := (equationalProvability_ground peanoTheory peanoSig_strictlySensible
        peanoSort_hasKindTop peanoTheory_sortDecreasing peanoTheory_terminating
        peanoTheory_groundConfluent hP00 h0Nat (sameKind_refl PeanoSort.nat)).mp hos00
      have hEqAtNat : ∀ {k' : PeanoSort} (hk' : k' = .nat)
          (hZ' : (RawTerm.app (V := Empty) PeanoOp.zero []).HasSort peanoSig Empty.elim k')
          (hP' : (RawTerm.app (V := Empty) PeanoOp.plus [.app .zero [], .app .zero []]).HasSort
            peanoSig Empty.elim k'),
          MSEqProvable (trEqs peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop) Empty.elim
            (trTermAt peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop hP')
            (trTermAt peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop hZ') →
          MSEqProvable (trEqs peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop) Empty.elim
            (castChain (le_of_eq hk'.symm) (peanoPlusMSTerm
              (castChain (le_of_eq hk')
                (trTermAt peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop hZ'))
              peanoZeroNatTerm.liftEmpty))
            (trTermAt peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop hZ') := by
        intro k' hk' hZ' hP' hEq
        subst hk'
        rw [castChain_refl, castChain_refl, peanoZero_liftEmpty_eq_trTermAt hZ',
          ← peanoPlus_trTermAt_eq hZ' hZ' hP']
        exact hEq
      have hms' : MSEqProvable (trEqs peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop)
          Empty.elim
          (trTermAt peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop
            (hP00.mono (le_of_eq hk.symm)))
          (trTermAt peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop hZ) :=
        hms
      exact MSFOLProvable.ofMSEqProvable hSubEq (hEqAtNat hk hZ _ hms')
    · have hAppS : (RawTerm.app (V := Option Empty) PeanoOp.s [.var none]).HasSort
          peanoSig (extendVarSort .nat Empty.elim) k :=
        RawTerm.HasSort.app (d := peanoDeclS) (Or.inr (Or.inl rfl))
          (.cons (.var (le_refl PeanoSort.nat)) .nil)
          (le_kindTop_of_sameKind peanoSort_hasKindTop
            (sameKind_symm (peanoSort_sameKind_nat .nzNat)))
      dsimp only [ecS]
      refine msfolProvable_indObligation_ctor_unary_rec peanoTheory peanoSig_strictlySensible
        peanoSort_hasKindTop (SameKind · .nat) (fun _ h ↦ h) P peanoDeclS (Or.inr rfl) hCtorS rfl
        (sameKind_refl PeanoSort.nat) hAppS ?_
      rw [hApplyP, hApplyP]
      have hSubEq : ∀ eq ∈ trEqs peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop,
          eq.toOpenAxiom ∈ trAxioms peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop :=
        fun eq heq ↦ Or.inl ⟨eq, heq, rfl⟩
      have hGen : ∀ {k' : PeanoSort} (hk' : k' = .nat)
          (hle1 : .nat ≤ k') (hle2 : k' ≤ .nat) (hle3 : .nat ≤ k')
          (hS' : (RawTerm.app (V := Option Empty) PeanoOp.s [.var none]).HasSort
            peanoSig (extendVarSort .nat Empty.elim) k'),
          MSFOLProvable (trAxioms peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop)
            (extendVarSort .nat Empty.elim)
            (.imp
              (.equal
                (castChain hle3 (peanoPlusMSTerm
                  (castChain hle2 (castChain hle1
                    (MSTerm.var (varSort := extendVarSort PeanoSort.nat Empty.elim) none)))
                  peanoZeroNatTerm.liftEmpty)).toNilCtx
                (castChain hle1
                  (MSTerm.var (varSort := extendVarSort PeanoSort.nat Empty.elim) none)).toNilCtx)
              (.equal
                (castChain hle3 (peanoPlusMSTerm
                  (castChain hle2
                    (trTermAt peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop hS'))
                  peanoZeroNatTerm.liftEmpty)).toNilCtx
                (trTermAt peanoTheory peanoSig_strictlySensible
                  peanoSort_hasKindTop hS').toNilCtx)) := by
        intro k' hk' hle1 hle2 hle3 hS'
        subst hk'
        simp only [castChain_refl]
        let xT : MSTerm (trSig peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop)
            (extendVarSort .nat Empty.elim) .nat := MSTerm.var none
        let zT : MSTerm (trSig peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop)
            (extendVarSort .nat Empty.elim) .nat := peanoZeroNatTerm.liftEmpty
        let sOf (u : MSTerm (trSig peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop)
            (extendVarSort .nat Empty.elim) .nat) :
            MSTerm (trSig peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop)
              (extendVarSort .nat Empty.elim) .nat :=
          peanoSMSTerm u
        have hSterm : trTermAt peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop hS' =
            sOf xT := by
          let hx : (RawTerm.var (Op := PeanoOp) (none : Option Empty)).HasSort
              peanoSig (extendVarSort .nat Empty.elim) .nat := .var (le_refl PeanoSort.nat)
          rw [peanoS_trTermAt_eq hx hS']
          dsimp only [hx]
          rw [trTermAt_var _ _ _ (le_refl PeanoSort.nat), castChain_refl]
        rw [hSterm]
        have hStepEq : MSFOLProvable
            (trAxioms peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop)
            (extendVarSort .nat Empty.elim)
            (.equal (peanoPlusMSTerm (sOf xT) zT).toNilCtx
              (sOf (peanoPlusMSTerm xT zT)).toNilCtx) := by
          let hx : (RawTerm.var (Op := PeanoOp) (none : Option Empty)).HasSort
              peanoSig (extendVarSort .nat Empty.elim) .nat := .var (le_refl PeanoSort.nat)
          have hz : (RawTerm.app (V := Option Empty) PeanoOp.zero []).HasSort
              peanoSig (extendVarSort .nat Empty.elim) .nat :=
            RawTerm.HasSort.app (d := peanoDeclZero) (Or.inl rfl) .nil (peanoSort_le_nat .even)
          have hL : (RawTerm.app (V := Option Empty) PeanoOp.plus [.app .s [.var none],
              .app .zero []]).HasSort peanoSig (extendVarSort .nat Empty.elim) .nat :=
            RawTerm.HasSort.app (d := peanoDeclPlus) (Or.inr (Or.inr rfl))
              (.cons hS' (.cons hz .nil)) (le_refl _)
          have hR : (RawTerm.app (V := Option Empty) PeanoOp.s
              [.app .plus [.var none, .app .zero []]]).HasSort
              peanoSig (extendVarSort .nat Empty.elim) .nat :=
            RawTerm.HasSort.app (d := peanoDeclS) (Or.inr (Or.inl rfl))
              (.cons (RawTerm.HasSort.app (d := peanoDeclPlus) (Or.inr (Or.inr rfl))
                (.cons hx (.cons hz .nil)) (le_refl _)) .nil) (peanoSort_le_nat .nzNat)
          have hosSucc : OSEqProvable peanoTheory (extendVarSort .nat Empty.elim)
              (.app .plus [.app .s [.var none], .app .zero []])
              (.app .s [.app .plus [.var none, .app .zero []]]) :=
            peanoTheory_plus_succ hx hz
          have hms := (equationalProvability_open_confluent peanoTheory peanoSig_strictlySensible
            peanoSort_hasKindTop peanoTheory_sortDecreasing
            (peanoTheory.hasNonVarLHS_of_terminating peanoTheory_sortDecreasing
              peanoTheory_terminating)
            (peanoTheory_confluent (Option Empty) (extendVarSort .nat Empty.elim))
            hL hR (sameKind_refl PeanoSort.nat)).mp hosSucc
          have hCast : ∀ {k₁ : PeanoSort} (hk1 : k₁ = .nat)
              (hL1 : (RawTerm.app (V := Option Empty) PeanoOp.plus [.app .s [.var none],
                .app .zero []]).HasSort peanoSig (extendVarSort .nat Empty.elim) k₁)
              (hR1 : (RawTerm.app (V := Option Empty) PeanoOp.s
                [.app .plus [.var none, .app .zero []]]).HasSort
                peanoSig (extendVarSort .nat Empty.elim) k₁),
              MSEqProvable (trEqs peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop)
                (extendVarSort .nat Empty.elim)
                (trTermAt peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop hL1)
                (trTermAt peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop hR1) →
              MSEqProvable (trEqs peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop)
                (extendVarSort .nat Empty.elim)
                (peanoPlusMSTerm (sOf xT) zT) (sOf (peanoPlusMSTerm xT zT)) := by
            intro k₁ hk1 hL1 hR1 hEq; subst hk1
            have hPxz : (RawTerm.app (V := Option Empty) PeanoOp.plus [.var none,
                .app .zero []]).HasSort peanoSig (extendVarSort .nat Empty.elim) .nat :=
              RawTerm.HasSort.app (d := peanoDeclPlus) (Or.inr (Or.inr rfl))
                (.cons hx (.cons hz .nil)) (le_refl _)
            rw [peanoPlus_trTermAt_eq hS' hz hL1, hSterm,
              ← peanoZero_liftEmpty_eq_trTermAt hz, peanoS_trTermAt_eq hPxz hR1,
              peanoPlus_trTermAt_eq hx hz hPxz] at hEq
            dsimp only [hx] at hEq
            rw [trTermAt_var _ _ _ (le_refl PeanoSort.nat), castChain_refl,
              ← peanoZero_liftEmpty_eq_trTermAt hz] at hEq
            exact hEq
          exact MSFOLProvable.ofMSEqProvable hSubEq
            (hCast (peanoSort_kindTop .nat) _ _ hms)
        let φ : MSBoundedFormula (trSig peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop)
            (extendVarSort .nat Empty.elim) [.nat] :=
          .equal
            ((peanoPlusMSTerm (sOf xT) zT).liftToCtx (ctx := [.nat]))
            (peanoSMSTerm
              (MSTerm.var
                (varSort := ctxSort (extendVarSort PeanoSort.nat Empty.elim) [PeanoSort.nat])
                (Sum.inr ⟨0, Nat.zero_lt_succ 0⟩)))
        have hInst : ∀ u : MSTerm (trSig peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop)
            (extendVarSort .nat Empty.elim) .nat,
            φ.instantiate1 u.toNilCtx =
              .equal (peanoPlusMSTerm (sOf xT) zT).toNilCtx (sOf u).toNilCtx := by
          intro u
          dsimp only [φ]
          rw [MSBoundedFormula.instantiate1_equal]
          congr 1
          · have hLift : ∀ {s' : PeanoSort}
                (m : MSTerm (trSig peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop)
                  (extendVarSort .nat Empty.elim) s')
                (σ : ∀ y : Option Empty ⊕ Fin ([PeanoSort.nat] : List PeanoSort).length,
                  MSTerm (trSig peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop)
                    (ctxSort (extendVarSort PeanoSort.nat Empty.elim) [])
                    (ctxSort (extendVarSort PeanoSort.nat Empty.elim) [PeanoSort.nat] y)),
                (∀ v, σ (Sum.inl v) = MSTerm.var (Sum.inl v)) →
                (m.liftToCtx (ctx := [.nat])).subst σ = m.toNilCtx := by
              intro s' m σ hσ
              induction m with
              | var v =>
                rw [MSTerm.liftToCtx_var, MSTerm.subst_var_apply, hσ v, MSTerm.toNilCtx_var]
              | app f args ih =>
                simp only [MSTerm.toNilCtx_app, MSTerm.liftToCtx_app, MSTerm.subst_app_apply]
                  at ih ⊢
                congr 1; funext i; exact ih i
            exact hLift (peanoPlusMSTerm (sOf xT) zT) _ (fun _ ↦ rfl)
          · simp only [sOf, peanoSMSTerm]
            rw [castChain_subst, castChain_toNilCtx]
            congr 1
            simp only [MSTerm.toNilCtx_app, MSTerm.subst_app_apply]
            congr 1; funext ⟨i, hi⟩
            cases i with
            | zero => rfl
            | succ m => exact absurd (Nat.lt_of_succ_lt_succ hi) (Nat.not_lt_zero m)
        have hSubst := MSFOLProvable.eqSubstImp
          (Γ := trAxioms peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop)
          φ (peanoPlusMSTerm xT zT) xT
        rw [hInst (peanoPlusMSTerm xT zT), hInst xT] at hSubst
        exact MSFOLProvable.impSwap hSubst hStepEq
      exact hGen hk _ _ _ hAppS
  refine ⟨P, obligations, hCov, hConcl, fun t ht ↦ ?_⟩
  exact soundness_induction_componentRec peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop
    peanoTheory_sortDecreasing peanoTheory_terminating peanoTheory_groundConfluent
    peanoTheory_sufficientlyComplete P obligations hCov hConcl ht (sameKind_refl PeanoSort.nat)

/-- **Joint Non-Vacuity Witness 3 (Literal `soundness_induction`, `soundness_induction_semantic`,
and `soundness_induction_with_castInj`)**: for `Q(x) := (plus(Cast_{Even → Nat}(zero), x) = x)`,
literal `tr_η` (`I_c = { i | s_i ∈ C }`) checks both `zero` and `s` obligations in `β` (and hence
in `β⁺`), concluding `Q(tr_T(t))` syntactically and semantically (in `peanoNatModel`) for all
ground `Nat` terms `t`. -/
public theorem peano_witness_induction_literal :
    ∃ (Q : MSUnaryPred
        (trSig peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop)
        (kindTop peanoSort_hasKindTop .nat))
      (obligations : List (MSSentence
        (trSig peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop))),
      CoversEffectiveCtors peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop
        (· ∈ ctorSorts peanoTheory .nat) (fun _ h ↦ h.2) Q obligations ∧
      trInductionMethod peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop
        (MSFOLProvable (trAxioms peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop)
          Empty.elim)
        obligations Q = .concluded (.all (kindTop peanoSort_hasKindTop .nat) Q) ∧
      ∀ (t : RawTerm PeanoOp Empty) (ht : t.HasSort peanoSig Empty.elim .nat),
        MSFOLProvable (trAxioms peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop)
          Empty.elim
          (Q.applyTerm (trTermAt peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop
            (ht.mono (le_kindTop_of_sameKind peanoSort_hasKindTop
              (sameKind_refl PeanoSort.nat))))) ∧
        MSFOLProvable
          (trAxiomsWithCastInj peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop)
          Empty.elim
          (Q.applyTerm (trTermAt peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop
            (ht.mono (le_kindTop_of_sameKind peanoSort_hasKindTop
              (sameKind_refl PeanoSort.nat))))) ∧
        Q.Realize peanoNatModel (fun x : Empty ↦ x.elim)
          (envCons
            ((trTermAt peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop
              (ht.mono (le_kindTop_of_sameKind peanoSort_hasKindTop
                (sameKind_refl PeanoSort.nat)))).eval
                peanoNatModel (fun x : Empty ↦ x.elim))
            envNil) := by
  let k := kindTop peanoSort_hasKindTop .nat
  have hk : k = .nat := peanoSort_kindTop .nat
  let leK : k ≤ .nat := le_of_eq hk
  let leK' : .nat ≤ k := le_of_eq hk.symm
  let Q : MSUnaryPred (trSig peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop) k :=
    .equal
      (castChain leK' (peanoPlusMSTerm
        (peanoZeroNatTerm.liftToCtx (ctx := [k]))
        (castChain leK (MSTerm.var (varSort := ctxSort Empty.elim [k])
          (Sum.inr ⟨0, Nat.zero_lt_succ 0⟩)))))
      (MSTerm.var (varSort := ctxSort Empty.elim [k]) (Sum.inr ⟨0, Nat.zero_lt_succ 0⟩))
  have hCtorZ : peanoDeclZero.cod ∈ ctorSorts peanoTheory .nat :=
    ⟨⟨peanoDeclZero, Or.inl rfl, rfl⟩, peanoSort_sameKind_nat .even⟩
  have hCtorS : peanoDeclS.cod ∈ ctorSorts peanoTheory .nat :=
    ⟨⟨peanoDeclS, Or.inr rfl, rfl⟩, peanoSort_sameKind_nat .nzNat⟩
  let ecZ : EffectiveCtor peanoTheory .nat := .ctor peanoDeclZero (Or.inl rfl) hCtorZ
  let ecS : EffectiveCtor peanoTheory .nat := .ctor peanoDeclS (Or.inr rfl) hCtorS
  let obligations := [
    indObligation peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop
      (· ∈ ctorSorts peanoTheory .nat) (fun _ h ↦ h.2) Q ecZ,
    indObligation peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop
      (· ∈ ctorSorts peanoTheory .nat) (fun _ h ↦ h.2) Q ecS]
  have hCov : CoversEffectiveCtors peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop
      (· ∈ ctorSorts peanoTheory .nat) (fun _ h ↦ h.2) Q obligations := by
    intro ec
    cases ec with
    | ctor c hc hcod =>
      rcases hc with rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self
    | cast src dst hnot hdst hlt =>
      cases src with
      | even => exact False.elim (hnot hCtorZ)
      | nzNat => exact False.elim (hnot hCtorS)
      | nat =>
        have h1 : PeanoSort.nat ≤ dst ∧ ¬ dst ≤ .nat := lt_iff_le_not_ge.mp hlt
        exact False.elim (h1.2 (peanoSort_le_nat dst))
  have hApplyQ : ∀ {W : Type} {varSort : W → PeanoSort}
      (u : MSTerm (trSig peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop) varSort k),
      Q.applyTerm u = .equal
        (castChain leK' (peanoPlusMSTerm peanoZeroNatTerm.liftEmpty (castChain leK u))).toNilCtx
        u.toNilCtx := by
    intro W varSort u
    dsimp only [Q]
    rw [MSUnaryPred.applyTerm_equal, castChain_subst, peanoPlusMSTerm_subst, castChain_subst,
      MSTerm.subst_var_apply, peanoZeroNatTerm_liftToCtx_subst, castChain_toNilCtx]
    congr 2
    simp only [peanoPlusMSTerm, MSTerm.toNilCtx_app]
    congr 1; funext ⟨i, hi⟩
    cases i with
    | zero => rfl
    | succ j =>
      cases j with
      | zero => exact (castChain_toNilCtx leK u).symm
      | succ m =>
        exact absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi)) (Nat.not_lt_zero m)
  have hSubEq : ∀ eq ∈ trEqs peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop,
      eq.toOpenAxiom ∈ trAxioms peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop :=
    fun eq heq ↦ Or.inl ⟨eq, heq, rfl⟩
  have hLeftZero : ∀ {W : Type} {varSort : W → PeanoSort} {u : RawTerm PeanoOp W}
      (hu : u.HasSort peanoSig varSort k),
      MSFOLProvable (trAxioms peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop) varSort
        (Q.applyTerm (trTermAt peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop hu)) := by
    intro W varSort u hu
    rw [hApplyQ]
    have haux : ∀ {k' : PeanoSort} (hk' : k' = .nat) (hle1 : k' ≤ .nat) (hle2 : .nat ≤ k')
        (hu' : u.HasSort peanoSig varSort k'),
        MSFOLProvable (trAxioms peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop) varSort
          (.equal
            (castChain hle2 (peanoPlusMSTerm peanoZeroNatTerm.liftEmpty
              (castChain hle1 (trTermAt peanoTheory peanoSig_strictlySensible
                peanoSort_hasKindTop hu')))).toNilCtx
            (trTermAt peanoTheory peanoSig_strictlySensible
              peanoSort_hasKindTop hu').toNilCtx) := by
      intro k' hk' hle1 hle2 hu'; subst hk'
      simp only [castChain_refl]
      have hz : (RawTerm.app (V := W) PeanoOp.zero []).HasSort peanoSig varSort .nat :=
        RawTerm.HasSort.app (d := peanoDeclZero) (Or.inl rfl) .nil (peanoSort_le_nat .even)
      have hP : (RawTerm.app PeanoOp.plus [.app .zero [], u]).HasSort peanoSig varSort .nat :=
        RawTerm.HasSort.app (d := peanoDeclPlus) (Or.inr (Or.inr rfl))
          (.cons hz (.cons hu' .nil)) (le_refl _)
      have hos : OSEqProvable peanoTheory varSort (.app .plus [.app .zero [], u]) u :=
        peanoTheory_plus_zero hu'
      have hms := (equationalProvability_open_confluent peanoTheory peanoSig_strictlySensible
        peanoSort_hasKindTop peanoTheory_sortDecreasing
        (peanoTheory.hasNonVarLHS_of_terminating peanoTheory_sortDecreasing
          peanoTheory_terminating)
        (peanoTheory_confluent W varSort) hP hu' (sameKind_refl PeanoSort.nat)).mp hos
      have hCast : ∀ {k₁ : PeanoSort} (hk1 : k₁ = .nat)
          (hP1 : (RawTerm.app PeanoOp.plus [.app .zero [], u]).HasSort peanoSig varSort k₁)
          (hu1 : u.HasSort peanoSig varSort k₁),
          MSEqProvable (trEqs peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop) varSort
            (trTermAt peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop hP1)
            (trTermAt peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop hu1) →
          MSEqProvable (trEqs peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop) varSort
            (peanoPlusMSTerm peanoZeroNatTerm.liftEmpty
              (trTermAt peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop hu'))
            (trTermAt peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop hu') := by
        intro k₁ hk1 hP1 hu1 hEq; subst hk1
        rw [peanoPlus_trTermAt_eq hz hu1 hP1, ← peanoZero_liftEmpty_eq_trTermAt hz] at hEq
        exact hEq
      exact MSFOLProvable.ofMSEqProvable hSubEq
        (hCast (peanoSort_kindTop .nat) _ _ hms)
    exact haux hk leK leK' hu
  have hConcl : trInductionMethod peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop
      (MSFOLProvable (trAxioms peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop)
        Empty.elim)
      obligations Q = .concluded (.all k Q) := by
    rw [trInductionMethod_eq_concluded_iff]
    intro o ho
    simp only [obligations, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl
    · dsimp only [ecZ]
      rw [indObligation_ctor_nil peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop
        (· ∈ ctorSorts peanoTheory .nat) (fun _ h ↦ h.2) Q peanoDeclZero (Or.inl rfl) hCtorZ rfl]
      have hZ : (RawTerm.app (V := Empty) PeanoOp.zero []).HasSort peanoSig Empty.elim k :=
        RawTerm.HasSort.app (d := peanoDeclZero) (Or.inl rfl) .nil
          (le_kindTop_of_sameKind peanoSort_hasKindTop
            (sameKind_symm (peanoSort_sameKind_nat .even)))
      rw [effectiveCtorConstTerm_eq_trTermAt peanoTheory peanoSig_strictlySensible
        peanoSort_hasKindTop peanoDeclZero (Or.inl rfl) hCtorZ rfl hZ]
      exact hLeftZero hZ
    · have hNatNotC : PeanoSort.nat ∉ ctorSorts peanoTheory .nat := by
        rintro ⟨⟨c, hc, hcod⟩, _⟩
        rcases hc with rfl | rfl <;> exact PeanoSort.noConfusion hcod
      have hAppS : (RawTerm.app (V := Option Empty) PeanoOp.s [.var none]).HasSort
          peanoSig (extendVarSort .nat Empty.elim) k :=
        RawTerm.HasSort.app (d := peanoDeclS) (Or.inr (Or.inl rfl))
          (.cons (.var (le_refl PeanoSort.nat)) .nil)
          (le_kindTop_of_sameKind peanoSort_hasKindTop
            (sameKind_symm (peanoSort_sameKind_nat .nzNat)))
      dsimp only [ecS]
      exact msfolProvable_indObligation_ctor_unary_noRec peanoTheory peanoSig_strictlySensible
        peanoSort_hasKindTop (· ∈ ctorSorts peanoTheory .nat) (fun _ h ↦ h.2) Q peanoDeclS
        (Or.inr rfl) hCtorS rfl hNatNotC hAppS (hLeftZero hAppS)
  have hConclPlus : trInductionMethod peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop
      (MSFOLProvable
        (trAxiomsWithCastInj peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop)
        Empty.elim)
      obligations Q = .concluded (.all k Q) := by
    rw [trInductionMethod_eq_concluded_iff]
    intro o ho
    exact MSFOLProvable.mono Set.subset_union_left
      ((trInductionMethod_eq_concluded_iff _ _ _ _ _ _).mp hConcl o ho)
  refine ⟨Q, obligations, hCov, hConcl, fun t ht ↦ ⟨?_, ?_, ?_⟩⟩
  · exact soundness_induction peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop
      peanoTheory_sortDecreasing peanoTheory_terminating peanoTheory_groundConfluent
      peanoTheory_sufficientlyComplete Q obligations hCov hConcl ht (sameKind_refl PeanoSort.nat)
  · exact soundness_induction_with_castInj peanoTheory peanoSig_strictlySensible
      peanoSort_hasKindTop peanoTheory_sufficientlyComplete Q obligations hCov hConclPlus ht
      (sameKind_refl PeanoSort.nat)
  · exact soundness_induction_semantic peanoTheory peanoSig_strictlySensible peanoSort_hasKindTop
      peanoTheory_sortDecreasing peanoTheory_terminating peanoTheory_groundConfluent
      peanoTheory_sufficientlyComplete Q obligations hCov hConcl ht (sameKind_refl PeanoSort.nat)
      peanoNatModel peanoNatModel_satisfies


end

end Papers.arxiv_2604_19475
