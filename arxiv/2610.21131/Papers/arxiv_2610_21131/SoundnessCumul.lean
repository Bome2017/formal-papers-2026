module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jason Z. S. Hu, "Normalization by Evaluation with Substitutions as Operations",
arXiv:2610.21131 (v1), https://arxiv.org/abs/2610.21131v1. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2610_21131.SoundnessGluingProps
import Papers.arxiv_2610_21131.SubstEquiv

/-!
# Gluing Equality Preservation, Direct Realizability, and Cumulativity
(`sec_sound.tex:1120–1600, 2230–2580`)

This module formalizes conversion and judgmental-equality closure of gluing predicates, direct
realizability (`Ne` enters `El`, `El` enters `Nf`, type readback, and judgmental type uniqueness),
universe cumulativity of `𝒰_i^*`, and functionality of context gluing for Jason Z. S. Hu,
*"Normalization by Evaluation with Substitutions as Operations"* (`arXiv:2610.21131v1`),
under standard Lean axioms.

## Main declarations

* `Typing.conv_eq`, `TermEq.conv_eq`: syntactic type conversion via `Subsump` and `Sub-Eq`.
* `NePred.respects_tm_eq`, `NePred.respects_ty_eq`, `NePred.of_perNe`, `NePred.var_zero`,
  `NeuTypePred.equiv_of_perNe`, `NeuTermPred.equiv_of_perNe`,
  `NatValPred.respects_tm_eq`, `NatValPred.respects_ty_eq`, `NatValPred.of_perNat`:
  conversion, PER invariance, and fresh-variable reflection for concrete gluing predicates.
* `UnivGluing.respects_eq`, `UnivGluing.respects_ty_eq`, `UnivGluing.respects_tm_eq`,
  `UnivGluing.respects_tm_ty_eq`: closure of type and term gluing predicates under judgmental
  equality.
* `UnivGluing.ne_enters_el`, `UnivGluing.el_enters_nf`, `UnivGluing.ty_readback`,
  `UnivGluing.type_unique_eq`: direct realizability and type uniqueness.
* `UnivGluing.exists_cumul`, `UnivGluing.cumul`, `CtxGluing.functional`: universe cumulativity of
  `𝒰_i^*` and functionality of context gluing.

## Source correspondence

* Gluing cumulativity: `\label{lem:gluing-cumul}` (`UnivGluing.exists_cumul`, `UnivGluing.cumul`).
* Equality preservation: `\label{lem:gluing-respects-eq}` (`UnivGluing.respects_ty_eq`,
  `UnivGluing.respects_tm_eq`, `UnivGluing.respects_tm_ty_eq`, `UnivGluing.respects_eq`).
* Direct realizability theorems: `\label{thm:bot-implies-el}` (`UnivGluing.ne_enters_el`),
  `\label{thm:el-implies-nf}` (`UnivGluing.el_enters_nf`), `\label{thm:gluing-types-readback}`
  (`UnivGluing.ty_readback`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_21131

/-! ## Concrete Predicate Conversion, PER Invariance, and Variable Reflection -/

/-- Type conversion along judgmental type equality via `Subsump` and `Sub-Eq`:
if `Γ ⊢ t : S` and `Γ ⊢ S ≈ S' : Ty_i`, then `Γ ⊢ t : S'`. -/
theorem Typing.conv_eq {Γ : Ctx} {t S S' : Exp} {i : ℕ}
    (ht : Typing Γ t S) (hSS' : TermEq Γ S S' (.ty i)) : Typing Γ t S' := by
  have hS' : Typing Γ S' (.ty i) := hSS'.presup.2.2.1
  exact Typing.subsump hS' ht (Subtyping.subEq hS' hSS')

/-- Judgmental term-equality conversion along judgmental type equality via `Tm-Subsump` and
`Sub-Eq`: if `Γ ⊢ t ≈ t' : S` and `Γ ⊢ S ≈ S' : Ty_i`, then `Γ ⊢ t ≈ t' : S'`. -/
theorem TermEq.conv_eq {Γ : Ctx} {t t' S S' : Exp} {i : ℕ}
    (htt' : TermEq Γ t t' S) (hSS' : TermEq Γ S S' (.ty i)) : TermEq Γ t t' S' := by
  have hS' : Typing Γ S' (.ty i) := hSS'.presup.2.2.1
  exact TermEq.tmSubsump hS' htt' (Subtyping.subEq hS' hSS')

/-- Closure of `NePred` under judgmental term equality `Γ ⊢ t ≈ t' : S`. -/
theorem NePred.respects_tm_eq {Γ : Ctx} {t t' S : Exp} {w : Dn}
    (h : NePred Γ t S w) (htt' : TermEq Γ t t' S) : NePred Γ t' S w := by
  rcases nePred_iff.mp h with ⟨_, hw, hK⟩
  refine nePred_iff.mpr ⟨htt'.presup.2.2.1, hw, fun {_ _} hφ => ?_⟩
  rcases hK hφ with ⟨u, hu, htu⟩
  exact ⟨u, hu, TermEq.tmTrans (htt'.wk hφ.wkTyping).tmSym htu⟩

/-- Closure of `NePred` under judgmental type equality `Γ ⊢ S ≈ S' : Ty_i`. -/
theorem NePred.respects_ty_eq {Γ : Ctx} {t S S' : Exp} {i : ℕ} {w : Dn}
    (h : NePred Γ t S w) (hSS' : TermEq Γ S S' (.ty i)) : NePred Γ t S' w := by
  rcases nePred_iff.mp h with ⟨ht, hw, hK⟩
  refine nePred_iff.mpr ⟨ht.conv_eq hSS', hw, fun {_ _} hφ => ?_⟩
  rcases hK hφ with ⟨u, hu, htu⟩
  exact ⟨u, hu, htu.conv_eq (hSS'.wk hφ.wkTyping)⟩

/-- Closure of `NePred` under neutral PER-equivalence `w ≈ w' ∈ Ne`. -/
theorem NePred.of_perNe {Γ : Ctx} {t S : Exp} {w w' : Dn}
    (h : NePred Γ t S w) (hww' : PerNe w w') : NePred Γ t S w' := by
  rcases nePred_iff.mp h with ⟨ht, _, hK⟩
  refine nePred_iff.mpr ⟨ht, isPer_perNe.self_right hww', fun {Δ _} hφ => ?_⟩
  rcases hK hφ with ⟨u, hu, htu⟩
  rcases perNe_iff.mp hww' Δ.length with ⟨u₀, hu₀, hu₀'⟩
  cases hu.det hu₀
  exact ⟨u, hu₀', htu⟩

/-- Fresh head variable `x_0` in `T :: Δ` satisfies `NePred` at semantic neutral `ℓ_{|Δ|}`. -/
theorem NePred.var_zero {Δ : Ctx} {T : Exp} {i : ℕ} (hT : Typing Δ T (.ty i)) :
    NePred (T :: Δ) (.var 0) (T.wk wkShift) (.var Δ.length) := by
  have hExt : CtxWf (T :: Δ) := CtxWf.ext hT.ctxWf hT
  have hVar : Typing (T :: Δ) (.var 0) (T.wk wkShift) :=
    Typing.var hExt (CtxLookup.here Δ T)
  refine nePred_iff.mpr ⟨hVar, PerNe.var Δ.length, fun {Δ' χ} hχ => ?_⟩
  rcases hχ.length_gt_and_zero with ⟨_, hχ0⟩
  refine ⟨.var (Δ'.length - Δ.length - 1), ReadNe.var Δ'.length Δ.length, ?_⟩
  simpa only [Exp.wk_var, hχ0] using (hVar.wk hχ.wkTyping).refl

/-- Pointwise equivalence of `NeuTypePred` across `PerNe`-related semantic neutrals. -/
theorem NeuTypePred.equiv_of_perNe {i : ℕ} {b b' : Dn} (hb : PerNe b b') :
    TyPredEquiv (NeuTypePred i b) (NeuTypePred i b') := by
  have step : ∀ {e₁ e₂ : Dn}, PerNe e₁ e₂ → ∀ Γ S,
      NeuTypePred i e₁ Γ S → NeuTypePred i e₂ Γ S := by
    intro e₁ e₂ he Γ S hS
    rcases neuTypePred_iff.mp hS with ⟨hSTy, hK⟩
    refine neuTypePred_iff.mpr ⟨hSTy, fun {Δ _} hφ => ?_⟩
    rcases hK hφ with ⟨u, hu, hSu⟩
    rcases perNe_iff.mp he Δ.length with ⟨u₀, hu₀, hu₀'⟩
    cases hu.det hu₀
    exact ⟨u, hu₀', hSu⟩
  exact tyPredEquiv_iff.mpr fun Γ S => ⟨step hb Γ S, step hb.symm Γ S⟩

/-- Pointwise equivalence of `NeuTermPred` across `PerNe`-related semantic neutrals. -/
theorem NeuTermPred.equiv_of_perNe {i : ℕ} {b b' : Dn} (hb : PerNe b b') :
    TmPredEquiv (NeuTermPred i b) (NeuTermPred i b') := by
  have hTy := NeuTypePred.equiv_of_perNe (i := i) hb
  refine tmPredEquiv_iff.mpr fun Γ t S v => ?_
  rw [neuTermPred_iff, neuTermPred_iff]
  exact ⟨fun ⟨hS, hRest⟩ => ⟨hTy.mp hS, hRest⟩,
    fun ⟨hS, hRest⟩ => ⟨hTy.mpr hS, hRest⟩⟩

/-- Closure of `NatValPred` under judgmental term equality `Γ ⊢ t ≈ t' : S`. -/
theorem NatValPred.respects_tm_eq {Γ : Ctx} {t t' S : Exp} {b : D}
    (h : NatValPred Γ S t b) (htt' : TermEq Γ t t' S) : NatValPred Γ S t' b := by
  cases h with
  | ze hEq => exact NatValPred.ze (TermEq.tmTrans htt'.tmSym hEq)
  | su hb' hEq => exact NatValPred.su hb' (TermEq.tmTrans htt'.tmSym hEq)
  | ne hNe => exact NatValPred.ne (hNe.respects_tm_eq htt')

/-- Closure of `NatValPred` under judgmental type equality `Γ ⊢ S ≈ S' : Ty_i`. -/
theorem NatValPred.respects_ty_eq {Γ : Ctx} {t S S' : Exp} {i : ℕ} {b : D}
    (h : NatValPred Γ S t b) (hSS' : TermEq Γ S S' (.ty i)) : NatValPred Γ S' t b := by
  induction h with
  | ze hEq => exact NatValPred.ze (hEq.conv_eq hSS')
  | su _ hEq ih => exact NatValPred.su ih (hEq.conv_eq hSS')
  | ne hNe => exact NatValPred.ne (hNe.respects_ty_eq hSS')

/-- Closure of `NatValPred` under `PerNat`-equivalence `b ≈ b' ∈ Nat`. -/
theorem NatValPred.of_perNat {Γ : Ctx} {S t : Exp} {b b' : D}
    (hVal : NatValPred Γ S t b) (hNat : PerNat b b') : NatValPred Γ S t b' := by
  induction hNat generalizing t with
  | ze => exact hVal
  | su _ ih =>
    cases hVal with
    | su hVal₀ hEq => exact NatValPred.su (ih hVal₀) hEq
  | ne hww' =>
    cases hVal with
    | ne hNe => exact NatValPred.ne (hNe.of_perNe hww')

/-! ## Equality Preservation -/

/-- Gluing respects judgmental equality: for `a ∈ 𝒰_i^* ↘ P ↘ El`,
(1) `P` is closed under `Γ ⊢ S ≈ S' : Ty_i`,
(2) `El` is closed under `Γ ⊢ t ≈ t' : S`, and
(3) `El` is closed under `Γ ⊢ S ≈ S' : Ty_i`. -/
theorem UnivGluing.respects_eq {i : ℕ} :
    ∀ {a : D} {P : TyPred} {El : TmPred}, UnivGluing i a P El →
      (∀ {Γ : Ctx} {S S' : Exp}, P Γ S → TermEq Γ S S' (.ty i) → P Γ S') ∧
      (∀ {Γ : Ctx} {t t' S : Exp} {b : D}, El Γ t S b → TermEq Γ t t' S → El Γ t' S b) ∧
      (∀ {Γ : Ctx} {t S S' : Exp} {b : D},
        El Γ t S b → TermEq Γ S S' (.ty i) → El Γ t S' b) := by
  induction i using Nat.strongRecOn with
  | ind i ih_lvl =>
    intro a P El h
    induction h using UnivGluing.ind with
    | gNe _ e _ hP hEl =>
      have hTyEq : ∀ {Γ : Ctx} {S S' : Exp},
          NeuTypePred i e Γ S → TermEq Γ S S' (.ty i) → NeuTypePred i e Γ S' := by
        intro Γ S S' hS hSS'
        rcases neuTypePred_iff.mp hS with ⟨_, hK⟩
        refine neuTypePred_iff.mpr ⟨hSS'.presup.2.2.1, fun {_ _} hφ => ?_⟩
        rcases hK hφ with ⟨u, hu, hSu⟩
        exact ⟨u, hu, TermEq.tmTrans (hSS'.wk hφ.wkTyping).tmSym hSu⟩
      refine ⟨fun {_ _ _} hS hSS' => hP.mpr (hTyEq (hP.mp hS) hSS'),
        fun {_ _ _ _ _} ht htt' => ?_, fun {_ _ _ _ _} ht hSS' => ?_⟩
      · rcases neuTermPred_iff.mp (hEl.mp ht) with ⟨hS, A₀, w, rfl, hNe⟩
        exact hEl.mpr (neuTermPred_iff.mpr ⟨hS, A₀, w, rfl, hNe.respects_tm_eq htt'⟩)
      · rcases neuTermPred_iff.mp (hEl.mp ht) with ⟨hS, A₀, w, rfl, hNe⟩
        exact hEl.mpr (neuTermPred_iff.mpr
          ⟨hTyEq hS hSS', A₀, w, rfl, hNe.respects_ty_eq hSS'⟩)
    | gNat hP hEl =>
      refine ⟨fun {_ _ _} hS hSS' => hP.mpr (natTypePred_iff.mpr
          (TermEq.tmTrans hSS'.tmSym (natTypePred_iff.mp (hP.mp hS)))),
        fun {_ _ _ _ _} ht htt' => ?_, fun {_ _ _ _ _} ht hSS' => ?_⟩
      · rcases natTermPred_iff.mp (hEl.mp ht) with ⟨hS, hVal⟩
        exact hEl.mpr (natTermPred_iff.mpr ⟨hS, hVal.respects_tm_eq htt'⟩)
      · rcases natTermPred_iff.mp (hEl.mp ht) with ⟨hS, hVal⟩
        exact hEl.mpr (natTermPred_iff.mpr
          ⟨natTypePred_iff.mpr (TermEq.tmTrans hSS'.tmSym (natTypePred_iff.mp hS)),
            hVal.respects_ty_eq hSS'⟩)
    | @gUniv j _ _ hj hP hEl =>
      refine ⟨fun {_ _ _} hS hSS' => hP.mpr (univTypePred_iff.mpr
          (TermEq.tmTrans hSS'.tmSym (univTypePred_iff.mp (hP.mp hS)))),
        fun {_ _ _ _ _} ht htt' => ?_, fun {_ _ _ _ _} ht hSS' => ?_⟩
      · rcases univTermPred_iff.mp (hEl.mp ht) with ⟨_, hS, P_b, El_b, hGb, hPb⟩
        exact hEl.mpr (univTermPred_iff.mpr ⟨htt'.presup.2.2.1, hS, P_b, El_b, hGb,
          (ih_lvl j hj hGb).1 hPb (htt'.conv_eq hS)⟩)
      · rcases univTermPred_iff.mp (hEl.mp ht) with ⟨htTy, hS, P_b, El_b, hGb, hPb⟩
        exact hEl.mpr (univTermPred_iff.mpr
          ⟨htTy.conv_eq hSS', TermEq.tmTrans hSS'.tmSym hS, P_b, El_b, hGb, hPb⟩)
    | gPi hA hRI _ hR hP hEl _ ihCod =>
      refine ⟨fun {_ _ _} hS hSS' => ?_, fun {Γ t t' S f} ht htt' => ?_,
        fun {_ _ _ _ _} ht hSS' => ?_⟩
      · rcases piTypePred_iff.mp (hP.mp hS) with ⟨S₁, S₂, hEq, hDom, hCodP⟩
        exact hP.mpr (piTypePred_iff.mpr
          ⟨S₁, S₂, TermEq.tmTrans hSS'.tmSym hEq, hDom, hCodP⟩)
      · rcases piTermPred_iff.mp (hEl.mp ht) with
          ⟨_, hf, S₁, S₂, hEq, hDom, hCodP, hApp⟩
        refine hEl.mpr (piTermPred_iff.mpr
          ⟨htt'.presup.2.2.1, hf, S₁, S₂, hEq, hDom, hCodP,
            fun {Δ φ} hφ {s b} hb hs => ?_⟩)
        rcases hApp hφ hb hs with ⟨c, hfc, hElc⟩
        rcases hR.pi_codomain_eval hRI hb with ⟨c₀, _, _, hc₀, _, _⟩
        have hsTy : Typing Δ s (S₁.wk φ) := (hA.trm_escape hs).1
        have happEq : TermEq Δ (.app (t.wk φ) s) (.app (t'.wk φ) s)
            (S₂.subst (substExt (wkToSubst φ) s)) := by
          rw [← S₂.wk_wkQ_substSingle φ s]
          exact TermEq.appCong ((htt'.conv_eq hEq).wk hφ.wkTyping) hsTy.refl
        exact ⟨c, hfc, (ihCod hb hc₀).2.1 hElc happEq⟩
      · rcases piTermPred_iff.mp (hEl.mp ht) with
          ⟨htTy, hf, S₁, S₂, hEq, hDom, hCodP, hApp⟩
        exact hEl.mpr (piTermPred_iff.mpr
          ⟨htTy.conv_eq hSS', hf, S₁, S₂, TermEq.tmTrans hSS'.tmSym hEq, hDom, hCodP, hApp⟩)

/-- Type gluing predicates respect judgmental type equality:
if `a ∈ 𝒰_i^* ↘ P ↘ El`, `P Γ S`, and `Γ ⊢ S ≈ S' : Ty_i`, then `P Γ S'`. -/
theorem UnivGluing.respects_ty_eq {i : ℕ} {a : D} {P : TyPred} {El : TmPred}
    {Γ : Ctx} {S S' : Exp}
    (h : UnivGluing i a P El) (hS : P Γ S) (hSS' : TermEq Γ S S' (.ty i)) :
    P Γ S' :=
  h.respects_eq.1 hS hSS'

/-- Term gluing predicates respect judgmental term equality:
if `a ∈ 𝒰_i^* ↘ P ↘ El`, `El Γ t S b`, and `Γ ⊢ t ≈ t' : S`, then `El Γ t' S b`. -/
theorem UnivGluing.respects_tm_eq {i : ℕ} {a b : D} {P : TyPred} {El : TmPred}
    {Γ : Ctx} {t t' S : Exp}
    (h : UnivGluing i a P El) (ht : El Γ t S b) (htt' : TermEq Γ t t' S) :
    El Γ t' S b :=
  h.respects_eq.2.1 ht htt'

/-- Term gluing predicates respect judgmental type equality:
if `a ∈ 𝒰_i^* ↘ P ↘ El`, `El Γ t S b`, and `Γ ⊢ S ≈ S' : Ty_i`, then `El Γ t S' b`. -/
theorem UnivGluing.respects_tm_ty_eq {i : ℕ} {a b : D} {P : TyPred} {El : TmPred}
    {Γ : Ctx} {t S S' : Exp}
    (h : UnivGluing i a P El) (ht : El Γ t S b) (hSS' : TermEq Γ S S' (.ty i)) :
    El Γ t S' b :=
  h.respects_eq.2.2 ht hSS'

/-! ## Direct Realizability (`Ne` Enters `El`, `El` Enters `Nf`, and Type Readback) -/

private theorem natValPred_readback_kripke {Γ : Ctx} {S t : Exp} {i : ℕ} {b : D}
    (hSNat : TermEq Γ S .nat (.ty i)) (hVal : NatValPred Γ S t b) :
    ∀ {Δ : Ctx} {φ : Wk}, KripkeWk Δ φ Γ →
      ∃ w : Exp, ReadNf Δ.length (.down .n b) w ∧ TermEq Δ (t.wk φ) w (S.wk φ) := by
  induction hVal with
  | ze hEq =>
    exact fun hφ => ⟨.ze, ReadNf.nZe _, hEq.wk hφ.wkTyping⟩
  | su _ hEq ih =>
    intro Δ φ hφ
    rcases ih hφ with ⟨w', hw', ht'w'⟩
    have hSφ : TermEq Δ (S.wk φ) .nat (.ty i) := hSNat.wk hφ.wkTyping
    have hsu : TermEq Δ (.su _) (.su w') (S.wk φ) :=
      (TermEq.suCong (ht'w'.conv_eq hSφ)).conv_eq hSφ.tmSym
    exact ⟨.su w', ReadNf.nSu hw', TermEq.tmTrans (hEq.wk hφ.wkTyping) hsu⟩
  | ne hNe =>
    exact fun hφ =>
      let ⟨u, hu, htu⟩ := (nePred_iff.mp hNe).2.2 hφ
      ⟨u, ReadNf.nNe .n hu, htu⟩

/-- Simultaneous induction core for neutral reflection, Kripke normal-form readback, and Kripke
type readback on `(i, a ∈ 𝒰_i^* ↘ P ↘ El)`. -/
private theorem realizability_core {i : ℕ} :
    ∀ {a : D} {P : TyPred} {El : TmPred}, UnivGluing i a P El →
      (∀ {Γ : Ctx} {t S : Exp} {w : Dn},
        P Γ S → NePred Γ t S w → El Γ t S (.up a w)) ∧
      (∀ {Γ : Ctx} {t S : Exp} {b : D},
        El Γ t S b → ∀ {Δ : Ctx} {φ : Wk}, KripkeWk Δ φ Γ →
          ∃ w : Exp, ReadNf Δ.length (.down a b) w ∧ TermEq Δ (t.wk φ) w (S.wk φ)) ∧
      (∀ {Γ : Ctx} {S : Exp},
        P Γ S → ∀ {Δ : Ctx} {φ : Wk}, KripkeWk Δ φ Γ →
          ∃ W : Exp, ReadTy Δ.length a W ∧ TermEq Δ (S.wk φ) W (.ty i)) := by
  induction i using Nat.strongRecOn with
  | ind i ih_lvl =>
    intro a P El h
    induction h using UnivGluing.ind with
    | gNe A e _ hP hEl =>
      refine ⟨fun {_ _ _ w} hPS hNe =>
          hEl.mpr (neuTermPred_iff.mpr ⟨hP.mp hPS, .up A e, w, rfl, hNe⟩),
        fun {_ _ _ _} ht {_ _} hφ => ?_,
        fun {_ _} hPS {_ _} hφ => ?_⟩
      · rcases neuTermPred_iff.mp (hEl.mp ht) with ⟨_, A₀, w, rfl, hNe⟩
        rcases (nePred_iff.mp hNe).2.2 hφ with ⟨u, hu, htu⟩
        exact ⟨u, ReadNf.ne A e A₀ hu, htu⟩
      · rcases (neuTypePred_iff.mp (hP.mp hPS)).2 hφ with ⟨u, hu, hSu⟩
        exact ⟨u, ReadTy.ne A hu, hSu⟩
    | gNat hP hEl =>
      refine ⟨fun {_ _ _ _} hPS hNe =>
          hEl.mpr (natTermPred_iff.mpr ⟨hP.mp hPS, NatValPred.ne hNe⟩),
        fun {_ _ _ _} ht => ?_,
        fun {_ _} hPS {_ _} hφ =>
          ⟨.nat, ReadTy.n _, (natTypePred_iff.mp (hP.mp hPS)).wk hφ.wkTyping⟩⟩
      rcases natTermPred_iff.mp (hEl.mp ht) with ⟨hSNat, hVal⟩
      exact natValPred_readback_kripke (natTypePred_iff.mp hSNat) hVal
    | @gUniv j _ _ hj hP hEl =>
      refine ⟨fun {Γ t S w} hPS hNe => ?_, fun {_ _ _ _} ht {_ _} hφ => ?_,
        fun {_ _} hPS {_ _} hφ =>
          ⟨.ty j, ReadTy.u _ j, (univTypePred_iff.mp (hP.mp hPS)).wk hφ.wkTyping⟩⟩
      · have hS : TermEq Γ S (.ty j) (.ty i) := univTypePred_iff.mp (hP.mp hPS)
        rcases nePred_iff.mp hNe with ⟨htTy, hwPer, hK⟩
        have hGj : UnivGluing j (.up (.u j) w) (NeuTypePred j w) (NeuTermPred j w) :=
          UnivGluing.gNe (.u j) hwPer (TyPredEquiv.refl _) (TmPredEquiv.refl _)
        have hPbt : NeuTypePred j w Γ t :=
          neuTypePred_iff.mpr ⟨htTy.conv_eq hS, fun {_ _} hφ =>
            let ⟨u, hu, htu⟩ := hK hφ
            ⟨u, hu, htu.conv_eq (hS.wk hφ.wkTyping)⟩⟩
        exact hEl.mpr (univTermPred_iff.mpr ⟨htTy, hS, _, _, hGj, hPbt⟩)
      · rcases univTermPred_iff.mp (hEl.mp ht) with ⟨_, hS, _, _, hGb, hPb⟩
        rcases (ih_lvl j hj hGb).2.2 hPb hφ with ⟨W, hW, htW⟩
        exact ⟨W, ReadNf.ty j hW, htW.conv_eq (hS.wk hφ.wkTyping).tmSym⟩
    | @gPi a₀ T ρ R_I R P_I El_I P_O El_O _ _ hA hRI _ hR hP hEl ihA ihCod =>
      have hFresh : ∀ {Γ Δ : Ctx} {φ : Wk} {S₁ : Exp},
          (∀ {Δ' : Ctx} {ψ : Wk}, KripkeWk Δ' ψ Γ → P_I Δ' (S₁.wk ψ)) → KripkeWk Δ φ Γ →
          Typing Δ (S₁.wk φ) (.ty i) ∧ CtxWf (S₁.wk φ :: Δ) ∧
          KripkeWk (S₁.wk φ :: Δ) (wkComp φ wkShift) Γ ∧
          ∃ (hb_n : R_I (.up a₀ (.var Δ.length)) (.up a₀ (.var Δ.length))) (B : D),
            El_I (S₁.wk φ :: Δ) (.var 0) (S₁.wk (wkComp φ wkShift)) (.up a₀ (.var Δ.length)) ∧
            Eval T (envExt ρ (.up a₀ (.var Δ.length))) B := by
        intro Γ Δ φ S₁ hDom hφ
        have hS1φ : Typing Δ (S₁.wk φ) (.ty i) := hA.typ_escape (hDom hφ)
        have hShift : KripkeWk (S₁.wk φ :: Δ) wkShift Δ :=
          KripkeWk.single_shift hS1φ.ctxWf hS1φ
        have hb_n : R_I (.up a₀ (.var Δ.length)) (.up a₀ (.var Δ.length)) :=
          hRI.ne_in_rel (PerNe.var Δ.length)
        rcases hR.pi_codomain_eval hRI hb_n with ⟨B, _, _, hTB, _, _⟩
        have hElVar : El_I (S₁.wk φ :: Δ) (.var 0) (S₁.wk (wkComp φ wkShift))
            (.up a₀ (.var Δ.length)) := by
          rw [← S₁.wk_wk φ wkShift]
          exact ihA.1 (hA.mono_ty (hDom hφ) hShift) (NePred.var_zero hS1φ)
        exact ⟨hS1φ, CtxWf.ext hS1φ.ctxWf hS1φ, KripkeWk.shift hφ hS1φ, hb_n, B, hElVar, hTB⟩
      refine ⟨fun {Γ t S w} hPS hNe => ?_, fun {Γ t S f} hElf {Δ φ} hφ => ?_,
        fun {Γ S} hPS {Δ φ} hφ => ?_⟩
      · rcases piTypePred_iff.mp (hP.mp hPS) with ⟨S₁, S₂, hEqPi, hDom, hCodP⟩
        rcases nePred_iff.mp hNe with ⟨htTy, hwPer, hK⟩
        refine hEl.mpr (piTermPred_iff.mpr
          ⟨htTy, hR.ne_in_rel hwPer, S₁, S₂, hEqPi, hDom, hCodP,
            fun {Δ φ} hφ {s b} hb hs => ?_⟩)
        rcases hR.pi_codomain_eval hRI hb with ⟨c_b, _, _, hTc, _, _⟩
        have hsTy : Typing Δ s (S₁.wk φ) := (hA.trm_escape hs).1
        have hPerNfs : PerNf (.down a₀ b) (.down a₀ b) := hRI.readback_nf hb
        rcases hEqPi.presup.2.2.1.pi_inv with ⟨_, hS1k, hS2k⟩
        have happTy : Typing Δ (.app (t.wk φ) s) (S₂.subst (substExt (wkToSubst φ) s)) := by
          rw [← S₂.wk_wkQ_substSingle φ s]
          exact Typing.lamE (hS1k.wk hφ.wkTyping) (hS2k.wk (wkTyping_q hφ.wkTyping hS1k))
            ((htTy.conv_eq hEqPi).wk hφ.wkTyping) hsTy
        have hNeApp : NePred Δ (.app (t.wk φ) s) (S₂.subst (substExt (wkToSubst φ) s))
            (.app w (.down a₀ b)) := by
          refine nePred_iff.mpr ⟨happTy, PerNe.app hwPer hPerNfs, fun {Δ' ψ} hψ => ?_⟩
          rcases hK (hφ.comp hψ) with ⟨u_w, hu_w, htu_w⟩
          rcases ihA.2.1 hs hψ with ⟨w_b, hw_b, hsw_b⟩
          have htu_pi : TermEq Δ' ((t.wk φ).wk ψ) u_w
              (.pi ((S₁.wk φ).wk ψ) ((S₂.wk (wkQ φ)).wk (wkQ ψ))) := by
            simpa only [Exp.wk_wk, Exp.wk_pi, wkQ_comp] using
              htu_w.conv_eq (hEqPi.wk (hφ.comp hψ).wkTyping)
          have happEq := TermEq.appCong htu_pi hsw_b
          rw [Exp.wk_substSingle_comm, S₂.wk_wkQ_substSingle φ s] at happEq
          exact ⟨.app u_w w_b, ReadNe.app hu_w hw_b, happEq⟩
        exact ⟨.up c_b (.app w (.down a₀ b)), EvalApp.ne hTc,
          (ihCod hb hTc).1 (hCodP hφ hb hs) hNeApp⟩
      · rcases piTermPred_iff.mp (hEl.mp hElf) with ⟨ht, _, S₁, S₂, hEqPi, hDom, _, hApp⟩
        rcases hFresh hDom hφ with ⟨hS1φ, hΔ'Wf, hφ', hb_n, B, hElVar, hTB⟩
        rcases hApp hφ' hb_n hElVar with ⟨c, hfc, hElc⟩
        rw [S₂.subst_ext_wkToSubst_shift_var_zero φ, ← t.wk_wk φ wkShift] at hElc
        rcases (ihCod hb_n hTB).2.1 hElc (KripkeWk.id hΔ'Wf) with ⟨w, hw, hwEq⟩
        rw [Exp.wk_id, Exp.wk_id] at hwEq
        rcases hEqPi.presup.2.2.1.pi_inv with ⟨_, hS1k, hS2k⟩
        have ht_pi : Typing Δ (t.wk φ) (.pi (S₁.wk φ) (S₂.wk (wkQ φ))) :=
          (ht.conv_eq hEqPi).wk hφ.wkTyping
        have hEta := TermEq.piEta (hS1k.wk hφ.wkTyping)
          (hS2k.wk (wkTyping_q hφ.wkTyping hS1k)) ht_pi
        exact ⟨.lam w, ReadNf.pi hfc hTB hw,
          (TermEq.tmTrans hEta (TermEq.lamCong hS1φ hwEq)).conv_eq
            (hEqPi.wk hφ.wkTyping).tmSym⟩
      · rcases piTypePred_iff.mp (hP.mp hPS) with ⟨S₁, S₂, hEqPi, hDom, hCodP⟩
        rcases hFresh hDom hφ with ⟨hS1φ, hΔ'Wf, hφ', hb_n, B, hElVar, hTB⟩
        rcases ihA.2.2 (hDom hφ) (KripkeWk.id hS1φ.ctxWf) with ⟨W_S, hWS, hEqS1⟩
        rw [Exp.wk_id] at hEqS1
        have hPO_S2 : P_O hb_n (S₁.wk φ :: Δ) (S₂.wk (wkQ φ)) := by
          simpa only [Exp.subst_ext_wkToSubst_shift_var_zero] using hCodP hφ' hb_n hElVar
        rcases (ihCod hb_n hTB).2.2 hPO_S2 (KripkeWk.id hΔ'Wf) with ⟨W_T, hWT, hEqS2⟩
        rw [Exp.wk_id] at hEqS2
        exact ⟨.pi W_S W_T, ReadTy.pi hWS hTB hWT,
          TermEq.tmTrans (hEqPi.wk hφ.wkTyping) (TermEq.piCong hEqS1 hEqS2)⟩

/-- Direct neutral realizability (`Ne` enters `El`): if `a ∈ 𝒰_i^* ↘ P ↘ El`, `P Γ S`, and
`NePred Γ t S w`, then `El Γ t S (↑^a(w))`. -/
theorem UnivGluing.ne_enters_el {i : ℕ} {a : D} {P : TyPred} {El : TmPred}
    {Γ : Ctx} {t S : Exp} {w : Dn}
    (h : UnivGluing i a P El) (hPS : P Γ S) (hNe : NePred Γ t S w) :
    El Γ t S (.up a w) :=
  (realizability_core h).1 hPS hNe

/-- Direct normal-form realizability (`El` enters `Nf`): if `a ∈ 𝒰_i^* ↘ P ↘ El` and `El Γ t S b`,
then `NfPred a Γ t S b`. -/
theorem UnivGluing.el_enters_nf {i : ℕ} {a b : D} {P : TyPred} {El : TmPred}
    {Γ : Ctx} {t S : Exp}
    (h : UnivGluing i a P El) (ht : El Γ t S b) :
    NfPred a Γ t S b := by
  rcases h.implies_per with ⟨_, hU⟩
  exact nfPred_iff.mpr
    ⟨(h.trm_escape ht).1, hU.readback_nf (h.tm_implies_per hU ht), (realizability_core h).2.1 ht⟩

/-- Direct type readback: if `a ∈ 𝒰_i^* ↘ P ↘ El` and `P Γ S`, then under every Kripke weakening
`Δ ⊢_k φ : Γ`, `a` reads back at `|Δ|` to a type `W` with `Δ ⊢ S[φ] ≈ W : Ty_i`. -/
theorem UnivGluing.ty_readback {i : ℕ} {a : D} {P : TyPred} {El : TmPred}
    {Γ : Ctx} {S : Exp}
    (h : UnivGluing i a P El) (hPS : P Γ S) :
    ∀ {Δ : Ctx} {φ : Wk}, KripkeWk Δ φ Γ →
      ∃ W : Exp, ReadTy Δ.length a W ∧ TermEq Δ (S.wk φ) W (.ty i) :=
  (realizability_core h).2.2 hPS

/-- Any two syntactic types `S, S'` glued to the same semantic type `a ∈ 𝒰_i^* ↘ P ↘ El` are
judgmentally equal at `Ty_i` (`Γ ⊢ S ≈ S' : Ty_i`). -/
theorem UnivGluing.type_unique_eq {i : ℕ} {a : D} {P : TyPred} {El : TmPred}
    {Γ : Ctx} {S S' : Exp}
    (h : UnivGluing i a P El) (hS : P Γ S) (hS' : P Γ S') :
    TermEq Γ S S' (.ty i) := by
  have hΓ : CtxWf Γ := (h.typ_escape hS).ctxWf
  rcases h.ty_readback hS (KripkeWk.id hΓ) with ⟨W, hW, hSW⟩
  rcases h.ty_readback hS' (KripkeWk.id hΓ) with ⟨W', hW', hS'W'⟩
  cases hW.det hW'
  rw [Exp.wk_id] at hSW hS'W'
  exact TermEq.tmTrans hSW hS'W'.tmSym

/-! ## Cumulativity of `𝒰_i^*` and Context Gluing Functionality -/

private theorem termEq_liftUniv {Γ : Ctx} {S T : Exp} {i j : ℕ}
    (hij : i ≤ j) (hEq : TermEq Γ S T (.ty i)) : TermEq Γ S T (.ty j) :=
  TermEq.tmSubsump (Typing.uWf j hEq.ctxWf) hEq (Subtyping.subUniv hEq.ctxWf hij)

/-- Existence of lifted gluing predicates under universe cumulativity: if `i ≤ j` and
`a ∈ 𝒰_i^* ↘ P ↘ El`, then there exist `P', El'` with `a ∈ 𝒰_j^* ↘ P' ↘ El'`. -/
theorem UnivGluing.exists_cumul {i j : ℕ} {a : D} {P : TyPred} {El : TmPred}
    (hij : i ≤ j) (h : UnivGluing i a P El) :
    ∃ (P' : TyPred) (El' : TmPred), UnivGluing j a P' El' := by
  induction h using UnivGluing.ind with
  | gNe A e he _ _ =>
    exact ⟨NeuTypePred j e, NeuTermPred j e,
      UnivGluing.gNe A he (TyPredEquiv.refl _) (TmPredEquiv.refl _)⟩
  | gNat _ _ =>
    exact ⟨NatTypePred j, NatTermPred j,
      UnivGluing.gNat (TyPredEquiv.refl _) (TmPredEquiv.refl _)⟩
  | @gUniv k _ _ hki _ _ =>
    exact ⟨UnivTypePred j k, UnivTermPred j k,
      UnivGluing.gUniv (Nat.lt_of_lt_of_le hki hij) (TyPredEquiv.refl _) (TmPredEquiv.refl _)⟩
  | @gPi a₀ T ρ R_I R _ _ _ _ _ _ _ hRI _ hR _ _ ihA ihCod =>
    rcases ihA with ⟨P_I', El_I', hAI'⟩
    have hFib : ∀ {b : D} (hb : R_I b b),
        ∃ (P_c' : TyPred) (El_c' : TmPred),
          ∀ {c : D}, Eval T (envExt ρ b) c → UnivGluing j c P_c' El_c' := by
      intro b hb
      rcases hR.pi_codomain_eval hRI hb with ⟨c₀, _, _, hc₀, _, _⟩
      rcases ihCod hb hc₀ with ⟨P_c', El_c', hGc₀⟩
      refine ⟨P_c', El_c', fun {c} hc => ?_⟩
      cases hc.det hc₀
      exact hGc₀
    let P_O' : ∀ {b : D}, R_I b b → TyPred := fun {_} hb => Classical.choose (hFib hb)
    let El_O' : ∀ {b : D}, R_I b b → TmPred :=
      fun {_} hb => Classical.choose (Classical.choose_spec (hFib hb))
    have hCod' : ∀ {b : D} (hb : R_I b b) {c : D},
        Eval T (envExt ρ b) c → UnivGluing j c (P_O' hb) (El_O' hb) :=
      fun {_} hb {_} hc => Classical.choose_spec (Classical.choose_spec (hFib hb)) hc
    exact ⟨PiTypePred j R_I P_I' El_I' P_O', PiTermPred j R R_I P_I' El_I' P_O' El_O',
      UnivGluing.gPi hAI' (hRI.cumul hij) hCod' (hR.cumul hij)
        (TyPredEquiv.refl _) (TmPredEquiv.refl _)⟩

/-- Subrelation cumulativity of the Kripke gluing model: for `i ≤ j`, `a ∈ 𝒰_i^* ↘ P ↘ El`,
and `a ∈ 𝒰_j^* ↘ P' ↘ El'`, type and term predicates raise from `i` to `j`, and term predicates
lower from `j` to `i` whenever the syntactic type satisfies `P` at level `i`. -/
theorem UnivGluing.cumul {i j : ℕ} {a : D} {P P' : TyPred} {El El' : TmPred}
    (hij : i ≤ j) (hi : UnivGluing i a P El) (hj : UnivGluing j a P' El') :
    (∀ {Γ : Ctx} {S : Exp}, P Γ S → P' Γ S) ∧
    (∀ {Γ : Ctx} {t S : Exp} {b : D}, El Γ t S b → El' Γ t S b) ∧
    (∀ {Γ : Ctx} {t S : Exp} {b : D}, P Γ S → El' Γ t S b → El Γ t S b) := by
  induction hi using UnivGluing.ind generalizing P' El' with
  | gNe _ e _ hP hEl =>
    rcases univGluing_up_iff.mp hj with ⟨_, hP', hEl'⟩
    have hRaiseTy : ∀ {Γ : Ctx} {S : Exp}, NeuTypePred i e Γ S → NeuTypePred j e Γ S := by
      intro Γ S hS
      rcases neuTypePred_iff.mp hS with ⟨hSTy, hK⟩
      refine neuTypePred_iff.mpr ⟨hSTy.liftUniv hij, fun {_ _} hφ => ?_⟩
      rcases hK hφ with ⟨u, hu, hSu⟩
      exact ⟨u, hu, termEq_liftUniv hij hSu⟩
    refine ⟨fun {_ _} hS => hP'.mpr (hRaiseTy (hP.mp hS)),
      fun {_ _ _ _} ht => ?_, fun {_ _ _ _} hS ht' => ?_⟩
    · rcases neuTermPred_iff.mp (hEl.mp ht) with ⟨hS, hRest⟩
      exact hEl'.mpr (neuTermPred_iff.mpr ⟨hRaiseTy hS, hRest⟩)
    · rcases neuTermPred_iff.mp (hEl'.mp ht') with ⟨_, hRest⟩
      exact hEl.mpr (neuTermPred_iff.mpr ⟨hP.mp hS, hRest⟩)
  | gNat hP hEl =>
    rcases univGluing_nat_iff.mp hj with ⟨hP', hEl'⟩
    refine ⟨fun {_ _} hS => hP'.mpr (natTypePred_iff.mpr
        (termEq_liftUniv hij (natTypePred_iff.mp (hP.mp hS)))),
      fun {_ _ _ _} ht => ?_, fun {_ _ _ _} hS ht' => ?_⟩
    · rcases natTermPred_iff.mp (hEl.mp ht) with ⟨hS, hVal⟩
      exact hEl'.mpr (natTermPred_iff.mpr
        ⟨natTypePred_iff.mpr (termEq_liftUniv hij (natTypePred_iff.mp hS)), hVal⟩)
    · rcases natTermPred_iff.mp (hEl'.mp ht') with ⟨_, hVal⟩
      exact hEl.mpr (natTermPred_iff.mpr ⟨hP.mp hS, hVal⟩)
  | @gUniv k _ _ _ hP hEl =>
    rcases univGluing_univ_iff.mp hj with ⟨_, hP', hEl'⟩
    refine ⟨fun {_ _} hS => hP'.mpr (univTypePred_iff.mpr
        (termEq_liftUniv hij (univTypePred_iff.mp (hP.mp hS)))),
      fun {_ _ _ _} ht => ?_, fun {_ _ _ _} hS ht' => ?_⟩
    · rcases univTermPred_iff.mp (hEl.mp ht) with ⟨htTy, hS, hRest⟩
      exact hEl'.mpr (univTermPred_iff.mpr ⟨htTy, termEq_liftUniv hij hS, hRest⟩)
    · rcases univTermPred_iff.mp (hEl'.mp ht') with ⟨htTy, _, hRest⟩
      exact hEl.mpr (univTermPred_iff.mpr ⟨htTy, univTypePred_iff.mp (hP.mp hS), hRest⟩)
  | @gPi a₀ T ρ R_I R P_I El_I P_O El_O _ _ _ hRI _ hR hP hEl ihA ihCod =>
    rcases hj.pi_inv with
      ⟨R_I', R', P_I', El_I', P_O', El_O', hA', hRI', hCod', hR', hP', hEl'⟩
    rcases ihA hA' with ⟨ihTyA, ihTmA, ihLowA⟩
    have hEqRI : RelEquiv R_I R_I' := UnivPer.functional hRI hRI'
    have hEqR : RelEquiv R R' := UnivPer.functional hR hR'
    have hRaisePiTy : ∀ {Γ : Ctx} {S : Exp},
        PiTypePred i R_I P_I El_I P_O Γ S → PiTypePred j R_I' P_I' El_I' P_O' Γ S := by
      intro Γ S hPiS
      rcases piTypePred_iff.mp hPiS with ⟨S₁, S₂, hEq, hDom, hCodP⟩
      refine piTypePred_iff.mpr ⟨S₁, S₂, termEq_liftUniv hij hEq,
        fun {_ _} hφ => ihTyA (hDom hφ), fun {_ _} hφ {_ b} hb' hs' => ?_⟩
      have hb : R_I b b := (hEqRI.iff b b).mpr hb'
      rcases hR.pi_codomain_eval hRI hb with ⟨c, _, _, hc, _, _⟩
      exact (ihCod hb hc (hCod' hb' hc)).1 (hCodP hφ hb (ihLowA (hDom hφ) hs'))
    refine ⟨fun {_ _} hS => hP'.mpr (hRaisePiTy (hP.mp hS)),
      fun {_ _ _ _} ht => ?_, fun {Γ t S f} hS ht' => ?_⟩
    · rcases piTermPred_iff.mp (hEl.mp ht) with ⟨htTy, hf, S₁, S₂, hEq, hDom, hCodP, hApp⟩
      refine hEl'.mpr (piTermPred_iff.mpr
        ⟨htTy, (hEqR.iff _ _).mp hf, S₁, S₂, termEq_liftUniv hij hEq,
          fun {_ _} hφ => ihTyA (hDom hφ),
          fun {_ _} hφ {_ b} hb' hs' => ?_, fun {_ _} hφ {_ b} hb' hs' => ?_⟩)
      · have hb : R_I b b := (hEqRI.iff b b).mpr hb'
        rcases hR.pi_codomain_eval hRI hb with ⟨c, _, _, hc, _, _⟩
        exact (ihCod hb hc (hCod' hb' hc)).1 (hCodP hφ hb (ihLowA (hDom hφ) hs'))
      · have hb : R_I b b := (hEqRI.iff b b).mpr hb'
        rcases hR.pi_codomain_eval hRI hb with ⟨c₀, _, _, hc₀, _, _⟩
        rcases hApp hφ hb (ihLowA (hDom hφ) hs') with ⟨c, hfc, hElc⟩
        exact ⟨c, hfc, (ihCod hb hc₀ (hCod' hb' hc₀)).2.1 hElc⟩
    · rcases piTypePred_iff.mp (hP.mp hS) with ⟨S₁, S₂, hEq, hDom, hCodP⟩
      rcases piTermPred_iff.mp (hEl'.mp ht') with
        ⟨htTy, hf', S₁', S₂', _, hDom', hCodP', hApp'⟩
      refine hEl.mpr (piTermPred_iff.mpr
        ⟨htTy, (hEqR.iff f f).mpr hf', S₁, S₂, hEq, hDom, hCodP,
          fun {Δ φ} hφ {s b} hb hs => ?_⟩)
      have hb' : R_I' b b := (hEqRI.iff b b).mp hb
      have hEqDom : TermEq Δ (S₁.wk φ) (S₁'.wk φ) (.ty j) :=
        hA'.type_unique_eq (ihTyA (hDom hφ)) (hDom' hφ)
      have hs' : El_I' Δ s (S₁'.wk φ) b := hA'.respects_tm_ty_eq (ihTmA hs) hEqDom
      rcases hApp' hφ hb' hs' with ⟨c, hfc, hElc'⟩
      rcases hR.pi_codomain_eval hRI hb with ⟨c₀, _, _, hc₀, _, _⟩
      have hGCod' : UnivGluing j c₀ (P_O' hb') (El_O' hb') := hCod' hb' hc₀
      rcases ihCod hb hc₀ hGCod' with ⟨ihTyC, _, ihLowC⟩
      have hPO_S2 : P_O hb Δ (S₂.subst (substExt (wkToSubst φ) s)) := hCodP hφ hb hs
      have hEqCod : TermEq Δ (S₂'.subst (substExt (wkToSubst φ) s))
          (S₂.subst (substExt (wkToSubst φ) s)) (.ty j) :=
        hGCod'.type_unique_eq (hCodP' hφ hb' hs') (ihTyC hPO_S2)
      have hElc'_conv : El_O' hb' Δ (.app (t.wk φ) s)
          (S₂.subst (substExt (wkToSubst φ) s)) c :=
        hGCod'.respects_tm_ty_eq hElc' hEqCod
      exact ⟨c, hfc, ihLowC hPO_S2 hElc'_conv⟩

private theorem ctxGluing_func_sub {Γ : Ctx} {Sb₁ Sb₂ : SbPred}
    (h1 : CtxGluing Γ Sb₁) (h2 : CtxGluing Γ Sb₂) :
    ∀ {Δ : Ctx} {σ : Subst} {ρ : Env}, Sb₁ Δ σ ρ → Sb₂ Δ σ ρ := by
  induction h1 generalizing Sb₂ with
  | emp hEq1 =>
    cases h2 with
    | emp hEq2 => exact fun h => hEq2.mpr (hEq1.mp h)
  | @ext Γ₀ S i₁ Sb_T1 _ _ _ _ hEq1 ih =>
    cases h2 with
    | @ext _ _ i₂ Sb_T2 _ hΓ2 _ hUniv2 hEq2 =>
      intro Δ σ ρ hSb1
      rcases ctxConsPred_iff.mp (hEq1.mp hSb1) with
        ⟨hσ, hTail1, a₁, P₁, El₁, hEv1, hG1, _, hEl0_1⟩
      have hTail2 : Sb_T2 Δ (substComp (wkToSubst wkShift) σ) (envDrop ρ) := ih hΓ2 hTail1
      rcases hUniv2 hTail2 with ⟨a₂, P₂, El₂, hEv2, hG2, hP2⟩
      cases hEv1.det hEv2
      rcases hG1.exists_cumul (Nat.le_max_left i₁ i₂) with ⟨P_m, El_m, hGm⟩
      have hEl_m := (hG1.cumul (Nat.le_max_left i₁ i₂) hGm).2.1 hEl0_1
      have hEl0_2 := (hG2.cumul (Nat.le_max_right i₁ i₂) hGm).2.2 hP2 hEl_m
      exact hEq2.mpr (ctxConsPred_iff.mpr ⟨hσ, hTail2, a₁, P₂, El₂, hEv1, hG2, hP2, hEl0_2⟩)

/-- Functionality of context gluing: if `Γ ↘ Sb₁` and `Γ ↘ Sb₂`, then `Sb₁ ⇔ Sb₂` even when
bindings in `Γ` are witnessed at different universe levels. -/
theorem CtxGluing.functional {Γ : Ctx} {Sb₁ Sb₂ : SbPred}
    (h1 : CtxGluing Γ Sb₁) (h2 : CtxGluing Γ Sb₂) : SbPredEquiv Sb₁ Sb₂ :=
  sbPredEquiv_iff.mpr fun _ _ _ => ⟨ctxGluing_func_sub h1 h2, ctxGluing_func_sub h2 h1⟩

end Papers.arxiv_2610_21131
