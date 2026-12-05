module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander W. Kocurek, James Walsh, Yale
   Weiss, "Incompleteness in Quantified Conditional Logic", arXiv:2602.04073,
   https://arxiv.org/abs/2602.04073. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2602_04073.QSTCombinators

/-!
# Direct Axiomatic Equivalence $\mathsf{QST} \equiv \mathsf{QC2^v_=}$

Formalizes Section 3 (Footnote 15 and lines 725–727) of Kocurek, Walsh, and Weiss
(`arXiv:2602.04073v1`): $\alpha$-equivalence invariance and simultaneous variable substitution in
$\mathsf{QC2^v}$, admissibility of Rule 17 in $\mathsf{QST}$, and the direct axiomatic equivalence
$\mathsf{QST} \equiv \mathsf{QC2^v_=}$.

## Main declarations

* `Papers.arxiv_2602_04073.Formula.AlphaEquiv.qc2v_iff`, `QC2vProves.subst`: $\alpha$-equivalence
  and simultaneous capture-avoiding variable substitution in $\mathsf{QC2^v}$.
* `Papers.arxiv_2602_04073.QSTProves.toQC2vEq`, `QC2vProves.toQSTWithoutRule17`,
  `qstProves_iff_qstWithoutRule17Proves`, `qstProves_iff_qc2vEqProves`,
  `qstLogic_eq_qc2vEqLogic`: Footnote 15 and $\mathsf{QST} \equiv \mathsf{QC2^v_=}$.

## Source correspondence

* `arXiv:2602.04073v1`, `main.tex` lines 600–604 (Footnote 15) and lines 725–727.
-/

public section

namespace Papers.arxiv_2602_04073

/-! ### Equivalence Replacement and Simultaneous Renaming in $\mathsf{QC2^v}$ -/

theorem qc2vSys (vs : VarDomSig) : C2Sys (QC2vProves vs) :=
  ⟨⟨QC2vProves.pl, QC2vProves.mp⟩, C2Proves.toQC2v vs, QC2vProves.cnec⟩

private def QC2vEq (φ : Formula .withEq) : Prop := QC2vProves .withEq φ

private theorem qc2vEq_cast {φ ψ : Formula .withEq} (h : φ = ψ)
    (hp : QC2vProves .withEq ψ) : QC2vProves .withEq φ := h ▸ hp

private theorem qc2v_all_imp_of_fresh {vs : VarDomSig} {x₁ x₂ w : ℕ}
    {φ₁ φ₂ : Formula vs.toLangSig}
    (hw₁ : w ∉ (Formula.all x₁ φ₁).freeVars) (hw₂ : w ∉ (Formula.all x₂ φ₂).freeVars)
    (h : QC2vProves vs (.imp (φ₁.substSingle x₁ w) (φ₂.substSingle x₂ w))) :
    QC2vProves vs (.imp (.all x₁ φ₁) (.all x₂ φ₂)) := by
  let S := qc2vSys vs
  have hstep := S.andImp (S.tr (.allElim x₁ w φ₁) h)
  rw [← Formula.nestedWould_nil (.imp (vs.exForm w) (φ₂.substSingle x₂ w))] at hstep
  simpa only [Formula.nestedWould_nil] using QC2vProves.allIntro (by simp) hw₁ hw₂ hstep

private theorem qc2vEq_all_imp_of_fresh {x₁ x₂ w : ℕ} {φ₁ φ₂ : Formula .withEq}
    (hw₁ : w ∉ (Formula.all x₁ φ₁).freeVars) (hw₂ : w ∉ (Formula.all x₂ φ₂).freeVars)
    (h : QC2vEq (.imp (φ₁.substSingle x₁ w) (φ₂.substSingle x₂ w))) :
    QC2vEq (.imp (.all x₁ φ₁) (.all x₂ φ₂)) :=
  qc2v_all_imp_of_fresh (vs := .withEq) hw₁ hw₂ h

/-- Every $\alpha$-equivalent pair of formulas is provably equivalent in $\mathsf{QC2^v}$. -/
theorem Formula.AlphaEquiv.qc2v_iff {vs : VarDomSig} {φ₁ φ₂ : Formula vs.toLangSig}
    (h : Formula.AlphaEquiv φ₁ φ₂) : QC2vProves vs (φ₁.iff φ₂) :=
  (qc2vSys vs).alphaEquivIff (fun hw₁ hw₂ himp _ ↦ qc2v_all_imp_of_fresh
    (fun hm ↦ hw₁ (Finset.mem_of_mem_erase (by simpa using hm)))
    (fun hm ↦ hw₂ (Finset.mem_of_mem_erase (by simpa using hm))) himp) h

private theorem qc2vEq_eq_symm (a b : ℕ) :
    QC2vProves .withEq (.imp (.eqPred a b) (.eqPred b a)) := by
  let S := qc2vSys .withEq
  have hsub := QC2vProves.idExtra (.eqSubst a b (.eqPred b a))
  have heq : (Formula.eqPred b a).substSingle a b = .eqPred b b := by
    rw [Formula.substSingle_def, Formula.subst_eqPred]; by_cases hab : b = a <;> simp [hab]
  rw [heq] at hsub
  exact S.ctxMP (S.wk (.eqPred a b) (.idExtra (.eqRefl b))) (S.ctxIffMp2 hsub)

/-- Admissibility of simultaneous capture-avoiding variable substitution in $\mathsf{QC2^v}$. -/
theorem QC2vProves.subst {vs : VarDomSig} {ψ : Formula vs.toLangSig}
    (h : QC2vProves vs ψ) (σ : ℕ → ℕ) : QC2vProves vs (ψ.subst σ) := by
  let S := qc2vSys vs
  induction h generalizing σ with
  | pl hp => exact .pl (hp.subst σ)
  | idAx φ => rw [Formula.subst_would]; exact .idAx (φ.subst σ)
  | cso α β γ =>
      simp only [Formula.subst_imp, Formula.subst_and, Formula.subst_would]
      exact .cso (α.subst σ) (β.subst σ) (γ.subst σ)
  | cen α β =>
      simp only [Formula.subst_imp, Formula.subst_would]; exact .cen (α.subst σ) (β.subst σ)
  | cem α β =>
      simp only [Formula.subst_or, Formula.subst_would, Formula.subst_neg]
      exact .cem (α.subst σ) (β.subst σ)
  | allElim x y φ =>
      simp only [Formula.subst_imp, Formula.subst_and]
      set x' := Formula.freshBoundVar σ x φ; let σ' := Function.update σ x x'
      rw [Formula.subst_all]
      have hrhs : QC2vProves vs
          (((φ.subst σ').substSingle x' (σ y)).iff ((φ.substSingle x y).subst σ)) := by
        have hl1 := Formula.alphaEquiv_subst_substSingle φ σ x (σ y)
        have hl2 := Formula.alphaEquiv_subst_comp φ (Function.update id x y) σ
          (Function.update σ x (σ y)) fun u _ ↦ by by_cases hux : u = x <;> simp [hux]
        rw [Formula.substSingle_def (φ := φ)]; exact (hl1.trans hl2.symm).qc2v_iff
      have hstep1 := QC2vProves.mp (vs.alphaEquiv_subst_exForm σ y).symm.qc2v_iff
        (.mp (.allElim x' (σ y) (φ.subst σ')) (S.taut
          (.imp (.imp (.and .v0 .v1) .v2) (.imp (.iff .v1 .v3) (.imp (.and .v0 .v3) .v2)))
          (.all x' (φ.subst σ')) (vs.exForm (σ y)) ((φ.subst σ').substSingle x' (σ y))
          ((vs.exForm y).subst σ)))
      exact S.tr hstep1 (S.iffMp1 hrhs)
  | idExtra hex => cases hex with
    | eqRefl x =>
        exact qc2vEq_cast (Formula.subst_eqPred σ x x) (.idExtra (.eqRefl _))
    | necNeq x y =>
        exact qc2vEq_cast (by
          change ((Formula.imp (.neg (.eqPred x y)) (.nec (.neg (.eqPred x y)))).subst σ) = _
          simp only [Formula.subst_imp, Formula.subst_neg, Formula.subst_nec,
            Formula.subst_eqPred]; rfl) (.idExtra (.necNeq (σ x) (σ y)))
    | eqSubst x y φ =>
        let φ' : Formula .withEq := φ
        let υ := Function.update (id : ℕ → ℕ) (σ y) (σ x)
        have hae : Formula.AlphaEquiv ((φ'.subst σ).substSingle (σ y) (σ x))
            (((φ'.substSingle x y).subst σ).substSingle (σ y) (σ x)) := by
          rw [Formula.substSingle_def, Formula.substSingle_def, Formula.substSingle_def]
          have hc1 := Formula.alphaEquiv_subst_comp φ' σ υ (υ ∘ σ) fun _ _ ↦ rfl
          have hc2 := Formula.alphaEquiv_subst_comp (φ'.subst (Function.update id x y)) σ υ
            (υ ∘ σ) fun _ _ ↦ rfl
          have hc3 := Formula.alphaEquiv_subst_comp φ' (Function.update id x y) (υ ∘ σ)
            (υ ∘ σ) fun u _ ↦ by
              by_cases hux : u = x
              · subst hux; dsimp [Function.comp, υ]; by_cases hsxy : σ u = σ y <;> simp [hsxy]
              · simp [Function.update_of_ne hux]
          exact hc1.trans (hc2.trans hc3).symm
        let E := qc2vSys .withEq
        have hmain : QC2vProves .withEq (.imp (.eqPred (σ x) (σ y))
            ((φ'.subst σ).iff ((φ'.substSingle x y).subst σ))) :=
          E.tr (qc2vEq_eq_symm (σ x) (σ y)) (E.ctxIffTrans
            (E.ctxIffTrans (.idExtra (.eqSubst (σ y) (σ x) (φ'.subst σ))) (E.wk _ hae.qc2v_iff))
            (E.ctxIffSymm (.idExtra (.eqSubst (σ y) (σ x) ((φ'.substSingle x y).subst σ)))))
        exact qc2vEq_cast (by
          change ((Formula.imp (.eqPred x y) (φ'.iff (φ'.substSingle x y))).subst σ) = _
          simp only [Formula.subst_imp, Formula.subst_eqPred, Formula.subst_iff]; rfl) hmain
  | mp _ _ ih₁ ih₂ => have h2 := ih₂ σ; rw [Formula.subst_imp] at h2; exact .mp (ih₁ σ) h2
  | cnec α ψs χ _ ih =>
      simp only [Formula.subst_imp, Formula.subst_conjList, Formula.subst_would]
      have hprem := ih σ; rw [Formula.subst_imp, Formula.subst_conjList] at hprem
      have hmap : (ψs.map (Formula.would α)).map (Formula.subst σ) =
          (ψs.map (Formula.subst σ)).map (Formula.would (α.subst σ)) := by
        rw [List.map_map, List.map_map]; exact List.map_congr_left fun _ _ ↦ by simp
      rw [hmap]; exact .cnec (α.subst σ) (ψs.map (.subst σ)) (χ.subst σ) hprem
  | @allIntro x y χ αs φ hyα hyχ hyφ _ ih =>
      simp only [Formula.subst_imp, Formula.subst_nestedWould]
      set x' := Formula.freshBoundVar σ x φ; let σ' := Function.update σ x x'
      rw [Formula.subst_all]
      let avoid := ((χ.subst σ).freeVars ∪ (Formula.all x' (φ.subst σ')).freeVars) ∪
        (Formula.conjList (αs.map (Formula.subst σ))).freeVars
      let z := extFresh 0 avoid; have hnot := extFresh_notMem 0 avoid
      have hzχ : z ∉ (χ.subst σ).freeVars := fun hm ↦
        hnot z (Finset.mem_union_left _ (Finset.mem_union_left _ hm)) rfl
      have hzφ : z ∉ (Formula.all x' (φ.subst σ')).freeVars := fun hm ↦
        hnot z (Finset.mem_union_left _ (Finset.mem_union_right _ hm)) rfl
      have hzα : ∀ β ∈ αs.map (Formula.subst σ), z ∉ β.freeVars := fun _ hβ hm ↦
        hnot z (Finset.mem_union_right _ (subset_freeVars_conjList hβ hm)) rfl
      let τ := Function.update σ y z
      have hprem := ih τ; simp only [Formula.subst_imp, Formula.subst_nestedWould] at hprem
      have hχeq : χ.subst τ = χ.subst σ := Formula.subst_congr fun u hu ↦
        Function.update_of_ne (by rintro rfl; exact hyχ hu) z σ
      have hαeq : αs.map (Formula.subst τ) = αs.map (Formula.subst σ) :=
        List.map_congr_left fun α hα ↦ Formula.subst_congr fun u hu ↦
          Function.update_of_ne (by rintro rfl; exact hyα α hα hu) z σ
      rw [hχeq, hαeq] at hprem
      have hex : QC2vProves vs (((vs.exForm y).subst τ).iff (vs.exForm z)) := by
        simpa [τ] using (vs.alphaEquiv_subst_exForm τ y).qc2v_iff
      have hrhs : QC2vProves vs
          (((φ.substSingle x y).subst τ).iff ((φ.subst σ').substSingle x' z)) := by
        rw [Formula.substSingle_def]; rw [Formula.freeVars_all] at hyφ
        have hl1 := Formula.alphaEquiv_subst_comp φ (Function.update id x y) τ
          (Function.update σ x z) fun u hu ↦ by
            by_cases hux : u = x
            · subst hux; simp [τ]
            · have huy : u ≠ y := by rintro rfl; exact hyφ (Finset.mem_erase.mpr ⟨hux, hu⟩)
              simp [τ, Function.update_of_ne hux, Function.update_of_ne huy]
        exact (hl1.trans (Formula.alphaEquiv_subst_substSingle φ σ x z).symm).qc2v_iff
      exact .allIntro hzα hzχ hzφ (S.tr hprem
        (S.nestedWouldMono (αs.map (Formula.subst σ)) (S.iffMp1 (S.iffImp hex hrhs))))


/-! ### Footnote 15 and Direct Axiomatic Equivalence $\mathsf{QST} \equiv \mathsf{QC2^v_=}$ -/

private theorem c2_kNec {s : LangSig} (φ ψ : Formula s) :
    C2Proves (.imp (.necST (.imp φ ψ)) (.imp (.necST φ) (.necST ψ))) := by
  have hm1 := c2Sys.tr (c2Sys.iffMp1 (.necST_iff_nec (.imp φ ψ))) (.mod (.imp φ ψ) (.neg ψ))
  have hm2 := c2Sys.tr (c2Sys.iffMp1 (.necST_iff_nec φ)) (.mod φ (.neg ψ))
  have hag := C2Proves.would_map2 (.neg ψ) (c2Sys.taut (.imp (.and (.imp .v0 .v1) .v0) .v1) φ ψ)
  rw [Formula.necST_def ψ]
  exact c2Sys.swap (c2Sys.tr hm2 (c2Sys.swap (c2Sys.tr hm1 (c2Sys.andImp hag))))

theorem c2_necImpWould {s : LangSig} (φ ψ : Formula s) :
    C2Proves (.imp (.necST (.imp φ ψ)) (.would φ ψ)) :=
  c2Sys.tr (c2Sys.tr (c2Sys.iffMp1 (.necST_iff_nec (.imp φ ψ))) (.mod (.imp φ ψ) φ))
    (c2Sys.mp (.idAx φ) (c2Sys.swap (c2Sys.andImp
      (C2Proves.would_map2 φ (c2Sys.taut (.imp (.and (.imp .v0 .v1) .v0) .v1) φ ψ)))))

private theorem c2_posWouldCons {s : LangSig} (φ ψ : Formula s) :
    C2Proves (.imp (.posST φ) (.imp (.would φ ψ) (.neg (.would φ (.neg ψ))))) := by
  have hag := C2Proves.would_map2 φ (c2Sys.taut (.imp (.and .v0 (.neg .v0)) .bot) ψ)
  have hp : C2Proves (.imp (.pos φ) (.imp (.would φ ψ) (.neg (.would φ (.neg ψ))))) := by
    rw [Formula.pos_def]
    exact .mp hag (c2Sys.taut (.imp (.imp (.and .v1 .v2) .v0)
      (.imp (.neg .v0) (.imp .v1 (.neg .v2)))) (.would φ .bot) (.would φ ψ) (.would φ (.neg ψ)))
  exact c2Sys.tr (c2Sys.iffMp1 (.posST_iff_pos φ)) hp

private theorem c2_wouldOr {s : LangSig} (φ ψ χ : Formula s) :
    C2Proves (.imp (.would φ (ψ.or χ)) ((Formula.would φ ψ).or (.would φ χ))) :=
  .mp (C2Proves.would_map2 φ (c2Sys.taut (.imp (.and (.or .v0 .v1) (.neg .v0)) .v1) ψ χ))
    (.mp (.cem φ ψ) (c2Sys.taut
      (.imp (.or .v1 .v2) (.imp (.imp (.and .v0 .v2) .v3) (.imp .v0 (.or .v1 .v3))))
      (.would φ (ψ.or χ)) (.would φ ψ) (.would φ (.neg ψ)) (.would φ χ)))

private theorem qc2vEq_eq_imp_nec (x y : ℕ) :
    QC2vEq (.imp (.eqPred x y) (.nec (.eqPred x y))) := by
  let S := qc2vSys .withEq
  have hst : QC2vEq (.necST (.eqPred x x)) := by
    rw [Formula.necST_def]
    exact .mp ((C2Proves.idAx (.neg (.eqPred x x))).toQC2v .withEq)
      (S.mono _ (S.wk (.neg (.eqPred x x)) (.idExtra (.eqRefl x))))
  have hrefl := S.mp hst (S.iffMp1 ((C2Proves.necST_iff_nec (.eqPred x x)).toQC2v .withEq))
  by_cases hxy : x = y
  · subst hxy; exact S.wk _ hrefl
  · have hsub := QC2vProves.idExtra (.eqSubst y x (.nec (.eqPred x y)))
    have heq : (Formula.nec (.eqPred x y)).substSingle y x = .nec (.eqPred x x) := by
      simp [Formula.substSingle_def, Function.update_of_ne hxy]
    rw [heq] at hsub
    exact S.tr (qc2vEq_eq_symm x y) (S.ctxMP (S.wk (.eqPred y x) hrefl) (S.ctxIffMp2 hsub))

private theorem qc2vEq_posEqImpNecEq (x y : ℕ) :
    QC2vEq (.imp (.posST (.eqPred x y)) (.necST (.eqPred x y))) := by
  let S := qc2vSys .withEq
  have hn : QC2vEq (.imp (.neg (.eqPred x y)) (.nec (.neg (.eqPred x y)))) :=
    QC2vProves.idExtra (.necNeq x y)
  rw [Formula.nec_def] at hn
  have hiff := S.iffWould (S.taut (.iff (.neg (.neg .v0)) .v0) (.eqPred x y)) (S.iffRefl .bot)
  have hpos_eq : QC2vEq (.imp (.pos (.eqPred x y)) (.eqPred x y)) := by
    rw [Formula.pos_def]
    exact S.tr (S.contra (S.iffMp1 hiff)) (S.mp hn (S.taut
      (.imp (.imp (.neg .v0) .v1) (.imp (.neg .v1) .v0)) _ _))
  exact S.tr (S.iffMp1 ((C2Proves.posST_iff_pos (.eqPred x y)).toQC2v .withEq))
    (S.tr hpos_eq (S.tr (qc2vEq_eq_imp_nec x y)
      (S.iffMp2 ((C2Proves.necST_iff_nec (.eqPred x y)).toQC2v .withEq))))

private theorem qc2vEq_exNecST_iff_exEq (y t : ℕ) (hyt : y ≠ t) :
    QC2vEq ((Formula.ex y (.necST (.eqPred y t))).iff (.exEqAbbrev t)) := by
  let S := qc2vSys .withEq
  have hcen : QC2vEq (.imp (.necST (.eqPred y t)) (.imp (.neg (.eqPred y t)) (.eqPred y t))) := by
    rw [Formula.necST_def]; exact QC2vProves.cen (vs := .withEq) (.neg (.eqPred y t)) (.eqPred y t)
  have hd1 := S.tr (.mp hcen (S.taut (.imp (.imp .v0 (.imp (.neg .v1) .v1)) (.imp .v0 .v1))
    (.necST (.eqPred y t)) (.eqPred y t))) (qc2vEq_eq_symm y t)
  have hd2 := S.tr (qc2vEq_eq_symm t y) (S.tr (qc2vEq_eq_imp_nec y t)
    (S.iffMp2 ((C2Proves.necST_iff_nec (.eqPred y t)).toQC2v .withEq)))
  have hbody := S.iffNeg (S.iffIntro hd1 hd2)
  have hb1 : QC2vEq (.imp ((Formula.neg (.necST (.eqPred y t))).substSingle y y)
      ((Formula.neg (.eqPred t y)).substSingle y y)) := by
    rw [Formula.substSingle_self, Formula.substSingle_self]; exact S.iffMp1 hbody
  have hb2 : QC2vEq (.imp ((Formula.neg (.eqPred t y)).substSingle y y)
      ((Formula.neg (.necST (.eqPred y t))).substSingle y y)) := by
    rw [Formula.substSingle_self, Formula.substSingle_self]; exact S.iffMp2 hbody
  have hall := S.iffIntro
    (qc2vEq_all_imp_of_fresh (by simp) (by simp) hb1)
    (qc2vEq_all_imp_of_fresh (by simp) (by simp) hb2)
  have hex1 : QC2vEq ((Formula.ex y (.necST (.eqPred y t))).iff (.ex y (.eqPred t y))) := by
    rw [Formula.ex_def, Formula.ex_def]; exact S.iffNeg hall
  have hae : Formula.AlphaEquiv (Formula.ex y (.eqPred t y)) (.exEqAbbrev t) := by
    rw [Formula.exEqAbbrev_def, Formula.ex_def, Formula.ex_def]; refine .neg (.all 0 fun w _ ↦ ?_)
    have h1 : (Formula.neg (.eqPred t y)).substSingle y w = .neg (.eqPred t w) := by
      simp [Formula.substSingle_def, Function.update_of_ne hyt.symm]
    have h2 : (Formula.neg (.eqPred t (t + 1))).substSingle (t + 1) w = .neg (.eqPred t w) := by
      simp [Formula.substSingle_def]
    rw [h1, h2]; exact .refl _
  exact S.iffTrans hex1 hae.qc2v_iff

private def pickVar (s t z u u' : ℕ) : ℕ := if u = t ∧ u' = s then z else u

private theorem pickVar_t {s t z u u' : ℕ} (hzu : u ≠ z) :
    Function.update id z t (pickVar s t z u u') = u := by
  dsimp [pickVar]; split_ifs with hk <;> simp [hk, Function.update_of_ne hzu]

private theorem pickVar_s {s t z u u' : ℕ} (hzs : s ≠ z) (hzu : u ≠ z)
    (h : u' = u ∨ (u = t ∧ u' = s)) :
    Function.update id z t (Function.update id z s (pickVar s t z u u')) = u' := by
  dsimp [pickVar]; split_ifs with hk
  · simp [Function.update_of_ne hzs, hk.2]
  · simp [Function.update_of_ne hzu, h.resolve_right hk]

private theorem qc2vEq_subst_one {s t z : ℕ} (ψ : Formula .withEq) (hzs : s ≠ z) :
    QC2vEq (.imp (.eqPred s t)
      ((ψ.subst (Function.update id z t)).iff
        ((ψ.substSingle z s).subst (Function.update id z t)))) := by
  have hax : QC2vEq ((Formula.imp (.eqPred z s) (ψ.iff (ψ.substSingle z s))).subst
      (Function.update id z t)) :=
    (QC2vProves.idExtra (.eqSubst z s ψ)).subst (Function.update id z t)
  simp only [Formula.subst_imp, Formula.subst_eqPred, Formula.subst_iff,
    Function.update_self, Function.update_of_ne hzs, id_eq] at hax
  exact (qc2vSys .withEq).tr (qc2vEq_eq_symm s t) hax

private theorem qc2vEq_allElim (x y : ℕ) (φ : Formula .withEq) :
    QC2vEq (.imp ((Formula.all x φ).and (.exEqAbbrev y)) (φ.substSingle x y)) := by
  have h : QC2vEq (.imp ((Formula.all x φ).and (VarDomSig.withEq.exForm y : Formula .withEq))
      (φ.substSingle x y)) := QC2vProves.allElim (vs := .withEq) x y φ
  rw [VarDomSig.exForm_withEq] at h; exact h

private theorem qc2vEq_allIntro {x y : ℕ} {χ : Formula .withEq} {αs : List (Formula .withEq)}
    {α : Formula .withEq} (hyα : ∀ α ∈ αs, y ∉ α.freeVars) (hyχ : y ∉ χ.freeVars)
    (hyφ : y ∉ (Formula.all x α).freeVars)
    (h : QC2vEq (.imp χ (Formula.nestedWould αs (.imp (.exEqAbbrev y) (α.substSingle x y))))) :
    QC2vEq (.imp χ (Formula.nestedWould αs (.all x α))) := by
  have h' : QC2vEq (.imp χ (Formula.nestedWould αs
      (.imp (VarDomSig.withEq.exForm y : Formula .withEq) (α.substSingle x y)))) := by
    rw [VarDomSig.exForm_withEq]; exact h
  exact QC2vProves.allIntro (vs := .withEq) hyα hyχ hyφ h'

private theorem qc2vEq_ctx_all_imp {z : ℕ} {γ A B : Formula .withEq} (hz : z ∉ γ.freeVars)
    (hab : QC2vEq (.imp γ (.imp A B))) :
    QC2vEq (.imp γ (.imp (.all z A) (.all z B))) := by
  let S := qc2vSys .withEq
  have helim := qc2vEq_allElim z z A
  rw [Formula.substSingle_self] at helim
  have h2 : QC2vEq (.imp (γ.and (.all z A))
      (Formula.nestedWould [] (.imp (.exEqAbbrev z) (B.substSingle z z)))) := by
    rw [Formula.nestedWould_nil, Formula.substSingle_self]
    exact S.mp (S.mp hab (S.mp helim (S.taut
      (.imp (.imp .v1 .v2) (.imp (.imp .v0 (.imp .v2 .v3)) (.imp (.and .v0 .v1) .v3)))
      γ ((Formula.all z A).and (.exEqAbbrev z)) A B))) (S.taut
        (.imp (.imp (.and .v0 (.and .v1 .v2)) .v3) (.imp (.and .v0 .v1) (.imp .v2 .v3)))
        γ (.all z A) (.exEqAbbrev z) B)
  have hgen := qc2vEq_allIntro (by simp) (by simp [hz]) (by simp) h2
  rw [Formula.nestedWould_nil] at hgen; exact S.andImp hgen

private theorem qc2vEq_isModalFreeReplacement {s t : ℕ} {φ φ' : Formula .withEq}
    (hrep : Formula.IsModalFreeReplacement s t φ φ') :
    QC2vEq (.imp (.eqPred s t) (φ.iff φ')) := by
  let S := qc2vSys .withEq
  induction hrep with
  | refl ψ => exact S.wk _ (S.iffRefl ψ)
  | @pred n i xs xs' hxs =>
      let avoid : Finset ℕ := insert s (insert t (Finset.univ.image xs))
      let z := extFresh 0 avoid; have hnot := extFresh_notMem 0 avoid
      have hzs : s ≠ z := hnot s (Finset.mem_insert_self s _)
      have hzx : ∀ k : Fin n, xs k ≠ z := fun k ↦ hnot (xs k) (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem xs (Finset.mem_univ k))))
      let ψ : Formula .withEq := .pred n i fun k ↦ pickVar s t z (xs k) (xs' k)
      have h1 : ψ.subst (Function.update id z t) = .pred n i xs := by
        simp only [ψ, Formula.subst_pred]; congr 1; funext k; exact pickVar_t (hzx k)
      have h2 : (ψ.substSingle z s).subst (Function.update id z t) = .pred n i xs' := by
        simp only [ψ, Formula.substSingle_def, Formula.subst_pred]
        congr 1; funext k; exact pickVar_s hzs (hzx k) (hxs k)
      rw [← h1, ← h2]; exact qc2vEq_subst_one ψ hzs
  | @eqAtom u₁ u₂ u₁' u₂' h₁ h₂ =>
      let avoid : Finset ℕ := {s, t, u₁, u₂}
      let z := extFresh 0 avoid; have hnot := extFresh_notMem 0 avoid
      have hzs : s ≠ z := hnot s (by simp [avoid])
      have hzu₁ : u₁ ≠ z := hnot u₁ (by simp [avoid])
      have hzu₂ : u₂ ≠ z := hnot u₂ (by simp [avoid])
      let ψ : Formula .withEq := .eqPred (pickVar s t z u₁ u₁') (pickVar s t z u₂ u₂')
      have hp1 : ψ.subst (Function.update id z t) = .extra (.eqAtom u₁ u₂) := by
        simp only [ψ, Formula.subst_eqPred]; rw [Formula.eqPred_def, pickVar_t hzu₁, pickVar_t hzu₂]
      have hp2 : (ψ.substSingle z s).subst (Function.update id z t) = .extra (.eqAtom u₁' u₂') := by
        simp only [ψ, Formula.substSingle_def, Formula.subst_eqPred]
        rw [Formula.eqPred_def, pickVar_s hzs hzu₁ h₁, pickVar_s hzs hzu₂ h₂]
      rw [← hp1, ← hp2]; exact qc2vEq_subst_one ψ hzs
  | neg _ ih => exact S.ctxIffNeg ih
  | imp _ _ ih₁ ih₂ => exact S.ctxIffImp ih₁ ih₂
  | @all z _ _ hzs hzt _ ih =>
      have hz : z ∉ (Formula.eqPred s t).freeVars := by simp [hzs, hzt]
      exact S.ctxIffIntro (qc2vEq_ctx_all_imp hz (S.ctxIffMp1 ih))
        (qc2vEq_ctx_all_imp hz (S.ctxIffMp2 ih))

/-- Direct axiomatic embedding $\mathsf{QST} \subseteq \mathsf{QC2^v_=}$ (`main.tex` line 726),
including admissibility of Rule 17 via simultaneous substitution (Footnote 15). -/
theorem QSTProves.toQC2vEq {φ : Formula .withEq} (h : QSTProves φ) : QC2vProves .withEq φ := by
  let S := qc2vSys .withEq
  induction h with
  | pl hp => exact .pl hp
  | kNec α β => exact (c2_kNec α β).toQC2v .withEq
  | necImpWould α β => exact (c2_necImpWould α β).toQC2v .withEq
  | posWouldCons α β => exact (c2_posWouldCons α β).toQC2v .withEq
  | wouldOr α β γ => exact (c2_wouldOr α β γ).toQC2v .withEq
  | cen α β => exact QC2vProves.cen (vs := .withEq) α β
  | cso α β γ => exact .mp (QC2vProves.cso (vs := .withEq) α β γ) (S.taut
      (.imp (.imp (.and .v0 (.and .v1 .v2)) .v3) (.imp (.and .v0 .v1) (.imp .v2 .v3)))
      (.would α β) (.would β α) (.would α γ) (.would β γ))
  | allElim x y t ψ hyt =>
      exact S.swap (S.tr (S.iffMp1 (qc2vEq_exNecST_iff_exEq y t hyt))
        (S.swap (S.andImp (qc2vEq_allElim x t ψ))))
  | allDom x y ψ hyx =>
      have hb : QC2vEq
          (.imp ((Formula.imp (.ex y (.necST (.eqPred y x))) ψ).substSingle x x)
            ((Formula.imp (.exEqAbbrev x) ψ).substSingle x x)) := by
        simp only [Formula.substSingle_self]
        exact S.swap (S.tr (S.iffMp2 (qc2vEq_exNecST_iff_exEq y x hyx)) (S.swap (S.id _)))
      have h1 := qc2vEq_all_imp_of_fresh (by simp) (by simp) hb
      have helim := qc2vEq_allElim x x (.imp (.exEqAbbrev x) ψ)
      rw [Formula.substSingle_self] at helim
      have hstep : QC2vEq
          (.imp (.all x (.imp (.exEqAbbrev x) ψ))
            (Formula.nestedWould [] (.imp (.exEqAbbrev x) (ψ.substSingle x x)))) := by
        rw [Formula.nestedWould_nil, Formula.substSingle_self]
        exact S.mp helim (S.taut
          (.imp (.imp (.and .v0 .v1) (.imp .v1 .v2)) (.imp .v0 (.imp .v1 .v2)))
          (.all x (.imp (.exEqAbbrev x) ψ)) (.exEqAbbrev x) ψ)
      have h2 := qc2vEq_allIntro (by simp) (by simp) (by simp) hstep
      rw [Formula.nestedWould_nil] at h2; exact S.tr h1 h2
  | eqRefl s => exact .idExtra (.eqRefl s)
  | eqSubst hrep => exact S.ctxIffMp1 (qc2vEq_isModalFreeReplacement hrep)
  | posEqImpNecEq x y => exact qc2vEq_posEqImpNecEq x y
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | cnec ψ _ ih => exact S.wouldIntro ψ ih
  | @genImp x ψ α hx _ ih =>
      have hstep : QC2vEq
          (.imp ψ (Formula.nestedWould [] (.imp (.exEqAbbrev x) (α.substSingle x x)))) := by
        rw [Formula.nestedWould_nil, Formula.substSingle_self]
        exact S.tr ih (S.taut (.imp .v0 (.imp .v1 .v0)) α (.exEqAbbrev x))
      have hgen := qc2vEq_allIntro (by simp) hx (by simp) hstep
      exact (Formula.nestedWould_nil (Formula.all x α)) ▸ hgen
  | @genNestedWould x αs α hx _ ih =>
      have h1 : QC2vEq
          (.imp .top (Formula.nestedWould αs (.imp (.exEqAbbrev x) (α.substSingle x x)))) := by
        rw [Formula.substSingle_self]
        exact S.wk .top (S.mp ih (S.nestedWouldMono αs
          (S.taut (.imp .v0 (.imp .v1 .v0)) α (.exEqAbbrev x))))
      have htop : x ∉ (Formula.top : Formula .withEq).freeVars := by
        rw [Formula.freeVars_top]; exact Finset.notMem_empty _
      exact .mp S.top (qc2vEq_allIntro hx htop (by simp) h1)
  | @irreflElim t x αs α hxα hxφ _ ih =>
      let σ := Function.update (id : ℕ → ℕ) x t
      have hs : QC2vEq ((Formula.nestedWould αs (.would α (.neg (.eqPred t x)))).subst σ) :=
        ih.subst σ
      simp only [Formula.subst_nestedWould, Formula.subst_would, Formula.subst_neg,
        Formula.subst_eqPred] at hs
      have hαs : αs.map (Formula.subst σ) = αs := by
        refine (List.map_congr_left fun β hβ ↦ (Formula.subst_congr fun u hu ↦ ?_).trans
          (Formula.subst_id β)).trans (List.map_id αs)
        have hux : u ≠ x := fun heq ↦ hxα β hβ (heq ▸ hu)
        exact Function.update_of_ne hux t id
      have hφ : α.subst σ = α := (Formula.subst_congr fun u hu ↦
        have hux : u ≠ x := fun heq ↦ hxφ (heq ▸ hu)
        Function.update_of_ne hux t id).trans (Formula.subst_id α)
      have htx : σ t = t := by by_cases h : t = x <;> simp [σ, h]
      have hxx : σ x = t := by simp [σ]
      rw [hαs, hφ, htx, hxx] at hs
      have href := S.swap (S.tr (QC2vProves.cen (vs := .withEq) α _) (S.taut
        (.imp (.imp .v0 (.neg .v1)) (.imp .v1 (.neg .v0))) α (.eqPred t t)))
      exact .mp hs (S.nestedWouldMono αs (.mp (.idExtra (.eqRefl t)) href))

private theorem qst0Sys : C2Sys QSTWithoutRule17Proves :=
  ⟨qst0H, C2Proves.toQSTWithoutRule17, QSTWithoutRule17Proves.cnecList⟩

private theorem qst_gen_imp_all {x : ℕ} {γ A B : Formula .withEq} (hx : x ∉ γ.freeVars)
    (h : QSTWithoutRule17Proves (.imp γ (.imp A B))) :
    QSTWithoutRule17Proves (.imp γ (.imp (.all x A) (.all x B))) := by
  have helim := QSTWithoutRule17Proves.allElim x (x + 1) x A (by omega)
  rw [Formula.substSingle_self] at helim
  have ha := qst0Sys.mp helim (qst0Sys.taut
    (.imp (.imp .v0 (.imp .v1 .v2)) (.imp (.and .v0 .v1) .v2))
    (.all x A) (.ex (x + 1) (.necST (.eqPred (x + 1) x))) A)
  have hb := qst0Sys.mp h (qst0Sys.mp ha (qst0Sys.taut
    (.imp (.imp .v1 .v2) (.imp (.imp .v0 (.imp .v2 .v3)) (.imp (.and .v0 .v1) .v3)))
    γ ((Formula.all x A).and (.ex (x + 1) (.necST (.eqPred (x + 1) x)))) A B))
  have h1 := qst0Sys.mp hb (qst0Sys.taut
    (.imp (.imp (.and .v0 (.and .v1 .v2)) .v3) (.imp (.and .v0 .v1) (.imp .v2 .v3)))
    γ (.all x A) (.ex (x + 1) (.necST (.eqPred (x + 1) x))) B)
  have hnf : x ∉ (γ.and (.all x A)).freeVars := by simp [hx]
  exact qst0Sys.andImp (qst0Sys.tr (.genImp hnf h1) (.allDom x (x + 1) B (by omega)))

private theorem qst_all_imp_step {x₁ x₂ w : ℕ} {ψ₁ ψ₂ : Formula .withEq}
    (hw₁ : w ∉ ψ₁.freeVars) (_hw₂ : w ∉ ψ₂.freeVars)
    (h12 : QSTWithoutRule17Proves (.imp (ψ₁.substSingle x₁ w) (ψ₂.substSingle x₂ w)))
    (hc2 : QSTWithoutRule17Proves (.imp ((ψ₂.substSingle x₂ w).substSingle w x₂) ψ₂)) :
    QSTWithoutRule17Proves (.imp (.all x₁ ψ₁) (.all x₂ ψ₂)) := by
  have hs1 := qst0Sys.mp h12 (qst0Sys.mp (.allElim x₁ (w + 1) w ψ₁ (by omega)) (qst0Sys.taut
    (.imp (.imp .v0 (.imp .v1 .v2)) (.imp (.imp .v2 .v3) (.imp .v0 (.imp .v1 .v3))))
    (.all x₁ ψ₁) (.ex (w + 1) (.necST (.eqPred (w + 1) w)))
    (ψ₁.substSingle x₁ w) (ψ₂.substSingle x₂ w)))
  have hnf1 : w ∉ (Formula.all x₁ ψ₁).freeVars := by
    rw [Formula.freeVars_all, Finset.mem_erase]; rintro ⟨_, hm⟩; exact hw₁ hm
  have ha1 := qst0Sys.tr (.genImp hnf1 hs1)
    (.allDom w (w + 1) (ψ₂.substSingle x₂ w) (by omega))
  have hs2 := qst0Sys.mp hc2 (qst0Sys.mp (.allElim w (x₂ + 1) x₂ (ψ₂.substSingle x₂ w) (by omega))
    (qst0Sys.taut (.imp (.imp .v0 (.imp .v1 .v2)) (.imp (.imp .v2 .v3) (.imp .v0 (.imp .v1 .v3))))
      (.all w (ψ₂.substSingle x₂ w)) (.ex (x₂ + 1) (.necST (.eqPred (x₂ + 1) x₂)))
      ((ψ₂.substSingle x₂ w).substSingle w x₂) ψ₂))
  have hnf2 : x₂ ∉ (Formula.all w (ψ₂.substSingle x₂ w)).freeVars := by
    rw [Formula.freeVars_all, Formula.substSingle_def, Formula.freeVars_subst]
    simp only [Finset.mem_erase, Finset.mem_image]; rintro ⟨hxw, u, _, heq⟩
    by_cases hux : u = x₂
    · subst hux; simp only [Function.update_self] at heq; exact hxw heq.symm
    · simp only [Function.update_of_ne hux, id_eq] at heq; exact hux heq
  exact qst0Sys.tr ha1 (qst0Sys.tr (.genImp hnf2 hs2) (.allDom x₂ (x₂ + 1) ψ₂ (by omega)))

/-- Every $\alpha$-equivalent pair of $\mathcal{L}_=$-formulas is provably equivalent in
`QSTWithoutRule17Proves`. -/
theorem Formula.AlphaEquiv.qstWithoutRule17_iff {φ₁ φ₂ : Formula .withEq}
    (h : Formula.AlphaEquiv φ₁ φ₂) : QSTWithoutRule17Proves (φ₁.iff φ₂) :=
  qst0Sys.alphaEquivIff qst_all_imp_step h

private theorem qst_eq_symm (u v : ℕ) :
    QSTWithoutRule17Proves (.imp (.eqPred u v) (.eqPred v u)) := by
  have hrep : Formula.IsModalFreeReplacement u v (.eqPred v v) (.eqPred v u) := by
    rw [Formula.eqPred_def, Formula.eqPred_def]; exact .eqAtom (Or.inl rfl) (Or.inr ⟨rfl, rfl⟩)
  exact .mp (.eqRefl v) (qst0Sys.swap (.eqSubst hrep))

private theorem qst_eq_iff_necST (u v : ℕ) :
    QSTWithoutRule17Proves ((Formula.eqPred u v).iff (.necST (.eqPred u v))) := by
  have hc1 := QSTWithoutRule17Proves.cen (.neg (.neg (.eqPred u v))) (.neg (.eqPred u v))
  have hpos : QSTWithoutRule17Proves (.imp (.eqPred u v) (.posST (.eqPred u v))) := by
    rw [Formula.posST_def, Formula.necST_def]
    exact .mp hc1 (qst0Sys.taut
      (.imp (.imp .v1 (.imp (.neg (.neg .v0)) (.neg .v0))) (.imp .v0 (.neg .v1)))
      (.eqPred u v) (.would (.neg (.neg (.eqPred u v))) (.neg (.eqPred u v))))
  have hc2 := QSTWithoutRule17Proves.cen (.neg (.eqPred u v)) (.eqPred u v)
  rw [← Formula.necST_def] at hc2
  exact qst0Sys.iffIntro (qst0Sys.tr hpos (.posEqImpNecEq u v))
    (.mp hc2 (qst0Sys.taut (.imp (.imp .v0 (.imp (.neg .v1) .v1)) (.imp .v0 .v1))
      (.necST (.eqPred u v)) (.eqPred u v)))

private theorem qst_exEq_iff_exNecST (y : ℕ) :
    QSTWithoutRule17Proves
      ((Formula.exEqAbbrev y).iff (.ex (y + 1) (.necST (.eqPred (y + 1) y)))) := by
  rw [Formula.exEqAbbrev_def, Formula.ex_def, Formula.ex_def]
  have hbody := qst0Sys.iffNeg (qst0Sys.iffTrans
    (qst0Sys.iffIntro (qst_eq_symm y (y + 1)) (qst_eq_symm (y + 1) y)) (qst_eq_iff_necST (y + 1) y))
  have hnf : y + 1 ∉ (Formula.top : Formula .withEq).freeVars := by
    rw [Formula.freeVars_top]; exact Finset.notMem_empty _
  exact qst0Sys.iffNeg (qst0Sys.iffIntro
    (.mp qst0Sys.top (qst_gen_imp_all hnf (qst0Sys.wk .top (qst0Sys.iffMp1 hbody))))
    (.mp qst0Sys.top (qst_gen_imp_all hnf (qst0Sys.wk .top (qst0Sys.iffMp2 hbody)))))

private theorem qst_necNeq (x y : ℕ) :
    QSTWithoutRule17Proves (.imp (.neg (.eqPred x y)) (.nec (.neg (.eqPred x y)))) := by
  have h1 := qst0Sys.tr (.posEqImpNecEq x y) (qst0Sys.iffMp2 (qst_eq_iff_necST x y))
  have hp := qst0Sys.iffMp2 (.posST_iff_pos (.eqPred x y)); rw [Formula.pos_def] at hp
  have h2 := qst0Sys.mp hp (qst0Sys.mp h1 (qst0Sys.taut
    (.imp (.imp .v1 .v0) (.imp (.imp (.neg .v2) .v1) (.imp (.neg .v0) .v2)))
    (.eqPred x y) (.posST (.eqPred x y)) (.would (.eqPred x y) .bot)))
  rw [Formula.nec_def]
  exact qst0Sys.tr h2 (qst0Sys.wouldImpOfIff
    (qst0Sys.taut (.iff .v0 (.neg (.neg .v0))) (.eqPred x y)) (qst0Sys.id .bot))

private theorem qst_eq_imp_would_eq (a b : ℕ) (α : Formula .withEq) :
    QSTWithoutRule17Proves (.imp (.eqPred a b) (.would α (.eqPred a b))) :=
  qst0Sys.tr (qst0Sys.iffMp1 (qst_eq_iff_necST a b))
    (qst0Sys.tr (qst0Sys.iffMp1 (.necST_iff_nec _))
      ((C2Proves.mod (.eqPred a b) α).toQSTWithoutRule17))

private theorem qst_mfr_iff {a b : ℕ} (φ ψ : Formula .withEq)
    (h1 : Formula.IsModalFreeReplacement b a φ ψ) (h2 : Formula.IsModalFreeReplacement a b ψ φ) :
    QSTWithoutRule17Proves (.imp (.eqPred a b) (φ.iff ψ)) :=
  qst0Sys.ctxIffIntro (qst0Sys.tr (qst_eq_symm a b) (.eqSubst h1)) (.eqSubst h2)

private theorem qst_ctx_would_imp {a b : ℕ} {A₁ B₁ A₂ B₂ : Formula .withEq}
    (hab1 : QSTWithoutRule17Proves (.imp (.eqPred a b) (.imp A₁ B₁)))
    (hba1 : QSTWithoutRule17Proves (.imp (.eqPred a b) (.imp B₁ A₁)))
    (hab2 : QSTWithoutRule17Proves (.imp (.eqPred a b) (.imp A₂ B₂))) :
    QSTWithoutRule17Proves (.imp (.eqPred a b) (.imp (.would A₁ A₂) (.would B₁ B₂))) := by
  have hlift : ∀ {X Y : Formula .withEq}, QSTWithoutRule17Proves (.imp (.eqPred a b) (.imp X Y)) →
      QSTWithoutRule17Proves (.imp (.eqPred a b) (.would X Y)) := fun {X Y} hxy ↦
    qst0Sys.wouldMP (qst0Sys.wk _ (.idAx X))
      (qst0Sys.tr (qst_eq_imp_would_eq a b X) (qst0Sys.mono X hxy))
  have hw3 := qst0Sys.andImp (qst0Sys.wouldMP
    (qst0Sys.taut (.imp (.and .v0 .v1) .v1) (.eqPred a b) (.would B₁ A₂))
    (qst0Sys.tr (qst0Sys.taut (.imp (.and .v0 .v1) .v0) (.eqPred a b) (.would B₁ A₂))
      (qst0Sys.tr (qst_eq_imp_would_eq a b B₁) (qst0Sys.mono B₁ hab2))))
  have hcso := qst0Sys.tr (qst0Sys.andIntro (hlift hab1) (hlift hba1)) (.cso A₁ B₁ A₂)
  exact qst0Sys.mp hw3 (qst0Sys.mp hcso (qst0Sys.taut
    (.imp (.imp .v0 (.imp .v1 .v2)) (.imp (.imp .v0 (.imp .v2 .v3)) (.imp .v0 (.imp .v1 .v3))))
    (.eqPred a b) (.would A₁ A₂) (.would B₁ A₂) (.would B₁ B₂)))

private theorem mfr_upd_fwd (x y u : ℕ) :
    Function.update id x y u = u ∨ (u = x ∧ Function.update id x y u = y) := by
  by_cases h : u = x <;> simp [h]

private theorem mfr_upd_rev (x y u : ℕ) :
    u = Function.update id x y u ∨ (Function.update id x y u = y ∧ u = x) := by
  by_cases h : u = x <;> simp [h]

private theorem qst_eqSubst_single (x y : ℕ) (φ : Formula .withEq) :
    QSTWithoutRule17Proves (.imp (.eqPred x y) (φ.iff (φ.substSingle x y))) := by
  match φ with
  | .pred n i xs =>
      rw [Formula.substSingle_def, Formula.subst_pred]
      exact qst_mfr_iff _ _ (.pred fun k ↦ mfr_upd_fwd x y (xs k))
        (.pred fun k ↦ mfr_upd_rev x y (xs k))
  | .extra (.eqAtom u₁ u₂) =>
      rw [Formula.substSingle_def, Formula.subst_extra, ExtraAtom.subst_eqAtom]
      exact qst_mfr_iff _ _ (.eqAtom (mfr_upd_fwd x y u₁) (mfr_upd_fwd x y u₂))
        (.eqAtom (mfr_upd_rev x y u₁) (mfr_upd_rev x y u₂))
  | .neg ψ =>
      rw [Formula.substSingle_def, Formula.subst_neg, ← Formula.substSingle_def]
      exact qst0Sys.ctxIffNeg (qst_eqSubst_single x y ψ)
  | .imp ψ₁ ψ₂ =>
      rw [Formula.substSingle_def, Formula.subst_imp, ← Formula.substSingle_def,
        ← Formula.substSingle_def]
      exact qst0Sys.ctxIffImp (qst_eqSubst_single x y ψ₁) (qst_eqSubst_single x y ψ₂)
  | .would ψ₁ ψ₂ =>
      rw [Formula.substSingle_def, Formula.subst_would, ← Formula.substSingle_def,
        ← Formula.substSingle_def]
      have h1 := qst_eqSubst_single x y ψ₁; have h2 := qst_eqSubst_single x y ψ₂
      exact qst0Sys.ctxIffIntro
        (qst_ctx_would_imp (qst0Sys.ctxIffMp1 h1) (qst0Sys.ctxIffMp2 h1) (qst0Sys.ctxIffMp1 h2))
        (qst_ctx_would_imp (qst0Sys.ctxIffMp2 h1) (qst0Sys.ctxIffMp1 h1) (qst0Sys.ctxIffMp2 h2))
  | .all z ψ =>
      by_cases hxz : x = z
      · subst hxz; rw [Formula.substSingle_of_notMem_freeVars (by simp)]
        exact qst0Sys.wk _ (qst0Sys.iffRefl _)
      · let avoid : Finset ℕ := {x, y, z} ∪ ψ.freeVars
        let w := extFresh 0 avoid; have hnot := extFresh_notMem 0 avoid
        have hwx : w ≠ x := (hnot x (by simp [avoid])).symm
        have hwy : w ≠ y := (hnot y (by simp [avoid])).symm
        have hwψ : w ∉ ψ.freeVars := fun h ↦ hnot w (Finset.mem_union_right _ h) rfl
        have hweq : w ∉ (Formula.eqPred x y).freeVars := by simp [hwx, hwy]
        have hae1 := (Formula.alphaEquiv_all_substSingle (x := z) (y := w) (φ := ψ)
          (by simp [hwψ])).symm
        have hih := qst_eqSubst_single x y (ψ.substSingle z w)
        have hmid := qst0Sys.ctxIffIntro
          (qst_gen_imp_all hweq (qst0Sys.ctxIffMp1 hih))
          (qst_gen_imp_all hweq (qst0Sys.ctxIffMp2 hih))
        let σ := Function.update (id : ℕ → ℕ) x y
        have hae2 : Formula.AlphaEquiv (.all w ((ψ.substSingle z w).substSingle x y))
            ((Formula.all z ψ).substSingle x y) := by
          rw [Formula.substSingle_def (φ := .all z ψ), Formula.subst_all]
          refine .all 0 fun v _ ↦ ?_
          rw [Formula.substSingle_def (φ := (ψ.substSingle z w).substSingle x y),
            Formula.substSingle_def (φ := ψ.substSingle z w), Formula.substSingle_def (φ := ψ)]
          have hc1 := Formula.alphaEquiv_subst_comp (ψ.subst (Function.update id z w)) σ
            (Function.update id w v) (Function.update id w v ∘ σ) fun _ _ ↦ rfl
          have hc2 := Formula.alphaEquiv_subst_comp ψ (Function.update id z w)
            (Function.update id w v ∘ σ) (Function.update σ z v) fun u hu ↦ by
              by_cases huz : u = z
              · subst huz; simp [σ, Function.update_of_ne hwx]
              · have huw : u ≠ w := by rintro rfl; exact hwψ hu
                have hσw : σ u ≠ w := by
                  by_cases hux : u = x
                  · subst hux; simp [σ, hwy.symm]
                  · simp [σ, Function.update_of_ne hux, huw]
                simp [Function.update_of_ne huz, Function.update_of_ne hσw]
          exact (hc1.trans hc2).trans (Formula.alphaEquiv_subst_substSingle ψ σ z v).symm
        exact qst0Sys.ctxIffTrans (qst0Sys.ctxIffTrans
          (qst0Sys.wk _ hae1.qstWithoutRule17_iff) hmid) (qst0Sys.wk _ hae2.qstWithoutRule17_iff)
termination_by φ.depth

/-- Direct axiomatic embedding $\mathsf{QC2^v_=} \subseteq$ `QSTWithoutRule17Proves` (`main.tex`
lines 600–604 and 726). -/
theorem QC2vProves.toQSTWithoutRule17 {φ : Formula .withEq} (h : QC2vProves .withEq φ) :
    QSTWithoutRule17Proves φ := by
  have himp : ∀ {vs : VarDomSig} {ψ : Formula vs.toLangSig},
      QC2vProves vs ψ → ∀ (hvs : vs = .withEq),
      QSTWithoutRule17Proves (cast (congrArg (fun x ↦ Formula x.toLangSig) hvs) ψ) := by
    intro vs ψ h'
    induction h' with
    | pl hp => intro hvs; subst hvs; exact .pl hp
    | idAx α => intro hvs; subst hvs; exact .idAx α
    | cso α β γ => intro hvs; subst hvs; exact (C2Proves.cso α β γ).toQSTWithoutRule17
    | cen α β => intro hvs; subst hvs; exact .cen α β
    | cem α β => intro hvs; subst hvs; exact .cem α β
    | allElim x y α =>
        intro hvs; subst hvs; let α' : Formula .withEq := α
        change QSTWithoutRule17Proves
          (.imp ((Formula.all x α').and (VarDomSig.withEq.exForm y : Formula .withEq))
            (α'.substSingle x y))
        rw [VarDomSig.exForm_withEq]
        exact .mp (qst0Sys.iffMp1 (qst_exEq_iff_exNecST y))
          (.mp (.allElim x (y + 1) y α' (by omega)) (qst0Sys.taut
            (.imp (.imp .v0 (.imp .v2 .v3)) (.imp (.imp .v1 .v2) (.imp (.and .v0 .v1) .v3)))
            (.all x α') (.exEqAbbrev y) (.ex (y + 1) (.necST (.eqPred (y + 1) y)))
            (α'.substSingle x y)))
    | idExtra hex =>
        intro hvs; subst hvs; cases hex with
        | eqRefl x => exact .eqRefl x
        | eqSubst x y α => exact qst_eqSubst_single x y α
        | necNeq x y => exact qst_necNeq x y
    | mp _ _ ih₁ ih₂ => intro hvs; subst hvs; exact .mp (ih₁ rfl) (ih₂ rfl)
    | cnec α ψs χ _ ih => intro hvs; subst hvs; exact .cnecList α ψs χ (ih rfl)
    | @allIntro x y χ αs α hyα hyχ hyφ _ ih =>
        intro hvs; subst hvs
        let χ' : Formula .withEq := χ; let αs' : List (Formula .withEq) := αs
        let α' : Formula .withEq := α
        have hprem : QSTWithoutRule17Proves
            (.imp χ' (Formula.nestedWould αs'
              (.imp (VarDomSig.withEq.exForm y : Formula .withEq)
                (α'.substSingle x y)))) := ih rfl
        rw [VarDomSig.exForm_withEq] at hprem
        have hyφ' : y ∉ (Formula.all x α').freeVars := hyφ
        change QSTWithoutRule17Proves (.imp χ' (Formula.nestedWould αs' (.all x α')))
        have hswap : QSTWithoutRule17Proves
            (.imp (.imp (.exEqAbbrev y) (α'.substSingle x y))
              (.imp (.ex (y + 1) (.necST (.eqPred (y + 1) y))) (α'.substSingle x y))) :=
          qst0Sys.swap (qst0Sys.tr (qst0Sys.iffMp2 (qst_exEq_iff_exNecST y)) (qst0Sys.swap
            (qst0Sys.id _)))
        have h1 := qst0Sys.tr hprem (qst0Sys.nestedWouldMono αs' hswap)
        have h2 : QSTWithoutRule17Proves (Formula.nestedWould (χ' :: αs')
            (.imp (.ex (y + 1) (.necST (.eqPred (y + 1) y))) (α'.substSingle x y))) := by
          rw [Formula.nestedWould_cons]; exact qst0Sys.mp (.idAx χ') (qst0Sys.mono χ' h1)
        have hfresh : ∀ β ∈ χ' :: αs', y ∉ β.freeVars := fun β hβ ↦
          (List.mem_cons.mp hβ).elim (fun e ↦ e ▸ hyχ) (hyα β)
        have h3 := QSTWithoutRule17Proves.genNestedWould hfresh h2
        have hdom := qst0Sys.tr (.allDom y (y + 1) (α'.substSingle x y) (by omega))
          (qst0Sys.iffMp1 (Formula.alphaEquiv_all_substSingle hyφ').qstWithoutRule17_iff)
        have h4 := qst0Sys.mp h3 (qst0Sys.nestedWouldMono (χ' :: αs') hdom)
        rw [Formula.nestedWould_cons] at h4
        exact qst0Sys.mp h4 (.cen χ' (Formula.nestedWould αs' (.all x α')))
  exact himp h rfl

/-- Direct axiomatic embedding $\mathsf{QC2^v_=} \subseteq \mathsf{QST}$ (`main.tex` line 726). -/
theorem QC2vProves.toQST {φ : Formula .withEq} (h : QC2vProves .withEq φ) : QSTProves φ :=
  h.toQSTWithoutRule17.toQST

/-- Footnote 15 (`main.tex` lines 600–604): Rule 17 is admissible in $\mathsf{QST}$ over a
language without non-rigid constants. -/
theorem qstProves_iff_qstWithoutRule17Proves {φ : Formula .withEq} :
    QSTProves φ ↔ QSTWithoutRule17Proves φ :=
  ⟨fun h ↦ h.toQC2vEq.toQSTWithoutRule17, QSTWithoutRule17Proves.toQST⟩

/-- Direct axiomatic equivalence $\mathsf{QST} \equiv \mathsf{QC2^v_=}$ (`main.tex` lines
725–727). -/
theorem qstProves_iff_qc2vEqProves {φ : Formula .withEq} :
    QSTProves φ ↔ QC2vProves .withEq φ :=
  ⟨QSTProves.toQC2vEq, QC2vProves.toQST⟩

/-- Theorem-set equality `qstLogic = qc2vEqLogic` (`main.tex` line 725). -/
theorem qstLogic_eq_qc2vEqLogic : qstLogic = qc2vEqLogic := by
  ext φ; simp [qstProves_iff_qc2vEqProves]


end Papers.arxiv_2602_04073
