module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jason Z. S. Hu, "Normalization by Evaluation with Substitutions as Operations",
arXiv:2610.21131 (v1), https://arxiv.org/abs/2610.21131v1. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2610_21131.SoundnessCumul
import Papers.arxiv_2610_21131.SubstEquiv

/-!
# Gluing PER Transfer, Subtyping Transfer, and Realizability (`sec_sound.tex:1600–2675`)

This module formalizes cross-level transfer, PER-equivalence transfer, subtyping transfer,
wrapped realizability, initial-environment validity, and the semantic typing judgment of
Sections 7.5–7.7 of Jason Z. S. Hu, *"Normalization by Evaluation with Substitutions as
Operations"* (`arXiv:2610.21131v1`), under standard Lean axioms.

## Main declarations

* `UnivGluing.transfer_level`: cross-universe transfer of term gluing predicates.
* `UnivGluing.of_univPer`, `UnivPer.exists_gluing`, `UnivGluing.el_of_per`: closure of `𝒰_i^*`
  under `𝒰_i`-equivalence, existence of gluing predicates for `𝒰_i`-elements, and closure of
  term gluing predicates under PER-equivalence.
* `UnivGluing.subty_typ_escape`, `UnivGluing.subty_tm_transfer`: syntactic subtyping escape and
  term-predicate transfer along semantic subtyping `a₁ <:_i a₂`.
* `UnivGluing.bot_implies_el`, `UnivGluing.el_implies_top`, `UnivGluing.ty_implies_top`,
  `UnivGluing.realizability`: wrapped realizability theorems of the gluing model.
* `CtxGluing.exists_initEnv`, `CtxGluing.initEnv_valid`, `CtxGluing.env_in_per`: existence,
  gluing validity, and PER membership of initial/glued environments.
* `SemTypingAt`, `SemTyping`, `SemTypingAt.cumul`, `SemTyping.semCtxGluing`,
  `SemTyping.typing_escape`, `SemTyping.ty_unpack`, `SemTyping.ty_pack`, `SemTyping.ty_cumul`:
  semantic typing in the Kripke gluing model and packaging/escape APIs.

## Source correspondence

* Section 7.5 (part 2, `sec_sound.tex:1600–2227`):
  `\label{lem:gluing-univ-equiv}` (`UnivGluing.of_univPer`),
  `\label{lem:per-implies-gluing}` (`UnivPer.exists_gluing`),
  `\label{lem:el-per-equiv}` (`UnivGluing.el_of_per`),
  `\label{lem:gluing-subty-typ}` (`UnivGluing.subty_typ_escape`),
  `\label{lem:gluing-subty}` (`UnivGluing.subty_tm_transfer`).
* Section 7.6 (`\label{sec:sound:realizability}`, `sec_sound.tex:2230–2656`):
  `\label{thm:gluing-realizability}` (`UnivGluing.realizability`),
  `\label{thm:bot-implies-el}` (`UnivGluing.bot_implies_el`),
  `\label{thm:el-implies-nf}` (`UnivGluing.el_implies_top`),
  `\label{thm:gluing-types-readback}` (`UnivGluing.ty_implies_top`),
  `\label{lem:init-env-valid}` (`CtxGluing.exists_initEnv`, `CtxGluing.initEnv_valid`).
* Section 7.7 (opening, `sec_sound.tex:2659–2675`):
  semantic typing (`SemTypingAt`, `SemTyping`) and structural helpers (`semTyping_iff`,
  `SemTypingAt.cumul`, `SemTyping.semCtxGluing`, `SemTyping.typing_escape`,
  `SemTyping.ty_unpack`, `SemTyping.ty_pack`, `SemTyping.ty_cumul`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_21131

/-! ## Section 7.5 (Part 2): Cross-Level Transfer, PER Compatibility, and Subtyping Transfer
(`\label{sec:sound:gluing-props}`, `sec_sound.tex:1600–2227`) -/

/-- Cross-universe transfer of term gluing: if `a ∈ 𝒰_i^* ↘ P ↘ El` and `a ∈ 𝒰_j^* ↘ P' ↘ El'`
at arbitrary levels `i, j`, then `P Γ S` and `El' Γ t S b` imply `El Γ t S b`. -/
theorem UnivGluing.transfer_level {i j : ℕ} {a b : D} {P P' : TyPred} {El El' : TmPred}
    {Γ : Ctx} {t S : Exp}
    (hi : UnivGluing i a P El) (hj : UnivGluing j a P' El')
    (hP : P Γ S) (hEl' : El' Γ t S b) :
    El Γ t S b := by
  rcases hi.exists_cumul (Nat.le_max_left i j) with ⟨P_m, El_m, hm⟩
  have hEl_m : El_m Γ t S b := (hj.cumul (Nat.le_max_right i j) hm).2.1 hEl'
  exact (hi.cumul (Nat.le_max_left i j) hm).2.2 hP hEl_m

/-- Closure of `𝒰_i^*` under `𝒰_i`-equivalence: if `a ≈ a' ∈ 𝒰_i ↘ R` and `a ∈ 𝒰_i^* ↘ P ↘ El`,
then `a' ∈ 𝒰_i^* ↘ P ↘ El`. -/
theorem UnivGluing.of_univPer {i : ℕ} {a a' : D} {R : D → D → Prop} {P : TyPred} {El : TmPred}
    (hU : UnivPer i a a' R) (hG : UnivGluing i a P El) :
    UnivGluing i a' P El := by
  rw [univPer_iff] at hU
  induction hU generalizing P El with
  | uNe _ A' hb _ =>
    rcases univGluing_up_iff.mp hG with ⟨_, hP, hEl⟩
    exact UnivGluing.gNe A' (isPer_perNe.self_right hb)
      (hP.trans (NeuTypePred.equiv_of_perNe hb))
      (hEl.trans (NeuTermPred.equiv_of_perNe hb))
  | uUniv _ _ => exact hG
  | uNat _ => exact hG
  | @uPi A A' T T' ρ ρ' R_I B _ R_O R_pi hA hPerI hBT hBT' hCodU hR ihA ihCod =>
    rcases hG.pi_inv with ⟨R_I0, R0, P_I, El_I, P_O, El_O, hGA, hRI0, hGCod, hR0, hP, hEl⟩
    have hA_per : UnivPer i A A' R_I := univPer_iff.mpr hA
    have hPi_per : UnivPer i (.pi A T ρ) (.pi A' T' ρ') R_pi :=
      UnivPer.uPi hA_per hPerI hBT hBT' (fun h => univPer_iff.mpr (hCodU h)) hR
    have hEqRI : RelEquiv R_I R_I0 := UnivPer.functional hA_per hRI0
    have hEqR : RelEquiv R_pi R0 := UnivPer.functional hPi_per hR0
    have hRI0' : UnivPer i A' A' R_I0 := hA_per.self_right.relEquiv_right hEqRI
    have hR0' : UnivPer i (.pi A' T' ρ') (.pi A' T' ρ') R0 :=
      hPi_per.self_right.relEquiv_right hEqR
    have hGCod' : ∀ {b : D} (hb0 : R_I0 b b) {c' : D},
        Eval T' (envExt ρ' b) c' → UnivGluing i c' (P_O hb0) (El_O hb0) := by
      intro b hb0 c' hc'
      have hb : R_I b b := (hEqRI.iff b b).mpr hb0
      cases (hBT' hb).det hc'
      exact ihCod hb (hGCod hb0 (hBT hb))
    exact UnivGluing.gPi (ihA hGA) hRI0' hGCod' hR0' hP hEl

private theorem exists_gluing_of_univPer {i : ℕ} {a a' : D} {R : D → D → Prop}
    (h : UnivPer i a a' R) :
    ∃ (P : TyPred) (El : TmPred), UnivGluing i a P El := by
  rw [univPer_iff] at h
  induction h with
  | uNe A _ hb _ =>
    exact ⟨NeuTypePred i _, NeuTermPred i _,
      UnivGluing.gNe A (isPer_perNe.self_left hb) (TyPredEquiv.refl _) (TmPredEquiv.refl _)⟩
  | uUniv hj _ =>
    exact ⟨UnivTypePred i _, UnivTermPred i _,
      UnivGluing.gUniv hj (TyPredEquiv.refl _) (TmPredEquiv.refl _)⟩
  | uNat _ =>
    exact ⟨NatTypePred i, NatTermPred i,
      UnivGluing.gNat (TyPredEquiv.refl _) (TmPredEquiv.refl _)⟩
  | @uPi A _ T _ ρ _ R_I B _ _ R_pi hA hPerI hBT hBT' hCod hR ihA ihCod =>
    rcases ihA with ⟨P_I, El_I, hGA⟩
    have hA_per : UnivPer i A _ R_I := univPer_iff.mpr hA
    have hPi_per : UnivPer i (.pi A T ρ) _ R_pi :=
      UnivPer.uPi hA_per hPerI hBT hBT' (fun h => univPer_iff.mpr (hCod h)) hR
    let P_O : ∀ {b : D}, R_I b b → TyPred := fun {_} hb => Classical.choose (ihCod hb)
    let El_O : ∀ {b : D}, R_I b b → TmPred :=
      fun {_} hb => Classical.choose (Classical.choose_spec (ihCod hb))
    have hGCod : ∀ {b : D} (hb : R_I b b) {c : D},
        Eval T (envExt ρ b) c → UnivGluing i c (P_O hb) (El_O hb) := by
      intro b hb c hc
      cases hc.det (hBT hb)
      exact Classical.choose_spec (Classical.choose_spec (ihCod hb))
    exact ⟨PiTypePred i R_I P_I El_I P_O, PiTermPred i R_pi R_I P_I El_I P_O El_O,
      UnivGluing.gPi hGA hA_per.self_left hGCod hPi_per.self_left
        (TyPredEquiv.refl _) (TmPredEquiv.refl _)⟩

/-- PER membership yields gluing-model membership: if `a ≈ a ∈ 𝒰_i ↘ R`, then there exist `P, El`
such that `a ∈ 𝒰_i^* ↘ P ↘ El`. -/
theorem UnivPer.exists_gluing {i : ℕ} {a : D} {R : D → D → Prop}
    (h : UnivPer i a a R) :
    ∃ (P : TyPred) (El : TmPred), UnivGluing i a P El :=
  exists_gluing_of_univPer h

private theorem pi_app_rel_of_univPer {i : ℕ} {a : D} {T : Exp} {ρ : Env}
    {R R_I : D → D → Prop} {f f' b : D}
    (hPi : UnivPer i (.pi a T ρ) (.pi a T ρ) R) (hRI : UnivPer i a a R_I)
    (hff' : R f f') (hb : R_I b b) :
    ∃ (B c c' : D) (R_B : D → D → Prop),
      Eval T (envExt ρ b) B ∧ UnivPer i B B R_B ∧
      EvalApp f b c ∧ EvalApp f' b c' ∧ R_B c c' := by
  cases univPer_iff.mp hPi with
  | @uPi _ _ _ _ _ _ R_I0 B₁ B₂ R_O0 _ hA0 _ hBT1 hBT2 hCod0 hREq =>
    have hb0 : R_I0 b b :=
      ((UnivPer.functional hRI (univPer_iff.mpr hA0)).iff b b).mp hb
    rcases piPer_iff.mp ((hREq.iff f f').mp hff') hb0 with ⟨c, c', hc, hc', hcc'⟩
    have hB12 : B₂ hb0 = B₁ hb0 := (hBT2 hb0).det (hBT1 hb0)
    have hUCod0 : UnivPer i (B₁ hb0) (B₂ hb0) (R_O0 hb0) := univPer_iff.mpr (hCod0 hb0)
    have hUB : UnivPer i (B₁ hb0) (B₁ hb0) (R_O0 hb0) := hB12 ▸ hUCod0
    exact ⟨B₁ hb0, c, c', R_O0 hb0, hBT1 hb0, hUB, hc, hc', hcc'⟩

/-- Closure of term gluing predicates under PER-equivalence: if `a ∈ 𝒰_i^* ↘ P ↘ El`,
`a ≈ a ∈ 𝒰_i ↘ R`, `El Γ t S b`, and `R b b'`, then `El Γ t S b'`. -/
theorem UnivGluing.el_of_per {i : ℕ} {a b b' : D} {P : TyPred} {El : TmPred}
    {R : D → D → Prop} {Γ : Ctx} {t S : Exp}
    (hG : UnivGluing i a P El) (hU : UnivPer i a a R)
    (hEl : El Γ t S b) (hbb' : R b b') :
    El Γ t S b' := by
  induction hG using UnivGluing.ind generalizing R b b' Γ t S with
  | gNe A e he _ hElEq =>
    have hUNe : UnivPer i (.up A e) (.up A e) PerNeu :=
      UnivPer.uNe A A he (RelEquiv.refl PerNeu)
    have hNeu : PerNeu b b' := ((UnivPer.functional hU hUNe).iff b b').mp hbb'
    rcases neuTermPred_iff.mp (hElEq.mp hEl) with ⟨hS, _, w, rfl, hNe⟩
    cases hNeu with
    | mk _ A₀' hww' =>
      exact hElEq.mpr (neuTermPred_iff.mpr ⟨hS, A₀', _, rfl, hNe.of_perNe hww'⟩)
  | gNat _ hElEq =>
    have hUNat : UnivPer i .n .n PerNat := UnivPer.uNat (RelEquiv.refl PerNat)
    have hNat : PerNat b b' := ((UnivPer.functional hU hUNat).iff b b').mp hbb'
    rcases natTermPred_iff.mp (hElEq.mp hEl) with ⟨hS, hVal⟩
    exact hElEq.mpr (natTermPred_iff.mpr ⟨hS, hVal.of_perNat hNat⟩)
  | @gUniv j _ _ hj _ hElEq =>
    have hUUniv : UnivPer i (.u j) (.u j) (UnivElem j) :=
      UnivPer.uUniv hj (RelEquiv.refl (UnivElem j))
    rcases univElem_iff.mp (((UnivPer.functional hU hUUniv).iff b b').mp hbb') with ⟨_, hU_bb'⟩
    rcases univTermPred_iff.mp (hElEq.mp hEl) with ⟨htTy, hS, P_b, El_b, hGb, hPb⟩
    exact hElEq.mpr
      (univTermPred_iff.mpr ⟨htTy, hS, P_b, El_b, UnivGluing.of_univPer hU_bb' hGb, hPb⟩)
  | @gPi _ _ _ _ R₀ _ _ _ _ _ _ _ hRI _ hR₀ _ hElEq _ ihCod =>
    have hEqR : RelEquiv R R₀ := UnivPer.functional hU hR₀
    have hff' : R₀ b b' := (hEqR.iff b b').mp hbb'
    have hf' : R₀ b' b' := hR₀.isPer.self_right hff'
    rcases piTermPred_iff.mp (hElEq.mp hEl) with ⟨htTy, _, S₁, S₂, hEq, hDom, hCodP, hApp⟩
    refine hElEq.mpr (piTermPred_iff.mpr ⟨htTy, hf', S₁, S₂, hEq, hDom, hCodP,
      fun {_ _} hφ {_ x} hx hs => ?_⟩)
    rcases hApp hφ hx hs with ⟨c, hbc, hElc⟩
    rcases pi_app_rel_of_univPer hR₀ hRI hff' hx with
      ⟨B, c₁, c', R_B, hTB, hUB, hbc₁, hb'c', hcc'⟩
    cases hbc.det hbc₁
    exact ⟨c', hb'c', ihCod hx hTB hUB hElc hcc'⟩

/-- Subtyping type-escape: if `a₁ ∈ 𝒰_i^* ↘ P₁ ↘ El₁`, `a₂ ∈ 𝒰_i^* ↘ P₂ ↘ El₂`, `a₁ <:_i a₂`,
`P₁ Γ S₁`, and `P₂ Γ S₂`, then `Γ ⊢ S₁ ≲ S₂`. -/
theorem UnivGluing.subty_typ_escape {i : ℕ} {a₁ a₂ : D}
    {P₁ P₂ : TyPred} {El₁ El₂ : TmPred} {Γ : Ctx} {S₁ S₂ : Exp}
    (hG₁ : UnivGluing i a₁ P₁ El₁) (hG₂ : UnivGluing i a₂ P₂ El₂)
    (hSub : SemSubty i a₁ a₂) (hP₁ : P₁ Γ S₁) (hP₂ : P₂ Γ S₂) :
    Subtyping Γ S₁ S₂ := by
  induction hSub generalizing P₁ P₂ El₁ El₂ Γ S₁ S₂ with
  | subNe A A' hb =>
    have hG₁' : UnivGluing i (.up A' _) P₁ El₁ :=
      UnivGluing.of_univPer (UnivPer.uNe A A' hb (RelEquiv.refl PerNeu)) hG₁
    have hP₂_S₁ : P₂ Γ S₁ := (hG₁'.functional hG₂).1.mp hP₁
    exact Subtyping.subEq (hG₂.typ_escape hP₂) (hG₂.type_unique_eq hP₂_S₁ hP₂)
  | subUniv hjk _ =>
    rcases univGluing_univ_iff.mp hG₁ with ⟨_, hP₁Eq, _⟩
    rcases univGluing_univ_iff.mp hG₂ with ⟨_, hP₂Eq, _⟩
    have hEq₁ : TermEq Γ S₁ (.ty _) (.ty i) := univTypePred_iff.mp (hP₁Eq.mp hP₁)
    have hEq₂ : TermEq Γ S₂ (.ty _) (.ty i) := univTypePred_iff.mp (hP₂Eq.mp hP₂)
    have hS₂Ty : Typing Γ S₂ (.ty i) := hG₂.typ_escape hP₂
    exact Subtyping.subTrans (Subtyping.subEq hEq₁.presup.2.2.1 hEq₁)
      (Subtyping.subTrans (Subtyping.subUniv hS₂Ty.ctxWf hjk)
        (Subtyping.subEq hS₂Ty hEq₂.tmSym))
  | subNat =>
    have hP₂_S₁ : P₂ Γ S₁ := (hG₁.functional hG₂).1.mp hP₁
    exact Subtyping.subEq (hG₂.typ_escape hP₂) (hG₂.type_unique_eq hP₂_S₁ hP₂)
  | @subPi A A' T T' ρ ρ' R_I B B' hDomU hBT hBT' _ _ _ ihCod =>
    rcases hG₁.pi_inv with ⟨R_I1, _, P_I1, El_I1, P_O1, El_O1, hGA₁, hRI1, hGCod1, _, hP1Eq, _⟩
    rcases hG₂.pi_inv with ⟨R_I2, _, P_I2, El_I2, P_O2, El_O2, hGA₂, hRI2, hGCod2, _, hP2Eq, _⟩
    have hS₂Ty : Typing Γ S₂ (.ty i) := hG₂.typ_escape hP₂
    have hΓ : CtxWf Γ := hS₂Ty.ctxWf
    have hEqPI : TyPredEquiv P_I1 P_I2 := ((UnivGluing.of_univPer hDomU hGA₁).functional hGA₂).1
    have hEqRI1 : RelEquiv R_I R_I1 := UnivPer.functional hDomU hRI1
    have hEqRI2 : RelEquiv R_I R_I2 := UnivPer.functional hDomU.symm hRI2
    rcases piTypePred_iff.mp (hP1Eq.mp hP₁) with ⟨S₁₁, S₁₂, hEqPi₁, hDom₁, hCodP₁⟩
    rcases piTypePred_iff.mp (hP2Eq.mp hP₂) with ⟨S₂₁, S₂₂, hEqPi₂, hDom₂, hCodP₂⟩
    have hP_S₁₁ : P_I1 Γ S₁₁ := by simpa only [Exp.wk_id] using hDom₁ (KripkeWk.id hΓ)
    have hP_S₂₁_2 : P_I2 Γ S₂₁ := by simpa only [Exp.wk_id] using hDom₂ (KripkeWk.id hΓ)
    have hEqDom : TermEq Γ S₁₁ S₂₁ (.ty i) :=
      hGA₁.type_unique_eq hP_S₁₁ (hEqPI.mpr hP_S₂₁_2)
    have hS₁₁Ty : Typing Γ S₁₁ (.ty i) := hGA₁.typ_escape hP_S₁₁
    have hS₂₁Ty : Typing Γ S₂₁ (.ty i) := hGA₂.typ_escape hP_S₂₁_2
    have hShift₁ : KripkeWk (S₁₁ :: Γ) wkShift Γ := KripkeWk.single_shift hΓ hS₁₁Ty
    have hShift₂ : KripkeWk (S₂₁ :: Γ) wkShift Γ := KripkeWk.single_shift hΓ hS₂₁Ty
    have hx₁₂ : R_I (.up A (.var Γ.length)) (.up A' (.var Γ.length)) :=
      hDomU.ne_in_rel (PerNe.var Γ.length)
    have hb1 : R_I1 (.up A (.var Γ.length)) (.up A (.var Γ.length)) :=
      (hEqRI1.iff _ _).mp (hDomU.isPer.self_left hx₁₂)
    have hb2 : R_I2 (.up A' (.var Γ.length)) (.up A' (.var Γ.length)) :=
      (hEqRI2.iff _ _).mp (hDomU.isPer.self_right hx₁₂)
    have hGC₁ : UnivGluing i (B hx₁₂) (P_O1 hb1) (El_O1 hb1) := hGCod1 hb1 (hBT hx₁₂)
    have hGC₂ : UnivGluing i (B' hx₁₂) (P_O2 hb2) (El_O2 hb2) := hGCod2 hb2 (hBT' hx₁₂)
    have hEl₁_var : El_I1 (S₁₁ :: Γ) (.var 0) (S₁₁.wk wkShift) (.up A (.var Γ.length)) :=
      hGA₁.ne_enters_el (hDom₁ hShift₁) (NePred.var_zero hS₁₁Ty)
    have hPO1_S₁₂ : P_O1 hb1 (S₁₁ :: Γ) S₁₂ := by
      simpa only [substExt_shift_var_zero, Exp.subst_id] using hCodP₁ hShift₁ hb1 hEl₁_var
    have hEl₂_var_own : El_I2 (S₂₁ :: Γ) (.var 0) (S₂₁.wk wkShift) (.up A' (.var Γ.length)) :=
      hGA₂.ne_enters_el (hDom₂ hShift₂) (NePred.var_zero hS₂₁Ty)
    have hPO2_S₂₂_own : P_O2 hb2 (S₂₁ :: Γ) S₂₂ := by
      simpa only [substExt_shift_var_zero, Exp.subst_id] using hCodP₂ hShift₂ hb2 hEl₂_var_own
    have hNe₂_in_1 : NePred (S₁₁ :: Γ) (.var 0) (S₂₁.wk wkShift) (.var Γ.length) :=
      (NePred.var_zero hS₁₁Ty).respects_ty_eq (hEqDom.wk hShift₁.wkTyping)
    have hEl₂_var_in_1 : El_I2 (S₁₁ :: Γ) (.var 0) (S₂₁.wk wkShift) (.up A' (.var Γ.length)) :=
      hGA₂.ne_enters_el (hDom₂ hShift₁) hNe₂_in_1
    have hPO2_S₂₂_in_1 : P_O2 hb2 (S₁₁ :: Γ) S₂₂ := by
      simpa only [substExt_shift_var_zero, Exp.subst_id] using hCodP₂ hShift₁ hb2 hEl₂_var_in_1
    have hPiSub : Subtyping Γ (.pi S₁₁ S₁₂) (.pi S₂₁ S₂₂) :=
      Subtyping.subPi hS₁₁Ty hS₂₁Ty hEqDom
        (hGC₁.typ_escape hPO1_S₁₂) (hGC₂.typ_escape hPO2_S₂₂_own)
        (ihCod hx₁₂ hGC₁ hGC₂ hPO1_S₁₂ hPO2_S₂₂_in_1)
    exact Subtyping.subTrans (Subtyping.subEq hEqPi₁.presup.2.2.1 hEqPi₁)
      (Subtyping.subTrans hPiSub (Subtyping.subEq hS₂Ty hEqPi₂.tmSym))

/-- Subtyping term-transfer: if `a₁ ∈ 𝒰_i^* ↘ P₁ ↘ El₁`, `a₂ ∈ 𝒰_i^* ↘ P₂ ↘ El₂`, `a₁ <:_i a₂`,
`P₂ Γ S₂`, and `El₁ Γ t S₁ b`, then `El₂ Γ t S₂ b`. -/
theorem UnivGluing.subty_tm_transfer {i : ℕ} {a₁ a₂ b : D}
    {P₁ P₂ : TyPred} {El₁ El₂ : TmPred} {Γ : Ctx} {t S₁ S₂ : Exp}
    (hG₁ : UnivGluing i a₁ P₁ El₁) (hG₂ : UnivGluing i a₂ P₂ El₂)
    (hSub : SemSubty i a₁ a₂) (hP₂ : P₂ Γ S₂) (hEl₁ : El₁ Γ t S₁ b) :
    El₂ Γ t S₂ b := by
  induction hSub generalizing P₁ P₂ El₁ El₂ Γ t S₁ S₂ b with
  | subNe _ _ _ =>
    rcases hG₁.trm_escape hEl₁ with ⟨htS₁, hP₁⟩
    have hS₂Ty : Typing Γ S₂ (.ty i) := hG₂.typ_escape hP₂
    have hS₁S₂ : Subtyping Γ S₁ S₂ := hG₁.subty_typ_escape hG₂ (SemSubty.subNe _ _ ‹_›) hP₁ hP₂
    have htS₂ : Typing Γ t S₂ := Typing.subsump hS₂Ty htS₁ hS₁S₂
    rcases univGluing_up_iff.mp hG₁ with ⟨_, _, hEl₁Eq⟩
    rcases univGluing_up_iff.mp hG₂ with ⟨_, hP₂Eq, hEl₂Eq⟩
    rcases neuTermPred_iff.mp (hEl₁Eq.mp hEl₁) with ⟨_, A₀, w, rfl, hNe⟩
    rcases nePred_iff.mp hNe with ⟨_, hwPer, hK⟩
    refine hEl₂Eq.mpr (neuTermPred_iff.mpr ⟨hP₂Eq.mp hP₂, A₀, w, rfl,
      nePred_iff.mpr ⟨htS₂, hwPer, fun {_ _} hφ => ?_⟩⟩)
    rcases hK hφ with ⟨u, hu, htu⟩
    exact ⟨u, hu, TermEq.tmSubsump (hS₂Ty.wk hφ.wkTyping) htu (hS₁S₂.wk hφ.wkTyping)⟩
  | subUniv hjk hki =>
    rcases hG₁.trm_escape hEl₁ with ⟨htS₁, hP₁⟩
    have hS₂Ty : Typing Γ S₂ (.ty i) := hG₂.typ_escape hP₂
    have hS₁S₂ : Subtyping Γ S₁ S₂ := hG₁.subty_typ_escape hG₂ (SemSubty.subUniv hjk hki) hP₁ hP₂
    have htS₂ : Typing Γ t S₂ := Typing.subsump hS₂Ty htS₁ hS₁S₂
    rcases univGluing_univ_iff.mp hG₁ with ⟨_, _, hEl₁Eq⟩
    rcases univGluing_univ_iff.mp hG₂ with ⟨_, hP₂Eq, hEl₂Eq⟩
    rcases univTermPred_iff.mp (hEl₁Eq.mp hEl₁) with ⟨_, _, _, _, hGb, hPb⟩
    rcases hGb.exists_cumul hjk with ⟨P_b', El_b', hGb'⟩
    exact hEl₂Eq.mpr (univTermPred_iff.mpr
      ⟨htS₂, univTypePred_iff.mp (hP₂Eq.mp hP₂), P_b', El_b', hGb', (hGb.cumul hjk hGb').1 hPb⟩)
  | subNat =>
    rcases hG₁.trm_escape hEl₁ with ⟨_, hP₁⟩
    rcases hG₁.functional hG₂ with ⟨hEqP, hEqEl⟩
    exact hG₂.respects_tm_ty_eq (hEqEl.mp hEl₁)
      (hG₂.type_unique_eq (hEqP.mp hP₁) hP₂)
  | @subPi A A' T T' ρ ρ' R_I B B' hDomU hBT hBT' hCodSub hPi1 hPi2 ihCod =>
    rcases hG₁.trm_escape hEl₁ with ⟨htS₁, hP₁⟩
    have hSubPi : SemSubty i (.pi A T ρ) (.pi A' T' ρ') :=
      SemSubty.subPi hDomU hBT hBT' hCodSub hPi1 hPi2
    have hS₂Ty : Typing Γ S₂ (.ty i) := hG₂.typ_escape hP₂
    have htS₂ : Typing Γ t S₂ :=
      Typing.subsump hS₂Ty htS₁ (hG₁.subty_typ_escape hG₂ hSubPi hP₁ hP₂)
    rcases hG₁.pi_inv with
      ⟨R_I1, R1, P_I1, El_I1, P_O1, El_O1, hGA₁, hRI1, hGCod1, hR1, _, hEl1Eq⟩
    rcases hG₂.pi_inv with
      ⟨R_I2, R2, P_I2, El_I2, P_O2, El_O2, hGA₂, hRI2, hGCod2, hR2, hP2Eq, hEl2Eq⟩
    rcases piTermPred_iff.mp (hEl1Eq.mp hEl₁) with ⟨_, hbR1, S₁₁, S₁₂, _, hDom₁, _, hApp₁⟩
    rcases piTypePred_iff.mp (hP2Eq.mp hP₂) with ⟨S₂₁, S₂₂, hEqPi₂, hDom₂, hCodP₂⟩
    rcases (UnivGluing.of_univPer hDomU hGA₁).functional hGA₂ with ⟨hEqPI, hEqElI⟩
    have hEqRI1 : RelEquiv R_I R_I1 := UnivPer.functional hDomU hRI1
    have hEqRI2 : RelEquiv R_I R_I2 := UnivPer.functional hDomU.symm hRI2
    refine hEl2Eq.mpr (piTermPred_iff.mpr
      ⟨htS₂, hSubPi.respects hR1 hR2 hbR1, S₂₁, S₂₂, hEqPi₂, hDom₂, hCodP₂,
        fun {Δ φ} hφ {s x} hx2 hs2 => ?_⟩)
    have hx : R_I x x := (hEqRI2.iff x x).mpr hx2
    have hx1 : R_I1 x x := (hEqRI1.iff x x).mp hx
    have hEqDomφ : TermEq Δ (S₂₁.wk φ) (S₁₁.wk φ) (.ty i) :=
      (hGA₁.type_unique_eq (hDom₁ hφ) (hEqPI.mpr (hDom₂ hφ))).tmSym
    have hs1 : El_I1 Δ s (S₁₁.wk φ) x :=
      hGA₁.respects_tm_ty_eq (hEqElI.mpr hs2) hEqDomφ
    rcases hApp₁ hφ hx1 hs1 with ⟨c, hbc, hElc1⟩
    exact ⟨c, hbc,
      ihCod hx (hGCod1 hx1 (hBT hx)) (hGCod2 hx2 (hBT' hx)) (hCodP₂ hφ hx2 hs2) hElc1⟩

/-! ## Section 7.6: Realizability and Initial Environment Validity
(`\label{sec:sound:realizability}`, `sec_sound.tex:2230–2656`) -/

/-- Wrapped neutral realizability (`⊥_i^a` enters `El`): if `a ∈ 𝒰_i^* ↘ P ↘ El` and
`GluBotTm i a Γ t S w`, then `El Γ t S (↑^a(w))`. -/
theorem UnivGluing.bot_implies_el {i : ℕ} {a : D} {P : TyPred} {El : TmPred}
    {Γ : Ctx} {t S : Exp} {w : Dn}
    (h : UnivGluing i a P El) (hBot : GluBotTm i a Γ t S w) :
    El Γ t S (.up a w) := by
  rcases gluBotTm_iff.mp hBot with ⟨P₀, El₀, h₀, _, hP₀S, hNe⟩
  exact h.ne_enters_el ((h₀.functional h).1.mp hP₀S) hNe

/-- Wrapped normal-form realizability (`El` enters `⊤_i^a`): if `a ∈ 𝒰_i^* ↘ P ↘ El`,
`a ≈ a ∈ 𝒰_i ↘ R`, `El Γ t S b`, and `R b b`, then `GluTopTm i a Γ t S b`. -/
theorem UnivGluing.el_implies_top {i : ℕ} {a b : D} {P : TyPred} {El : TmPred}
    {R : D → D → Prop} {Γ : Ctx} {t S : Exp}
    (h : UnivGluing i a P El) (_ : UnivPer i a a R)
    (ht : El Γ t S b) (_ : R b b) :
    GluTopTm i a Γ t S b := by
  rcases h.trm_escape ht with ⟨htTy, hPS⟩
  exact gluTopTm_iff.mpr ⟨P, El, h, htTy, hPS, h.el_enters_nf ht⟩

/-- Wrapped type readback (`P` enters `⊤_i^a`): if `a ∈ 𝒰_i^* ↘ P ↘ El` and `P Γ S`, then
`GluTopTy i a Γ S`. -/
theorem UnivGluing.ty_implies_top {i : ℕ} {a : D} {P : TyPred} {El : TmPred}
    {Γ : Ctx} {S : Exp}
    (h : UnivGluing i a P El) (hPS : P Γ S) :
    GluTopTy i a Γ S :=
  gluTopTy_iff.mpr ⟨h.typ_escape hPS, h.implies_per, h.ty_readback hPS⟩

/-- Combined realizability theorem of the gluing model: for `a ∈ 𝒰_i^* ↘ P ↘ El`,
(1) `⊥_i^a` enters `El`, (2) `El` enters `⊤_i^a` (under `a ≈ a ∈ 𝒰_i ↘ R` and `b ≈ b ∈ R`),
and (3) `P` enters `⊤_i^a`. -/
theorem UnivGluing.realizability {i : ℕ} {a : D} {P : TyPred} {El : TmPred}
    (h : UnivGluing i a P El) :
    (∀ {Γ : Ctx} {t S : Exp} {w : Dn},
      GluBotTm i a Γ t S w → El Γ t S (.up a w)) ∧
    (∀ {Γ : Ctx} {t S : Exp} {b : D} {R : D → D → Prop},
      UnivPer i a a R → El Γ t S b → R b b → GluTopTm i a Γ t S b) ∧
    (∀ {Γ : Ctx} {S : Exp},
      P Γ S → GluTopTy i a Γ S) :=
  ⟨fun hBot => h.bot_implies_el hBot,
   fun hU ht hbb => h.el_implies_top hU ht hbb,
   fun hPS => h.ty_implies_top hPS⟩

/-- Existence and gluing validity of the initial environment: if `Γ ↘ Sb`, then there exists an
initial environment `ρ` with `↑^Γ ↘ ρ` and `Sb Γ substId ρ`. -/
theorem CtxGluing.exists_initEnv {Γ : Ctx} {Sb : SbPred}
    (hΓ : CtxGluing Γ Sb) :
    ∃ ρ : Env, InitEnv Γ ρ ∧ Sb Γ substId ρ := by
  induction hΓ with
  | emp hEq =>
    exact ⟨fun _ => .ze, InitEnv.nil, hEq.mpr (substTyping_id CtxWf.emp)⟩
  | @ext Γ' S i Sb_T Sb hΓ' hSTy hUniv hEq ih =>
    rcases ih with ⟨ρ', hInit', hSb'⟩
    rcases hUniv hSb' with ⟨A, P, El, hEvS, hGA, hPS_id⟩
    have hPS : P Γ' S := by simpa only [Exp.subst_id] using hPS_id
    let ρ : Env := envExt ρ' (.up A (.var Γ'.length))
    refine ⟨ρ, InitEnv.cons hInit' hEvS, hEq.mpr (ctxConsPred_iff.mpr ?_)⟩
    have hShift : KripkeWk (S :: Γ') wkShift Γ' := KripkeWk.single_shift hΓ'.ctxWf hSTy
    have hShiftId : substComp (wkToSubst wkShift) substId = substWk substId wkShift := by
      rw [substComp_id_right, substWk_eq_substComp, substComp_id_left]
    have hTail : Sb_T (S :: Γ') (substComp (wkToSubst wkShift) substId) (envDrop ρ) := by
      simpa only [hShiftId, envDrop_envExt, ρ] using hΓ'.mono hSb' hShift
    have hPS_wk : P (S :: Γ') (S.wk wkShift) := hGA.mono_ty hPS hShift
    have hEl0 : El (S :: Γ') (.var 0) (S.wk wkShift) (.up A (.var Γ'.length)) :=
      hGA.ne_enters_el hPS_wk (NePred.var_zero hSTy)
    refine ⟨substTyping_id (CtxWf.ext hΓ'.ctxWf hSTy), hTail, A, P, El, ?_, hGA, ?_, ?_⟩
    · simpa only [envDrop_envExt, ρ] using hEvS
    · simpa only [substComp_id_right, ← S.wk_eq_subst_wkToSubst] using hPS_wk
    · simpa only [substId_apply, substComp_id_right, ← S.wk_eq_subst_wkToSubst, envExt_zero, ρ]
        using hEl0

/-- Initial environment validity: if `Γ ↘ Sb` and `↑^Γ ↘ ρ`, then `Sb Γ substId ρ`. -/
theorem CtxGluing.initEnv_valid {Γ : Ctx} {Sb : SbPred} {ρ : Env}
    (hΓ : CtxGluing Γ Sb) (hInit : InitEnv Γ ρ) :
    Sb Γ substId ρ := by
  rcases hΓ.exists_initEnv with ⟨ρ₀, hInit₀, hSb₀⟩
  cases hInit.det hInit₀
  exact hSb₀

/-- Every environment `ρ` paired in a glued context `Γ ↘ Sb` is self-related in any context PER
`Γ ≈ Γ ↘ R_Γ`. -/
theorem CtxGluing.env_in_per {Γ Δ : Ctx} {Sb : SbPred} {R_Γ : Env → Env → Prop}
    {σ : Subst} {ρ : Env}
    (hΓ : CtxGluing Γ Sb) (hPer : CtxPer Γ Γ R_Γ) (hSb : Sb Δ σ ρ) :
    R_Γ ρ ρ := by
  induction hΓ generalizing R_Γ Δ σ ρ with
  | emp _ =>
    exact ((CtxPer.functional CtxPer.emp_top hPer).iff ρ ρ).mp trivial
  | @ext _ _ _ _ _ _ _ _ hEq ih =>
    rcases ctxConsPred_iff.mp (hEq.mp hSb) with ⟨_, hTail, a, _, _, hEvS, hGa, _, hEl0⟩
    rcases hPer.ext_tail with ⟨R_T, hPer₀⟩
    rcases hGa.implies_per with ⟨R_a, hUa⟩
    exact hPer.ext_mem_of_eval hPer₀ (ih hPer₀ hTail) hEvS hUa
      (hGa.tm_implies_per hUa hEl0)

/-! ## Section 7.7 (Opening): Semantic Typing Judgment and Packaging APIs
(`\label{sec:sound:sem-rules}`, `sec_sound.tex:2659–2675`) -/

/-- Level-indexed semantic typing judgment `Γ ⊩ t : T` at universe level `i` in the gluing model.
-/
def SemTypingAt (i : ℕ) (Γ : Ctx) (t T : Exp) : Prop :=
  ∃ Sb : SbPred, CtxGluing Γ Sb ∧
    ∀ {Δ : Ctx} {σ : Subst} {ρ : Env}, Sb Δ σ ρ →
      ∃ (a b : D) (P : TyPred) (El : TmPred),
        Eval T ρ a ∧ Eval t ρ b ∧
        UnivGluing i a P El ∧
        P Δ (T.subst σ) ∧
        El Δ (t.subst σ) (T.subst σ) b

/-- Unfolding characterization of `SemTypingAt`. -/
@[simp]
theorem semTypingAt_iff {i : ℕ} {Γ : Ctx} {t T : Exp} :
    SemTypingAt i Γ t T ↔
      ∃ Sb : SbPred, CtxGluing Γ Sb ∧
        ∀ {Δ : Ctx} {σ : Subst} {ρ : Env}, Sb Δ σ ρ →
          ∃ (a b : D) (P : TyPred) (El : TmPred),
            Eval T ρ a ∧ Eval t ρ b ∧
            UnivGluing i a P El ∧
            P Δ (T.subst σ) ∧
            El Δ (t.subst σ) (T.subst σ) b :=
  Iff.rfl

/-- Semantic typing judgment `Γ ⊩ t : T` in the Kripke gluing model. -/
def SemTyping (Γ : Ctx) (t T : Exp) : Prop :=
  ∃ i : ℕ, SemTypingAt i Γ t T

/-- Unfolding characterization of `SemTyping`. -/
@[simp]
theorem semTyping_iff {Γ : Ctx} {t T : Exp} :
    SemTyping Γ t T ↔ ∃ i : ℕ, SemTypingAt i Γ t T :=
  Iff.rfl

/-- Universe cumulativity for level-indexed semantic typing: if `Γ ⊩ t : T` at level `i` and
`i ≤ j`, then `Γ ⊩ t : T` at level `j`. -/
theorem SemTypingAt.cumul {i j : ℕ} {Γ : Ctx} {t T : Exp}
    (h : SemTypingAt i Γ t T) (hij : i ≤ j) :
    SemTypingAt j Γ t T := by
  rcases semTypingAt_iff.mp h with ⟨Sb, hΓ, hBody⟩
  refine semTypingAt_iff.mpr ⟨Sb, hΓ, fun hSb => ?_⟩
  rcases hBody hSb with ⟨a, b, P, El, hEvT, hEvt, hGa, hPT, hElt⟩
  rcases hGa.exists_cumul hij with ⟨P', El', hGa'⟩
  rcases hGa.cumul hij hGa' with ⟨hRaiseTy, hRaiseTm, _⟩
  exact ⟨a, b, P', El', hEvT, hEvt, hGa', hRaiseTy hPT, hRaiseTm hElt⟩

/-- Instantiates `SemTypingAt i Γ t T` at any substitution-environment witness `Sb Δ σ ρ` of any
glued predicate `Γ ↘ Sb`. -/
theorem SemTypingAt.inst {i : ℕ} {Γ Δ : Ctx} {t T : Exp}
    {Sb : SbPred} {σ : Subst} {ρ : Env}
    (ht : SemTypingAt i Γ t T) (hΓ : CtxGluing Γ Sb) (hSb : Sb Δ σ ρ) :
    ∃ (a b : D) (P : TyPred) (El : TmPred),
      Eval T ρ a ∧ Eval t ρ b ∧
      UnivGluing i a P El ∧
      P Δ (T.subst σ) ∧
      El Δ (t.subst σ) (T.subst σ) b := by
  rcases semTypingAt_iff.mp ht with ⟨Sb₀, hΓ₀, hBody⟩
  exact hBody ((hΓ.functional hΓ₀).mp hSb)

/-- Semantic context well-formedness extracted from `SemTypingAt i Γ t T`. -/
theorem SemTypingAt.semCtxGluing {i : ℕ} {Γ : Ctx} {t T : Exp}
    (h : SemTypingAt i Γ t T) : SemCtxGluing Γ :=
  let ⟨Sb, hΓ, _⟩ := semTypingAt_iff.mp h
  semCtxGluing_iff.mpr ⟨Sb, hΓ⟩

/-- Semantic context well-formedness extracted from `SemTyping Γ t T`. -/
theorem SemTyping.semCtxGluing {Γ : Ctx} {t T : Exp}
    (h : SemTyping Γ t T) : SemCtxGluing Γ :=
  let ⟨_, hi⟩ := semTyping_iff.mp h
  hi.semCtxGluing

/-- Syntactic typing escape from `SemTypingAt i Γ t T` via the initial environment `↑^Γ`. -/
theorem SemTypingAt.typing_escape {i : ℕ} {Γ : Ctx} {t T : Exp}
    (h : SemTypingAt i Γ t T) : Typing Γ t T := by
  rcases semTypingAt_iff.mp h with ⟨Sb, hΓ, hBody⟩
  rcases hΓ.exists_initEnv with ⟨_, _, hSbId⟩
  rcases hBody hSbId with ⟨_, _, _, _, _, _, hGa, _, hElt⟩
  simpa only [Exp.subst_id] using (hGa.trm_escape hElt).1

/-- Syntactic typing escape from `SemTyping Γ t T` (`Γ ⊩ t : T ⟹ Γ ⊢ t : T`). -/
theorem SemTyping.typing_escape {Γ : Ctx} {t T : Exp}
    (h : SemTyping Γ t T) : Typing Γ t T :=
  let ⟨_, hi⟩ := semTyping_iff.mp h
  hi.typing_escape

/-- Unpacks a semantic type formation judgment `Γ ⊩ S : Ty_i` at any witness `Sb Δ σ ρ` of `Γ ↘ Sb`
into a glued semantic type `a ∈ 𝒰_i^* ↘ P ↘ El` with `⟦S⟧ρ ↘ a` and `P Δ (S[σ])`. -/
theorem SemTyping.ty_unpack {i : ℕ} {Γ Δ : Ctx} {S : Exp}
    {Sb : SbPred} {σ : Subst} {ρ : Env}
    (hS : SemTyping Γ S (.ty i)) (hΓ : CtxGluing Γ Sb) (hSb : Sb Δ σ ρ) :
    ∃ (a : D) (P : TyPred) (El : TmPred),
      Eval S ρ a ∧ UnivGluing i a P El ∧ P Δ (S.subst σ) := by
  rcases semTyping_iff.mp hS with ⟨k, hi⟩
  rcases hi.inst hΓ hSb with ⟨uVal, a, P_u, El_u, hEvTy, hEvS, hGu, _, hElS⟩
  cases hEvTy.det (Eval.u i ρ)
  rcases univGluing_univ_iff.mp hGu with ⟨_, _, hElEq⟩
  rw [Exp.subst_ty] at hElS
  rcases univTermPred_iff.mp (hElEq.mp hElS) with ⟨_, _, P, El, hGa, hPS⟩
  exact ⟨a, P, El, hEvS, hGa, hPS⟩

/-- Packs pointwise level-`i` type gluing data over `Γ ↘ Sb` into `SemTypingAt (i + 1) Γ S (Ty_i)`.
-/
theorem SemTypingAt.ty_pack {i : ℕ} {Γ : Ctx} {S : Exp} {Sb : SbPred}
    (hΓ : CtxGluing Γ Sb)
    (hBody : ∀ {Δ : Ctx} {σ : Subst} {ρ : Env}, Sb Δ σ ρ →
      ∃ (a : D) (P : TyPred) (El : TmPred),
        Eval S ρ a ∧ UnivGluing i a P El ∧ P Δ (S.subst σ)) :
    SemTypingAt (i + 1) Γ S (.ty i) := by
  refine semTypingAt_iff.mpr ⟨Sb, hΓ, fun {Δ σ ρ} hSb => ?_⟩
  rcases hBody hSb with ⟨a, P, El, hEvS, hGa, hPS⟩
  have hSσTy : Typing Δ (S.subst σ) (.ty i) := hGa.typ_escape hPS
  have hU_eq : TermEq Δ (.ty i) (.ty i) (.ty (i + 1)) := TermEq.uCong i hSσTy.ctxWf
  refine ⟨.u i, a, UnivTypePred (i + 1) i, UnivTermPred (i + 1) i,
    Eval.u i ρ, hEvS,
    UnivGluing.gUniv (Nat.lt_succ_self i) (TyPredEquiv.refl _) (TmPredEquiv.refl _),
    ?_, ?_⟩
  · simpa only [Exp.subst_ty, univTypePred_iff] using hU_eq
  · simpa only [Exp.subst_ty] using univTermPred_iff.mpr ⟨hSσTy, hU_eq, P, El, hGa, hPS⟩

/-- Packs pointwise level-`i` type gluing data over `Γ ↘ Sb` into `SemTyping Γ S (Ty_i)`. -/
theorem SemTyping.ty_pack {i : ℕ} {Γ : Ctx} {S : Exp} {Sb : SbPred}
    (hΓ : CtxGluing Γ Sb)
    (hBody : ∀ {Δ : Ctx} {σ : Subst} {ρ : Env}, Sb Δ σ ρ →
      ∃ (a : D) (P : TyPred) (El : TmPred),
        Eval S ρ a ∧ UnivGluing i a P El ∧ P Δ (S.subst σ)) :
    SemTyping Γ S (.ty i) :=
  semTyping_iff.mpr ⟨i + 1, SemTypingAt.ty_pack hΓ hBody⟩

/-- Universe cumulativity for semantic type formation: if `Γ ⊩ S : Ty_i` and `i ≤ j`, then
`Γ ⊩ S : Ty_j`. -/
theorem SemTyping.ty_cumul {i j : ℕ} {Γ : Ctx} {S : Exp}
    (hS : SemTyping Γ S (.ty i)) (hij : i ≤ j) :
    SemTyping Γ S (.ty j) := by
  rcases semCtxGluing_iff.mp hS.semCtxGluing with ⟨Sb, hΓ⟩
  refine SemTyping.ty_pack hΓ (fun hSb => ?_)
  rcases hS.ty_unpack hΓ hSb with ⟨a, P, El, hEvS, hGa, hPS⟩
  rcases hGa.exists_cumul hij with ⟨P', El', hGa'⟩
  exact ⟨a, P', El', hEvS, hGa', (hGa.cumul hij hGa').1 hPS⟩

end Papers.arxiv_2610_21131
