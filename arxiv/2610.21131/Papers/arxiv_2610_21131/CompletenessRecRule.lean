module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jason Z. S. Hu, "Normalization by Evaluation with Substitutions as Operations",
arXiv:2610.21131 (v1), https://arxiv.org/abs/2610.21131v1. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2610_21131.CompletenessRec

/-!
# Fundamental Semantic `N-E` / `Rec-Cong` Rule (`sec_comp.tex:4635–4848`)

This module formalizes the fundamental rule for natural-number elimination (`semTermEq_rec` and
`semTermEq_rec_same`) in Section 6.15 of Jason Z. S. Hu,
*"Normalization by Evaluation with Substitutions as Operations"* (`arXiv:2610.21131v1`),
under standard Lean axioms.

## Main declarations

* `semTermEq_rec`, `semTermEq_rec_same`: semantic congruence rules for `elim_N` with
  heterogeneous motives `T ≈ T'` (matching `TermEq.recCong`) and identical motives `T`.

## Source correspondence

* Fundamental rule for `N-E` / `Rec-Cong` (`sec_comp.tex:4635–4847`):
  `semTermEq_rec`, `semTermEq_rec_same`.

## Formalization Notes

* `semTermEq_rec` proves the heterogeneous-motive congruence rule with `T'` on the right-hand
  eliminator `.elimN T' z' s' t'` matching syntactic `TermEq.recCong`, while `semTermEq_rec_same`
  specializes `T' := T` to match the displayed conclusion of `\label{lem:fund-rec}`.
-/

public section

namespace Papers.arxiv_2610_21131

/-! ## Fundamental Rule for `N-E` / `Rec-Cong` -/

private theorem semTermEq_ty_substSingle_nat {Γ : Ctx} {T T' t t' : Exp} {i : ℕ}
    (hT : SemTermEq (.nat :: Γ) T T' (.ty i))
    (ht : SemTermEq Γ t t' .nat) :
    SemTermEq Γ (T.subst (substSingle t)) (T'.subst (substSingle t')) (.ty i) := by
  rcases ht.ctxPer with ⟨R_Γ, hΓ⟩
  rcases hT.ctxPer with ⟨R_ΓN, hΓN⟩
  have hSubSingle : SemSubstEq Γ (substSingle t) (substSingle t') (.nat :: Γ) := by
    have hRaw := semSubstEq_ext_pre (semSubstEq_id hΓ) ht
    rwa [t.subst_id, t'.subst_id] at hRaw
  refine SemTermEq.ty_pack hΓ (fun {Γ' R' σ σ' ρ ρ'} hΓ' hσσ' hρρ' => ?_)
  rcases hσσ'.inst_id hΓ' hΓ hρρ' with ⟨ρ_σ, ρ_σ', hσ, hσ', hRel_ρσ⟩
  rcases ht.nat_unpack hΓ' hσσ' hρρ' with
    ⟨ρ_σt, ρ_σt', a₁, a₂, a₃, a₄, hσt, hσt', ha₁, ha₂, ha₃, ha₄, hRela⟩
  cases hσ.det hσt
  cases hσ'.det hσt'
  -- Pattern A: `(σ, t[σ]/x) ≈ (σ', t'[σ']/x)`
  have hSubA : SemSubstEq Γ' (substExt σ (t.subst σ)) (substExt σ' (t'.subst σ')) (.nat :: Γ) :=
    semSubstEq_ext_pre hσσ' ht
  rcases hT.ty_unpack hΓ' hSubA hρρ' with
    ⟨τ_A1, τ_A2, D₁, M_A2, M_A3, D₄, R_A, hτA1, hτA2, hD₁, hMA2, hMA3, hD₄, hRelDA⟩
  cases hτA1.det (evalSubst_ext hσ ha₁)
  cases hτA2.det (evalSubst_ext hσ' ha₄)
  rw [← T.subst_substQ_substSingle σ (t.subst σ), T.subst_ext_comm σ t] at hD₁
  rw [← T'.subst_substQ_substSingle σ' (t'.subst σ'), T'.subst_ext_comm σ' t'] at hD₄
  -- Pattern B: `(id, t/x) ≈ (id, t'/x)` at `ρ_σ ≈ ρ_σ'`
  rcases hT.ty_unpack hΓ hSubSingle hRel_ρσ with
    ⟨τ_B1, τ_B2, D₂, M_B2, M_B3, D₃, R_B, hτB1, hτB2, hD₂, hMB2, hMB3, hD₃, hRelDB⟩
  cases hτB1.det (evalSubst_single ha₂)
  cases hτB2.det (evalSubst_single ha₃)
  -- Bridge inner pairs `(a₁, a₂)` and `(a₃, a₄)`
  have hExt12 : R_ΓN (envExt ρ_σ a₁) (envExt ρ_σ a₂) :=
    envExt_mem_nat hΓN hΓ (hΓ.isPer.self_left hRel_ρσ) hRela.r12
  rcases hT.self_left.ty_inst_id hΓN hExt12 with ⟨M_A2', M_B2', _, hMA2', hMB2', hUbr1⟩
  cases hMA2.det hMA2'
  cases hMB2.det hMB2'
  have hExt34 : R_ΓN (envExt ρ_σ' a₃) (envExt ρ_σ' a₄) :=
    envExt_mem_nat hΓN hΓ (hΓ.isPer.self_right hRel_ρσ) hRela.r34
  rcases hT.self_right.ty_inst_id hΓN hExt34 with ⟨M_B3', M_A3', _, hMB3', hMA3', hUbr2⟩
  cases hMB3.det hMB3'
  cases hMA3.det hMA3'
  have hPerUA : IsPer (fun X Y => UnivPer i X Y R_A) := isPer_univPer
  have hPerUB : IsPer (fun X Y => UnivPer i X Y R_B) := isPer_univPer
  have hU_D1_MB2 : UnivPer i D₁ M_B2 R_A := hRelDA.r12.trans hUbr1
  have hEqBA : RelEquiv R_B R_A :=
    UnivPer.functional (hRelDB.r21 hPerUB) hU_D1_MB2.symm
  have hRelDB' : RelFour (fun X Y => UnivPer i X Y R_A) D₂ M_B2 M_B3 D₃ :=
    hRelDB.univPer_relEquiv hEqBA
  have hD12 : UnivPer i D₁ D₂ R_A := hU_D1_MB2.trans (hRelDB'.r21 hPerUA)
  have hD23 : UnivPer i D₂ D₃ R_A := hRelDB'.r14 hPerUA
  have hD34 : UnivPer i D₃ D₄ R_A :=
    ((hRelDB'.r43 hPerUA).trans hUbr2).trans hRelDA.r34
  exact ⟨ρ_σ, ρ_σ', D₁, D₂, D₃, D₄, R_A, hσ, hσ', hD₁, hD₂, hD₃, hD₄,
    relFour_iff.mpr ⟨hD12, hD23, hD34⟩⟩

private theorem semTermEq_ty_recStepMotiveSubst {Γ : Ctx} {S T T' : Exp} {i : ℕ}
    {R_Ext : Env → Env → Prop}
    (hExt : CtxPer (S :: .nat :: Γ) (S :: .nat :: Γ) R_Ext)
    (hT : SemTermEq (.nat :: Γ) T T' (.ty i)) :
    SemTermEq (S :: .nat :: Γ)
      (T.subst recStepMotiveSubst) (T'.subst recStepMotiveSubst) (.ty i) := by
  have hSubB : SemSubstEq (S :: .nat :: Γ) recStepMotiveSubst recStepMotiveSubst (.nat :: Γ) :=
    semSubstEq_recStepMotiveSubst hExt
  refine SemTermEq.ty_pack hExt (fun {Γ' R' σ σ' ρ ρ'} hΓ' hσσ' hρρ' => ?_)
  rcases hσσ'.inst_id hΓ' hExt hρρ' with ⟨ρ_σ, ρ_σ', hσ, hσ', hRel_ρσ⟩
  have hSubA : SemSubstEq Γ'
      (substComp recStepMotiveSubst σ)
      (substComp recStepMotiveSubst σ')
      (.nat :: Γ) :=
    semSubstEq_comp_recStepMotiveSubst hσσ'
  rcases hT.ty_unpack hΓ' hSubA hρρ' with
    ⟨τ_A1, τ_A2, D₁, M_A2, M_A3, D₄, R_A, hτA1, hτA2, hD₁, hMA2, hMA3, hD₄, hRelDA⟩
  have hEvA1 : EvalSubst (substComp recStepMotiveSubst σ) ρ
      (envExt (envDrop (envDrop ρ_σ)) (.su (ρ_σ 1))) :=
    evalSubst_iff.mpr fun
      | 0 => Eval.su (hσ.eval 1)
      | y + 1 => hσ.eval (y + 2)
  have hEvA2 : EvalSubst (substComp recStepMotiveSubst σ') ρ'
      (envExt (envDrop (envDrop ρ_σ')) (.su (ρ_σ' 1))) :=
    evalSubst_iff.mpr fun
      | 0 => Eval.su (hσ'.eval 1)
      | y + 1 => hσ'.eval (y + 2)
  cases hτA1.det hEvA1
  cases hτA2.det hEvA2
  rw [← T.subst_subst] at hD₁
  rw [← T'.subst_subst] at hD₄
  rcases hT.ty_unpack hExt hSubB hRel_ρσ with
    ⟨τ_B1, τ_B2, D₂, M_B2, M_B3, D₃, R_B, hτB1, hτB2, hD₂, hMB2, hMB3, hD₃, hRelDB⟩
  have hEvB1 : EvalSubst recStepMotiveSubst ρ_σ
      (envExt (envDrop (envDrop ρ_σ)) (.su (ρ_σ 1))) :=
    evalSubst_iff.mpr fun
      | 0 => Eval.su (Eval.var 1 ρ_σ)
      | y + 1 => Eval.var (y + 2) ρ_σ
  have hEvB2 : EvalSubst recStepMotiveSubst ρ_σ'
      (envExt (envDrop (envDrop ρ_σ')) (.su (ρ_σ' 1))) :=
    evalSubst_iff.mpr fun
      | 0 => Eval.su (Eval.var 1 ρ_σ')
      | y + 1 => Eval.var (y + 2) ρ_σ'
  cases hτB1.det hEvB1
  cases hτB2.det hEvB2
  cases hMA2.det hMB2
  cases hMA3.det hMB3
  have hPerUA : IsPer (fun X Y => UnivPer i X Y R_A) := isPer_univPer
  have hPerUB : IsPer (fun X Y => UnivPer i X Y R_B) := isPer_univPer
  have hEqBA : RelEquiv R_B R_A :=
    UnivPer.functional (hRelDB.r21 hPerUB) (hRelDA.r21 hPerUA)
  have hRelDB' : RelFour (fun X Y => UnivPer i X Y R_A) D₂ M_A2 M_A3 D₃ :=
    hRelDB.univPer_relEquiv hEqBA
  have hD12 : UnivPer i D₁ D₂ R_A := hRelDA.r12.trans (hRelDB'.r21 hPerUA)
  have hD23 : UnivPer i D₂ D₃ R_A := hRelDB'.r14 hPerUA
  have hD34 : UnivPer i D₃ D₄ R_A := (hRelDB'.r43 hPerUA).trans hRelDA.r34
  exact ⟨ρ_σ, ρ_σ', D₁, D₂, D₃, D₄, R_A, hσ, hσ', hD₁, hD₂, hD₃, hD₄,
    relFour_iff.mpr ⟨hD12, hD23, hD34⟩⟩

/-- Semantic `Nat` elimination and congruence rule (`Rec-Cong` with heterogeneous motives):
if `Γ, x : Nat ⊨ T ≈ T' : Ty_i`, `Γ ⊨ z ≈ z' : T[ze/x]`,
`Γ, x : Nat, y : T ⊨ s ≈ s' : T[⇑ ∘ ⇑, su(x_1)/x]`, and `Γ ⊨ t ≈ t' : Nat`, then
`Γ ⊨ elim_N(x.T, z, x y.s, t) ≈ elim_N(x.T', z', x y.s', t') : T[t/x]`. -/
theorem semTermEq_rec {Γ : Ctx} {T T' z z' s s' t t' : Exp} {i : ℕ}
    (hT : SemTermEq (.nat :: Γ) T T' (.ty i))
    (hz : SemTermEq Γ z z' (T.subst (substSingle .ze)))
    (hs : SemTermEq (T :: .nat :: Γ) s s' (T.subst recStepMotiveSubst))
    (ht : SemTermEq Γ t t' .nat) :
    SemTermEq Γ (.elimN T z s t) (.elimN T' z' s' t') (T.subst (substSingle t)) := by
  rcases ht.ctxPer with ⟨R_Γ, hΓ⟩
  rcases hs.ctxPer with ⟨R_ΓNT, hΓNT⟩
  have hT0 : SemTermEq (.nat :: Γ) T T (.ty i) := hT.self_left
  have hz0 : SemTermEq Γ z z (T.subst (substSingle .ze)) := hz.self_left
  have hs0 : SemTermEq (T :: .nat :: Γ) s s (T.subst recStepMotiveSubst) := hs.self_left
  have hT' : SemTermEq (.nat :: Γ) T' T' (.ty i) := hT.self_right
  have hz' : SemTermEq Γ z' z' (T'.subst (substSingle .ze)) :=
    hz.self_right.conv_ty (semTermEq_ty_substSingle_nat hT (semTermEq_ze_of_ctxPer hΓ))
  have hΓNT' : CtxPer (T' :: .nat :: Γ) (T' :: .nat :: Γ) R_ΓNT := hΓNT.ext_conv hT
  have hs' : SemTermEq (T' :: .nat :: Γ) s' s' (T'.subst recStepMotiveSubst) :=
    (hs.self_right.ctx_conv hT).conv_ty (semTermEq_ty_recStepMotiveSubst hΓNT' hT)
  have hGoalTy : SemTermEq Γ (T.subst (substSingle t)) (T.subst (substSingle t)) (.ty i) :=
    semTermEq_ty_substSingle_nat hT0 ht.self_left
  have hSubSingle_t0 : SemSubstEq Γ (substSingle t) (substSingle t) (.nat :: Γ) := by
    have hRaw := semSubstEq_ext_pre (semSubstEq_id hΓ) ht.self_left
    rwa [t.subst_id] at hRaw
  refine semTermEq_iff.mpr
    ⟨i, semTermEqAt_iff.mpr ⟨R_Γ, hΓ, fun {Γ' R' σ σ' ρ ρ'} hΓ' hσσ' hρρ' => ?_⟩⟩
  rcases hσσ'.inst_id hΓ' hΓ hρρ' with ⟨ρ_σ, ρ_σ', hσ, hσ', hRel_ρσ⟩
  rcases ht.nat_unpack hΓ' hσσ' hρρ' with
    ⟨ρ_σt, ρ_σt', a₁, a₂, a₃, a₄, hσt, hσt', ha₁, ha₂, ha₃, ha₄, hRela⟩
  cases hσ.det hσt
  cases hσ'.det hσt'
  rcases hGoalTy.ty_unpack hΓ' hσσ' hρρ' with
    ⟨ρ_σg, ρ_σg', D₁, D₂, D₃, D₄, R_goal, hσg, hσg', hD₁, hD₂, hD₃, hD₄, hRelD⟩
  cases hσ.det hσg
  cases hσ'.det hσg'
  -- Inner pair via `semRec`
  rcases semRec hT hz hs hΓ hRel_ρσ hRela.r23 with
    ⟨A₂_rec, A₃_rec, R_in, b₂, b₃, hA₂_rec, hA₃_rec, hU_in, hrec₂, hrec₃, hb23⟩
  -- Left outer-vs-inner via `semRecSubst`
  rcases semRecSubst hT0 hz0 hs0 hΓ' hσσ'.self_left (hΓ'.isPer.self_left hρρ') hRela.r12 hσ with
    ⟨_, A₂_rec', R_oiL, b₁, b₂', _, hA₂_rec', hU_oiL, hrec₁, hrec₂', hb12_raw⟩
  cases hA₂_rec.det hA₂_rec'
  cases hrec₂.det hrec₂'
  -- Right outer-vs-inner via `semRecSubst`
  rcases semRecSubst hT' hz' hs' hΓ' hσσ'.self_right (hΓ'.isPer.self_right hρρ')
      (isPer_perNat.symm hRela.r34) hσ' with
    ⟨_, A₃_rec', R_oiR, b₄, b₃', _, hA₃_rec', hU_oiR, hrec₄, hrec₃', hb43_raw⟩
  cases hA₃_rec.det hA₃_rec'
  cases hrec₃.det hrec₃'
  -- Bridge `R_oiL`, `R_oiR`, and `R_goal` to `R_in`
  have hEq_oiL_in : RelEquiv R_oiL R_in := UnivPer.functional hU_oiL.symm hU_in
  have hEq_oiR_in : RelEquiv R_oiR R_in := UnivPer.functional hU_oiR.symm hU_in.symm
  have hb12 : R_in b₁ b₂ := (hEq_oiL_in.iff _ _).mp hb12_raw
  have hb34 : R_in b₃ b₄ := hU_in.isPer.symm ((hEq_oiR_in.iff _ _).mp hb43_raw)
  rcases hT0.ty_unpack hΓ hSubSingle_t0 (hΓ.isPer.self_left hRel_ρσ) with
    ⟨τ_br, _, D₂', A₂_br, _, _, R_br, hτbr, _, hD₂', hA₂_br, _, _, hRelBr⟩
  rcases ht.self_left.nat_inst_id hΓ (hΓ.isPer.self_left hRel_ρσ) with
    ⟨a₂_0, _, ha₂_0, _, _⟩
  cases ha₂.det ha₂_0
  cases hτbr.det (evalSubst_single ha₂)
  cases hD₂.det hD₂'
  cases hA₂_rec.det hA₂_br
  have hEq_in_br : RelEquiv R_in R_br := UnivPer.functional hU_in hRelBr.r12.symm
  have hEq_br_goal : RelEquiv R_br R_goal := UnivPer.functional hRelBr.r12 hRelD.r23
  have hRelb : RelFour R_goal b₁ b₂ b₃ b₄ :=
    RelFour.of_relEquiv (hEq_in_br.trans hEq_br_goal) (relFour_iff.mpr ⟨hb12, hb23, hb34⟩)
  refine ⟨ρ_σ, ρ_σ', D₁, D₂, D₃, D₄, b₁, b₂, b₃, b₄, R_goal,
    hσ, hσ', hD₁, hD₂, hD₃, hD₄, hRelD,
    ?_, Eval.recN ha₂ hrec₂, Eval.recN ha₃ hrec₃, ?_, hRelb⟩
  · simpa [Exp.subst_elimN] using Eval.recN ha₁ hrec₁
  · simpa [Exp.subst_elimN] using Eval.recN ha₄ hrec₄

/-- Semantic `Nat` elimination rule with identical left and right motives `T`. -/
theorem semTermEq_rec_same {Γ : Ctx} {T T' z z' s s' t t' : Exp} {i : ℕ}
    (hT : SemTermEq (.nat :: Γ) T T' (.ty i))
    (hz : SemTermEq Γ z z' (T.subst (substSingle .ze)))
    (hs : SemTermEq (T :: .nat :: Γ) s s' (T.subst recStepMotiveSubst))
    (ht : SemTermEq Γ t t' .nat) :
    SemTermEq Γ (.elimN T z s t) (.elimN T z' s' t') (T.subst (substSingle t)) :=
  semTermEq_rec hT.self_left hz hs ht

end Papers.arxiv_2610_21131
