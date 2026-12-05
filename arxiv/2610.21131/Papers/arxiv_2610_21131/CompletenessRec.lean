module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jason Z. S. Hu, "Normalization by Evaluation with Substitutions as Operations",
arXiv:2610.21131 (v1), https://arxiv.org/abs/2610.21131v1. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2610_21131.CompletenessIntroElim

/-!
# Semantic Natural-Number Recursion

This module formalizes semantic type conversion and the unsubstituted and one-sided substituted
semantic recursion lemmas in Section 6.15 (`sec_comp.tex:3783–4633`) of Jason Z. S. Hu,
*"Normalization by Evaluation with Substitutions as Operations"* (`arXiv:2610.21131v1`),
under standard Lean axioms. The congruence rules `semTermEq_rec` and `semTermEq_rec_same` live
in `CompletenessRecRule.lean`.

## Main declarations

* `SemTermEq.conv_ty`: semantic type conversion across semantically equal types
  `Γ ⊨ T ≈ T' : Ty_i`.
* `semRec_type`, `semRec`: unsubstituted semantic `Nat` recursion (`EvalRec`) preserving motive
  PER relatedness across `PerNat`-related scrutinees.
* `semRecSubst_type`, `semRecSubst`: one-sided substituted semantic `Nat` recursion relating
  `rec(a, T[q(σ)], z[σ], s[q^2(σ)], ρ)` to `rec(a', T', z', s', ⟦σ'⟧ρ')`.

## Source correspondence

* Unsubstituted semantic recursion (`sec_comp.tex:3783–4088`):
  `semRec_type`, `semRec`.
* One-sided substituted semantic recursion (`sec_comp.tex:4093–4633`): `semRecSubst_type`,
  `semRecSubst`.

## Formalization Notes

None. (See `CompletenessRecRule.lean` for the heterogeneous- vs same-motive `Rec-Cong` note.)
-/

public section

namespace Papers.arxiv_2610_21131

/-! ## Semantic Type Conversion and Motive Substitution Helpers -/

/-- Semantic type conversion: if `Γ ⊨ t ≈ t' : T` and `Γ ⊨ T ≈ T' : Ty_i`,
then `Γ ⊨ t ≈ t' : T'`. -/
theorem SemTermEq.conv_ty {Γ : Ctx} {t t' T T' : Exp} {i : ℕ}
    (ht : SemTermEq Γ t t' T) (hTT' : SemTermEq Γ T T' (.ty i)) :
    SemTermEq Γ t t' T' := by
  rcases semTermEq_iff.mp ht with ⟨j, htAt⟩
  rcases semTermEqAt_iff.mp htAt with ⟨R_Γ, hΓ, hBodyt⟩
  refine semTermEq_iff.mpr
    ⟨i, semTermEqAt_iff.mpr ⟨R_Γ, hΓ, fun {Γ' R' σ σ' ρ ρ'} hΓ' hσσ' hρρ' => ?_⟩⟩
  rcases hBodyt hΓ' hσσ' hρρ' with
    ⟨ρ_σ, ρ_σ', _, A₂, A₃, _, a₁, a₂, a₃, a₄, R_T,
      hσ, hσ', _, hA₂, _, _, hRelA, ha₁, ha₂, ha₃, ha₄, hRela⟩
  rcases hTT'.ty_unpack hΓ' hσσ' hρρ' with
    ⟨ρ_σ1, ρ_σ1', _, C₂, C₃, _, R_TT', hσ1, hσ1', _, hC₂, hC₃, _, hRelC⟩
  rcases hTT'.self_right.ty_unpack hΓ' hσσ' hρρ' with
    ⟨ρ_σ2, ρ_σ2', B₁, B₂, B₃, B₄, R_T', hσ2, hσ2', hB₁, hB₂, hB₃, hB₄, hRelB⟩
  cases hσ.det hσ1
  cases hσ'.det hσ1'
  cases hσ.det hσ2
  cases hσ'.det hσ2'
  cases hA₂.det hC₂
  cases hB₃.det hC₃
  have hEq1 : RelEquiv R_T R_TT' := UnivPer.functional hRelA.r23 hRelC.r23
  have hEq2 : RelEquiv R_TT' R_T' := UnivPer.functional hRelC.r23.symm hRelB.r34
  exact ⟨ρ_σ, ρ_σ', B₁, B₂, C₃, B₄, a₁, a₂, a₃, a₄, R_T',
    hσ, hσ', hB₁, hB₂, hB₃, hB₄, hRelB, ha₁, ha₂, ha₃, ha₄,
    hRela.of_relEquiv (hEq1.trans hEq2)⟩

/-- Extend a semantic `Nat`-context relation by two `PerNat`-related domain values. -/
theorem envExt_mem_nat {Γ : Ctx} {R_Γ R_ΓN : Env → Env → Prop} {ρ ρ' : Env} {a a' : D}
    (hΓN : CtxPer (.nat :: Γ) (.nat :: Γ) R_ΓN) (hΓ : CtxPer Γ Γ R_Γ)
    (hρ : R_Γ ρ ρ') (haa' : PerNat a a') :
    R_ΓN (envExt ρ a) (envExt ρ' a') :=
  hΓN.envExt_mem_of_eval hΓ hρ (Eval.n ρ) (UnivPer.uNat (i := 0) (RelEquiv.refl PerNat)) haa'

private theorem subst_ze_comm (T : Exp) (σ : Subst) :
    T.subst (substExt σ .ze) = (T.subst (substSingle .ze)).subst σ := by
  rw [← T.subst_substQ_substSingle σ .ze]
  simpa using T.subst_ext_comm σ .ze

private theorem subst_step_collapse (T : Exp) (σ : Subst) :
    (T.subst recStepMotiveSubst).subst (substQ (substQ σ)) =
      T.subst (substExt (substWk σ (wkComp wkShift wkShift)) (.su (.var 1))) := by
  rw [← T.subst_substQ_recStepMotiveSubst σ]
  exact T.subst_substQ_ext_wk σ (wkComp wkShift wkShift) (.su (.var 1))

private theorem semTermEq_var1_nat_of_ctxPer {Δ : Ctx} {M : Exp} {R : Env → Env → Prop}
    (hExt : CtxPer (M :: .nat :: Δ) (M :: .nat :: Δ) R) :
    SemTermEq (M :: .nat :: Δ) (.var 1) (.var 1) .nat := by
  rcases hExt.ext_tail with ⟨R_N, hN⟩
  refine SemTermEq.nat_pack hExt (fun {Γ' R' τ τ' ρ ρ'} hΓ' hττ' hρρ' => ?_)
  rcases hττ'.inst_id hΓ' hExt hρρ' with ⟨ρ_τ, ρ_τ', hτ, hτ', hRel⟩
  have hd : R_N (envDrop ρ_τ) (envDrop ρ_τ') := hExt.ext_mem_drop hN hRel
  have h1 : PerNat (ρ_τ 1) (ρ_τ' 1) :=
    hN.ext_mem_head hd (Eval.n _) (UnivPer.uNat (i := 0) (RelEquiv.refl PerNat))
  exact ⟨ρ_τ, ρ_τ', ρ_τ 1, ρ_τ 1, ρ_τ' 1, ρ_τ' 1,
    hτ, hτ', hτ.eval 1, Eval.var 1 ρ_τ, Eval.var 1 ρ_τ', hτ'.eval 1,
    relFour_iff.mpr ⟨isPer_perNat.self_left h1, h1, isPer_perNat.self_right h1⟩⟩

private theorem evalSubst_recStepMotiveSubst (ρ : Env) (a b : D) :
    EvalSubst recStepMotiveSubst (envExt (envExt ρ a) b) (envExt ρ (.su a)) :=
  evalSubst_iff.mpr fun
    | 0 => Eval.su (Eval.var 1 (envExt (envExt ρ a) b))
    | x + 1 => Eval.var (x + 2) (envExt (envExt ρ a) b)

/-- Pre-composing semantically equal substitutions on `(S :: .nat :: Γ)` with the step-motive
substitution `recStepMotiveSubst` yields semantically equal substitutions into `(.nat :: Γ)`. -/
theorem semSubstEq_comp_recStepMotiveSubst {Γ' Γ : Ctx} {S : Exp} {σ σ' : Subst}
    (hσσ' : SemSubstEq Γ' σ σ' (S :: .nat :: Γ)) :
    SemSubstEq Γ'
      (substComp recStepMotiveSubst σ)
      (substComp recStepMotiveSubst σ')
      (.nat :: Γ) := by
  rcases semSubstEq_iff.mp hσσ' with ⟨R_Γ', R_Ext2, hΓ', hExt2, hBody⟩
  rcases hExt2.ext_tail with ⟨R_ΓN, hΓN⟩
  rcases hΓN.ext_tail with ⟨R_Γ, hΓ⟩
  have hStep : ∀ {τ τ' : Env}, R_Ext2 τ τ' →
      R_ΓN (envExt (envDrop (envDrop τ)) (.su (τ 1)))
        (envExt (envDrop (envDrop τ')) (.su (τ' 1))) := by
    intro τ τ' h
    have hd1 : R_ΓN (envDrop τ) (envDrop τ') := hExt2.ext_mem_drop hΓN h
    have hd2 : R_Γ (envDrop (envDrop τ)) (envDrop (envDrop τ')) := hΓN.ext_mem_drop hΓ hd1
    have h1 : PerNat (τ 1) (τ' 1) :=
      hΓN.ext_mem_head hd1 (Eval.n _) (UnivPer.uNat (i := 0) (RelEquiv.refl PerNat))
    exact envExt_mem_nat hΓN hΓ hd2 (PerNat.su h1)
  refine semSubstEq_iff.mpr ⟨R_Γ', R_ΓN, hΓ', hΓN, fun {Γ'' R'' ψ ν ν'} hΓ'' hψ hνν' => ?_⟩
  rcases hBody hΓ'' hψ hνν' with ⟨τ₁, τ₂, τ₃, τ₄, hτ1, hτ2, hτ3, hτ4, hRelτ⟩
  have hev1 : EvalSubst (substWk (substComp recStepMotiveSubst σ) ψ) ν
      (envExt (envDrop (envDrop τ₁)) (.su (τ₁ 1))) :=
    evalSubst_iff.mpr fun
      | 0 => Eval.su (hτ1.eval 1)
      | y + 1 => hτ1.eval (y + 2)
  have hev2 : EvalSubst (substComp recStepMotiveSubst σ) (evalWk ψ ν)
      (envExt (envDrop (envDrop τ₂)) (.su (τ₂ 1))) :=
    evalSubst_iff.mpr fun
      | 0 => Eval.su (hτ2.eval 1)
      | y + 1 => hτ2.eval (y + 2)
  have hev3 : EvalSubst (substComp recStepMotiveSubst σ') (evalWk ψ ν')
      (envExt (envDrop (envDrop τ₃)) (.su (τ₃ 1))) :=
    evalSubst_iff.mpr fun
      | 0 => Eval.su (hτ3.eval 1)
      | y + 1 => hτ3.eval (y + 2)
  have hev4 : EvalSubst (substWk (substComp recStepMotiveSubst σ') ψ) ν'
      (envExt (envDrop (envDrop τ₄)) (.su (τ₄ 1))) :=
    evalSubst_iff.mpr fun
      | 0 => Eval.su (hτ4.eval 1)
      | y + 1 => hτ4.eval (y + 2)
  exact ⟨_, _, _, _, hev1, hev2, hev3, hev4,
    relFour_iff.mpr ⟨hStep hRelτ.r12, hStep hRelτ.r23, hStep hRelτ.r34⟩⟩

/-- Semantic self-equality of the step-motive substitution `recStepMotiveSubst` over a
well-formed context `(S :: .nat :: Γ)`. -/
theorem semSubstEq_recStepMotiveSubst {Γ : Ctx} {S : Exp} {R : Env → Env → Prop}
    (hExt : CtxPer (S :: .nat :: Γ) (S :: .nat :: Γ) R) :
    SemSubstEq (S :: .nat :: Γ) recStepMotiveSubst recStepMotiveSubst (.nat :: Γ) := by
  simpa [substComp_id_right] using semSubstEq_comp_recStepMotiveSubst (semSubstEq_id hExt)

private theorem substQ_nat_motive_bridge {Γ' Γ : Ctx} {T : Exp} {σ σ' : Subst} {i : ℕ}
    {R' R_Γ R_ΓN : Env → Env → Prop} {ρ ρ_σ : Env} {c : D}
    (hT0 : SemTermEq (.nat :: Γ) T T (.ty i))
    (hΓ' : CtxPer Γ' Γ' R') (hΓ : CtxPer Γ Γ R_Γ)
    (hΓN : CtxPer (.nat :: Γ) (.nat :: Γ) R_ΓN)
    (hσσ' : SemSubstEq Γ' σ σ' Γ)
    (hρ_self : R' ρ ρ) (hσ : EvalSubst σ ρ ρ_σ) (hc : PerNat c c) :
    ∃ A_q B_mid : D, ∃ R_Q : D → D → Prop,
      Eval (T.subst (substQ σ)) (envExt ρ c) A_q ∧
      Eval T (envExt ρ_σ c) B_mid ∧
      UnivPer i A_q B_mid R_Q := by
  have hNatΓ : SemTermEq Γ .nat .nat (.ty 0) := semTermEq_nat_wf_of_ctxPer hΓ
  have hNatΓ' : SemTermEq Γ' .nat .nat (.ty 0) := semTermEq_nat_wf_of_ctxPer hΓ'
  have hq0 : SemSubstEq (.nat :: Γ') (substQ σ) (substQ σ) (.nat :: Γ) := by
    simpa [Exp.subst_nat] using semSubstEq_q hσσ'.self_left hNatΓ
  rcases CtxPer.ext_of_semTermEq hΓ' hNatΓ' with ⟨R_Γ'N, hΓ'N⟩
  have h_ext : R_Γ'N (envExt ρ c) (envExt ρ c) := envExt_mem_nat hΓ'N hΓ' hρ_self hc
  rcases hT0.ty_unpack hΓ'N hq0 h_ext with
    ⟨ρ_q, _, A_q, B_q, _, _, R_Q, hEvq, _, hA_q, hB_q, _, _, hRelQ⟩
  rcases semSubstEq_q_envExt_rel hΓ' hΓ hΓN hσσ' hNatΓ hρ_self hσ
      (by simpa [Exp.subst_nat] using Eval.n ρ)
      (UnivPer.uNat (i := 0) (RelEquiv.refl PerNat)) hc with
    ⟨ρ_q1, hEvq1, hRel_q1⟩
  cases hEvq.det hEvq1
  rcases hT0.ty_inst_id hΓN hRel_q1 with ⟨B_q1, B_mid, _, hB_q1, hB_mid, hUM⟩
  cases hB_q.det hB_q1
  exact ⟨A_q, B_mid, R_Q, hA_q, hB_mid, hRelQ.r12.trans hUM⟩

/-! ## Unsubstituted Semantic Recursion (`\label{lem:sem-rec}`, `sec_comp.tex:3783–4088`) -/

/-- Type relatedness for unsubstituted semantic recursion: if `Γ, x : Nat ⊨ T ≈ T' : Ty_i`,
`ρ ≈ ρ' ∈ R_Γ`, and `a ≈ a' ∈ Nat`, then `⟦T⟧(ρ, a/x) ≈ ⟦T'⟧(ρ', a'/x) ∈ 𝒰_i ↘ R_T`. -/
theorem semRec_type {Γ : Ctx} {T T' : Exp} {i : ℕ}
    {R_Γ : Env → Env → Prop} {ρ ρ' : Env} {a a' : D}
    (hT : SemTermEq (.nat :: Γ) T T' (.ty i))
    (hΓ : CtxPer Γ Γ R_Γ) (hρ : R_Γ ρ ρ') (haa' : PerNat a a') :
    ∃ A A' : D, ∃ R_T : D → D → Prop,
      Eval T (envExt ρ a) A ∧ Eval T' (envExt ρ' a') A' ∧ UnivPer i A A' R_T := by
  rcases hT.ctxPer with ⟨R_ΓN, hΓN⟩
  exact hT.ty_inst_id hΓN (envExt_mem_nat hΓN hΓ hρ haa')

private theorem semRec_zero_bridge {Γ : Ctx} {T T' z z' : Exp} {i : ℕ}
    {R_Γ : Env → Env → Prop} {ρ ρ' : Env}
    (hT : SemTermEq (.nat :: Γ) T T' (.ty i))
    (hz : SemTermEq Γ z z' (T.subst (substSingle .ze)))
    (hΓ : CtxPer Γ Γ R_Γ) (hρ : R_Γ ρ ρ') :
    ∃ Az Az' bz bz' : D, ∃ R_z : D → D → Prop,
      Eval T (envExt ρ .ze) Az ∧ Eval T' (envExt ρ' .ze) Az' ∧
      UnivPer i Az Az' R_z ∧ Eval z ρ bz ∧ Eval z' ρ' bz' ∧ R_z bz bz' := by
  rcases semRec_type hT hΓ hρ PerNat.ze with ⟨Az, Az', R_z, hAz, hAz', hUz⟩
  rcases hz.inst_id hΓ hρ with ⟨jz, Tz, Tz', bz, bz', R_z0, hTz, _, hUz0, hbz, hbz', hbzz'⟩
  have hSubZe : SemSubstEq Γ (substSingle .ze) (substSingle .ze) (.nat :: Γ) :=
    semSubstEq_ext_pre (semSubstEq_id hΓ) (semTermEq_ze_of_ctxPer hΓ)
  rcases hT.self_left.ty_unpack hΓ hSubZe (hΓ.isPer.self_left hρ) with
    ⟨ρ_1, _, A₁, A₂, _, _, R_1, hEv1, _, hA₁, hA₂, _, _, hRel1⟩
  cases hEv1.det (evalSubst_single (Eval.ze ρ))
  cases hTz.det hA₁
  cases hAz.det hA₂
  have hEq01 : RelEquiv R_z0 R_1 := UnivPer.functional hUz0 hRel1.r12
  have hEq1z : RelEquiv R_1 R_z := UnivPer.functional hRel1.r12.symm hUz
  exact ⟨Az, Az', bz, bz', R_z, hAz, hAz', hUz, hbz, hbz',
    ((hEq01.trans hEq1z).iff _ _).mp hbzz'⟩

private theorem semRec_step_bridge {Γ : Ctx} {T T' s s' : Exp} {i : ℕ}
    {R_Γ : Env → Env → Prop} {ρ ρ' : Env} {a₀ a₀' b₀ b₀' A₀ A₀' : D}
    {R_0 : D → D → Prop}
    (hT : SemTermEq (.nat :: Γ) T T' (.ty i))
    (hs : SemTermEq (T :: .nat :: Γ) s s' (T.subst recStepMotiveSubst))
    (hΓ : CtxPer Γ Γ R_Γ) (hρ : R_Γ ρ ρ')
    (ha₀ : PerNat a₀ a₀') (hA₀ : Eval T (envExt ρ a₀) A₀)
    (hU₀ : UnivPer i A₀ A₀' R_0) (hb₀ : R_0 b₀ b₀') :
    ∃ As As' bs bs' : D, ∃ R_s : D → D → Prop,
      Eval T (envExt ρ (.su a₀)) As ∧ Eval T' (envExt ρ' (.su a₀')) As' ∧
      UnivPer i As As' R_s ∧
      Eval s (envExt (envExt ρ a₀) b₀) bs ∧
      Eval s' (envExt (envExt ρ' a₀') b₀') bs' ∧
      R_s bs bs' := by
  rcases semRec_type hT hΓ hρ (PerNat.su ha₀) with ⟨As, As', R_s, hAs, hAs', hUs⟩
  rcases hT.ctxPer with ⟨R_ΓN, hΓN⟩
  rcases hs.ctxPer with ⟨R_ΓNT, hΓNT⟩
  have h_ext1 : R_ΓN (envExt ρ a₀) (envExt ρ' a₀') := envExt_mem_nat hΓN hΓ hρ ha₀
  have h_ext2 : R_ΓNT (envExt (envExt ρ a₀) b₀) (envExt (envExt ρ' a₀') b₀') :=
    hΓNT.envExt_mem_of_eval hΓN h_ext1 hA₀ hU₀ hb₀
  rcases hs.inst_id hΓNT h_ext2 with
    ⟨js, Ts, _, bs, bs', R_s0, hTs, _, hUs0, hbs, hbs', hbss'⟩
  have hSubStep :
      SemSubstEq (T :: .nat :: Γ) recStepMotiveSubst recStepMotiveSubst (.nat :: Γ) :=
    semSubstEq_recStepMotiveSubst hΓNT
  rcases hT.self_left.ty_unpack hΓNT hSubStep (hΓNT.isPer.self_left h_ext2) with
    ⟨ρ_m, _, B₁, B₂, _, _, R_1, hEvm, _, hB₁, hB₂, _, _, hRelB⟩
  cases hEvm.det (evalSubst_recStepMotiveSubst ρ a₀ b₀)
  cases hTs.det hB₁
  cases hAs.det hB₂
  have hEq01 : RelEquiv R_s0 R_1 := UnivPer.functional hUs0 hRelB.r12
  have hEq1s : RelEquiv R_1 R_s := UnivPer.functional hRelB.r12.symm hUs
  exact ⟨As, As', bs, bs', R_s, hAs, hAs', hUs, hbs, hbs',
    ((hEq01.trans hEq1s).iff _ _).mp hbss'⟩

/-- Unsubstituted semantic recursion: given `Γ, x : Nat ⊨ T ≈ T' : Ty_i`,
`Γ ⊨ z ≈ z' : T[ze/x]`, `Γ, x : Nat, y : T ⊨ s ≈ s' : T[⇑ ∘ ⇑, su(x_1)/x]`,
`ρ ≈ ρ' ∈ R_Γ`, and `a ≈ a' ∈ Nat`, `rec(a, T, z, s, ρ)` and `rec(a', T', z', s', ρ')`
terminate at domain values related in the PER `R_T` governed by
`⟦T⟧(ρ, a/x) ≈ ⟦T'⟧(ρ', a'/x) ∈ 𝒰_i ↘ R_T`. -/
theorem semRec {Γ : Ctx} {T T' z z' s s' : Exp} {i : ℕ}
    {R_Γ : Env → Env → Prop} {ρ ρ' : Env} {a a' : D}
    (hT : SemTermEq (.nat :: Γ) T T' (.ty i))
    (hz : SemTermEq Γ z z' (T.subst (substSingle .ze)))
    (hs : SemTermEq (T :: .nat :: Γ) s s' (T.subst recStepMotiveSubst))
    (hΓ : CtxPer Γ Γ R_Γ) (hρ : R_Γ ρ ρ') (haa' : PerNat a a') :
    ∃ A A' : D, ∃ R_T : D → D → Prop, ∃ b b' : D,
      Eval T (envExt ρ a) A ∧ Eval T' (envExt ρ' a') A' ∧
      UnivPer i A A' R_T ∧
      EvalRec a T z s ρ b ∧ EvalRec a' T' z' s' ρ' b' ∧ R_T b b' := by
  induction haa' with
  | ze =>
    rcases semRec_zero_bridge hT hz hΓ hρ with
      ⟨Az, Az', bz, bz', R_z, hAz, hAz', hUz, hbz, hbz', hbzz'⟩
    exact ⟨Az, Az', R_z, bz, bz', hAz, hAz', hUz,
      EvalRec.ze T s hbz, EvalRec.ze T' s' hbz', hbzz'⟩
  | su ha₀ ih =>
    rcases ih with ⟨A₀, A₀', R_0, b₀, b₀', hA₀, _, hU₀, hrec₀, hrec₀', hb₀⟩
    rcases semRec_step_bridge hT hs hΓ hρ ha₀ hA₀ hU₀ hb₀ with
      ⟨As, As', bs, bs', R_s, hAs, hAs', hUs, hbs, hbs', hbss'⟩
    exact ⟨As, As', R_s, bs, bs', hAs, hAs', hUs,
      EvalRec.su hrec₀ hbs, EvalRec.su hrec₀' hbs', hbss'⟩
  | @ne e e' he =>
    rcases semRec_type hT hΓ hρ (PerNat.ne he) with ⟨A, A', R_T, hA, hA', hUT⟩
    rcases semRec_zero_bridge hT hz hΓ hρ with
      ⟨Az, Az', az, az', R_z, hAz, hAz', hUz, haz, haz', hazz'⟩
    refine ⟨A, A', R_T, .up A (.recN T az s ρ e), .up A' (.recN T' az' s' ρ' e'),
      hA, hA', hUT, EvalRec.ne s haz hA, EvalRec.ne s' haz' hA',
      hUT.ne_in_rel (perNe_iff.mpr fun n => ?_)⟩
    have h_ln : PerNat (.up .n (.var n)) (.up .n (.var n)) := PerNat.ne (PerNe.var n)
    rcases semRec_type hT hΓ hρ h_ln with ⟨Ax, Ax', R_x, hAx, hAx', hUx⟩
    rcases perTy_iff.mp hUx.readback_ty (n + 1) with ⟨WT, hWT, hWT'⟩
    rcases perNf_iff.mp (hUz.readback_nf hazz') n with ⟨wz, hwz, hwz'⟩
    have h_ln1 : R_x (.up Ax (.var (n + 1))) (.up Ax' (.var (n + 1))) :=
      hUx.ne_in_rel (PerNe.var (n + 1))
    rcases semRec_step_bridge hT hs hΓ hρ h_ln hAx hUx h_ln1 with
      ⟨As, As', bs, bs', R_s, hAs, hAs', hUs, hbs, hbs', hbss'⟩
    rcases perNf_iff.mp (hUs.readback_nf hbss') (n + 2) with ⟨ws, hws, hws'⟩
    rcases perNe_iff.mp he n with ⟨u, hu, hu'⟩
    exact ⟨.elimN WT wz ws u,
      ReadNe.recN hAx hWT hAz hwz hbs hAs hws hu,
      ReadNe.recN hAx' hWT' hAz' hwz' hbs' hAs' hws' hu'⟩

/-! ## One-Sided Substituted Semantic Recursion -/

/-- Type relatedness for one-sided substituted semantic recursion: relates
`⟦T[q(σ)]⟧(ρ, a/x)` to `⟦T'⟧(⟦σ'⟧ρ', a'/x)` in `𝒰_i`. -/
theorem semRecSubst_type {Γ Γ' : Ctx} {T T' : Exp} {σ σ' : Subst} {i : ℕ}
    {R' : Env → Env → Prop} {ρ ρ' ρ_σ' : Env} {a a' : D}
    (hT : SemTermEq (.nat :: Γ) T T' (.ty i))
    (hΓ' : CtxPer Γ' Γ' R') (hσσ' : SemSubstEq Γ' σ σ' Γ)
    (hρ : R' ρ ρ') (haa' : PerNat a a') (hσ' : EvalSubst σ' ρ' ρ_σ') :
    ∃ A A' : D, ∃ R_T : D → D → Prop,
      Eval (T.subst (substQ σ)) (envExt ρ a) A ∧
      Eval T' (envExt ρ_σ' a') A' ∧
      UnivPer i A A' R_T := by
  rcases hT.ctxPer with ⟨R_ΓN, hΓN⟩
  rcases hΓN.ext_tail with ⟨R_Γ, hΓ⟩
  have hNatΓ : SemTermEq Γ .nat .nat (.ty 0) := semTermEq_nat_wf_of_ctxPer hΓ
  have hNatΓ' : SemTermEq Γ' .nat .nat (.ty 0) := semTermEq_nat_wf_of_ctxPer hΓ'
  have hq : SemSubstEq (.nat :: Γ') (substQ σ) (substQ σ') (.nat :: Γ) := by
    simpa [Exp.subst_nat] using semSubstEq_q hσσ' hNatΓ
  rcases CtxPer.ext_of_semTermEq hΓ' hNatΓ' with ⟨R_Γ'N, hΓ'N⟩
  have h_ext : R_Γ'N (envExt ρ a) (envExt ρ' a') := envExt_mem_nat hΓ'N hΓ' hρ haa'
  rcases hT.ty_unpack hΓ'N hq h_ext with
    ⟨_, ρ_q', A₁, A₂, A₃, A₄, R_1, _, hEvq', hA₁, _, hA₃, _, hRelA⟩
  rcases semSubstEq_q_envExt_rel hΓ' hΓ hΓN hσσ'.symm hNatΓ
      (hΓ'.isPer.self_right hρ) hσ'
      (by simpa [Exp.subst_nat] using Eval.n ρ')
      (UnivPer.uNat (i := 0) (RelEquiv.refl PerNat)) (isPer_perNat.self_right haa') with
    ⟨ρ_q1', hEvq1', hRel_q'⟩
  cases hEvq'.det hEvq1'
  rcases hT.self_right.ty_inst_id hΓN hRel_q' with ⟨A₃', A', _, hA₃', hA', hU2⟩
  cases hA₃.det hA₃'
  have hPerU : IsPer (fun X Y => UnivPer i X Y R_1) := isPer_univPer
  exact ⟨A₁, A', R_1, hA₁, hA', (hRelA.r13 hPerU).trans hU2⟩

private theorem semRecSubst_zero_bridge {Γ Γ' : Ctx} {T T' z z' : Exp} {σ σ' : Subst} {i : ℕ}
    {R' : Env → Env → Prop} {ρ ρ' ρ_σ' : Env}
    (hT : SemTermEq (.nat :: Γ) T T' (.ty i))
    (hz : SemTermEq Γ z z' (T.subst (substSingle .ze)))
    (hΓ' : CtxPer Γ' Γ' R') (hσσ' : SemSubstEq Γ' σ σ' Γ)
    (hρ : R' ρ ρ') (hσ' : EvalSubst σ' ρ' ρ_σ') :
    ∃ Az Az' bz bz' : D, ∃ R_z : D → D → Prop,
      Eval (T.subst (substQ σ)) (envExt ρ .ze) Az ∧
      Eval T' (envExt ρ_σ' .ze) Az' ∧
      UnivPer i Az Az' R_z ∧
      Eval (z.subst σ) ρ bz ∧
      Eval z' ρ_σ' bz' ∧
      R_z bz bz' := by
  rcases semRecSubst_type hT hΓ' hσσ' hρ PerNat.ze hσ' with ⟨Az, Az', R_z, hAz, hAz', hUz⟩
  rcases hT.ctxPer with ⟨R_ΓN, hΓN⟩
  rcases hΓN.ext_tail with ⟨R_Γ, hΓ⟩
  rcases hσσ'.inst_id hΓ' hΓ hρ with ⟨ρ_σ, ρ_σ0', hσ, hσ0', _⟩
  cases hσ'.det hσ0'
  rcases semTermEq_iff.mp hz with ⟨jz, hzAt⟩
  rcases semTermEqAt_iff.mp hzAt with ⟨_, _, hBodyz⟩
  rcases hBodyz hΓ' hσσ' hρ with
    ⟨ρ_σ1, ρ_σ1', Tz₁, Tz₂, _, _, bz₁, _, bz₃, _, R_z0,
      hσ1, hσ1', hTz₁, _, _, _, hRelTz, hbz₁, _, hbz₃, _, hRelbz⟩
  cases hσ.det hσ1
  cases hσ'.det hσ1'
  have hb13 : R_z0 bz₁ bz₃ := hRelbz.r13 hRelTz.r12.isPer
  have hρ_self : R' ρ ρ := hΓ'.isPer.self_left hρ
  have hSubZe_σ : SemSubstEq Γ' (substExt σ .ze) (substExt σ .ze) (.nat :: Γ) :=
    semSubstEq_ext_pre hσσ'.self_left (semTermEq_ze_of_ctxPer hΓ)
  rcases hT.self_left.ty_unpack hΓ' hSubZe_σ hρ_self with
    ⟨ρ_e, _, B₁, B_mid, _, _, R_L, hEve, _, hB₁, hB_mid, _, _, hRelL⟩
  cases hEve.det (evalSubst_ext hσ (Eval.ze ρ))
  rw [subst_ze_comm T σ] at hB₁
  cases hTz₁.det hB₁
  rcases substQ_nat_motive_bridge hT.self_left hΓ' hΓ hΓN hσσ' hρ_self hσ PerNat.ze with
    ⟨Az_q, B_mid', R_Q, hAz_q, hB_mid', hUQ⟩
  cases hAz.det hAz_q
  cases hB_mid.det hB_mid'
  have hEq0L : RelEquiv R_z0 R_L := UnivPer.functional hRelTz.r12 hRelL.r12
  have hEqLQ : RelEquiv R_L R_Q := UnivPer.functional hRelL.r12.symm hUQ.symm
  have hEqQz : RelEquiv R_Q R_z := UnivPer.functional hUQ hUz
  exact ⟨Az, Az', bz₁, bz₃, R_z, hAz, hAz', hUz, hbz₁, hbz₃,
    (((hEq0L.trans hEqLQ).trans hEqQz).iff _ _).mp hb13⟩

private theorem semRecSubst_step_bridge {Γ Γ' : Ctx} {T T' s s' : Exp} {σ σ' : Subst} {i : ℕ}
    {R' : Env → Env → Prop} {ρ ρ' ρ_σ' : Env} {a₀ a₀' b₀ b₀' A₀ A₀' : D}
    {R_0 : D → D → Prop}
    (hT : SemTermEq (.nat :: Γ) T T' (.ty i))
    (hs : SemTermEq (T :: .nat :: Γ) s s' (T.subst recStepMotiveSubst))
    (hΓ' : CtxPer Γ' Γ' R') (hσσ' : SemSubstEq Γ' σ σ' Γ)
    (hρ : R' ρ ρ') (hσ' : EvalSubst σ' ρ' ρ_σ')
    (ha₀ : PerNat a₀ a₀')
    (hA₀ : Eval (T.subst (substQ σ)) (envExt ρ a₀) A₀)
    (hU₀ : UnivPer i A₀ A₀' R_0) (hb₀ : R_0 b₀ b₀') :
    ∃ As As' bs bs' : D, ∃ R_s : D → D → Prop,
      Eval (T.subst (substQ σ)) (envExt ρ (.su a₀)) As ∧
      Eval T' (envExt ρ_σ' (.su a₀')) As' ∧
      UnivPer i As As' R_s ∧
      Eval (s.subst (substQ (substQ σ))) (envExt (envExt ρ a₀) b₀) bs ∧
      Eval s' (envExt (envExt ρ_σ' a₀') b₀') bs' ∧
      R_s bs bs' := by
  rcases semRecSubst_type hT hΓ' hσσ' hρ (PerNat.su ha₀) hσ' with
    ⟨As, As', R_s, hAs, hAs', hUs⟩
  rcases hT.ctxPer with ⟨R_ΓN, hΓN⟩
  rcases hΓN.ext_tail with ⟨R_Γ, hΓ⟩
  rcases hs.ctxPer with ⟨R_ΓNT, hΓNT⟩
  rcases hσσ'.inst_id hΓ' hΓ hρ with ⟨ρ_σ, ρ_σ0', hσ, hσ0', _⟩
  cases hσ'.det hσ0'
  have hNatΓ : SemTermEq Γ .nat .nat (.ty 0) := semTermEq_nat_wf_of_ctxPer hΓ
  have hq : SemSubstEq (.nat :: Γ') (substQ σ) (substQ σ') (.nat :: Γ) := by
    simpa [Exp.subst_nat] using semSubstEq_q hσσ' hNatΓ
  have hq2 : SemSubstEq (T.subst (substQ σ) :: .nat :: Γ')
      (substQ (substQ σ)) (substQ (substQ σ')) (T :: .nat :: Γ) :=
    semSubstEq_q hq hT.self_left
  have ⟨R_Γ'N, _, hΓ'N, _, _⟩ := semSubstEq_iff.mp hq
  have ⟨R_Γ'NT, _, hΓ'NT, _, _⟩ := semSubstEq_iff.mp hq2
  have h_ext1 : R_Γ'N (envExt ρ a₀) (envExt ρ' a₀') := envExt_mem_nat hΓ'N hΓ' hρ ha₀
  have h_ext2 : R_Γ'NT (envExt (envExt ρ a₀) b₀) (envExt (envExt ρ' a₀') b₀') :=
    hΓ'NT.envExt_mem_of_eval hΓ'N h_ext1 hA₀ hU₀ hb₀
  rcases semTermEq_iff.mp hs with ⟨js, hsAt⟩
  rcases semTermEqAt_iff.mp hsAt with ⟨_, _, hBodys⟩
  have hs_at : SemTermEqAt js (T :: .nat :: Γ) s s' (T.subst recStepMotiveSubst) :=
    semTermEqAt_iff.mpr ⟨R_ΓNT, hΓNT, hBodys⟩
  rcases hBodys hΓ'NT hq2 h_ext2 with
    ⟨_, ρ_q2', Ts₁, Ts₂, Ts₃, _, bs₁, _, bs₃, _, R_s0,
      _, hEvq2', hTs₁, _, hTs₃, _, hRelTs, hbs₁, _, hbs₃, _, hRelbs⟩
  -- Bridge `ρ_q2'` to `envExt (envExt ρ_σ' a₀') b₀'` in `R_ΓNT`
  rcases semSubstEq_q_envExt_rel hΓ' hΓ hΓN hσσ'.symm hNatΓ
      (hΓ'.isPer.self_right hρ) hσ'
      (by simpa [Exp.subst_nat] using Eval.n ρ')
      (UnivPer.uNat (i := 0) (RelEquiv.refl PerNat)) (isPer_perNat.self_right ha₀) with
    ⟨ρ_q1', hEvq1', hRel_q1'⟩
  rcases hT.self_left.ty_unpack hΓ'N hq h_ext1 with
    ⟨_, ρ_q1_b, B₁_x, B₂_x, B₃_x, B₄_x, R_x0,
      _, hEvq1_b, hB₁_x, _, hB₃_x, hB₄_x, hRelBx⟩
  cases hEvq1'.det hEvq1_b
  cases hA₀.det hB₁_x
  have hEq_0_x0 : RelEquiv R_0 R_x0 := UnivPer.functional hU₀ hRelBx.r12
  have hb₀'_x0 : R_x0 b₀' b₀' :=
    hRelBx.r12.isPer.self_right ((hEq_0_x0.iff _ _).mp hb₀)
  have hPerUx0 : IsPer (fun X Y => UnivPer i X Y R_x0) := isPer_univPer
  rcases semSubstEq_q_envExt_rel hΓ'N hΓN hΓNT hq.symm hT.self_left
      (hΓ'N.isPer.self_right h_ext1) hEvq1' hB₄_x (hRelBx.r43 hPerUx0) hb₀'_x0 with
    ⟨ρ_q2_a, hEvq2_a, hRel_q2_mid⟩
  cases hEvq2'.det hEvq2_a
  rcases hT.self_left.ty_inst_id hΓN hRel_q1' with ⟨C₁_x, C₂_x, R_x1, hC₁_x, _, hUx1⟩
  cases hB₃_x.det hC₁_x
  have hEq_x0_x1 : RelEquiv R_x0 R_x1 := UnivPer.functional hRelBx.r23.symm hUx1
  have hRel_q1_ext : R_ΓNT (envExt ρ_q1' b₀') (envExt (envExt ρ_σ' a₀') b₀') :=
    hΓNT.envExt_mem_of_eval hΓN hRel_q1' hB₃_x hUx1 ((hEq_x0_x1.iff _ _).mp hb₀'_x0)
  have hRel_q2' : R_ΓNT ρ_q2' (envExt (envExt ρ_σ' a₀') b₀') :=
    hΓNT.isPer.trans hRel_q2_mid hRel_q1_ext
  rcases hs_at.self_right.inst_id hΓNT hRel_q2' with
    ⟨Ts₃', _, bs₃', bs', R_sr, hTs₃', _, hUsr, hbs₃', hbs', hbs_r⟩
  cases hTs₃.det hTs₃'
  cases hbs₃.det hbs₃'
  have hEq_sr_s0 : RelEquiv R_sr R_s0 := UnivPer.functional hUsr hRelTs.r23.symm
  have hb1_bs' : R_s0 bs₁ bs' :=
    hRelTs.r12.isPer.trans (hRelbs.r13 hRelTs.r12.isPer) ((hEq_sr_s0.iff _ _).mp hbs_r)
  -- Bridges B1 + B2 + B3 (`R_s0 ⇔ R_s`)
  let ψ₂ : Wk := wkComp wkShift wkShift
  let τ : Subst := substExt (substWk σ ψ₂) (.su (.var 1))
  have hψ₂ : SemWk (T.subst (substQ σ) :: .nat :: Γ') ψ₂ Γ' :=
    semWk_comp (semWk_shift hΓ'NT) (semWk_shift hΓ'N)
  have hτ : SemSubstEq (T.subst (substQ σ) :: .nat :: Γ') τ τ (.nat :: Γ) :=
    semSubstEq_ext (hσσ'.self_left.wk hψ₂) hNatΓ
      (semTermEq_su (semTermEq_var1_nat_of_ctxPer hΓ'NT))
  have h_ext2_self : R_Γ'NT (envExt (envExt ρ a₀) b₀) (envExt (envExt ρ a₀) b₀) :=
    hΓ'NT.isPer.self_left h_ext2
  rcases hT.self_left.ty_unpack hΓ'NT hτ h_ext2_self with
    ⟨ρ_τ, _, B₁_2, B₂_2, _, _, R_B2, hEvτ, _, hB₁_2, hB₂_2, _, _, hRelB2⟩
  rw [← subst_step_collapse T σ] at hB₁_2
  cases hTs₁.det hB₁_2
  rcases semSubstEq_iff.mp hσσ'.self_left with ⟨_, R_Γ0, _, hΓ0, hBodyσ0⟩
  rcases hBodyσ0 hΓ'NT hψ₂ h_ext2_self with ⟨υ₁, υ₂, _, _, hυ1, hυ2, _, _, hRelυ⟩
  have hυ2_eq : EvalSubst σ ρ υ₂ := by
    simpa [ψ₂, evalWk_comp, evalWk_shift, envDrop_envExt] using hυ2
  cases hυ2_eq.det hσ
  cases hEvτ.det (evalSubst_ext hυ1 (Eval.su (Eval.var 1 (envExt (envExt ρ a₀) b₀))))
  have hRel_υ1 : R_Γ υ₁ ρ_σ := ((CtxPer.functional hΓ0 hΓ).iff _ _).mp hRelυ.r12
  have ha₀_self : PerNat (.su a₀) (.su a₀) := PerNat.su (isPer_perNat.self_left ha₀)
  have hRel_ρτ : R_ΓN (envExt υ₁ (.su a₀)) (envExt ρ_σ (.su a₀)) :=
    envExt_mem_nat hΓN hΓ hRel_υ1 ha₀_self
  rcases hT.self_left.ty_inst_id hΓN hRel_ρτ with ⟨B₂_2', B_mid, _, hB₂_2', hB_mid, hU_mid⟩
  cases hB₂_2.det hB₂_2'
  have hUB2_mid : UnivPer i Ts₁ B_mid R_B2 := hRelB2.r12.trans hU_mid
  rcases substQ_nat_motive_bridge hT.self_left hΓ' hΓ hΓN hσσ'
      (hΓ'.isPer.self_left hρ) hσ ha₀_self with
    ⟨As_q, B_mid', R_B3, hAs_q, hB_mid', hUB3_mid⟩
  cases hAs.det hAs_q
  cases hB_mid.det hB_mid'
  have hEq_s0_B2 : RelEquiv R_s0 R_B2 := UnivPer.functional hRelTs.r12 hUB2_mid
  have hEq_B2_B3 : RelEquiv R_B2 R_B3 := UnivPer.functional hUB2_mid.symm hUB3_mid.symm
  have hEq_B3_s : RelEquiv R_B3 R_s := UnivPer.functional hUB3_mid hUs
  exact ⟨As, As', bs₁, bs', R_s, hAs, hAs', hUs, hbs₁, hbs',
    (((hEq_s0_B2.trans hEq_B2_B3).trans hEq_B3_s).iff _ _).mp hb1_bs'⟩

/-- One-sided substituted semantic recursion: given `Γ, x : Nat ⊨ T ≈ T' : Ty_i`,
`Γ ⊨ z ≈ z' : T[ze/x]`, `Γ, x : Nat, y : T ⊨ s ≈ s' : T[⇑ ∘ ⇑, su(x_1)/x]`,
`Γ' ⊨ σ ≈ σ' : Γ`, `ρ ≈ ρ' ∈ R'`, `a ≈ a' ∈ Nat`, and `⟦σ'⟧ρ' ↘ ρ_σ'`,
`rec(a, T[q(σ)], z[σ], s[q^2(σ)], ρ)` and `rec(a', T', z', s', ρ_σ')` terminate at domain
values related in the PER `R_T` governed by `⟦T[q(σ)]⟧(ρ, a/x) ≈ ⟦T'⟧(ρ_σ', a'/x) ∈ 𝒰_i ↘ R_T`. -/
theorem semRecSubst {Γ Γ' : Ctx} {T T' z z' s s' : Exp} {σ σ' : Subst} {i : ℕ}
    {R' : Env → Env → Prop} {ρ ρ' ρ_σ' : Env} {a a' : D}
    (hT : SemTermEq (.nat :: Γ) T T' (.ty i))
    (hz : SemTermEq Γ z z' (T.subst (substSingle .ze)))
    (hs : SemTermEq (T :: .nat :: Γ) s s' (T.subst recStepMotiveSubst))
    (hΓ' : CtxPer Γ' Γ' R') (hσσ' : SemSubstEq Γ' σ σ' Γ)
    (hρ : R' ρ ρ') (haa' : PerNat a a') (hσ' : EvalSubst σ' ρ' ρ_σ') :
    ∃ A A' : D, ∃ R_T : D → D → Prop, ∃ b b' : D,
      Eval (T.subst (substQ σ)) (envExt ρ a) A ∧
      Eval T' (envExt ρ_σ' a') A' ∧
      UnivPer i A A' R_T ∧
      EvalRec a (T.subst (substQ σ)) (z.subst σ) (s.subst (substQ (substQ σ))) ρ b ∧
      EvalRec a' T' z' s' ρ_σ' b' ∧
      R_T b b' := by
  induction haa' with
  | ze =>
    rcases semRecSubst_zero_bridge hT hz hΓ' hσσ' hρ hσ' with
      ⟨Az, Az', bz, bz', R_z, hAz, hAz', hUz, hbz, hbz', hbzz'⟩
    exact ⟨Az, Az', R_z, bz, bz', hAz, hAz', hUz,
      EvalRec.ze _ _ hbz, EvalRec.ze _ _ hbz', hbzz'⟩
  | su ha₀ ih =>
    rcases ih with ⟨A₀, A₀', R_0, b₀, b₀', hA₀, _, hU₀, hrec₀, hrec₀', hb₀⟩
    rcases semRecSubst_step_bridge hT hs hΓ' hσσ' hρ hσ' ha₀ hA₀ hU₀ hb₀ with
      ⟨As, As', bs, bs', R_s, hAs, hAs', hUs, hbs, hbs', hbss'⟩
    exact ⟨As, As', R_s, bs, bs', hAs, hAs', hUs,
      EvalRec.su hrec₀ hbs, EvalRec.su hrec₀' hbs', hbss'⟩
  | @ne e e' he =>
    rcases semRecSubst_type hT hΓ' hσσ' hρ (PerNat.ne he) hσ' with
      ⟨A, A', R_T, hA, hA', hUT⟩
    rcases semRecSubst_zero_bridge hT hz hΓ' hσσ' hρ hσ' with
      ⟨Az, Az', az, az', R_z, hAz, hAz', hUz, haz, haz', hazz'⟩
    refine ⟨A, A', R_T,
      .up A (.recN (T.subst (substQ σ)) az (s.subst (substQ (substQ σ))) ρ e),
      .up A' (.recN T' az' s' ρ_σ' e'),
      hA, hA', hUT, EvalRec.ne _ haz hA, EvalRec.ne _ haz' hA',
      hUT.ne_in_rel (perNe_iff.mpr fun n => ?_)⟩
    have h_ln : PerNat (.up .n (.var n)) (.up .n (.var n)) := PerNat.ne (PerNe.var n)
    rcases semRecSubst_type hT hΓ' hσσ' hρ h_ln hσ' with
      ⟨Ax, Ax', R_x, hAx, hAx', hUx⟩
    rcases perTy_iff.mp hUx.readback_ty (n + 1) with ⟨WT, hWT, hWT'⟩
    rcases perNf_iff.mp (hUz.readback_nf hazz') n with ⟨wz, hwz, hwz'⟩
    have h_ln1 : R_x (.up Ax (.var (n + 1))) (.up Ax' (.var (n + 1))) :=
      hUx.ne_in_rel (PerNe.var (n + 1))
    rcases semRecSubst_step_bridge hT hs hΓ' hσσ' hρ hσ' h_ln hAx hUx h_ln1 with
      ⟨As, As', bs, bs', R_s, hAs, hAs', hUs, hbs, hbs', hbss'⟩
    rcases perNf_iff.mp (hUs.readback_nf hbss') (n + 2) with ⟨ws, hws, hws'⟩
    rcases perNe_iff.mp he n with ⟨u, hu, hu'⟩
    exact ⟨.elimN WT wz ws u,
      ReadNe.recN hAx hWT hAz hwz hbs hAs hws hu,
      ReadNe.recN hAx' hWT' hAz' hwz' hbs' hAs' hws' hu'⟩

end Papers.arxiv_2610_21131
