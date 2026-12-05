module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jason Z. S. Hu, "Normalization by Evaluation with Substitutions as Operations",
arXiv:2610.21131 (v1), https://arxiv.org/abs/2610.21131v1. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2610_21131.CompletenessRules

/-!
# Semantic Computation Rules and Semantic Subtyping Rules

This module formalizes Sections 6.16–6.17 (`sec_comp.tex:4915–5252, 5506–5855`, except
`\label{lem:fund-rec-su}` which resides in `CompletenessComp.lean`) of Jason Z. S. Hu,
*"Normalization by Evaluation with Substitutions as Operations"* (`arXiv:2610.21131v1`),
under standard Lean axioms. The same-motive `Rec-Cong` system and counterexample reside in
`SameMotiveReduction.lean` and `SameMotiveCounterexample.lean`.

## Main declarations

* `semTermEq_beta`, `semTermEq_eta`, `semTermEq_rec_ze`: semantic `Π-β`, `Π-η`, and `N-β-Ze`
  computation rules.
* `semSubtyJudge_univ`, `semSubtyJudge_pi`, `semSubtyJudge_trans`, `semSubtyJudge_eq`: semantic
  universe, `Π`-type, transitivity, and equality subtyping rules.

## Source correspondence

* Semantic computation rules (`\label{sec:comp:sem-comp}`, `sec_comp.tex:4915–5252`):
  `\label{lem:fund-beta}` (`semTermEq_beta`),
  `\label{lem:fund-eta}` (`semTermEq_eta`),
  `\label{lem:fund-rec-ze}` (`semTermEq_rec_ze`, generalized to require only the zero-branch
  premise).
* Semantic subtyping rules (`\label{sec:comp:sem-subty-rules}`, `sec_comp.tex:5506–5855`):
  `\label{lem:fund-sub-univ}` (`semSubtyJudge_univ`),
  `\label{lem:fund-sub-pi}` (`semSubtyJudge_pi`),
  `\label{lem:fund-sub-trans}` (`semSubtyJudge_trans`),
  `\label{lem:fund-sub-eq}` (`semSubtyJudge_eq`).

## Formalization Notes

None. (See `SameMotiveCounterexample.lean` for the same-motive `Rec-Cong` counterexample.)
-/

public section

namespace Papers.arxiv_2610_21131

/-! ## Part A: Semantic Computation Rules -/

/-- Semantic `Π-β` computation rule:
if `Γ ⊨ S ≈ S : Ty_i`, `Γ, x : S ⊨ T ≈ T : Ty_i`, `Γ, x : S ⊨ t ≈ t : T`, and
`Γ ⊨ s ≈ s : S`, then `Γ ⊨ (λ x. t) s ≈ t[s/x] : T[s/x]`. -/
theorem semTermEq_beta {Γ : Ctx} {S T t s : Exp} {i : ℕ}
    (hS : SemTermEq Γ S S (.ty i))
    (hT : SemTermEq (S :: Γ) T T (.ty i))
    (ht : SemTermEq (S :: Γ) t t T)
    (hs : SemTermEq Γ s s S) :
    SemTermEq Γ (.app (.lam t) s) (t.subst (substSingle s)) (T.subst (substSingle s)) := by
  rcases hS.ctxPer with ⟨R_Γ, hΓ⟩
  rcases hT.ctxPer with ⟨R_ΓS, hΓS⟩
  rcases semTermEq_iff.mp ht with ⟨jt, htAt⟩
  rcases semTermEqAt_iff.mp htAt with ⟨_, _, hBodyt⟩
  let k := max i jt
  have hjt_k : jt ≤ k := Nat.le_max_right i jt
  have ht_k0 : SemTermEqAt k (S :: Γ) t t T :=
    SemTermEqAt.cumul (semTermEqAt_iff.mpr ⟨R_ΓS, hΓS, hBodyt⟩) hjt_k
  have ht_k := ht_k0
  rcases semTermEqAt_iff.mp ht_k with ⟨_, _, hBodytk⟩
  have hSubSingle : SemSubstEq Γ (substSingle s) (substSingle s) (S :: Γ) := by
    have hRaw := semSubstEq_ext_pre (semSubstEq_id hΓ) hs
    have hEq : substExt substId (s.subst substId) = substSingle s := by
      rw [s.subst_id]; simpa using (substComp_substQ_substSingle substId s).symm
    rwa [hEq] at hRaw
  refine semTermEq_iff.mpr
    ⟨k, semTermEqAt_iff.mpr ⟨R_Γ, hΓ, fun {Γ' R' σ σ' ρ ρ'} hΓ' hσσ' hρρ' => ?_⟩⟩
  rcases hσσ'.inst_id hΓ' hΓ hρρ' with ⟨ρ_σ, ρ_σ', hσ, hσ', hRel_ρσ⟩
  rcases hS.ty_unpack hΓ' hσσ' hρρ' with
    ⟨ρ_σ0, ρ_σ0', A₁, A₂, _, _, R_I, hσ0, hσ0', hA₁, hA₂, _, _, hRelA⟩
  cases hσ.det hσ0; cases hσ'.det hσ0'
  have hs_copy := hs
  rcases semTermEq_iff.mp hs_copy with ⟨_, hsAt⟩
  rcases semTermEqAt_iff.mp hsAt with ⟨_, _, hBodys⟩
  rcases hBodys hΓ' hσσ' hρρ' with
    ⟨ρ_σs, ρ_σs', A₁', _, _, _, a₁, a₂, a₃, a₄, R_S',
      hσs, hσs', hA₁', _, _, _, hRelA', ha₁, ha₂, ha₃, ha₄, hRela_raw⟩
  cases hσ.det hσs; cases hσ'.det hσs'; cases hA₁.det hA₁'
  have hRela : RelFour R_I a₁ a₂ a₃ a₄ :=
    hRela_raw.of_relEquiv (UnivPer.functional hRelA'.r12 hRelA.r12)
  have hSubA : SemSubstEq Γ' (substExt σ (s.subst σ)) (substExt σ' (s.subst σ')) (S :: Γ) :=
    semSubstEq_ext_pre hσσ' hs
  rcases hBodytk hΓ' hSubA hρρ' with
    ⟨τ_A1, τ_A2, D₁, M_A2, _, D₄, _, m_A2, _, c₄, R_D,
      hτA1, hτA2, hD₁, hMA2, _, hD₄, hRelDA, _, hm_A2, _, hc₄, hRelmA⟩
  cases hτA1.det (evalSubst_ext hσ ha₁); cases hτA2.det (evalSubst_ext hσ' ha₄)
  rw [← T.subst_substQ_substSingle σ (s.subst σ), T.subst_ext_comm σ s] at hD₁
  rw [← T.subst_substQ_substSingle σ' (s.subst σ'), T.subst_ext_comm σ' s] at hD₄
  rw [← t.subst_substQ_substSingle σ' (s.subst σ'), t.subst_ext_comm σ' s] at hc₄
  rcases hBodytk hΓ hSubSingle hRel_ρσ with
    ⟨τ_B1, τ_B2, D₂, M_B2, M_B3, D₃, _, c₂, _, c₃, R_B,
      hτB1, hτB2, hD₂, hMB2, _, hD₃, hRelDB, _, hc₂, _, hc₃, hRelmB⟩
  cases hτB1.det (evalSubst_single ha₂); cases hτB2.det (evalSubst_single ha₃)
  have hExt12 : R_ΓS (envExt ρ_σ a₁) (envExt ρ_σ a₂) :=
    hΓS.envExt_mem_of_eval hΓ (hΓ.isPer.self_left hRel_ρσ) hA₂ hRelA.r23 hRela.r12
  rcases ht_k0.inst_id hΓS hExt12 with
    ⟨M_A2', M_B2', m_A2', c₂', R_br, hMA2', hMB2', hUbr, hm_A2', hc₂', hm_A2_c2⟩
  cases hMA2.det hMA2'; cases hMB2.det hMB2'; cases hm_A2.det hm_A2'; cases hc₂.det hc₂'
  have hPerUD : IsPer (fun X Y => UnivPer k X Y R_D) := isPer_univPer
  have hPerUB : IsPer (fun X Y => UnivPer k X Y R_B) := isPer_univPer
  have hU_D1_MB2 : UnivPer k D₁ M_B2 R_D := hRelDA.r12.trans hUbr
  have hEqBD : RelEquiv R_B R_D := UnivPer.functional (hRelDB.r21 hPerUB) hU_D1_MB2.symm
  have hRelDB' : RelFour (fun X Y => UnivPer k X Y R_D) D₂ M_B2 M_B3 D₃ :=
    hRelDB.univPer_relEquiv hEqBD
  have hU_MB2_D2 : UnivPer k M_B2 D₂ R_D := hRelDB'.r21 hPerUD
  have hD12 : UnivPer k D₁ D₂ R_D := hU_D1_MB2.trans hU_MB2_D2
  have hD23 : UnivPer k D₂ D₃ R_D := hRelDB'.r14 hPerUD
  have hD34 : UnivPer k D₃ D₄ R_D :=
    hPerUD.trans (hPerUD.symm hD23) (hPerUD.trans (hPerUD.symm hD12) (hRelDA.r14 hPerUD))
  have hq : SemSubstEq (S.subst σ :: Γ') (substQ σ) (substQ σ) (S :: Γ) :=
    semSubstEq_q hσσ'.self_left hS
  rcases CtxPer.ext_subst_of_semTermEq hΓ' hσσ'.self_left hS with ⟨R_Γ'S, hΓ'S⟩
  have h_ext_a1 : R_Γ'S (envExt ρ a₁) (envExt ρ a₁) :=
    hΓ'S.envExt_mem_of_eval hΓ' (hΓ'.isPer.self_left hρρ') hA₁ hRelA.r12
      (hRelA.r12.isPer.self_left hRela.r12)
  rcases semSubstEq_q_envExt_rel hΓ' hΓ hΓS hσσ' hS (hΓ'.isPer.self_left hρρ')
      hσ hA₁ hRelA.r12 hRela.r12 with ⟨ρ_q1, hEvq1, hRel_q1⟩
  rcases ht_k0.inst_id hΓS hRel_q1 with
    ⟨B_q1, M_B2_q, c_q1, c₂_q, R_Bq1, hB_q1, hMB2_q, hUBq1, hc_q1, hc₂_q, hc_q1_2⟩
  rcases hBodytk hΓ'S hq h_ext_a1 with
    ⟨ρ_q, _, _, B_q, _, _, c₁, c_q, _, _, R_Bq,
      hEvq, _, _, hB_q, _, _, hRelBq, hc₁, hc_q, _, _, hRelcq⟩
  cases hEvq.det hEvq1; cases hB_q.det hB_q1; cases hc_q.det hc_q1
  cases hMB2.det hMB2_q; cases hc₂.det hc₂_q
  have hPerD : IsPer R_D := hRelDA.r12.isPer
  have hEqBq1_D : RelEquiv R_Bq1 R_D := UnivPer.functional hUBq1.symm hU_MB2_D2
  have hEqBq_Bq1 : RelEquiv R_Bq R_Bq1 := UnivPer.functional hRelBq.r12.symm hUBq1
  have hc12 : R_D c₁ c₂ :=
    hPerD.trans (((hEqBq_Bq1.trans hEqBq1_D).iff _ _).mp hRelcq.r12)
      ((hEqBq1_D.iff _ _).mp hc_q1_2)
  have hc23 : R_D c₂ c₃ := (hEqBD.iff _ _).mp (hRelmB.r24 hRelDB.r12.isPer)
  have hEqBr_D : RelEquiv R_br R_D := UnivPer.functional hUbr hRelDA.r12.symm
  have hc24 : R_D c₂ c₄ :=
    hPerD.trans (hPerD.symm ((hEqBr_D.iff _ _).mp hm_A2_c2)) (hRelmA.r24 hPerD)
  have hc34 : R_D c₃ c₄ := hPerD.trans (hPerD.symm hc23) hc24
  refine ⟨ρ_σ, ρ_σ', D₁, D₂, D₃, D₄, c₁, c₂, c₃, c₄, R_D,
    hσ, hσ', hD₁, hD₂, hD₃, hD₄, relFour_iff.mpr ⟨hD12, hD23, hD34⟩,
    ?_, Eval.app (Eval.lam t ρ_σ) ha₂ (EvalApp.lam hc₂), hc₃, hc₄,
    relFour_iff.mpr ⟨hc12, hc23, hc34⟩⟩
  simpa [Exp.subst_app, Exp.subst_lam] using
    Eval.app (Eval.lam (t.subst (substQ σ)) ρ) ha₁ (EvalApp.lam hc₁)

/-- Semantic `Π-η` computation rule:
if `Γ ⊨ S ≈ S : Ty_i`, `Γ, x : S ⊨ T ≈ T : Ty_i`, and `Γ ⊨ t ≈ t : Π(x:S). T`,
then `Γ ⊨ t ≈ λ x. (t[⇑] x) : Π(x:S). T`. -/
theorem semTermEq_eta {Γ : Ctx} {S T t : Exp} {i : ℕ}
    (hS : SemTermEq Γ S S (.ty i))
    (hT : SemTermEq (S :: Γ) T T (.ty i))
    (ht : SemTermEq Γ t t (.pi S T)) :
    SemTermEq Γ t (.lam (.app (t.wk wkShift) (.var 0))) (.pi S T) := by
  rcases hS.ctxPer with ⟨R_Γ, hΓ⟩
  rcases hT.ctxPer with ⟨R_ΓS, hΓS⟩
  rcases semTermEq_iff.mp ht with ⟨jt, htAt⟩
  rcases semTermEqAt_iff.mp htAt with ⟨_, _, hBodyt⟩
  let k := max i jt
  have hi_k : i ≤ k := Nat.le_max_left i jt
  have hjt_k : jt ≤ k := Nat.le_max_right i jt
  have hS_k : SemTermEq Γ S S (.ty k) := hS.ty_cumul hi_k
  have ht_k0 : SemTermEqAt k Γ t t (.pi S T) :=
    SemTermEqAt.cumul (semTermEqAt_iff.mpr ⟨R_Γ, hΓ, hBodyt⟩) hjt_k
  have ht_k := ht_k0
  rcases semTermEqAt_iff.mp ht_k with ⟨_, _, hBodytk⟩
  refine semTermEq_iff.mpr
    ⟨k, semTermEqAt_iff.mpr ⟨R_Γ, hΓ, fun {Γ' R' σ σ' ρ ρ'} hΓ' hσσ' hρρ' => ?_⟩⟩
  rcases hσσ'.inst_id hΓ' hΓ hρρ' with ⟨ρ_σ, ρ_σ', hσ, hσ', hRel_ρσ⟩
  rcases hS_k.ty_unpack hΓ' hσσ' hρρ' with
    ⟨ρ_σ0, ρ_σ0', A₁, A₂, A₃, A₄, R_I, hσ0, hσ0', hA₁, hA₂, hA₃, hA₄, hRelA⟩
  cases hσ.det hσ0; cases hσ'.det hσ0'
  rcases hBodytk hΓ' hσσ' hρρ' with
    ⟨ρ_σt, ρ_σt', P₁, P₂, P₃, P₄, f₁, f₂, f₃, _, R_Pi,
      hσt, hσt', hP₁, hP₂, hP₃, hP₄, hRelP, hf₁, hf₂, hf₃, _, hRelf⟩
  cases hσ.det hσt; cases hσ'.det hσt'
  have hEqP3 : P₃ = .pi A₃ T ρ_σ' := hP₃.det (Eval.pi T hA₃)
  have hEqP4 : P₄ = .pi A₄ (T.subst (substQ σ')) ρ' :=
    hP₄.det (by simpa [Exp.subst_pi] using Eval.pi (T.subst (substQ σ')) hA₄)
  have hPerUI : IsPer (fun X Y => UnivPer k X Y R_I) := isPer_univPer
  have hPerUP : IsPer (fun X Y => UnivPer k X Y R_Pi) := isPer_univPer
  have hPerPi : IsPer R_Pi := hRelP.r12.isPer
  have hA33 : UnivPer k A₃ A₃ R_I := hRelA.r33 hPerUI
  have hA44 : UnivPer k A₄ A₄ R_I := hRelA.r44 hPerUI
  have hPi33 : UnivPer k (.pi A₃ T ρ_σ') (.pi A₃ T ρ_σ') R_Pi := by
    rw [← hEqP3]; exact hRelP.r33 hPerUP
  have hPi34 : UnivPer k (.pi A₃ T ρ_σ') (.pi A₄ (T.subst (substQ σ')) ρ') R_Pi := by
    rw [← hEqP3, ← hEqP4]; exact hRelP.r34
  let g₃ : D := .lam (.app (t.wk wkShift) (.var 0)) ρ_σ'
  let g₄ : D := .lam (.app ((t.wk wkShift).subst (substQ σ')) (.var 0)) ρ'
  have hf3_g3 : R_Pi f₃ g₃ := by
    refine hPi33.pi_mem_of_eval hA33 (fun {a a'} haa' => ?_)
    have ha' : R_I a' a' := hRelA.r12.isPer.self_right haa'
    have h_ext3 : R_ΓS (envExt ρ_σ' a') (envExt ρ_σ' a') :=
      hΓS.envExt_mem_of_eval hΓ (hΓ.isPer.self_right hRel_ρσ) hA₃ hA33 ha'
    rcases hBodytk hΓS (semSubstEq_shift hΓS) h_ext3 with
      ⟨τ, _, _, P₃', _, _, f_wk, f₃', _, _, R_Pi',
        hτ, _, _, hP₃', _, _, hRelP', hfwk, hf₃', _, _, hRelf'⟩
    cases hτ.det (evalSubst_shift ρ_σ' a'); cases hP₃.det hP₃'; cases hf₃.det hf₃'
    rw [← t.wk_eq_subst_wkToSubst wkShift] at hfwk
    have hEqPi' : RelEquiv R_Pi' R_Pi := UnivPer.functional hRelP'.r12.symm hRelP.r34
    have hf3_fwk : R_Pi f₃ f_wk := hPerPi.symm ((hEqPi'.iff _ _).mp hRelf'.r12)
    rcases hPi33.pi_app_elim hA33 hf3_fwk haa' with
      ⟨B, B', R_O, c, c', hB, hB', hUO, hc, hc', hcc'⟩
    exact ⟨B, B', R_O, c, c', hB, hB', hUO, hc,
      EvalApp.lam (Eval.app hfwk (Eval.var 0 (envExt ρ_σ' a')) hc'), hcc'⟩
  have hf3_g4 : R_Pi f₃ g₄ := by
    rcases CtxPer.ext_subst_of_semTermEq hΓ' hσσ'.self_right hS_k with ⟨R_Γ'S, hΓ'S⟩
    have h_shift' : SemWk (S.subst σ' :: Γ') wkShift Γ' := semWk_shift hΓ'S
    have hSubWk :
        SemSubstEq (S.subst σ' :: Γ') (substWk σ' wkShift) (substWk σ' wkShift) Γ :=
      hσσ'.self_right.wk h_shift'
    refine hPi34.pi_mem_of_eval hRelA.r34 (fun {a a'} haa' => ?_)
    have ha' : R_I a' a' := hRelA.r12.isPer.self_right haa'
    have h_ext4 : R_Γ'S (envExt ρ' a') (envExt ρ' a') :=
      hΓ'S.envExt_mem_of_eval hΓ' (hΓ'.isPer.self_right hρρ') hA₄ hA44 ha'
    have hσ'_refl := hσσ'.self_right
    rcases semSubstEq_iff.mp hσ'_refl with ⟨_, R_Γ0, _, hΓ0, hBodyσ'⟩
    rcases hBodyσ' hΓ'S h_shift' h_ext4 with ⟨τ₁, τ₂, _, _, hτ1, hτ2, _, _, hRelτ⟩
    rw [evalWk_shift, envDrop_envExt] at hτ2; cases hτ2.det hσ'
    have h_τ1_ρσ' : R_Γ τ₁ ρ_σ' := ((CtxPer.functional hΓ0 hΓ).iff _ _).mp hRelτ.r12
    rcases hBodytk hΓ'S hSubWk h_ext4 with
      ⟨τ₁', _, _, P_τ1, _, _, f_wk4, f_τ1, _, _, R_Pi_wk,
        hτ1', _, _, hP_τ1, _, _, hRelP_wk, hfwk4, hf_τ1, _, _, hRelf_wk⟩
    cases hτ1.det hτ1'
    rw [← t.subst_wk σ' wkShift, ← t.wk_shift_subst_q σ'] at hfwk4
    rcases ht_k0.inst_id hΓ h_τ1_ρσ' with
      ⟨P_τ1', P₃', f_τ1', f₃', R_Pi_br, hP_τ1', hP₃', hUP_br, hf_τ1', hf₃', hf_br⟩
    cases hP_τ1.det hP_τ1'; cases hP₃.det hP₃'; cases hf_τ1.det hf_τ1'; cases hf₃.det hf₃'
    have hEq_wk_br : RelEquiv R_Pi_wk R_Pi_br := UnivPer.functional hRelP_wk.r12.symm hUP_br
    have hEq_br_Pi : RelEquiv R_Pi_br R_Pi := UnivPer.functional hUP_br.symm hRelP.r34
    have hf3_fwk4 : R_Pi f₃ f_wk4 := hPerPi.symm
      (hPerPi.trans (((hEq_wk_br.trans hEq_br_Pi).iff _ _).mp hRelf_wk.r12)
        ((hEq_br_Pi.iff _ _).mp hf_br))
    rcases hPi33.pi_app_elim hA33 hf3_fwk4 haa' with
      ⟨B, _, R_O, c, c', hB, _, hUO, hc, hc', hcc'⟩
    rcases hPi34.pi_app_elim hRelA.r34 hRelf.r34 haa' with
      ⟨B_34, B₄', R_O34, _, _, hB_34, hB4', hUO34, _, _, _⟩
    cases hB.det hB_34
    have hEqO : RelEquiv R_O R_O34 := UnivPer.functional hUO hUO34
    exact ⟨B, B₄', R_O34, c, c', hB, hB4', hUO34, hc,
      EvalApp.lam (Eval.app hfwk4 (Eval.var 0 (envExt ρ' a')) hc'), (hEqO.iff c c').mp hcc'⟩
  refine ⟨ρ_σ, ρ_σ', P₁, P₂, P₃, P₄, f₁, f₂, g₃, g₄, R_Pi,
    hσ, hσ', hP₁, hP₂, hP₃, hP₄, hRelP, hf₁, hf₂, Eval.lam _ ρ_σ', ?_,
    relFour_iff.mpr ⟨hRelf.r12, hPerPi.trans hRelf.r23 hf3_g3,
      hPerPi.trans (hPerPi.symm hf3_g3) hf3_g4⟩⟩
  simpa [Exp.subst_lam, Exp.subst_app, Exp.subst_var, substQ_zero, g₄] using
    Eval.lam (.app ((t.wk wkShift).subst (substQ σ')) (.var 0)) ρ'

/-- Semantic `N-β-Ze` computation rule:
if `Γ ⊨ z ≈ z : T[ze/x]`, then `Γ ⊨ elim_N(x.T, z, x y.s, ze) ≈ z : T[ze/x]`. -/
theorem semTermEq_rec_ze {Γ : Ctx} {T z s : Exp}
    (hz : SemTermEq Γ z z (T.subst (substSingle .ze))) :
    SemTermEq Γ (.elimN T z s .ze) z (T.subst (substSingle .ze)) := by
  rcases semTermEq_iff.mp hz with ⟨jz, hzAt⟩
  rcases semTermEqAt_iff.mp hzAt with ⟨R_Γ, hΓ, hBodyz⟩
  refine semTermEq_iff.mpr
    ⟨jz, semTermEqAt_iff.mpr ⟨R_Γ, hΓ, fun {Γ' R' σ σ' ρ ρ'} hΓ' hσσ' hρρ' => ?_⟩⟩
  rcases hBodyz hΓ' hσσ' hρρ' with
    ⟨ρ_σ, ρ_σ', A₁, A₂, A₃, A₄, a₁, a₂, a₃, a₄, R_z,
      hσ, hσ', hA₁, hA₂, hA₃, hA₄, hRelA, ha₁, ha₂, ha₃, ha₄, hRela⟩
  refine ⟨ρ_σ, ρ_σ', A₁, A₂, A₃, A₄, a₁, a₂, a₃, a₄, R_z,
    hσ, hσ', hA₁, hA₂, hA₃, hA₄, hRelA,
    ?_, Eval.recN (Eval.ze ρ_σ) (EvalRec.ze T s ha₂), ha₃, ha₄, hRela⟩
  simpa [Exp.subst_elimN, Exp.subst_ze] using
    Eval.recN (Eval.ze ρ) (EvalRec.ze (T.subst (substQ σ)) (s.subst (substQ (substQ σ))) ha₁)

/-! ## Part B: Semantic Subtyping Rules -/

/-- Semantic universe cumulativity subtyping rule:
if `⊨ Γ` and `i ≤ j`, then `Γ ⊨ Ty_i ⊆ Ty_j`. -/
theorem semSubtyJudge_univ {Γ : Ctx} {i j : ℕ}
    (hΓ : SemCtxWf Γ) (hij : i ≤ j) :
    SemSubtyJudge Γ (.ty i) (.ty j) := by
  rcases hΓ.ctxPer with ⟨R_Γ, hRΓ⟩
  let k := max i j + 1
  have hi_k : i < k := Nat.lt_succ_of_le (Nat.le_max_left i j)
  have hj_k : j < k := Nat.lt_succ_of_le (Nat.le_max_right i j)
  refine semSubtyJudge_iff.mpr
    ⟨k, semSubtyJudgeAt_iff.mpr ⟨R_Γ, hRΓ, fun {Γ' R' σ σ' ρ ρ'} hΓ' hσσ' hρρ' => ?_⟩⟩
  rcases hσσ'.inst_id hΓ' hRΓ hρρ' with ⟨ρ_σ, ρ_σ', hσ, hσ', _⟩
  refine ⟨ρ_σ, ρ_σ', .u i, .u i, .u j, .u j, hσ, hσ',
    ?_, Eval.u i ρ_σ, Eval.u j ρ_σ', ?_,
    univElem_iff.mpr ⟨UnivElem i, UnivPer.uUniv hi_k (RelEquiv.refl _)⟩,
    univElem_iff.mpr ⟨UnivElem j, UnivPer.uUniv hj_k (RelEquiv.refl _)⟩,
    SemSubty.subUniv hij hj_k⟩
  · simpa [Exp.subst_ty] using Eval.u i ρ
  · simpa [Exp.subst_ty] using Eval.u j ρ'

/-- Semantic `Π`-type subtyping rule:
if `Γ ⊨ S₁ ≈ S₁ : Ty_i`, `Γ ⊨ S₂ ≈ S₂ : Ty_i`, `Γ ⊨ S₁ ≈ S₂ : Ty_i`,
`Γ, x : S₁ ⊨ T₁ ≈ T₁ : Ty_i`, `Γ, x : S₂ ⊨ T₂ ≈ T₂ : Ty_i`, and
`Γ, x : S₁ ⊨ T₁ ⊆ T₂`, then `Γ ⊨ Π(x:S₁). T₁ ⊆ Π(x:S₂). T₂`. -/
theorem semSubtyJudge_pi {Γ : Ctx} {S₁ S₂ T₁ T₂ : Exp} {i : ℕ}
    (hS₁ : SemTermEq Γ S₁ S₁ (.ty i))
    (hS₂ : SemTermEq Γ S₂ S₂ (.ty i))
    (hS₁₂ : SemTermEq Γ S₁ S₂ (.ty i))
    (hT₁ : SemTermEq (S₁ :: Γ) T₁ T₁ (.ty i))
    (hT₂ : SemTermEq (S₂ :: Γ) T₂ T₂ (.ty i))
    (hSubT : SemSubtyJudge (S₁ :: Γ) T₁ T₂) :
    SemSubtyJudge Γ (.pi S₁ T₁) (.pi S₂ T₂) := by
  rcases hS₁.ctxPer with ⟨R_Γ, hΓ⟩
  rcases semSubtyJudge_iff.mp hSubT with ⟨j, hSubTAt⟩
  rcases semSubtyJudgeAt_iff.mp hSubTAt with ⟨R_ΓS1, hΓS1, hBodySub⟩
  let k := max i j
  have hi_k : i ≤ k := Nat.le_max_left i j
  have hj_k : j ≤ k := Nat.le_max_right i j
  have hS₁_k : SemTermEq Γ S₁ S₁ (.ty k) := hS₁.ty_cumul hi_k
  have hS₂_k : SemTermEq Γ S₂ S₂ (.ty k) := hS₂.ty_cumul hi_k
  have hS₁₂_k : SemTermEq Γ S₁ S₂ (.ty k) := hS₁₂.ty_cumul hi_k
  have hT₁_k : SemTermEq (S₁ :: Γ) T₁ T₁ (.ty k) := hT₁.ty_cumul hi_k
  have hT₂_k : SemTermEq (S₂ :: Γ) T₂ T₂ (.ty k) := hT₂.ty_cumul hi_k
  have hΓS2 : CtxPer (S₂ :: Γ) (S₂ :: Γ) R_ΓS1 := hΓS1.ext_conv hS₁₂
  have hPi₁_k : SemTermEq Γ (.pi S₁ T₁) (.pi S₁ T₁) (.ty k) := semTermEq_pi_wf hS₁_k hT₁_k
  have hPi₂_k : SemTermEq Γ (.pi S₂ T₂) (.pi S₂ T₂) (.ty k) := semTermEq_pi_wf hS₂_k hT₂_k
  refine semSubtyJudge_iff.mpr
    ⟨k, semSubtyJudgeAt_iff.mpr ⟨R_Γ, hΓ, fun {Γ' R' σ σ' ρ ρ'} hΓ' hσσ' hρρ' => ?_⟩⟩
  rcases hσσ'.inst_id hΓ' hΓ hρρ' with ⟨ρ_σ, ρ_σ', hσ, hσ', _⟩
  rcases hPi₁_k.ty_unpack hΓ' hσσ' hρρ' with
    ⟨ρ_σ1, ρ_σ1', P₁_1, P₁_2, _, _, R_P1, hσ1, hσ1', hP1_1, hP1_2, _, _, hRelP1⟩
  rcases hPi₂_k.ty_unpack hΓ' hσσ' hρρ' with
    ⟨ρ_σ2, ρ_σ2', _, _, P₂_3, P₂_4, R_P2, hσ2, hσ2', _, _, hP2_3, hP2_4, hRelP2⟩
  rcases hS₁₂_k.ty_unpack hΓ' hσσ' hρρ' with
    ⟨ρ_σ3, ρ_σ3', A₁, A₂, B₃, B₄, R_I, hσ3, hσ3', hA₁, hA₂, hB₃, hB₄, hRelAB⟩
  cases hσ.det hσ1; cases hσ'.det hσ1'
  cases hσ.det hσ2; cases hσ'.det hσ2'
  cases hσ.det hσ3; cases hσ'.det hσ3'
  have hEqP1_2 : P₁_2 = .pi A₂ T₁ ρ_σ := hP1_2.det (Eval.pi T₁ hA₂)
  have hEqP2_3 : P₂_3 = .pi B₃ T₂ ρ_σ' := hP2_3.det (Eval.pi T₂ hB₃)
  have hElem1 : UnivElem k (.pi A₂ T₁ ρ_σ) (.pi A₂ T₁ ρ_σ) := by
    rw [← hEqP1_2]; exact univElem_iff.mpr ⟨R_P1, hRelP1.r12.self_right⟩
  have hElem2 : UnivElem k (.pi B₃ T₂ ρ_σ') (.pi B₃ T₂ ρ_σ') := by
    rw [← hEqP2_3]; exact univElem_iff.mpr ⟨R_P2, hRelP2.r34.self_left⟩
  have hq : SemSubstEq (S₁.subst σ :: Γ') (substQ σ) (substQ σ') (S₁ :: Γ) :=
    semSubstEq_q hσσ' hS₁_k
  rcases CtxPer.ext_subst_of_semTermEq hΓ' hσσ' hS₁_k with ⟨R_Γ'S1, hΓ'S1⟩
  have hPerUAB : IsPer (fun X Y => UnivPer k X Y R_I) := isPer_univPer
  have hSubPi : SemSubty k P₁_2 P₂_3 := by
    rw [hEqP1_2, hEqP2_3]
    refine SemSubty.subPi_of_exists hRelAB.r23 (fun {a a'} haa' => ?_) hElem1 hElem2
    have h_ext_ρ : R_Γ'S1 (envExt ρ a) (envExt ρ' a') :=
      hΓ'S1.envExt_mem_of_eval hΓ' hρρ' hA₁ hRelAB.r12 haa'
    rcases hBodySub hΓ'S1 hq h_ext_ρ with
      ⟨ρ_q, ρ_q', _, C₁_q, C₂_q', _, hEvq, hEvq', _, hC1_q, hC2_q', _, _, _, hSub_q⟩
    rcases semSubstEq_q_envExt_rel hΓ' hΓ hΓS1 hσσ' hS₁_k
        (hΓ'.isPer.self_left hρρ') hσ hA₁ hRelAB.r12 (hRelAB.r12.isPer.self_left haa') with
      ⟨ρ_q1, hEvq1, hRel_q1⟩
    rcases semSubstEq_q_envExt_rel hΓ' hΓ hΓS2 hσσ'.symm hS₂_k
        (hΓ'.isPer.self_right hρρ') hσ' hB₄ (hRelAB.r43 hPerUAB)
        (hRelAB.r12.isPer.self_right haa') with ⟨ρ_q2', hEvq2', hRel_q2'⟩
    cases hEvq.det hEvq1; cases hEvq'.det hEvq2'
    rcases hT₁_k.ty_inst_id hΓS1 hRel_q1 with ⟨C₁_q', C₁, _, hC1_q', hC₁, hUC1⟩
    rcases hT₂_k.ty_inst_id hΓS2 hRel_q2' with ⟨C₂_q'', C₂, _, hC2_q'', hC₂, hUC2⟩
    cases hC1_q.det hC1_q'; cases hC2_q'.det hC2_q''
    exact ⟨C₁, C₂, hC₁, hC₂,
      (hUC1.symm.implies_subty.trans (hSub_q.cumul hj_k)).trans hUC2.implies_subty⟩
  exact ⟨ρ_σ, ρ_σ', P₁_1, P₁_2, P₂_3, P₂_4, hσ, hσ', hP1_1, hP1_2, hP2_3, hP2_4,
    univElem_iff.mpr ⟨R_P1, hRelP1.r12⟩,
    univElem_iff.mpr ⟨R_P2, hRelP2.r34.symm⟩, hSubPi⟩

/-- Semantic subtyping transitivity rule:
if `Γ ⊨ S ⊆ T'` and `Γ ⊨ T' ⊆ T`, then `Γ ⊨ S ⊆ T`. -/
theorem semSubtyJudge_trans {Γ : Ctx} {S T' T : Exp}
    (h1 : SemSubtyJudge Γ S T') (h2 : SemSubtyJudge Γ T' T) :
    SemSubtyJudge Γ S T := by
  rcases semSubtyJudge_iff.mp h1 with ⟨i₁, h1At⟩
  rcases semSubtyJudgeAt_iff.mp h1At with ⟨R_Γ, hΓ, hBody1⟩
  rcases semSubtyJudge_iff.mp h2 with ⟨i₂, h2At⟩
  rcases semSubtyJudgeAt_iff.mp h2At with ⟨_, _, hBody2⟩
  let k := max i₁ i₂
  have hi1_k : i₁ ≤ k := Nat.le_max_left i₁ i₂
  have hi2_k : i₂ ≤ k := Nat.le_max_right i₁ i₂
  refine semSubtyJudge_iff.mpr
    ⟨k, semSubtyJudgeAt_iff.mpr ⟨R_Γ, hΓ, fun {Γ' R' σ σ' ρ ρ'} hΓ' hσσ' hρρ' => ?_⟩⟩
  rcases hBody1 hΓ' hσσ' hρρ' with
    ⟨ρ_σ, ρ_σ', A₁, A₂, M₂, _, hσ, hσ', hA₁, hA₂, hM₂, _, hEA, _, hSub1⟩
  rcases hBody2 hΓ' hσσ'.self_right (hΓ'.isPer.self_right hρρ') with
    ⟨ρ_σ'1, ρ_σ'2, _, M₂', B₂, B₁, hσ'1, hσ'2, _, hM₂', hB₂, hB₁, _, hEB, hSub2⟩
  cases hσ'.det hσ'1; cases hσ'.det hσ'2; cases hM₂.det hM₂'
  exact ⟨ρ_σ, ρ_σ', A₁, A₂, B₂, B₁, hσ, hσ', hA₁, hA₂, hB₂, hB₁,
    hEA.cumul hi1_k, hEB.cumul hi2_k, (hSub1.cumul hi1_k).trans (hSub2.cumul hi2_k)⟩

/-- Semantic subtyping from type equality:
if `Γ ⊨ T ≈ T : Ty_i` and `Γ ⊨ S ≈ T : Ty_i`, then `Γ ⊨ S ⊆ T`. -/
theorem semSubtyJudge_eq {Γ : Ctx} {S T : Exp} {i : ℕ}
    (hT : SemTermEq Γ T T (.ty i))
    (hST : SemTermEq Γ S T (.ty i)) :
    SemSubtyJudge Γ S T := by
  rcases hT.ctxPer with ⟨R_Γ, hΓ⟩
  refine semSubtyJudge_iff.mpr
    ⟨i, semSubtyJudgeAt_iff.mpr ⟨R_Γ, hΓ, fun {Γ' R' σ σ' ρ ρ'} hΓ' hσσ' hρρ' => ?_⟩⟩
  rcases hST.ty_unpack hΓ' hσσ' hρρ' with
    ⟨ρ_σ, ρ_σ', A₁, A₂, B₂, B₁, R_ST, hσ, hσ', hA₁, hA₂, hB₂, hB₁, hRelST⟩
  exact ⟨ρ_σ, ρ_σ', A₁, A₂, B₂, B₁, hσ, hσ', hA₁, hA₂, hB₂, hB₁,
    univElem_iff.mpr ⟨R_ST, hRelST.r12⟩,
    univElem_iff.mpr ⟨R_ST, hRelST.r34.symm⟩, hRelST.r23.implies_subty⟩

end Papers.arxiv_2610_21131
