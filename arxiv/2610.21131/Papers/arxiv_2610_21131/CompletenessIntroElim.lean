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
# Semantic Introductions, Application, and Subsumption (`sec_comp.tex:3268–3782, 4849–4914`)

This module formalizes the non-recursive semantic introduction, elimination, and subsumption
rules in Section 6.15 of Jason Z. S. Hu,
*"Normalization by Evaluation with Substitutions as Operations"* (`arXiv:2610.21131v1`),
under standard Lean axioms.

## Main declarations

* `semTermEq_ze_of_ctxPer`, `semTermEq_ze`: semantic zero introduction rule.
* `semTermEq_su`: semantic successor introduction and congruence rule.
* `semTermEq_lam`: semantic lambda abstraction introduction and congruence rule.
* `semTermEq_app`: semantic function application and congruence rule.
* `semTermEq_subsump`: semantic subsumption rule.

## Source correspondence

* Semantic introductions, application, and subsumption (`\label{sec:comp:sem-tm-intro-elim}`,
  `sec_comp.tex:3268–3782, 4849–4914`):
  `\label{lem:fund-ze}` (`semTermEq_ze_of_ctxPer`, `semTermEq_ze`),
  `\label{lem:fund-su}` (`semTermEq_su`),
  `\label{lem:fund-lam}` (`semTermEq_lam`),
  `\label{lem:fund-app}` (`semTermEq_app`),
  `\label{lem:fund-subsump}` (`semTermEq_subsump`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_21131

/-! ## Section 6.15: Semantic Introductions, Application, and Subsumption -/

/-- Semantic zero introduction from a `CtxPer` witness:
if `Γ ≈ Γ ↘ R`, then `Γ ⊨ ze ≈ ze : Nat`. -/
theorem semTermEq_ze_of_ctxPer {Γ : Ctx} {R : Env → Env → Prop} (hΓ : CtxPer Γ Γ R) :
    SemTermEq Γ .ze .ze .nat := by
  refine SemTermEq.nat_pack hΓ (fun {Γ' R' σ σ' ρ ρ'} hΓ' hσσ' hρρ' => ?_)
  rcases hσσ'.inst_id hΓ' hΓ hρρ' with ⟨ρ_σ, ρ_σ', hσ, hσ', _⟩
  refine ⟨ρ_σ, ρ_σ', .ze, .ze, .ze, .ze,
    hσ, hσ', ?_, Eval.ze ρ_σ, Eval.ze ρ_σ', ?_, RelFour.of_const PerNat.ze⟩
  · simpa [Exp.subst_ze] using Eval.ze ρ
  · simpa [Exp.subst_ze] using Eval.ze ρ'

/-- Semantic zero introduction and congruence rule:
if `⊨ Γ`, then `Γ ⊨ ze ≈ ze : Nat`. -/
theorem semTermEq_ze {Γ : Ctx} (hΓ : SemCtxWf Γ) :
    SemTermEq Γ .ze .ze .nat := by
  rcases hΓ.ctxPer with ⟨R, hR⟩
  exact semTermEq_ze_of_ctxPer hR

/-- Semantic successor introduction and congruence rule:
if `Γ ⊨ t ≈ t' : Nat`, then `Γ ⊨ su(t) ≈ su(t') : Nat`. -/
theorem semTermEq_su {Γ : Ctx} {t t' : Exp}
    (ht : SemTermEq Γ t t' .nat) :
    SemTermEq Γ (.su t) (.su t') .nat := by
  rcases ht.ctxPer with ⟨R_Γ, hΓ⟩
  refine SemTermEq.nat_pack hΓ (fun {Γ' R' σ σ' ρ ρ'} hΓ' hσσ' hρρ' => ?_)
  rcases ht.nat_unpack hΓ' hσσ' hρρ' with
    ⟨ρ_σ, ρ_σ', a₁, a₂, a₃, a₄, hσ, hσ', ha₁, ha₂, ha₃, ha₄, hRela⟩
  refine ⟨ρ_σ, ρ_σ', .su a₁, .su a₂, .su a₃, .su a₄,
    hσ, hσ', ?_, Eval.su ha₂, Eval.su ha₃, ?_,
    relFour_iff.mpr ⟨PerNat.su hRela.r12, PerNat.su hRela.r23, PerNat.su hRela.r34⟩⟩
  · simpa [Exp.subst_su] using Eval.su ha₁
  · simpa [Exp.subst_su] using Eval.su ha₄

private theorem pi_mem_lam_substQ_left {Γ' Δ : Ctx} {S t T : Exp} {σ σ' : Subst} {k : ℕ}
    {R' R_Δ R_ΔS : Env → Env → Prop} {ρ ρ_σ : Env} {A₁ A₂ : D} {R_I R_Pi : D → D → Prop}
    (hΓ' : CtxPer Γ' Γ' R') (hΔ : CtxPer Δ Δ R_Δ) (hΔS : CtxPer (S :: Δ) (S :: Δ) R_ΔS)
    (hσσ' : SemSubstEq Γ' σ σ' Δ)
    (hS : SemTermEq Δ S S (.ty k)) (ht : SemTermEqAt k (S :: Δ) t t T)
    (hρ : R' ρ ρ) (hσ : EvalSubst σ ρ ρ_σ)
    (hA₁ : Eval (S.subst σ) ρ A₁) (hUA : UnivPer k A₁ A₂ R_I)
    (hPi : UnivPer k (.pi A₁ (T.subst (substQ σ)) ρ) (.pi A₂ T ρ_σ) R_Pi) :
    R_Pi (.lam (t.subst (substQ σ)) ρ) (.lam t ρ_σ) := by
  have hPerI : IsPer R_I := hUA.isPer
  have hq : SemSubstEq (S.subst σ :: Γ') (substQ σ) (substQ σ) (S :: Δ) :=
    semSubstEq_q hσσ'.self_left hS
  rcases CtxPer.ext_subst_of_semTermEq hΓ' hσσ'.self_left hS with ⟨R_Γ'S, hΓ'S⟩
  refine hPi.pi_mem_of_eval hUA (fun {a a'} haa' => ?_)
  have ha : R_I a a := hPerI.self_left haa'
  have h_ext : R_Γ'S (envExt ρ a) (envExt ρ a) :=
    hΓ'S.envExt_mem_of_eval hΓ' hρ hA₁ hUA ha
  rcases semSubstEq_q_envExt_rel hΓ' hΔ hΔS hσσ' hS hρ hσ hA₁ hUA haa' with
    ⟨ρ_q1, hEvq1, hRel_q1⟩
  rcases ht.inst_id hΔS hRel_q1 with
    ⟨B_q1, B₂, c_q1, c₂, R_B1, hB_q1, hB₂, hUB1, hc_q1, hc₂, hRelc1⟩
  rcases semTermEqAt_iff.mp ht with ⟨_, _, hBodyt⟩
  rcases hBodyt hΓ'S hq h_ext with
    ⟨ρ_q, _, B₁, B_q, _, _, c₁, c_q, _, _, R_B,
      hEvq, _, hB₁, hB_q, _, _, hRelB, hc₁, hc_q, _, _, hRelc⟩
  cases hEvq.det hEvq1
  cases hB_q.det hB_q1
  cases hc_q.det hc_q1
  have hEqB : RelEquiv R_B1 R_B := UnivPer.functional hUB1 hRelB.r12.symm
  have hc12 : R_B c₁ c₂ := hRelB.r12.isPer.trans hRelc.r12 ((hEqB.iff _ _).mp hRelc1)
  exact ⟨B₁, B₂, R_B, c₁, c₂, hB₁, hB₂, hRelB.r12.trans hUB1,
    EvalApp.lam hc₁, EvalApp.lam hc₂, hc12⟩

/-- Semantic lambda introduction and congruence rule:
if `Γ ⊨ S ≈ S : Ty_i` and `Γ, x : S ⊨ t ≈ t' : T`,
then `Γ ⊨ λ x. t ≈ λ x. t' : Π(x:S). T`. -/
theorem semTermEq_lam {Γ : Ctx} {S t t' T : Exp} {i : ℕ}
    (hS : SemTermEq Γ S S (.ty i))
    (ht : SemTermEq (S :: Γ) t t' T) :
    SemTermEq Γ (.lam t) (.lam t') (.pi S T) := by
  rcases hS.ctxPer with ⟨R_Γ, hΓ⟩
  rcases semTermEq_iff.mp ht with ⟨j, ht_at⟩
  rcases semTermEqAt_iff.mp ht_at with ⟨R_ΓS, hΓS, hBodyt⟩
  let k := max i j
  have hS_k : SemTermEq Γ S S (.ty k) := hS.ty_cumul (Nat.le_max_left i j)
  have ht_k : SemTermEqAt k (S :: Γ) t t' T :=
    SemTermEqAt.cumul (semTermEqAt_iff.mpr ⟨R_ΓS, hΓS, hBodyt⟩) (Nat.le_max_right i j)
  have hPi_k : SemTermEq Γ (.pi S T) (.pi S T) (.ty k) :=
    semTermEq_pi_wf hS_k ht_k.ty_extract
  refine semTermEq_iff.mpr ⟨k, semTermEqAt_iff.mpr
    ⟨R_Γ, hΓ, fun {Γ' R' σ σ' ρ ρ'} hΓ' hσσ' hρρ' => ?_⟩⟩
  rcases hσσ'.inst_id hΓ' hΓ hρρ' with ⟨ρ_σ, ρ_σ', hσ, hσ', hRel_ρσ⟩
  rcases hPi_k.ty_unpack hΓ' hσσ' hρρ' with
    ⟨ρ_σ0, ρ_σ0', P₁, P₂, P₃, P₄, R_Pi, hσ0, hσ0', hP₁, hP₂, hP₃, hP₄, hRelP⟩
  rcases hS_k.ty_unpack hΓ' hσσ' hρρ' with
    ⟨ρ_σ1, ρ_σ1', A₁, A₂, A₃, A₄, R_I, hσ1, hσ1', hA₁, hA₂, hA₃, hA₄, hRelA⟩
  cases hσ.det hσ0
  cases hσ'.det hσ0'
  cases hσ.det hσ1
  cases hσ'.det hσ1'
  have hEqP1 : P₁ = .pi A₁ (T.subst (substQ σ)) ρ :=
    hP₁.det (by simpa [Exp.subst_pi] using Eval.pi (T.subst (substQ σ)) hA₁)
  have hEqP2 : P₂ = .pi A₂ T ρ_σ := hP₂.det (Eval.pi T hA₂)
  have hEqP3 : P₃ = .pi A₃ T ρ_σ' := hP₃.det (Eval.pi T hA₃)
  have hEqP4 : P₄ = .pi A₄ (T.subst (substQ σ')) ρ' :=
    hP₄.det (by simpa [Exp.subst_pi] using Eval.pi (T.subst (substQ σ')) hA₄)
  have hPi12 : UnivPer k (.pi A₁ (T.subst (substQ σ)) ρ) (.pi A₂ T ρ_σ) R_Pi := by
    rw [← hEqP1, ← hEqP2]; exact hRelP.r12
  have hPi23 : UnivPer k (.pi A₂ T ρ_σ) (.pi A₃ T ρ_σ') R_Pi := by
    rw [← hEqP2, ← hEqP3]; exact hRelP.r23
  have hPi34 : UnivPer k (.pi A₃ T ρ_σ') (.pi A₄ (T.subst (substQ σ')) ρ') R_Pi := by
    rw [← hEqP3, ← hEqP4]; exact hRelP.r34
  have hPerUI : IsPer (fun X Y => UnivPer k X Y R_I) := isPer_univPer
  have hf12 : R_Pi (.lam (t.subst (substQ σ)) ρ) (.lam t ρ_σ) :=
    pi_mem_lam_substQ_left hΓ' hΓ hΓS hσσ' hS_k ht_k.self_left
      (hΓ'.isPer.self_left hρρ') hσ hA₁ hRelA.r12 hPi12
  have hf23 : R_Pi (.lam t ρ_σ) (.lam t' ρ_σ') :=
    hPi23.pi_mem_of_eval hRelA.r23 (fun {a a'} haa' => by
      have hRel_ext : R_ΓS (envExt ρ_σ a) (envExt ρ_σ' a') :=
        hΓS.envExt_mem_of_eval hΓ hRel_ρσ hA₂ hRelA.r23 haa'
      rcases ht_k.inst_id hΓS hRel_ext with
        ⟨B₂, B₃, c₂, c₃, R_B, hB₂, hB₃, hUB, hc₂, hc₃, hc23⟩
      exact ⟨B₂, B₃, R_B, c₂, c₃, hB₂, hB₃, hUB, EvalApp.lam hc₂, EvalApp.lam hc₃, hc23⟩)
  have hf43 : R_Pi (.lam (t'.subst (substQ σ')) ρ') (.lam t' ρ_σ') :=
    pi_mem_lam_substQ_left hΓ' hΓ hΓS hσσ'.symm hS_k ht_k.self_right
      (hΓ'.isPer.self_right hρρ') hσ' hA₄ (hRelA.r43 hPerUI) hPi34.symm
  have hf34 : R_Pi (.lam t' ρ_σ') (.lam (t'.subst (substQ σ')) ρ') :=
    hRelP.r12.isPer.symm hf43
  refine ⟨ρ_σ, ρ_σ', P₁, P₂, P₃, P₄,
    .lam (t.subst (substQ σ)) ρ, .lam t ρ_σ,
    .lam t' ρ_σ', .lam (t'.subst (substQ σ')) ρ',
    R_Pi, hσ, hσ', hP₁, hP₂, hP₃, hP₄, hRelP,
    ?_, Eval.lam t ρ_σ, Eval.lam t' ρ_σ', ?_, relFour_iff.mpr ⟨hf12, hf23, hf34⟩⟩
  · simpa [Exp.subst_lam] using Eval.lam (t.subst (substQ σ)) ρ
  · simpa [Exp.subst_lam] using Eval.lam (t'.subst (substQ σ')) ρ'

/-- Semantic function application and congruence rule:
if `Γ ⊨ S ≈ S' : Ty_i`, `Γ, x : S ⊨ T ≈ T' : Ty_i`, `Γ ⊨ r ≈ r' : Π(x:S). T`, and
`Γ ⊨ s ≈ s' : S`, then `Γ ⊨ r s ≈ r' s' : T[s/x]`. -/
theorem semTermEq_app {Γ : Ctx} {S S' T T' r r' s s' : Exp} {i : ℕ}
    (hS : SemTermEq Γ S S' (.ty i))
    (hT : SemTermEq (S :: Γ) T T' (.ty i))
    (hr : SemTermEq Γ r r' (.pi S T))
    (hs : SemTermEq Γ s s' S) :
    SemTermEq Γ (.app r s) (.app r' s') (T.subst (substSingle s)) := by
  have hS0 : SemTermEq Γ S S (.ty i) := hS.self_left
  have hT0 : SemTermEq (S :: Γ) T T (.ty i) := hT.self_left
  have hs0 : SemTermEq Γ s s S := hs.self_left
  rcases hT0.ctxPer with ⟨R_ΓS, hΓS⟩
  rcases semTermEq_iff.mp hr with ⟨jr, hr_at⟩
  rcases semTermEqAt_iff.mp hr_at with ⟨R_Γ, hΓ, hBodyr⟩
  let k := max i jr
  have hi_k : i ≤ k := Nat.le_max_left i jr
  have hjr_k : jr ≤ k := Nat.le_max_right i jr
  have hSubSingle : SemSubstEq Γ (substSingle s) (substSingle s) (S :: Γ) := by
    have hRaw := semSubstEq_ext_pre (semSubstEq_id hΓ) hs0
    have hEq : substExt substId (s.subst substId) = substSingle s := by
      rw [s.subst_id]
      simpa using (substComp_substQ_substSingle substId s).symm
    rwa [hEq] at hRaw
  refine semTermEq_iff.mpr ⟨i, semTermEqAt_iff.mpr
    ⟨R_Γ, hΓ, fun {Γ' R' σ σ' ρ ρ'} hΓ' hσσ' hρρ' => ?_⟩⟩
  rcases hσσ'.inst_id hΓ' hΓ hρρ' with ⟨ρ_σ, ρ_σ', hσ, hσ', hRel_ρσ⟩
  rcases hS0.ty_unpack hΓ' hσσ' hρρ' with
    ⟨ρ_σ0, ρ_σ0', A₁, A₂, A₃, A₄, R_I, hσ0, hσ0', hA₁, hA₂, hA₃, hA₄, hRelA⟩
  cases hσ.det hσ0
  cases hσ'.det hσ0'
  rcases semTermEq_iff.mp hs with ⟨js, hs_at⟩
  rcases semTermEqAt_iff.mp hs_at with ⟨_, _, hBodys⟩
  rcases hBodys hΓ' hσσ' hρρ' with
    ⟨ρ_σs, ρ_σs', A₁', A₂', _, _, a₁, a₂, a₃, a₄, R_S',
      hσs, hσs', hA₁', hA₂', _, _, hRelA', ha₁, ha₂, ha₃, ha₄, hRela_raw⟩
  cases hσ.det hσs
  cases hσ'.det hσs'
  cases hA₁.det hA₁'
  cases hA₂.det hA₂'
  have hRela : RelFour R_I a₁ a₂ a₃ a₄ :=
    hRela_raw.of_relEquiv (UnivPer.functional hRelA'.r12 hRelA.r12)
  -- Pattern A: instantiate `T ≈ T : Ty_i` at `(σ, s[σ]/x) ≈ (σ', s[σ']/x)`
  have hSubA : SemSubstEq Γ' (substExt σ (s.subst σ)) (substExt σ' (s.subst σ')) (S :: Γ) :=
    semSubstEq_ext_pre hσσ' hs0
  rcases semTermEq_iff.mp hs0 with ⟨_, hs0_at⟩
  rcases semTermEqAt_iff.mp hs0_at with ⟨_, _, hBodys0⟩
  rcases hBodys0 hΓ' hσσ' hρρ' with
    ⟨ρ_σ0s, ρ_σ0s', _, _, _, _, s₁, s₂, s₃, s₄, _,
      hσ0s, hσ0s', _, _, _, _, _, hs₁, hs₂, hs₃, hs₄, _⟩
  cases hσ.det hσ0s
  cases hσ'.det hσ0s'
  cases ha₁.det hs₁
  cases ha₂.det hs₂
  rcases hT0.ty_unpack hΓ' hSubA hρρ' with
    ⟨τ_A1, τ_A2, D₁, M_A2, M_A3, D₄, R_A, hτA1, hτA2, hD₁, hMA2, _, hD₄, hRelDA⟩
  cases hτA1.det (evalSubst_ext hσ ha₁)
  cases hτA2.det (evalSubst_ext hσ' hs₄)
  rw [← T.subst_substQ_substSingle σ (s.subst σ), T.subst_ext_comm σ s] at hD₁
  rw [← T.subst_substQ_substSingle σ' (s.subst σ'), T.subst_ext_comm σ' s] at hD₄
  -- Pattern B: instantiate `T ≈ T : Ty_i` at `(id, s/x) ≈ (id, s/x)` and `ρ_σ ≈ ρ_σ'`
  rcases hT0.ty_unpack hΓ hSubSingle hRel_ρσ with
    ⟨τ_B1, τ_B2, D₂, M_B2, M_B3, D₃, R_B, hτB1, hτB2, hD₂, hMB2, _, hD₃, hRelDB⟩
  cases hτB1.det (evalSubst_single ha₂)
  cases hτB2.det (evalSubst_single hs₃)
  -- Bridge Pattern A (`envExt ρ_σ a₁`) and Pattern B (`envExt ρ_σ a₂`) via `ty_inst_id`
  have hExt12 : R_ΓS (envExt ρ_σ a₁) (envExt ρ_σ a₂) :=
    hΓS.envExt_mem_of_eval hΓ (hΓ.isPer.self_left hRel_ρσ) hA₂ hRelA.r23 hRela.r12
  rcases hT0.ty_inst_id hΓS hExt12 with ⟨M_A2', M_B2', R_br, hMA2', hMB2', hUbr⟩
  cases hMA2.det hMA2'
  cases hMB2.det hMB2'
  have hPerUA : IsPer (fun X Y => UnivPer i X Y R_A) := isPer_univPer
  have hPerUB : IsPer (fun X Y => UnivPer i X Y R_B) := isPer_univPer
  have hU_D1_MB2 : UnivPer i D₁ M_B2 R_A := hRelDA.r12.trans hUbr
  have hEqBA : RelEquiv R_B R_A :=
    UnivPer.functional (hRelDB.r21 hPerUB) hU_D1_MB2.symm
  have hRelDB' : RelFour (fun X Y => UnivPer i X Y R_A) D₂ M_B2 M_B3 D₃ :=
    hRelDB.univPer_relEquiv hEqBA
  have hU_MB2_D2 : UnivPer i M_B2 D₂ R_A := hRelDB'.r21 hPerUA
  have hD12 : UnivPer i D₁ D₂ R_A := hU_D1_MB2.trans hU_MB2_D2
  have hD23 : UnivPer i D₂ D₃ R_A := hRelDB'.r14 hPerUA
  have hD34 : UnivPer i D₃ D₄ R_A :=
    hPerUA.trans (hPerUA.symm hD23) (hPerUA.trans (hPerUA.symm hD12) (hRelDA.r14 hPerUA))
  -- Unpack `r ≈ r' : Π(x:S). T` and eliminate the three `Π`-PER pairs
  rcases hBodyr hΓ' hσσ' hρρ' with
    ⟨ρ_σr, ρ_σr', P₁, P₂, P₃, P₄, f₁, f₂, f₃, f₄, R_Pi,
      hσr, hσr', hP₁, hP₂, hP₃, hP₄, hRelP, hf₁, hf₂, hf₃, hf₄, hRelf⟩
  cases hσ.det hσr
  cases hσ'.det hσr'
  have hEqP1 : P₁ = .pi A₁ (T.subst (substQ σ)) ρ :=
    hP₁.det (by simpa [Exp.subst_pi] using Eval.pi (T.subst (substQ σ)) hA₁)
  have hEqP2 : P₂ = .pi A₂ T ρ_σ := hP₂.det (Eval.pi T hA₂)
  have hEqP3 : P₃ = .pi A₃ T ρ_σ' := hP₃.det (Eval.pi T hA₃)
  have hEqP4 : P₄ = .pi A₄ (T.subst (substQ σ')) ρ' :=
    hP₄.det (by simpa [Exp.subst_pi] using Eval.pi (T.subst (substQ σ')) hA₄)
  have hPi12 : UnivPer k (.pi A₁ (T.subst (substQ σ)) ρ) (.pi A₂ T ρ_σ) R_Pi := by
    rw [← hEqP1, ← hEqP2]; exact hRelP.r12.cumul hjr_k
  have hPi23 : UnivPer k (.pi A₂ T ρ_σ) (.pi A₃ T ρ_σ') R_Pi := by
    rw [← hEqP2, ← hEqP3]; exact hRelP.r23.cumul hjr_k
  have hPi34 : UnivPer k (.pi A₃ T ρ_σ') (.pi A₄ (T.subst (substQ σ')) ρ') R_Pi := by
    rw [← hEqP3, ← hEqP4]; exact hRelP.r34.cumul hjr_k
  rcases hPi12.pi_app_elim (hRelA.r12.cumul hi_k) hRelf.r12 hRela.r12 with
    ⟨_, B₂_pi, R_O12, c₁, c₂, _, hB2_pi, hUO12, hc₁, hc₂, hc12⟩
  rcases hPi23.pi_app_elim (hRelA.r23.cumul hi_k) hRelf.r23 hRela.r23 with
    ⟨B₂_pi', B₃_pi, R_O23, c₂', c₃, hB2_pi', hB3_pi, hUO23, hc₂', hc₃, hc23⟩
  rcases hPi34.pi_app_elim (hRelA.r34.cumul hi_k) hRelf.r34 hRela.r34 with
    ⟨B₃_pi', _, R_O34, c₃', c₄, hB3_pi', _, hUO34, hc₃', hc₄, hc34⟩
  cases hc₂.det hc₂'
  cases hc₃.det hc₃'
  cases hMB2.det hB2_pi
  cases hMB2.det hB2_pi'
  cases hB3_pi.det hB3_pi'
  have hEqO12 : RelEquiv R_O12 R_A := UnivPer.functional hUO12.symm hU_MB2_D2
  have hEqO23 : RelEquiv R_O23 R_A := UnivPer.functional hUO23 hU_MB2_D2
  have hUO23' : UnivPer k B₃_pi M_B2 R_A := (hUO23.relEquiv_right hEqO23).symm
  have hEqO34 : RelEquiv R_O34 R_A := UnivPer.functional hUO34 hUO23'
  refine ⟨ρ_σ, ρ_σ', D₁, D₂, D₃, D₄, c₁, c₂, c₃, c₄, R_A,
    hσ, hσ', hD₁, hD₂, hD₃, hD₄, relFour_iff.mpr ⟨hD12, hD23, hD34⟩,
    ?_, Eval.app hf₂ ha₂ hc₂, Eval.app hf₃ ha₃ hc₃, ?_,
    relFour_iff.mpr
      ⟨(hEqO12.iff c₁ c₂).mp hc12, (hEqO23.iff c₂ c₃).mp hc23, (hEqO34.iff c₃ c₄).mp hc34⟩⟩
  · simpa [Exp.subst_app] using Eval.app hf₁ ha₁ hc₁
  · simpa [Exp.subst_app] using Eval.app hf₄ ha₄ hc₄

/-- Semantic subsumption rule for typing and term equality:
if `Γ ⊨ T ≈ T : Ty_i`, `Γ ⊨ t ≈ t' : S`, and `Γ ⊨ S ⊆ T`, then `Γ ⊨ t ≈ t' : T`. -/
theorem semTermEq_subsump {Γ : Ctx} {t t' S T : Exp} {i : ℕ}
    (hT : SemTermEq Γ T T (.ty i))
    (ht : SemTermEq Γ t t' S)
    (hSub : SemSubtyJudge Γ S T) :
    SemTermEq Γ t t' T := by
  rcases hT.ctxPer with ⟨R_Γ, hΓ⟩
  rcases semTermEq_iff.mp ht with ⟨j₁, ht_at⟩
  rcases semTermEqAt_iff.mp ht_at with ⟨_, _, hBodyt⟩
  rcases semSubtyJudge_iff.mp hSub with ⟨j₂, hSub_at⟩
  rcases semSubtyJudgeAt_iff.mp hSub_at with ⟨_, _, hBodySub⟩
  let k := max i (max j₁ j₂)
  have hi_k : i ≤ k := Nat.le_max_left i (max j₁ j₂)
  have hj1_k : j₁ ≤ k :=
    Nat.le_trans (Nat.le_max_left j₁ j₂) (Nat.le_max_right i (max j₁ j₂))
  have hj2_k : j₂ ≤ k :=
    Nat.le_trans (Nat.le_max_right j₁ j₂) (Nat.le_max_right i (max j₁ j₂))
  refine semTermEq_iff.mpr ⟨k, semTermEqAt_iff.mpr
    ⟨R_Γ, hΓ, fun {Γ' R' σ σ' ρ ρ'} hΓ' hσσ' hρρ' => ?_⟩⟩
  rcases hT.ty_unpack hΓ' hσσ' hρρ' with
    ⟨ρ_σ, ρ_σ', B₁, B₂, B₃, B₄, R_T, hσ, hσ', hB₁, hB₂, hB₃, hB₄, hRelB⟩
  rcases hBodyt hΓ' hσσ' hρρ' with
    ⟨ρ_σ1, ρ_σ1', A₁, A₂, A₃, A₄, a₁, a₂, a₃, a₄, R_S,
      hσ1, hσ1', _, hA₂, _, _, hRelA, ha₁, ha₂, ha₃, ha₄, hRela⟩
  rcases hBodySub hΓ' hσσ' hρρ' with
    ⟨ρ_σ2, ρ_σ2', _, A₂', B₃', _, hσ2, hσ2', _, hA₂', hB₃', _, _, _, hSub23⟩
  cases hσ.det hσ1
  cases hσ'.det hσ1'
  cases hσ.det hσ2
  cases hσ'.det hσ2'
  cases hA₂.det hA₂'
  cases hB₃.det hB₃'
  have hRelB_k : RelFour (fun X Y => UnivPer k X Y R_T) B₁ B₂ B₃ B₄ :=
    relFour_iff.mpr ⟨hRelB.r12.cumul hi_k, hRelB.r23.cumul hi_k, hRelB.r34.cumul hi_k⟩
  have hSub_k : SemSubty k A₂ B₃ := hSub23.cumul hj2_k
  have hUA23_k : UnivPer k A₂ A₃ R_S := hRelA.r23.cumul hj1_k
  exact ⟨ρ_σ, ρ_σ', B₁, B₂, B₃, B₄, a₁, a₂, a₃, a₄, R_T,
    hσ, hσ', hB₁, hB₂, hB₃, hB₄, hRelB_k, ha₁, ha₂, ha₃, ha₄,
    relFour_iff.mpr
      ⟨hSub_k.respects hUA23_k hRelB_k.r34 hRela.r12,
       hSub_k.respects hUA23_k hRelB_k.r34 hRela.r23,
       hSub_k.respects hUA23_k hRelB_k.r34 hRela.r34⟩⟩

end Papers.arxiv_2610_21131
