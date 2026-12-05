module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jason Z. S. Hu, "Normalization by Evaluation with Substitutions as Operations",
arXiv:2610.21131 (v1), https://arxiv.org/abs/2610.21131v1. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2610_21131.SoundnessRealizability
import Papers.arxiv_2610_21131.CompletenessComp

/-!
# Semantic Natural-Number Elimination and Subsumption (`sec_sound.tex:3501–3912`)

This module formalizes the semantic natural-number recursion helper, the semantic `N-E` rule,
and the semantic `Subsump` rule in Section 7.7 of Jason Z. S. Hu, *"Normalization by Evaluation
with Substitutions as Operations"* (`arXiv:2610.21131v1`), under standard Lean axioms.

## Main declarations

* `semTyping_rec_helper`: inner structural induction on the natural-number gluing predicate
  establishing termination of `EvalRec` and term gluing of the substituted `Nat` eliminator.
* `semTyping_rec`: semantic natural-number elimination (`N-E`) rule in the Kripke gluing model.
* `semTyping_subsump`: semantic subsumption (`Subsump`) rule in the Kripke gluing model.

## Source correspondence

* Section 7.7 (`\label{sec:sound:sem-rules}`, `sec_sound.tex:3501–3912`):
  * `\label{lem:fund-sound-rec-helper}` (`sec_sound.tex:3508–3790`): `semTyping_rec_helper`.
  * `\label{lem:fund-sound-rec}` (`sec_sound.tex:3792–3865`): `semTyping_rec`.
  * `\label{lem:fund-sound-subsump}` (`sec_sound.tex:3868–3911`): `semTyping_subsump`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_21131

/-! ## Internal Substitution and Syntactic Typing Helpers for `elim_N` -/

private theorem subst_ze_ext_eq (T : Exp) (σ : Subst) :
    (T.subst (substSingle .ze)).subst σ = T.subst (substExt σ .ze) := by
  rw [← T.subst_ext_comm σ .ze, Exp.subst_ze, T.subst_substQ_substSingle]

private theorem subst_single_ext_eq (T : Exp) (σ : Subst) (t : Exp) :
    (T.subst (substSingle t)).subst σ = T.subst (substExt σ (t.subst σ)) := by
  rw [← T.subst_ext_comm σ t, T.subst_substQ_substSingle]

private theorem subst_recStepMotiveSubst_ext_step (T : Exp) (σ : Subst) (t' e' : Exp) :
    (T.subst recStepMotiveSubst).subst (substExt (substExt σ t') e') =
      T.subst (substExt σ (.su t')) := by
  rw [T.subst_subst]
  congr 1
  funext x
  cases x <;> rfl

private theorem subst_substQ2_substDouble_eq (s : Exp) (σ : Subst) (t' e' : Exp) :
    (s.subst (substQ (substQ σ))).subst (substDouble t' e') =
      s.subst (substExt (substExt σ t') e') := by
  rw [s.subst_subst]
  congr 1
  funext x
  cases x with
  | zero => rfl
  | succ x =>
    cases x with
    | zero => rfl
    | succ x =>
      have h1 : substComp (wkToSubst wkShift) (substDouble t' e') = substSingle t' := rfl
      have h2 : substComp (wkToSubst wkShift) (substSingle t') = substId := rfl
      simp only [substComp_apply, substQ_succ, Exp.wk_subst, h1, h2, Exp.subst_id, substExt_succ]

private theorem subst_wkQ_substSingle_ze (T : Exp) (σ : Subst) (φ : Wk) :
    ((T.subst (substQ σ)).wk (wkQ φ)).subst (substSingle .ze) =
      (T.subst (substExt σ .ze)).wk φ := by
  have h := (T.subst (substQ σ)).wk_substSingle_comm φ .ze
  rw [Exp.wk_ze, T.subst_substQ_substSingle σ .ze] at h
  exact h

private theorem subst_wkQ_substSingle_wk (T : Exp) (σ : Subst) (φ : Wk) (tStar : Exp) :
    ((T.subst (substQ σ)).wk (wkQ φ)).subst (substSingle (tStar.wk φ)) =
      (T.subst (substExt σ tStar)).wk φ := by
  rw [(T.subst (substQ σ)).wk_substSingle_comm φ tStar, T.subst_substQ_substSingle σ tStar]

private theorem subst_recStep_wkQ2_eq (T : Exp) (σ : Subst) (φ : Wk) :
    (T.subst recStepMotiveSubst).subst (substWk (substQ (substQ σ)) (wkQ (wkQ φ))) =
      ((T.subst (substQ σ)).wk (wkQ φ)).subst recStepMotiveSubst := by
  rw [← (T.subst recStepMotiveSubst).subst_wk (substQ (substQ σ)) (wkQ (wkQ φ)),
    ← T.subst_substQ_recStepMotiveSubst σ,
    ← (T.subst (substQ σ)).wk_wkQ_recStepMotiveSubst φ]

private theorem substComp_wkQ_recStep_eq (σ : Subst) (φ : Wk) :
    substComp (substWk (substQ σ) (wkQ φ)) recStepMotiveSubst =
      substExt (substWk σ (wkComp φ (wkComp wkShift wkShift))) (.su (.var 1)) := by
  funext x
  cases x with
  | zero => rfl
  | succ x =>
    have hShift : substComp (wkToSubst wkShift) recStepMotiveSubst =
        wkToSubst (wkComp wkShift wkShift) := rfl
    calc
      (((σ x).wk wkShift).wk (wkQ φ)).subst recStepMotiveSubst
        = (((σ x).wk φ).wk wkShift).subst recStepMotiveSubst := by
            rw [Exp.wk_wk, Exp.wk_wk]; rfl
      _ = ((σ x).wk φ).subst (substComp (wkToSubst wkShift) recStepMotiveSubst) :=
            Exp.wk_subst _ _ _
      _ = (σ x).wk (wkComp φ (wkComp wkShift wkShift)) := by
            rw [hShift, ← Exp.wk_eq_subst_wkToSubst, Exp.wk_wk]

private theorem elimN_subst_typing_parts {Γ Δ : Ctx} {T z s : Exp} {i : ℕ} {σ : Subst}
    (hT : Typing (.nat :: Γ) T (.ty i))
    (hz : Typing Γ z (T.subst (substSingle .ze)))
    (hs : Typing (T :: .nat :: Γ) s (T.subst recStepMotiveSubst))
    (hσ : SubstTyping Δ σ Γ) :
    Typing (.nat :: Δ) (T.subst (substQ σ)) (.ty i) ∧
    Typing Δ (z.subst σ) ((T.subst (substQ σ)).subst (substSingle .ze)) ∧
    Typing (T.subst (substQ σ) :: .nat :: Δ) (s.subst (substQ (substQ σ)))
      ((T.subst (substQ σ)).subst recStepMotiveSubst) := by
  have hq1 : SubstTyping (.nat :: Δ) (substQ σ) (.nat :: Γ) := by
    simpa only [Exp.subst_nat] using substTyping_q hσ (Typing.nWf hσ.ctxWf_right)
  have hTσ : Typing (.nat :: Δ) (T.subst (substQ σ)) (.ty i) := by
    simpa only [Exp.subst_ty] using hT.subst hq1
  have hq2 : SubstTyping (T.subst (substQ σ) :: .nat :: Δ) (substQ (substQ σ)) (T :: .nat :: Γ) :=
    substTyping_q hq1 hT
  have hzσ : Typing Δ (z.subst σ) ((T.subst (substQ σ)).subst (substSingle .ze)) := by
    have h := hz.subst hσ
    rwa [← T.subst_ext_comm σ .ze, Exp.subst_ze] at h
  have hsσ : Typing (T.subst (substQ σ) :: .nat :: Δ) (s.subst (substQ (substQ σ)))
      ((T.subst (substQ σ)).subst recStepMotiveSubst) := by
    have h := hs.subst hq2
    rwa [← T.subst_substQ_recStepMotiveSubst σ] at h
  exact ⟨hTσ, hzσ, hsσ⟩

/-! ## Internal Context Gluing Extensions and PER/Gluing Bridges -/

private theorem natTypePred_nat {Δ : Ctx} (i : ℕ) (hΔ : CtxWf Δ) : NatTypePred i Δ .nat :=
  natTypePred_iff.mpr
    (TermEq.tmSubsump (Typing.uWf i hΔ) (TermEq.nCong hΔ) (Subtyping.subUniv hΔ (Nat.zero_le i)))

private theorem ctxGluing_nat {Γ : Ctx} {Sb : SbPred} (hΓ : CtxGluing Γ Sb) :
    CtxGluing (.nat :: Γ) (CtxConsPred 0 Γ .nat Sb) :=
  CtxGluing.ext hΓ (Typing.nWf hΓ.ctxWf)
    (fun hSb => ⟨.n, NatTypePred 0, NatTermPred 0, Eval.n _,
      UnivGluing.gNat (TyPredEquiv.refl _) (TmPredEquiv.refl _),
      natTypePred_iff.mpr (TermEq.nCong (hΓ.substTyping hSb).ctxWf_left)⟩)
    (SbPredEquiv.refl _)

private theorem ctxGluing_nat_mem {Γ Δ : Ctx} {Sb : SbPred} {σ : Subst} {ρ : Env}
    {u : Exp} {v : D}
    (hΓ : CtxGluing Γ Sb) (hSb : Sb Δ σ ρ) (hVal : NatValPred Δ .nat u v) :
    CtxConsPred 0 Γ .nat Sb Δ (substExt σ u) (envExt ρ v) := by
  have hσ : SubstTyping Δ σ Γ := hΓ.substTyping hSb
  have hSubExt : SubstTyping Δ (substExt σ u) (.nat :: Γ) :=
    substTyping_ext hσ (Typing.nWf hΓ.ctxWf) (by simpa only [Exp.subst_nat] using hVal.typing)
  refine ctxConsPred_iff.mpr ⟨hSubExt, ?_, .n, NatTypePred 0, NatTermPred 0, Eval.n ρ,
    UnivGluing.gNat (TyPredEquiv.refl _) (TmPredEquiv.refl _), ?_, ?_⟩
  · simpa only [substComp_shift_ext, envDrop_envExt] using hSb
  · simpa only [Exp.subst_nat, natTypePred_iff] using TermEq.nCong hσ.ctxWf_left
  · simpa only [substExt_zero, Exp.subst_nat, envExt_zero, natTermPred_iff, natTypePred_iff] using
      ⟨TermEq.nCong hσ.ctxWf_left, hVal⟩

private theorem ctxGluing_motive {Γ : Ctx} {T : Exp} {i : ℕ} {Sb : SbPred}
    (hΓ : CtxGluing Γ Sb) (hT : SemTyping (.nat :: Γ) T (.ty i)) :
    CtxGluing (T :: .nat :: Γ) (CtxConsPred i (.nat :: Γ) T (CtxConsPred 0 Γ .nat Sb)) :=
  CtxGluing.ext (ctxGluing_nat hΓ) hT.typing_escape
    (fun hSbN => hT.ty_unpack (ctxGluing_nat hΓ) hSbN)
    (SbPredEquiv.refl _)

private theorem ctxGluing_motive_mem {Γ Δ' : Ctx} {T : Exp} {i : ℕ} {Sb : SbPred}
    {τ : Subst} {ν : Env} {eTerm : Exp} {a' eVal : D} {P' : TyPred} {El' : TmPred}
    (hΓ : CtxGluing Γ Sb) (hT : SemTyping (.nat :: Γ) T (.ty i))
    (hSbN : CtxConsPred 0 Γ .nat Sb Δ' τ ν)
    (hEvT : Eval T ν a') (hGa' : UnivGluing i a' P' El')
    (hEl : El' Δ' eTerm (T.subst τ) eVal) :
    CtxConsPred i (.nat :: Γ) T (CtxConsPred 0 Γ .nat Sb) Δ'
      (substExt τ eTerm) (envExt ν eVal) := by
  rcases hGa'.trm_escape hEl with ⟨heTy, hPT⟩
  have hτ : SubstTyping Δ' τ (.nat :: Γ) := (ctxGluing_nat hΓ).substTyping hSbN
  refine ctxConsPred_iff.mpr
    ⟨substTyping_ext hτ hT.typing_escape heTy, ?_, a', P', El', ?_, hGa', ?_, ?_⟩
  · simpa only [substComp_shift_ext, envDrop_envExt] using hSbN
  · simpa only [envDrop_envExt] using hEvT
  · simpa only [substComp_shift_ext] using hPT
  · simpa only [substExt_zero, substComp_shift_ext, envExt_zero] using hEl

private theorem transfer_el_across_univPer {i j : ℕ} {a' a b : D}
    {P' P : TyPred} {El' El : TmPred} {R : D → D → Prop} {Γ : Ctx} {t S : Exp}
    (hGa' : UnivGluing j a' P' El') (hGa : UnivGluing i a P El)
    (hU : UnivPer i a' a R) (hPS : P Γ S) (hEl' : El' Γ t S b) :
    El Γ t S b := by
  rcases hGa'.exists_cumul (Nat.le_max_right i j) with ⟨Pm, Elm, hGa'm⟩
  have hElm : Elm Γ t S b := (hGa'.cumul (Nat.le_max_right i j) hGa'm).2.1 hEl'
  have hGam : UnivGluing (max i j) a Pm Elm :=
    UnivGluing.of_univPer (hU.cumul (Nat.le_max_left i j)) hGa'm
  exact hGa.transfer_level hGam hPS hElm

private theorem evalSubst_recStep (ρ : Env) (a₀ b₀ : D) :
    EvalSubst recStepMotiveSubst (envExt (envExt ρ a₀) b₀) (envExt ρ (.su a₀)) :=
  evalSubst_iff.mpr fun
    | 0 => Eval.su (Eval.var 1 (envExt (envExt ρ a₀) b₀))
    | x + 1 => Eval.var (x + 2) (envExt (envExt ρ a₀) b₀)

private theorem motive_substSingle_per {Γ Δ : Ctx} {T u : Exp} {i : ℕ}
    {Sb : SbPred} {σ : Subst} {ρ : Env} {b A₁ A₂ : D}
    (hTTy : Typing (.nat :: Γ) T (.ty i)) (huTy : Typing Γ u .nat)
    (hΓ : CtxGluing Γ Sb) (hSb : Sb Δ σ ρ)
    (huEv : Eval u ρ b)
    (hSubEv : Eval (T.subst (substSingle u)) ρ A₁)
    (hExtEv : Eval T (envExt ρ b) A₂) :
    ∃ R_T : D → D → Prop, UnivPer i A₁ A₂ R_T := by
  rcases hΓ.ctxWf.semCtxWf.ctxPer with ⟨R_Γ, hPerΓ⟩
  have hρρ : R_Γ ρ ρ := hΓ.env_in_per hPerΓ hSb
  have hSub : SemSubstEq Γ (substSingle u) (substSingle u) (.nat :: Γ) :=
    Typing.semSubstEq_single (Typing.nWf hΓ.ctxWf) huTy
  rcases hTTy.semTermEq.ty_unpack hPerΓ hSub hρρ with
    ⟨ρ_1, _, B₁, B₂, _, _, R_T, hEv1, _, hB₁, hB₂, _, _, hRelB⟩
  cases hEv1.det (evalSubst_single huEv)
  cases hSubEv.det hB₁
  cases hExtEv.det hB₂
  exact ⟨R_T, hRelB.r12⟩

private theorem motive_recStep_per {Γ Δ' : Ctx} {T : Exp} {i : ℕ}
    {Sb_NT : SbPred} {τ : Subst} {ρ : Env} {a₀ b₀ A₁ A₂ : D}
    (hTTy : Typing (.nat :: Γ) T (.ty i))
    (hΓ_NT : CtxGluing (T :: .nat :: Γ) Sb_NT)
    (hSb_NT : Sb_NT Δ' τ (envExt (envExt ρ a₀) b₀))
    (hSubEv : Eval (T.subst recStepMotiveSubst) (envExt (envExt ρ a₀) b₀) A₁)
    (hExtEv : Eval T (envExt ρ (.su a₀)) A₂) :
    ∃ R_s : D → D → Prop, UnivPer i A₁ A₂ R_s := by
  rcases hΓ_NT.ctxWf.semCtxWf.ctxPer with ⟨R_NT, hPerNT⟩
  have hνν : R_NT (envExt (envExt ρ a₀) b₀) (envExt (envExt ρ a₀) b₀) :=
    hΓ_NT.env_in_per hPerNT hSb_NT
  rcases hTTy.semTermEq.ty_unpack hPerNT hTTy.semSubstEq_recStepMotiveSubst hνν with
    ⟨ρ_m, _, B₁, B₂, _, _, R_s, hEvm, _, hB₁, hB₂, _, _, hRelB⟩
  cases hEvm.det (evalSubst_recStep ρ a₀ b₀)
  cases hSubEv.det hB₁
  cases hExtEv.det hB₂
  exact ⟨R_s, hRelB.r12⟩

private theorem motive_type_gluing_at_val {Γ Δ : Ctx} {T u : Exp} {i : ℕ}
    {Sb : SbPred} {σ : Subst} {ρ : Env} {v a : D} {P : TyPred} {El : TmPred}
    (hT : SemTyping (.nat :: Γ) T (.ty i))
    (hΓ : CtxGluing Γ Sb) (hSb : Sb Δ σ ρ)
    (hVal : NatValPred Δ .nat u v)
    (hEvT : Eval T (envExt ρ v) a) (hGa : UnivGluing i a P El) :
    P Δ (T.subst (substExt σ u)) := by
  have hSbN := ctxGluing_nat_mem hΓ hSb hVal
  rcases hT.ty_unpack (ctxGluing_nat hΓ) hSbN with ⟨a₀, P₀, El₀, hEvT₀, hGa₀, hP₀⟩
  cases hEvT.det hEvT₀
  exact (hGa₀.functional hGa).1.mp hP₀

private theorem perNe_recN {Γ Δ : Ctx} {T z s : Exp} {i : ℕ}
    {Sb : SbPred} {σ : Subst} {ρ : Env} {az : D} {e : Dn}
    (hTTy : Typing (.nat :: Γ) T (.ty i))
    (hzTy : Typing Γ z (T.subst (substSingle .ze)))
    (hsTy : Typing (T :: .nat :: Γ) s (T.subst recStepMotiveSubst))
    (hΓ : CtxGluing Γ Sb) (hSb : Sb Δ σ ρ)
    (hEvz : Eval z ρ az) (he : PerNe e e) :
    PerNe (.recN T az s ρ e) (.recN T az s ρ e) := by
  have hTSem : SemTermEq (.nat :: Γ) T T (.ty i) := hTTy.semTermEq
  have hzSem : SemTermEq Γ z z (T.subst (substSingle .ze)) := hzTy.semTermEq
  have hsSem : SemTermEq (T :: .nat :: Γ) s s (T.subst recStepMotiveSubst) := hsTy.semTermEq
  rcases hzSem.ctxPer with ⟨R_Γ, hPerΓ⟩
  rcases hTSem.ctxPer with ⟨R_ΓN, hPerΓN⟩
  rcases hsSem.ctxPer with ⟨R_ΓNT, hPerΓNT⟩
  have hρρ : R_Γ ρ ρ := hΓ.env_in_per hPerΓ hSb
  have hEnvNat : ∀ {c : D}, PerNat c c → R_ΓN (envExt ρ c) (envExt ρ c) :=
    fun hc => hPerΓN.envExt_mem_of_eval hPerΓ hρρ (Eval.n ρ)
      (UnivPer.uNat (i := 0) (RelEquiv.refl PerNat)) hc
  refine perNe_iff.mpr fun m => ?_
  have h_lm : PerNat (.up .n (.var m)) (.up .n (.var m)) := PerNat.ne (PerNe.var m)
  rcases hTSem.ty_inst_id hPerΓN (hEnvNat h_lm) with ⟨Ax, Ax', R_x, hAx, hAx', hUx⟩
  cases hAx.det hAx'
  rcases perTy_iff.mp hUx.readback_ty (m + 1) with ⟨WT, hWT, _⟩
  rcases hTSem.ty_inst_id hPerΓN (hEnvNat PerNat.ze) with ⟨Az, Az₂, R_z, hAz, hAz₂, hUz⟩
  cases hAz.det hAz₂
  rcases hzSem.inst_id hPerΓ hρρ with
    ⟨_, Az', Az'₂, az₀, az₀', R_z0, hEvTze, hEvTze₂, hUz0, hEvz0, hEvz0', haz0⟩
  cases hEvTze.det hEvTze₂
  cases hEvz.det hEvz0
  cases hEvz.det hEvz0'
  rcases motive_substSingle_per hTTy (Typing.zeI hΓ.ctxWf) hΓ hSb (Eval.ze ρ) hEvTze hAz with
    ⟨R_zbr, hUzbr⟩
  have haz_z : R_z az az :=
    (((UnivPer.functional hUz0 hUzbr).trans (UnivPer.functional hUzbr.symm hUz)).iff az az).mp haz0
  rcases perNf_iff.mp (hUz.readback_nf haz_z) m with ⟨wz, hwz, _⟩
  rcases hTSem.ty_inst_id hPerΓN (hEnvNat (PerNat.su h_lm)) with ⟨As, As₂, R_s, hAs, hAs₂, hUs⟩
  cases hAs.det hAs₂
  have h_lm1 : R_x (.up Ax (.var (m + 1))) (.up Ax (.var (m + 1))) :=
    hUx.ne_in_rel (PerNe.var (m + 1))
  have hEnvStep : R_ΓNT (envExt (envExt ρ (.up .n (.var m))) (.up Ax (.var (m + 1))))
      (envExt (envExt ρ (.up .n (.var m))) (.up Ax (.var (m + 1)))) :=
    hPerΓNT.envExt_mem_of_eval hPerΓN (hEnvNat h_lm) hAx hUx h_lm1
  rcases hsSem.inst_id hPerΓNT hEnvStep with
    ⟨_, As', As'₂, bs, bs₂, R_s0, hEvTs, hEvTs₂, hUs0, hbs, hbs₂, hbs0⟩
  cases hEvTs.det hEvTs₂
  cases hbs.det hbs₂
  rcases hTSem.ty_unpack hPerΓNT hTTy.semSubstEq_recStepMotiveSubst hEnvStep with
    ⟨ρ_m, _, B₁, B₂, _, _, R_sbr, hEvm, _, hB₁, hB₂, _, _, hRelB⟩
  cases hEvm.det (evalSubst_recStep ρ (.up .n (.var m)) (.up Ax (.var (m + 1))))
  cases hEvTs.det hB₁
  cases hAs.det hB₂
  have hbs_s : R_s bs bs :=
    (((UnivPer.functional hUs0 hRelB.r12).trans
      (UnivPer.functional hRelB.r12.symm hUs)).iff bs bs).mp hbs0
  rcases perNf_iff.mp (hUs.readback_nf hbs_s) (m + 2) with ⟨ws, hws, _⟩
  rcases perNe_iff.mp he m with ⟨u, hu, _⟩
  have hRead : ReadNe m (.recN T az s ρ e) (.elimN WT wz ws u) :=
    ReadNe.recN hAx hWT hAz hwz hbs hAs hws hu
  exact ⟨.elimN WT wz ws u, hRead, hRead⟩

private theorem nePred_recN {Γ Δ : Ctx} {T z s tStar : Exp} {i : ℕ}
    {Sb : SbPred} {σ : Subst} {ρ : Env} {az : D} {e : Dn}
    (hT : SemTyping (.nat :: Γ) T (.ty i))
    (hz : SemTyping Γ z (T.subst (substSingle .ze)))
    (hs : SemTyping (T :: .nat :: Γ) s (T.subst recStepMotiveSubst))
    (hΓ : CtxGluing Γ Sb) (hSb : Sb Δ σ ρ)
    (hNe : NePred Δ tStar .nat e)
    (hEvz : Eval z ρ az) :
    NePred Δ (.elimN (T.subst (substQ σ)) (z.subst σ) (s.subst (substQ (substQ σ))) tStar)
      (T.subst (substExt σ tStar)) (.recN T az s ρ e) := by
  have hTTy : Typing (.nat :: Γ) T (.ty i) := hT.typing_escape
  have hzTy : Typing Γ z (T.subst (substSingle .ze)) := hz.typing_escape
  have hsTy : Typing (T :: .nat :: Γ) s (T.subst recStepMotiveSubst) := hs.typing_escape
  have hσ : SubstTyping Δ σ Γ := hΓ.substTyping hSb
  have hΔ : CtxWf Δ := hσ.ctxWf_left
  rcases elimN_subst_typing_parts hTTy hzTy hsTy hσ with ⟨hTσ, hzσ, hsσ⟩
  rcases nePred_iff.mp hNe with ⟨htStarTy, hePer, hNeK⟩
  have hETy : Typing Δ
      (.elimN (T.subst (substQ σ)) (z.subst σ) (s.subst (substQ (substQ σ))) tStar)
      (T.subst (substExt σ tStar)) := by
    rw [← T.subst_substQ_substSingle σ tStar]
    exact Typing.nE hTσ hzσ hsσ htStarTy
  have hPerRec : PerNe (.recN T az s ρ e) (.recN T az s ρ e) :=
    perNe_recN hTTy hzTy hsTy hΓ hSb hEvz hePer
  have hΓ_N := ctxGluing_nat hΓ
  have hΓ_NT := ctxGluing_motive hΓ hT
  -- Zero-branch glued value `az` in `Δ`
  rcases semTyping_iff.mp hz with ⟨kz, hzk⟩
  rcases hzk.inst hΓ hSb with ⟨Az', az₀, Pz', Elz', hEvTze_sub, hEvz₀, hGAz', _, hElz'⟩
  cases hEvz.det hEvz₀
  have hSbN_ze := ctxGluing_nat_mem hΓ hSb (NatValPred.ze (TermEq.zeCong hΔ))
  rcases hT.ty_unpack hΓ_N hSbN_ze with ⟨Az, Pz, Elz, hAz, hGAz, hPz⟩
  rcases motive_substSingle_per hTTy (Typing.zeI hΓ.ctxWf) hΓ hSb (Eval.ze ρ) hEvTze_sub hAz with
    ⟨_, hUz⟩
  rw [subst_ze_ext_eq T σ] at hElz'
  have hElz : Elz Δ (z.subst σ) (T.subst (substExt σ .ze)) az :=
    transfer_el_across_univPer hGAz' hGAz hUz hPz hElz'
  have hNfz : NfPred Az Δ (z.subst σ) (T.subst (substExt σ .ze)) az :=
    hGAz.el_enters_nf hElz
  refine nePred_iff.mpr ⟨hETy, hPerRec, fun {Δ'' φ} hφ => ?_⟩
  let n : ℕ := Δ''.length
  have hΔ'' : CtxWf Δ'' := hφ.ctxWf_left
  have hΔ''N : CtxWf (.nat :: Δ'') := CtxWf.ext hΔ'' (Typing.nWf hΔ'')
  have hShiftN : KripkeWk (.nat :: Δ'') wkShift Δ'' :=
    KripkeWk.single_shift hΔ'' (Typing.nWf hΔ'')
  -- 1. Neutral scrutinee readback at `n`
  rcases hNeK hφ with ⟨ue, hue, hEque⟩
  rw [Exp.wk_nat] at hEque
  -- 2. Zero-branch readback at `n`
  rcases (nfPred_iff.mp hNfz).2.2 hφ with ⟨wz, hwz, hEqwz_raw⟩
  have hEqwz : TermEq Δ'' ((z.subst σ).wk φ) wz
      (((T.subst (substQ σ)).wk (wkQ φ)).subst (substSingle .ze)) := by
    rwa [subst_wkQ_substSingle_ze T σ φ]
  -- 3. Motive readback at `n + 1` in `.nat :: Δ''`
  have hSb_φN : Sb (.nat :: Δ'') (substWk (substWk σ φ) wkShift) ρ :=
    hΓ.mono (hΓ.mono hSb hφ) hShiftN
  have hVal_var0 : NatValPred (.nat :: Δ'') .nat (.var 0) (.up .n (.var n)) := by
    simpa only [Exp.wk_nat] using NatValPred.ne (NePred.var_zero (Typing.nWf hΔ''))
  have hτ₁_eq : substExt (substWk (substWk σ φ) wkShift) (.var 0) =
      substWk (substQ σ) (wkQ φ) := by
    rw [← substQ_eq_substExt, substQ_substWk]
  have hSbN_1 : CtxConsPred 0 Γ .nat Sb (.nat :: Δ'')
      (substWk (substQ σ) (wkQ φ)) (envExt ρ (.up .n (.var n))) := by
    rw [← hτ₁_eq]
    exact ctxGluing_nat_mem hΓ hSb_φN hVal_var0
  rcases hT.ty_unpack hΓ_N hSbN_1 with ⟨Ax, Px, Elx, hAx, hGAx, hPx_raw⟩
  have hPx : Px (.nat :: Δ'') ((T.subst (substQ σ)).wk (wkQ φ)) := by
    rwa [T.subst_wk (substQ σ) (wkQ φ)]
  rcases hGAx.ty_readback hPx (KripkeWk.id hΔ''N) with ⟨WT, hWT, hEqWT⟩
  rw [Exp.wk_id] at hEqWT
  -- 4. Step-branch readback at `n + 2` in `M_L :: .nat :: Δ''`
  let ML : Exp := (T.subst (substQ σ)).wk (wkQ φ)
  have hML_Ty : Typing (.nat :: Δ'') ML (.ty i) := hGAx.typ_escape hPx
  have hΔ_sWf : CtxWf (ML :: .nat :: Δ'') := CtxWf.ext hΔ''N hML_Ty
  have hShiftML : KripkeWk (ML :: .nat :: Δ'') wkShift (.nat :: Δ'') :=
    KripkeWk.single_shift hΔ''N hML_Ty
  have hSbN_1wk : CtxConsPred 0 Γ .nat Sb (ML :: .nat :: Δ'')
      (substWk (substWk (substQ σ) (wkQ φ)) wkShift) (envExt ρ (.up .n (.var n))) :=
    hΓ_N.mono hSbN_1 hShiftML
  have hPx_wk : Px (ML :: .nat :: Δ'') (ML.wk wkShift) := hGAx.mono_ty hPx hShiftML
  have hElx_var0 : Elx (ML :: .nat :: Δ'') (.var 0)
      (T.subst (substWk (substWk (substQ σ) (wkQ φ)) wkShift)) (.up Ax (.var (n + 1))) := by
    have hML_wk : T.subst (substWk (substWk (substQ σ) (wkQ φ)) wkShift) = ML.wk wkShift := by
      rw [← T.subst_wk, ← T.subst_wk (substQ σ) (wkQ φ)]
    rw [hML_wk]
    exact hGAx.ne_enters_el hPx_wk (NePred.var_zero hML_Ty)
  have hτ₂_eq : substExt (substWk (substWk (substQ σ) (wkQ φ)) wkShift) (.var 0) =
      substWk (substQ (substQ σ)) (wkQ (wkQ φ)) := by
    rw [← substQ_eq_substExt, substQ_substWk]
  have hSbNT_2 : CtxConsPred i (.nat :: Γ) T (CtxConsPred 0 Γ .nat Sb) (ML :: .nat :: Δ'')
      (substWk (substQ (substQ σ)) (wkQ (wkQ φ)))
      (envExt (envExt ρ (.up .n (.var n))) (.up Ax (.var (n + 1)))) := by
    rw [← hτ₂_eq]
    exact ctxGluing_motive_mem hΓ hT hSbN_1wk hAx hGAx hElx_var0
  rcases semTyping_iff.mp hs with ⟨ks, hsk⟩
  rcases hsk.inst hΓ_NT hSbNT_2 with ⟨As', bs, Ps', Els', hEvTs_sub, hbs, hGAs', _, hEls'⟩
  have hψ₂ : KripkeWk (ML :: .nat :: Δ'') (wkComp φ (wkComp wkShift wkShift)) Δ := by
    rw [← wkComp_assoc]
    exact (hφ.shift (Typing.nWf hΔ'')).shift hML_Ty
  have hSb_ψ₂ : Sb (ML :: .nat :: Δ'') (substWk σ (wkComp φ (wkComp wkShift wkShift))) ρ :=
    hΓ.mono hSb hψ₂
  have hVal_var1 : NatValPred (ML :: .nat :: Δ'') .nat (.var 1) (.up .n (.var n)) := by
    simpa only [Exp.wk_nat, Exp.wk_var, wkShift_apply] using hVal_var0.wk hShiftML
  have hVal_su1 : NatValPred (ML :: .nat :: Δ'') .nat (.su (.var 1)) (.su (.up .n (.var n))) :=
    NatValPred.su hVal_var1 (Typing.suI hVal_var1.typing).refl
  have hSbN_su := ctxGluing_nat_mem hΓ hSb_ψ₂ hVal_su1
  rcases hT.ty_unpack hΓ_N hSbN_su with ⟨As, Ps, Els, hAs, hGAs, hPs_raw⟩
  have hPs : Ps (ML :: .nat :: Δ'') (ML.subst recStepMotiveSubst) := by
    have hML_step : ML.subst recStepMotiveSubst =
        T.subst (substExt (substWk σ (wkComp φ (wkComp wkShift wkShift))) (.su (.var 1))) := by
      dsimp only [ML]
      rw [T.subst_wk (substQ σ) (wkQ φ), T.subst_subst, substComp_wkQ_recStep_eq]
    rwa [hML_step]
  rcases motive_recStep_per hTTy hΓ_NT hSbNT_2 hEvTs_sub hAs with ⟨_, hUs⟩
  rw [← s.subst_wk (substQ (substQ σ)) (wkQ (wkQ φ)),
    subst_recStep_wkQ2_eq T σ φ] at hEls'
  have hEls : Els (ML :: .nat :: Δ'') ((s.subst (substQ (substQ σ))).wk (wkQ (wkQ φ)))
      (ML.subst recStepMotiveSubst) bs :=
    transfer_el_across_univPer hGAs' hGAs hUs hPs hEls'
  rcases (nfPred_iff.mp (hGAs.el_enters_nf hEls)).2.2 (KripkeWk.id hΔ_sWf) with
    ⟨ws, hws, hEqws⟩
  rw [Exp.wk_id, Exp.wk_id] at hEqws
  -- 5. Assemble `ReadNe.recN` and `TermEq.recCong`
  have hReadRec : ReadNe n (.recN T az s ρ e) (.elimN WT wz ws ue) :=
    ReadNe.recN hAx hWT hAz hwz hbs hAs hws hue
  have hCong : TermEq Δ''
      ((Exp.elimN (T.subst (substQ σ)) (z.subst σ) (s.subst (substQ (substQ σ))) tStar).wk φ)
      (.elimN WT wz ws ue)
      ((T.subst (substExt σ tStar)).wk φ) := by
    rw [Exp.wk_elimN, ← subst_wkQ_substSingle_wk T σ φ tStar]
    exact TermEq.recCong hEqWT hEqwz hEqws hEque
  exact ⟨.elimN WT wz ws ue, hReadRec, hCong⟩

/-! ## Section 7.7: Semantic `N-E` Helper, `N-E`, and `Subsump` -/

/-- Recursive natural-number elimination helper in the Kripke gluing model: given semantic typing
of the motive `T`, zero branch `z`, and step branch `s`, together with a glued substitution
`Sb Δ σ ρ` and a glued natural-number scrutinee `NatTermPred i Δ tStar .nat b`, evaluating the
recursor `rec(b, T, z, s, ρ)` terminates at a value `r` inhabiting the term gluing predicate `El`
of `⟦T⟧(ρ, b/x) ↘ a` at type `T[σ, tStar/x]`. -/
theorem semTyping_rec_helper {Γ Δ : Ctx} {T z s tStar : Exp} {i : ℕ}
    {Sb : SbPred} {σ : Subst} {ρ : Env} {b a : D} {P : TyPred} {El : TmPred}
    (hT : SemTyping (.nat :: Γ) T (.ty i))
    (hz : SemTyping Γ z (T.subst (substSingle .ze)))
    (hs : SemTyping (T :: .nat :: Γ) s (T.subst recStepMotiveSubst))
    (hΓ : CtxGluing Γ Sb)
    (hSb : Sb Δ σ ρ)
    (htStar : NatTermPred i Δ tStar .nat b)
    (hEvT : Eval T (envExt ρ b) a)
    (hGa : UnivGluing i a P El) :
    ∃ r : D,
      EvalRec b T z s ρ r ∧
      El Δ (.elimN (T.subst (substQ σ)) (z.subst σ) (s.subst (substQ (substQ σ))) tStar)
        (T.subst (substExt σ tStar)) r := by
  have hTTy : Typing (.nat :: Γ) T (.ty i) := hT.typing_escape
  have hzTy : Typing Γ z (T.subst (substSingle .ze)) := hz.typing_escape
  have hsTy : Typing (T :: .nat :: Γ) s (T.subst recStepMotiveSubst) := hs.typing_escape
  have hσ : SubstTyping Δ σ Γ := hΓ.substTyping hSb
  have hΔ : CtxWf Δ := hσ.ctxWf_left
  rcases elimN_subst_typing_parts hTTy hzTy hsTy hσ with ⟨hTσ, hzσ, hsσ⟩
  have hΓ_N := ctxGluing_nat hΓ
  have hΓ_NT := ctxGluing_motive hΓ hT
  rcases natTermPred_iff.mp htStar with ⟨_, hVal⟩
  clear htStar
  induction hVal generalizing a P El with
  | @ze tStar hEqZe =>
    rcases semTyping_iff.mp hz with ⟨kz, hzk⟩
    rcases hzk.inst hΓ hSb with ⟨Az', rz, Pz', Elz', hEvTze_sub, hEvz, hGAz', _, hElz'⟩
    rcases motive_substSingle_per hTTy (Typing.zeI hΓ.ctxWf) hΓ hSb (Eval.ze ρ) hEvTze_sub hEvT
      with ⟨_, hUz⟩
    have hP_ze : P Δ (T.subst (substExt σ .ze)) :=
      motive_type_gluing_at_val hT hΓ hSb (NatValPred.ze (TermEq.zeCong hΔ)) hEvT hGa
    rw [subst_ze_ext_eq T σ] at hElz'
    have hEl_ze : El Δ (z.subst σ) (T.subst (substExt σ .ze)) rz :=
      transfer_el_across_univPer hGAz' hGa hUz hP_ze hElz'
    have hTyEq : TermEq Δ (T.subst (substExt σ .ze)) (T.subst (substExt σ tStar)) (.ty i) :=
      subst_head_eq hTTy hσ (by simpa only [Exp.subst_nat] using hEqZe.tmSym)
    have hEl_tStar : El Δ (z.subst σ) (T.subst (substExt σ tStar)) rz :=
      hGa.respects_tm_ty_eq hEl_ze hTyEq
    have hBeta : TermEq Δ
        (.elimN (T.subst (substQ σ)) (z.subst σ) (s.subst (substQ (substQ σ))) .ze)
        (z.subst σ) (T.subst (substExt σ tStar)) := by
      have hB := TermEq.nBetaZe hTσ hzσ hsσ
      rw [T.subst_substQ_substSingle σ .ze] at hB
      exact hB.conv_eq hTyEq
    have hCong : TermEq Δ
        (.elimN (T.subst (substQ σ)) (z.subst σ) (s.subst (substQ (substQ σ))) tStar)
        (.elimN (T.subst (substQ σ)) (z.subst σ) (s.subst (substQ (substQ σ))) .ze)
        (T.subst (substExt σ tStar)) := by
      rw [← T.subst_substQ_substSingle σ tStar]
      exact TermEq.recCong hTσ.refl hzσ.refl hsσ.refl hEqZe
    have hEEq : TermEq Δ
        (.elimN (T.subst (substQ σ)) (z.subst σ) (s.subst (substQ (substQ σ))) tStar)
        (z.subst σ) (T.subst (substExt σ tStar)) :=
      TermEq.tmTrans hCong hBeta
    exact ⟨rz, EvalRec.ze T s hEvz, hGa.respects_tm_eq hEl_tStar hEEq.tmSym⟩
  | @su tStar tStar' b' hVal' hEqSu ih =>
    have hSbN' := ctxGluing_nat_mem hΓ hSb hVal'
    rcases hT.ty_unpack hΓ_N hSbN' with ⟨a', P', El', hEvT', hGa', _⟩
    rcases ih hEvT' hGa' with ⟨r', hRec', hEl'⟩
    let E' : Exp := .elimN (T.subst (substQ σ)) (z.subst σ) (s.subst (substQ (substQ σ))) tStar'
    have hSb_step := ctxGluing_motive_mem hΓ hT hSbN' hEvT' hGa' hEl'
    rcases semTyping_iff.mp hs with ⟨ks, hsk⟩
    rcases hsk.inst hΓ_NT hSb_step with
      ⟨a_su, rs, P_su, El_su, hEvTsu_sub, hEvs, hGa_su, _, hEl_su⟩
    rcases motive_recStep_per hTTy hΓ_NT hSb_step hEvTsu_sub hEvT with ⟨_, hUs⟩
    have hValSu : NatValPred Δ .nat (.su tStar') (.su b') :=
      NatValPred.su hVal' (Typing.suI hVal'.typing).refl
    have hP_su : P Δ (T.subst (substExt σ (.su tStar'))) :=
      motive_type_gluing_at_val hT hΓ hSb hValSu hEvT hGa
    rw [subst_recStepMotiveSubst_ext_step T σ tStar' E'] at hEl_su
    have hEl_rs_su : El Δ (s.subst (substExt (substExt σ tStar') E'))
        (T.subst (substExt σ (.su tStar'))) rs :=
      transfer_el_across_univPer hGa_su hGa hUs hP_su hEl_su
    have hTyEq : TermEq Δ (T.subst (substExt σ (.su tStar')))
        (T.subst (substExt σ tStar)) (.ty i) :=
      subst_head_eq hTTy hσ (by simpa only [Exp.subst_nat] using hEqSu.tmSym)
    have hEl_rs_tStar : El Δ (s.subst (substExt (substExt σ tStar') E'))
        (T.subst (substExt σ tStar)) rs :=
      hGa.respects_tm_ty_eq hEl_rs_su hTyEq
    have hBeta : TermEq Δ
        (.elimN (T.subst (substQ σ)) (z.subst σ) (s.subst (substQ (substQ σ))) (.su tStar'))
        (s.subst (substExt (substExt σ tStar') E'))
        (T.subst (substExt σ tStar)) := by
      have hB := TermEq.nBetaSu hTσ hzσ hsσ hVal'.typing
      rw [subst_substQ2_substDouble_eq s σ tStar' E',
        T.subst_substQ_substSingle σ (.su tStar')] at hB
      exact hB.conv_eq hTyEq
    have hCong : TermEq Δ
        (.elimN (T.subst (substQ σ)) (z.subst σ) (s.subst (substQ (substQ σ))) tStar)
        (.elimN (T.subst (substQ σ)) (z.subst σ) (s.subst (substQ (substQ σ))) (.su tStar'))
        (T.subst (substExt σ tStar)) := by
      rw [← T.subst_substQ_substSingle σ tStar]
      exact TermEq.recCong hTσ.refl hzσ.refl hsσ.refl hEqSu
    have hEEq : TermEq Δ
        (.elimN (T.subst (substQ σ)) (z.subst σ) (s.subst (substQ (substQ σ))) tStar)
        (s.subst (substExt (substExt σ tStar') E'))
        (T.subst (substExt σ tStar)) :=
      TermEq.tmTrans hCong hBeta
    exact ⟨rs, EvalRec.su hRec' hEvs, hGa.respects_tm_eq hEl_rs_tStar hEEq.tmSym⟩
  | @ne tStar e hNe =>
    rcases semTyping_iff.mp hz with ⟨kz, hzk⟩
    rcases hzk.inst hΓ hSb with ⟨_, az, _, _, _, hEvz, _, _, _⟩
    have hPS : P Δ (T.subst (substExt σ tStar)) :=
      motive_type_gluing_at_val hT hΓ hSb (NatValPred.ne hNe) hEvT hGa
    have hNeRec := nePred_recN hT (semTyping_iff.mpr ⟨kz, hzk⟩) hs hΓ hSb hNe hEvz
    exact ⟨.up a (.recN T az s ρ e), EvalRec.ne s hEvz hEvT, hGa.ne_enters_el hPS hNeRec⟩

/-- Semantic natural-number elimination rule (`N-E`) in the Kripke gluing model:
if `Γ, x : Nat ⊩ T : Ty_i`, `Γ ⊩ z : T[ze/x]`, `Γ, x : Nat, y : T ⊩ s : T[⇑ ∘ ⇑, su(x_1)/x]`,
and `Γ ⊩ t : Nat`, then `Γ ⊩ elim_N(x. T, z, x y. s, t) : T[t/x]`. -/
theorem semTyping_rec {Γ : Ctx} {T z s t : Exp} {i : ℕ}
    (hT : SemTyping (.nat :: Γ) T (.ty i))
    (hz : SemTyping Γ z (T.subst (substSingle .ze)))
    (hs : SemTyping (T :: .nat :: Γ) s (T.subst recStepMotiveSubst))
    (ht : SemTyping Γ t .nat) :
    SemTyping Γ (.elimN T z s t) (T.subst (substSingle t)) := by
  have hTTy : Typing (.nat :: Γ) T (.ty i) := hT.typing_escape
  have htTy : Typing Γ t .nat := ht.typing_escape
  rcases semTyping_iff.mp ht with ⟨_, ht_at⟩
  rcases semTypingAt_iff.mp ht_at with ⟨Sb, hΓ, hBodyt⟩
  refine semTyping_iff.mpr ⟨i, semTypingAt_iff.mpr ⟨Sb, hΓ, fun {Δ σ ρ} hSb => ?_⟩⟩
  have hΔ : CtxWf Δ := (hΓ.substTyping hSb).ctxWf_left
  rcases hBodyt hSb with ⟨aN, b, PN, ElN, hEvNat, hEvt, hGN, _, hElt⟩
  cases hEvNat.det (Eval.n ρ)
  rcases univGluing_nat_iff.mp hGN with ⟨_, hElNEq⟩
  rw [Exp.subst_nat] at hElt
  rcases natTermPred_iff.mp (hElNEq.mp hElt) with ⟨_, hVal⟩
  have htStar : NatTermPred i Δ (t.subst σ) .nat b :=
    natTermPred_iff.mpr ⟨natTypePred_nat i hΔ, hVal⟩
  have hSbN := ctxGluing_nat_mem hΓ hSb hVal
  rcases hT.ty_unpack (ctxGluing_nat hΓ) hSbN with ⟨a_T, P_T, El_T, hEvT_ext, hGa_T, hPT⟩
  rcases semTyping_rec_helper hT hz hs hΓ hSb htStar hEvT_ext hGa_T with ⟨r, hRec, hEl_r⟩
  rcases hΓ.ctxWf.semCtxWf.ctxPer with ⟨R_Γ, hPerΓ⟩
  have hρρ : R_Γ ρ ρ := hΓ.env_in_per hPerΓ hSb
  have hSubSingle : SemSubstEq Γ (substSingle t) (substSingle t) (.nat :: Γ) :=
    Typing.semSubstEq_single (Typing.nWf hΓ.ctxWf) htTy
  rcases hTTy.semTermEq.ty_unpack hPerΓ hSubSingle hρρ with
    ⟨ρ_1, _, A₁, A₂, _, _, _, hEv1, _, hA₁, hA₂, _, _, hRelA⟩
  cases hEv1.det (evalSubst_single hEvt)
  cases hEvT_ext.det hA₂
  have hGA₁ : UnivGluing i A₁ P_T El_T := UnivGluing.of_univPer hRelA.r12.symm hGa_T
  rw [← subst_single_ext_eq T σ t] at hPT hEl_r
  exact ⟨A₁, r, P_T, El_T, hA₁, Eval.recN hEvt hRec, hGA₁, hPT, hEl_r⟩

/-- Semantic subsumption rule (`Subsump`) in the Kripke gluing model:
if `Γ ⊩ t : S`, `Γ ⊩ T : Ty_i`, and `Γ ⊢ S ≲ T`, then `Γ ⊩ t : T`. -/
theorem semTyping_subsump {Γ : Ctx} {t S T : Exp} {i : ℕ}
    (ht : SemTyping Γ t S)
    (hT : SemTyping Γ T (.ty i))
    (hSub : Subtyping Γ S T) :
    SemTyping Γ t T := by
  rcases semTyping_iff.mp ht with ⟨i_S, htS⟩
  rcases semSubtyJudge_iff.mp hSub.semSubtyJudge with ⟨i_sub, hSub_at⟩
  rcases semSubtyJudgeAt_iff.mp hSub_at with ⟨R_Γ, hPerΓ, hBodySub⟩
  let m : ℕ := max (max i_S i) i_sub
  have hiS_m : i_S ≤ m := le_trans (Nat.le_max_left i_S i) (Nat.le_max_left _ _)
  have hi_m : i ≤ m := le_trans (Nat.le_max_right i_S i) (Nat.le_max_left _ _)
  have hisub_m : i_sub ≤ m := Nat.le_max_right _ _
  have htS_m : SemTypingAt m Γ t S := htS.cumul hiS_m
  rcases semTypingAt_iff.mp htS_m with ⟨Sb, hΓ, hBodyt⟩
  refine semTyping_iff.mpr ⟨i, semTypingAt_iff.mpr ⟨Sb, hΓ, fun {Δ σ ρ} hSb => ?_⟩⟩
  rcases hBodyt hSb with ⟨a_S, b, P_S, El_S, hEvS, hEvt, hGS_m, _, hElS_m⟩
  rcases hT.ty_unpack hΓ hSb with ⟨a_T, P_T, El_T, hEvT, hGT, hPT⟩
  rcases hGT.exists_cumul hi_m with ⟨P_Tm, El_Tm, hGT_m⟩
  rcases hGT.cumul hi_m hGT_m with ⟨hRaiseTy, _, hLowerTm⟩
  have hρρ : R_Γ ρ ρ := hΓ.env_in_per hPerΓ hSb
  rcases hBodySub hPerΓ (semSubstEq_id hPerΓ) hρρ with
    ⟨ρ_1, ρ_2, _, A₂, B₂, _, hσ1, hσ2, _, hA₂, hB₂, _, _, _, hSemSub₀⟩
  cases hσ1.det (evalSubst_id ρ)
  cases hσ2.det (evalSubst_id ρ)
  cases hEvS.det hA₂
  cases hEvT.det hB₂
  have hSemSub_m : SemSubty m a_S a_T := hSemSub₀.cumul hisub_m
  have hElTm : El_Tm Δ (t.subst σ) (T.subst σ) b :=
    hGS_m.subty_tm_transfer hGT_m hSemSub_m (hRaiseTy hPT) hElS_m
  exact ⟨a_T, b, P_T, El_T, hEvT, hEvt, hGT, hPT, hLowerTm hPT hElTm⟩

end Papers.arxiv_2610_21131
