module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jason Z. S. Hu, "Normalization by Evaluation with Substitutions as Operations",
arXiv:2610.21131 (v1), https://arxiv.org/abs/2610.21131v1. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2610_21131.CompletenessSubst
public import Papers.arxiv_2610_21131.SubstEquiv
import Papers.arxiv_2610_21131.AnnotatedEquiv
import Papers.arxiv_2610_21131.CompletenessRecRule
import Papers.arxiv_2610_21131.CompletenessBetaSub

/-!
# Fundamental Theorem and Completeness of Normalization by Evaluation

This module formalizes the semantic successor-recursion computation rule
(`sec_comp.tex:5253–5504`), the Fundamental Theorem of the PER model
(`sec_comp.tex:5856–5877`), semantic soundness of syntactic substitution typing and
equivalence, and Completeness of Normalization by Evaluation (`sec_comp.tex:5879–5930`)
of Jason Z. S. Hu, *"Normalization by Evaluation with Substitutions as Operations"*
(`arXiv:2610.21131v1`), under standard Lean axioms.

## Main declarations

* `semTermEq_rec_su`: semantic `N-β-Su` computation rule relating
  `elim_N(x.T, z, x y.s, su(t))` to `s[t/x, elim_N(x.T, z, x y.s, t)/y]` at type `T[su(t)/x]`.
* `fundamental_completeness`, `CtxWf.semCtxWf`, `Typing.semTermEq`, `TermEq.semTermEq`,
  `Subtyping.semSubtyJudge`: the four-part Fundamental Theorem validating all derivable
  syntactic judgments in the PER model.
* `SubstEquiv.semSubstEq`, `SubstTyping.semSubstEq`, `Typing.semSubstEq_single`,
  `TermEq.semSubstEq_single`, `SubstTyping.semSubstEq_single`, `SubstTyping.semSubstEq_double`,
  `Typing.semSubstEq_recStepMotiveSubst`, `substTyping_unconstrained_not_semSubstEq`:
  semantic soundness of syntactic substitution typing and substitution equivalence, together
  with the witness showing out-of-domain termination is necessary on total `Subst := ℕ → Exp`.
* `TermEq.exists_common_nbe`, `Typing.exists_nbe_of_completeness`, `TermEq.nbe_eq`,
  `completeness_of_nbe`: judgmentally equal terms normalize to a common NbE normal form.

## Source correspondence

* Semantic `N-β-Su` rule (`\label{lem:fund-rec-su}`, `sec_comp.tex:5253–5504`):
  `semTermEq_rec_su`.
* Fundamental Theorem (`\label{thm:fundamental}`, `sec_comp.tex:5862–5876`):
  `fundamental_completeness`, `CtxWf.semCtxWf`, `Typing.semTermEq`, `TermEq.semTermEq`,
  `Subtyping.semSubtyJudge`.
* Completeness of NbE (`\label{thm:completeness}`, `sec_comp.tex:5883–5930`):
  `TermEq.exists_common_nbe`, `Typing.exists_nbe_of_completeness`, `TermEq.nbe_eq`,
  `completeness_of_nbe`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_21131

/-! ## Semantic Weakening and Substitution Helpers for `N-β-Su` -/

private theorem evalSubst_wkToSubst_comp {φ : Wk} {σ : Subst} {ρ ρ' : Env}
    (h : EvalSubst σ ρ ρ') :
    EvalSubst (substComp (wkToSubst φ) σ) ρ (evalWk φ ρ') :=
  evalSubst_iff.mpr fun x => h.eval (φ x)

private theorem SemSubstEq.comp_semWk {Γ Δ Δ' : Ctx} {σ σ' : Subst} {φ : Wk}
    (hσσ' : SemSubstEq Γ σ σ' Δ) (hφ : SemWk Δ φ Δ') :
    SemSubstEq Γ (substComp (wkToSubst φ) σ) (substComp (wkToSubst φ) σ') Δ' := by
  rcases semSubstEq_iff.mp hσσ' with ⟨R_Γ, R_Δ, hΓ, hΔ, hBody⟩
  rcases semWk_iff.mp hφ with ⟨R_Δ1, R_Δ', hΔ1, hΔ', hφ_map⟩
  have hEqΔ : RelEquiv R_Δ R_Δ1 := CtxPer.functional hΔ hΔ1
  refine semSubstEq_iff.mpr ⟨R_Γ, R_Δ', hΓ, hΔ', fun {Γ' R' ψ ρ ρ'} hΓ' hψ hρρ' => ?_⟩
  rcases hBody hΓ' hψ hρρ' with ⟨ρ₁, ρ₂, ρ₃, ρ₄, h1, h2, h3, h4, hRel⟩
  have h1' : EvalSubst (substWk (substComp (wkToSubst φ) σ) ψ) ρ (evalWk φ ρ₁) := by
    rw [substWk_eq_substComp, substComp_assoc, ← substWk_eq_substComp]
    exact evalSubst_wkToSubst_comp h1
  have h4' : EvalSubst (substWk (substComp (wkToSubst φ) σ') ψ) ρ' (evalWk φ ρ₄) := by
    rw [substWk_eq_substComp, substComp_assoc, ← substWk_eq_substComp]
    exact evalSubst_wkToSubst_comp h4
  exact ⟨evalWk φ ρ₁, evalWk φ ρ₂, evalWk φ ρ₃, evalWk φ ρ₄,
    h1', evalSubst_wkToSubst_comp h2, evalSubst_wkToSubst_comp h3, h4',
    relFour_iff.mpr
      ⟨hφ_map ((hEqΔ.iff _ _).mp hRel.r12),
       hφ_map ((hEqΔ.iff _ _).mp hRel.r23),
       hφ_map ((hEqΔ.iff _ _).mp hRel.r34)⟩⟩

private theorem SemTermEq.wk {Γ Δ : Ctx} {t t' T : Exp} {φ : Wk}
    (ht : SemTermEq Δ t t' T) (hφ : SemWk Γ φ Δ) :
    SemTermEq Γ (t.wk φ) (t'.wk φ) (T.wk φ) := by
  rcases semTermEq_iff.mp ht with ⟨i, htAt⟩
  rcases semTermEqAt_iff.mp htAt with ⟨R_Δ, hΔ, hBody⟩
  rcases semWk_iff.mp hφ with ⟨R_Γ, R_Δ1, hΓ, hΔ1, hφ_map⟩
  have hφ' : SemWk Γ φ Δ := semWk_iff.mpr ⟨R_Γ, R_Δ1, hΓ, hΔ1, hφ_map⟩
  have hφ_sub : SemSubstEq Γ (wkToSubst φ) (wkToSubst φ) Δ := semSubstEq_of_semWk hφ'
  refine semTermEq_iff.mpr
    ⟨i, semTermEqAt_iff.mpr ⟨R_Γ, hΓ, fun {Γ' R' σ σ' ρ ρ'} hΓ' hσσ' hρρ' => ?_⟩⟩
  rcases hσσ'.inst_id hΓ' hΓ hρρ' with ⟨ρ_σ, ρ_σ', hσ, hσ', hRel_ρσ⟩
  rcases hBody hΓ' (hσσ'.comp_semWk hφ') hρρ' with
    ⟨τ₁, τ₂, A₁, B₂, B₃, A₄, a₁, b₂, _, a₄, R_1,
      hτ1, hτ2, hA₁, hB₂, _, hA₄, hRelA1, ha₁, hb₂, _, ha₄, hRela1⟩
  cases hτ1.det (evalSubst_wkToSubst_comp hσ)
  cases hτ2.det (evalSubst_wkToSubst_comp hσ')
  rw [← T.wk_subst φ σ] at hA₁
  rw [← T.wk_subst φ σ'] at hA₄
  rw [← t.wk_subst φ σ] at ha₁
  rw [← t'.wk_subst φ σ'] at ha₄
  rcases hBody hΓ hφ_sub hRel_ρσ with
    ⟨υ₁, υ₂, A₂, C₂, C₃, A₃, a₂, c₂, _, a₃, R_2,
      hυ1, hυ2, hA₂, hC₂, _, hA₃, hRelA2, ha₂, hc₂, _, ha₃, hRela2⟩
  cases hυ1.det (evalSubst_wkToSubst φ ρ_σ)
  cases hυ2.det (evalSubst_wkToSubst φ ρ_σ')
  rw [← T.wk_eq_subst_wkToSubst φ] at hA₂ hA₃
  rw [← t.wk_eq_subst_wkToSubst φ] at ha₂
  rw [← t'.wk_eq_subst_wkToSubst φ] at ha₃
  cases hB₂.det hC₂
  cases hb₂.det hc₂
  have hPerU1 : IsPer (fun X Y => UnivPer i X Y R_1) := isPer_univPer
  have hEq12 : RelEquiv R_2 R_1 := UnivPer.functional hRelA2.r12.symm hRelA1.r23
  have hRelA2' : RelFour (fun X Y => UnivPer i X Y R_1) A₂ B₂ C₃ A₃ :=
    hRelA2.univPer_relEquiv hEq12
  have hRela2' : RelFour R_1 a₂ b₂ _ a₃ := hRela2.of_relEquiv hEq12
  have hA12 : UnivPer i A₁ A₂ R_1 := hRelA1.r12.trans (hRelA2'.r21 hPerU1)
  have hA23 : UnivPer i A₂ A₃ R_1 := hRelA2'.r14 hPerU1
  have hA34 : UnivPer i A₃ A₄ R_1 :=
    hPerU1.trans (hPerU1.symm hA23) (hPerU1.trans (hPerU1.symm hA12) (hRelA1.r14 hPerU1))
  have hPer1 : IsPer R_1 := hRelA1.r12.isPer
  have ha12 : R_1 a₁ a₂ := hPer1.trans hRela1.r12 (hRela2'.r21 hPer1)
  have ha23 : R_1 a₂ a₃ := hRela2'.r14 hPer1
  have ha34 : R_1 a₃ a₄ :=
    hPer1.trans (hPer1.symm ha23) (hPer1.trans (hPer1.symm ha12) (hRela1.r14 hPer1))
  exact ⟨ρ_σ, ρ_σ', A₁, A₂, A₃, A₄, a₁, a₂, a₃, a₄, R_1,
    hσ, hσ', hA₁, hA₂, hA₃, hA₄, relFour_iff.mpr ⟨hA12, hA23, hA34⟩,
    ha₁, ha₂, ha₃, ha₄, relFour_iff.mpr ⟨ha12, ha23, ha34⟩⟩

private theorem semTermEq_var0_nat_of_ctxPer {Γ : Ctx} {R : Env → Env → Prop}
    (hΓN : CtxPer (.nat :: Γ) (.nat :: Γ) R) :
    SemTermEq (.nat :: Γ) (.var 0) (.var 0) .nat := by
  refine SemTermEq.nat_pack hΓN (fun {Γ' R' τ τ' ρ ρ'} hΓ' hττ' hρρ' => ?_)
  rcases hττ'.inst_id hΓ' hΓN hρρ' with ⟨ρ_τ, ρ_τ', hτ, hτ', hRel⟩
  have h0 : PerNat (ρ_τ 0) (ρ_τ' 0) :=
    hΓN.ext_mem_head hRel (Eval.n _) (UnivPer.uNat (i := 0) (RelEquiv.refl PerNat))
  exact ⟨ρ_τ, ρ_τ', ρ_τ 0, ρ_τ 0, ρ_τ' 0, ρ_τ' 0,
    hτ, hτ', hτ.eval 0, Eval.var 0 ρ_τ, Eval.var 0 ρ_τ', hτ'.eval 0,
    relFour_iff.mpr ⟨isPer_perNat.self_left h0, h0, isPer_perNat.self_right h0⟩⟩

private theorem elimN_wk_shift_subst_ext (T z s μ_u : Exp) (μ : Subst) :
    (Exp.elimN (T.wk (wkQ wkShift)) (z.wk wkShift)
      (s.wk (wkQ (wkQ wkShift))) (.var 0)).subst (substExt μ μ_u) =
      Exp.elimN (T.subst (substQ μ)) (z.subst μ) (s.subst (substQ (substQ μ))) μ_u := by
  simp only [Exp.subst_elimN, Exp.subst_var, substExt_zero]
  congr 1
  · rw [Exp.wk_subst, wkToSubst_q, substQ_comp, substComp_shift_ext]
  · rw [Exp.wk_subst, substComp_shift_ext]
  · rw [Exp.wk_subst, wkToSubst_q, wkToSubst_q, substQ_comp, substQ_comp, substComp_shift_ext]

private theorem subst_recStepMotiveSubst_ext2 (T : Exp) (σ : Subst) (t e : Exp) :
    (T.subst recStepMotiveSubst).subst (substExt (substExt σ (t.subst σ)) e) =
      (T.subst (substSingle (.su t))).subst σ := by
  rw [T.subst_subst]
  have hEq : substComp recStepMotiveSubst (substExt (substExt σ (t.subst σ)) e) =
      substExt σ ((Exp.su t).subst σ) := by
    funext x
    cases x <;> rfl
  rw [hEq, ← T.subst_substQ_substSingle σ ((Exp.su t).subst σ), T.subst_ext_comm σ (.su t)]

private theorem subst_ext2_eq_substDouble_subst (s : Exp) (σ : Subst) (t e : Exp) :
    s.subst (substExt (substExt σ (t.subst σ)) (e.subst σ)) =
      (s.subst (substDouble t e)).subst σ := by
  rw [← s.subst_substQ_substQ_substDouble σ t e, s.subst_subst]
  congr 1
  funext x
  cases x with
  | zero => rfl
  | succ x =>
    cases x with
    | zero => rfl
    | succ x =>
      have h1 : substComp (wkToSubst wkShift) (substDouble (t.subst σ) (e.subst σ)) =
          substSingle (t.subst σ) := rfl
      have h2 : substComp (wkToSubst wkShift) (substSingle (t.subst σ)) = substId := rfl
      simp only [substComp_apply, substQ_succ, Exp.wk_subst, h1, h2, Exp.subst_id, substExt_succ]

private theorem semTermEq_elimN_var0 {Γ : Ctx} {T z s : Exp} {i : ℕ}
    (hT : SemTermEq (.nat :: Γ) T T (.ty i))
    (hz : SemTermEq Γ z z (T.subst (substSingle .ze)))
    (hs : SemTermEq (T :: .nat :: Γ) s s (T.subst recStepMotiveSubst)) :
    SemTermEq (.nat :: Γ)
      (.elimN (T.wk (wkQ wkShift)) (z.wk wkShift) (s.wk (wkQ (wkQ wkShift))) (.var 0))
      (.elimN (T.wk (wkQ wkShift)) (z.wk wkShift) (s.wk (wkQ (wkQ wkShift))) (.var 0))
      T := by
  rcases hT.ctxPer with ⟨R_ΓN, hΓN⟩
  rcases hz.ctxPer with ⟨R_Γ, hΓ⟩
  have h_wk : SemWk (.nat :: Γ) wkShift Γ := semWk_shift hΓN
  have h_wk1 : SemWk (.nat :: .nat :: Γ) (wkQ wkShift) (.nat :: Γ) := by
    simpa [Exp.wk_nat] using semWk_q h_wk (semTermEq_nat_wf_of_ctxPer hΓ)
  have h_wk2 : SemWk (T.wk (wkQ wkShift) :: .nat :: .nat :: Γ)
      (wkQ (wkQ wkShift)) (T :: .nat :: Γ) :=
    semWk_q h_wk1 hT
  have hT' : SemTermEq (.nat :: .nat :: Γ)
      (T.wk (wkQ wkShift)) (T.wk (wkQ wkShift)) (.ty i) := by
    simpa [Exp.wk_ty] using hT.wk h_wk1
  have hz' : SemTermEq (.nat :: Γ) (z.wk wkShift) (z.wk wkShift)
      ((T.wk (wkQ wkShift)).subst (substSingle .ze)) := by
    have h := hz.wk h_wk
    rwa [← T.wk_substSingle_comm wkShift .ze, Exp.wk_ze] at h
  have hs' : SemTermEq (T.wk (wkQ wkShift) :: .nat :: .nat :: Γ)
      (s.wk (wkQ (wkQ wkShift))) (s.wk (wkQ (wkQ wkShift)))
      ((T.wk (wkQ wkShift)).subst recStepMotiveSubst) := by
    have h := hs.wk h_wk2
    rwa [← T.wk_wkQ_recStepMotiveSubst wkShift] at h
  have hRec := semTermEq_rec hT' hz' hs' (semTermEq_var0_nat_of_ctxPer hΓN)
  rwa [T.wk_wkQ_shift_substSingle_var_zero] at hRec

/-! ## Semantic `N-β-Su` Rule (`\label{lem:fund-rec-su}`, `sec_comp.tex:5253–5504`) -/

/-- Semantic `N-β-Su` computation rule:
if `Γ, x : Nat ⊨ T ≈ T : Ty_i`, `Γ ⊨ z ≈ z : T[ze/x]`,
`Γ, x : Nat, y : T ⊨ s ≈ s : T[⇑ ∘ ⇑, su(x_1)/x]`, and `Γ ⊨ t ≈ t : Nat`, then
`Γ ⊨ elim_N(x.T, z, x y.s, su(t)) ≈ s[t/x, elim_N(x.T, z, x y.s, t)/y] : T[su(t)/x]`. -/
theorem semTermEq_rec_su {Γ : Ctx} {T z s t : Exp} {i : ℕ}
    (hT : SemTermEq (.nat :: Γ) T T (.ty i))
    (hz : SemTermEq Γ z z (T.subst (substSingle .ze)))
    (hs : SemTermEq (T :: .nat :: Γ) s s (T.subst recStepMotiveSubst))
    (ht : SemTermEq Γ t t .nat) :
    SemTermEq Γ (.elimN T z s (.su t))
      (s.subst (substDouble t (.elimN T z s t)))
      (T.subst (substSingle (.su t))) := by
  let E : Exp := .elimN T z s t
  rcases ht.ctxPer with ⟨R_Γ, hΓ⟩
  rcases hT.ctxPer with ⟨R_ΓN, hΓN⟩
  rcases semTermEq_iff.mp hs with ⟨js, hsAt⟩
  rcases semTermEqAt_iff.mp hsAt with ⟨R_ΓNT, hΓNT, hBodys⟩
  have hs_full : SemTermEq (T :: .nat :: Γ) s s (T.subst recStepMotiveSubst) :=
    semTermEq_iff.mpr ⟨js, semTermEqAt_iff.mpr ⟨R_ΓNT, hΓNT, hBodys⟩⟩
  have hs_at : SemTermEqAt js (T :: .nat :: Γ) s s (T.subst recStepMotiveSubst) :=
    semTermEqAt_iff.mpr ⟨R_ΓNT, hΓNT, hBodys⟩
  have hLHS : SemTermEq Γ (.elimN T z s (.su t)) (.elimN T z s (.su t))
      (T.subst (substSingle (.su t))) :=
    semTermEq_rec hT hz hs_full (semTermEq_su ht)
  rcases semTermEq_iff.mp hLHS with ⟨jL, hLHSAt⟩
  rcases semTermEqAt_iff.mp hLHSAt with ⟨_, _, hBodyLHS⟩
  have hE : SemTermEq Γ E E (T.subst (substSingle t)) :=
    semTermEq_rec hT hz hs_full ht
  have hEx := semTermEq_elimN_var0 hT hz hs_full
  have hSubSingle_t : SemSubstEq Γ (substSingle t) (substSingle t) (.nat :: Γ) := by
    have hRaw := semSubstEq_ext_pre (semSubstEq_id hΓ) ht
    rwa [t.subst_id] at hRaw
  have hSubB : SemSubstEq Γ (substDouble t E) (substDouble t E) (T :: .nat :: Γ) := by
    have hRaw := semSubstEq_ext_pre2 (semSubstEq_id hΓ) ht hEx
    rw [t.subst_id] at hRaw
    have hId : (Exp.elimN (T.wk (wkQ wkShift)) (z.wk wkShift)
        (s.wk (wkQ (wkQ wkShift))) (.var 0)).subst (substExt substId t) = E := by
      rw [elimN_wk_shift_subst_ext, substQ_id, substQ_id, T.subst_id, z.subst_id, s.subst_id]
    rwa [hId] at hRaw
  refine semTermEq_iff.mpr
    ⟨jL, semTermEqAt_iff.mpr ⟨R_Γ, hΓ, fun {Γ' R' σ σ' ρ ρ'} hΓ' hσσ' hρρ' => ?_⟩⟩
  rcases hσσ'.inst_id hΓ' hΓ hρρ' with ⟨ρ_σ, ρ_σ', hσ, hσ', hRel_ρσ⟩
  -- Unpack `hLHS` for the goal's type evaluations and left-hand evaluations `b₁, b₂`
  rcases hBodyLHS hΓ' hσσ' hρρ' with
    ⟨ρ_σL, ρ_σL', G₁, G₂, G₃, G₄, b₁, b₂, _, _, R_G,
      hσL, hσL', hG₁, hG₂, hG₃, hG₄, hRelG, hb₁, hb₂, _, _, hRelbL⟩
  cases hσ.det hσL
  cases hσ'.det hσL'
  have hPerG : IsPer R_G := hRelG.r12.isPer
  -- Unpack `t` and the recursive call `E = elim_N(T, z, s, t)`
  rcases ht.nat_unpack hΓ' hσσ' hρρ' with
    ⟨ρ_σt, ρ_σt', _, t₂, t₃, t₄, hσt, hσt', _, ht₂, ht₃, ht₄, hRelt⟩
  cases hσ.det hσt
  cases hσ'.det hσt'
  rcases semTermEq_iff.mp hE with ⟨jE, hEAt⟩
  rcases semTermEqAt_iff.mp hEAt with ⟨_, _, hBodyE⟩
  rcases hBodyE hΓ' hσσ' hρρ' with
    ⟨ρ_σE, ρ_σE', _, _, ET₃, _, _, e₂, e₃, e₄, R_ET,
      hσE, hσE', _, _, hET₃, _, hRelET, _, he₂, he₃, he₄, hRele⟩
  cases hσ.det hσE
  cases hσ'.det hσE'
  have hrec₂ : EvalRec t₂ T z s ρ_σ e₂ := by
    dsimp only [E] at he₂
    cases he₂ with
    | recN ht₂' hrec =>
      cases ht₂.det ht₂'
      exact hrec
  -- Pattern B: instantiate `s ≈ s` at `(id, t/x, E/y)` over `ρ_σ ≈ ρ_σ'`
  rcases hBodys hΓ hSubB hRel_ρσ with
    ⟨τ_B1, τ_B2, D₂, M_B2, M_B3, D₃, _, c₂, m_B3, c₃, R_B,
      hτB1, hτB2, hD₂, _, hMB3, _, hRelDB, _, hc₂, hm_B3, hc₃, hRelmB⟩
  cases hτB1.det (evalSubst_ext (evalSubst_ext (evalSubst_id ρ_σ) ht₂) he₂)
  cases hτB2.det (evalSubst_ext (evalSubst_ext (evalSubst_id ρ_σ') ht₃) he₃)
  rw [T.subst_recStepMotiveSubst_substDouble t E] at hD₂
  cases hG₂.det hD₂
  have hb₂_eq : b₂ = c₂ :=
    hb₂.det (Eval.recN (Eval.su ht₂) (EvalRec.su hrec₂ hc₂))
  cases hb₂_eq
  have hEqBG : RelEquiv R_B R_G := UnivPer.functional hRelDB.r12 hRelG.r23
  have hb2_c3 : R_G b₂ c₃ := (hEqBG.iff _ _).mp (hRelmB.r24 hRelDB.r12.isPer)
  have hc3_mB3 : R_G c₃ m_B3 := hPerG.symm ((hEqBG.iff _ _).mp hRelmB.r34)
  -- Pattern A (right side): instantiate `s ≈ s` at `(σ', t[σ']/x, E[σ']/y)` over `ρ' ≈ ρ'`
  have hSubA' : SemSubstEq Γ'
      (substExt (substExt σ' (t.subst σ')) (E.subst σ'))
      (substExt (substExt σ' (t.subst σ')) (E.subst σ'))
      (T :: .nat :: Γ) := by
    have hRaw := semSubstEq_ext_pre2 hσσ'.self_right ht hEx
    have hId' : (Exp.elimN (T.wk (wkQ wkShift)) (z.wk wkShift)
        (s.wk (wkQ (wkQ wkShift))) (.var 0)).subst (substExt σ' (t.subst σ')) = E.subst σ' :=
      elimN_wk_shift_subst_ext T z s (t.subst σ') σ'
    rwa [hId'] at hRaw
  rcases hBodys hΓ' hSubA' (hΓ'.isPer.self_right hρρ') with
    ⟨τ_A1, τ_A2, D₄, M_A3, _, _, _, m_A3, _, c₄, R_A,
      hτA1, hτA2, hD₄, hMA3, _, _, hRelDA, _, hm_A3, _, hc₄, hRelmA⟩
  cases hτA1.det (evalSubst_ext (evalSubst_ext hσ' ht₄) he₄)
  cases hτA2.det (evalSubst_ext (evalSubst_ext hσ' ht₄) he₄)
  rw [subst_recStepMotiveSubst_ext2 T σ' t (E.subst σ')] at hD₄
  rw [subst_ext2_eq_substDouble_subst s σ' t E] at hc₄
  cases hG₄.det hD₄
  have hEqAG : RelEquiv R_A R_G := UnivPer.functional hRelDA.r12 hRelG.r34.symm
  have hmA3_c4 : R_G m_A3 c₄ := (hEqAG.iff _ _).mp (hRelmA.r24 hRelDA.r12.isPer)
  -- Bridge `m_B3 = ⟦s⟧(ρ_σ', t₃, e₃)` and `m_A3 = ⟦s⟧(ρ_σ', t₄, e₄)` via `hs_at.inst_id`
  have hExt34_N : R_ΓN (envExt ρ_σ' t₃) (envExt ρ_σ' t₄) :=
    hΓN.envExt_mem_of_eval hΓ (hΓ.isPer.self_right hRel_ρσ) (Eval.n ρ_σ')
      (UnivPer.uNat (i := 0) (RelEquiv.refl PerNat)) hRelt.r34
  rcases hT.ty_unpack hΓ hSubSingle_t (hΓ.isPer.self_right hRel_ρσ) with
    ⟨τ_t3, _, ET₃', A_t3, _, _, R_t3, hτt3, _, hET₃', hAt3, _, _, hRelTt3⟩
  cases hτt3.det (evalSubst_single ht₃)
  cases hET₃.det hET₃'
  have hEq_ET_t3 : RelEquiv R_ET R_t3 := UnivPer.functional hRelET.r23.symm hRelTt3.r12
  have he34_t3 : R_t3 e₃ e₄ := (hEq_ET_t3.iff _ _).mp hRele.r34
  have hExt34_NT : R_ΓNT (envExt (envExt ρ_σ' t₃) e₃) (envExt (envExt ρ_σ' t₄) e₄) :=
    hΓNT.envExt_mem_of_eval hΓN hExt34_N hAt3 hRelTt3.r12.symm he34_t3
  rcases hs_at.inst_id hΓNT hExt34_NT with
    ⟨M_B3', M_A3', m_B3', m_A3', R_br, hMB3', hMA3', hUbr, hm_B3', hm_A3', hm_br⟩
  cases hMB3.det hMB3'
  cases hMA3.det hMA3'
  cases hm_B3.det hm_B3'
  cases hm_A3.det hm_A3'
  have hPerUB : IsPer (fun X Y => UnivPer js X Y R_B) := isPer_univPer
  have hEq_br_B : RelEquiv R_br R_B := UnivPer.functional hUbr (hRelDB.r32 hPerUB)
  have hmB3_mA3 : R_G m_B3 m_A3 := ((hEq_br_B.trans hEqBG).iff _ _).mp hm_br
  have hc3_c4 : R_G c₃ c₄ :=
    hPerG.trans hc3_mB3 (hPerG.trans hmB3_mA3 hmA3_c4)
  exact ⟨ρ_σ, ρ_σ', G₁, G₂, G₃, G₄, b₁, b₂, c₃, c₄, R_G,
    hσ, hσ', hG₁, hG₂, hG₃, hG₄, hRelG,
    hb₁, hb₂, hc₃, hc₄, relFour_iff.mpr ⟨hRelbL.r12, hb2_c3, hc3_c4⟩⟩

/-! ## The Fundamental Theorem (`\label{thm:fundamental}`, `sec_comp.tex:5856–5877`) -/

/-- The Fundamental Theorem of the PER model:
1. `⊢ Γ ⟹ ⊨ Γ`;
2. `Γ ⊢ t : T ⟹ Γ ⊨ t ≈ t : T`;
3. `Γ ⊢ t ≈ t' : T ⟹ Γ ⊨ t ≈ t' : T`;
4. `Γ ⊢ S ≲ T ⟹ Γ ⊨ S ⊆ T`. -/
theorem fundamental_completeness :
    (∀ {Γ : Ctx}, CtxWf Γ → SemCtxWf Γ) ∧
    (∀ {Γ : Ctx} {t T : Exp}, Typing Γ t T → SemTermEq Γ t t T) ∧
    (∀ {Γ : Ctx} {t t' T : Exp}, TermEq Γ t t' T → SemTermEq Γ t t' T) ∧
    (∀ {Γ : Ctx} {S T : Exp}, Subtyping Γ S T → SemSubtyJudge Γ S T) := by
  have h := judge_mutual_ind_with_app_wf
    SemCtxWf
    (fun Γ t T => SemTermEq Γ t t T)
    SemSubtyJudge
    SemTermEq
    semCtxWf_emp
    (fun _ _ ihΓ ihS => semCtxWf_ext ihΓ ihS)
    (fun i _ ihΓ => semTermEq_ty_wf i ihΓ)
    (fun _ ihΓ => semTermEq_nat_wf ihΓ)
    (fun _ _ ihS ihT => semTermEq_pi_wf ihS ihT)
    (fun _ hx ihΓ => semTermEq_var ihΓ hx)
    (fun _ ihΓ => semTermEq_ze ihΓ)
    (fun _ iht => semTermEq_su iht)
    (fun _ _ ihS iht => semTermEq_lam ihS iht)
    (fun _ _ _ _ ihS ihT ihr ihs => semTermEq_app ihS ihT ihr ihs)
    (fun _ _ _ _ ihT ihz ihs iht => semTermEq_rec ihT ihz ihs iht)
    (fun _ _ _ ihT iht ihsub => semTermEq_subsump ihT iht ihsub)
    (fun _ hij ihΓ => semSubtyJudge_univ ihΓ hij)
    (fun _ _ ih1 ih2 => semSubtyJudge_trans ih1 ih2)
    (fun _ _ ihT ihEq => semSubtyJudge_eq ihT ihEq)
    (fun _ _ _ _ _ _ ihS ihS' ihEqS ihT ihT' ihsubT =>
      semSubtyJudge_pi ihS ihS' ihEqS ihT ihT' ihsubT)
    (fun _ ih => ih.symm)
    (fun _ _ ih1 ih2 => ih1.trans ih2)
    (fun _ _ _ ihT ihEq ihsub => semTermEq_subsump ihT ihEq ihsub)
    (fun _ hx ihΓ => semTermEq_var ihΓ hx)
    (fun i _ ihΓ => semTermEq_ty_wf i ihΓ)
    (fun _ ihΓ => semTermEq_nat_wf ihΓ)
    (fun _ _ ihS ihT => semTermEq_pi_wf ihS ihT)
    (fun _ ihΓ => semTermEq_ze ihΓ)
    (fun _ iht => semTermEq_su iht)
    (fun _ _ ihS iht => semTermEq_lam ihS iht)
    (fun _ _ _ _ ihS ihT ihr ihs => semTermEq_app ihS ihT ihr ihs)
    (fun _ _ _ _ ihT ihz ihs iht => semTermEq_rec ihT ihz ihs iht)
    (fun _ _ _ _ ihS ihT iht ihs => semTermEq_beta ihS ihT iht ihs)
    (fun _ _ _ _ ihz _ => semTermEq_rec_ze ihz)
    (fun _ _ _ _ ihT ihz ihs iht => semTermEq_rec_su ihT ihz ihs iht)
    (fun _ _ _ ihS ihT iht => semTermEq_eta ihS ihT iht)
  exact ⟨h.1, h.2.1, h.2.2.2, h.2.2.1⟩

/-- Every syntactically well-formed context `⊢ Γ` is semantically well-formed (`⊨ Γ`). -/
theorem CtxWf.semCtxWf {Γ : Ctx} (h : CtxWf Γ) : SemCtxWf Γ :=
  fundamental_completeness.1 h

/-- Every syntactically well-typed term `Γ ⊢ t : T` is semantically self-equal (`Γ ⊨ t ≈ t : T`). -/
theorem Typing.semTermEq {Γ : Ctx} {t T : Exp} (h : Typing Γ t T) : SemTermEq Γ t t T :=
  fundamental_completeness.2.1 h

/-- Every judgmentally equal pair `Γ ⊢ t ≈ t' : T` is semantically equal (`Γ ⊨ t ≈ t' : T`). -/
theorem TermEq.semTermEq {Γ : Ctx} {t t' T : Exp} (h : TermEq Γ t t' T) : SemTermEq Γ t t' T :=
  fundamental_completeness.2.2.1 h

/-- Every derivable syntactic subtyping `Γ ⊢ S ≲ T` holds semantically (`Γ ⊨ S ⊆ T`). -/
theorem Subtyping.semSubtyJudge {Γ : Ctx} {S T : Exp} (h : Subtyping Γ S T) :
    SemSubtyJudge Γ S T :=
  fundamental_completeness.2.2.2 h

/-! ## Semantic Soundness of Syntactic Substitutions -/

/-- Semantic soundness of syntactic substitution equivalence `Γ ⊢ σ ≈ σ' : Δ` when out-of-domain
indices `x ≥ |Δ|` map to variables (as holds for all concrete substitutions built from `substId`,
`wkToSubst`, `substExt`, `substSingle`, `substDouble`, `substQ`, and `substWk`). -/
theorem SubstEquiv.semSubstEq {Γ Δ : Ctx} {σ σ' : Subst}
    (h : SubstEquiv Γ σ σ' Δ)
    (hσ : ∀ x, Δ.length ≤ x → ∃ y, σ x = .var y)
    (hσ' : ∀ x, Δ.length ≤ x → ∃ y, σ' x = .var y) :
    SemSubstEq Γ σ σ' Δ := by
  induction Δ generalizing σ σ' with
  | nil =>
    rcases h.substTyping_left.ctxWf_left.semCtxWf.ctxPer with ⟨R_Γ, hRΓ⟩
    refine semSubstEq_iff.mpr
      ⟨R_Γ, fun _ _ => True, hRΓ, CtxPer.emp_top, fun {Γ' R' ψ ρ ρ'} _ _ _ => ?_⟩
    let idx : ℕ → ℕ := fun x => Classical.choose (hσ x (Nat.zero_le x))
    have hidx : ∀ x, σ x = .var (idx x) :=
      fun x => Classical.choose_spec (hσ x (Nat.zero_le x))
    let idx' : ℕ → ℕ := fun x => Classical.choose (hσ' x (Nat.zero_le x))
    have hidx' : ∀ x, σ' x = .var (idx' x) :=
      fun x => Classical.choose_spec (hσ' x (Nat.zero_le x))
    refine ⟨fun x => ρ (ψ (idx x)), fun x => ρ (ψ (idx x)),
      fun x => ρ' (ψ (idx' x)), fun x => ρ' (ψ (idx' x)),
      evalSubst_iff.mpr fun x => ?_, evalSubst_iff.mpr fun x => ?_,
      evalSubst_iff.mpr fun x => ?_, evalSubst_iff.mpr fun x => ?_,
      relFour_iff.mpr ⟨trivial, trivial, trivial⟩⟩
    · simpa [substWk_apply, hidx x] using Eval.var (ψ (idx x)) ρ
    · simpa [hidx x] using Eval.var (idx x) (evalWk ψ ρ)
    · simpa [hidx' x] using Eval.var (idx' x) (evalWk ψ ρ')
    · simpa [substWk_apply, hidx' x] using Eval.var (ψ (idx' x)) ρ'
  | cons S Δ ih =>
    cases h.substTyping_left.ctxWf_right with
    | ext hΔ hS =>
      let σ₀ : Subst := substComp (wkToSubst wkShift) σ
      let σ₀' : Subst := substComp (wkToSubst wkShift) σ'
      have hσ0_ty : SubstTyping Γ σ₀ Δ := by
        refine substTyping_iff.mpr ⟨h.substTyping_left.ctxWf_left, hΔ, fun x T hx => ?_⟩
        simpa [σ₀, Exp.wk_subst] using h.substTyping_left.lookup (.there S hx)
      have hσ0'_ty : SubstTyping Γ σ₀' Δ := by
        refine substTyping_iff.mpr ⟨h.substTyping_right.ctxWf_left, hΔ, fun x T hx => ?_⟩
        simpa [σ₀', Exp.wk_subst] using h.substTyping_right.lookup (.there S hx)
      have hEquiv₀ : SubstEquiv Γ σ₀ σ₀' Δ := by
        refine substEquiv_iff.mpr ⟨hσ0_ty, hσ0'_ty, fun x T hx => ?_⟩
        simpa [σ₀, σ₀', Exp.wk_subst] using h.lookup (.there S hx)
      have hTail₀ : ∀ x, Δ.length ≤ x → ∃ y, σ₀ x = .var y :=
        fun x hx => hσ (x + 1) (Nat.succ_le_succ hx)
      have hTail₀' : ∀ x, Δ.length ≤ x → ∃ y, σ₀' x = .var y :=
        fun x hx => hσ' (x + 1) (Nat.succ_le_succ hx)
      have hSem₀ : SemSubstEq Γ σ₀ σ₀' Δ := ih hEquiv₀ hTail₀ hTail₀'
      have hHead : TermEq Γ (σ 0) (σ' 0) (S.subst σ₀) := by
        simpa [σ₀, Exp.wk_subst] using h.lookup (CtxLookup.here Δ S)
      have hExt := semSubstEq_ext hSem₀ hS.semTermEq hHead.semTermEq
      have hη : substExt σ₀ (σ 0) = σ := (subst_ext_eta σ).symm
      have hη' : substExt σ₀' (σ' 0) = σ' := (subst_ext_eta σ').symm
      rwa [hη, hη'] at hExt

/-- Semantic soundness of syntactic substitution typing `Γ ⊢ σ : Δ` when out-of-domain indices
`x ≥ |Δ|` map to variables. -/
theorem SubstTyping.semSubstEq {Γ Δ : Ctx} {σ : Subst}
    (h : SubstTyping Γ σ Δ)
    (hσ : ∀ x, Δ.length ≤ x → ∃ y, σ x = .var y) :
    SemSubstEq Γ σ σ Δ :=
  h.equivRefl.semSubstEq hσ hσ

/-- Semantic soundness of a well-typed single substitution `Γ ⊢ (id, s/x) : (Γ, x : S)`. -/
theorem SubstTyping.semSubstEq_single {Γ : Ctx} {S s : Exp}
    (h : SubstTyping Γ (substSingle s) (S :: Γ)) :
    SemSubstEq Γ (substSingle s) (substSingle s) (S :: Γ) :=
  h.semSubstEq (fun x hx => by
    simp only [List.length_cons] at hx
    cases x with
    | zero => omega
    | succ x => exact ⟨x, rfl⟩)

/-- Semantic soundness of a well-typed double substitution
`Γ ⊢ (id, s₁/x, s₂/y) : (Γ, x : S, y : T)`. -/
theorem SubstTyping.semSubstEq_double {Γ : Ctx} {S T s₁ s₂ : Exp}
    (h : SubstTyping Γ (substDouble s₁ s₂) (T :: S :: Γ)) :
    SemSubstEq Γ (substDouble s₁ s₂) (substDouble s₁ s₂) (T :: S :: Γ) :=
  h.semSubstEq (fun x hx => by
    simp only [List.length_cons] at hx
    cases x with
    | zero => omega
    | succ x =>
      cases x with
      | zero => omega
      | succ x => exact ⟨x, rfl⟩)

/-- Semantic soundness of single substitution from `Γ ⊢ S : Ty_i` and `Γ ⊢ s ≈ s' : S`. -/
theorem TermEq.semSubstEq_single {Γ : Ctx} {S s s' : Exp} {i : ℕ}
    (hS : Typing Γ S (.ty i)) (hss' : TermEq Γ s s' S) :
    SemSubstEq Γ (substSingle s) (substSingle s') (S :: Γ) := by
  rcases hS.ctxWf.semCtxWf.ctxPer with ⟨_, hΓ⟩
  apply semSubstEq_ext (semSubstEq_id hΓ) hS.semTermEq
  simpa [S.subst_id] using hss'.semTermEq

/-- Semantic soundness of single substitution from `Γ ⊢ S : Ty_i` and `Γ ⊢ s : S`. -/
theorem Typing.semSubstEq_single {Γ : Ctx} {S s : Exp} {i : ℕ}
    (hS : Typing Γ S (.ty i)) (hs : Typing Γ s S) :
    SemSubstEq Γ (substSingle s) (substSingle s) (S :: Γ) :=
  hs.refl.semSubstEq_single hS

/-- Semantic soundness of the step-motive substitution `(⇑ ∘ ⇑, su(x_1)/x)` over
`(T :: Nat :: Γ)` when `Γ, x : Nat ⊢ T : Ty_i`. -/
theorem Typing.semSubstEq_recStepMotiveSubst {Γ : Ctx} {T : Exp} {i : ℕ}
    (hT : Typing (.nat :: Γ) T (.ty i)) :
    SemSubstEq (T :: .nat :: Γ) recStepMotiveSubst recStepMotiveSubst (.nat :: Γ) := by
  have hΓNat : CtxWf (.nat :: Γ) := hT.ctxWf
  cases hΓNat with
  | ext hΓ _ =>
    have hΓNatT : CtxWf (T :: .nat :: Γ) := CtxWf.ext hT.ctxWf hT
    have hwk2 : WkTyping (T :: .nat :: Γ) (wkComp wkShift wkShift) Γ :=
      wkTyping_comp (wkTyping_shift hT.ctxWf hT) (wkTyping_shift hΓ (Typing.nWf hΓ))
    have hSub : SubstTyping (T :: .nat :: Γ) recStepMotiveSubst (.nat :: Γ) :=
      substTyping_ext (substTyping_wk (substTyping_id hΓ) hwk2) (Typing.nWf hΓ)
        (Typing.suI (Typing.var hΓNatT (CtxLookup.there T (CtxLookup.here Γ .nat))))
    exact hSub.semSubstEq (fun x hx => by
      simp only [List.length_cons] at hx
      cases x with
      | zero => omega
      | succ x => exact ⟨x + 2, rfl⟩)

private theorem not_evalApp_omega (ρ₀ : Env) {f a c : D} (h : EvalApp f a c) :
    f = .lam (.app (.var 0) (.var 0)) ρ₀ →
    a = .lam (.app (.var 0) (.var 0)) ρ₀ → False := by
  let ω : D := .lam (.app (.var 0) (.var 0)) ρ₀
  exact @EvalApp.rec
    (fun t ρ _ _ => t = .app (.var 0) (.var 0) → ρ 0 = ω → False)
    (fun f' a' _ _ => f' = ω → a' = ω → False)
    (fun _ _ _ _ _ _ _ => True)
    (by intros; contradiction)
    (by intros; contradiction)
    (by intros; contradiction)
    (by intros; contradiction)
    (by intros; contradiction)
    (by intros; contradiction)
    (by intros; contradiction)
    (fun {r s ρ f' a' b'} hr hs _ _ _ ihapp hEq hρ0 => by
      injection hEq with er es
      subst er es
      cases hr
      cases hs
      exact ihapp hρ0 hρ0)
    (by intros; contradiction)
    (fun {t ρ a' b'} _ iht hf ha => by
      injection hf with et eρ
      subst et eρ
      subst ha
      exact iht rfl rfl)
    (by intros; contradiction)
    (by intros; trivial)
    (by intros; trivial)
    (by intros; trivial)
    _ _ _ h

/-- On total raw substitutions `Subst := ℕ → Exp`, `SubstTyping [] σ []` leaves out-of-domain
indices `x ≥ 0` unconstrained; mapping index `0` to the diverging term `(λ x. x x) (λ x. x x)`
yields a substitution satisfying `SubstTyping [] σ []` whose `EvalSubst` evaluation diverges,
confirming that the out-of-domain condition in `SubstTyping.semSubstEq` cannot be omitted. -/
theorem substTyping_unconstrained_not_semSubstEq :
    ∃ σ : Subst, SubstTyping [] σ [] ∧ ¬ SemSubstEq [] σ σ [] := by
  refine ⟨fun _ => .app (.lam (.app (.var 0) (.var 0))) (.lam (.app (.var 0) (.var 0))),
    substTyping_iff.mpr ⟨CtxWf.emp, CtxWf.emp, fun _ _ hx => nomatch hx⟩, fun hSem => ?_⟩
  rcases semSubstEq_iff.mp hSem with ⟨_, _, hEmp, _, hBody⟩
  rcases hBody (ρ := fun _ => .ze) (ρ' := fun _ => .ze) CtxPer.emp_top (semWk_id hEmp) trivial with
    ⟨_, ρ₂, _, _, _, hEv, _, _, _⟩
  have h0 : Eval (.app (.lam (.app (.var 0) (.var 0))) (.lam (.app (.var 0) (.var 0))))
      (fun _ => .ze) (ρ₂ 0) := hEv.eval 0
  cases h0 with
  | app hr hs happ =>
    cases hr
    cases hs
    exact not_evalApp_omega (fun _ => .ze) happ rfl rfl

/-! ## Completeness of Normalization by Evaluation -/

/-- If `Γ ⊢ s ≈ t : T`, then `s` and `t` normalize under NbE to a common normal form `w`. -/
theorem TermEq.exists_common_nbe {Γ : Ctx} {s t T : Exp}
    (h : TermEq Γ s t T) : ∃ w : Exp, Nbe Γ s T w ∧ Nbe Γ t T w := by
  rcases h.presup.1.semCtxWf.ctxPer with ⟨R_Γ, hΓ⟩
  rcases hΓ.exists_initEnv with ⟨ρ, hInit, hρρ⟩
  rcases h.semTermEq.inst_id hΓ hρρ with ⟨_, A, A', a, b, _, hA, hA', hUA, hs_ev, ht_ev, hab⟩
  cases hA.det hA'
  rcases perNf_iff.mp (hUA.readback_nf hab) Γ.length with ⟨w, hw_s, hw_t⟩
  exact ⟨w, nbe_iff.mpr ⟨ρ, A, a, hInit, hA, hs_ev, hw_s⟩,
    nbe_iff.mpr ⟨ρ, A, b, hInit, hA, ht_ev, hw_t⟩⟩

/-- Every well-typed term `Γ ⊢ t : T` terminates under Normalization by Evaluation. -/
theorem Typing.exists_nbe_of_completeness {Γ : Ctx} {t T : Exp}
    (h : Typing Γ t T) : ∃ w : Exp, Nbe Γ t T w := by
  rcases h.refl.exists_common_nbe with ⟨w, hw, _⟩
  exact ⟨w, hw⟩

/-- Determinism and completeness of NbE on judgmentally equal terms:
if `Γ ⊢ s ≈ t : T`, `nbe_Γ^T(s) ↘ w₁`, and `nbe_Γ^T(t) ↘ w₂`, then `w₁ = w₂`. -/
theorem TermEq.nbe_eq {Γ : Ctx} {s t T w₁ w₂ : Exp}
    (h : TermEq Γ s t T) (hs : Nbe Γ s T w₁) (ht : Nbe Γ t T w₂) :
    w₁ = w₂ := by
  rcases h.exists_common_nbe with ⟨w, hsw, htw⟩
  exact (hs.det hsw).trans (htw.det ht)

/-- Combined Completeness of Normalization by Evaluation:
if `Γ ⊢ s ≈ t : T`, then `s` and `t` admit a common NbE normal form `w`, and any NbE normal forms
of `s` and `t` coincide. -/
theorem completeness_of_nbe {Γ : Ctx} {s t T : Exp}
    (h : TermEq Γ s t T) :
    (∃ w : Exp, Nbe Γ s T w ∧ Nbe Γ t T w) ∧
      ∀ {w₁ w₂ : Exp}, Nbe Γ s T w₁ → Nbe Γ t T w₂ → w₁ = w₂ :=
  ⟨h.exists_common_nbe, fun hs ht => h.nbe_eq hs ht⟩

end Papers.arxiv_2610_21131
