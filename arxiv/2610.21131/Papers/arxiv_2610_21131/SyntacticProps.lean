module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jason Z. S. Hu, "Normalization by Evaluation with Substitutions as Operations",
arXiv:2610.21131 (v1), https://arxiv.org/abs/2610.21131v1. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2610_21131.RulesWk

/-!
# Substitution Typing and Substitution Preservation (`sec_props.tex:183–620`)

This module formalizes Sections 4.2–4.3 of Jason Z. S. Hu,
*"Normalization by Evaluation with Substitutions as Operations"* (`arXiv:2610.21131v1`),
under standard Lean axioms. Presupposition and substitution equivalence reside in `SubstEquiv.lean`.

## Main declarations

* `SubstTyping`, `substTyping_id`, `substTyping_ext`, `substTyping_single`, `substTyping_wk`,
  `substTyping_q_aux`, `substTyping_q`, `substTyping_comp`, `substTyping_double`:
  substitution typing and operations.
* `substCtx`: telescope substitution on contexts.
* `Typing.subst`, `TermEq.subst`, `Subtyping.subst`, `Typing.substSingle_of_typing`:
  substitution preservation of syntactic judgments.

## Source correspondence

* Substitution typing: `sec_rules.tex:210` (`SubstTyping`), `\label{lem:id-wt}` (`substTyping_id`),
  `\label{lem:ext-wt}` (`substTyping_ext`), `\label{lem:single-subst-wt}` (`substTyping_single`),
  `\label{lem:wk-subst-wt}` (`substTyping_wk`), `\label{lem:q-subst-typing}`
  (`substTyping_q_aux`, `substTyping_q`).
* Substitution preservation and consequences: `\label{lem:subst-preserves}` (`Typing.subst`,
  `TermEq.subst`, `Subtyping.subst`), `\label{lem:subst-comp-wt}` (`substTyping_comp`),
  `\label{cor:single-subst}` (`Typing.substSingle_of_typing`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_21131

/-! ## Substitution Typing and Well-Formedness -/

/-- Well-typed substitution `Γ ⊢ σ : Δ`. -/
def SubstTyping (Γ : Ctx) (σ : Subst) (Δ : Ctx) : Prop :=
  CtxWf Γ ∧ CtxWf Δ ∧ ∀ x T, CtxLookup x T Δ → Typing Γ (σ x) (T.subst σ)

@[simp]
theorem substTyping_iff {Γ : Ctx} {σ : Subst} {Δ : Ctx} :
    SubstTyping Γ σ Δ ↔
      (CtxWf Γ ∧ CtxWf Δ ∧ ∀ x T, CtxLookup x T Δ → Typing Γ (σ x) (T.subst σ)) :=
  Iff.rfl

/-- Left context well-formedness from a substitution typing judgment. -/
theorem SubstTyping.ctxWf_left {Γ : Ctx} {σ : Subst} {Δ : Ctx}
    (h : SubstTyping Γ σ Δ) : CtxWf Γ := h.1

/-- Right context well-formedness from a substitution typing judgment. -/
theorem SubstTyping.ctxWf_right {Γ : Ctx} {σ : Subst} {Δ : Ctx}
    (h : SubstTyping Γ σ Δ) : CtxWf Δ := h.2.1

/-- Context lookup typing preservation from a substitution typing judgment. -/
theorem SubstTyping.lookup {Γ : Ctx} {σ : Subst} {Δ : Ctx} (h : SubstTyping Γ σ Δ)
    {x : ℕ} {T : Exp} (hx : CtxLookup x T Δ) : Typing Γ (σ x) (T.subst σ) :=
  h.2.2 x T hx

/-- If `⊢ Γ`, then `Γ ⊢ id : Γ`. -/
theorem substTyping_id {Γ : Ctx} (hΓ : CtxWf Γ) : SubstTyping Γ substId Γ := by
  refine ⟨hΓ, hΓ, fun x T hx => ?_⟩
  rw [substId_apply, T.subst_id]
  exact Typing.var hΓ hx

/-- If `Γ ⊢ σ : Δ`, `Δ ⊢ S : Ty_i`, and `Γ ⊢ s : S[σ]`, then
`Γ ⊢ (σ, s/x) : (Δ, x : S)`. -/
theorem substTyping_ext {Γ Δ : Ctx} {σ : Subst} {S s : Exp} {i : ℕ}
    (hσ : SubstTyping Γ σ Δ) (hS : Typing Δ S (.ty i)) (hs : Typing Γ s (S.subst σ)) :
    SubstTyping Γ (substExt σ s) (S :: Δ) := by
  refine ⟨hσ.1, CtxWf.ext hσ.2.1 hS, fun y T hy => ?_⟩
  cases hy with
  | here _ S =>
    rw [substExt_zero, S.wk_subst, substComp_shift_ext]
    exact hs
  | there _ hy' =>
    rename_i z T'
    rw [substExt_succ, T'.wk_subst, substComp_shift_ext]
    exact hσ.2.2 z T' hy'

/-- If `⊢ Γ`, `Γ ⊢ S : Ty_i`, and `Γ ⊢ s : S`, then
`Γ ⊢ (id, s/x) : (Γ, x : S)`. -/
theorem substTyping_single {Γ : Ctx} {S s : Exp} {i : ℕ}
    (hΓ : CtxWf Γ) (hS : Typing Γ S (.ty i)) (hs : Typing Γ s S) :
    SubstTyping Γ (substSingle s) (S :: Γ) := by
  apply substTyping_ext (substTyping_id hΓ) hS
  simpa using hs

/-- If `Γ ⊢ σ : Δ` and `Γ' ⊢_w φ : Γ`, then
`Γ' ⊢ σ[φ] : Δ`. -/
theorem substTyping_wk {Γ Γ' Δ : Ctx} {σ : Subst} {φ : Wk}
    (hσ : SubstTyping Γ σ Δ) (hφ : WkTyping Γ' φ Γ) :
    SubstTyping Γ' (substWk σ φ) Δ := by
  refine ⟨hφ.ctxWf_left, hσ.2.1, fun x T hx => ?_⟩
  rw [substWk_apply, ← T.subst_wk σ φ]
  exact (hσ.2.2 x T hx).wk hφ

/-- If `Γ ⊢ σ : Δ`, `Δ ⊢ S : Ty_i`, and
`Γ ⊢ S[σ] : Ty_i`, then `Γ, x_0 : S[σ] ⊢ q(σ) : (Δ, x_0 : S)`. -/
theorem substTyping_q_aux {Γ Δ : Ctx} {σ : Subst} {S : Exp} {i j : ℕ}
    (hσ : SubstTyping Γ σ Δ) (hS : Typing Δ S (.ty i)) (hSσ : Typing Γ (S.subst σ) (.ty j)) :
    SubstTyping (S.subst σ :: Γ) (substQ σ) (S :: Δ) := by
  have hΓext : CtxWf (S.subst σ :: Γ) := CtxWf.ext hσ.1 hSσ
  refine ⟨hΓext, CtxWf.ext hσ.2.1 hS, fun y T hy => ?_⟩
  cases hy with
  | here _ S =>
    rw [substQ_zero, S.wk_shift_subst_q]
    exact Typing.var hΓext (CtxLookup.here Γ (S.subst σ))
  | there _ hy' =>
    rename_i z T'
    rw [substQ_succ, T'.wk_shift_subst_q]
    exact (hσ.2.2 z T' hy').wk (wkTyping_shift hσ.1 hSσ)

/-! ## Substitution Preservation of Judgments -/

/-- Substituting into a context telescope `Ξ` by `σ` over a base context. -/
@[expose] def substCtx (σ : Subst) : Ctx → Ctx
  | [] => []
  | S :: Ξ => S.subst (substQN Ξ.length σ) :: substCtx σ Ξ

@[simp]
theorem substCtx_nil (σ : Subst) : substCtx σ [] = [] := rfl

@[simp]
theorem substCtx_cons (σ : Subst) (S : Exp) (Ξ : Ctx) :
    substCtx σ (S :: Ξ) = S.subst (substQN Ξ.length σ) :: substCtx σ Ξ := rfl

/-- Telescope generalization of `substTyping_q_aux`: `q^{|Ξ|}(σ)` maps lookups in `Ξ ++ Δ`
to well-typed terms in `substCtx σ Ξ ++ Γ`. -/
theorem ctxLookup_substCtx {Γ Δ : Ctx} {σ : Subst}
    (hσ : ∀ x T, CtxLookup x T Δ → Typing Γ (σ x) (T.subst σ)) (Ξ : Ctx)
    (hWf : CtxWf (substCtx σ Ξ ++ Γ)) :
    ∀ x T, CtxLookup x T (Ξ ++ Δ) →
      Typing (substCtx σ Ξ ++ Γ) (substQN Ξ.length σ x) (T.subst (substQN Ξ.length σ)) := by
  induction Ξ with
  | nil => exact hσ
  | cons S Ξ ih =>
    intro x T hx
    cases hWf with
    | ext hWf' hSσ =>
      cases hx with
      | here _ S =>
        rw [List.length_cons, substQN_succ, substQ_zero, S.wk_shift_subst_q]
        exact Typing.var (CtxWf.ext hWf' hSσ)
          (CtxLookup.here (substCtx σ Ξ ++ Γ) (S.subst (substQN Ξ.length σ)))
      | there _ hx' =>
        rename_i z T'
        rw [List.length_cons, substQN_succ, substQ_succ, T'.wk_shift_subst_q]
        exact (ih hWf' z T' hx').wk (wkTyping_shift hWf' hSσ)

/-- Mutual telescope substitution preservation for `(CtxWf, Typing, Subtyping, TermEq)`. -/
theorem subst_telescope_mutual {Γ Δ : Ctx} {σ : Subst} (hσ : SubstTyping Γ σ Δ) :
    (∀ {Δ' : Ctx} (_ : CtxWf Δ') (Ξ : Ctx), Δ' = Ξ ++ Δ → CtxWf (substCtx σ Ξ ++ Γ)) ∧
    (∀ {Δ' : Ctx} {t T : Exp} (_ : Typing Δ' t T) (Ξ : Ctx), Δ' = Ξ ++ Δ →
      Typing (substCtx σ Ξ ++ Γ) (t.subst (substQN Ξ.length σ)) (T.subst (substQN Ξ.length σ))) ∧
    (∀ {Δ' : Ctx} {S T : Exp} (_ : Subtyping Δ' S T) (Ξ : Ctx), Δ' = Ξ ++ Δ →
      Subtyping (substCtx σ Ξ ++ Γ) (S.subst (substQN Ξ.length σ))
        (T.subst (substQN Ξ.length σ))) ∧
    (∀ {Δ' : Ctx} {t t' T : Exp} (_ : TermEq Δ' t t' T) (Ξ : Ctx), Δ' = Ξ ++ Δ →
      TermEq (substCtx σ Ξ ++ Γ) (t.subst (substQN Ξ.length σ))
        (t'.subst (substQN Ξ.length σ)) (T.subst (substQN Ξ.length σ))) := by
  apply judge_mutual_ind
    (fun {Δ'} _ => ∀ (Ξ : Ctx), Δ' = Ξ ++ Δ → CtxWf (substCtx σ Ξ ++ Γ))
    (fun {Δ' t T} _ => ∀ (Ξ : Ctx), Δ' = Ξ ++ Δ →
      Typing (substCtx σ Ξ ++ Γ) (t.subst (substQN Ξ.length σ)) (T.subst (substQN Ξ.length σ)))
    (fun {Δ' S T} _ => ∀ (Ξ : Ctx), Δ' = Ξ ++ Δ →
      Subtyping (substCtx σ Ξ ++ Γ) (S.subst (substQN Ξ.length σ)) (T.subst (substQN Ξ.length σ)))
    (fun {Δ' t t' T} _ => ∀ (Ξ : Ctx), Δ' = Ξ ++ Δ →
      TermEq (substCtx σ Ξ ++ Γ) (t.subst (substQN Ξ.length σ))
        (t'.subst (substQN Ξ.length σ)) (T.subst (substQN Ξ.length σ)))
  · intro Ξ hΞ
    cases Ξ with
    | nil => exact hσ.1
    | cons _ _ => cases hΞ
  · intro Δ₀ S i _ _ ihΔ₀ ihS Ξ hΞ
    cases Ξ with
    | nil => exact hσ.1
    | cons S₀ Ξ' =>
      cases hΞ
      exact CtxWf.ext (ihΔ₀ Ξ' rfl) (ihS Ξ' rfl)
  · intro Δ₀ i _ ihΓ Ξ hΞ; exact Typing.uWf i (ihΓ Ξ hΞ)
  · intro Δ₀ _ ihΓ Ξ hΞ; exact Typing.nWf (ihΓ Ξ hΞ)
  · intro Δ₀ S T i _ _ ihS ihT Ξ hΞ
    exact Typing.piWf (ihS Ξ hΞ) (ihT (S :: Ξ) (by simp [hΞ]))
  · intro Δ₀ x T _ hx ihΓ Ξ hΞ
    have hWf := ihΓ Ξ hΞ; subst hΞ
    exact ctxLookup_substCtx hσ.2.2 Ξ hWf x T hx
  · intro Δ₀ _ ihΓ Ξ hΞ; exact Typing.zeI (ihΓ Ξ hΞ)
  · intro Δ₀ t _ iht Ξ hΞ; exact Typing.suI (iht Ξ hΞ)
  · intro Δ₀ S t T i _ _ ihS iht Ξ hΞ
    exact Typing.lamI (ihS Ξ hΞ) (iht (S :: Ξ) (by simp [hΞ]))
  · intro Δ₀ S T r s i _ _ _ _ ihS ihT ihr ihs Ξ hΞ
    rw [Exp.subst_app, ← T.subst_ext_comm (substQN Ξ.length σ) s]
    exact Typing.lamE (ihS Ξ hΞ) (ihT (S :: Ξ) (by simp [hΞ])) (ihr Ξ hΞ) (ihs Ξ hΞ)
  · intro Δ₀ T z s t i _ _ _ _ ihT ihz ihs iht Ξ hΞ
    have hT' := ihT (.nat :: Ξ) (by simp [hΞ])
    have hz' := ihz Ξ hΞ
    have hs' := ihs (T :: .nat :: Ξ) (by simp [hΞ])
    have ht' := iht Ξ hΞ
    rw [← T.subst_ext_comm (substQN Ξ.length σ) .ze, Exp.subst_ze] at hz'
    rw [List.length_cons, List.length_cons, substQN_succ, substQN_succ,
      ← T.subst_substQ_recStepMotiveSubst (substQN Ξ.length σ)] at hs'
    rw [Exp.subst_elimN, ← T.subst_ext_comm (substQN Ξ.length σ) t]
    exact Typing.nE hT' hz' hs' ht'
  · intro Δ₀ t S T i _ _ _ ihT iht ihsub Ξ hΞ
    exact Typing.subsump (ihT Ξ hΞ) (iht Ξ hΞ) (ihsub Ξ hΞ)
  · intro Δ₀ i j _ hij ihΓ Ξ hΞ; exact Subtyping.subUniv (ihΓ Ξ hΞ) hij
  · intro Δ₀ S T U _ _ ih1 ih2 Ξ hΞ; exact Subtyping.subTrans (ih1 Ξ hΞ) (ih2 Ξ hΞ)
  · intro Δ₀ S T i _ _ ihT ihEq Ξ hΞ; exact Subtyping.subEq (ihT Ξ hΞ) (ihEq Ξ hΞ)
  · intro Δ₀ S S' T T' i _ _ _ _ _ _ ihS ihS' ihEqS ihT ihT' ihsubT Ξ hΞ
    exact Subtyping.subPi (ihS Ξ hΞ) (ihS' Ξ hΞ) (ihEqS Ξ hΞ)
      (ihT (S :: Ξ) (by simp [hΞ])) (ihT' (S' :: Ξ) (by simp [hΞ]))
      (ihsubT (S :: Ξ) (by simp [hΞ]))
  · intro Δ₀ t t' T _ ih1 Ξ hΞ; exact TermEq.tmSym (ih1 Ξ hΞ)
  · intro Δ₀ t t' t'' T _ _ ih1 ih2 Ξ hΞ; exact TermEq.tmTrans (ih1 Ξ hΞ) (ih2 Ξ hΞ)
  · intro Δ₀ t t' S T i _ _ _ ihT ihEq ihsub Ξ hΞ
    exact TermEq.tmSubsump (ihT Ξ hΞ) (ihEq Ξ hΞ) (ihsub Ξ hΞ)
  · intro Δ₀ x T _ hx ihΓ Ξ hΞ
    have hWf := ihΓ Ξ hΞ; subst hΞ
    exact (ctxLookup_substCtx hσ.2.2 Ξ hWf x T hx).refl
  · intro Δ₀ i _ ihΓ Ξ hΞ; exact TermEq.uCong i (ihΓ Ξ hΞ)
  · intro Δ₀ _ ihΓ Ξ hΞ; exact TermEq.nCong (ihΓ Ξ hΞ)
  · intro Δ₀ S S' T T' i _ _ ihS ihT Ξ hΞ
    exact TermEq.piCong (ihS Ξ hΞ) (ihT (S :: Ξ) (by simp [hΞ]))
  · intro Δ₀ _ ihΓ Ξ hΞ; exact TermEq.zeCong (ihΓ Ξ hΞ)
  · intro Δ₀ t t' _ iht Ξ hΞ; exact TermEq.suCong (iht Ξ hΞ)
  · intro Δ₀ S t t' T i _ _ ihS iht Ξ hΞ
    exact TermEq.lamCong (ihS Ξ hΞ) (iht (S :: Ξ) (by simp [hΞ]))
  · intro Δ₀ S T r r' s s' _ _ ihr ihs Ξ hΞ
    rw [Exp.subst_app, Exp.subst_app, ← T.subst_ext_comm (substQN Ξ.length σ) s]
    exact TermEq.appCong (ihr Ξ hΞ) (ihs Ξ hΞ)
  · intro Δ₀ T T' z z' s s' t t' i _ _ _ _ ihT ihz ihs iht Ξ hΞ
    have hT' := ihT (.nat :: Ξ) (by simp [hΞ])
    have hz' := ihz Ξ hΞ
    have hs' := ihs (T :: .nat :: Ξ) (by simp [hΞ])
    have ht' := iht Ξ hΞ
    rw [← T.subst_ext_comm (substQN Ξ.length σ) .ze, Exp.subst_ze] at hz'
    rw [List.length_cons, List.length_cons, substQN_succ, substQN_succ,
      ← T.subst_substQ_recStepMotiveSubst (substQN Ξ.length σ)] at hs'
    rw [Exp.subst_elimN, Exp.subst_elimN, ← T.subst_ext_comm (substQN Ξ.length σ) t]
    exact TermEq.recCong hT' hz' hs' ht'
  · intro Δ₀ S T t s i _ _ _ _ ihS ihT iht ihs Ξ hΞ
    rw [Exp.subst_app, Exp.subst_lam,
      ← t.subst_ext_comm (substQN Ξ.length σ) s,
      ← T.subst_ext_comm (substQN Ξ.length σ) s]
    exact TermEq.piBeta (ihS Ξ hΞ) (ihT (S :: Ξ) (by simp [hΞ]))
      (iht (S :: Ξ) (by simp [hΞ])) (ihs Ξ hΞ)
  · intro Δ₀ T z s i _ _ _ ihT ihz ihs Ξ hΞ
    have hT' := ihT (.nat :: Ξ) (by simp [hΞ])
    have hz' := ihz Ξ hΞ
    have hs' := ihs (T :: .nat :: Ξ) (by simp [hΞ])
    rw [← T.subst_ext_comm (substQN Ξ.length σ) .ze, Exp.subst_ze] at hz'
    rw [List.length_cons, List.length_cons, substQN_succ, substQN_succ,
      ← T.subst_substQ_recStepMotiveSubst (substQN Ξ.length σ)] at hs'
    rw [Exp.subst_elimN, Exp.subst_ze, ← T.subst_ext_comm (substQN Ξ.length σ) .ze, Exp.subst_ze]
    exact TermEq.nBetaZe hT' hz' hs'
  · intro Δ₀ T z s t i _ _ _ _ ihT ihz ihs iht Ξ hΞ
    have hT' := ihT (.nat :: Ξ) (by simp [hΞ])
    have hz' := ihz Ξ hΞ
    have hs' := ihs (T :: .nat :: Ξ) (by simp [hΞ])
    have ht' := iht Ξ hΞ
    rw [← T.subst_ext_comm (substQN Ξ.length σ) .ze, Exp.subst_ze] at hz'
    rw [List.length_cons, List.length_cons, substQN_succ, substQN_succ,
      ← T.subst_substQ_recStepMotiveSubst (substQN Ξ.length σ)] at hs'
    rw [Exp.subst_elimN, Exp.subst_su,
      ← s.subst_substQ_substQ_substDouble (substQN Ξ.length σ) t (.elimN T z s t),
      ← T.subst_ext_comm (substQN Ξ.length σ) (.su t), Exp.subst_su]
    exact TermEq.nBetaSu hT' hz' hs' ht'
  · intro Δ₀ S T t i _ _ _ ihS ihT iht Ξ hΞ
    simp only [Exp.subst_lam, Exp.subst_app, Exp.subst_var, substQ_zero,
      Exp.wk_shift_subst_q, Exp.subst_pi]
    exact TermEq.piEta (ihS Ξ hΞ) (ihT (S :: Ξ) (by simp [hΞ])) (iht Ξ hΞ)

/-- If `Δ ⊢ t : T` and `Γ ⊢ σ : Δ`, then
`Γ ⊢ t[σ] : T[σ]`. -/
theorem Typing.subst {Γ Δ : Ctx} {t T : Exp} {σ : Subst}
    (h : Typing Δ t T) (hσ : SubstTyping Γ σ Δ) :
    Typing Γ (t.subst σ) (T.subst σ) :=
  (subst_telescope_mutual hσ).2.1 h [] rfl

/-- If `Δ ⊢ t ≈ t' : T` and `Γ ⊢ σ : Δ`, then
`Γ ⊢ t[σ] ≈ t'[σ] : T[σ]`. -/
theorem TermEq.subst {Γ Δ : Ctx} {t t' T : Exp} {σ : Subst}
    (h : TermEq Δ t t' T) (hσ : SubstTyping Γ σ Δ) :
    TermEq Γ (t.subst σ) (t'.subst σ) (T.subst σ) :=
  (subst_telescope_mutual hσ).2.2.2 h [] rfl

/-- If `Δ ⊢ S ≲ T` and `Γ ⊢ σ : Δ`, then
`Γ ⊢ S[σ] ≲ T[σ]`. -/
theorem Subtyping.subst {Γ Δ : Ctx} {S T : Exp} {σ : Subst}
    (h : Subtyping Δ S T) (hσ : SubstTyping Γ σ Δ) :
    Subtyping Γ (S.subst σ) (T.subst σ) :=
  (subst_telescope_mutual hσ).2.2.1 h [] rfl

/-- If `Γ ⊢ σ : Δ` and `Δ ⊢ S : Ty_i`, then `Γ, x_0 : S[σ] ⊢ q(σ) : (Δ, x_0 : S)`. -/
theorem substTyping_q {Γ Δ : Ctx} {σ : Subst} {S : Exp} {i : ℕ}
    (hσ : SubstTyping Γ σ Δ) (hS : Typing Δ S (.ty i)) :
    SubstTyping (S.subst σ :: Γ) (substQ σ) (S :: Δ) :=
  substTyping_q_aux hσ hS (hS.subst hσ)

/-- If `Γ ⊢ σ : Δ` and `Γ' ⊢ τ : Γ`, then
`Γ' ⊢ σ ∘ τ : Δ`. -/
theorem substTyping_comp {Γ Γ' Δ : Ctx} {σ τ : Subst}
    (hσ : SubstTyping Γ σ Δ) (hτ : SubstTyping Γ' τ Γ) :
    SubstTyping Γ' (substComp σ τ) Δ := by
  refine ⟨hτ.1, hσ.2.1, fun x T hx => ?_⟩
  rw [substComp_apply, ← T.subst_subst σ τ]
  exact (hσ.2.2 x T hx).subst hτ

/-- If `Γ, x : S ⊢ t : T` and `Γ ⊢ s : S`, then
`Γ ⊢ t[s/x] : T[s/x]`. -/
theorem Typing.substSingle_of_typing {Γ : Ctx} {S t T s : Exp}
    (ht : Typing (S :: Γ) t T) (hs : Typing Γ s S) :
    Typing Γ (t.subst (substSingle s)) (T.subst (substSingle s)) := by
  cases ht.ctxWf with
  | ext hΓ hS =>
    exact ht.subst (substTyping_single hΓ hS hs)

/-- Double substitution typing for `Nat` elimination:
if `Γ, x : Nat ⊢ T : Ty_i`, `Γ ⊢ t : Nat`, and `Γ ⊢ e : T[t/x]`, then
`Γ ⊢ [t/x, e/y] : (Γ, x : Nat, y : T)`. -/
theorem substTyping_double {Γ : Ctx} {T t e : Exp} {i : ℕ}
    (hT : Typing (.nat :: Γ) T (.ty i)) (ht : Typing Γ t .nat)
    (he : Typing Γ e (T.subst (substSingle t))) :
    SubstTyping Γ (substDouble t e) (T :: .nat :: Γ) := by
  have hΓ : CtxWf Γ := ht.ctxWf
  have h1 : SubstTyping Γ (substSingle t) (.nat :: Γ) :=
    substTyping_single hΓ (Typing.nWf hΓ) ht
  exact substTyping_ext h1 hT he

end Papers.arxiv_2610_21131
