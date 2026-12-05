module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jason Z. S. Hu, "Normalization by Evaluation with Substitutions as Operations",
arXiv:2610.21131 (v1), https://arxiv.org/abs/2610.21131v1. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2610_21131.Rules

/-!
# Weakening Typing and Weakening Preservation (`sec_props.tex:1–182`)

This module formalizes Section 4.1 of Jason Z. S. Hu,
*"Normalization by Evaluation with Substitutions as Operations"* (`arXiv:2610.21131v1`),
under standard Lean axioms.

## Main declarations

* `WkTyping`, `wkTyping_id`, `wkTyping_shift`, `wkTyping_q`, `wkTyping_comp`: well-typed weakenings.
* `wkCtx`: telescope weakening on contexts.
* `Typing.wk`, `TermEq.wk`, `Subtyping.wk`: weakening preservation of judgments.

## Source correspondence

* Weakening typing: `sec_rules.tex:132–204`, `\label{lem:wk-id-wt}` (`wkTyping_id`),
  `\label{lem:wk-shift-wt}` (`wkTyping_shift`), `\label{lem:wk-q-wt}` (`wkTyping_q`),
  `\label{lem:wk-comp-wt}` (`wkTyping_comp`).
* Weakening preservation: `\label{lem:wk-typing}` (`Typing.wk`, `TermEq.wk`, `Subtyping.wk`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_21131

/-! ## Weakening Typing (`sec_rules.tex:132–204`) -/

/-- Well-typed weakening `Γ ⊢_w φ : Δ`. -/
def WkTyping (Γ : Ctx) (φ : Wk) (Δ : Ctx) : Prop :=
  CtxWf Γ ∧ CtxWf Δ ∧ ∀ x T, CtxLookup x T Δ → CtxLookup (φ x) (T.wk φ) Γ

@[simp]
theorem wkTyping_iff {Γ : Ctx} {φ : Wk} {Δ : Ctx} :
    WkTyping Γ φ Δ ↔
      (CtxWf Γ ∧ CtxWf Δ ∧ ∀ x T, CtxLookup x T Δ → CtxLookup (φ x) (T.wk φ) Γ) :=
  Iff.rfl

/-- Left context well-formedness from a weakening typing judgment. -/
theorem WkTyping.ctxWf_left {Γ : Ctx} {φ : Wk} {Δ : Ctx} (h : WkTyping Γ φ Δ) : CtxWf Γ := h.1

/-- Right context well-formedness from a weakening typing judgment. -/
theorem WkTyping.ctxWf_right {Γ : Ctx} {φ : Wk} {Δ : Ctx} (h : WkTyping Γ φ Δ) : CtxWf Δ := h.2.1

/-- Context lookup preservation from a weakening typing judgment. -/
theorem WkTyping.lookup {Γ : Ctx} {φ : Wk} {Δ : Ctx} (h : WkTyping Γ φ Δ)
    {x : ℕ} {T : Exp} (hx : CtxLookup x T Δ) : CtxLookup (φ x) (T.wk φ) Γ :=
  h.2.2 x T hx

/-- If `⊢ Γ`, then `Γ ⊢_w id : Γ`. -/
theorem wkTyping_id {Γ : Ctx} (hΓ : CtxWf Γ) : WkTyping Γ wkId Γ := by
  refine ⟨hΓ, hΓ, fun x T hx => ?_⟩
  simpa using hx

/-- If `⊢ Γ` and `Γ ⊢ S : Ty_i`, then
`Γ, x_0 : S ⊢_w ⇑ : Γ`. -/
theorem wkTyping_shift {Γ : Ctx} {S : Exp} {i : ℕ}
    (hΓ : CtxWf Γ) (hS : Typing Γ S (.ty i)) :
    WkTyping (S :: Γ) wkShift Γ :=
  ⟨CtxWf.ext hΓ hS, hΓ, fun _ _ hx => CtxLookup.there S hx⟩

/-- Pure lookup preservation under `q(φ)`. -/
theorem ctxLookup_wkQ {Γ Δ : Ctx} {φ : Wk} (S : Exp)
    (hφ : ∀ x T, CtxLookup x T Δ → CtxLookup (φ x) (T.wk φ) Γ) :
    ∀ y T, CtxLookup y T (S :: Δ) → CtxLookup (wkQ φ y) (T.wk (wkQ φ)) (S.wk φ :: Γ) := by
  intro y T hy
  cases hy with
  | here _ S =>
    have hcomm : (S.wk wkShift).wk (wkQ φ) = (S.wk φ).wk wkShift := by
      rw [Exp.wk_wk, Exp.wk_wk]; rfl
    rw [wkQ_zero, hcomm]
    exact CtxLookup.here Γ (S.wk φ)
  | there _ hy' =>
    rename_i z T'
    have hcomm : (T'.wk wkShift).wk (wkQ φ) = (T'.wk φ).wk wkShift := by
      rw [Exp.wk_wk, Exp.wk_wk]; rfl
    rw [wkQ_succ, hcomm]
    exact CtxLookup.there (S.wk φ) (hφ z T' hy')

/-- If `Γ ⊢_w ψ : Δ` and `Δ ⊢_w φ : Θ`, then
`Γ ⊢_w φ ∘ ψ : Θ`. -/
theorem wkTyping_comp {Γ Δ Θ : Ctx} {φ ψ : Wk}
    (hψ : WkTyping Γ ψ Δ) (hφ : WkTyping Δ φ Θ) :
    WkTyping Γ (wkComp φ ψ) Θ := by
  refine ⟨hψ.1, hφ.2.1, fun x T hx => ?_⟩
  rw [wkComp_apply, ← T.wk_wk φ ψ]
  exact hψ.2.2 (φ x) (T.wk φ) (hφ.2.2 x T hx)

/-! ## Weakening Preservation of Judgments -/

/-- Weakening a context telescope `Ξ` by `φ` over a base context. -/
@[expose] def wkCtx (φ : Wk) : Ctx → Ctx
  | [] => []
  | S :: Ξ => S.wk (wkQN Ξ.length φ) :: wkCtx φ Ξ

@[simp]
theorem wkCtx_nil (φ : Wk) : wkCtx φ [] = [] := rfl

@[simp]
theorem wkCtx_cons (φ : Wk) (S : Exp) (Ξ : Ctx) :
    wkCtx φ (S :: Ξ) = S.wk (wkQN Ξ.length φ) :: wkCtx φ Ξ := rfl

/-- Telescope generalization of `ctxLookup_wkQ`: `q^{|Ξ|}(φ)` preserves lookups across `Ξ ++ Δ`. -/
theorem ctxLookup_wkCtx {Γ Δ : Ctx} {φ : Wk}
    (hφ : ∀ x T, CtxLookup x T Δ → CtxLookup (φ x) (T.wk φ) Γ) (Ξ : Ctx) :
    ∀ x T, CtxLookup x T (Ξ ++ Δ) →
      CtxLookup (wkQN Ξ.length φ x) (T.wk (wkQN Ξ.length φ)) (wkCtx φ Ξ ++ Γ) := by
  induction Ξ with
  | nil => exact hφ
  | cons S Ξ ih =>
    intro x T hx
    exact ctxLookup_wkQ S ih x T hx

/-- Mutual telescope weakening preservation for `(CtxWf, Typing, Subtyping, TermEq)`. -/
theorem wk_telescope_mutual {Γ Δ : Ctx} {φ : Wk} (hφ : WkTyping Γ φ Δ) :
    (∀ {Δ' : Ctx} (_ : CtxWf Δ') (Ξ : Ctx), Δ' = Ξ ++ Δ → CtxWf (wkCtx φ Ξ ++ Γ)) ∧
    (∀ {Δ' : Ctx} {t T : Exp} (_ : Typing Δ' t T) (Ξ : Ctx), Δ' = Ξ ++ Δ →
      Typing (wkCtx φ Ξ ++ Γ) (t.wk (wkQN Ξ.length φ)) (T.wk (wkQN Ξ.length φ))) ∧
    (∀ {Δ' : Ctx} {S T : Exp} (_ : Subtyping Δ' S T) (Ξ : Ctx), Δ' = Ξ ++ Δ →
      Subtyping (wkCtx φ Ξ ++ Γ) (S.wk (wkQN Ξ.length φ)) (T.wk (wkQN Ξ.length φ))) ∧
    (∀ {Δ' : Ctx} {t t' T : Exp} (_ : TermEq Δ' t t' T) (Ξ : Ctx), Δ' = Ξ ++ Δ →
      TermEq (wkCtx φ Ξ ++ Γ) (t.wk (wkQN Ξ.length φ))
        (t'.wk (wkQN Ξ.length φ)) (T.wk (wkQN Ξ.length φ))) := by
  apply judge_mutual_ind
    (fun {Δ'} _ => ∀ (Ξ : Ctx), Δ' = Ξ ++ Δ → CtxWf (wkCtx φ Ξ ++ Γ))
    (fun {Δ' t T} _ => ∀ (Ξ : Ctx), Δ' = Ξ ++ Δ →
      Typing (wkCtx φ Ξ ++ Γ) (t.wk (wkQN Ξ.length φ)) (T.wk (wkQN Ξ.length φ)))
    (fun {Δ' S T} _ => ∀ (Ξ : Ctx), Δ' = Ξ ++ Δ →
      Subtyping (wkCtx φ Ξ ++ Γ) (S.wk (wkQN Ξ.length φ)) (T.wk (wkQN Ξ.length φ)))
    (fun {Δ' t t' T} _ => ∀ (Ξ : Ctx), Δ' = Ξ ++ Δ →
      TermEq (wkCtx φ Ξ ++ Γ) (t.wk (wkQN Ξ.length φ))
        (t'.wk (wkQN Ξ.length φ)) (T.wk (wkQN Ξ.length φ)))
  · intro Ξ hΞ
    cases Ξ with
    | nil => exact hφ.1
    | cons _ _ => cases hΞ
  · intro Δ₀ S i _ _ ihΔ₀ ihS Ξ hΞ
    cases Ξ with
    | nil => exact hφ.1
    | cons S₀ Ξ' =>
      cases hΞ
      exact CtxWf.ext (ihΔ₀ Ξ' rfl) (ihS Ξ' rfl)
  · intro Δ₀ i _ ihΓ Ξ hΞ; exact Typing.uWf i (ihΓ Ξ hΞ)
  · intro Δ₀ _ ihΓ Ξ hΞ; exact Typing.nWf (ihΓ Ξ hΞ)
  · intro Δ₀ S T i _ _ ihS ihT Ξ hΞ
    exact Typing.piWf (ihS Ξ hΞ) (ihT (S :: Ξ) (by simp [hΞ]))
  · intro Δ₀ x T _ hx ihΓ Ξ hΞ
    have hWf := ihΓ Ξ hΞ; subst hΞ
    exact Typing.var hWf (ctxLookup_wkCtx hφ.2.2 Ξ x T hx)
  · intro Δ₀ _ ihΓ Ξ hΞ; exact Typing.zeI (ihΓ Ξ hΞ)
  · intro Δ₀ t _ iht Ξ hΞ; exact Typing.suI (iht Ξ hΞ)
  · intro Δ₀ S t T i _ _ ihS iht Ξ hΞ
    exact Typing.lamI (ihS Ξ hΞ) (iht (S :: Ξ) (by simp [hΞ]))
  · intro Δ₀ S T r s i _ _ _ _ ihS ihT ihr ihs Ξ hΞ
    rw [Exp.wk_app, ← T.wk_substSingle_comm (wkQN Ξ.length φ) s]
    exact Typing.lamE (ihS Ξ hΞ) (ihT (S :: Ξ) (by simp [hΞ])) (ihr Ξ hΞ) (ihs Ξ hΞ)
  · intro Δ₀ T z s t i _ _ _ _ ihT ihz ihs iht Ξ hΞ
    have hT' := ihT (.nat :: Ξ) (by simp [hΞ])
    have hz' := ihz Ξ hΞ
    have hs' := ihs (T :: .nat :: Ξ) (by simp [hΞ])
    have ht' := iht Ξ hΞ
    rw [← T.wk_substSingle_comm (wkQN Ξ.length φ) .ze, Exp.wk_ze] at hz'
    rw [List.length_cons, List.length_cons, wkQN_succ, wkQN_succ,
      ← T.wk_wkQ_recStepMotiveSubst (wkQN Ξ.length φ)] at hs'
    rw [Exp.wk_elimN, ← T.wk_substSingle_comm (wkQN Ξ.length φ) t]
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
    exact TermEq.varCong hWf (ctxLookup_wkCtx hφ.2.2 Ξ x T hx)
  · intro Δ₀ i _ ihΓ Ξ hΞ; exact TermEq.uCong i (ihΓ Ξ hΞ)
  · intro Δ₀ _ ihΓ Ξ hΞ; exact TermEq.nCong (ihΓ Ξ hΞ)
  · intro Δ₀ S S' T T' i _ _ ihS ihT Ξ hΞ
    exact TermEq.piCong (ihS Ξ hΞ) (ihT (S :: Ξ) (by simp [hΞ]))
  · intro Δ₀ _ ihΓ Ξ hΞ; exact TermEq.zeCong (ihΓ Ξ hΞ)
  · intro Δ₀ t t' _ iht Ξ hΞ; exact TermEq.suCong (iht Ξ hΞ)
  · intro Δ₀ S t t' T i _ _ ihS iht Ξ hΞ
    exact TermEq.lamCong (ihS Ξ hΞ) (iht (S :: Ξ) (by simp [hΞ]))
  · intro Δ₀ S T r r' s s' _ _ ihr ihs Ξ hΞ
    rw [Exp.wk_app, Exp.wk_app, ← T.wk_substSingle_comm (wkQN Ξ.length φ) s]
    exact TermEq.appCong (ihr Ξ hΞ) (ihs Ξ hΞ)
  · intro Δ₀ T T' z z' s s' t t' i _ _ _ _ ihT ihz ihs iht Ξ hΞ
    have hT' := ihT (.nat :: Ξ) (by simp [hΞ])
    have hz' := ihz Ξ hΞ
    have hs' := ihs (T :: .nat :: Ξ) (by simp [hΞ])
    have ht' := iht Ξ hΞ
    rw [← T.wk_substSingle_comm (wkQN Ξ.length φ) .ze, Exp.wk_ze] at hz'
    rw [List.length_cons, List.length_cons, wkQN_succ, wkQN_succ,
      ← T.wk_wkQ_recStepMotiveSubst (wkQN Ξ.length φ)] at hs'
    rw [Exp.wk_elimN, Exp.wk_elimN, ← T.wk_substSingle_comm (wkQN Ξ.length φ) t]
    exact TermEq.recCong hT' hz' hs' ht'
  · intro Δ₀ S T t s i _ _ _ _ ihS ihT iht ihs Ξ hΞ
    rw [Exp.wk_app, Exp.wk_lam,
      ← t.wk_substSingle_comm (wkQN Ξ.length φ) s,
      ← T.wk_substSingle_comm (wkQN Ξ.length φ) s]
    exact TermEq.piBeta (ihS Ξ hΞ) (ihT (S :: Ξ) (by simp [hΞ]))
      (iht (S :: Ξ) (by simp [hΞ])) (ihs Ξ hΞ)
  · intro Δ₀ T z s i _ _ _ ihT ihz ihs Ξ hΞ
    have hT' := ihT (.nat :: Ξ) (by simp [hΞ])
    have hz' := ihz Ξ hΞ
    have hs' := ihs (T :: .nat :: Ξ) (by simp [hΞ])
    rw [← T.wk_substSingle_comm (wkQN Ξ.length φ) .ze, Exp.wk_ze] at hz'
    rw [List.length_cons, List.length_cons, wkQN_succ, wkQN_succ,
      ← T.wk_wkQ_recStepMotiveSubst (wkQN Ξ.length φ)] at hs'
    rw [Exp.wk_elimN, Exp.wk_ze, ← T.wk_substSingle_comm (wkQN Ξ.length φ) .ze, Exp.wk_ze]
    exact TermEq.nBetaZe hT' hz' hs'
  · intro Δ₀ T z s t i _ _ _ _ ihT ihz ihs iht Ξ hΞ
    have hT' := ihT (.nat :: Ξ) (by simp [hΞ])
    have hz' := ihz Ξ hΞ
    have hs' := ihs (T :: .nat :: Ξ) (by simp [hΞ])
    have ht' := iht Ξ hΞ
    rw [← T.wk_substSingle_comm (wkQN Ξ.length φ) .ze, Exp.wk_ze] at hz'
    rw [List.length_cons, List.length_cons, wkQN_succ, wkQN_succ,
      ← T.wk_wkQ_recStepMotiveSubst (wkQN Ξ.length φ)] at hs'
    rw [Exp.wk_elimN, Exp.wk_su,
      ← s.wk_wkQ_wkQ_substDouble (wkQN Ξ.length φ) t (.elimN T z s t),
      ← T.wk_substSingle_comm (wkQN Ξ.length φ) (.su t), Exp.wk_su]
    exact TermEq.nBetaSu hT' hz' hs' ht'
  · intro Δ₀ S T t i _ _ _ ihS ihT iht Ξ hΞ
    have hcomm :
        (t.wk wkShift).wk (wkQ (wkQN Ξ.length φ)) =
          (t.wk (wkQN Ξ.length φ)).wk wkShift := by
      rw [Exp.wk_wk, Exp.wk_wk]; rfl
    rw [Exp.wk_lam, Exp.wk_app, Exp.wk_var, wkQ_zero, hcomm, Exp.wk_pi]
    exact TermEq.piEta (ihS Ξ hΞ) (ihT (S :: Ξ) (by simp [hΞ])) (iht Ξ hΞ)

/-- If `Γ ⊢ t : T` and `Δ ⊢_w φ : Γ`, then
`Δ ⊢ t[φ] : T[φ]`. -/
theorem Typing.wk {Γ Δ : Ctx} {t T : Exp} {φ : Wk}
    (h : Typing Γ t T) (hφ : WkTyping Δ φ Γ) :
    Typing Δ (t.wk φ) (T.wk φ) :=
  (wk_telescope_mutual hφ).2.1 h [] rfl

/-- If `Γ ⊢ t ≈ t' : T` and `Δ ⊢_w φ : Γ`, then
`Δ ⊢ t[φ] ≈ t'[φ] : T[φ]`. -/
theorem TermEq.wk {Γ Δ : Ctx} {t t' T : Exp} {φ : Wk}
    (h : TermEq Γ t t' T) (hφ : WkTyping Δ φ Γ) :
    TermEq Δ (t.wk φ) (t'.wk φ) (T.wk φ) :=
  (wk_telescope_mutual hφ).2.2.2 h [] rfl

/-- If `Γ ⊢ S ≲ T` and `Δ ⊢_w φ : Γ`, then
`Δ ⊢ S[φ] ≲ T[φ]`. -/
theorem Subtyping.wk {Γ Δ : Ctx} {S T : Exp} {φ : Wk}
    (h : Subtyping Γ S T) (hφ : WkTyping Δ φ Γ) :
    Subtyping Δ (S.wk φ) (T.wk φ) :=
  (wk_telescope_mutual hφ).2.2.1 h [] rfl

/-- If `Γ ⊢_w φ : Δ` and `Δ ⊢ S : Ty_i`, then
`Γ, x_0 : S[φ] ⊢_w q(φ) : (Δ, x_0 : S)`. -/
theorem wkTyping_q {Γ Δ : Ctx} {φ : Wk} {S : Exp} {i : ℕ}
    (hφ : WkTyping Γ φ Δ) (hS : Typing Δ S (.ty i)) :
    WkTyping (S.wk φ :: Γ) (wkQ φ) (S :: Δ) :=
  ⟨CtxWf.ext hφ.1 (hS.wk hφ), CtxWf.ext hφ.2.1 hS, ctxLookup_wkQ S hφ.2.2⟩

end Papers.arxiv_2610_21131
