module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jason Z. S. Hu, "Normalization by Evaluation with Substitutions as Operations",
arXiv:2610.21131 (v1), https://arxiv.org/abs/2610.21131v1. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2610_21131.SyntacticProps

/-!
# Presupposition and Substitution Equivalence (`sec_props.tex:621–1240`)

This module formalizes Sections 4.4–4.6 of Jason Z. S. Hu,
*"Normalization by Evaluation with Substitutions as Operations"* (`arXiv:2610.21131v1`),
under standard Lean axioms.

## Main declarations

* `substTyping_id_conv`: context conversion via the identity substitution.
* `SubstEquiv`, `substEquiv_q`, `Typing.substEquiv`, `TermEq.substEquiv`, `Subtyping.substEquiv`,
  `subst_head_eq`: pointwise substitution equivalence and preservation.
* `Typing.presup`, `TermEq.presup`, `Subtyping.presup`: presupposition of syntactic judgments.

## Source correspondence

* Presupposition: `\label{lem:presup}` (`Typing.presup`, `TermEq.presup`, `Subtyping.presup`).
* Substitution equivalence: `\label{def:subst-equiv}` (`SubstEquiv`), `\label{lem:q-subst-equiv}`
  (`substEquiv_q`), `\label{lem:subst-equiv-preserves}` (`Typing.substEquiv`,
  `TermEq.substEquiv`, `Subtyping.substEquiv`), `\label{cor:subst-head-eq}` (`subst_head_eq`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_21131

/-! ## Context Conversion and Substitution Equivalence (Part 1) -/

/-- Context conversion via identity substitution: if `Γ ⊢ S : Ty_i`, `Γ ⊢ S' : Ty_i`, and
`Γ ⊢ S ≈ S' : Ty_i`, then `Γ, x : S' ⊢ id : (Γ, x : S)`. -/
theorem substTyping_id_conv {Γ : Ctx} {S S' : Exp} {i : ℕ}
    (hS : Typing Γ S (.ty i)) (hS' : Typing Γ S' (.ty i))
    (hEq : TermEq Γ S S' (.ty i)) :
    SubstTyping (S' :: Γ) substId (S :: Γ) := by
  have hΓ : CtxWf Γ := hS.ctxWf
  have hΓS' : CtxWf (S' :: Γ) := CtxWf.ext hΓ hS'
  have hwk : WkTyping (S' :: Γ) wkShift Γ := wkTyping_shift hΓ hS'
  refine substTyping_iff.2 ⟨hΓS', CtxWf.ext hΓ hS, fun y T hy => ?_⟩
  rw [substId_apply, T.subst_id]
  cases hy with
  | here _ S =>
    have hvar : Typing (S' :: Γ) (.var 0) (S'.wk wkShift) :=
      Typing.var hΓS' (CtxLookup.here Γ S')
    have hSwk : Typing (S' :: Γ) (S.wk wkShift) (.ty i) := hS.wk hwk
    have hEqWk : TermEq (S' :: Γ) (S'.wk wkShift) (S.wk wkShift) (.ty i) :=
      (TermEq.tmSym hEq).wk hwk
    exact Typing.subsump hSwk hvar (Subtyping.subEq hSwk hEqWk)
  | there _ hy' =>
    exact Typing.var hΓS' (CtxLookup.there S' hy')

/-- Substitution equivalence
`Γ ⊢ σ ≈ σ' : Δ`. -/
def SubstEquiv (Γ : Ctx) (σ σ' : Subst) (Δ : Ctx) : Prop :=
  SubstTyping Γ σ Δ ∧ SubstTyping Γ σ' Δ ∧
    ∀ x T, CtxLookup x T Δ → TermEq Γ (σ x) (σ' x) (T.subst σ)

@[simp]
theorem substEquiv_iff {Γ : Ctx} {σ σ' : Subst} {Δ : Ctx} :
    SubstEquiv Γ σ σ' Δ ↔
      (SubstTyping Γ σ Δ ∧ SubstTyping Γ σ' Δ ∧
        ∀ x T, CtxLookup x T Δ → TermEq Γ (σ x) (σ' x) (T.subst σ)) :=
  Iff.rfl

/-- Left substitution typing from substitution equivalence. -/
theorem SubstEquiv.substTyping_left {Γ : Ctx} {σ σ' : Subst} {Δ : Ctx}
    (h : SubstEquiv Γ σ σ' Δ) : SubstTyping Γ σ Δ := h.1

/-- Right substitution typing from substitution equivalence. -/
theorem SubstEquiv.substTyping_right {Γ : Ctx} {σ σ' : Subst} {Δ : Ctx}
    (h : SubstEquiv Γ σ σ' Δ) : SubstTyping Γ σ' Δ := h.2.1

/-- Pointwise term equality lookup from substitution equivalence. -/
theorem SubstEquiv.lookup {Γ : Ctx} {σ σ' : Subst} {Δ : Ctx}
    (h : SubstEquiv Γ σ σ' Δ) {x : ℕ} {T : Exp} (hx : CtxLookup x T Δ) :
    TermEq Γ (σ x) (σ' x) (T.subst σ) :=
  h.2.2 x T hx

/-- Reflexivity of substitution equivalence: `Γ ⊢ σ : Δ ⟹ Γ ⊢ σ ≈ σ : Δ`. -/
theorem SubstTyping.equivRefl {Γ Δ : Ctx} {σ : Subst} (hσ : SubstTyping Γ σ Δ) :
    SubstEquiv Γ σ σ Δ :=
  ⟨hσ, hσ, fun _ _ hx => (hσ.lookup hx).refl⟩

/-- Extension of equivalent substitutions by equal head terms. -/
theorem substEquiv_ext {Γ Δ : Ctx} {σ σ' : Subst} {S s s' : Exp} {i : ℕ}
    (hσσ' : SubstEquiv Γ σ σ' Δ) (hS : Typing Δ S (.ty i))
    (hs : Typing Γ s (S.subst σ)) (hs' : Typing Γ s' (S.subst σ'))
    (hss' : TermEq Γ s s' (S.subst σ)) :
    SubstEquiv Γ (substExt σ s) (substExt σ' s') (S :: Δ) := by
  refine ⟨substTyping_ext hσσ'.1 hS hs, substTyping_ext hσσ'.2.1 hS hs', fun y T hy => ?_⟩
  cases hy with
  | here _ S =>
    rw [substExt_zero, substExt_zero, S.wk_subst, substComp_shift_ext]
    exact hss'
  | there _ hy' =>
    rename_i z T'
    rw [substExt_succ, substExt_succ, T'.wk_subst, substComp_shift_ext]
    exact hσσ'.2.2 z T' hy'

/-- If `Γ ⊢ σ ≈ σ' : Δ` and `Δ ⊢ S : Ty_i`,
then `Γ, x : S[σ] ⊢ q(σ) ≈ q(σ') : (Δ, x : S)`. -/
theorem substEquiv_q_aux {Γ Δ : Ctx} {σ σ' : Subst} {S : Exp} {i : ℕ}
    (hσσ' : SubstEquiv Γ σ σ' Δ) (hS : Typing Δ S (.ty i))
    (hSEq : TermEq Γ (S.subst σ) (S.subst σ') (.ty i)) :
    SubstEquiv (S.subst σ :: Γ) (substQ σ) (substQ σ') (S :: Δ) := by
  have hSσ : Typing Γ (S.subst σ) (.ty i) := hS.subst hσσ'.1
  have hSσ' : Typing Γ (S.subst σ') (.ty i) := hS.subst hσσ'.2.1
  have hqσ : SubstTyping (S.subst σ :: Γ) (substQ σ) (S :: Δ) := substTyping_q hσσ'.1 hS
  have hqσ'_raw : SubstTyping (S.subst σ' :: Γ) (substQ σ') (S :: Δ) :=
    substTyping_q hσσ'.2.1 hS
  have hconv : SubstTyping (S.subst σ :: Γ) substId (S.subst σ' :: Γ) :=
    substTyping_id_conv hSσ' hSσ (TermEq.tmSym hSEq)
  have hqσ' : SubstTyping (S.subst σ :: Γ) (substQ σ') (S :: Δ) := by
    simpa [substComp_id_right] using substTyping_comp hqσ'_raw hconv
  refine ⟨hqσ, hqσ', fun y T hy => ?_⟩
  cases hy with
  | here _ S =>
    rw [substQ_zero, substQ_zero, S.wk_shift_subst_q]
    exact TermEq.varCong hqσ.ctxWf_left (CtxLookup.here Γ (S.subst σ))
  | there _ hy' =>
    rename_i z T'
    rw [substQ_succ, substQ_succ, T'.wk_shift_subst_q]
    exact (hσσ'.2.2 z T' hy').wk (wkTyping_shift hσσ'.1.ctxWf_left hSσ)

/-- If `Δ ⊢ t : T` and `Γ ⊢ σ ≈ σ' : Δ`, then `Γ ⊢ t[σ] ≈ t[σ'] : T[σ]`. -/
theorem Typing.substEquiv {Γ Δ : Ctx} {t T : Exp} {σ σ' : Subst}
    (h : Typing Δ t T) (hσσ' : SubstEquiv Γ σ σ' Δ) :
    TermEq Γ (t.subst σ) (t.subst σ') (T.subst σ) := by
  induction h using Typing.ind_only generalizing Γ σ σ' with
  | uWf i _ =>
    exact TermEq.uCong i hσσ'.1.ctxWf_left
  | nWf _ =>
    exact TermEq.nCong hσσ'.1.ctxWf_left
  | piWf hS _ ihS ihT =>
    have hSEq := ihS hσσ'
    have hq := substEquiv_q_aux hσσ' hS hSEq
    exact TermEq.piCong hSEq (ihT hq)
  | var _ hx =>
    exact hσσ'.2.2 _ _ hx
  | zeI _ =>
    exact TermEq.zeCong hσσ'.1.ctxWf_left
  | suI _ iht =>
    exact TermEq.suCong (iht hσσ')
  | lamI hS _ ihS iht =>
    have hSEq := ihS hσσ'
    have hq := substEquiv_q_aux hσσ' hS hSEq
    exact TermEq.lamCong (hS.subst hσσ'.1) (iht hq)
  | @lamE _ S T r s i _ _ _ _ _ _ ihr ihs =>
    rw [Exp.subst_app, Exp.subst_app, ← T.subst_ext_comm σ s]
    exact TermEq.appCong (ihr hσσ') (ihs hσσ')
  | @nE _ T z s t i hT _ _ _ ihT ihz ihs iht =>
    have hNatEq : TermEq Γ (Exp.nat.subst σ) (Exp.nat.subst σ') (.ty 0) :=
      TermEq.nCong hσσ'.1.ctxWf_left
    have hq1 : SubstEquiv (.nat :: Γ) (substQ σ) (substQ σ') (.nat :: _) :=
      substEquiv_q_aux hσσ' (Typing.nWf hσσ'.1.ctxWf_right) hNatEq
    have hTEq : TermEq (.nat :: Γ) (T.subst (substQ σ)) (T.subst (substQ σ')) (.ty i) :=
      ihT hq1
    have hq2 : SubstEquiv (T.subst (substQ σ) :: .nat :: Γ)
        (substQ (substQ σ)) (substQ (substQ σ')) (T :: .nat :: _) :=
      substEquiv_q_aux hq1 hT hTEq
    have hzEq := ihz hσσ'
    rw [← T.subst_ext_comm σ .ze, Exp.subst_ze] at hzEq
    have hsEq := ihs hq2
    rw [← T.subst_substQ_recStepMotiveSubst σ] at hsEq
    have htEq := iht hσσ'
    rw [Exp.subst_elimN, Exp.subst_elimN, ← T.subst_ext_comm σ t]
    exact TermEq.recCong hTEq hzEq hsEq htEq
  | subsump hT _ hsub _ iht =>
    exact TermEq.tmSubsump (hT.subst hσσ'.1) (iht hσσ') (hsub.subst hσσ'.1)

/-- If `Γ ⊢ σ ≈ σ' : Δ` and `Δ ⊢ S : Ty_i`,
then `Γ, x : S[σ] ⊢ q(σ) ≈ q(σ') : (Δ, x : S)`. -/
theorem substEquiv_q {Γ Δ : Ctx} {σ σ' : Subst} {S : Exp} {i : ℕ}
    (hσσ' : SubstEquiv Γ σ σ' Δ) (hS : Typing Δ S (.ty i)) :
    SubstEquiv (S.subst σ :: Γ) (substQ σ) (substQ σ') (S :: Δ) :=
  substEquiv_q_aux hσσ' hS (hS.substEquiv hσσ')

/-! ## Presupposition -/

/-- Universe lifting via `Subsump` and `Sub-Univ`:
if `Γ ⊢ T : Ty_i` and `i ≤ j`, then `Γ ⊢ T : Ty_j`. -/
theorem Typing.liftUniv {Γ : Ctx} {T : Exp} {i j : ℕ}
    (hT : Typing Γ T (.ty i)) (hij : i ≤ j) :
    Typing Γ T (.ty j) :=
  Typing.subsump (Typing.uWf j hT.ctxWf) hT (Subtyping.subUniv hT.ctxWf hij)

/-- Every variable binding `x : T ∈ Γ` in a well-formed context `⊢ Γ` has a well-formed type
`Γ ⊢ T : Ty_i`. -/
theorem CtxLookup.typing {Γ : Ctx} {x : ℕ} {T : Exp}
    (hΓ : CtxWf Γ) (hx : CtxLookup x T Γ) :
    ∃ i, Typing Γ T (.ty i) := by
  induction hx with
  | here Γ T₀ =>
    cases hΓ with
    | ext hΓ₀ hT₀ =>
      exact ⟨_, hT₀.wk (wkTyping_shift hΓ₀ hT₀)⟩
  | there T₀ hx' ih =>
    cases hΓ with
    | ext hΓ₀ hT₀ =>
      rcases ih hΓ₀ with ⟨i, hS⟩
      exact ⟨i, hS.wk (wkTyping_shift hΓ₀ hT₀)⟩

/-- Mutual presupposition proof for `(CtxWf, Typing, Subtyping, TermEq)`. -/
theorem presup_mutual :
    (∀ {Γ : Ctx} (_ : CtxWf Γ), CtxWf Γ) ∧
    (∀ {Γ : Ctx} {t T : Exp} (_ : Typing Γ t T), CtxWf Γ ∧ ∃ i, Typing Γ T (.ty i)) ∧
    (∀ {Γ : Ctx} {S T : Exp} (_ : Subtyping Γ S T),
      CtxWf Γ ∧ ∃ i, Typing Γ S (.ty i) ∧ Typing Γ T (.ty i)) ∧
    (∀ {Γ : Ctx} {t t' T : Exp} (_ : TermEq Γ t t' T),
      CtxWf Γ ∧ Typing Γ t T ∧ Typing Γ t' T ∧ ∃ i, Typing Γ T (.ty i)) := by
  apply judge_mutual_ind
    (fun {Γ} _ => CtxWf Γ)
    (fun {Γ _ T} _ => CtxWf Γ ∧ ∃ i, Typing Γ T (.ty i))
    (fun {Γ S T} _ => CtxWf Γ ∧ ∃ i, Typing Γ S (.ty i) ∧ Typing Γ T (.ty i))
    (fun {Γ t t' T} _ => CtxWf Γ ∧ Typing Γ t T ∧ Typing Γ t' T ∧ ∃ i, Typing Γ T (.ty i))
  · exact CtxWf.emp
  · intro Γ S i hΓ hS _ _
    exact CtxWf.ext hΓ hS
  · intro Γ i hΓ _
    exact ⟨hΓ, i + 2, Typing.uWf (i + 1) hΓ⟩
  · intro Γ hΓ _
    exact ⟨hΓ, 1, Typing.uWf 0 hΓ⟩
  · intro Γ S T i hS _ _ _
    have hΓ := hS.ctxWf
    exact ⟨hΓ, i + 1, Typing.uWf i hΓ⟩
  · intro Γ x T hΓ hx _
    exact ⟨hΓ, hx.typing hΓ⟩
  · intro Γ hΓ _
    exact ⟨hΓ, 0, Typing.nWf hΓ⟩
  · intro Γ t ht _
    have hΓ := ht.ctxWf
    exact ⟨hΓ, 0, Typing.nWf hΓ⟩
  · intro Γ S t T i hS _ _ iht
    rcases iht with ⟨_, j, hT⟩
    refine ⟨hS.ctxWf, max i j, ?_⟩
    exact Typing.piWf (hS.liftUniv (Nat.le_max_left i j))
      (hT.liftUniv (Nat.le_max_right i j))
  · intro Γ S T r s i hS hT _ hs _ _ _ _
    exact ⟨hS.ctxWf, i, hT.substSingle_of_typing hs⟩
  · intro Γ T z s t i hT _ _ ht _ _ _ _
    exact ⟨ht.ctxWf, i, hT.substSingle_of_typing ht⟩
  · intro Γ t S T i hT _ _ _ _ _
    exact ⟨hT.ctxWf, i, hT⟩
  · intro Γ i j hΓ hij _
    refine ⟨hΓ, j + 1, ?_, Typing.uWf j hΓ⟩
    exact (Typing.uWf i hΓ).liftUniv (Nat.add_le_add_right hij 1)
  · intro Γ S T U _ _ ih1 ih2
    rcases ih1 with ⟨hΓ, i, hS, _⟩
    rcases ih2 with ⟨_, j, _, hU⟩
    refine ⟨hΓ, max i j, hS.liftUniv (Nat.le_max_left i j), hU.liftUniv (Nat.le_max_right i j)⟩
  · intro Γ S T i hT _ _ ihEq
    rcases ihEq with ⟨hΓ, hS, _, _⟩
    exact ⟨hΓ, i, hS, hT⟩
  · intro Γ S S' T T' i hS hS' _ hT hT' _ _ _ _ _ _ _
    exact ⟨hS.ctxWf, i, Typing.piWf hS hT, Typing.piWf hS' hT'⟩
  · intro Γ t t' T _ ih1
    rcases ih1 with ⟨hΓ, ht, ht', hT⟩
    exact ⟨hΓ, ht', ht, hT⟩
  · intro Γ t t' t'' T _ _ ih1 ih2
    rcases ih1 with ⟨hΓ, ht, _, hT⟩
    rcases ih2 with ⟨_, _, ht'', _⟩
    exact ⟨hΓ, ht, ht'', hT⟩
  · intro Γ t t' S T i hT _ hsub _ ihEq _
    rcases ihEq with ⟨hΓ, ht, ht', _⟩
    exact ⟨hΓ, Typing.subsump hT ht hsub, Typing.subsump hT ht' hsub, i, hT⟩
  · intro Γ x T hΓ hx _
    exact ⟨hΓ, Typing.var hΓ hx, Typing.var hΓ hx, hx.typing hΓ⟩
  · intro Γ i hΓ _
    exact ⟨hΓ, Typing.uWf i hΓ, Typing.uWf i hΓ, i + 2, Typing.uWf (i + 1) hΓ⟩
  · intro Γ hΓ _
    exact ⟨hΓ, Typing.nWf hΓ, Typing.nWf hΓ, 1, Typing.uWf 0 hΓ⟩
  · intro Γ S S' T T' i hS _ ihS ihT
    rcases ihS with ⟨hΓ, hS1, hS2, _⟩
    rcases ihT with ⟨_, hT1, hT2, _⟩
    have hconv : SubstTyping (S' :: Γ) substId (S :: Γ) :=
      substTyping_id_conv hS1 hS2 hS
    have hT2' : Typing (S' :: Γ) T' (.ty i) := by
      simpa using hT2.subst hconv
    exact ⟨hΓ, Typing.piWf hS1 hT1, Typing.piWf hS2 hT2', i + 1, Typing.uWf i hΓ⟩
  · intro Γ hΓ _
    exact ⟨hΓ, Typing.zeI hΓ, Typing.zeI hΓ, 0, Typing.nWf hΓ⟩
  · intro Γ t t' _ iht
    rcases iht with ⟨hΓ, ht1, ht2, _⟩
    exact ⟨hΓ, Typing.suI ht1, Typing.suI ht2, 0, Typing.nWf hΓ⟩
  · intro Γ S t₁ t₂ T₀ i hS _ _ iht
    rcases iht with ⟨_, ht1, ht2, j, hT₀⟩
    have hPi : Typing Γ (.pi S T₀) (.ty (max i j)) :=
      Typing.piWf (hS.liftUniv (Nat.le_max_left i j)) (hT₀.liftUniv (Nat.le_max_right i j))
    exact ⟨hS.ctxWf, Typing.lamI hS ht1, Typing.lamI hS ht2, max i j, hPi⟩
  · intro Γ S T₀ r₁ r₂ s₁ s₂ _ hs ihr ihs
    rcases ihr with ⟨hΓ, hr1, hr2, _, hPi⟩
    rcases ihs with ⟨_, hs1, hs2, _⟩
    rcases hPi.pi_inv with ⟨i, hS, hT₀⟩
    have happ1 : Typing Γ (.app r₁ s₁) (T₀.subst (substSingle s₁)) :=
      Typing.lamE hS hT₀ hr1 hs1
    have happ2_raw : Typing Γ (.app r₂ s₂) (T₀.subst (substSingle s₂)) :=
      Typing.lamE hS hT₀ hr2 hs2
    have hTs1 : Typing Γ (T₀.subst (substSingle s₁)) (.ty i) :=
      hT₀.substSingle_of_typing hs1
    have hEqSub : SubstEquiv Γ (substSingle s₂) (substSingle s₁) (S :: Γ) := by
      apply substEquiv_ext (substTyping_id hΓ).equivRefl hS
      · simpa using hs2
      · simpa using hs1
      · simpa using TermEq.tmSym hs
    have hTEq : TermEq Γ (T₀.subst (substSingle s₂)) (T₀.subst (substSingle s₁)) (.ty i) :=
      hT₀.substEquiv hEqSub
    have happ2 : Typing Γ (.app r₂ s₂) (T₀.subst (substSingle s₁)) :=
      Typing.subsump hTs1 happ2_raw (Subtyping.subEq hTs1 hTEq)
    exact ⟨hΓ, happ1, happ2, i, hTs1⟩
  · intro Γ T₁ T₂ z₁ z₂ s₁ s₂ t₁ t₂ i hT _ _ ht ihT ihz ihs iht
    rcases ihT with ⟨hΓNat, hT1, hT2, _⟩
    rcases ihz with ⟨hΓ, hz1, hz2, _⟩
    rcases ihs with ⟨_, hs1, hs2, _⟩
    rcases iht with ⟨_, ht1, ht2, _⟩
    have helim1 : Typing Γ (.elimN T₁ z₁ s₁ t₁) (T₁.subst (substSingle t₁)) :=
      Typing.nE hT1 hz1 hs1 ht1
    have hTzeEq : TermEq Γ (T₁.subst (substSingle .ze)) (T₂.subst (substSingle .ze)) (.ty i) :=
      hT.subst (substTyping_single hΓ (Typing.nWf hΓ) (Typing.zeI hΓ))
    have hT2ze : Typing Γ (T₂.subst (substSingle .ze)) (.ty i) :=
      hT2.substSingle_of_typing (Typing.zeI hΓ)
    have hz2_T2 : Typing Γ z₂ (T₂.subst (substSingle .ze)) :=
      Typing.subsump hT2ze hz2 (Subtyping.subEq hT2ze hTzeEq)
    have hconvT : SubstTyping (T₂ :: .nat :: Γ) substId (T₁ :: .nat :: Γ) :=
      substTyping_id_conv hT1 hT2 hT
    have hs2_ctx : Typing (T₂ :: .nat :: Γ) s₂ (T₁.subst recStepMotiveSubst) := by
      simpa using hs2.subst hconvT
    have hStepSub : SubstTyping (T₂ :: .nat :: Γ) recStepMotiveSubst (.nat :: Γ) := by
      have hΓT2 : CtxWf (T₂ :: .nat :: Γ) := CtxWf.ext hΓNat hT2
      have hwk2 : WkTyping (T₂ :: .nat :: Γ) (wkComp wkShift wkShift) Γ :=
        wkTyping_comp (wkTyping_shift hΓNat hT2) (wkTyping_shift hΓ (Typing.nWf hΓ))
      apply substTyping_ext (substTyping_wk (substTyping_id hΓ) hwk2) (Typing.nWf hΓ)
      exact Typing.suI (Typing.var hΓT2 (CtxLookup.there T₂ (CtxLookup.here Γ .nat)))
    have hStepEq : TermEq (T₂ :: .nat :: Γ)
        (T₁.subst recStepMotiveSubst) (T₂.subst recStepMotiveSubst) (.ty i) :=
      hT.subst hStepSub
    have hT2Step : Typing (T₂ :: .nat :: Γ) (T₂.subst recStepMotiveSubst) (.ty i) :=
      hT2.subst hStepSub
    have hs2_T2 : Typing (T₂ :: .nat :: Γ) s₂ (T₂.subst recStepMotiveSubst) :=
      Typing.subsump hT2Step hs2_ctx (Subtyping.subEq hT2Step hStepEq)
    have helim2_raw : Typing Γ (.elimN T₂ z₂ s₂ t₂) (T₂.subst (substSingle t₂)) :=
      Typing.nE hT2 hz2_T2 hs2_T2 ht2
    have hT1t1 : Typing Γ (T₁.subst (substSingle t₁)) (.ty i) :=
      hT1.substSingle_of_typing ht1
    have hT2t2_eq_T2t1 :
        TermEq Γ (T₂.subst (substSingle t₂)) (T₂.subst (substSingle t₁)) (.ty i) := by
      apply hT2.substEquiv
      apply substEquiv_ext (substTyping_id hΓ).equivRefl (Typing.nWf hΓ)
      · simpa using ht2
      · simpa using ht1
      · simpa using TermEq.tmSym ht
    have hT2t1_eq_T1t1 :
        TermEq Γ (T₂.subst (substSingle t₁)) (T₁.subst (substSingle t₁)) (.ty i) :=
      (TermEq.tmSym hT).subst (substTyping_single hΓ (Typing.nWf hΓ) ht1)
    have helim2 : Typing Γ (.elimN T₂ z₂ s₂ t₂) (T₁.subst (substSingle t₁)) :=
      Typing.subsump hT1t1 helim2_raw
        (Subtyping.subEq hT1t1 (TermEq.tmTrans hT2t2_eq_T2t1 hT2t1_eq_T1t1))
    exact ⟨hΓ, helim1, helim2, i, hT1t1⟩
  · intro Γ S T t s i hS hT ht hs _ _ _ _
    have hΓ := hS.ctxWf
    exact ⟨hΓ, Typing.lamE hS hT (Typing.lamI hS ht) hs,
      ht.substSingle_of_typing hs, i, hT.substSingle_of_typing hs⟩
  · intro Γ T z s i hT hz hs _ _ _
    have hΓ := hz.ctxWf
    exact ⟨hΓ, Typing.nE hT hz hs (Typing.zeI hΓ), hz, i,
      hT.substSingle_of_typing (Typing.zeI hΓ)⟩
  · intro Γ T₀ z₀ s₀ t₀ i hT hz hs ht _ _ _ _
    have hΓ := ht.ctxWf
    have helim_su : Typing Γ (.elimN T₀ z₀ s₀ (.su t₀)) (T₀.subst (substSingle (.su t₀))) :=
      Typing.nE hT hz hs (Typing.suI ht)
    have helim_t : Typing Γ (.elimN T₀ z₀ s₀ t₀) (T₀.subst (substSingle t₀)) :=
      Typing.nE hT hz hs ht
    have hdouble : SubstTyping Γ (substDouble t₀ (.elimN T₀ z₀ s₀ t₀)) (T₀ :: .nat :: Γ) :=
      substTyping_double hT ht helim_t
    have hrhs : Typing Γ (s₀.subst (substDouble t₀ (.elimN T₀ z₀ s₀ t₀)))
        (T₀.subst (substSingle (.su t₀))) := by
      rw [← T₀.subst_recStepMotiveSubst_substDouble t₀ (.elimN T₀ z₀ s₀ t₀)]
      exact hs.subst hdouble
    exact ⟨hΓ, helim_su, hrhs, i, hT.substSingle_of_typing (Typing.suI ht)⟩
  · intro Γ S T₀ t₀ i hS hT ht _ _ _
    have hΓ := hS.ctxWf
    have hΓS : CtxWf (S :: Γ) := CtxWf.ext hΓ hS
    have hwk : WkTyping (S :: Γ) wkShift Γ := wkTyping_shift hΓ hS
    have htwk : Typing (S :: Γ) (t₀.wk wkShift) (.pi (S.wk wkShift) (T₀.wk (wkQ wkShift))) :=
      ht.wk hwk
    have hvar : Typing (S :: Γ) (.var 0) (S.wk wkShift) :=
      Typing.var hΓS (CtxLookup.here Γ S)
    have hTqk : Typing (S.wk wkShift :: S :: Γ) (T₀.wk (wkQ wkShift)) (.ty i) :=
      hT.wk (wkTyping_q hwk hS)
    have happ : Typing (S :: Γ) (.app (t₀.wk wkShift) (.var 0)) T₀ := by
      simpa [Exp.wk_wkQ_shift_substSingle_var_zero] using
        Typing.lamE (hS.wk hwk) hTqk htwk hvar
    exact ⟨hΓ, ht, Typing.lamI hS happ, i, Typing.piWf hS hT⟩

/-- If `Γ ⊢ t : T`, then `⊢ Γ` and `∃ i, Γ ⊢ T : Ty_i`. -/
theorem Typing.presup {Γ : Ctx} {t T : Exp} (h : Typing Γ t T) :
    CtxWf Γ ∧ ∃ i, Typing Γ T (.ty i) :=
  presup_mutual.2.1 h

/-- If `Γ ⊢ t ≈ t' : T`, then `⊢ Γ`, `Γ ⊢ t : T`, `Γ ⊢ t' : T`, and `∃ i, Γ ⊢ T : Ty_i`. -/
theorem TermEq.presup {Γ : Ctx} {t t' T : Exp} (h : TermEq Γ t t' T) :
    CtxWf Γ ∧ Typing Γ t T ∧ Typing Γ t' T ∧ ∃ i, Typing Γ T (.ty i) :=
  presup_mutual.2.2.2 h

/-- If `Γ ⊢ S ≲ T`, then `⊢ Γ` and `∃ i, Γ ⊢ S : Ty_i ∧ Γ ⊢ T : Ty_i`. -/
theorem Subtyping.presup {Γ : Ctx} {S T : Exp} (h : Subtyping Γ S T) :
    CtxWf Γ ∧ ∃ i, Typing Γ S (.ty i) ∧ Typing Γ T (.ty i) :=
  presup_mutual.2.2.1 h

/-! ## Substitution Equivalence (Parts 2 and 3) -/

/-- Symmetry of substitution equivalence:
if `Γ ⊢ σ ≈ σ' : Δ`, then `Γ ⊢ σ' ≈ σ : Δ`. -/
theorem SubstEquiv.symm {Γ Δ : Ctx} {σ σ' : Subst} (h : SubstEquiv Γ σ σ' Δ) :
    SubstEquiv Γ σ' σ Δ := by
  refine ⟨h.2.1, h.1, fun x T hx => ?_⟩
  rcases hx.typing h.1.ctxWf_right with ⟨i, hT⟩
  have hTEq : TermEq Γ (T.subst σ) (T.subst σ') (.ty i) := hT.substEquiv h
  have hTσ' : Typing Γ (T.subst σ') (.ty i) := hT.subst h.2.1
  exact TermEq.tmSym (TermEq.tmSubsump hTσ' (h.2.2 x T hx) (Subtyping.subEq hTσ' hTEq))

/-- If `Δ, x : S ⊢ T : Ty_i`, `Γ ⊢ σ : Δ`, and `Γ ⊢ s ≈ s' : S[σ]`, then
`Γ ⊢ T[σ, s/x] ≈ T[σ, s'/x] : Ty_i`. -/
theorem subst_head_eq {Γ Δ : Ctx} {S T s s' : Exp} {σ : Subst} {i : ℕ}
    (hT : Typing (S :: Δ) T (.ty i)) (hσ : SubstTyping Γ σ Δ)
    (hss' : TermEq Γ s s' (S.subst σ)) :
    TermEq Γ (T.subst (substExt σ s)) (T.subst (substExt σ s')) (.ty i) := by
  rcases hss'.presup with ⟨_, hs, hs', _⟩
  cases hT.ctxWf with
  | ext _ hS =>
    exact hT.substEquiv (substEquiv_ext hσ.equivRefl hS hs hs' hss')

/-- Simultaneous preservation of judgmental equality and subtyping under equivalent
substitutions. -/
theorem substEquiv_mutual :
    (∀ {Δ : Ctx} (_ : CtxWf Δ), True) ∧
    (∀ {Δ : Ctx} {t T : Exp} (_ : Typing Δ t T),
      ∀ {Γ : Ctx} {σ σ' : Subst}, SubstEquiv Γ σ σ' Δ →
        TermEq Γ (t.subst σ) (t.subst σ') (T.subst σ)) ∧
    (∀ {Δ : Ctx} {S T : Exp} (_ : Subtyping Δ S T),
      ∀ {Γ : Ctx} {σ σ' : Subst}, SubstEquiv Γ σ σ' Δ →
        Subtyping Γ (S.subst σ) (T.subst σ')) ∧
    (∀ {Δ : Ctx} {t t' T : Exp} (_ : TermEq Δ t t' T),
      ∀ {Γ : Ctx} {σ σ' : Subst}, SubstEquiv Γ σ σ' Δ →
        TermEq Γ (t.subst σ) (t'.subst σ') (T.subst σ)) := by
  apply judge_mutual_ind
    (fun _ => True)
    (fun {Δ t T} _ => ∀ {Γ : Ctx} {σ σ' : Subst}, SubstEquiv Γ σ σ' Δ →
      TermEq Γ (t.subst σ) (t.subst σ') (T.subst σ))
    (fun {Δ S T} _ => ∀ {Γ : Ctx} {σ σ' : Subst}, SubstEquiv Γ σ σ' Δ →
      Subtyping Γ (S.subst σ) (T.subst σ'))
    (fun {Δ t t' T} _ => ∀ {Γ : Ctx} {σ σ' : Subst}, SubstEquiv Γ σ σ' Δ →
      TermEq Γ (t.subst σ) (t'.subst σ') (T.subst σ))
  · trivial
  · intro _ _ _ _ _ _ _; trivial
  · intro Δ i hΔ _ Γ σ σ' hσσ'
    exact (Typing.uWf i hΔ).substEquiv hσσ'
  · intro Δ hΔ _ Γ σ σ' hσσ'
    exact (Typing.nWf hΔ).substEquiv hσσ'
  · intro Δ S T i hS hT _ _ Γ σ σ' hσσ'
    exact (Typing.piWf hS hT).substEquiv hσσ'
  · intro Δ x T hΔ hx _ Γ σ σ' hσσ'
    exact (Typing.var hΔ hx).substEquiv hσσ'
  · intro Δ hΔ _ Γ σ σ' hσσ'
    exact (Typing.zeI hΔ).substEquiv hσσ'
  · intro Δ t ht _ Γ σ σ' hσσ'
    exact (Typing.suI ht).substEquiv hσσ'
  · intro Δ S t T i hS ht _ _ Γ σ σ' hσσ'
    exact (Typing.lamI hS ht).substEquiv hσσ'
  · intro Δ S T r s i hS hT hr hs _ _ _ _ Γ σ σ' hσσ'
    exact (Typing.lamE hS hT hr hs).substEquiv hσσ'
  · intro Δ T z s t i hT hz hs ht _ _ _ _ Γ σ σ' hσσ'
    exact (Typing.nE hT hz hs ht).substEquiv hσσ'
  · intro Δ t S T i hT ht hsub _ _ _ Γ σ σ' hσσ'
    exact (Typing.subsump hT ht hsub).substEquiv hσσ'
  · intro Δ i j _ hij _ Γ σ σ' hσσ'
    exact Subtyping.subUniv hσσ'.1.ctxWf_left hij
  · intro Δ S T U h1 _ _ ih2 Γ σ σ' hσσ'
    exact Subtyping.subTrans (h1.subst hσσ'.1) (ih2 hσσ')
  · intro Δ S T i hT _ _ ihEq Γ σ σ' hσσ'
    exact Subtyping.subEq (hT.subst hσσ'.2.1) (ihEq hσσ')
  · intro Δ S S' T T' i hS hS' _ hT hT' _ _ _ ihEqS _ _ ihsubT Γ σ σ' hσσ'
    have hqS := substEquiv_q hσσ' hS
    exact Subtyping.subPi
      (hS.subst hσσ'.1)
      (hS'.subst hσσ'.2.1)
      (ihEqS hσσ')
      (hT.subst hqS.1)
      (hT'.subst (substTyping_q hσσ'.2.1 hS'))
      (ihsubT hqS)
  · intro Δ t t' T h1 ih1 Γ σ σ' hσσ'
    rcases h1.presup with ⟨_, _, _, i, hT⟩
    have hsym := ih1 hσσ'.symm
    have hTEq : TermEq Γ (T.subst σ') (T.subst σ) (.ty i) := hT.substEquiv hσσ'.symm
    have hTσ : Typing Γ (T.subst σ) (.ty i) := hT.subst hσσ'.1
    exact TermEq.tmSym (TermEq.tmSubsump hTσ hsym (Subtyping.subEq hTσ hTEq))
  · intro Δ t t' t'' T h1 _ _ ih2 Γ σ σ' hσσ'
    exact TermEq.tmTrans (h1.subst hσσ'.1) (ih2 hσσ')
  · intro Δ t t' S T i hT _ hsub _ ihEq _ Γ σ σ' hσσ'
    exact TermEq.tmSubsump (hT.subst hσσ'.1) (ihEq hσσ') (hsub.subst hσσ'.1)
  · intro Δ x T _ hx _ Γ σ σ' hσσ'
    exact hσσ'.2.2 x T hx
  · intro Δ i _ _ Γ σ σ' hσσ'
    exact TermEq.uCong i hσσ'.1.ctxWf_left
  · intro Δ _ _ Γ σ σ' hσσ'
    exact TermEq.nCong hσσ'.1.ctxWf_left
  · intro Δ S S' T T' i hS _ ihS ihT Γ σ σ' hσσ'
    rcases hS.presup with ⟨_, hS1, _, _⟩
    have hq := substEquiv_q hσσ' hS1
    exact TermEq.piCong (ihS hσσ') (ihT hq)
  · intro Δ _ _ Γ σ σ' hσσ'
    exact TermEq.zeCong hσσ'.1.ctxWf_left
  · intro Δ t t' _ iht Γ σ σ' hσσ'
    exact TermEq.suCong (iht hσσ')
  · intro Δ S t t' T i hS _ _ iht Γ σ σ' hσσ'
    have hq := substEquiv_q hσσ' hS
    exact TermEq.lamCong (hS.subst hσσ'.1) (iht hq)
  · intro Δ S T r₁ r₂ s₁ s₂ _ _ ihr ihs Γ σ σ' hσσ'
    rw [Exp.subst_app, Exp.subst_app, ← T.subst_ext_comm σ s₁]
    exact TermEq.appCong (ihr hσσ') (ihs hσσ')
  · intro Δ T₁ T₂ z₁ z₂ s₁ s₂ t₁ t₂ i hT _ _ _ ihT ihz ihs iht Γ σ σ' hσσ'
    rcases hT.presup with ⟨_, hT1, _, _⟩
    have hq1 : SubstEquiv (.nat :: Γ) (substQ σ) (substQ σ') (.nat :: Δ) :=
      substEquiv_q hσσ' (Typing.nWf hσσ'.1.ctxWf_right)
    have hq2 : SubstEquiv (T₁.subst (substQ σ) :: .nat :: Γ)
        (substQ (substQ σ)) (substQ (substQ σ')) (T₁ :: .nat :: Δ) :=
      substEquiv_q hq1 hT1
    have hT' := ihT hq1
    have hz' := ihz hσσ'
    rw [← T₁.subst_ext_comm σ .ze, Exp.subst_ze] at hz'
    have hs' := ihs hq2
    rw [← T₁.subst_substQ_recStepMotiveSubst σ] at hs'
    have ht' := iht hσσ'
    rw [Exp.subst_elimN, Exp.subst_elimN, ← T₁.subst_ext_comm σ t₁]
    exact TermEq.recCong hT' hz' hs' ht'
  · intro Δ S T t s i hS hT ht hs _ _ _ _ Γ σ σ' hσσ'
    have hβ := (TermEq.piBeta hS hT ht hs).subst hσσ'.1
    have hrhs := (ht.substSingle_of_typing hs).substEquiv hσσ'
    exact TermEq.tmTrans hβ hrhs
  · intro Δ T z s i hT hz hs _ _ _ Γ σ σ' hσσ'
    have hβ := (TermEq.nBetaZe hT hz hs).subst hσσ'.1
    have hrhs := hz.substEquiv hσσ'
    exact TermEq.tmTrans hβ hrhs
  · intro Δ T z s t i hT hz hs ht _ _ _ _ Γ σ σ' hσσ'
    have hβ := (TermEq.nBetaSu hT hz hs ht).subst hσσ'.1
    rcases (TermEq.nBetaSu hT hz hs ht).presup with ⟨_, _, hcontractum, _⟩
    have hrhs := hcontractum.substEquiv hσσ'
    exact TermEq.tmTrans hβ hrhs
  · intro Δ S T t i hS hT ht _ _ _ Γ σ σ' hσσ'
    have hη := (TermEq.piEta hS hT ht).subst hσσ'.1
    rcases (TermEq.piEta hS hT ht).presup with ⟨_, _, hexp, _⟩
    exact TermEq.tmTrans hη (hexp.substEquiv hσσ')

/-- If `Δ ⊢ t ≈ t' : T` and `Γ ⊢ σ ≈ σ' : Δ`, then `Γ ⊢ t[σ] ≈ t'[σ'] : T[σ]`. -/
theorem TermEq.substEquiv {Γ Δ : Ctx} {t t' T : Exp} {σ σ' : Subst}
    (h : TermEq Δ t t' T) (hσσ' : SubstEquiv Γ σ σ' Δ) :
    TermEq Γ (t.subst σ) (t'.subst σ') (T.subst σ) :=
  substEquiv_mutual.2.2.2 h hσσ'

/-- If `Δ ⊢ S ≲ T` and `Γ ⊢ σ ≈ σ' : Δ`, then `Γ ⊢ S[σ] ≲ T[σ']`. -/
theorem Subtyping.substEquiv {Γ Δ : Ctx} {S T : Exp} {σ σ' : Subst}
    (h : Subtyping Δ S T) (hσσ' : SubstEquiv Γ σ σ' Δ) :
    Subtyping Γ (S.subst σ) (T.subst σ') :=
  substEquiv_mutual.2.2.1 h hσσ'

end Papers.arxiv_2610_21131
