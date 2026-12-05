module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jason Z. S. Hu, "Normalization by Evaluation with Substitutions as Operations",
arXiv:2610.21131 (v1), https://arxiv.org/abs/2610.21131v1. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2610_21131.CompletenessJudgments

/-!
# Semantic Substitution Properties, Symmetry, and Transitivity (`sec_comp.tex:1795–2650`)

This module formalizes Sections 6.10–6.12 of Jason Z. S. Hu,
*"Normalization by Evaluation with Substitutions as Operations"* (`arXiv:2610.21131v1`),
under standard Lean axioms.

## Main declarations

* `semSubstEq_of_semWk`, `semSubstEq_id`, `semSubstEq_shift`, `SemTermEq.inst_id`,
  `SemSubstEq.wk`, `SemSubstEq.comp_shift`, `SemSubstEq.symm`, `SemSubstEq.trans`, `semWk_q`,
  `semSubstEq_ext`, `semSubstEq_ext_pre`, `semSubstEq_ext_pre2`, `semSubstEq_q`: structural
  properties of semantic weakenings and substitutions.
* `SemTermEq.symm`, `SemTermEq.trans`, `semCtxWf_emp`, `semCtxWf_ext`: semantic symmetry,
  transitivity, and context well-formedness.

## Source correspondence

* Semantic substitution properties (`sec_comp.tex:1795–2555`): `\label{lem:sem-wk}`
  (`semSubstEq_of_semWk`), `\label{lem:sem-id}` (`semSubstEq_id`), `\label{lem:sem-shift}`
  (`semSubstEq_shift`), `\label{lem:sem-ty-id}` (`SemTermEq.inst_id`), `\label{lem:sem-wk-subst}`
  (`SemSubstEq.wk`), `\label{lem:sem-wk-subst-pre}` (`SemSubstEq.comp_shift`), `\label{lem:sem-sym}`
  (`SemSubstEq.symm`), `\label{lem:sem-trans}` (`SemSubstEq.trans`), `\label{lem:sem-wk-q}`
  (`semWk_q`), `\label{lem:sem-ext}` (`semSubstEq_ext`), `\label{lem:sem-ext-pre}`
  (`semSubstEq_ext_pre`), `\label{lem:sem-ext-pre2}` (`semSubstEq_ext_pre2`), `\label{lem:sem-q}`
  (`semSubstEq_q`).
* Symmetry, transitivity, and context rules (`sec_comp.tex:2091–2650`): `\label{lem:fund-sym}`
  (`SemTermEq.symm`), `\label{lem:fund-trans}` (`SemTermEq.trans`), `\label{lem:fund-ctx-emp}`
  (`semCtxWf_emp`), `\label{lem:fund-ctx-ext}` (`semCtxWf_ext`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_21131

/-! ## Section 6.10: Properties of Semantic Substitutions (`sec_comp.tex:1795–2555`) -/

/-- Precomposing a substitution `σ` with `⇑` drops the head of the evaluated environment. -/
theorem evalSubst_shift_comp {σ : Subst} {ρ ρ' : Env} (h : EvalSubst σ ρ ρ') :
    EvalSubst (substComp (wkToSubst wkShift) σ) ρ (envDrop ρ') :=
  evalSubst_iff.mpr (fun x => h.eval (x + 1))

/-- Evaluating `q(σ)` in `ρ` when `⟦σ[⇑]⟧ρ ↘ ρ'` yields `envExt ρ' (ρ 0)`. -/
theorem evalSubst_substQ {σ : Subst} {ρ ρ' : Env}
    (h : EvalSubst (substWk σ wkShift) ρ ρ') :
    EvalSubst (substQ σ) ρ (envExt ρ' (ρ 0)) :=
  evalSubst_iff.mpr (fun
    | 0 => Eval.var 0 ρ
    | x + 1 => h.eval x)

/-- Evaluating `q(σ)[ψ]` in `ρ` when `⟦σ[⇑ ∘ ψ]⟧ρ ↘ ρ'` yields `envExt ρ' (ρ (ψ 0))`. -/
theorem evalSubst_substWk_substQ {σ : Subst} {ψ : Wk} {ρ ρ' : Env}
    (h : EvalSubst (substWk σ (wkComp wkShift ψ)) ρ ρ') :
    EvalSubst (substWk (substQ σ) ψ) ρ (envExt ρ' (ρ (ψ 0))) :=
  evalSubst_iff.mpr (fun
    | 0 => Eval.var (ψ 0) ρ
    | x + 1 => by
      simpa [substWk_apply, substQ_succ, Exp.wk_wk] using h.eval x)

/-- Evaluating `(σ, t/x)[ψ]` in `ρ` when `⟦σ[ψ]⟧ρ ↘ ρ'` and `⟦t[ψ]⟧ρ ↘ a` yields
`envExt ρ' a`. -/
theorem evalSubst_substWk_ext {σ : Subst} {t : Exp} {ψ : Wk} {ρ ρ' : Env} {a : D}
    (hσ : EvalSubst (substWk σ ψ) ρ ρ') (ht : Eval (t.wk ψ) ρ a) :
    EvalSubst (substWk (substExt σ t) ψ) ρ (envExt ρ' a) :=
  evalSubst_iff.mpr (fun
    | 0 => ht
    | x + 1 => hσ.eval x)

/-- Dropping the head of `evalWk (wkQ ψ) ρ` equals `evalWk ψ (envDrop ρ)`. -/
@[simp]
theorem evalWk_wkQ_drop (ψ : Wk) (ρ : Env) :
    envDrop (evalWk (wkQ ψ) ρ) = evalWk ψ (envDrop ρ) := rfl

/-- Evaluating `evalWk (wkQ ψ) ρ` at `0` preserves `ρ 0`. -/
@[simp]
theorem evalWk_wkQ_zero (ψ : Wk) (ρ : Env) :
    evalWk (wkQ ψ) ρ 0 = ρ 0 := rfl

/-- If `Δ ⊨_w ψ : Γ`, then `Δ ⊨ ι(ψ) ≈ ι(ψ) : Γ`. -/
theorem semSubstEq_of_semWk {Δ Γ : Ctx} {ψ : Wk} (hψ : SemWk Δ ψ Γ) :
    SemSubstEq Δ (wkToSubst ψ) (wkToSubst ψ) Γ := by
  rcases semWk_iff.mp hψ with ⟨R_Δ, R_Γ, hΔ, hΓ, hψ_map⟩
  refine semSubstEq_iff.mpr ⟨R_Δ, R_Γ, hΔ, hΓ, fun {Γ' R' φ ρ ρ'} hΓ' hφ hρρ' => ?_⟩
  rcases semWk_iff.mp hφ with ⟨R'1, R_Δ1, hΓ'1, hΔ1, hφ_map⟩
  have hEq' : RelEquiv R' R'1 := CtxPer.functional hΓ' hΓ'1
  have hEqΔ : RelEquiv R_Δ1 R_Δ := CtxPer.functional hΔ1 hΔ
  have h_mid : R_Γ (evalWk ψ (evalWk φ ρ)) (evalWk ψ (evalWk φ ρ')) :=
    hψ_map ((hEqΔ.iff _ _).mp (hφ_map ((hEq'.iff _ _).mp hρρ')))
  have hPerΓ : IsPer R_Γ := hΓ.isPer
  have h_ev1 : EvalSubst (substWk (wkToSubst ψ) φ) ρ (evalWk ψ (evalWk φ ρ)) := by
    rw [substWk_eq_substComp, ← wkToSubst_comp, ← evalWk_comp]
    exact evalSubst_wkToSubst (wkComp ψ φ) ρ
  have h_ev4 : EvalSubst (substWk (wkToSubst ψ) φ) ρ' (evalWk ψ (evalWk φ ρ')) := by
    rw [substWk_eq_substComp, ← wkToSubst_comp, ← evalWk_comp]
    exact evalSubst_wkToSubst (wkComp ψ φ) ρ'
  exact ⟨evalWk ψ (evalWk φ ρ), evalWk ψ (evalWk φ ρ),
    evalWk ψ (evalWk φ ρ'), evalWk ψ (evalWk φ ρ'),
    h_ev1, evalSubst_wkToSubst ψ (evalWk φ ρ),
    evalSubst_wkToSubst ψ (evalWk φ ρ'), h_ev4,
    relFour_iff.mpr ⟨hPerΓ.self_left h_mid, h_mid, hPerΓ.self_right h_mid⟩⟩

/-- If `Γ ≈ Γ ↘ R`, then `Γ ⊨ id ≈ id : Γ`. -/
theorem semSubstEq_id {Γ : Ctx} {R : Env → Env → Prop} (hΓ : CtxPer Γ Γ R) :
    SemSubstEq Γ substId substId Γ := by
  rw [← wkToSubst_id]
  exact semSubstEq_of_semWk (semWk_id hΓ)

/-- If `(Γ, x : S) ≈ (Γ, x : S) ↘ R`, then
`Γ, x : S ⊨ ⇑ ≈ ⇑ : Γ`. -/
theorem semSubstEq_shift {Γ : Ctx} {S : Exp} {R : Env → Env → Prop}
    (hExt : CtxPer (S :: Γ) (S :: Γ) R) :
    SemSubstEq (S :: Γ) (wkToSubst wkShift) (wkToSubst wkShift) Γ :=
  semSubstEq_of_semWk (semWk_shift hExt)

/-- Identity-weakening instantiation of `Γ ⊨ σ ≈ σ' : Δ`: for any `ρ ≈ ρ' ∈ R_Γ`,
`⟦σ⟧ρ` and `⟦σ'⟧ρ'` evaluate to `R_Δ`-related environments. -/
theorem SemSubstEq.inst_id {Γ Δ : Ctx} {σ σ' : Subst}
    {R_Γ R_Δ : Env → Env → Prop} {ρ ρ' : Env}
    (hσσ' : SemSubstEq Γ σ σ' Δ)
    (hΓ : CtxPer Γ Γ R_Γ) (hΔ : CtxPer Δ Δ R_Δ) (hρρ' : R_Γ ρ ρ') :
    ∃ ρ_σ ρ_σ' : Env, EvalSubst σ ρ ρ_σ ∧ EvalSubst σ' ρ' ρ_σ' ∧ R_Δ ρ_σ ρ_σ' := by
  rcases semSubstEq_iff.mp hσσ' with ⟨R_Γ0, R_Δ0, hΓ0, hΔ0, hBody⟩
  rcases hBody hΓ (semWk_id hΓ) hρρ' with ⟨_, ρ₂, ρ₃, _, _, h2, h3, _, hRel⟩
  have hEqΔ : RelEquiv R_Δ0 R_Δ := CtxPer.functional hΔ0 hΔ
  exact ⟨ρ₂, ρ₃, h2, h3, (hEqΔ.iff _ _).mp hRel.r23⟩

/-- Identity instantiation of `SemTermEqAt i Γ t t' T`. -/
theorem SemTermEqAt.inst_id {i : ℕ} {Γ : Ctx} {t t' T : Exp}
    {R_Γ : Env → Env → Prop} {ρ ρ' : Env}
    (h : SemTermEqAt i Γ t t' T) (hΓ : CtxPer Γ Γ R_Γ) (hρρ' : R_Γ ρ ρ') :
    ∃ A A' a a' : D, ∃ R_T : D → D → Prop,
      Eval T ρ A ∧ Eval T ρ' A' ∧ UnivPer i A A' R_T ∧
      Eval t ρ a ∧ Eval t' ρ' a' ∧ R_T a a' := by
  rcases semTermEqAt_iff.mp h with ⟨_, _, hBody⟩
  rcases hBody hΓ (semSubstEq_id hΓ) hρρ' with
    ⟨ρ_σ, ρ_σ', _, A₂, A₃, _, _, a₂, a₃, _, R_T,
      hσ, hσ', _, hA₂, hA₃, _, hRelA, _, ha₂, ha₃, _, hRela⟩
  cases hσ.det (evalSubst_id ρ)
  cases hσ'.det (evalSubst_id ρ')
  exact ⟨A₂, A₃, a₂, a₃, R_T, hA₂, hA₃, hRelA.r23, ha₂, ha₃, hRela.r23⟩

/-- If `Γ ⊨ t ≈ t' : T` and `ρ ≈ ρ' ∈ R_Γ`, then
`⟦T⟧ρ ≈ ⟦T⟧ρ' ∈ 𝒰_i ↘ R_T` and `⟦t⟧ρ ≈ ⟦t'⟧ρ' ∈ R_T`. -/
theorem SemTermEq.inst_id {Γ : Ctx} {t t' T : Exp}
    {R_Γ : Env → Env → Prop} {ρ ρ' : Env}
    (h : SemTermEq Γ t t' T) (hΓ : CtxPer Γ Γ R_Γ) (hρρ' : R_Γ ρ ρ') :
    ∃ i : ℕ, ∃ A A' a a' : D, ∃ R_T : D → D → Prop,
      Eval T ρ A ∧ Eval T ρ' A' ∧ UnivPer i A A' R_T ∧
      Eval t ρ a ∧ Eval t' ρ' a' ∧ R_T a a' := by
  rcases semTermEq_iff.mp h with ⟨i, hi⟩
  rcases hi.inst_id hΓ hρρ' with ⟨A, A', a, a', R_T, hA, hA', hU, ha, ha', haa'⟩
  exact ⟨i, A, A', a, a', R_T, hA, hA', hU, ha, ha', haa'⟩

/-- Identity instantiation of a semantic type equality `Γ ⊨ S ≈ S' : Ty_i`. -/
theorem SemTermEq.ty_inst_id {Γ : Ctx} {S S' : Exp} {i : ℕ}
    {R_Γ : Env → Env → Prop} {ρ ρ' : Env}
    (hS : SemTermEq Γ S S' (.ty i)) (hΓ : CtxPer Γ Γ R_Γ) (hρρ' : R_Γ ρ ρ') :
    ∃ A A' : D, ∃ R_S : D → D → Prop,
      Eval S ρ A ∧ Eval S' ρ' A' ∧ UnivPer i A A' R_S := by
  rcases hS.ty_unpack hΓ (semSubstEq_id hΓ) hρρ' with
    ⟨ρ_σ, ρ_σ', _, A₂, A₃, _, R_S, hσ, hσ', _, hA₂, hA₃, _, hRelA⟩
  cases hσ.det (evalSubst_id ρ)
  cases hσ'.det (evalSubst_id ρ')
  exact ⟨A₂, A₃, R_S, hA₂, hA₃, hRelA.r23⟩

/-- Precomposition of a semantic substitution with a
semantic weakening: if `Δ ⊨ σ ≈ σ' : Δ'` and `Γ ⊨_w ψ : Δ`, then
`Γ ⊨ σ[ψ] ≈ σ'[ψ] : Δ'`. -/
theorem SemSubstEq.wk {Γ Δ Δ' : Ctx} {σ σ' : Subst} {ψ : Wk}
    (hσσ' : SemSubstEq Δ σ σ' Δ') (hψ : SemWk Γ ψ Δ) :
    SemSubstEq Γ (substWk σ ψ) (substWk σ' ψ) Δ' := by
  rcases semSubstEq_iff.mp hσσ' with ⟨R_Δ, R_Δ', hΔ, hΔ', hBody⟩
  rcases semWk_iff.mp hψ with ⟨R_Γ, R_Δ1, hΓ, hΔ1, hψ_map⟩
  have hPerO : IsPer R_Δ' := hΔ'.isPer
  refine semSubstEq_iff.mpr ⟨R_Γ, R_Δ', hΓ, hΔ', fun {Γ' R' φ ρ ρ'} hΓ' hφ hρρ' => ?_⟩
  have hψ' : SemWk Γ ψ Δ := semWk_iff.mpr ⟨R_Γ, R_Δ1, hΓ, hΔ1, hψ_map⟩
  have h_comp : SemWk Γ' (wkComp ψ φ) Δ := semWk_comp hφ hψ'
  rcases hBody hΓ' h_comp hρρ' with
    ⟨ρ₁, ρ₂, ρ₃, ρ₄, h1, h2, h3, h4, hRel1⟩
  rcases semWk_iff.mp hφ with ⟨R'1, R_Γ1, hΓ'1, hΓ1, hφ_map⟩
  have hEq' : RelEquiv R' R'1 := CtxPer.functional hΓ' hΓ'1
  have hEqΓ : RelEquiv R_Γ1 R_Γ := CtxPer.functional hΓ1 hΓ
  have h_φρ : R_Γ (evalWk φ ρ) (evalWk φ ρ') :=
    (hEqΓ.iff _ _).mp (hφ_map ((hEq'.iff _ _).mp hρρ'))
  rcases hBody hΓ hψ' h_φρ with
    ⟨τ₁, τ₂, τ₃, τ₄, g1, g2, g3, g4, hRel2⟩
  rw [evalWk_comp] at h2 h3
  cases h2.det g2
  cases h3.det g3
  have h1' : EvalSubst (substWk (substWk σ ψ) φ) ρ ρ₁ := by
    simpa [substWk_eq_substComp, substComp_assoc, ← wkToSubst_comp] using h1
  have h4' : EvalSubst (substWk (substWk σ' ψ) φ) ρ' ρ₄ := by
    simpa [substWk_eq_substComp, substComp_assoc, ← wkToSubst_comp] using h4
  refine ⟨ρ₁, τ₁, τ₄, ρ₄, h1', g1, g4, h4', ?_⟩
  exact relFour_iff.mpr
    ⟨hPerO.trans hRel1.r12 (hRel2.r21 hPerO),
     hRel2.r14 hPerO,
     hPerO.trans (hRel2.r43 hPerO) hRel1.r34⟩

/-- Precomposition of semantic substitutions by `⇑`:
if `Γ ⊨ σ ≈ σ' : (Δ, x : T)`, then `Γ ⊨ ⇑ ∘ σ ≈ ⇑ ∘ σ' : Δ`. -/
theorem SemSubstEq.comp_shift {Γ Δ : Ctx} {T : Exp} {σ σ' : Subst}
    (hσσ' : SemSubstEq Γ σ σ' (T :: Δ)) :
    SemSubstEq Γ (substComp (wkToSubst wkShift) σ) (substComp (wkToSubst wkShift) σ') Δ := by
  rcases semSubstEq_iff.mp hσσ' with ⟨R_Γ, R_Ext, hΓ, hExt, hBody⟩
  rcases hExt.ext_tail with ⟨R_Δ, hΔ⟩
  refine semSubstEq_iff.mpr ⟨R_Γ, R_Δ, hΓ, hΔ, fun {Γ' R' φ ρ ρ'} hΓ' hφ hρρ' => ?_⟩
  rcases hBody hΓ' hφ hρρ' with ⟨ρ₁, ρ₂, ρ₃, ρ₄, h1, h2, h3, h4, hRel⟩
  have h1' : EvalSubst (substWk (substComp (wkToSubst wkShift) σ) φ) ρ (envDrop ρ₁) := by
    rw [substWk_eq_substComp, substComp_assoc, ← substWk_eq_substComp]
    exact evalSubst_shift_comp h1
  have h4' : EvalSubst (substWk (substComp (wkToSubst wkShift) σ') φ) ρ' (envDrop ρ₄) := by
    rw [substWk_eq_substComp, substComp_assoc, ← substWk_eq_substComp]
    exact evalSubst_shift_comp h4
  exact ⟨envDrop ρ₁, envDrop ρ₂, envDrop ρ₃, envDrop ρ₄,
    h1', evalSubst_shift_comp h2, evalSubst_shift_comp h3, h4',
    relFour_iff.mpr
      ⟨hExt.ext_mem_drop hΔ hRel.r12,
       hExt.ext_mem_drop hΔ hRel.r23,
       hExt.ext_mem_drop hΔ hRel.r34⟩⟩

/-- Symmetry of semantic substitutions:
if `Γ ⊨ σ ≈ σ' : Δ`, then `Γ ⊨ σ' ≈ σ : Δ`. -/
@[symm]
theorem SemSubstEq.symm {Γ Δ : Ctx} {σ σ' : Subst}
    (h : SemSubstEq Γ σ σ' Δ) : SemSubstEq Γ σ' σ Δ := by
  rcases semSubstEq_iff.mp h with ⟨R_Γ, R_Δ, hΓ, hΔ, hBody⟩
  refine semSubstEq_iff.mpr ⟨R_Γ, R_Δ, hΓ, hΔ, fun {Γ' R' ψ ρ ρ'} hΓ' hψ hρρ' => ?_⟩
  rcases hBody hΓ' hψ (hΓ'.rel_symm hρρ') with
    ⟨ρ₁, ρ₂, ρ₃, ρ₄, h1, h2, h3, h4, hRel⟩
  exact ⟨ρ₄, ρ₃, ρ₂, ρ₁, h4, h3, h2, h1, hRel.reverse hΔ.isPer⟩

/-- Transitivity of semantic substitutions:
if `Γ ⊨ σ ≈ σ' : Δ` and `Γ ⊨ σ' ≈ σ'' : Δ`, then `Γ ⊨ σ ≈ σ'' : Δ`. -/
@[trans]
theorem SemSubstEq.trans {Γ Δ : Ctx} {σ σ' σ'' : Subst}
    (h1 : SemSubstEq Γ σ σ' Δ) (h2 : SemSubstEq Γ σ' σ'' Δ) :
    SemSubstEq Γ σ σ'' Δ := by
  rcases semSubstEq_iff.mp h1 with ⟨R_Γ, R_Δ1, hΓ, hΔ1, hBody1⟩
  rcases semSubstEq_iff.mp h2 with ⟨_, R_Δ2, _, hΔ2, hBody2⟩
  have hEqΔ : RelEquiv R_Δ2 R_Δ1 := CtxPer.functional hΔ2 hΔ1
  have hPerΔ : IsPer R_Δ1 := hΔ1.isPer
  refine semSubstEq_iff.mpr ⟨R_Γ, R_Δ1, hΓ, hΔ1, fun {Γ' R' ψ ρ ρ'} hΓ' hψ hρρ' => ?_⟩
  rcases hBody1 hΓ' hψ hρρ' with ⟨ρ₁, ρ₂, ρ₃, ρ₄, e1, e2, e3, _, hRel1⟩
  rcases hBody2 hΓ' hψ (hΓ'.isPer.self_right hρρ') with
    ⟨_, τ₂, τ₃, τ₄, _, f2, f3, f4, hRel2_raw⟩
  have hRel2 : RelFour R_Δ1 _ τ₂ τ₃ τ₄ := hRel2_raw.of_relEquiv hEqΔ
  cases e3.det f2
  exact ⟨ρ₁, ρ₂, τ₃, τ₄, e1, e2, f3, f4,
    relFour_iff.mpr ⟨hRel1.r12, hPerΔ.trans hRel1.r23 hRel2.r23, hRel2.r34⟩⟩

/-- Left self-equality `Γ ⊨ σ ≈ σ : Δ` from `Γ ⊨ σ ≈ σ' : Δ`. -/
theorem SemSubstEq.self_left {Γ Δ : Ctx} {σ σ' : Subst}
    (h : SemSubstEq Γ σ σ' Δ) : SemSubstEq Γ σ σ Δ :=
  h.trans h.symm

/-- Right self-equality `Γ ⊨ σ' ≈ σ' : Δ` from `Γ ⊨ σ ≈ σ' : Δ`. -/
theorem SemSubstEq.self_right {Γ Δ : Ctx} {σ σ' : Subst}
    (h : SemSubstEq Γ σ σ' Δ) : SemSubstEq Γ σ' σ' Δ :=
  h.symm.trans h

/-! ## Section 6.11: Semantic Symmetry and Transitivity (`sec_comp.tex:2556–2619`) -/

/-- Level-indexed semantic symmetry. -/
theorem SemTermEqAt.symm {i : ℕ} {Γ : Ctx} {t t' T : Exp}
    (h : SemTermEqAt i Γ t t' T) : SemTermEqAt i Γ t' t T := by
  rcases semTermEqAt_iff.mp h with ⟨R_Γ, hΓ, hBody⟩
  refine semTermEqAt_iff.mpr ⟨R_Γ, hΓ, fun {Γ' R' σ σ' ρ ρ'} hΓ' hσσ' hρρ' => ?_⟩
  rcases hBody hΓ' hσσ' hρρ' with
    ⟨ρ_σ, ρ_σ', A₁, A₂, A₃, A₄, _, _, _, _, R_T,
      hσ, hσ', hA₁, hA₂, hA₃, hA₄, hRelA, _, _, _, _, _⟩
  rcases hBody hΓ' hσσ'.symm (hΓ'.rel_symm hρρ') with
    ⟨ρ_σ'2, ρ_σ2, B₁, _, _, _, b₁, b₂, b₃, b₄, R_T2,
      hσ'2, hσ2, hB₁, _, _, _, hRelB, hb₁, hb₂, hb₃, hb₄, hRelb⟩
  cases hσ'.det hσ'2
  cases hσ.det hσ2
  cases hA₄.det hB₁
  have hPerU : IsPer (fun X Y => UnivPer i X Y R_T) := isPer_univPer
  have hEqT : RelEquiv R_T2 R_T := UnivPer.functional hRelB.r12 (hRelA.r43 hPerU)
  have hRelb' : RelFour R_T b₁ b₂ b₃ b₄ := hRelb.of_relEquiv hEqT
  exact ⟨ρ_σ, ρ_σ', A₁, A₂, A₃, A₄, b₄, b₃, b₂, b₁, R_T,
    hσ, hσ', hA₁, hA₂, hA₃, hA₄, hRelA,
    hb₄, hb₃, hb₂, hb₁, hRelb'.reverse hRelA.r12.isPer⟩

/-- If `Γ ⊨ t ≈ t' : T`, then `Γ ⊨ t' ≈ t : T`. -/
@[symm]
theorem SemTermEq.symm {Γ : Ctx} {t t' T : Exp}
    (h : SemTermEq Γ t t' T) : SemTermEq Γ t' t T :=
  let ⟨i, hi⟩ := semTermEq_iff.mp h
  semTermEq_iff.mpr ⟨i, hi.symm⟩

/-- Level-indexed semantic transitivity. -/
theorem SemTermEqAt.trans {i : ℕ} {Γ : Ctx} {t t' t'' T : Exp}
    (h1 : SemTermEqAt i Γ t t' T) (h2 : SemTermEqAt i Γ t' t'' T) :
    SemTermEqAt i Γ t t'' T := by
  rcases semTermEqAt_iff.mp h1 with ⟨R_Γ, hΓ, hBody1⟩
  rcases semTermEqAt_iff.mp h2 with ⟨_, _, hBody2⟩
  refine semTermEqAt_iff.mpr ⟨R_Γ, hΓ, fun {Γ' R' σ σ' ρ ρ'} hΓ' hσσ' hρρ' => ?_⟩
  rcases hBody1 hΓ' hσσ' hρρ' with
    ⟨ρ_σ, ρ_σ', A₁, A₂, A₃, A₄, a₁, a₂, a₃, _, R_T1,
      hσ, hσ', hA₁, hA₂, hA₃, hA₄, hRelA, ha₁, ha₂, ha₃, _, hRela1⟩
  rcases hBody2 hΓ' hσσ'.self_right (hΓ'.isPer.self_right hρρ') with
    ⟨ρ_σ'2, ρ_σ'3, B₁, _, _, _, _, b₂, b₃, b₄, R_T2,
      hσ'2, hσ'3, hB₁, _, _, _, hRelB, _, hb₂, hb₃, hb₄, hRelb2_raw⟩
  cases hσ'.det hσ'2
  cases hσ'.det hσ'3
  cases hA₄.det hB₁
  cases ha₃.det hb₂
  have hPerU : IsPer (fun X Y => UnivPer i X Y R_T1) := isPer_univPer
  have hEqT : RelEquiv R_T2 R_T1 := UnivPer.functional hRelB.r12 (hRelA.r43 hPerU)
  have hRelb2 : RelFour R_T1 _ a₃ b₃ b₄ := hRelb2_raw.of_relEquiv hEqT
  have hPerT : IsPer R_T1 := hRelA.r12.isPer
  exact ⟨ρ_σ, ρ_σ', A₁, A₂, A₃, A₄, a₁, a₂, b₃, b₄, R_T1,
    hσ, hσ', hA₁, hA₂, hA₃, hA₄, hRelA,
    ha₁, ha₂, hb₃, hb₄,
    relFour_iff.mpr ⟨hRela1.r12, hPerT.trans hRela1.r23 hRelb2.r23, hRelb2.r34⟩⟩

/-- Left self-equality `SemTermEqAt i Γ t t T` from `SemTermEqAt i Γ t t' T`. -/
theorem SemTermEqAt.self_left {i : ℕ} {Γ : Ctx} {t t' T : Exp}
    (h : SemTermEqAt i Γ t t' T) : SemTermEqAt i Γ t t T :=
  h.trans h.symm

/-- Right self-equality `SemTermEqAt i Γ t' t' T` from `SemTermEqAt i Γ t t' T`. -/
theorem SemTermEqAt.self_right {i : ℕ} {Γ : Ctx} {t t' T : Exp}
    (h : SemTermEqAt i Γ t t' T) : SemTermEqAt i Γ t' t' T :=
  h.symm.trans h

/-- If `Γ ⊨ t ≈ t' : T` and `Γ ⊨ t' ≈ t'' : T`,
then `Γ ⊨ t ≈ t'' : T`. -/
@[trans]
theorem SemTermEq.trans {Γ : Ctx} {t t' t'' T : Exp}
    (h1 : SemTermEq Γ t t' T) (h2 : SemTermEq Γ t' t'' T) :
    SemTermEq Γ t t'' T := by
  rcases semTermEq_iff.mp h1 with ⟨i, hi⟩
  rcases semTermEq_iff.mp h2 with ⟨j, hj⟩
  exact semTermEq_iff.mpr ⟨max i j,
    (hi.cumul (Nat.le_max_left i j)).trans (hj.cumul (Nat.le_max_right i j))⟩

/-- Left self-equality `Γ ⊨ t ≈ t : T` from `Γ ⊨ t ≈ t' : T`. -/
theorem SemTermEq.self_left {Γ : Ctx} {t t' T : Exp}
    (h : SemTermEq Γ t t' T) : SemTermEq Γ t t T :=
  h.trans h.symm

/-- Right self-equality `Γ ⊨ t' ≈ t' : T` from `Γ ⊨ t ≈ t' : T`. -/
theorem SemTermEq.self_right {Γ : Ctx} {t t' T : Exp}
    (h : SemTermEq Γ t t' T) : SemTermEq Γ t' t' T :=
  h.symm.trans h

/-! ## Section 6.12: Semantic Context Well-Formedness and Lifting (`sec_comp.tex:2091–2650`) -/

/-- Constructs `∃ R, CtxPer (S :: Γ) (S :: Γ) R` from `CtxPer Γ Γ R_T` and
`SemTermEq Γ S S (.ty i)`. -/
theorem CtxPer.ext_of_semTermEq {Γ : Ctx} {S : Exp} {i : ℕ} {R_T : Env → Env → Prop}
    (hΓ : CtxPer Γ Γ R_T) (hS : SemTermEq Γ S S (.ty i)) :
    ∃ R : Env → Env → Prop, CtxPer (S :: Γ) (S :: Γ) R :=
  CtxPer.ext_of_exists hΓ (fun hρ => hS.ty_inst_id hΓ hρ)

/-- Constructs `∃ R, CtxPer (S[σ] :: Γ) (S[σ] :: Γ) R` from `SemSubstEq Γ σ σ' Δ`
and `SemTermEq Δ S S (.ty i)`. -/
theorem CtxPer.ext_subst_of_semTermEq {Γ Δ : Ctx} {S : Exp} {σ σ' : Subst} {i : ℕ}
    {R_Γ : Env → Env → Prop}
    (hΓ : CtxPer Γ Γ R_Γ) (hσσ' : SemSubstEq Γ σ σ' Δ) (hS : SemTermEq Δ S S (.ty i)) :
    ∃ R : Env → Env → Prop, CtxPer (S.subst σ :: Γ) (S.subst σ :: Γ) R := by
  refine CtxPer.ext_of_exists (i := i) (S' := S.subst σ) hΓ (fun {ρ ρ'} hρρ' => ?_)
  rcases hS.ty_unpack hΓ hσσ'.self_left hρρ' with
    ⟨_, _, A₁, A₂, A₃, A₄, R_S, _, _, hA₁, _, _, hA₄, hRelA⟩
  exact ⟨A₁, A₄, R_S, hA₁, hA₄, hRelA.r14 isPer_univPer⟩

/-- `⊨ ·`. -/
theorem semCtxWf_emp : SemCtxWf [] :=
  SemCtxWf.emp

/-- If `⊨ Γ` and `Γ ⊨ S ≈ S : Ty_i`,
then `⊨ Γ, x : S`. -/
theorem semCtxWf_ext {Γ : Ctx} {S : Exp} {i : ℕ}
    (hΓ : SemCtxWf Γ) (hS : SemTermEq Γ S S (.ty i)) :
    SemCtxWf (S :: Γ) := by
  rcases hΓ.ctxPer with ⟨R_T, hRT⟩
  rcases CtxPer.ext_of_semTermEq hRT hS with ⟨R, hExt⟩
  exact SemCtxWf.ext hΓ hExt hS

/-- `q` preserves semantic weakening:
if `Γ ⊨_w ψ : Δ` and `Δ ⊨ S ≈ S : Ty_i`, then
`Γ, x : S[ψ] ⊨_w q(ψ) : (Δ, x : S)`. -/
theorem semWk_q {Γ Δ : Ctx} {ψ : Wk} {S : Exp} {i : ℕ}
    (hψ : SemWk Γ ψ Δ) (hS : SemTermEq Δ S S (.ty i)) :
    SemWk (S.wk ψ :: Γ) (wkQ ψ) (S :: Δ) := by
  have hψ_sub : SemSubstEq Γ (wkToSubst ψ) (wkToSubst ψ) Δ := semSubstEq_of_semWk hψ
  rcases semWk_iff.mp hψ with ⟨R_Γ, R_Δ, hΓ, hΔ, hψ_map⟩
  rcases CtxPer.ext_of_semTermEq hΔ hS with ⟨R_ΔS, hΔS⟩
  rcases CtxPer.ext_subst_of_semTermEq hΓ hψ_sub hS with ⟨R_ΓS, hΓS⟩
  rw [← S.wk_eq_subst_wkToSubst ψ] at hΓS
  refine semWk_iff.mpr ⟨R_ΓS, R_ΔS, hΓS, hΔS, fun {ρ ρ'} hρρ' => ?_⟩
  have hd : R_Γ (envDrop ρ) (envDrop ρ') := hΓS.ext_mem_drop hΓ hρρ'
  have hd_ψ : R_Δ (evalWk ψ (envDrop ρ)) (evalWk ψ (envDrop ρ')) := hψ_map hd
  rcases hS.ty_unpack hΓ hψ_sub hd with
    ⟨ρ_ψ, _, A₁, A₂, _, _, R_S, hEvψ, _, hA₁, hA₂, _, _, hRelA⟩
  cases hEvψ.det (evalSubst_wkToSubst ψ (envDrop ρ))
  rw [← S.wk_eq_subst_wkToSubst ψ] at hA₁
  have h0 : R_S (ρ 0) (ρ' 0) := hΓS.ext_mem_head hρρ' hA₁ hRelA.r12
  apply hΔS.ext_mem_of_eval hΔ
  · simpa [evalWk_wkQ_drop] using hd_ψ
  · simpa [evalWk_wkQ_drop] using hA₂
  · exact hRelA.r12.symm
  · simpa [evalWk_wkQ_zero] using h0

/-- Extension of a semantic substitution:
if `Γ ⊨ σ ≈ σ' : Δ`, `Δ ⊨ S ≈ S : Ty_i`, and `Γ ⊨ t ≈ t' : S[σ]`, then
`Γ ⊨ (σ, t/x) ≈ (σ', t'/x) : (Δ, x : S)`. -/
theorem semSubstEq_ext {Γ Δ : Ctx} {σ σ' : Subst} {S t t' : Exp} {i : ℕ}
    (hσσ' : SemSubstEq Γ σ σ' Δ)
    (hS : SemTermEq Δ S S (.ty i))
    (htt' : SemTermEq Γ t t' (S.subst σ)) :
    SemSubstEq Γ (substExt σ t) (substExt σ' t') (S :: Δ) := by
  rcases semSubstEq_iff.mp hσσ' with ⟨R_Γ, R_Δ, hΓ, hΔ, hBodyσ⟩
  rcases CtxPer.ext_of_semTermEq hΔ hS with ⟨R_ΔS, hΔS⟩
  have hσσ'_full : SemSubstEq Γ σ σ' Δ := semSubstEq_iff.mpr ⟨R_Γ, R_Δ, hΓ, hΔ, hBodyσ⟩
  refine semSubstEq_iff.mpr ⟨R_Γ, R_ΔS, hΓ, hΔS, fun {Γ' R' ψ ρ ρ'} hΓ' hψ hρρ' => ?_⟩
  rcases hBodyσ hΓ' hψ hρρ' with ⟨τ₁, τ₂, τ₃, τ₄, hτ1, hτ2, hτ3, hτ4, hRelτ⟩
  have hψ_sub : SemSubstEq Γ' (wkToSubst ψ) (wkToSubst ψ) Γ := semSubstEq_of_semWk hψ
  rcases semTermEq_iff.mp htt' with ⟨j, ht_at⟩
  rcases semTermEqAt_iff.mp ht_at with ⟨_, _, hBodyt⟩
  rcases hBodyt hΓ' hψ_sub hρρ' with
    ⟨ρ_ψ, ρ_ψ', B₁, B₂, B₃, B₄, a₁, a₂, a₃, a₄, R_t,
      hEvψ, hEvψ', hB₁, hB₂, _, _, hRelB, ha₁, ha₂, ha₃, ha₄, hRela⟩
  cases hEvψ.det (evalSubst_wkToSubst ψ ρ)
  cases hEvψ'.det (evalSubst_wkToSubst ψ ρ')
  rw [← t.wk_eq_subst_wkToSubst ψ] at ha₁
  rw [← t'.wk_eq_subst_wkToSubst ψ] at ha₄
  rw [← (S.subst σ).wk_eq_subst_wkToSubst ψ, S.subst_wk] at hB₁
  rcases hS.ty_unpack hΓ' (hσσ'_full.wk hψ) hρρ' with
    ⟨τ₁', _, C₁, C₂, _, _, R_S1, hτ1', _, hC₁, hC₂, _, _, hRelC1⟩
  cases hτ1'.det hτ1
  cases hB₁.det hC₁
  have hEqRt1 : RelEquiv R_t R_S1 := UnivPer.functional hRelB.r12 hRelC1.r12
  rcases hS.ty_inst_id hΔ hRelτ.r12 with ⟨C₂', D₂, R_S12, hC₂', hD₂, hU12⟩
  cases hC₂.det hC₂'
  have hEq12 : RelEquiv R_S1 R_S12 := UnivPer.functional hRelC1.r12.symm hU12
  rcases hS.ty_inst_id hΔ hRelτ.r23 with ⟨D₂', D₃, R_S23, hD₂', hD₃, hU23⟩
  rcases hS.ty_inst_id hΔ hRelτ.r34 with ⟨D₃', D₄, R_S34, hD₃', _, hU34⟩
  cases hD₂.det hD₂'
  cases hD₃.det hD₃'
  have hEq23 : RelEquiv R_S12 R_S23 := UnivPer.functional hU12.symm hU23
  have hEq34 : RelEquiv R_S23 R_S34 := UnivPer.functional hU23.symm hU34
  have hRela12 : R_S12 a₁ a₂ := ((hEqRt1.trans hEq12).iff _ _).mp hRela.r12
  have hRela23 : R_S23 a₂ a₃ := (((hEqRt1.trans hEq12).trans hEq23).iff _ _).mp hRela.r23
  have hRela34 : R_S34 a₃ a₄ :=
    ((((hEqRt1.trans hEq12).trans hEq23).trans hEq34).iff _ _).mp hRela.r34
  exact ⟨envExt τ₁ a₁, envExt τ₂ a₂, envExt τ₃ a₃, envExt τ₄ a₄,
    evalSubst_substWk_ext hτ1 ha₁, evalSubst_ext hτ2 ha₂,
    evalSubst_ext hτ3 ha₃, evalSubst_substWk_ext hτ4 ha₄,
    relFour_iff.mpr
      ⟨hΔS.envExt_mem_of_eval hΔ hRelτ.r12 hC₂' hU12 hRela12,
       hΔS.envExt_mem_of_eval hΔ hRelτ.r23 hD₂' hU23 hRela23,
       hΔS.envExt_mem_of_eval hΔ hRelτ.r34 hD₃' hU34 hRela34⟩⟩

/-- Extension by a precomposed term:
if `Γ ⊨ σ ≈ σ' : Δ` and `Δ ⊨ t ≈ t' : T`, then
`Γ ⊨ (σ, t[σ]/x) ≈ (σ', t'[σ']/x) : (Δ, x : T)`. -/
theorem semSubstEq_ext_pre {Γ Δ : Ctx} {σ σ' : Subst} {t t' T : Exp}
    (hσσ' : SemSubstEq Γ σ σ' Δ) (htt' : SemTermEq Δ t t' T) :
    SemSubstEq Γ (substExt σ (t.subst σ)) (substExt σ' (t'.subst σ')) (T :: Δ) := by
  rcases semSubstEq_iff.mp hσσ' with ⟨R_Γ, R_Δ, hΓ, hΔ, hBodyσ⟩
  have hσσ'_full : SemSubstEq Γ σ σ' Δ := semSubstEq_iff.mpr ⟨R_Γ, R_Δ, hΓ, hΔ, hBodyσ⟩
  rcases semTermEq_iff.mp htt' with ⟨i, ht_at⟩
  rcases semTermEqAt_iff.mp ht_at with ⟨_, _, hBodyt⟩
  have htt'_full : SemTermEqAt i Δ t t' T := semTermEqAt_iff.mpr ⟨R_Δ, hΔ, hBodyt⟩
  have hHead : ∀ {ρ ρ' : Env}, R_Δ ρ ρ' →
      ∃ A A' : D, ∃ R_T : D → D → Prop, Eval T ρ A ∧ Eval T ρ' A' ∧ UnivPer i A A' R_T := by
    intro ρ ρ' hρρ'
    rcases htt'_full.inst_id hΔ hρρ' with ⟨A, A', _, _, R_T, hA, hA', hU, _, _, _⟩
    exact ⟨A, A', R_T, hA, hA', hU⟩
  rcases CtxPer.ext_of_exists hΔ hHead with ⟨R_ΔT, hΔT⟩
  refine semSubstEq_iff.mpr ⟨R_Γ, R_ΔT, hΓ, hΔT, fun {Γ' R' ψ ρ ρ'} hΓ' hψ hρρ' => ?_⟩
  rcases hBodyσ hΓ' hψ hρρ' with ⟨τ₁, τ₂, τ₃, τ₄, hτ1, hτ2, hτ3, hτ4, hRelτ⟩
  -- First instantiation of `t ≈ t' : T` at `Γ'`, `σ[ψ] ≈ σ'[ψ]`, `ρ ≈ ρ'`
  rcases hBodyt hΓ' (hσσ'_full.wk hψ) hρρ' with
    ⟨τ₁', τ₄', A₁, A₂, A₃, A₄, a₁, a₂, a₃, a₄, R_1,
      hτ1', hτ4', _, hA₂, hA₃, _, hRelA1, ha₁, ha₂, ha₃, ha₄, hRela1⟩
  cases hτ1'.det hτ1
  cases hτ4'.det hτ4
  rw [← t.subst_wk σ ψ] at ha₁
  rw [← t'.subst_wk σ' ψ] at ha₄
  -- Second instantiation of `t ≈ t' : T` at `Γ`, `σ ≈ σ'`, `⟦ψ⟧ρ ≈ ⟦ψ⟧ρ'`
  rcases semWk_iff.mp hψ with ⟨R'1, R_Γ1, hΓ'1, hΓ1, hψ_map⟩
  have hEq' : RelEquiv R' R'1 := CtxPer.functional hΓ' hΓ'1
  have hEqΓ : RelEquiv R_Γ1 R_Γ := CtxPer.functional hΓ1 hΓ
  have h_ψρ : R_Γ (evalWk ψ ρ) (evalWk ψ ρ') :=
    (hEqΓ.iff _ _).mp (hψ_map ((hEq'.iff _ _).mp hρρ'))
  rcases hBodyt hΓ hσσ'_full h_ψρ with
    ⟨τ₂', τ₃', B₁, B₂, B₃, B₄, b₁, b₂, b₃, b₄, R_2,
      hτ2', hτ3', _, hB₂, hB₃, _, hRelB2, hb₁, hb₂, hb₃, hb₄, hRelb2⟩
  cases hτ2'.det hτ2
  cases hτ3'.det hτ3
  -- Bridge `a₂` and `b₂` via `inst_id` on `t ≈ t` at `τ₁ ≈ τ₂`
  rcases htt'_full.self_left.inst_id hΔ hRelτ.r12 with
    ⟨A₂', B₂', a₂', b₂', R_12, hA₂', hB₂', hU12, ha₂', hb₂', hab12⟩
  cases hA₂.det hA₂'
  cases hB₂.det hB₂'
  cases ha₂.det ha₂'
  cases hb₂.det hb₂'
  -- Bridge `b₃` and `a₃` via `inst_id` on `t' ≈ t'` at `τ₃ ≈ τ₄`
  rcases htt'_full.self_right.inst_id hΔ hRelτ.r34 with
    ⟨B₃', A₃', b₃', a₃', R_34, hB₃', hA₃', hU34, hb₃', ha₃', hba34⟩
  cases hB₃.det hB₃'
  cases hA₃.det hA₃'
  cases hb₃.det hb₃'
  cases ha₃.det ha₃'
  have hEq1_12 : RelEquiv R_1 R_12 := UnivPer.functional hRelA1.r23 hU12
  have hEq2_12 : RelEquiv R_2 R_12 := UnivPer.functional hRelB2.r23 hU12.symm
  have hEq2_34 : RelEquiv R_2 R_34 := UnivPer.functional hRelB2.r23.symm hU34
  have hEq1_34 : RelEquiv R_1 R_34 := UnivPer.functional hRelA1.r23.symm hU34.symm
  have hPer12 : IsPer R_12 := hU12.isPer
  have hPer2 : IsPer R_2 := hRelB2.r12.isPer
  have hPer34 : IsPer R_34 := hU34.isPer
  have h_a1_b1 : R_12 a₁ b₁ :=
    hPer12.trans ((hEq1_12.iff _ _).mp hRela1.r12)
      (hPer12.trans hab12 ((hEq2_12.iff _ _).mp (hRelb2.r21 hPer2)))
  have h_b1_b4 : R_2 b₁ b₄ := hRelb2.r14 hPer2
  have h_b4_a4 : R_34 b₄ a₄ :=
    hPer34.trans ((hEq2_34.iff _ _).mp (hRelb2.r43 hPer2))
      (hPer34.trans hba34 ((hEq1_34.iff _ _).mp hRela1.r34))
  exact ⟨envExt τ₁ a₁, envExt τ₂ b₁, envExt τ₃ b₄, envExt τ₄ a₄,
    evalSubst_substWk_ext hτ1 ha₁, evalSubst_ext hτ2 hb₁,
    evalSubst_ext hτ3 hb₄, evalSubst_substWk_ext hτ4 ha₄,
    relFour_iff.mpr
      ⟨hΔT.envExt_mem_of_eval hΔ hRelτ.r12 hA₂ hU12 h_a1_b1,
       hΔT.envExt_mem_of_eval hΔ hRelτ.r23 hB₂ hRelB2.r23 h_b1_b4,
       hΔT.envExt_mem_of_eval hΔ hRelτ.r34 hB₃ hU34 h_b4_a4⟩⟩

/-- Double extension by precomposed terms. -/
theorem semSubstEq_ext_pre2 {Γ Δ : Ctx} {σ σ' : Subst} {t t' T s s' S : Exp}
    (hσσ' : SemSubstEq Γ σ σ' Δ)
    (htt' : SemTermEq Δ t t' T)
    (hss' : SemTermEq (T :: Δ) s s' S) :
    SemSubstEq Γ
      (substExt (substExt σ (t.subst σ)) (s.subst (substExt σ (t.subst σ))))
      (substExt (substExt σ' (t'.subst σ')) (s'.subst (substExt σ' (t'.subst σ'))))
      (S :: T :: Δ) :=
  semSubstEq_ext_pre (semSubstEq_ext_pre hσσ' htt') hss'

/-- Lifting preserves semantic substitution equality:
if `Γ ⊨ σ ≈ σ' : Δ` and `Δ ⊨ S ≈ S : Ty_i`, then
`Γ, x : S[σ] ⊨ q(σ) ≈ q(σ') : (Δ, x : S)`. -/
theorem semSubstEq_q {Γ Δ : Ctx} {σ σ' : Subst} {S : Exp} {i : ℕ}
    (hσσ' : SemSubstEq Γ σ σ' Δ) (hS : SemTermEq Δ S S (.ty i)) :
    SemSubstEq (S.subst σ :: Γ) (substQ σ) (substQ σ') (S :: Δ) := by
  rcases semSubstEq_iff.mp hσσ' with ⟨R_Γ, R_Δ, hΓ, hΔ, hBodyσ⟩
  have hσσ'_full : SemSubstEq Γ σ σ' Δ := semSubstEq_iff.mpr ⟨R_Γ, R_Δ, hΓ, hΔ, hBodyσ⟩
  rcases CtxPer.ext_subst_of_semTermEq hΓ hσσ'_full hS with ⟨R_ΓS, hΓS⟩
  rcases CtxPer.ext_of_semTermEq hΔ hS with ⟨R_ΔS, hΔS⟩
  have hPerΔ : IsPer R_Δ := hΔ.isPer
  refine semSubstEq_iff.mpr ⟨R_ΓS, R_ΔS, hΓS, hΔS, fun {Γ' R' ψ ρ ρ'} hΓ' hψ hρρ' => ?_⟩
  have h_shift : SemWk (S.subst σ :: Γ) wkShift Γ := semWk_shift hΓS
  have h_comp : SemWk Γ' (wkComp wkShift ψ) Γ := semWk_comp hψ h_shift
  -- First instantiation of `σ ≈ σ'` at `Γ'`, `⇑ ∘ ψ`, `ρ ≈ ρ'`
  rcases hBodyσ hΓ' h_comp hρρ' with
    ⟨τ₁, τ₂, τ₃, τ₄, hτ1, hτ2, hτ3, hτ4, hRel1⟩
  -- Second instantiation of `σ ≈ σ'` at `S[σ] :: Γ`, `⇑`, `⟦ψ⟧ρ ≈ ⟦ψ⟧ρ'`
  rcases semWk_iff.mp hψ with ⟨R'1, R_ΓS1, hΓ'1, hΓS1, hψ_map⟩
  have hEq' : RelEquiv R' R'1 := CtxPer.functional hΓ' hΓ'1
  have hEqΓS : RelEquiv R_ΓS1 R_ΓS := CtxPer.functional hΓS1 hΓS
  have h_ψρ : R_ΓS (evalWk ψ ρ) (evalWk ψ ρ') :=
    (hEqΓS.iff _ _).mp (hψ_map ((hEq'.iff _ _).mp hρρ'))
  rcases hBodyσ hΓS h_shift h_ψρ with
    ⟨υ₁, υ₂, υ₃, υ₄, hυ1, hυ2, hυ3, hυ4, hRel2⟩
  rw [evalWk_comp] at hτ2 hτ3
  cases hτ2.det hυ2
  cases hτ3.det hυ3
  have hd12 : R_Δ τ₁ υ₁ := hPerΔ.trans hRel1.r12 (hRel2.r21 hPerΔ)
  have hd23 : R_Δ υ₁ υ₄ := hRel2.r14 hPerΔ
  have hd34 : R_Δ υ₄ τ₄ := hPerΔ.trans (hRel2.r43 hPerΔ) hRel1.r34
  have h_drop_ψ : R_Γ (envDrop (evalWk ψ ρ)) (envDrop (evalWk ψ ρ')) :=
    hΓS.ext_mem_drop hΓ h_ψρ
  rcases hS.ty_unpack hΓ hσσ'_full.self_left h_drop_ψ with
    ⟨ρ_σ_d, _, A₁, A₂, _, _, R_S, hEvσ_d, _, hA₁, hA₂, _, _, hRelA⟩
  rw [← evalWk_shift] at hEvσ_d
  cases hEvσ_d.det hυ2
  have h0_S : R_S (ρ (ψ 0)) (ρ' (ψ 0)) :=
    hΓS.ext_mem_head h_ψρ hA₁ hRelA.r12
  have h0_self_l : R_S (ρ (ψ 0)) (ρ (ψ 0)) := hRelA.r12.isPer.self_left h0_S
  have h0_self_r : R_S (ρ' (ψ 0)) (ρ' (ψ 0)) := hRelA.r12.isPer.self_right h0_S
  -- Head relatedness for `(τ₁, υ₁)`, `(υ₁, υ₄)`, `(υ₄, τ₄)`
  rcases hS.ty_inst_id hΔ hRel2.r12 with ⟨B_υ1, B_τ2, R_S12, hB_υ1, hB_τ2, hU_υ1⟩
  cases hA₂.det hB_τ2
  have hEq_S12 : RelEquiv R_S R_S12 := UnivPer.functional hRelA.r12.symm hU_υ1.symm
  rcases hS.ty_inst_id hΔ hd12 with ⟨B_τ1, B_υ1', R_Sd12, hB_τ1, hB_υ1', hUd12⟩
  cases hB_υ1.det hB_υ1'
  have hEq_d12 : RelEquiv R_S12 R_Sd12 := UnivPer.functional hU_υ1 hUd12.symm
  rcases hS.ty_inst_id hΔ hd23 with ⟨B_υ1'', B_υ4, R_Sd23, hB_υ1'', hB_υ4, hUd23⟩
  cases hB_υ1.det hB_υ1''
  have hEq_d23 : RelEquiv R_S12 R_Sd23 := UnivPer.functional hU_υ1 hUd23
  rcases hS.ty_inst_id hΔ hd34 with ⟨B_υ4', B_τ4, R_Sd34, hB_υ4', _, hUd34⟩
  cases hB_υ4.det hB_υ4'
  have hEq_d34 : RelEquiv R_Sd23 R_Sd34 := UnivPer.functional hUd23.symm hUd34
  have h0_12 : R_Sd12 (ρ (ψ 0)) (ρ (ψ 0)) :=
    ((hEq_S12.trans hEq_d12).iff _ _).mp h0_self_l
  have h0_23 : R_Sd23 (ρ (ψ 0)) (ρ' (ψ 0)) :=
    ((hEq_S12.trans hEq_d23).iff _ _).mp h0_S
  have h0_34 : R_Sd34 (ρ' (ψ 0)) (ρ' (ψ 0)) :=
    (((hEq_S12.trans hEq_d23).trans hEq_d34).iff _ _).mp h0_self_r
  refine ⟨envExt τ₁ (ρ (ψ 0)), envExt υ₁ (ρ (ψ 0)),
    envExt υ₄ (ρ' (ψ 0)), envExt τ₄ (ρ' (ψ 0)),
    evalSubst_substWk_substQ hτ1,
    evalSubst_substQ hυ1,
    evalSubst_substQ hυ4,
    evalSubst_substWk_substQ hτ4,
    relFour_iff.mpr
      ⟨hΔS.envExt_mem_of_eval hΔ hd12 hB_τ1 hUd12 h0_12,
       hΔS.envExt_mem_of_eval hΔ hd23 hB_υ1 hUd23 h0_23,
       hΔS.envExt_mem_of_eval hΔ hd34 hB_υ4 hUd34 h0_34⟩⟩

end Papers.arxiv_2610_21131
