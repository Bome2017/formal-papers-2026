module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jason Z. S. Hu, "Normalization by Evaluation with Substitutions as Operations",
arXiv:2610.21131 (v1), https://arxiv.org/abs/2610.21131v1. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2610_21131.SyntacticProps
public import Papers.arxiv_2610_21131.CompletenessSubst

/-!
# Semantic Type Formation, Variables, and Conversion Helpers (`sec_comp.tex:2651–3267`)

This module formalizes Sections 6.13–6.14 and semantic conversion/unpacking helpers of
Jason Z. S. Hu, *"Normalization by Evaluation with Substitutions as Operations"*
(`arXiv:2610.21131v1`), under standard Lean axioms.

## Main declarations

* `SemTermEqAt.ty_extract`, `SemTermEq.ty_extract`, `SemTermEq.ty_cumul`: type extraction and
  universe cumulativity for semantic type equality.
* `SemTermEq.nat_unpack`, `SemTermEq.nat_pack`, `SemTermEq.nat_inst_id`: unpacking, packing,
  and identity instantiation for semantic `Nat` term equality.
* `CtxPer.ext_conv`, `SemSubstEq.ctx_conv_right`, `SemTermEqAt.ctx_conv`, `SemTermEq.ctx_conv`:
  context head conversion across semantically equal types.
* `semSubstEq_q_envExt_rel`, `UnivPer.pi_app_elim`: lifted-substitution environment bridging and
  `Π`-type application elimination.
* `semTermEq_ty_wf`, `semTermEq_nat_wf`, `semTermEq_pi_wf`: semantic type formation and
  congruence rules for universes, `Nat`, and dependent function types.
* `semTermEq_var_lookup`, `semTermEq_var`: semantic variable lookup and variable rule.

## Source correspondence

* Semantic type formation (`\label{sec:comp:sem-ty-form}`, `sec_comp.tex:2651–3014`):
  `\label{lem:fund-u-wf}` (`semTermEq_ty_wf_of_ctxPer`, `semTermEq_ty_wf`),
  `\label{lem:fund-n-wf}` (`semTermEq_nat_wf_of_ctxPer`, `semTermEq_nat_wf`),
  `\label{lem:fund-pi-wf}` (`semTermEq_pi_wf`).
* Semantic variable rule (`\label{sec:comp:sem-var}`, `sec_comp.tex:3015–3267`):
  `\label{lem:fund-var-lookup}` (`semTermEq_var_lookup`),
  `\label{lem:fund-var}` (`semTermEq_var`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_21131

/-! ## Semantic Helpers: Type Extraction, `Nat` Unpacking, Context Conversion, and Lifting -/

/-- Type extraction from a level-indexed semantic term equality:
if `Γ ⊨ t ≈ t' : T` at universe level `i`, then `Γ ⊨ T ≈ T : Ty_i`. -/
theorem SemTermEqAt.ty_extract {i : ℕ} {Γ : Ctx} {t t' T : Exp}
    (h : SemTermEqAt i Γ t t' T) : SemTermEq Γ T T (.ty i) := by
  rcases semTermEqAt_iff.mp h with ⟨R_Γ, hΓ, hBody⟩
  refine SemTermEq.ty_pack hΓ (fun hΓ' hσσ' hρρ' => ?_)
  rcases hBody hΓ' hσσ' hρρ' with
    ⟨ρ_σ, ρ_σ', A₁, A₂, A₃, A₄, _, _, _, _, R_T,
      hσ, hσ', hA₁, hA₂, hA₃, hA₄, hRelA, _, _, _, _, _⟩
  exact ⟨ρ_σ, ρ_σ', A₁, A₂, A₃, A₄, R_T, hσ, hσ', hA₁, hA₂, hA₃, hA₄, hRelA⟩

/-- Type extraction from a semantic term equality:
if `Γ ⊨ t ≈ t' : T`, then `∃ i, Γ ⊨ T ≈ T : Ty_i`. -/
theorem SemTermEq.ty_extract {Γ : Ctx} {t t' T : Exp}
    (h : SemTermEq Γ t t' T) : ∃ i : ℕ, SemTermEq Γ T T (.ty i) :=
  let ⟨i, hi⟩ := semTermEq_iff.mp h
  ⟨i, hi.ty_extract⟩

/-- Universe cumulativity for semantic type equality:
if `Γ ⊨ S ≈ S' : Ty_i` and `i ≤ j`, then `Γ ⊨ S ≈ S' : Ty_j`. -/
theorem SemTermEq.ty_cumul {Γ : Ctx} {S S' : Exp} {i j : ℕ}
    (hS : SemTermEq Γ S S' (.ty i)) (hij : i ≤ j) :
    SemTermEq Γ S S' (.ty j) := by
  rcases hS.ctxPer with ⟨R_Γ, hΓ⟩
  refine SemTermEq.ty_pack hΓ (fun hΓ' hσσ' hρρ' => ?_)
  rcases hS.ty_unpack hΓ' hσσ' hρρ' with
    ⟨ρ_σ, ρ_σ', A₁, A₂, A₃, A₄, R_S, hσ, hσ', hA₁, hA₂, hA₃, hA₄, hRelA⟩
  exact ⟨ρ_σ, ρ_σ', A₁, A₂, A₃, A₄, R_S, hσ, hσ', hA₁, hA₂, hA₃, hA₄,
    relFour_iff.mpr ⟨hRelA.r12.cumul hij, hRelA.r23.cumul hij, hRelA.r34.cumul hij⟩⟩

/-- Unpacks a semantic `Nat` term equality `Γ ⊨ t ≈ t' : Nat` directly into a four-value
`PerNat` relation on the evaluations of `t` and `t'`. -/
theorem SemTermEq.nat_unpack {Γ Γ' : Ctx} {t t' : Exp}
    {R' : Env → Env → Prop} {σ σ' : Subst} {ρ ρ' : Env}
    (ht : SemTermEq Γ t t' .nat)
    (hΓ' : CtxPer Γ' Γ' R') (hσσ' : SemSubstEq Γ' σ σ' Γ) (hρρ' : R' ρ ρ') :
    ∃ ρ_σ ρ_σ' : Env, ∃ a₁ a₂ a₃ a₄ : D,
      EvalSubst σ ρ ρ_σ ∧ EvalSubst σ' ρ' ρ_σ' ∧
      Eval (t.subst σ) ρ a₁ ∧ Eval t ρ_σ a₂ ∧
      Eval t' ρ_σ' a₃ ∧ Eval (t'.subst σ') ρ' a₄ ∧
      RelFour PerNat a₁ a₂ a₃ a₄ := by
  rcases semTermEq_iff.mp ht with ⟨i, ht_at⟩
  rcases semTermEqAt_iff.mp ht_at with ⟨_, _, hBody⟩
  rcases hBody hΓ' hσσ' hρρ' with
    ⟨ρ_σ, ρ_σ', N₁, _, _, _, a₁, a₂, a₃, a₄, R_T,
      hσ, hσ', hN₁, _, _, _, hRelN, ha₁, ha₂, ha₃, ha₄, hRela⟩
  rw [Exp.subst_nat] at hN₁
  have hUN : UnivPer i N₁ .n PerNat := by
    rw [hN₁.det (Eval.n ρ)]
    exact UnivPer.uNat (RelEquiv.refl _)
  have hEq : RelEquiv R_T PerNat := UnivPer.functional hRelN.r12 hUN
  exact ⟨ρ_σ, ρ_σ', a₁, a₂, a₃, a₄, hσ, hσ', ha₁, ha₂, ha₃, ha₄, hRela.of_relEquiv hEq⟩

/-- Packs a four-value `PerNat` relation on the evaluations of `t` and `t'` into
`Γ ⊨ t ≈ t' : Nat`. -/
theorem SemTermEq.nat_pack {Γ : Ctx} {t t' : Exp} {R : Env → Env → Prop}
    (hΓ : CtxPer Γ Γ R)
    (hBody : ∀ {Γ' : Ctx} {R' : Env → Env → Prop} {σ σ' : Subst} {ρ ρ' : Env},
      CtxPer Γ' Γ' R' → SemSubstEq Γ' σ σ' Γ → R' ρ ρ' →
      ∃ ρ_σ ρ_σ' : Env, ∃ a₁ a₂ a₃ a₄ : D,
        EvalSubst σ ρ ρ_σ ∧ EvalSubst σ' ρ' ρ_σ' ∧
        Eval (t.subst σ) ρ a₁ ∧ Eval t ρ_σ a₂ ∧
        Eval t' ρ_σ' a₃ ∧ Eval (t'.subst σ') ρ' a₄ ∧
        RelFour PerNat a₁ a₂ a₃ a₄) :
    SemTermEq Γ t t' .nat := by
  refine semTermEq_iff.mpr
    ⟨0, semTermEqAt_iff.mpr ⟨R, hΓ, fun {Γ' R' σ σ' ρ ρ'} hΓ' hσσ' hρρ' => ?_⟩⟩
  rcases hBody hΓ' hσσ' hρρ' with
    ⟨ρ_σ, ρ_σ', a₁, a₂, a₃, a₄, hσ, hσ', ha₁, ha₂, ha₃, ha₄, hRela⟩
  have hUN : UnivPer 0 .n .n PerNat := UnivPer.uNat (RelEquiv.refl _)
  refine ⟨ρ_σ, ρ_σ', .n, .n, .n, .n, a₁, a₂, a₃, a₄, PerNat,
    hσ, hσ', ?_, Eval.n ρ_σ, Eval.n ρ_σ', ?_,
    RelFour.of_const hUN, ha₁, ha₂, ha₃, ha₄, hRela⟩
  · simpa [Exp.subst_nat] using Eval.n ρ
  · simpa [Exp.subst_nat] using Eval.n ρ'

/-- Identity instantiation of `Γ ⊨ t ≈ t' : Nat`. -/
theorem SemTermEq.nat_inst_id {Γ : Ctx} {t t' : Exp}
    {R_Γ : Env → Env → Prop} {ρ ρ' : Env}
    (ht : SemTermEq Γ t t' .nat) (hΓ : CtxPer Γ Γ R_Γ) (hρρ' : R_Γ ρ ρ') :
    ∃ a a' : D, Eval t ρ a ∧ Eval t' ρ' a' ∧ PerNat a a' := by
  rcases ht.nat_unpack hΓ (semSubstEq_id hΓ) hρρ' with
    ⟨ρ_σ, ρ_σ', _, a₂, a₃, _, hσ, hσ', _, ha₂, ha₃, _, hRela⟩
  cases hσ.det (evalSubst_id ρ)
  cases hσ'.det (evalSubst_id ρ')
  exact ⟨a₂, a₃, ha₂, ha₃, hRela.r23⟩

/-- Context head conversion: if `(S :: Γ) ≈ (S :: Γ) ↘ R` and `Γ ⊨ S ≈ S' : Ty_i`,
then `(S' :: Γ) ≈ (S' :: Γ) ↘ R` with the same environment PER `R`. -/
theorem CtxPer.ext_conv {Γ : Ctx} {S S' : Exp} {i : ℕ} {R : Env → Env → Prop}
    (hExt : CtxPer (S :: Γ) (S :: Γ) R) (hSS' : SemTermEq Γ S S' (.ty i)) :
    CtxPer (S' :: Γ) (S' :: Γ) R := by
  rcases hExt.ext_tail with ⟨R_Γ, hΓ⟩
  rcases CtxPer.ext_of_semTermEq hΓ hSS'.self_right with ⟨R', hExt'⟩
  apply hExt'.relEquiv_right
  refine relEquiv_iff.mpr (fun ρ ρ' => ?_)
  constructor
  · intro hρ'
    have hd : R_Γ (envDrop ρ) (envDrop ρ') := hExt'.ext_mem_drop hΓ hρ'
    rcases hSS'.ty_inst_id hΓ hd with ⟨A, A', R_S, hA, hA', hU⟩
    rcases hSS'.self_right.ty_inst_id hΓ hd with ⟨B, B', R_S', hB, hB', hU'⟩
    cases hA'.det hB'
    have hEqR : RelEquiv R_S' R_S := UnivPer.functional hU'.symm hU.symm
    have h0' : R_S' (ρ 0) (ρ' 0) := hExt'.ext_mem_head hρ' hB hU'
    exact hExt.ext_mem_of_eval hΓ hd hA hU ((hEqR.iff _ _).mp h0')
  · intro hρ
    have hd : R_Γ (envDrop ρ) (envDrop ρ') := hExt.ext_mem_drop hΓ hρ
    rcases hSS'.ty_inst_id hΓ hd with ⟨A, A', R_S, hA, hA', hU⟩
    rcases hSS'.self_right.ty_inst_id hΓ hd with ⟨B, B', R_S', hB, hB', hU'⟩
    cases hA'.det hB'
    have hEqR : RelEquiv R_S R_S' := UnivPer.functional hU.symm hU'.symm
    have h0 : R_S (ρ 0) (ρ' 0) := hExt.ext_mem_head hρ hA hU
    exact hExt'.ext_mem_of_eval hΓ hd hB hU' ((hEqR.iff _ _).mp h0)

/-- Context head conversion for `SemSubstEq` on the target context. -/
theorem SemSubstEq.ctx_conv_right {Γ Δ : Ctx} {S S' : Exp} {σ σ' : Subst} {i : ℕ}
    (hσσ' : SemSubstEq Γ σ σ' (S :: Δ)) (hSS' : SemTermEq Δ S S' (.ty i)) :
    SemSubstEq Γ σ σ' (S' :: Δ) := by
  rcases semSubstEq_iff.mp hσσ' with ⟨R_Γ, R_O, hΓ, hO, hBody⟩
  exact semSubstEq_iff.mpr ⟨R_Γ, R_O, hΓ, hO.ext_conv hSS', hBody⟩

/-- Context head conversion for `SemTermEqAt`. -/
theorem SemTermEqAt.ctx_conv {i j : ℕ} {Γ : Ctx} {S S' t t' T : Exp}
    (ht : SemTermEqAt i (S :: Γ) t t' T) (hSS' : SemTermEq Γ S S' (.ty j)) :
    SemTermEqAt i (S' :: Γ) t t' T := by
  rcases semTermEqAt_iff.mp ht with ⟨R, hExt, hBody⟩
  refine semTermEqAt_iff.mpr ⟨R, hExt.ext_conv hSS', fun hΓ' hσσ' hρρ' => ?_⟩
  exact hBody hΓ' (hσσ'.ctx_conv_right hSS'.symm) hρρ'

/-- Context head conversion for `SemTermEq`. -/
theorem SemTermEq.ctx_conv {j : ℕ} {Γ : Ctx} {S S' t t' T : Exp}
    (ht : SemTermEq (S :: Γ) t t' T) (hSS' : SemTermEq Γ S S' (.ty j)) :
    SemTermEq (S' :: Γ) t t' T :=
  let ⟨i, hi⟩ := semTermEq_iff.mp ht
  semTermEq_iff.mpr ⟨i, hi.ctx_conv hSS'⟩

/-- Bridges the evaluation of a lifted substitution `q(σ)` in `envExt ρ a` to `envExt ρ_σ a'`
in `R_{Δ, x : S}` whenever `a ≈ a' ∈ R_S`. -/
theorem semSubstEq_q_envExt_rel {Γ' Δ : Ctx} {S : Exp} {σ σ' : Subst} {i j : ℕ}
    {R' R_Δ R_ΔS : Env → Env → Prop} {ρ ρ_σ : Env} {A B a a' : D} {R_S : D → D → Prop}
    (hΓ' : CtxPer Γ' Γ' R') (hΔ : CtxPer Δ Δ R_Δ) (hΔS : CtxPer (S :: Δ) (S :: Δ) R_ΔS)
    (hσσ' : SemSubstEq Γ' σ σ' Δ) (hS : SemTermEq Δ S S (.ty i))
    (hρ : R' ρ ρ) (hσ : EvalSubst σ ρ ρ_σ)
    (hA : Eval (S.subst σ) ρ A) (hU : UnivPer j A B R_S) (haa' : R_S a a') :
    ∃ ρ_q : Env, EvalSubst (substQ σ) (envExt ρ a) ρ_q ∧ R_ΔS ρ_q (envExt ρ_σ a') := by
  have ha : R_S a a := hU.isPer.self_left haa'
  have hσ_refl : SemSubstEq Γ' σ σ Δ := hσσ'.self_left
  rcases CtxPer.ext_subst_of_semTermEq hΓ' hσ_refl hS with ⟨R_Γ'S, hΓ'S⟩
  have h_ext_ρ : R_Γ'S (envExt ρ a) (envExt ρ a) :=
    hΓ'S.envExt_mem_of_eval hΓ' hρ hA hU ha
  have h_shift : SemWk (S.subst σ :: Γ') wkShift Γ' := semWk_shift hΓ'S
  rcases semSubstEq_iff.mp hσ_refl with ⟨_, R_Δ0, _, hΔ0, hBody⟩
  rcases hBody hΓ'S h_shift h_ext_ρ with ⟨τ₁, τ₂, _, _, hτ1, hτ2, _, _, hRelτ⟩
  rw [evalWk_shift, envDrop_envExt] at hτ2
  cases hτ2.det hσ
  have hEqΔ : RelEquiv R_Δ0 R_Δ := CtxPer.functional hΔ0 hΔ
  have h_τ1_ρσ : R_Δ τ₁ ρ_σ := (hEqΔ.iff _ _).mp hRelτ.r12
  rcases hS.ty_unpack hΓ' hσσ'.self_left hρ with
    ⟨ρ_σ1, _, A₁, A₂, _, _, R_S1, hσ1, _, hA₁, hA₂, _, _, hRelA1⟩
  cases hσ1.det hσ
  cases hA.det hA₁
  have hEqS1 : RelEquiv R_S R_S1 := UnivPer.functional hU hRelA1.r12
  rcases hS.ty_inst_id hΔ h_τ1_ρσ with ⟨C₁, C₂, R_S2, hC₁, hC₂, hU2⟩
  cases hA₂.det hC₂
  have hEqS2 : RelEquiv R_S1 R_S2 := UnivPer.functional hRelA1.r12.symm hU2.symm
  have haa'2 : R_S2 a a' := ((hEqS1.trans hEqS2).iff _ _).mp haa'
  exact ⟨envExt τ₁ a, evalSubst_substQ hτ1,
    hΔS.envExt_mem_of_eval hΔ h_τ1_ρσ hC₁ hU2 haa'2⟩

/-- Eliminates a `Π`-type universe PER relation at related functions and arguments, returning
the codomain evaluations, their `UnivPer` relation, and the related application results. -/
theorem UnivPer.pi_app_elim {i : ℕ} {A A' : D} {T T' : Exp} {ρ ρ' : Env}
    {R R_I : D → D → Prop} {f f' a a' : D}
    (hPi : UnivPer i (.pi A T ρ) (.pi A' T' ρ') R)
    (hA : UnivPer i A A' R_I)
    (hf : R f f') (ha : R_I a a') :
    ∃ B B' : D, ∃ R_B : D → D → Prop, ∃ c c' : D,
      Eval T (envExt ρ a) B ∧ Eval T' (envExt ρ' a') B' ∧
      UnivPer i B B' R_B ∧ EvalApp f a c ∧ EvalApp f' a' c' ∧ R_B c c' := by
  rw [univPer_iff] at hPi
  cases hPi with
  | @uPi _ _ _ _ _ _ R_I0 B₀ B₀' R_O _ hA0 _ hBT0 hBT0' hCod0 hR0 =>
    have hEqI : RelEquiv R_I R_I0 := UnivPer.functional hA (univPer_iff.mpr hA0)
    have ha0 : R_I0 a a' := (hEqI.iff a a').mp ha
    rcases piPer_iff.mp ((hR0.iff f f').mp hf) ha0 with ⟨c, c', hc, hc', hcc'⟩
    exact ⟨B₀ ha0, B₀' ha0, R_O ha0, c, c',
      hBT0 ha0, hBT0' ha0, univPer_iff.mpr (hCod0 ha0), hc, hc', hcc'⟩

/-! ## Section 6.13: Semantic Type Formation -/

/-- Semantic universe formation from a `CtxPer` witness:
if `Γ ≈ Γ ↘ R`, then `Γ ⊨ Ty_i ≈ Ty_i : Ty_{i + 1}`. -/
theorem semTermEq_ty_wf_of_ctxPer {Γ : Ctx} {R : Env → Env → Prop}
    (i : ℕ) (hΓ : CtxPer Γ Γ R) :
    SemTermEq Γ (.ty i) (.ty i) (.ty (i + 1)) := by
  refine SemTermEq.ty_pack hΓ (fun {Γ' R' σ σ' ρ ρ'} hΓ' hσσ' hρρ' => ?_)
  rcases hσσ'.inst_id hΓ' hΓ hρρ' with ⟨ρ_σ, ρ_σ', hσ, hσ', _⟩
  have hUU : UnivPer (i + 1) (.u i) (.u i) (UnivElem i) :=
    UnivPer.uUniv (Nat.lt_succ_self i) (RelEquiv.refl _)
  refine ⟨ρ_σ, ρ_σ', .u i, .u i, .u i, .u i, UnivElem i,
    hσ, hσ', ?_, Eval.u i ρ_σ, Eval.u i ρ_σ', ?_, RelFour.of_const hUU⟩
  · simpa [Exp.subst_ty] using Eval.u i ρ
  · simpa [Exp.subst_ty] using Eval.u i ρ'

/-- Semantic universe formation rule:
if `⊨ Γ`, then `Γ ⊨ Ty_i ≈ Ty_i : Ty_{i + 1}`. -/
theorem semTermEq_ty_wf {Γ : Ctx} (i : ℕ) (hΓ : SemCtxWf Γ) :
    SemTermEq Γ (.ty i) (.ty i) (.ty (i + 1)) := by
  rcases hΓ.ctxPer with ⟨R, hR⟩
  exact semTermEq_ty_wf_of_ctxPer i hR

/-- Semantic `Nat` formation from a `CtxPer` witness:
if `Γ ≈ Γ ↘ R`, then `Γ ⊨ Nat ≈ Nat : Ty_0`. -/
theorem semTermEq_nat_wf_of_ctxPer {Γ : Ctx} {R : Env → Env → Prop} (hΓ : CtxPer Γ Γ R) :
    SemTermEq Γ .nat .nat (.ty 0) := by
  refine SemTermEq.ty_pack hΓ (fun {Γ' R' σ σ' ρ ρ'} hΓ' hσσ' hρρ' => ?_)
  rcases hσσ'.inst_id hΓ' hΓ hρρ' with ⟨ρ_σ, ρ_σ', hσ, hσ', _⟩
  have hUN : UnivPer 0 .n .n PerNat := UnivPer.uNat (RelEquiv.refl _)
  refine ⟨ρ_σ, ρ_σ', .n, .n, .n, .n, PerNat,
    hσ, hσ', ?_, Eval.n ρ_σ, Eval.n ρ_σ', ?_, RelFour.of_const hUN⟩
  · simpa [Exp.subst_nat] using Eval.n ρ
  · simpa [Exp.subst_nat] using Eval.n ρ'

/-- Semantic `Nat` formation rule:
if `⊨ Γ`, then `Γ ⊨ Nat ≈ Nat : Ty_0`. -/
theorem semTermEq_nat_wf {Γ : Ctx} (hΓ : SemCtxWf Γ) :
    SemTermEq Γ .nat .nat (.ty 0) := by
  rcases hΓ.ctxPer with ⟨R, hR⟩
  exact semTermEq_nat_wf_of_ctxPer hR

private theorem uPi_substQ_left {Γ' Δ : Ctx} {S T : Exp} {σ σ' : Subst} {i : ℕ}
    {R' R_Δ R_ΔS : Env → Env → Prop} {ρ ρ_σ : Env} {A₁ A₂ : D} {R_I : D → D → Prop}
    (hΓ' : CtxPer Γ' Γ' R') (hΔ : CtxPer Δ Δ R_Δ) (hΔS : CtxPer (S :: Δ) (S :: Δ) R_ΔS)
    (hσσ' : SemSubstEq Γ' σ σ' Δ)
    (hS : SemTermEq Δ S S (.ty i)) (hT : SemTermEq (S :: Δ) T T (.ty i))
    (hρ : R' ρ ρ) (hσ : EvalSubst σ ρ ρ_σ)
    (hA₁ : Eval (S.subst σ) ρ A₁) (hUA : UnivPer i A₁ A₂ R_I) :
    ∃ R_Pi : D → D → Prop,
      UnivPer i (.pi A₁ (T.subst (substQ σ)) ρ) (.pi A₂ T ρ_σ) R_Pi := by
  have hPerI : IsPer R_I := hUA.isPer
  have hq : SemSubstEq (S.subst σ :: Γ') (substQ σ) (substQ σ) (S :: Δ) :=
    semSubstEq_q hσσ'.self_left hS
  rcases CtxPer.ext_subst_of_semTermEq hΓ' hσσ'.self_left hS with ⟨R_Γ'S, hΓ'S⟩
  rcases UnivPer.uPi_of_exists (T := T.subst (substQ σ)) (T' := T) (ρ := ρ) (ρ' := ρ_σ) hUA
      (fun {a a'} haa' => by
        have ha : R_I a a := hPerI.self_left haa'
        have h_ext : R_Γ'S (envExt ρ a) (envExt ρ a) :=
          hΓ'S.envExt_mem_of_eval hΓ' hρ hA₁ hUA ha
        rcases hT.ty_unpack hΓ'S hq h_ext with
          ⟨ρ_q, _, B₁, B_q, _, _, R_B, hEvq, _, hB₁, hB_q, _, _, hRelB⟩
        rcases semSubstEq_q_envExt_rel hΓ' hΔ hΔS hσσ' hS hρ hσ hA₁ hUA haa' with
          ⟨ρ_q1, hEvq1, hRel_q1⟩
        cases hEvq.det hEvq1
        rcases hT.ty_inst_id hΔS hRel_q1 with ⟨B_q1, B₂, R_B1, hB_q1, hB₂, hUB1⟩
        cases hB_q.det hB_q1
        exact ⟨B₁, B₂, R_B, hB₁, hB₂, hRelB.r12.trans hUB1⟩) with
    ⟨R_Pi, hPi, _⟩
  exact ⟨R_Pi, hPi⟩

/-- Semantic dependent function type formation and congruence rule:
if `Γ ⊨ S ≈ S' : Ty_i` and `Γ, x : S ⊨ T ≈ T' : Ty_i`,
then `Γ ⊨ Π(x:S). T ≈ Π(x:S'). T' : Ty_i`. -/
theorem semTermEq_pi_wf {Γ : Ctx} {S S' T T' : Exp} {i : ℕ}
    (hS : SemTermEq Γ S S' (.ty i))
    (hT : SemTermEq (S :: Γ) T T' (.ty i)) :
    SemTermEq Γ (.pi S T) (.pi S' T') (.ty i) := by
  rcases hS.ctxPer with ⟨R_Γ, hΓ⟩
  rcases hT.ctxPer with ⟨R_ΓS, hΓS⟩
  have hΓS' : CtxPer (S' :: Γ) (S' :: Γ) R_ΓS := hΓS.ext_conv hS
  have hT'_self : SemTermEq (S' :: Γ) T' T' (.ty i) := hT.self_right.ctx_conv hS
  refine SemTermEq.ty_pack hΓ (fun {Γ' R' σ σ' ρ ρ'} hΓ' hσσ' hρρ' => ?_)
  rcases hσσ'.inst_id hΓ' hΓ hρρ' with ⟨ρ_σ, ρ_σ', hσ, hσ', hRel_ρσ⟩
  rcases hS.ty_unpack hΓ' hσσ' hρρ' with
    ⟨ρ_σ1, ρ_σ1', A₁, A₂, A₃, A₄, R_I, hσ1, hσ1', hA₁, hA₂, hA₃, hA₄, hRelA⟩
  cases hσ.det hσ1
  cases hσ'.det hσ1'
  have hPerUI : IsPer (fun X Y => UnivPer i X Y R_I) := isPer_univPer
  rcases uPi_substQ_left hΓ' hΓ hΓS hσσ' hS.self_left hT.self_left
      (hΓ'.isPer.self_left hρρ') hσ hA₁ hRelA.r12 with
    ⟨R_Pi12, hPi12⟩
  rcases UnivPer.uPi_of_exists (T := T) (T' := T') (ρ := ρ_σ) (ρ' := ρ_σ') hRelA.r23
      (fun {a a'} haa' =>
        hT.ty_inst_id hΓS (hΓS.envExt_mem_of_eval hΓ hRel_ρσ hA₂ hRelA.r23 haa')) with
    ⟨R_Pi23, hPi23, _⟩
  rcases uPi_substQ_left hΓ' hΓ hΓS' hσσ'.symm hS.self_right hT'_self
      (hΓ'.isPer.self_right hρρ') hσ' hA₄ (hRelA.r43 hPerUI) with
    ⟨R_Pi43, hPi43⟩
  have hEq12_23 : RelEquiv R_Pi23 R_Pi12 := UnivPer.functional hPi23 hPi12.symm
  have hPi23' : UnivPer i (.pi A₂ T ρ_σ) (.pi A₃ T' ρ_σ') R_Pi12 :=
    hPi23.relEquiv_right hEq12_23
  have hEq23_43 : RelEquiv R_Pi43 R_Pi12 := UnivPer.functional hPi43.symm hPi23'.symm
  have hPi34' : UnivPer i (.pi A₃ T' ρ_σ') (.pi A₄ (T'.subst (substQ σ')) ρ') R_Pi12 :=
    hPi43.symm.relEquiv_right hEq23_43
  refine ⟨ρ_σ, ρ_σ',
    .pi A₁ (T.subst (substQ σ)) ρ, .pi A₂ T ρ_σ,
    .pi A₃ T' ρ_σ', .pi A₄ (T'.subst (substQ σ')) ρ',
    R_Pi12, hσ, hσ',
    ?_, Eval.pi T hA₂, Eval.pi T' hA₃, ?_, relFour_iff.mpr ⟨hPi12, hPi23', hPi34'⟩⟩
  · simpa [Exp.subst_pi] using Eval.pi (T.subst (substQ σ)) hA₁
  · simpa [Exp.subst_pi] using Eval.pi (T'.subst (substQ σ')) hA₄

/-! ## Section 6.14: Semantic Variable Rule -/

/-- Semantic variable rule:
if `⊨ Γ` and `x : T ∈ Γ`, then `Γ ⊨ x ≈ x : T`. -/
theorem semTermEq_var {Γ : Ctx} {x : ℕ} {T : Exp}
    (hΓ : SemCtxWf Γ) (hx : CtxLookup x T Γ) :
    SemTermEq Γ (.var x) (.var x) T := by
  induction hx with
  | here Δ S =>
    cases hΓ with
    | @ext _ _ i R_Γ hΔ hExt hS =>
      refine semTermEq_iff.mpr ⟨i, semTermEqAt_iff.mpr
        ⟨R_Γ, hExt, fun {Γ' R' σ σ' ρ ρ'} hΓ' hσσ' hρρ' => ?_⟩⟩
      rcases hσσ'.inst_id hΓ' hExt hρρ' with ⟨ρ_σ, ρ_σ', hσ, hσ', hRel_ρσ⟩
      have h_shift_sub : SemSubstEq (S :: Δ) (wkToSubst wkShift) (wkToSubst wkShift) Δ :=
        semSubstEq_shift hExt
      have h_comp_sub :
          SemSubstEq Γ' (substComp (wkToSubst wkShift) σ) (substComp (wkToSubst wkShift) σ') Δ :=
        hσσ'.comp_shift
      rcases hS.ty_unpack hΓ' h_comp_sub hρρ' with
        ⟨τ₁, τ₂, A₁, B₂, B₃, A₄, R_1, hτ1, hτ2, hA₁, hB₂, _, hA₄, hRel1⟩
      cases hτ1.det (evalSubst_shift_comp hσ)
      cases hτ2.det (evalSubst_shift_comp hσ')
      rw [← S.wk_subst wkShift σ] at hA₁
      rw [← S.wk_subst wkShift σ'] at hA₄
      rcases hS.ty_unpack hExt h_shift_sub hRel_ρσ with
        ⟨υ₁, υ₂, A₂, C₂, C₃, A₃, R_2, hυ1, hυ2, hA₂, hC₂, _, hA₃, hRel2⟩
      cases hυ1.det (evalSubst_wkToSubst wkShift ρ_σ)
      cases hυ2.det (evalSubst_wkToSubst wkShift ρ_σ')
      rw [← S.wk_eq_subst_wkToSubst wkShift] at hA₂ hA₃
      rw [evalWk_shift] at hC₂
      cases hB₂.det hC₂
      have hPerU1 : IsPer (fun X Y => UnivPer i X Y R_1) := isPer_univPer
      have hEq12 : RelEquiv R_2 R_1 := UnivPer.functional hRel2.r12.symm hRel1.r23
      have hRel2' : RelFour (fun X Y => UnivPer i X Y R_1) A₂ B₂ C₃ A₃ :=
        hRel2.univPer_relEquiv hEq12
      have hA12 : UnivPer i A₁ A₂ R_1 := hRel1.r12.trans (hRel2'.r21 hPerU1)
      have hA23 : UnivPer i A₂ A₃ R_1 := hRel2'.r14 hPerU1
      have hA34 : UnivPer i A₃ A₄ R_1 :=
        hPerU1.trans (hPerU1.symm hA23) (hPerU1.trans (hPerU1.symm hA12) (hRel1.r14 hPerU1))
      have h0 : R_1 (ρ_σ 0) (ρ_σ' 0) :=
        hExt.ext_mem_head hRel_ρσ hB₂ hRel1.r23
      have hPer1 : IsPer R_1 := hRel1.r12.isPer
      exact ⟨ρ_σ, ρ_σ', A₁, A₂, A₃, A₄, ρ_σ 0, ρ_σ 0, ρ_σ' 0, ρ_σ' 0, R_1,
        hσ, hσ', hA₁, hA₂, hA₃, hA₄, relFour_iff.mpr ⟨hA12, hA23, hA34⟩,
        hσ.eval 0, Eval.var 0 ρ_σ, Eval.var 0 ρ_σ', hσ'.eval 0,
        relFour_iff.mpr ⟨hPer1.self_left h0, h0, hPer1.self_right h0⟩⟩
  | @there y S Δ U hy ih =>
    cases hΓ with
    | @ext _ _ j R_Γ hΔ hExt _ =>
      rcases semTermEq_iff.mp (ih hΔ) with ⟨i, hi_at⟩
      rcases semTermEqAt_iff.mp hi_at with ⟨_, _, hBody⟩
      refine semTermEq_iff.mpr ⟨i, semTermEqAt_iff.mpr
        ⟨R_Γ, hExt, fun {Γ' R' σ σ' ρ ρ'} hΓ' hσσ' hρρ' => ?_⟩⟩
      rcases hσσ'.inst_id hΓ' hExt hρρ' with ⟨ρ_σ, ρ_σ', hσ, hσ', hRel_ρσ⟩
      have h_shift_sub : SemSubstEq (U :: Δ) (wkToSubst wkShift) (wkToSubst wkShift) Δ :=
        semSubstEq_shift hExt
      have h_comp_sub :
          SemSubstEq Γ' (substComp (wkToSubst wkShift) σ) (substComp (wkToSubst wkShift) σ') Δ :=
        hσσ'.comp_shift
      rcases hBody hΓ' h_comp_sub hρρ' with
        ⟨τ₁, τ₂, A₁, B₂, B₃, A₄, a₁, b₂, b₃, a₄, R_1,
          hτ1, hτ2, hA₁, hB₂, _, hA₄, hRelA1, ha₁, hb₂, _, ha₄, hRela1⟩
      cases hτ1.det (evalSubst_shift_comp hσ)
      cases hτ2.det (evalSubst_shift_comp hσ')
      rw [← S.wk_subst wkShift σ] at hA₁
      rw [← S.wk_subst wkShift σ'] at hA₄
      rcases hBody hExt h_shift_sub hRel_ρσ with
        ⟨υ₁, υ₂, A₂, C₂, C₃, A₃, a₂, c₂, c₃, a₃, R_2,
          hυ1, hυ2, hA₂, hC₂, _, hA₃, hRelA2, ha₂, hc₂, _, ha₃, hRela2⟩
      cases hυ1.det (evalSubst_wkToSubst wkShift ρ_σ)
      cases hυ2.det (evalSubst_wkToSubst wkShift ρ_σ')
      rw [← S.wk_eq_subst_wkToSubst wkShift] at hA₂ hA₃
      rw [evalWk_shift] at hC₂ hc₂
      cases hB₂.det hC₂
      cases hb₂.det hc₂
      have hPerU1 : IsPer (fun X Y => UnivPer i X Y R_1) := isPer_univPer
      have hEq12 : RelEquiv R_2 R_1 := UnivPer.functional hRelA2.r12.symm hRelA1.r23
      have hRelA2' : RelFour (fun X Y => UnivPer i X Y R_1) A₂ B₂ C₃ A₃ :=
        hRelA2.univPer_relEquiv hEq12
      have hRela2' : RelFour R_1 a₂ b₂ c₃ a₃ := hRela2.of_relEquiv hEq12
      have hA12 : UnivPer i A₁ A₂ R_1 := hRelA1.r12.trans (hRelA2'.r21 hPerU1)
      have hA23 : UnivPer i A₂ A₃ R_1 := hRelA2'.r14 hPerU1
      have hA34 : UnivPer i A₃ A₄ R_1 :=
        hPerU1.trans (hPerU1.symm hA23) (hPerU1.trans (hPerU1.symm hA12) (hRelA1.r14 hPerU1))
      have hPer1 : IsPer R_1 := hRelA1.r12.isPer
      have ha12 : R_1 a₁ a₂ := hPer1.trans hRela1.r12 (hRela2'.r21 hPer1)
      have ha23 : R_1 a₂ a₃ := hRela2'.r14 hPer1
      have ha34 : R_1 a₃ a₄ :=
        hPer1.trans (hPer1.symm ha23) (hPer1.trans (hPer1.symm ha12) (hRela1.r14 hPer1))
      have ha₂' : Eval (.var (y + 1)) ρ_σ a₂ := by
        cases ha₂
        exact Eval.var (y + 1) ρ_σ
      have ha₃' : Eval (.var (y + 1)) ρ_σ' a₃ := by
        cases ha₃
        exact Eval.var (y + 1) ρ_σ'
      exact ⟨ρ_σ, ρ_σ', A₁, A₂, A₃, A₄, a₁, a₂, a₃, a₄, R_1,
        hσ, hσ', hA₁, hA₂, hA₃, hA₄, relFour_iff.mpr ⟨hA12, hA23, hA34⟩,
        ha₁, ha₂', ha₃', ha₄, relFour_iff.mpr ⟨ha12, ha23, ha34⟩⟩

/-- Semantic variable lookup at a fixed semantic instantiation:
given `⊨ Γ`, `x : T ∈ Γ`, `Γ' ≈ Γ' ↘ R'`, `Γ' ⊨ σ ≈ σ' : Γ`, and `ρ ≈ ρ' ∈ R'`, the four
evaluations of `T` and `x` are related in `UnivPer i` and the governing PER `R_T`. -/
theorem semTermEq_var_lookup {Γ Γ' : Ctx} {x : ℕ} {T : Exp}
    {R' : Env → Env → Prop} {σ σ' : Subst} {ρ ρ' : Env}
    (hΓ : SemCtxWf Γ) (hx : CtxLookup x T Γ)
    (hΓ' : CtxPer Γ' Γ' R') (hσσ' : SemSubstEq Γ' σ σ' Γ) (hρρ' : R' ρ ρ') :
    ∃ i : ℕ, ∃ ρ_σ ρ_σ' : Env, ∃ A₁ A₂ A₃ A₄ a₁ a₂ a₃ a₄ : D, ∃ R_T : D → D → Prop,
      EvalSubst σ ρ ρ_σ ∧ EvalSubst σ' ρ' ρ_σ' ∧
      Eval (T.subst σ) ρ A₁ ∧ Eval T ρ_σ A₂ ∧
      Eval T ρ_σ' A₃ ∧ Eval (T.subst σ') ρ' A₄ ∧
      RelFour (fun X Y => UnivPer i X Y R_T) A₁ A₂ A₃ A₄ ∧
      Eval ((Exp.var x).subst σ) ρ a₁ ∧ Eval (.var x) ρ_σ a₂ ∧
      Eval (.var x) ρ_σ' a₃ ∧ Eval ((Exp.var x).subst σ') ρ' a₄ ∧
      RelFour R_T a₁ a₂ a₃ a₄ := by
  rcases semTermEq_iff.mp (semTermEq_var hΓ hx) with ⟨i, hi_at⟩
  rcases semTermEqAt_iff.mp hi_at with ⟨_, _, hBody⟩
  exact ⟨i, hBody hΓ' hσσ' hρρ'⟩

end Papers.arxiv_2610_21131
