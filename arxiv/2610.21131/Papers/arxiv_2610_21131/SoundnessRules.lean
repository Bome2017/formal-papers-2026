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
# Non-Recursive Semantic Typing Rules (`sec_sound.tex:2676–3500`)

This module formalizes the non-recursive semantic context and typing rules of Section 7.7 of
Jason Z. S. Hu, *"Normalization by Evaluation with Substitutions as Operations"*
(`arXiv:2610.21131v1`), under standard Lean axioms.

## Main declarations

* `SemTypingAt.ty_extract`, `SemTyping.ty_extract`: extraction of semantic type well-formedness
  `Γ ⊩ T : Ty_i` from semantic term typing `Γ ⊩ t : T`.
* `semCtxGluing_emp`, `semCtxGluing_ext`: semantic context formation rules for the empty context
  and context extension.
* `semTyping_var`: semantic variable lookup rule bridging operational shift weakening `T[⇑]` via
  the PER completeness model.
* `semTyping_u_wf`, `semTyping_u_wf_succ`, `semTyping_n_wf`, `semTyping_pi_wf`: semantic universe,
  natural-number, and dependent-product type formation rules.
* `semTyping_ze`, `semTyping_su`: semantic natural-number introduction rules.
* `semTyping_lam`, `semTyping_lam_of_dom`, `semTyping_app`: semantic `λ`-abstraction and
  application rules.

## Source correspondence

* Section 7.7 (`\label{sec:sound:sem-rules}`, `sec_sound.tex:2676–3500`):
  * `\label{lem:fund-sound-ctx-emp}` (`sec_sound.tex:2676–2683`): `semCtxGluing_emp`.
  * `\label{lem:fund-sound-ctx-ext}` (`sec_sound.tex:2685–2716`): `semCtxGluing_ext`.
  * `\label{lem:fund-sound-var}` (`sec_sound.tex:2718–2865`): `semTyping_var`.
  * `\label{lem:fund-sound-u-wf}` (`sec_sound.tex:2867–2905`): `semTyping_u_wf`,
    `semTyping_u_wf_succ`.
  * `\label{lem:fund-sound-n-wf}` (`sec_sound.tex:2907–2941`): `semTyping_n_wf`.
  * `\label{lem:fund-sound-pi-wf}` (`sec_sound.tex:2943–3109`): `semTyping_pi_wf`.
  * `\label{lem:fund-sound-ze}` (`sec_sound.tex:3111–3141`): `semTyping_ze`.
  * `\label{lem:fund-sound-su}` (`sec_sound.tex:3143–3174`): `semTyping_su`.
  * `\label{lem:fund-sound-lam}` (`sec_sound.tex:3176–3345`): `semTyping_lam`,
    `semTyping_lam_of_dom`.
  * `\label{lem:fund-sound-app}` (`sec_sound.tex:3347–3499`): `semTyping_app`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_21131

/-! ## Type Extraction and Internal Gluing-to-PER Bridging Helpers -/

/-- Extracts semantic type well-formedness `Γ ⊩ T : Ty_i` from level-indexed semantic typing
`SemTypingAt i Γ t T`. -/
theorem SemTypingAt.ty_extract {i : ℕ} {Γ : Ctx} {t T : Exp}
    (h : SemTypingAt i Γ t T) :
    SemTyping Γ T (.ty i) := by
  rcases semTypingAt_iff.mp h with ⟨Sb, hΓ, hBody⟩
  refine SemTyping.ty_pack hΓ (fun hSb => ?_)
  rcases hBody hSb with ⟨a, _, P, El, hEvT, _, hGa, hPT, _⟩
  exact ⟨a, P, El, hEvT, hGa, hPT⟩

/-- Extracts existential semantic type well-formedness `∃ i, Γ ⊩ T : Ty_i` from `Γ ⊩ t : T`. -/
theorem SemTyping.ty_extract {Γ : Ctx} {t T : Exp}
    (h : SemTyping Γ t T) :
    ∃ i : ℕ, SemTyping Γ T (.ty i) := by
  rcases semTyping_iff.mp h with ⟨i, hi⟩
  exact ⟨i, hi.ty_extract⟩

/-- Produces a context PER `Γ ≈ Γ ↘ R_Γ` witnessing self-relatedness `R_Γ ρ ρ` from `Γ ↘ Sb` and
`Sb Δ σ ρ`. -/
private theorem ctxGluing_exists_per {Γ Δ : Ctx} {Sb : SbPred} {σ : Subst} {ρ : Env}
    (hΓ : CtxGluing Γ Sb) (hSb : Sb Δ σ ρ) :
    ∃ R_Γ : Env → Env → Prop, CtxPer Γ Γ R_Γ ∧ R_Γ ρ ρ := by
  rcases hΓ.ctxWf.semCtxWf.ctxPer with ⟨R_Γ, hPer⟩
  exact ⟨R_Γ, hPer, hΓ.env_in_per hPer hSb⟩

/-- Bridges evaluation of a shifted syntactic type `S'[⇑]` in `ρ` to evaluation of `S'` in
`envDrop ρ`, transporting the gluing predicates `(P, El)` across `𝒰_i`-equivalence. -/
private theorem eval_wkShift_gluing {Γ₀ Δ : Ctx} {T S' : Exp} {i : ℕ}
    {Sb : SbPred} {σ : Subst} {ρ : Env} {b : D} {P : TyPred} {El : TmPred}
    (hΓExt : CtxGluing (T :: Γ₀) Sb) (hSb : Sb Δ σ ρ)
    (hS'Ty : Typing Γ₀ S' (.ty i))
    (hEvDrop : Eval S' (envDrop ρ) b)
    (hGb : UnivGluing i b P El) :
    ∃ aStar : D, Eval (S'.wk wkShift) ρ aStar ∧ UnivGluing i aStar P El := by
  rcases ctxGluing_exists_per hΓExt hSb with ⟨R_Γ, hPerΓ, hρρ⟩
  have hSemShift : SemSubstEq (T :: Γ₀) (wkToSubst wkShift) (wkToSubst wkShift) Γ₀ :=
    semSubstEq_shift hPerΓ
  rcases hS'Ty.semTermEq.ty_unpack hPerΓ hSemShift hρρ with
    ⟨ρ_σ, _, aStar, b₂, _, _, R_S, hEvσ, _, hEvA₁, hEvA₂, _, _, hRelA⟩
  cases hEvσ.det (evalSubst_wkToSubst wkShift ρ)
  rw [evalWk_shift] at hEvA₂
  cases hEvDrop.det hEvA₂
  rw [← S'.wk_eq_subst_wkToSubst wkShift] at hEvA₁
  exact ⟨aStar, hEvA₁, UnivGluing.of_univPer hRelA.r12.symm hGb⟩

/-- Transports an extended substitution `(τ, s'/x)` and extended environment `(ρ, b'/x)` into any
glued predicate `Sb'` for `(S₁ :: Γ) ↘ Sb'`, reconciling head universe levels via
`UnivGluing.transfer_level`. -/
private theorem ctxGluing_ext_mem {Γ Δ' : Ctx} {S₁ s' : Exp} {j : ℕ}
    {Sb Sb' : SbPred} {τ : Subst} {ρ : Env} {a_I b' : D} {P_I : TyPred} {El_I : TmPred}
    (hΓ : CtxGluing Γ Sb) (hExt : CtxGluing (S₁ :: Γ) Sb')
    (hSbτ : Sb Δ' τ ρ) (hEvS₁ : Eval S₁ ρ a_I)
    (hGaI : UnivGluing j a_I P_I El_I) (hs' : El_I Δ' s' (S₁.subst τ) b') :
    Sb' Δ' (substExt τ s') (envExt ρ b') := by
  cases hExt with
  | @ext _ _ i₀ Sb_T _ hΓ₀ hS₁Ty₀ hUniv₀ hEq₀ =>
    have hSb_T : Sb_T Δ' τ ρ := (hΓ.functional hΓ₀).mp hSbτ
    rcases hUniv₀ hSb_T with ⟨a₀, P₀, El₀, hEv₀, hGa₀, hPS₀⟩
    cases hEvS₁.det hEv₀
    have hEl₀ : El₀ Δ' s' (S₁.subst τ) b' := hGa₀.transfer_level hGaI hPS₀ hs'
    have hSubExt : SubstTyping Δ' (substExt τ s') (S₁ :: Γ) :=
      substTyping_ext (hΓ.substTyping hSbτ) hS₁Ty₀ (hGa₀.trm_escape hEl₀).1
    refine hEq₀.mpr (ctxConsPred_iff.mpr ⟨hSubExt, ?_, a_I, P₀, El₀, ?_, hGa₀, ?_, ?_⟩)
    · simpa only [substComp_shift_ext, envDrop_envExt] using hSb_T
    · simpa only [envDrop_envExt] using hEvS₁
    · simpa only [substComp_shift_ext] using hPS₀
    · simpa only [substExt_zero, substComp_shift_ext, envExt_zero] using hEl₀

/-! ## Semantic Context Rules -/

/-- Semantic empty-context rule: `⊩ ·`. -/
theorem semCtxGluing_emp : SemCtxGluing [] :=
  semCtxGluing_iff.mpr ⟨fun Δ σ _ => SubstTyping Δ σ [], CtxGluing.emp (SbPredEquiv.refl _)⟩

/-- Semantic context-extension rule: if `⊩ Γ` and `Γ ⊩ S : Ty_i`, then `⊩ Γ, x : S`. -/
theorem semCtxGluing_ext {Γ : Ctx} {S : Exp} {i : ℕ}
    (hΓ : SemCtxGluing Γ) (hS : SemTyping Γ S (.ty i)) :
    SemCtxGluing (S :: Γ) := by
  rcases semCtxGluing_iff.mp hΓ with ⟨Sb_T, hΓSb⟩
  exact semCtxGluing_iff.mpr ⟨CtxConsPred i Γ S Sb_T,
    CtxGluing.ext hΓSb hS.typing_escape (fun hSb_T => hS.ty_unpack hΓSb hSb_T)
      (SbPredEquiv.refl _)⟩

/-! ## Semantic Variable Rule -/

/-- Semantic variable lookup rule: if `⊩ Γ` and `x : S ∈ Γ`, then `Γ ⊩ x : S`. -/
theorem semTyping_var {Γ : Ctx} {x : ℕ} {S : Exp}
    (hΓ : SemCtxGluing Γ) (hx : CtxLookup x S Γ) :
    SemTyping Γ (.var x) S := by
  induction hx with
  | here Γ₀ T =>
    rcases semCtxGluing_iff.mp hΓ with ⟨Sb, hΓSb⟩
    cases hΓSb with
    | @ext _ _ i Sb_T _ hΓ₀ hTTy hUniv hEq =>
      have hΓExt : CtxGluing (T :: Γ₀) Sb := CtxGluing.ext hΓ₀ hTTy hUniv hEq
      refine semTyping_iff.mpr ⟨i, semTypingAt_iff.mpr ⟨Sb, hΓExt, fun {Δ σ ρ} hSb => ?_⟩⟩
      rcases ctxConsPred_iff.mp (hEq.mp hSb) with ⟨_, _, a, P, El, hEvT, hGa, hPT, hEl0⟩
      rcases eval_wkShift_gluing hΓExt hSb hTTy hEvT hGa with ⟨aStar, hEvTShift, hGaStar⟩
      refine ⟨aStar, ρ 0, P, El, hEvTShift, Eval.var 0 ρ, hGaStar, ?_, ?_⟩
      · rwa [T.wk_subst wkShift σ]
      · rwa [Exp.subst_var, T.wk_subst wkShift σ]
  | there T _ ih =>
    rename_i y S' Γ₀ hy
    rcases semCtxGluing_iff.mp hΓ with ⟨Sb, hΓSb⟩
    cases hΓSb with
    | @ext _ _ _ Sb_T _ hΓ₀ hTTy hUniv hEq =>
      have hΓExt : CtxGluing (T :: Γ₀) Sb := CtxGluing.ext hΓ₀ hTTy hUniv hEq
      rcases semTyping_iff.mp (ih (semCtxGluing_iff.mpr ⟨Sb_T, hΓ₀⟩)) with ⟨i, hi⟩
      have hS'Ty : Typing Γ₀ S' (.ty i) := hi.ty_extract.typing_escape
      refine semTyping_iff.mpr ⟨i, semTypingAt_iff.mpr ⟨Sb, hΓExt, fun {Δ σ ρ} hSb => ?_⟩⟩
      rcases ctxConsPred_iff.mp (hEq.mp hSb) with ⟨_, hTail, _⟩
      rcases hi.inst hΓ₀ hTail with ⟨b, vy, P', El', hEvS', hEvy, hGb, hPS', hEly⟩
      cases hEvy.det (Eval.var y (envDrop ρ))
      rcases eval_wkShift_gluing hΓExt hSb hS'Ty hEvS' hGb with ⟨aStar, hEvS'Shift, hGaStar⟩
      refine ⟨aStar, ρ (y + 1), P', El', hEvS'Shift, Eval.var (y + 1) ρ, hGaStar, ?_, ?_⟩
      · rwa [S'.wk_subst wkShift σ]
      · rwa [S'.wk_subst wkShift σ]

/-! ## Semantic Type Formation Rules -/

/-- Semantic universe formation rule: if `⊩ Γ` and `j < i`, then `Γ ⊩ Ty_j : Ty_i`. -/
theorem semTyping_u_wf {Γ : Ctx} {j i : ℕ}
    (hΓ : SemCtxGluing Γ) (hji : j < i) :
    SemTyping Γ (.ty j) (.ty i) := by
  rcases semCtxGluing_iff.mp hΓ with ⟨Sb, hΓSb⟩
  refine SemTyping.ty_pack hΓSb (fun {Δ σ ρ} hSb => ?_)
  have hΔWf : CtxWf Δ := (hΓSb.substTyping hSb).ctxWf_left
  have hEq : TermEq Δ (.ty j) (.ty j) (.ty i) :=
    TermEq.tmSubsump (Typing.uWf i hΔWf) (TermEq.uCong j hΔWf)
      (Subtyping.subUniv hΔWf (Nat.succ_le_of_lt hji))
  refine ⟨.u j, UnivTypePred i j, UnivTermPred i j, Eval.u j ρ,
    UnivGluing.gUniv hji (TyPredEquiv.refl _) (TmPredEquiv.refl _), ?_⟩
  simpa only [Exp.subst_ty, univTypePred_iff] using hEq

/-- Successor-universe specialization of `semTyping_u_wf`: if `⊩ Γ`, then
`Γ ⊩ Ty_i : Ty_{i + 1}`. -/
theorem semTyping_u_wf_succ {Γ : Ctx} (i : ℕ) (hΓ : SemCtxGluing Γ) :
    SemTyping Γ (.ty i) (.ty (i + 1)) :=
  semTyping_u_wf hΓ (Nat.lt_succ_self i)

/-- Semantic natural-number type formation rule: if `⊩ Γ`, then `Γ ⊩ Nat : Ty_i` for every `i`. -/
theorem semTyping_n_wf {Γ : Ctx} (i : ℕ) (hΓ : SemCtxGluing Γ) :
    SemTyping Γ .nat (.ty i) := by
  rcases semCtxGluing_iff.mp hΓ with ⟨Sb, hΓSb⟩
  refine SemTyping.ty_pack hΓSb (fun {Δ σ ρ} hSb => ?_)
  have hΔWf : CtxWf Δ := (hΓSb.substTyping hSb).ctxWf_left
  have hEq : TermEq Δ .nat .nat (.ty i) :=
    TermEq.tmSubsump (Typing.uWf i hΔWf) (TermEq.nCong hΔWf)
      (Subtyping.subUniv hΔWf (Nat.zero_le i))
  refine ⟨.n, NatTypePred i, NatTermPred i, Eval.n ρ,
    UnivGluing.gNat (TyPredEquiv.refl _) (TmPredEquiv.refl _), ?_⟩
  simpa only [Exp.subst_nat, natTypePred_iff] using hEq

/-- Pointwise `Π`-type gluing construction shared by `semTyping_pi_wf` and `semTyping_lam`. -/
private theorem pi_gluing_at {Γ Δ : Ctx} {S₁ S₂ : Exp} {i : ℕ}
    {Sb Sb' : SbPred} {σ : Subst} {ρ : Env}
    {a_I : D} {P_I : TyPred} {El_I : TmPred}
    (hS₂ : SemTyping (S₁ :: Γ) S₂ (.ty i))
    (hΓ : CtxGluing Γ Sb) (hExt : CtxGluing (S₁ :: Γ) Sb')
    (hPiTy : Typing Γ (.pi S₁ S₂) (.ty i))
    (hSb : Sb Δ σ ρ)
    (hEvS₁ : Eval S₁ ρ a_I)
    (hGaI : UnivGluing i a_I P_I El_I)
    (hPS₁ : P_I Δ (S₁.subst σ)) :
    ∃ (R_I R : D → D → Prop)
      (P_O : ∀ {b : D}, R_I b b → TyPred)
      (El_O : ∀ {b : D}, R_I b b → TmPred),
      UnivPer i a_I a_I R_I ∧
      UnivPer i (.pi a_I S₂ ρ) (.pi a_I S₂ ρ) R ∧
      (∀ {b : D} (hb : R_I b b) {c : D},
        Eval S₂ (envExt ρ b) c → UnivGluing i c (P_O hb) (El_O hb)) ∧
      UnivGluing i (.pi a_I S₂ ρ)
        (PiTypePred i R_I P_I El_I P_O)
        (PiTermPred i R R_I P_I El_I P_O El_O) ∧
      TermEq Δ ((Exp.pi S₁ S₂).subst σ) (.pi (S₁.subst σ) (S₂.subst (substQ σ))) (.ty i) ∧
      (∀ {Δ'' : Ctx} {φ' : Wk}, KripkeWk Δ'' φ' Δ → P_I Δ'' ((S₁.subst σ).wk φ')) ∧
      (∀ {Δ'' : Ctx} {φ' : Wk}, KripkeWk Δ'' φ' Δ → ∀ {s' : Exp} {b' : D} (hb' : R_I b' b'),
        El_I Δ'' s' ((S₁.subst σ).wk φ') b' →
        P_O hb' Δ'' ((S₂.subst (substQ σ)).subst (substExt (wkToSubst φ') s'))) := by
  rcases hGaI.implies_per with ⟨R_I, hRI⟩
  rcases ctxGluing_exists_per hΓ hSb with ⟨R_Γ, hPerΓ, hρρ⟩
  rcases hPiTy.semTermEq.ty_inst_id hPerΓ hρρ with ⟨A_pi, A_pi', R, hEvPi1, hEvPi2, hUPi⟩
  cases hEvPi1.det (Eval.pi S₂ hEvS₁)
  cases hEvPi2.det (Eval.pi S₂ hEvS₁)
  have hFib : ∀ {b : D}, R_I b b →
      ∃ (P_c : TyPred) (El_c : TmPred),
        ∀ {c : D}, Eval S₂ (envExt ρ b) c → UnivGluing i c P_c El_c := by
    intro b hb
    rcases hUPi.pi_codomain_eval hRI hb with ⟨c₀, c₀', _, hc₀, hc₀', hUc₀⟩
    cases hc₀.det hc₀'
    rcases hUc₀.exists_gluing with ⟨P_c, El_c, hGc₀⟩
    refine ⟨P_c, El_c, fun {c} hc => ?_⟩
    cases hc.det hc₀
    exact hGc₀
  let P_O : ∀ {b : D}, R_I b b → TyPred := fun {_} hb => Classical.choose (hFib hb)
  let El_O : ∀ {b : D}, R_I b b → TmPred :=
    fun {_} hb => Classical.choose (Classical.choose_spec (hFib hb))
  have hGCod : ∀ {b : D} (hb : R_I b b) {c : D},
      Eval S₂ (envExt ρ b) c → UnivGluing i c (P_O hb) (El_O hb) :=
    fun {_} hb {_} hc => Classical.choose_spec (Classical.choose_spec (hFib hb)) hc
  have hGPi : UnivGluing i (.pi a_I S₂ ρ)
      (PiTypePred i R_I P_I El_I P_O)
      (PiTermPred i R R_I P_I El_I P_O El_O) :=
    UnivGluing.gPi hGaI hRI hGCod hUPi (TyPredEquiv.refl _) (TmPredEquiv.refl _)
  have hEqPi : TermEq Δ ((Exp.pi S₁ S₂).subst σ)
      (.pi (S₁.subst σ) (S₂.subst (substQ σ))) (.ty i) := by
    simpa only [Exp.subst_pi, Exp.subst_ty] using (hPiTy.subst (hΓ.substTyping hSb)).refl
  have hDomK : ∀ {Δ'' : Ctx} {φ' : Wk}, KripkeWk Δ'' φ' Δ → P_I Δ'' ((S₁.subst σ).wk φ') :=
    fun hφ' => hGaI.mono_ty hPS₁ hφ'
  have hCodK : ∀ {Δ'' : Ctx} {φ' : Wk}, KripkeWk Δ'' φ' Δ →
      ∀ {s' : Exp} {b' : D} (hb' : R_I b' b'),
        El_I Δ'' s' ((S₁.subst σ).wk φ') b' →
        P_O hb' Δ'' ((S₂.subst (substQ σ)).subst (substExt (wkToSubst φ') s')) := by
    intro Δ'' φ' hφ' s' b' hb' hs'
    have hSbφ' : Sb Δ'' (substWk σ φ') ρ := hΓ.mono hSb hφ'
    have hs'_subst : El_I Δ'' s' (S₁.subst (substWk σ φ')) b' := by
      rwa [← S₁.subst_wk σ φ']
    have hSbExt : Sb' Δ'' (substExt (substWk σ φ') s') (envExt ρ b') :=
      ctxGluing_ext_mem hΓ hExt hSbφ' hEvS₁ hGaI hs'_subst
    rcases hS₂.ty_unpack hExt hSbExt with ⟨c_b', P_b', El_b', hEvS₂, hGc_b', hPS₂⟩
    have hPO_S₂ : P_O hb' Δ'' (S₂.subst (substExt (substWk σ φ') s')) :=
      (hGc_b'.functional (hGCod hb' hEvS₂)).1.mp hPS₂
    rwa [S₂.subst_substQ_ext_wk σ φ' s']
  exact ⟨R_I, R, P_O, El_O, hRI, hUPi, hGCod, hGPi, hEqPi, hDomK, hCodK⟩

/-- Semantic `Π`-type formation rule: if `Γ ⊩ S₁ : Ty_i` and `Γ, x : S₁ ⊩ S₂ : Ty_i`, then
`Γ ⊩ Π(x : S₁). S₂ : Ty_i`. -/
theorem semTyping_pi_wf {Γ : Ctx} {S₁ S₂ : Exp} {i : ℕ}
    (hS₁ : SemTyping Γ S₁ (.ty i))
    (hS₂ : SemTyping (S₁ :: Γ) S₂ (.ty i)) :
    SemTyping Γ (.pi S₁ S₂) (.ty i) := by
  rcases semCtxGluing_iff.mp hS₁.semCtxGluing with ⟨Sb, hΓ⟩
  rcases semCtxGluing_iff.mp hS₂.semCtxGluing with ⟨Sb', hExt⟩
  have hPiTy : Typing Γ (.pi S₁ S₂) (.ty i) :=
    Typing.piWf hS₁.typing_escape hS₂.typing_escape
  refine SemTyping.ty_pack hΓ (fun {Δ σ ρ} hSb => ?_)
  rcases hS₁.ty_unpack hΓ hSb with ⟨a_I, P_I, El_I, hEvS₁, hGaI, hPS₁⟩
  rcases pi_gluing_at hS₂ hΓ hExt hPiTy hSb hEvS₁ hGaI hPS₁ with
    ⟨R_I, R, P_O, El_O, _, _, _, hGPi, hEqPi, hDomK, hCodK⟩
  exact ⟨.pi a_I S₂ ρ, PiTypePred i R_I P_I El_I P_O, PiTermPred i R R_I P_I El_I P_O El_O,
    Eval.pi S₂ hEvS₁, hGPi, piTypePred_iff.mpr ⟨S₁.subst σ, S₂.subst (substQ σ), hEqPi,
      hDomK, hCodK⟩⟩

/-! ## Semantic `Nat` Introduction Rules -/

/-- Semantic zero introduction rule: if `⊩ Γ`, then `Γ ⊩ ze : Nat`. -/
theorem semTyping_ze {Γ : Ctx} (hΓ : SemCtxGluing Γ) :
    SemTyping Γ .ze .nat := by
  rcases semCtxGluing_iff.mp hΓ with ⟨Sb, hΓSb⟩
  refine semTyping_iff.mpr ⟨0, semTypingAt_iff.mpr ⟨Sb, hΓSb, fun {Δ σ ρ} hSb => ?_⟩⟩
  have hΔWf : CtxWf Δ := (hΓSb.substTyping hSb).ctxWf_left
  refine ⟨.n, .ze, NatTypePred 0, NatTermPred 0, Eval.n ρ, Eval.ze ρ,
    UnivGluing.gNat (TyPredEquiv.refl _) (TmPredEquiv.refl _), ?_, ?_⟩
  · simpa only [Exp.subst_nat, natTypePred_iff] using TermEq.nCong hΔWf
  · simpa only [Exp.subst_ze, Exp.subst_nat, natTermPred_iff, natTypePred_iff] using
      ⟨TermEq.nCong hΔWf, NatValPred.ze (TermEq.zeCong hΔWf)⟩

/-- Semantic successor introduction rule: if `Γ ⊩ t : Nat`, then `Γ ⊩ su(t) : Nat`. -/
theorem semTyping_su {Γ : Ctx} {t : Exp}
    (ht : SemTyping Γ t .nat) :
    SemTyping Γ (.su t) .nat := by
  rcases semTyping_iff.mp ht with ⟨i, hAt⟩
  rcases semTypingAt_iff.mp hAt with ⟨Sb, hΓSb, hBody⟩
  refine semTyping_iff.mpr ⟨i, semTypingAt_iff.mpr ⟨Sb, hΓSb, fun {Δ σ ρ} hSb => ?_⟩⟩
  rcases hBody hSb with ⟨a, b, P, El, hEvNat, hEvt, hGa, _, hElt⟩
  cases hEvNat.det (Eval.n ρ)
  rcases univGluing_nat_iff.mp hGa with ⟨_, hElEq⟩
  have hNatTm : NatTermPred i Δ (t.subst σ) .nat b := by
    simpa only [Exp.subst_nat] using hElEq.mp hElt
  rcases natTermPred_iff.mp hNatTm with ⟨hNatTy, hVal⟩
  have hSuVal : NatValPred Δ .nat ((Exp.su t).subst σ) (.su b) :=
    NatValPred.su hVal (Typing.suI hVal.typing).refl
  refine ⟨.n, .su b, NatTypePred i, NatTermPred i, Eval.n ρ, Eval.su hEvt,
    UnivGluing.gNat (TyPredEquiv.refl _) (TmPredEquiv.refl _), ?_, ?_⟩
  · simpa only [Exp.subst_nat] using hNatTy
  · simpa only [Exp.subst_nat] using natTermPred_iff.mpr ⟨hNatTy, hSuVal⟩

/-! ## Semantic `λ`-Abstraction and Application Rules -/

/-- Semantic `λ`-introduction rule: if `Γ ⊩ S₁ : Ty_i`, `Γ, x : S₁ ⊩ S₂ : Ty_i`, and
`Γ, x : S₁ ⊩ t : S₂`, then `Γ ⊩ λ x. t : Π(x : S₁). S₂`. -/
theorem semTyping_lam {Γ : Ctx} {S₁ S₂ t : Exp} {i : ℕ}
    (hS₁ : SemTyping Γ S₁ (.ty i))
    (hS₂ : SemTyping (S₁ :: Γ) S₂ (.ty i))
    (ht : SemTyping (S₁ :: Γ) t S₂) :
    SemTyping Γ (.lam t) (.pi S₁ S₂) := by
  rcases semTyping_iff.mp ht with ⟨j_t, ht_at⟩
  let m : ℕ := max i j_t
  have hS₁m : SemTyping Γ S₁ (.ty m) := hS₁.ty_cumul (Nat.le_max_left i j_t)
  have hS₂m : SemTyping (S₁ :: Γ) S₂ (.ty m) := hS₂.ty_cumul (Nat.le_max_left i j_t)
  have htm : SemTypingAt m (S₁ :: Γ) t S₂ := ht_at.cumul (Nat.le_max_right i j_t)
  rcases semCtxGluing_iff.mp hS₁m.semCtxGluing with ⟨Sb, hΓ⟩
  rcases semCtxGluing_iff.mp hS₂m.semCtxGluing with ⟨Sb', hExt⟩
  have hS₁Ty : Typing Γ S₁ (.ty m) := hS₁m.typing_escape
  have hS₂Ty : Typing (S₁ :: Γ) S₂ (.ty m) := hS₂m.typing_escape
  have htTy : Typing (S₁ :: Γ) t S₂ := htm.typing_escape
  have hPiTy : Typing Γ (.pi S₁ S₂) (.ty m) := Typing.piWf hS₁Ty hS₂Ty
  have hLamTy : Typing Γ (.lam t) (.pi S₁ S₂) := Typing.lamI hS₁Ty htTy
  refine semTyping_iff.mpr ⟨m, semTypingAt_iff.mpr ⟨Sb, hΓ, fun {Δ σ ρ} hSb => ?_⟩⟩
  rcases hS₁m.ty_unpack hΓ hSb with ⟨a_I, P_I, El_I, hEvS₁, hGaI, hPS₁⟩
  rcases pi_gluing_at hS₂m hΓ hExt hPiTy hSb hEvS₁ hGaI hPS₁ with
    ⟨R_I, R, P_O, El_O, _, hUPi, hGCod, hGPi, hEqPi, hDomK, hCodK⟩
  rcases ctxGluing_exists_per hΓ hSb with ⟨R_Γ, hPerΓ, hρρ⟩
  rcases hLamTy.semTermEq.inst_id hPerΓ hρρ with
    ⟨_, A_lam, _, f₁, f₂, R_lam, hEvPi1, _, hULam, hEvf1, hEvf2, hfRel⟩
  cases hEvPi1.det (Eval.pi S₂ hEvS₁)
  cases hEvf1.det (Eval.lam t ρ)
  cases hEvf2.det (Eval.lam t ρ)
  have hfR : R (.lam t ρ) (.lam t ρ) :=
    ((UnivPer.functional hULam hUPi).iff (.lam t ρ) (.lam t ρ)).mp hfRel
  refine ⟨.pi a_I S₂ ρ, .lam t ρ,
    PiTypePred m R_I P_I El_I P_O,
    PiTermPred m R R_I P_I El_I P_O El_O,
    Eval.pi S₂ hEvS₁, Eval.lam t ρ, hGPi,
    piTypePred_iff.mpr ⟨S₁.subst σ, S₂.subst (substQ σ), hEqPi, hDomK, hCodK⟩,
    piTermPred_iff.mpr ⟨hLamTy.subst (hΓ.substTyping hSb), hfR, S₁.subst σ, S₂.subst (substQ σ),
      hEqPi, hDomK, hCodK, fun {Δ' φ} hφ {s b} hb hs => ?_⟩⟩
  let σ_φ : Subst := substWk σ φ
  let σ_star : Subst := substExt σ_φ s
  have hSbφ : Sb Δ' σ_φ ρ := hΓ.mono hSb hφ
  have hs_subst : El_I Δ' s (S₁.subst σ_φ) b := by rwa [← S₁.subst_wk σ φ]
  have hSbExt : Sb' Δ' σ_star (envExt ρ b) :=
    ctxGluing_ext_mem hΓ hExt hSbφ hEvS₁ hGaI hs_subst
  rcases htm.inst hExt hSbExt with ⟨a', c, P', El', hEvS₂, hEvt, hGa', _, hElt⟩
  have hGCod_b : UnivGluing m a' (P_O hb) (El_O hb) := hGCod hb hEvS₂
  have hElO_t : El_O hb Δ' (t.subst σ_star) (S₂.subst σ_star) c :=
    (hGa'.functional hGCod_b).2.mp hElt
  have hSubφ : SubstTyping Δ' σ_φ Γ := hΓ.substTyping hSbφ
  have hS₁_φ : Typing Δ' (S₁.subst σ_φ) (.ty m) := by
    simpa only [Exp.subst_ty] using hS₁Ty.subst hSubφ
  have hSubQ : SubstTyping (S₁.subst σ_φ :: Δ') (substQ σ_φ) (S₁ :: Γ) :=
    substTyping_q_aux hSubφ hS₁Ty hS₁_φ
  have hS₂_q : Typing (S₁.subst σ_φ :: Δ') (S₂.subst (substQ σ_φ)) (.ty m) := by
    simpa only [Exp.subst_ty] using hS₂Ty.subst hSubQ
  have ht_q : Typing (S₁.subst σ_φ :: Δ') (t.subst (substQ σ_φ)) (S₂.subst (substQ σ_φ)) :=
    htTy.subst hSubQ
  have hs_ty : Typing Δ' s (S₁.subst σ_φ) := (hGaI.trm_escape hs_subst).1
  have hLamId : ((Exp.lam t).subst σ).wk φ = .lam (t.subst (substQ σ_φ)) := by
    rw [Exp.subst_lam, Exp.wk_lam, Exp.subst_wk, ← substQ_substWk]
  have hBeta : TermEq Δ' (.app (((Exp.lam t).subst σ).wk φ) s)
      (t.subst σ_star) (S₂.subst σ_star) := by
    rw [hLamId]
    simpa only [Exp.subst_substQ_substSingle, σ_star] using
      TermEq.piBeta hS₁_φ hS₂_q ht_q hs_ty
  have hElO_app : El_O hb Δ' (.app (((Exp.lam t).subst σ).wk φ) s) (S₂.subst σ_star) c :=
    hGCod_b.respects_tm_eq hElO_t hBeta.tmSym
  refine ⟨c, EvalApp.lam hEvt, ?_⟩
  rwa [S₂.subst_substQ_ext_wk σ φ s]

/-- Two-premise semantic `λ`-introduction rule matching `Typing.lamI`: extracts
`Γ, x : S₁ ⊩ S₂ : Ty_j` from `Γ, x : S₁ ⊩ t : S₂` and aligns universe levels at `max i j`. -/
theorem semTyping_lam_of_dom {Γ : Ctx} {S₁ S₂ t : Exp} {i : ℕ}
    (hS₁ : SemTyping Γ S₁ (.ty i))
    (ht : SemTyping (S₁ :: Γ) t S₂) :
    SemTyping Γ (.lam t) (.pi S₁ S₂) := by
  rcases ht.ty_extract with ⟨j, hS₂⟩
  exact semTyping_lam
    (hS₁.ty_cumul (Nat.le_max_left i j))
    (hS₂.ty_cumul (Nat.le_max_right i j))
    ht

/-- Semantic function-elimination (`λ-E`) rule: if `Γ, x : S₁ ⊩ S₂ : Ty_i`,
`Γ ⊩ r : Π(x : S₁). S₂`, and `Γ ⊩ s : S₁`, then `Γ ⊩ r s : S₂[s/x]`. -/
theorem semTyping_app {Γ : Ctx} {S₁ S₂ r s : Exp} {i : ℕ}
    (hS₂ : SemTyping (S₁ :: Γ) S₂ (.ty i))
    (hr : SemTyping Γ r (.pi S₁ S₂))
    (hs : SemTyping Γ s S₁) :
    SemTyping Γ (.app r s) (S₂.subst (substSingle s)) := by
  rcases semTyping_iff.mp hr with ⟨j_r, hr_at⟩
  rcases semTyping_iff.mp hs with ⟨j_s, hs_at⟩
  let m : ℕ := max i (max j_r j_s)
  have hS₂m : SemTyping (S₁ :: Γ) S₂ (.ty m) := hS₂.ty_cumul (Nat.le_max_left _ _)
  have hrm : SemTypingAt m Γ r (.pi S₁ S₂) :=
    hr_at.cumul (le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
  have hsm : SemTypingAt m Γ s S₁ :=
    hs_at.cumul (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  rcases semCtxGluing_iff.mp hrm.semCtxGluing with ⟨Sb, hΓ⟩
  rcases semCtxGluing_iff.mp hS₂m.semCtxGluing with ⟨Sb', hExt⟩
  have hS₁Ty : Typing Γ S₁ (.ty m) := hsm.ty_extract.typing_escape
  have hS₂Ty : Typing (S₁ :: Γ) S₂ (.ty m) := hS₂m.typing_escape
  have hsTy : Typing Γ s S₁ := hsm.typing_escape
  have hSemS₂ : SemTermEq (S₁ :: Γ) S₂ S₂ (.ty m) := hS₂Ty.semTermEq
  have hSemSingle : SemSubstEq Γ (substSingle s) (substSingle s) (S₁ :: Γ) :=
    hS₁Ty.semSubstEq_single hsTy
  refine semTyping_iff.mpr ⟨m, semTypingAt_iff.mpr ⟨Sb, hΓ, fun {Δ σ ρ} hSb => ?_⟩⟩
  have hΔWf : CtxWf Δ := (hΓ.substTyping hSb).ctxWf_left
  have hId : KripkeWk Δ wkId Δ := KripkeWk.id hΔWf
  rcases hrm.inst hΓ hSb with ⟨a_pi, f, P_pi, El_pi, hEvPi, hEvr, hGPi, _, hElr⟩
  cases hEvPi with
  | pi _ hEvS₁ =>
    rcases hGPi.pi_inv with ⟨R_I, R, P_I, El_I, P_O, El_O, hGaI, hRI, hGCod, _, _, hElPiEq⟩
    rcases hsm.inst hΓ hSb with ⟨a_s, b, P_s, El_s, hEvS₁', hEvs, hGas, hPS₁_s, hEls⟩
    cases hEvS₁.det hEvS₁'
    rcases hGas.functional hGaI with ⟨hEqPI, hEqElI⟩
    have hPS₁_I : P_I Δ (S₁.subst σ) := hEqPI.mp hPS₁_s
    have hEls_I : El_I Δ (s.subst σ) (S₁.subst σ) b := hEqElI.mp hEls
    have hb : R_I b b := hGaI.tm_implies_per hRI hEls_I
    let σ_star : Subst := substExt σ (s.subst σ)
    have hSbExt : Sb' Δ σ_star (envExt ρ b) :=
      ctxGluing_ext_mem hΓ hExt hSb hEvS₁ hGaI hEls_I
    rcases hS₂m.ty_unpack hExt hSbExt with ⟨a_2, P_2, El_2, hEvS₂, hGa2, hPS₂_star⟩
    rcases piTermPred_iff.mp (hElPiEq.mp hElr) with ⟨_, _, S₁₀, S₂₀, _, hDom₀, hCodP₀, hApp₀⟩
    have hPS₁₀ : P_I Δ S₁₀ := by simpa only [Exp.wk_id] using hDom₀ hId
    have hEqDom : TermEq Δ (S₁.subst σ) S₁₀ (.ty m) := hGaI.type_unique_eq hPS₁_I hPS₁₀
    have hs_0 : El_I Δ (s.subst σ) (S₁₀.wk wkId) b := by
      simpa only [Exp.wk_id] using hGaI.respects_tm_ty_eq hEls_I hEqDom
    rcases hApp₀ hId hb hs_0 with ⟨c, hApp_fb, hElc₀⟩
    have hPO_0 : P_O hb Δ (S₂₀.subst (substExt (wkToSubst wkId) (s.subst σ))) :=
      hCodP₀ hId hb hs_0
    rcases (hGCod hb hEvS₂).functional hGa2 with ⟨hEqPO, hEqElO⟩
    have hP2_0 : P_2 Δ (S₂₀.subst (substExt (wkToSubst wkId) (s.subst σ))) :=
      hEqPO.mp hPO_0
    have hEl2_0 : El_2 Δ ((Exp.app r s).subst σ)
        (S₂₀.subst (substExt (wkToSubst wkId) (s.subst σ))) c := by
      have hRaw := hEqElO.mp hElc₀
      simpa only [Exp.wk_id, Exp.subst_app] using hRaw
    have hEqCod : TermEq Δ (S₂₀.subst (substExt (wkToSubst wkId) (s.subst σ)))
        (S₂.subst σ_star) (.ty m) :=
      hGa2.type_unique_eq hP2_0 hPS₂_star
    have hEl2_star : El_2 Δ ((Exp.app r s).subst σ) (S₂.subst σ_star) c :=
      hGa2.respects_tm_ty_eq hEl2_0 hEqCod
    have hTypeRw : S₂.subst σ_star = (S₂.subst (substSingle s)).subst σ := by
      rw [← S₂.subst_substQ_substSingle σ (s.subst σ), S₂.subst_ext_comm σ s]
    rcases ctxGluing_exists_per hΓ hSb with ⟨R_Γ, hPerΓ, hρρ⟩
    rcases hSemS₂.ty_unpack hPerΓ hSemSingle hρρ with
      ⟨ρ_1, _, a_2', a_2_mid, _, _, _, hEvSub1, _, hEvS₂Sub, hEvS₂Mid, _, _, hRelA₂⟩
    cases hEvSub1.det (evalSubst_single hEvs)
    cases hEvS₂.det hEvS₂Mid
    have hGa2' : UnivGluing m a_2' P_2 El_2 := UnivGluing.of_univPer hRelA₂.r12.symm hGa2
    refine ⟨a_2', c, P_2, El_2, hEvS₂Sub, Eval.app hEvr hEvs hApp_fb, hGa2', ?_, ?_⟩
    · rwa [← hTypeRw]
    · rwa [← hTypeRw]

end Papers.arxiv_2610_21131
