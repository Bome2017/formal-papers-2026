module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herman Geuvers, "Non-Derivability Results
   in Polymorphic Dependent Type Theory", arXiv:2603.04014 (v1), https://arxiv.org/abs/2603.04014,
   DOI: https://doi.org/10.4204/EPTCS.441.9. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_04014.BoolStreams
public import Papers.arxiv_2603_04014.Quotients
public import Papers.arxiv_2603_04014.PolysetSemantics

/-!
# Non-Derivability Results in $\lambda P2$

This module formalizes Section 4 and the strong-quotient $\widehat{\mathsf{cls}}\, y = y$
derivation from Section 2.2 of Herman Geuvers, *Non-Derivability Results in Polymorphic Dependent
Type Theory* (`arXiv:2603.04014`, v1; EPTCS 441, 2026, pp. 148–165), under standard Lean axioms.

All declarations reside in `namespace Papers.arxiv_2603_04014.LambdaP2`.

## Main declarations

* `LambdaP2.IsValid`, `LambdaP2.HasType.isValid_of_inhabited`: semantic validity of a type in a
  polyset model (Section 4, Definition 4.1).
* `LambdaP2.evalType_leibnizEq`, `LambdaP2.isValid_leibnizEq_iff`,
  `LambdaP2.evalTerm_eq_of_hasType_leibnizEq`: semantic characterization of Leibniz equality in
  polyset models (Lemma 4.2).
* `LambdaP2.evalTerm_s1Stream_ne_s2Stream`,
  `LambdaP2.not_exists_hasType_leibnizEq_s1Stream_s2Stream`,
  `LambdaP2.not_exists_hasType_coindStreamType_bool`,
  `LambdaP2.not_exists_hasType_corecUniqueType_bool`: non-derivability of stream coinduction and
  corecursor uniqueness in $\lambda P2$ (Theorem 4.3).
* `LambdaP2.NonParametricEffectiveStrongQuotient.hasType_indQuot_recQuot_cls`,
  `LambdaP2.StrongParametricQuotientSpec.hasType_indQuot_recQuot_cls`: derivability of
  $\widehat{\mathsf{cls}}\, y =_{\sigma / R} y$ from quotient induction (Section 2.2).
* `LambdaP2.isEmpty_parametricQuotientSpec`, `LambdaP2.not_nonempty_parametricQuotientSpec`,
  `LambdaP2.isEmpty_strongParametricQuotientSpec`: non-definability of parametric quotients in
  $\lambda P2$ (Theorem 4.4).

## Source correspondence

- `arXiv:2603.04014` (v1), Section 2.2 (`SBpaper.tex`, lines 881–883):
  `LambdaP2.NonParametricEffectiveStrongQuotient.hasType_indQuot_recQuot_cls`,
  `LambdaP2.StrongParametricQuotientSpec.hasType_indQuot_recQuot_cls`.
- `arXiv:2603.04014` (v1), Section 4, Definition 4.1–Theorem 4.4 (`SBpaper.tex`, lines 1201–1309):
  `LambdaP2.IsValid`, `LambdaP2.isValid_leibnizEq_iff`, `LambdaP2.evalTerm_eq_of_hasType_leibnizEq`,
  `LambdaP2.not_exists_hasType_coindStreamType_bool`,
  `LambdaP2.not_exists_hasType_corecUniqueType_bool`, `LambdaP2.isEmpty_parametricQuotientSpec`,
  `LambdaP2.isEmpty_strongParametricQuotientSpec`.

## Formalization notes

None.
-/

namespace Papers.arxiv_2603_04014

namespace LambdaP2

open scoped LambdaP2

open PTerm
open CombinatoryAlgebra (PolysetStructure ConstructorVal LambdaQuot LambdaBeta
  arrowSet depProd iComb kComb sComb bComb leibnizSet)

public section

universe u

section ValidityAndLeibnizEq

/-- **Definition 4.1** (`\label{sec.nonderiv}`, `SBpaper.tex`, lines 1214–1220): a type `σ` is
valid in a polyset model `M` under valuations `(ξ, ρ)` iff its interpretation is nonempty. -/
def IsValid (M : PolysetModel.{u}) (σ : PTerm)
    (ξ : ℕ → ConstructorVal M.Carrier) (ρ : ℕ → M.Carrier) : Prop :=
  (evalType M σ ξ ρ).Nonempty

/-- Definitional expansion of `IsValid`. -/
theorem isValid_def (M : PolysetModel.{u}) (σ : PTerm)
    (ξ : ℕ → ConstructorVal M.Carrier) (ρ : ℕ → M.Carrier) :
    IsValid M σ ξ ρ = (evalType M σ ξ ρ).Nonempty := by rfl

/-- Characterization of `IsValid` via `Set.Nonempty`. -/
@[simp, grind =]
theorem isValid_iff {M : PolysetModel.{u}} {σ : PTerm}
    {ξ : ℕ → ConstructorVal M.Carrier} {ρ : ℕ → M.Carrier} :
    IsValid M σ ξ ρ ↔ (evalType M σ ξ ρ).Nonempty := by exact Iff.rfl

/-- Any inhabited type in a satisfiable context is valid in every polyset model. -/
theorem HasType.isValid_of_inhabited {Γ : Ctx} {m σ : PTerm} (hm : HasType Γ m σ)
    (hσ : HasType Γ σ .star) (M : PolysetModel.{u})
    {ξ : ℕ → ConstructorVal M.Carrier} {ρ : ℕ → M.Carrier}
    (hΓ : ModelsCtx M Γ ξ ρ) : IsValid M σ ξ ρ :=
  ⟨evalTerm M m ρ, by rw [evalType_def]; exact hm.soundness_term hσ M hΓ⟩

private lemma hasType_star_of_hasType_pi_ctor {Γ : Ctx} {m A B : PTerm}
    (hm : HasType Γ m (.pi .ctor A B)) : HasType Γ (.pi .ctor A B) .star := by
  rcases hm.type_correct with hbox | ⟨s, hs, hTs⟩
  · cases hbox
  · rcases hs with rfl | rfl
    · exact hTs
    · exfalso
      rcases hTs.kind_shape with hEq | ⟨_, _, hEq, _, _⟩ <;> cases hEq

private lemma evalType_arr (M : PolysetModel.{u}) (σ τ ξ ρ) :
    evalType M (arr σ τ) ξ ρ = arrowSet (evalType M σ ξ ρ) (evalType M τ ξ ρ) := by
  rw [arr_def, evalType_pi_term, CombinatoryAlgebra.arrowSet_def]
  exact congrArg _ (funext fun t ↦ evalType_shiftT1 M τ ξ t ρ)

private lemma evalKind_arr (M : PolysetModel.{u}) (σ B ξ ρ) :
    evalKind M (arr σ B) ξ ρ = .pi (evalType M σ ξ ρ) (fun _ ↦ evalKind M B ξ ρ) := by
  rw [arr_def, evalKind_pi_term, evalType_def]
  exact congrArg _ (funext fun t ↦ evalKind_shiftT1 M B ξ t ρ)

/-- Interpretation of syntactic Leibniz equality `leibnizEq σ t q` coincides with `leibnizSet`. -/
theorem evalType_leibnizEq (M : PolysetModel.{u}) (σ t q : PTerm)
    (ξ : ℕ → ConstructorVal M.Carrier) (ρ : ℕ → M.Carrier) :
    evalType M (leibnizEq σ t q) ξ ρ =
      leibnizSet M.polysets (evalType M σ ξ ρ) (evalTerm M t ρ) (evalTerm M q ρ) := by
  rw [leibnizEq_def, evalType_pi_ctor, evalKind_arr, evalKind_star,
    CombinatoryAlgebra.leibnizSet_eq_iInter_constructorVal]
  refine Set.iInter₂_congr fun c _ ↦ ?_
  rw [evalType_arr, evalType_app, evalType_app, evalCtor_cvar, consVal_zero,
    evalTerm_shiftC1, evalTerm_shiftC1]

/-- **Lemma 4.2(1)** (`\label{lem.eq-in-model}`, `SBpaper.tex`, lines 1234–1236):
`leibnizEq σ t q` is valid in a polyset model `M` under `(ξ, ρ)` iff `⟦t⟧_ρ = ⟦q⟧_ρ`. -/
theorem isValid_leibnizEq_iff (M : PolysetModel.{u}) (σ t q : PTerm)
    (ξ : ℕ → ConstructorVal M.Carrier) (ρ : ℕ → M.Carrier) :
    IsValid M (leibnizEq σ t q) ξ ρ ↔ evalTerm M t ρ = evalTerm M q ρ := by
  rw [isValid_iff, evalType_leibnizEq, CombinatoryAlgebra.leibnizSet_nonempty_iff]

/-- **Lemma 4.2(2)** (`\label{lem.eq-in-model}`, `SBpaper.tex`, lines 1237–1239):
if `Γ ⊢ m : t =_σ q` and `ξ, ρ ⊨ Γ` in a polyset model `M`, then `⟦t⟧_ρ = ⟦q⟧_ρ`. -/
theorem evalTerm_eq_of_hasType_leibnizEq {Γ : Ctx} {m σ t q : PTerm}
    (hm : HasType Γ m (leibnizEq σ t q)) (M : PolysetModel.{u})
    {ξ : ℕ → ConstructorVal M.Carrier} {ρ : ℕ → M.Carrier}
    (hΓ : ModelsCtx M Γ ξ ρ) : evalTerm M t ρ = evalTerm M q ρ := by
  have hTy : HasType Γ (leibnizEq σ t q) .star := by
    rw [leibnizEq_def] at hm ⊢
    exact hasType_star_of_hasType_pi_ctor hm
  exact (isValid_leibnizEq_iff M σ t q ξ ρ).mp (hm.isValid_of_inhabited hTy M hΓ)

end ValidityAndLeibnizEq

section ClosedEvaluationAndCombinators

private lemma subst_of_closed {M T : PTerm} (h : HasType [] M T) (σt σc : ℕ → PTerm) :
    M.subst σt σc = M :=
  (h.subst_congr_lookup (fun _ _ hk ↦ nomatch hk) (fun _ _ hk ↦ nomatch hk)).trans (subst_id M)

private lemma shiftT1_of_closed {M T : PTerm} (h : HasType [] M T) : M.shiftT1 = M := by
  rw [shiftT1_def, ← subst_id M, ren_subst]
  exact h.subst_congr_lookup (fun _ _ hk ↦ nomatch hk) (fun _ _ hk ↦ nomatch hk)

private lemma shiftC1_of_closed {M T : PTerm} (h : HasType [] M T) : M.shiftC1 = M := by
  rw [shiftC1_def, ← subst_id M, ren_subst]
  exact h.subst_congr_lookup (fun _ _ hk ↦ nomatch hk) (fun _ _ hk ↦ nomatch hk)

private lemma evalTerm_eq_of_closed {t T : PTerm} (h : HasType [] t T)
    (ht : t.headClass = .term) (M : PolysetModel.{u}) (ρ₁ ρ₂ : ℕ → M.Carrier) :
    evalTerm M t ρ₁ = evalTerm M t ρ₂ := by
  let idSyn : PTerm := .lam .term .star (.tvar 0)
  have hsub : t.subst (fun _ ↦ idSyn) cvar = t := subst_of_closed h _ _
  have hid : evalTerm M idSyn ρ₁ = evalTerm M idSyn ρ₂ :=
    evalTerm_lam_term_ext M fun _ ↦ by simp only [evalTerm_tvar, consVal_zero]
  conv_lhs => rw [← hsub]
  conv_rhs => rw [← hsub]
  rw [evalTerm_subst M ht (fun _ ↦ rfl) (fun _ ↦ rfl) ρ₁,
    evalTerm_subst M ht (fun _ ↦ rfl) (fun _ ↦ rfl) ρ₂, hid]

private lemma evalType_eq_of_closed {P A : PTerm} (hP : HasType [] P A)
    (hA : HasType [] A .box) (M : PolysetModel.{u})
    (ξ₁ ξ₂ : ℕ → ConstructorVal M.Carrier) (ρ₁ ρ₂ : ℕ → M.Carrier) :
    evalType M P ξ₁ ρ₁ = evalType M P ξ₂ ρ₂ := by
  let idSyn : PTerm := .lam .term .star (.tvar 0)
  let botSyn : PTerm := .pi .ctor .star (.cvar 0)
  have hsub : P.subst (fun _ ↦ idSyn) (fun _ ↦ botSyn) = P := subst_of_closed hP _ _
  have hid : evalTerm M idSyn ρ₁ = evalTerm M idSyn ρ₂ :=
    evalTerm_lam_term_ext M fun _ ↦ by simp only [evalTerm_tvar, consVal_zero]
  have hbot : evalCtor M botSyn ξ₁ ρ₁ = evalCtor M botSyn ξ₂ ρ₂ := by
    simp only [botSyn, evalCtor_pi_ctor, evalKind_star, evalCtor_cvar, consVal_zero]
  simp only [evalType_def]
  conv_lhs => rw [← hsub]
  conv_rhs => rw [← hsub]
  rw [evalCtor_subst M (hP.isCtorForm hA) (fun _ ↦ rfl) (fun _ ↦ rfl) ξ₁ ρ₁,
    evalCtor_subst M (hP.isCtorForm hA) (fun _ ↦ rfl) (fun _ ↦ rfl) ξ₂ ρ₂, hid, hbot]

/-- Model action of Church `trueTerm`: `⟦true⟧_ρ * x * y = x`. -/
theorem evalTerm_trueTerm_mul_mul (M : PolysetModel.{u}) (ρ : ℕ → M.Carrier)
    (x y : M.Carrier) : evalTerm M trueTerm ρ * x * y = x := by
  rw [trueTerm_def, evalTerm_lam_ctor, evalTerm_lam_term_mul, evalTerm_lam_term_mul,
    evalTerm_tvar, consVal_succ, consVal_zero]

/-- Model action of Church `falseTerm`: `⟦false⟧_ρ * x * y = y`. -/
theorem evalTerm_falseTerm_mul_mul (M : PolysetModel.{u}) (ρ : ℕ → M.Carrier)
    (x y : M.Carrier) : evalTerm M falseTerm ρ * x * y = y := by
  rw [falseTerm_def, evalTerm_lam_ctor, evalTerm_lam_term_mul, evalTerm_lam_term_mul,
    evalTerm_tvar, consVal_zero]

/-- Model projection of a packed stream `packStream σ τ a h t` at `B K K`. -/
theorem evalTerm_packStream_mul_bkk (M : PolysetModel.{u}) (σ τ a h t : PTerm)
    (hτ : τ.headClass = .ctor) (ha : a.headClass = .term)
    (hh : h.headClass = .term) (ht : t.headClass = .term) (ρ : ℕ → M.Carrier) :
    evalTerm M (packStream σ τ a h t) ρ * (bComb * kComb * kComb) = evalTerm M a ρ := by
  have hsh : ∀ {e : PTerm} {c}, e.headClass = c → e.shiftC1.shiftT1.headClass = c := fun hc ↦ by
    simp only [shiftT1_def, shiftC1_def, headClass_ren, hc]
  rw [packStream_def, evalTerm_lam_ctor, evalTerm_lam_term_mul,
    evalTerm_app_of_term M (hsh ht), evalTerm_app_of_term M (hsh hh),
    evalTerm_app_of_term M (hsh ha), evalTerm_app_of_ctor M (hsh hτ),
    evalTerm_tvar, consVal_zero, evalTerm_shiftT1, evalTerm_shiftC1,
    evalTerm_shiftT1, evalTerm_shiftC1, evalTerm_shiftT1, evalTerm_shiftC1,
    CombinatoryAlgebra.bComb_mul, CombinatoryAlgebra.kComb_mul_mul,
    CombinatoryAlgebra.kComb_mul_mul]

end ClosedEvaluationAndCombinators

section Theorem4_3

/-- In every nontrivial polyset model, `⟦s₁⟧_ρ ≠ ⟦s₂⟧_ρ`. -/
theorem evalTerm_s1Stream_ne_s2Stream (M : PolysetModel.{u}) [Nontrivial M.Carrier]
    (ρ : ℕ → M.Carrier) : evalTerm M s1Stream ρ ≠ evalTerm M s2Stream ρ := by
  intro heq
  obtain ⟨x, y, hxy⟩ := exists_pair_ne M.Carrier
  have h1 := congrArg (· * (bComb * kComb * kComb)) heq
  rw [s1Stream_def, s2Stream_def,
    evalTerm_packStream_mul_bkk M boolType boolType trueTerm negTerm negTerm
      (hasType_boolType.headClass_ctor .ax) (hasType_trueTerm.headClass_term hasType_boolType)
      (hasType_negTerm.headClass_term (hasType_boolType.arrTT hasType_boolType))
      (hasType_negTerm.headClass_term (hasType_boolType.arrTT hasType_boolType)) ρ,
    evalTerm_packStream_mul_bkk M boolType boolType falseTerm (idTerm boolType) negTerm
      (hasType_boolType.headClass_ctor .ax) (hasType_falseTerm.headClass_term hasType_boolType)
      ((hasType_idTerm hasType_boolType).headClass_term (hasType_boolType.arrTT hasType_boolType))
      (hasType_negTerm.headClass_term (hasType_boolType.arrTT hasType_boolType)) ρ] at h1
  have h2 := congrArg (fun f ↦ f * x * y) h1
  rw [evalTerm_trueTerm_mul_mul, evalTerm_falseTerm_mul_mul] at h2
  exact hxy h2

/-- Specialization of `evalTerm_s1Stream_ne_s2Stream` to `PolysetModel.lambdaBetaFullModel`. -/
theorem evalTerm_lambdaBetaFullModel_s1Stream_ne_s2Stream (ρ : ℕ → LambdaBeta) :
    evalTerm PolysetModel.lambdaBetaFullModel s1Stream ρ ≠
      evalTerm PolysetModel.lambdaBetaFullModel s2Stream ρ :=
  @evalTerm_s1Stream_ne_s2Stream PolysetModel.lambdaBetaFullModel
    CombinatoryAlgebra.instNontrivialLambdaQuot ρ

/-- **Theorem 4.3 (auxiliary inequality)** (`SBpaper.tex`, lines 1276–1289):
`s₁ =_{Stream bool} s₂` is uninhabited in $\lambda P2$ (cf. `not_betaConv_s1Stream_s2Stream`). -/
theorem not_exists_hasType_leibnizEq_s1Stream_s2Stream :
    ¬ ∃ M : PTerm, HasType [] M (leibnizEq (streamType boolType) s1Stream s2Stream) := by
  rintro ⟨m, hm⟩
  exact evalTerm_lambdaBetaFullModel_s1Stream_ne_s2Stream (fun _ ↦ iComb)
    (evalTerm_eq_of_hasType_leibnizEq hm PolysetModel.lambdaBetaFullModel
      (ModelsCtx.nil PolysetModel.lambdaBetaFullModel (fun _ ↦ .polyset ∅) _))

private lemma subst_bisimStream (σt σc : ℕ → PTerm) (σ s t : PTerm) :
    (bisimStream σ s t).subst σt σc =
      bisimStream (σ.subst σt σc) (s.subst σt σc) (t.subst σt σc) := by
  simp only [bisimStream_def, subst_pi_ctor, subst_star, subst_arr, subst_streamType,
    subst_isBisimStream, subst_app, subst_cvar, liftSubstC_zero, liftSubstC_succ,
    shiftC1_def, subst_ren, ren_subst]
  rfl

/-- **Theorem 4.3(1)** (`\label{thm.nocoind}`, `SBpaper.tex`, lines 1254–1290):
boolean stream coinduction `coindStreamType boolType` is uninhabited in $\lambda P2$. -/
theorem not_exists_hasType_coindStreamType_bool :
    ¬ ∃ M : PTerm, HasType [] M (coindStreamType boolType) := by
  rintro ⟨m, hm⟩
  rw [coindStreamType_def, shiftT1_boolType, shiftT1_streamType] at hm
  have h1 : HasType [] (.app m s1Stream)
      (.pi .term (streamType boolType) (arr (bisimStream boolType s1Stream (.tvar 0))
        (leibnizEq (streamType boolType) s1Stream (.tvar 0)))) := by
    simpa only [substT0_def, subst_pi_term, subst_streamType, subst_boolType, subst_arr,
      subst_bisimStream, subst_leibnizEq, subst_tvar, liftSubstT_zero, liftSubstT_succ,
      substT0Env_zero, shiftT1_boolType, shiftT1_s1Stream] using HasType.appTerm hm hasType_s1Stream
  have h2 : HasType [] (.app (.app m s1Stream) s2Stream)
      (arr (bisimStream boolType s1Stream s2Stream)
        (leibnizEq (streamType boolType) s1Stream s2Stream)) := by
    simpa only [substT0_def, subst_arr, subst_bisimStream, subst_leibnizEq, subst_streamType,
      subst_boolType, subst_s1Stream, subst_tvar, substT0Env_zero] using
      HasType.appTerm h1 hasType_s2Stream
  exact not_exists_hasType_leibnizEq_s1Stream_s2Stream
    ⟨.app (.app (.app m s1Stream) s2Stream) s1_bisim_s2_term,
      HasType.app_arr h2 hasType_s1_bisim_s2⟩

private lemma not_hasType_corecUnique_of_mem (M : PolysetModel.{u}) [Nontrivial M.Carrier]
    (ρ₀ : ℕ → M.Carrier) (ξ₀ : ℕ → ConstructorVal M.Carrier)
    (hX : ({evalTerm M trueTerm ρ₀, evalTerm M falseTerm ρ₀} : Set M.Carrier) ∈ M.polysets)
    {mTerm : PTerm} (hm : HasType [] mTerm (corecUniqueType boolType)) : False := by
  have hmSem := hm.soundness_term (hasType_corecUniqueType hasType_boolType) M
    (ModelsCtx.nil M ξ₀ ρ₀)
  let tVal := evalTerm M trueTerm ρ₀
  let fVal := evalTerm M falseTerm ρ₀
  let X : Set M.Carrier := {tVal, fVal}
  let B := evalType M boolType ξ₀ ρ₀
  let S := evalType M (streamType boolType) ξ₀ ρ₀
  let h' := evalTerm M negTerm ρ₀
  let gTerm : PTerm := .lam .term boolType (.app (.app (.app (.tvar 0)
    (streamType boolType)) s2Stream) (.app (tlStream boolType) s2Stream))
  let g' := evalTerm M gTerm ρ₀
  have hT_hd := hasType_hdStream hasType_boolType
  have hT_tl := hasType_tlStream hasType_boolType
  have hT_tl_s2 : HasType [] (.app (tlStream boolType) s2Stream) (streamType boolType) :=
    HasType.app_arr hT_tl hasType_s2Stream
  have hS_ty : HasType [] (streamType boolType) .star := hasType_streamType hasType_boolType
  have hneg_t : h' * tVal = fVal := by
    change evalTerm M negTerm ρ₀ * evalTerm M trueTerm ρ₀ = _
    rw [← evalTerm_app_of_term M (q := trueTerm) rfl]
    exact HasType.evalTerm_eq_of_betaConv M (HasType.app_arr hasType_negTerm hasType_trueTerm)
      hasType_boolType hasType_falseTerm hasType_boolType betaConv_app_negTerm_trueTerm ρ₀
  have hneg_f : h' * fVal = tVal := by
    change evalTerm M negTerm ρ₀ * evalTerm M falseTerm ρ₀ = _
    rw [← evalTerm_app_of_term M (q := falseTerm) rfl]
    exact HasType.evalTerm_eq_of_betaConv M (HasType.app_arr hasType_negTerm hasType_falseTerm)
      hasType_boolType hasType_trueTerm hasType_boolType betaConv_app_negTerm_falseTerm ρ₀
  have hg_mul : ∀ x : M.Carrier, g' * x = x * evalTerm M s2Stream ρ₀ *
      (evalTerm M (tlStream boolType) ρ₀ * evalTerm M s2Stream ρ₀) := fun x ↦ by
    simp only [g', gTerm, evalTerm_lam_term_mul]
    rw [evalTerm_app_of_term M rfl, evalTerm_app_of_term M rfl, evalTerm_app_of_ctor M rfl,
      evalTerm_tvar, consVal_zero, evalTerm_eq_of_closed hasType_s2Stream rfl M (consVal x ρ₀) ρ₀,
      evalTerm_eq_of_closed hT_tl_s2 rfl M (consVal x ρ₀) ρ₀, evalTerm_app_of_term M rfl]
  have hg_t : g' * tVal = evalTerm M s2Stream ρ₀ := by rw [hg_mul, evalTerm_trueTerm_mul_mul]
  have hg_f : g' * fVal = evalTerm M (.app (tlStream boolType) s2Stream) ρ₀ := by
    rw [hg_mul, evalTerm_falseTerm_mul_mul, evalTerm_app_of_term M rfl]
  have hh_mem : h' ∈ arrowSet X B := by
    rw [CombinatoryAlgebra.mem_arrowSet_iff]; rintro x (rfl | rfl)
    · rw [hneg_t]; dsimp only [B]; rw [evalType_def]
      exact hasType_falseTerm.soundness_term hasType_boolType M (ModelsCtx.nil M ξ₀ ρ₀)
    · rw [hneg_f]; dsimp only [B]; rw [evalType_def]
      exact hasType_trueTerm.soundness_term hasType_boolType M (ModelsCtx.nil M ξ₀ ρ₀)
  have ht_mem : h' ∈ arrowSet X X := by
    rw [CombinatoryAlgebra.mem_arrowSet_iff]; rintro x (rfl | rfl)
    · rw [hneg_t]; exact Or.inr rfl
    · rw [hneg_f]; exact Or.inl rfl
  have hg_mem : g' ∈ arrowSet X S := by
    rw [CombinatoryAlgebra.mem_arrowSet_iff]; rintro x (rfl | rfl)
    · rw [hg_t]; dsimp only [S]; rw [evalType_def]
      exact hasType_s2Stream.soundness_term hS_ty M (ModelsCtx.nil M ξ₀ ρ₀)
    · rw [hg_f]; dsimp only [S]; rw [evalType_def]
      exact hT_tl_s2.soundness_term hS_ty M (ModelsCtx.nil M ξ₀ ρ₀)
  have hhd_eq : ∀ x ∈ X, evalTerm M (hdStream boolType) ρ₀ * (g' * x) = h' * x := by
    rintro x (rfl | rfl)
    · rw [hg_t, hneg_t, ← evalTerm_app_of_term M (q := s2Stream) rfl]
      exact HasType.evalTerm_eq_of_betaConv M (HasType.app_arr hT_hd hasType_s2Stream)
        hasType_boolType hasType_falseTerm hasType_boolType betaConv_hd_s2Stream ρ₀
    · rw [hg_f, hneg_f, ← evalTerm_app_of_term M (q := .app (tlStream boolType) s2Stream) rfl]
      exact HasType.evalTerm_eq_of_betaConv M (HasType.app_arr hT_hd hT_tl_s2)
        hasType_boolType hasType_trueTerm hasType_boolType betaConv_hd_tl_s2Stream ρ₀
  have htl_eq : ∀ x ∈ X, evalTerm M (tlStream boolType) ρ₀ * (g' * x) = g' * (h' * x) := by
    rintro x (rfl | rfl)
    · rw [hg_t, hneg_t, hg_f, evalTerm_app_of_term M rfl]
    · rw [hg_f, hneg_f, hg_t, ← evalTerm_app_of_term M (q := .app (tlStream boolType) s2Stream) rfl]
      exact HasType.evalTerm_eq_of_betaConv M (HasType.app_arr hT_tl hT_tl_s2)
        hS_ty hasType_s2Stream hS_ty betaConv_tl_tl_s2Stream ρ₀
  rw [← evalType_def, corecUniqueType_def] at hmSem
  simp only [shiftC1_boolType, shiftT1_boolType, evalType_pi_ctor] at hmSem
  have hc_mem : (ConstructorVal.polyset X).Mem M.polysets (evalKind M .star ξ₀ ρ₀) := by
    rw [evalKind_star, ConstructorVal.mem_polyset_star_iff]; exact hX
  let ξ := consVal (ConstructorVal.polyset X) ξ₀
  let ρ₃ := consVal g' (consVal h' (consVal h' ρ₀))
  have hm1 := (Set.mem_iInter.mp ((Set.mem_iInter.mp hmSem) (.polyset X))) hc_mem
  have hbool_eq : ∀ ξ' ρ', evalType M boolType ξ' ρ' = B :=
    fun ξ' ρ' ↦ evalType_eq_of_closed hasType_boolType .ax M ξ' ξ₀ ρ' ρ₀
  have hS_eq : ∀ ξ' ρ', evalType M (streamType boolType) ξ' ρ' = S :=
    fun ξ' ρ' ↦ evalType_eq_of_closed hS_ty .ax M ξ' ξ₀ ρ' ρ₀
  have hcvar_eq : ∀ ρ', evalType M (.cvar 0) ξ ρ' = X := fun _ ↦ by
    rw [evalType_cvar]; dsimp only [ξ]; rw [consVal_zero, ConstructorVal.toSet_polyset]
  change _ ∈ evalType M _ ξ _ at hm1
  simp only [evalType_pi_term, evalType_arr, hbool_eq, hS_eq, hcvar_eq,
    CombinatoryAlgebra.mem_depProd_iff] at hm1
  have hEq1_mem : kComb * iComb ∈ depProd X (fun x ↦ evalType M
      (leibnizEq boolType (.app (hdStream boolType) (.app (.tvar 1) (.tvar 0)))
        (.app (.tvar 3) (.tvar 0))) ξ (consVal x ρ₃)) := by
    rw [CombinatoryAlgebra.mem_depProd_iff]; intro x hx
    rw [evalType_leibnizEq, hbool_eq, evalTerm_app_of_term M rfl,
      evalTerm_app_of_term M rfl, evalTerm_app_of_term M rfl,
      evalTerm_tvar, evalTerm_tvar, evalTerm_tvar]
    dsimp only [ρ₃]
    rw [consVal_zero, consVal_succ, consVal_zero, consVal_succ, consVal_succ, consVal_succ,
      consVal_zero, evalTerm_eq_of_closed hT_hd rfl M (consVal x _) ρ₀,
      hhd_eq x hx, CombinatoryAlgebra.kComb_mul_mul]
    exact CombinatoryAlgebra.iComb_mem_leibnizSet_self M.polysets B (h' * x)
  have hEq2_mem : kComb * iComb ∈ depProd X (fun x ↦ evalType M
      (leibnizEq (streamType boolType) (.app (tlStream boolType) (.app (.tvar 1) (.tvar 0)))
        (.app (.tvar 1) (.app (.tvar 2) (.tvar 0)))) ξ (consVal x ρ₃)) := by
    rw [CombinatoryAlgebra.mem_depProd_iff]; intro x hx
    rw [evalType_leibnizEq, hS_eq, evalTerm_app_of_term M rfl,
      evalTerm_app_of_term M rfl, evalTerm_app_of_term M rfl,
      evalTerm_app_of_term M rfl, evalTerm_tvar, evalTerm_tvar, evalTerm_tvar]
    dsimp only [ρ₃]
    rw [consVal_zero, consVal_succ, consVal_zero, consVal_succ, consVal_succ, consVal_zero,
      evalTerm_eq_of_closed hT_tl rfl M (consVal x _) ρ₀,
      htl_eq x hx, CombinatoryAlgebra.kComb_mul_mul]
    exact CombinatoryAlgebra.iComb_mem_leibnizSet_self M.polysets S (g' * (h' * x))
  have hm3 := hm1 h' hh_mem h' ht_mem g' hg_mem (kComb * iComb) hEq1_mem (kComb * iComb) hEq2_mem
  rw [evalType_leibnizEq, evalType_arr, hcvar_eq, hS_eq, evalTerm_app_of_term M rfl,
    evalTerm_app_of_term M rfl, evalTerm_app_of_ctor M rfl,
    evalTerm_tvar, evalTerm_tvar, evalTerm_tvar] at hm3
  dsimp only [ρ₃] at hm3
  simp only [consVal_succ, consVal_zero] at hm3
  rw [evalTerm_eq_of_closed (hasType_corecStream hasType_boolType) rfl M _ ρ₀] at hm3
  have hg_eq : g' = evalTerm M (corecStream boolType) ρ₀ * h' * h' :=
    (CombinatoryAlgebra.leibnizSet_nonempty_iff M.polysets).mp ⟨_, hm3⟩
  have happ := congrArg (· * tVal) hg_eq
  rw [hg_t] at happ
  change evalTerm M s2Stream ρ₀ = evalTerm M (corecStream boolType) ρ₀ * evalTerm M negTerm ρ₀ *
    evalTerm M negTerm ρ₀ * evalTerm M trueTerm ρ₀ at happ
  have hcorec_eval : evalTerm M (.app (.app (.app (.app (corecStream boolType) boolType)
      negTerm) negTerm) trueTerm) ρ₀ = evalTerm M (corecStream boolType) ρ₀ *
      evalTerm M negTerm ρ₀ * evalTerm M negTerm ρ₀ * evalTerm M trueTerm ρ₀ := by
    rw [evalTerm_app_of_term M rfl, evalTerm_app_of_term M rfl,
      evalTerm_app_of_term M rfl, evalTerm_app_of_ctor M rfl]
  have hcorec_app : HasType [] (.app (.app (.app (.app (corecStream boolType) boolType)
      negTerm) negTerm) trueTerm) (streamType boolType) :=
    hasType_app_corecStream hasType_boolType hasType_boolType hasType_negTerm hasType_negTerm
      hasType_trueTerm
  have hbeta := HasType.evalTerm_eq_of_betaConv M hcorec_app hS_ty hasType_s1Stream hS_ty
    (betaConv_corecStream_apply boolType boolType negTerm negTerm trueTerm) ρ₀
  exact evalTerm_s1Stream_ne_s2Stream M ρ₀ ((happ.trans hcorec_eval.symm).trans hbeta).symm

/-- **Theorem 4.3(2)** (`SBpaper.tex`, Example 2.5(2) & Section 4):
uniqueness of the stream corecursor `corecUniqueType boolType` is uninhabited in $\lambda P2$. -/
theorem not_exists_hasType_corecUniqueType_bool :
    ¬ ∃ M : PTerm, HasType [] M (corecUniqueType boolType) := by
  rintro ⟨mTerm, hm⟩
  exact @not_hasType_corecUnique_of_mem PolysetModel.lambdaBetaFullModel
    CombinatoryAlgebra.instNontrivialLambdaQuot (fun _ ↦ iComb) (fun _ ↦ .polyset ∅)
    (PolysetStructure.mem_full_iff.mpr trivial) mTerm hm

end Theorem4_3

section QuotientIdRemark

/-- **Section 2.2 remark (non-parametric strong quotient)** (`SBpaper.tex`, lines 881–883):
for any `Q : NonParametricEffectiveStrongQuotient σ R` and proof `pEq : Resp Q.cls R`, quotient
induction `Q.indQuotTerm` derives `Π y : σ / R, cls^ y =_{σ / R} y`. -/
theorem NonParametricEffectiveStrongQuotient.hasType_indQuot_recQuot_cls {σ R : PTerm}
    (Q : NonParametricEffectiveStrongQuotient σ R) {pEq : PTerm}
    (hpEq : HasType [] pEq (respType σ Q.quot Q.cls R)) :
    let clsHatApp : PTerm := .app (.app (.app Q.recQuotTerm Q.quot) Q.cls) pEq
    let P : PTerm := .lam .term Q.quot (leibnizEq Q.quot (.app clsHatApp (.tvar 0)) (.tvar 0))
    let t : PTerm := .lam .term σ (leibnizRefl Q.quot (.app clsHatApp (.app Q.cls (.tvar 0))))
    HasType [] (.app (.app Q.indQuotTerm P) t)
      (.pi .term Q.quot (leibnizEq Q.quot (.app clsHatApp (.tvar 0)) (.tvar 0))) := by
  intro clsHatApp P t
  have hQ := Q.quot_ty; have hR := Q.R_ty; have hσ := Q.σ_ty; have hcls := Q.cls_ty
  have hQc := shiftC1_of_closed hQ; have hQt := shiftT1_of_closed hQ
  have hσc := shiftC1_of_closed hσ; have hσt := shiftT1_of_closed hσ
  have hRc := shiftC1_of_closed hR; have hRt := shiftT1_of_closed hR
  have hclsc := shiftC1_of_closed hcls; have hclst := shiftT1_of_closed hcls
  have hrec0 : HasType [] clsHatApp (arr Q.quot Q.quot) := by
    have h1 : HasType [] (.app Q.recQuotTerm Q.quot) (.pi .term (arr σ Q.quot)
        (arr (respType σ Q.quot (.tvar 0) R) (arr Q.quot Q.quot))) := by
      simpa only [substC0_def, subst_pi_term, subst_arr, subst_respType, subst_cvar, subst_tvar,
        liftSubstT_tvar, substC0Env_zero, hσc, hσt, hQc, hQt, hRc, hRt, subst_of_closed hσ,
        subst_of_closed hQ, subst_of_closed hR] using HasType.appCtor Q.recQuot_ty hQ
    have h2 : HasType [] (.app (.app Q.recQuotTerm Q.quot) Q.cls)
        (arr (respType σ Q.quot Q.cls R) (arr Q.quot Q.quot)) := by
      simpa only [substT0_def, subst_arr, subst_respType, subst_tvar, substT0Env_zero,
        subst_of_closed hσ, subst_of_closed hQ, subst_of_closed hR] using HasType.appTerm h1 hcls
    exact HasType.app_arr h2 hpEq
  have hrec_t : clsHatApp.shiftT1 = clsHatApp := shiftT1_of_closed hrec0
  have hQ1 : HasType [(.term, Q.quot)] Q.quot .star := by
    simpa only [hQt, shiftT1_star] using HasType.weakTerm hQ hQ
  have hrec1 : HasType [(.term, Q.quot)] clsHatApp (arr Q.quot Q.quot) := by
    simpa only [hrec_t, shiftT1_arr, hQt] using HasType.weakTerm hrec0 hQ
  have hEq0 : HasType [(.term, Q.quot)] (leibnizEq Q.quot (.app clsHatApp (.tvar 0)) (.tvar 0))
      .star :=
    hasType_leibnizEq hQ1 (HasType.app_arr hrec1 (by simpa only [hQt] using HasType.varTerm hQ))
      (by simpa only [hQt] using HasType.varTerm hQ)
  have hP : HasType [] P (arr Q.quot .star) := .lam_arrTK hQ hQ.wfCtx.hasType_star hEq0
  have hPt : P.shiftT1 = P := shiftT1_of_closed hP
  have hBetaP : ∀ u : PTerm, BetaConv (.app P u) (leibnizEq Q.quot (.app clsHatApp u) u) := by
    intro u
    refine (BetaStep.betaTerm Q.quot _ u).toBetaConv.trans ?_
    simp only [substT0_def, subst_leibnizEq, subst_app, subst_tvar, substT0Env_zero,
      subst_of_closed hQ, subst_of_closed hrec0]
    exact .refl _
  have ht : HasType [] t (.pi .term σ (.app P (.app Q.cls (.tvar 0)))) := by
    let Γ₁ : Ctx := [(.term, σ)]
    have hQ1σ : HasType Γ₁ Q.quot .star := by
      simpa only [hQt, shiftT1_star] using HasType.weakTerm hQ hσ
    have hcls1 : HasType Γ₁ Q.cls (arr σ Q.quot) := by
      simpa only [hclst, shiftT1_arr, hσt, hQt] using HasType.weakTerm hcls hσ
    have hrec1σ : HasType Γ₁ clsHatApp (arr Q.quot Q.quot) := by
      simpa only [hrec_t, shiftT1_arr, hQt] using HasType.weakTerm hrec0 hσ
    have hcx : HasType Γ₁ (.app Q.cls (.tvar 0)) Q.quot :=
      HasType.app_arr hcls1 (by simpa only [hσt] using HasType.varTerm hσ)
    have hhat_cx : HasType Γ₁ (.app clsHatApp (.app Q.cls (.tvar 0))) Q.quot :=
      HasType.app_arr hrec1σ hcx
    have hEqBody := leibnizOfBetaConv hQ1σ hhat_cx hcx (Q.recQuot_beta Q.quot Q.cls pEq (.tvar 0))
    have hP1 : HasType Γ₁ P (arr Q.quot .star) := by
      simpa only [hPt, shiftT1_arr, hQt, shiftT1_star] using HasType.weakTerm hP hσ
    have hBody : HasType Γ₁ (leibnizRefl Q.quot (.app clsHatApp (.app Q.cls (.tvar 0))))
        (.app P (.app Q.cls (.tvar 0))) :=
      .conv hEqBody (HasType.app_arr hP1 hcx) isSort_star (hBetaP (.app Q.cls (.tvar 0))).symm
    exact HasType.lamTerm (.piTT hσ (HasType.app_arr hP1 hcx)) isSort_star hBody
  have hind0 : HasType [] (.app Q.indQuotTerm P)
      (arr (.pi .term σ (.app P (.app Q.cls (.tvar 0))))
        (.pi .term Q.quot (.app P (.tvar 0)))) := by
    simpa only [substC0_def, subst_arr, subst_pi_term, subst_app, subst_cvar, subst_tvar,
      liftSubstT_tvar, substC0Env_zero, hσc, hσt, hclsc, hclst, hQc, hQt, hPt, subst_of_closed hσ,
      subst_of_closed hcls, subst_of_closed hQ] using HasType.appCtor Q.indQuot_ty hP
  exact .conv (HasType.app_arr hind0 ht) (.piTT hQ hEq0) isSort_star
    (.pi (.refl Q.quot) (hBetaP (.tvar 0)))

/-- Non-vacuity witness for `NonParametricEffectiveStrongQuotient.hasType_indQuot_recQuot_cls`
on the Church-numeral quotient `trivNatQuotient` from Example 2.8. -/
theorem trivNatQuotient_indQuot_recQuot_cls :
    let Q := trivNatQuotient
    let clsHatApp : PTerm := .app (.app (.app Q.recQuotTerm Q.quot) Q.cls) Q.clsEqTerm
    let P : PTerm := .lam .term Q.quot (leibnizEq Q.quot (.app clsHatApp (.tvar 0)) (.tvar 0))
    let t : PTerm := .lam .term natType (leibnizRefl Q.quot (.app clsHatApp (.app Q.cls (.tvar 0))))
    HasType [] (.app (.app Q.indQuotTerm P) t)
      (.pi .term Q.quot (leibnizEq Q.quot (.app clsHatApp (.tvar 0)) (.tvar 0))) :=
  trivNatQuotient.hasType_indQuot_recQuot_cls trivNatQuotient.cls_eq

private lemma ParametricQuotientSpec.shiftT1_clsTerm (Q : ParametricQuotientSpec) :
    Q.clsTerm.shiftT1 = Q.clsTerm := Q.ren_clsTerm Nat.succ id

private lemma ParametricQuotientSpec.shiftT1_substQuot (Q : ParametricQuotientSpec) (σ R : PTerm) :
    (substQuot Q.quotBody σ R).shiftT1 = substQuot Q.quotBody σ.shiftT1 R.shiftT1 := by
  rw [shiftT1_def, Q.ren_substQuot Nat.succ id σ R]; rfl

private lemma substT0_shiftT1_lift (M u : PTerm) :
    (M.shiftT1.ren (liftRen Nat.succ) id).subst (substT0Env u) cvar = M.shiftT1 := by
  have hren : M.shiftT1.ren (liftRen Nat.succ) id = M.shiftT1.shiftT1 := by
    simp only [shiftT1_def, ren_comp]; rfl
  rw [hren, ← substT0_def, substT0_shiftT1]

/-- Explicit proof-term version of the Section 2.2 remark for `StrongParametricQuotientSpec`
under weakening coherence of `Q.recQuot` (`SBpaper.tex`, lines 881–883). -/
theorem StrongParametricQuotientSpec.hasType_indQuot_recQuot_cls_of
    (Q : StrongParametricQuotientSpec) {Γ : Ctx} {σ R pEq : PTerm}
    (hσ : HasType Γ σ .star) (hR : HasType Γ R (relType σ))
    (hpEq : HasType Γ pEq
      (respType σ (substQuot Q.quotBody σ R) (.app (.app Q.clsTerm σ) R) R))
    (hWeak :
      (Q.recQuot Γ σ R (substQuot Q.quotBody σ R) (.app (.app Q.clsTerm σ) R) pEq).shiftT1 =
        Q.recQuot ((.term, σ) :: Γ) σ.shiftT1 R.shiftT1 (substQuot Q.quotBody σ R).shiftT1
          (.app (.app Q.clsTerm σ.shiftT1) R.shiftT1) pEq.shiftT1) :
    let quotTy := substQuot Q.quotBody σ R
    let clsApp := .app (.app Q.clsTerm σ) R
    let clsHat := Q.recQuot Γ σ R quotTy clsApp pEq
    let P := .lam .term quotTy (leibnizEq quotTy.shiftT1 (.app clsHat.shiftT1 (.tvar 0)) (.tvar 0))
    let clsX := .app (.app (.app Q.clsTerm σ.shiftT1) R.shiftT1) (.tvar 0)
    let t := .lam .term σ (leibnizRefl quotTy.shiftT1 (.app clsHat.shiftT1 clsX))
    HasType Γ (Q.indQuot Γ σ R P t)
      (.pi .term quotTy (leibnizEq quotTy.shiftT1 (.app clsHat.shiftT1 (.tvar 0)) (.tvar 0))) := by
  intro quotTy clsApp clsHat P clsX t
  have hQuot := Q.hasType_substQuot hσ hR
  have hClsApp := Q.hasType_app_clsTerm hσ hR
  have hClsHat := Q.recQuot_ty Γ σ R quotTy clsApp pEq hσ hR hQuot hClsApp hpEq
  have hQ1 : HasType ((.term, quotTy) :: Γ) quotTy.shiftT1 .star := by
    simpa only [shiftT1_star] using HasType.weakTerm hQuot hQuot
  have hH1 : HasType ((.term, quotTy) :: Γ) clsHat.shiftT1 (arr quotTy.shiftT1 quotTy.shiftT1) := by
    simpa only [shiftT1_arr] using HasType.weakTerm hClsHat hQuot
  have hEq0 : HasType ((.term, quotTy) :: Γ)
      (leibnizEq quotTy.shiftT1 (.app clsHat.shiftT1 (.tvar 0)) (.tvar 0)) .star :=
    hasType_leibnizEq hQ1 (HasType.app_arr hH1 (.varTerm hQuot)) (.varTerm hQuot)
  have hP : HasType Γ P (arr quotTy .star) := .lam_arrTK hQuot hQuot.wfCtx.hasType_star hEq0
  have hBetaP : ∀ u : PTerm,
      BetaConv (.app P.shiftT1 u) (leibnizEq quotTy.shiftT1 (.app clsHat.shiftT1 u) u) := by
    intro u
    rw [shiftT1_def, ren_lam_term, ren_leibnizEq, ren_app, ren_tvar, liftRen_zero, ← shiftT1_def]
    refine (BetaStep.betaTerm quotTy.shiftT1 _ u).toBetaConv.trans ?_
    simp only [substT0_def, subst_leibnizEq, subst_app, subst_tvar, substT0Env_zero,
      substT0_shiftT1_lift]
    exact .refl _
  let Γ₁ : Ctx := (.term, σ) :: Γ
  have hσ₁ : HasType Γ₁ σ.shiftT1 .star := by simpa only [shiftT1_star] using hσ.weakTerm hσ
  have hR₁ : HasType Γ₁ R.shiftT1 (relType σ.shiftT1) := by
    simpa only [shiftT1_relType] using hR.weakTerm hσ
  have hQuot₁ : HasType Γ₁ quotTy.shiftT1 .star := by
    simpa only [shiftT1_star] using hQuot.weakTerm hσ
  have hClsApp₁ : HasType Γ₁ clsApp.shiftT1 (arr σ.shiftT1 quotTy.shiftT1) := by
    simpa only [shiftT1_arr] using hClsApp.weakTerm hσ
  have hpEq₁ : HasType Γ₁ pEq.shiftT1
      (respType σ.shiftT1 quotTy.shiftT1 clsApp.shiftT1 R.shiftT1) := by
    simpa only [shiftT1_respType] using hpEq.weakTerm hσ
  have hClsApp_sh : clsApp.shiftT1 = .app (.app Q.clsTerm σ.shiftT1) R.shiftT1 := by
    simp only [clsApp, shiftT1_app, Q.toParametricQuotientSpec.shiftT1_clsTerm]
  have hQuot_sh : quotTy.shiftT1 = substQuot Q.quotBody σ.shiftT1 R.shiftT1 :=
    Q.toParametricQuotientSpec.shiftT1_substQuot σ R
  have hbetaRec : BetaConv (.app clsHat.shiftT1 clsX) clsX := by
    have hb := Q.recQuot_beta Γ₁ σ.shiftT1 R.shiftT1 (substQuot Q.quotBody σ.shiftT1 R.shiftT1)
      (.app (.app Q.clsTerm σ.shiftT1) R.shiftT1) pEq.shiftT1 (.tvar 0) hσ₁ hR₁
      (hQuot_sh ▸ hQuot₁) (hQuot_sh ▸ hClsApp_sh ▸ hClsApp₁)
      (hQuot_sh ▸ hClsApp_sh ▸ hpEq₁) (.varTerm hσ)
    dsimp only [clsHat, quotTy, clsApp, Γ₁]
    rw [← hQuot_sh] at hb
    rwa [hWeak]
  have ht : HasType Γ t (.pi .term σ (.app P.shiftT1 clsX)) := by
    have hclsX_ty : HasType Γ₁ clsX quotTy.shiftT1 :=
      HasType.app_arr (hClsApp_sh ▸ hClsApp₁) (.varTerm hσ)
    have hhat_ty : HasType Γ₁ (.app clsHat.shiftT1 clsX) quotTy.shiftT1 :=
      HasType.app_arr (by simpa only [shiftT1_arr] using HasType.weakTerm hClsHat hσ) hclsX_ty
    have hP1 : HasType Γ₁ P.shiftT1 (arr quotTy.shiftT1 .star) := by
      simpa only [shiftT1_arr, shiftT1_star] using HasType.weakTerm hP hσ
    exact .lamTerm (.piTT hσ (HasType.app_arr hP1 hclsX_ty)) isSort_star
      (.conv (leibnizOfBetaConv hQuot₁ hhat_ty hclsX_ty hbetaRec)
        (HasType.app_arr hP1 hclsX_ty) isSort_star (hBetaP clsX).symm)
  exact .conv (Q.indQuot_ty Γ σ R P t hσ hR hP ht) (.piTT hQuot hEq0) isSort_star
    (.pi (.refl quotTy) (hBetaP (.tvar 0)))

/-- **Section 2.2 remark (strong parametric quotient)** (`SBpaper.tex`, lines 881–883):
for `Q : StrongParametricQuotientSpec` satisfying weakening coherence of `Q.recQuot`, quotient
induction `Q.indQuot` constructs an explicit term inhabiting
`Π y : σ / R, cls^ y =_{σ / R} y`. -/
theorem StrongParametricQuotientSpec.hasType_indQuot_recQuot_cls
    (Q : StrongParametricQuotientSpec) {Γ : Ctx} {σ R : PTerm}
    (hσ : HasType Γ σ .star) (hR : HasType Γ R (relType σ))
    (hWeak : ∀ {pEq : PTerm},
      HasType Γ pEq (respType σ (substQuot Q.quotBody σ R) (PTerm.app (.app Q.clsTerm σ) R) R) →
      (Q.recQuot Γ σ R (substQuot Q.quotBody σ R) (PTerm.app (.app Q.clsTerm σ) R) pEq).shiftT1 =
        Q.recQuot ((.term, σ) :: Γ) σ.shiftT1 R.shiftT1 (substQuot Q.quotBody σ R).shiftT1
          (PTerm.app (.app Q.clsTerm σ.shiftT1) R.shiftT1) pEq.shiftT1) :
    ∃ pEq pf : PTerm,
      HasType Γ pEq (respType σ (substQuot Q.quotBody σ R) (PTerm.app (.app Q.clsTerm σ) R) R) ∧
      HasType Γ pf (.pi .term (substQuot Q.quotBody σ R)
        (leibnizEq (substQuot Q.quotBody σ R).shiftT1
          (.app (Q.recQuot Γ σ R (substQuot Q.quotBody σ R)
            (PTerm.app (.app Q.clsTerm σ) R) pEq).shiftT1 (.tvar 0))
          (.tvar 0))) := by
  obtain ⟨pEq, hpEq⟩ := Q.cls_eq Γ σ R hσ hR
  have hsh : (PTerm.app (.app Q.clsTerm σ) R).shiftT1.shiftT1 =
      .app (.app Q.clsTerm σ.shiftT1.shiftT1) R.shiftT1.shiftT1 := by
    simp only [shiftT1_app, Q.toParametricQuotientSpec.shiftT1_clsTerm]
  have hpEq' : HasType Γ pEq
      (respType σ (substQuot Q.quotBody σ R) (PTerm.app (.app Q.clsTerm σ) R) R) := by
    rw [respType_def, hsh]; exact hpEq
  exact ⟨pEq, _, hpEq', Q.hasType_indQuot_recQuot_cls_of hσ hR hpEq' (hWeak hpEq')⟩

end QuotientIdRemark

section Theorem4_4

/-- **Theorem 4.4** (`\label{thm.no-quotients}`, `SBpaper.tex`, lines 1293–1309):
parametric quotients (Definition 2.7, items 1–5) are not definable in $\lambda P2$. -/
theorem isEmpty_parametricQuotientSpec : IsEmpty ParametricQuotientSpec := by
  refine ⟨fun Q ↦ ?_⟩
  let M := PolysetModel.lambdaBetaFullModel
  let ρ₀ : ℕ → M.Carrier := fun _ ↦ (iComb : LambdaBeta)
  let ξ₀ : ℕ → ConstructorVal M.Carrier := fun _ ↦ .polyset ∅
  let Γ₁ : Ctx := [(.ctor, .star)]
  have hσ₁ : HasType Γ₁ (.cvar 0) .star := .varCtor .ax
  let Γ₁' : Ctx := (.term, .cvar 0) :: Γ₁
  have hσ₁' : HasType Γ₁' (.cvar 0) .star := .weakTerm hσ₁ hσ₁
  let Γ₂ : Ctx := (.term, .cvar 0) :: Γ₁'
  have hΓ₂ : WfCtx Γ₂ := .consTerm hσ₁'
  let R_top : PTerm := .lam .term (.cvar 0) (.lam .term (.cvar 0) topType)
  have hR_top : HasType Γ₁ R_top (relType (.cvar 0)) :=
    .lam_arrTK hσ₁ (.arrTK hσ₁ hσ₁.wfCtx.hasType_star)
      (.lam_arrTK hσ₁' hσ₁'.wfCtx.hasType_star hΓ₂.hasType_topType)
  obtain ⟨eqPf, heqPf⟩ := Q.cls_eq Γ₁ (.cvar 0) R_top hσ₁ hR_top
  have hR_top_ren : ∀ ft, R_top.ren ft id = R_top := fun _ ↦ rfl
  have hR_top_sub : ∀ σt, R_top.subst σt cvar = R_top := fun _ ↦ rfl
  have hQ_top_sh : (substQuot Q.quotBody (.cvar 0) R_top).shiftT1 =
      substQuot Q.quotBody (.cvar 0) R_top := by
    rw [Q.shiftT1_substQuot, shiftT1_cvar]; rfl
  simp only [show R_top.shiftT1 = R_top from rfl, hQ_top_sh, shiftT1_cvar] at heqPf
  have heqPf₂ : HasType Γ₂ eqPf.shiftT1.shiftT1
      (.pi .term (.cvar 0) (.pi .term (.cvar 0)
        (arr (.app (.app R_top (.tvar 1)) (.tvar 0))
          (leibnizEq (substQuot Q.quotBody (.cvar 0) R_top)
            (.app (.app (.app Q.clsTerm (.cvar 0)) R_top) (.tvar 1))
            (.app (.app (.app Q.clsTerm (.cvar 0)) R_top) (.tvar 0)))))) := by
    have hw := HasType.weakTerm (.weakTerm heqPf hσ₁) hσ₁'
    simp only [shiftT1_def, ren_pi_term, ren_cvar, ren_arr, ren_app, ren_leibnizEq, ren_tvar,
      liftRen_zero, liftRen_succ, Q.ren_clsTerm, Q.ren_substQuot, hR_top_ren] at hw
    exact hw
  have hx₂ : HasType Γ₂ (.tvar 1) (.cvar 0) := .weakTerm (.varTerm hσ₁) hσ₁'
  have hy₂ : HasType Γ₂ (.tvar 0) (.cvar 0) := .varTerm hσ₁'
  have heqPf_x : HasType Γ₂ (.app eqPf.shiftT1.shiftT1 (.tvar 1))
      (.pi .term (.cvar 0) (arr (.app (.app R_top (.tvar 2)) (.tvar 0))
        (leibnizEq (substQuot Q.quotBody (.cvar 0) R_top)
          (.app (.app (.app Q.clsTerm (.cvar 0)) R_top) (.tvar 2))
          (.app (.app (.app Q.clsTerm (.cvar 0)) R_top) (.tvar 0))))) := by
    simpa only [substT0_def, subst_pi_term, subst_cvar, subst_arr, subst_app, subst_leibnizEq,
      subst_tvar, liftSubstT_zero, liftSubstT_succ, substT0Env_zero, shiftT1_tvar, shiftT1_cvar,
      Q.subst_clsTerm, Q.subst_substQuot, hR_top_sub, Nat.reduceAdd] using
      HasType.appTerm heqPf₂ hx₂
  have heqPf_xy : HasType Γ₂ (.app (.app eqPf.shiftT1.shiftT1 (.tvar 1)) (.tvar 0))
      (arr (.app (.app R_top (.tvar 1)) (.tvar 0))
        (leibnizEq (substQuot Q.quotBody (.cvar 0) R_top)
          (.app (.app (.app Q.clsTerm (.cvar 0)) R_top) (.tvar 1))
          (.app (.app (.app Q.clsTerm (.cvar 0)) R_top) (.tvar 0)))) := by
    simpa only [substT0_def, subst_arr, subst_app, subst_leibnizEq, subst_cvar, subst_tvar,
      substT0Env_zero, substT0Env_succ, Q.subst_clsTerm, Q.subst_substQuot, hR_top_sub] using
      HasType.appTerm heqPf_x hy₂
  have hR_top₂ : HasType Γ₂ R_top (relType (.cvar 0)) := by
    simpa only [show R_top.shiftT1 = R_top from rfl, shiftT1_relType, shiftT1_cvar] using
      HasType.weakTerm (.weakTerm hR_top hσ₁) hσ₁'
  have hBetaR : BetaConv (.app (.app R_top (.tvar 1)) (.tvar 0)) topType :=
    ((BetaStep.betaTerm (.cvar 0) (.lam .term (.cvar 0) topType) (.tvar 1)).toBetaConv.app
      (.refl (.tvar 0))).trans (BetaStep.betaTerm (.cvar 0) topType (.tvar 0)).toBetaConv
  have hEqTerm : HasType Γ₂ (.app (.app (.app eqPf.shiftT1.shiftT1 (.tvar 1)) (.tvar 0)) topIntro)
      (leibnizEq (substQuot Q.quotBody (.cvar 0) R_top)
        (.app (.app (.app Q.clsTerm (.cvar 0)) R_top) (.tvar 1))
        (.app (.app (.app Q.clsTerm (.cvar 0)) R_top) (.tvar 0))) :=
    HasType.app_arr heqPf_xy (.conv hΓ₂.hasType_topIntro
      (HasType.app_arr (HasType.app_arr hR_top₂ hx₂) hy₂) isSort_star hBetaR.symm)
  let tVal := evalTerm M trueTerm ρ₀; let fVal := evalTerm M falseTerm ρ₀
  let ξ : ℕ → ConstructorVal M.Carrier := consVal (.polyset Set.univ) ξ₀
  let ρ := consVal fVal (consVal tVal ρ₀)
  have hc0_mem : ∀ ρ', (evalCtor M (.cvar 0) ξ ρ').Mem M.polysets .star := fun _ ↦ by
    rw [evalCtor_cvar]; dsimp only [ξ]; rw [consVal_zero, ConstructorVal.mem_polyset_star_iff]
    exact PolysetStructure.mem_full_iff.mpr trivial
  have hΓ₂_mod : ModelsCtx M Γ₂ ξ ρ :=
    (((ModelsCtx.nil M ξ₀ ρ₀).consCtor_star (PolysetStructure.mem_full_iff.mpr trivial)).consTerm
        (hc0_mem ρ₀) (by rw [evalCtor_cvar, consVal_zero]; trivial)).consTerm
      (hc0_mem (consVal tVal ρ₀)) (by rw [evalCtor_cvar, consVal_zero]; trivial)
  have hSemEq := evalTerm_eq_of_hasType_leibnizEq hEqTerm M hΓ₂_mod
  have hclsTy := hasType_star_of_hasType_pi_ctor Q.clsTerm_ty
  rw [evalTerm_app_of_term M (q := .tvar 1) rfl, evalTerm_app_of_term M (q := .tvar 0) rfl,
    evalTerm_app_of_ctor M (rfl : R_top.headClass = .ctor),
    evalTerm_app_of_ctor M (Q := .cvar 0) rfl, evalTerm_tvar, evalTerm_tvar,
    evalTerm_eq_of_closed Q.clsTerm_ty (Q.clsTerm_ty.headClass_term hclsTy) M ρ ρ₀] at hSemEq
  dsimp only [ρ] at hSemEq; rw [consVal_succ, consVal_zero, consVal_zero] at hSemEq
  let R_bool : PTerm := .lam .term boolType (.lam .term boolType
    (leibnizEq boolType (.tvar 1) (.tvar 0)))
  have hB := hasType_boolType; have hB1 := HasType.weakTerm hB hB
  have hR_bool : HasType [] R_bool (relType boolType) :=
    .lam_arrTK hB (.arrTK hB .ax) (.lam_arrTK hB1 (WfCtx.consTerm hB).hasType_star
      (hasType_leibnizEq (.weakTerm hB1 hB1) (.weakTerm (.varTerm hB) hB1) (.varTerm hB1)))
  have hBetaRBool : ∀ x y : PTerm,
      BetaConv (.app (.app R_bool x) y) (leibnizEq boolType x y) := fun x y ↦ by
    have h0 : BetaConv (.app (.app R_bool (.tvar 0)) (.tvar 1))
        (leibnizEq boolType (.tvar 0) (.tvar 1)) :=
      ((BetaStep.betaTerm boolType _ (.tvar 0)).toBetaConv.app (.refl (.tvar 1))).trans
        (BetaStep.betaTerm boolType _ (.tvar 1)).toBetaConv
    simpa only [R_bool, subst_app, subst_lam_term, subst_leibnizEq, subst_boolType, subst_tvar,
      liftSubstT_zero, liftSubstT_succ, shiftT1_tvar] using
      h0.subst (σt := fun | 0 => x | _ => y) (σc := cvar) (fun _ ↦ .refl _) (fun _ ↦ .refl _)
  let p : PTerm := .lam .term boolType (.lam .term boolType
    (.lam .term (.app (.app R_bool (.tvar 1)) (.tvar 0)) (.tvar 0)))
  have hp : HasType [] p (respType boolType boolType (idTerm boolType) R_bool) := by
    let Γ_b2 : Ctx := [(.term, boolType), (.term, boolType)]
    have hΓ_b2 : WfCtx Γ_b2 := .consTerm hB1
    have hx := HasType.weakTerm (.varTerm hB) hB1; have hy := HasType.varTerm hB1
    have hRxy := HasType.app_arr (HasType.app_arr (hΓ_b2.hasType_of_nil hR_bool) hx) hy
    have hId := hasType_idTerm hΓ_b2.hasType_boolType
    have hEq := hasType_leibnizEq hΓ_b2.hasType_boolType (HasType.app_arr hId hx)
      (HasType.app_arr hId hy)
    exact .lamTerm (.piTT hB (.piTT hB1 (.arrTT hRxy hEq))) isSort_star
      (.lamTerm (.piTT hB1 (.arrTT hRxy hEq)) isSort_star (.lam_arrTT hRxy hEq
        (.conv (.varTerm hRxy) (.weakTerm hEq hRxy) isSort_star
          ((hBetaRBool (.tvar 2) (.tvar 1)).trans (.leibnizEq (.refl boolType)
            (betaConv_app_idTerm boolType _).symm (betaConv_app_idTerm boolType _).symm)))))
  let fHat := Q.recQuot [] boolType R_bool boolType (idTerm boolType) p
  have hQBool := Q.hasType_substQuot hB hR_bool; have hClsBool := Q.hasType_app_clsTerm hB hR_bool
  have hfHat := Q.recQuot_ty [] boolType R_bool boolType (idTerm boolType) p hB hR_bool hB
    (hasType_idTerm hB) hp
  have hEqBool : ∀ b : PTerm, HasType [] b boolType →
      evalTerm M fHat ρ₀ * (evalTerm M Q.clsTerm ρ₀ * evalTerm M b ρ₀) = evalTerm M b ρ₀ := by
    intro b hb
    have heq := HasType.evalTerm_eq_of_betaConv M
      (HasType.app_arr hfHat (HasType.app_arr hClsBool hb)) hB hb hB
      ((Q.recQuot_beta [] boolType R_bool boolType (idTerm boolType) p b hB hR_bool hB
        (hasType_idTerm hB) hp hb).trans (betaConv_app_idTerm boolType b)) ρ₀
    rwa [evalTerm_app_of_term M ((HasType.app_arr hClsBool hb).headClass_term hQBool),
      evalTerm_app_of_term M (hb.headClass_term hB),
      evalTerm_app_of_ctor M (rfl : R_bool.headClass = .ctor),
      evalTerm_app_of_ctor M (hB.headClass_ctor .ax)] at heq
  have ht_eq_f : tVal = fVal :=
    (hEqBool trueTerm hasType_trueTerm).symm.trans
      (by rw [hSemEq]; exact hEqBool falseTerm hasType_falseTerm)
  let k₁ : M.Carrier := (kComb : LambdaBeta)
  let k₂ : M.Carrier := (LambdaQuot.kStarComb : LambdaBeta)
  have hmul := congrArg (fun b : M.Carrier ↦ b * k₁ * k₂) ht_eq_f
  dsimp only [tVal, fVal] at hmul
  rw [evalTerm_trueTerm_mul_mul, evalTerm_falseTerm_mul_mul] at hmul
  exact LambdaQuot.kComb_ne_kStarComb hmul

/-- Negated nonemptiness form of `isEmpty_parametricQuotientSpec`. -/
theorem not_nonempty_parametricQuotientSpec : ¬ Nonempty ParametricQuotientSpec :=
  not_nonempty_iff.mpr isEmpty_parametricQuotientSpec

/-- Strong parametric quotients (Definition 2.7, items 1–6) are likewise undefinable in
$\lambda P2$. -/
theorem isEmpty_strongParametricQuotientSpec : IsEmpty StrongParametricQuotientSpec :=
  ⟨fun Q ↦ isEmpty_parametricQuotientSpec.false Q.toParametricQuotientSpec⟩

end Theorem4_4

end

end LambdaP2

end Papers.arxiv_2603_04014
