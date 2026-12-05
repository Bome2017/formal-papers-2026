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


public import Papers.arxiv_2603_04014.ExtEval

/-!
# Polyset Soundness, UIP Validity, and Lemma 5.4 Counterexample over $\Lambda\mathsf{id}$

This module formalizes context satisfaction, semantic validity of $\mathsf{UIP}$, soundness of
$\lambda P2 + \mathrm{Id} + \mathsf{UIP}$ and full $\lambda P2^{\Sigma, =, \mathsf{UIP}}$ in polyset
models over $\Lambda\mathsf{id}$, proper-fiber $\Sigma$-soundness in `genIdRefl`, and the
explicit counterexample to the unrestricted statement of Lemma 5.4 under standard Lean axioms,
following Section 5 of Herman Geuvers, *Non-Derivability Results in
Polymorphic Dependent Type Theory* (`arXiv:2603.04014`, v1; EPTCS 441, 2026, pp. 148–165).

All declarations reside in `namespace Papers.arxiv_2603_04014.LambdaP2Ext`.

## Main declarations

* `LambdaP2Ext.ModelsCtx`, `LambdaP2Ext.uip_holds_in_model`, `LambdaP2Ext.soundness_id_uip`,
  `LambdaP2Ext.soundness_full`, `LambdaP2Ext.sigmaForm_mem_genIdRefl_of_proper`: semantic validity
  of $\mathsf{UIP}$, soundness for $\lambda P2 + \mathrm{Id} + \mathsf{UIP}$ in
  any polyset structure with well-defined identity sets, unconditional
  soundness of full $\lambda P2^{\Sigma, =, \mathsf{UIP}}$ in the full polyset model, and
  proper-fiber $\Sigma$-type soundness in `genIdRefl`.
* `LambdaP2Ext.extBoolType`, `LambdaP2Ext.extTrue`, `LambdaP2Ext.extFalse`,
  `LambdaP2Ext.sigmaCounterexampleType`, `LambdaP2Ext.not_isProperFamily_sigmaCounterexample`,
  `LambdaP2Ext.evalExtCtor_sigmaCounterexampleType_notMem_genIdRefl`,
  `LambdaP2Ext.term_soundness_counterexample_in_genIdRefl`: counterexample to the unrestricted
  statement of Lemma 5.4.

## Source correspondence

* `arXiv:2603.04014` (v1), Section 5 (`SBpaper.tex`, lines 1435–1460),
  `\label{lem.uip}`: `LambdaP2Ext.uip_holds_in_model`, `LambdaP2Ext.soundness_id_uip`.
* `arXiv:2603.04014` (v1), Section 5 (`SBpaper.tex`, lines 1380–1383), `\label{lem.soundsig}`:
  `LambdaP2Ext.soundness_full`, `LambdaP2Ext.sigmaForm_mem_genIdRefl_of_proper`,
  `LambdaP2Ext.sigmaCounterexampleType`,
  `LambdaP2Ext.evalExtCtor_sigmaCounterexampleType_notMem_genIdRefl`,
  `LambdaP2Ext.term_soundness_counterexample_in_genIdRefl`.

## Formalization Notes

In `arXiv:2603.04014` (v1), Lemma 5.4 (`\label{lem.soundsig}`, `SBpaper.tex`, lines 1380–1383)
states without proof that `genIdRefl` is sound for all of $\lambda P2^\Sigma$. While Lemma 5.3
correctly proves that `genIdRefl` is closed under `depSum X F` for *proper* families `F`
(`F refl = ∅ → ∀ t ∈ X, F t = ∅`), syntactic type families `x : σ ⊢ τ : ⋆` in $\lambda P2^\Sigma$
need not interpret to proper families in `genIdRefl`: for the closed type
`sigmaCounterexampleType` ($\Sigma x : \mathsf{bool}.\, x =_{\mathsf{bool}} \mathsf{true}$), the
fiber at `reflVal` is empty whereas the fiber at `kComb` contains `iComb`, so its interpretation is
neither empty nor contains `reflVal` (`evalExtCtor_sigmaCounterexampleType_notMem_genIdRefl`), and
eliminating a boolean variable into this $\Sigma$-type yields an open term whose evaluation at
`reflVal` falls outside the empty interpretation of its type
(`term_soundness_counterexample_in_genIdRefl`). Both natural repairs hold and are proved here: full
$\lambda P2^{\Sigma, =, \mathsf{UIP}}$ is unconditionally sound in the full polyset model
(`soundness_full`), and $\Sigma$-formation in `genIdRefl` is sound on proper semantic fiber
families (`sigmaForm_mem_genIdRefl_of_proper`). The paper's main result in Section 5, Theorem
5.11, is stated for $\lambda P2$ extended with identity types and
$\mathsf{UIP}$ (`cfgIdUIP`, without $\Sigma$-types) and relies solely on Lemmas 5.6, 5.7, 5.8, and
5.10, so it is completely unaffected. See `Papers/arxiv_2603_04014/README.md`.
-/

public section

namespace Papers.arxiv_2603_04014

namespace LambdaP2Ext

open CombinatoryAlgebra
open Papers.arxiv_2603_04014.LambdaP2

section Soundness

/-- Context satisfaction $\xi, \rho \models_{\mathcal{P}} \Gamma$ for extended contexts. -/
def ModelsCtx (P : PolysetStructure LambdaId) :
    ExtCtx → (ℕ → ConstructorVal LambdaId) → (ℕ → LambdaId) → Prop
  | [], _, _ => True
  | (.term, U) :: Γ, ξ, ρ =>
      ρ 0 ∈ (evalExtCtor P U ξ (ρ ∘ Nat.succ)).toSet ∧ ModelsCtx P Γ ξ (ρ ∘ Nat.succ)
  | (.ctor, K) :: Γ, ξ, ρ =>
      (ξ 0).Mem P (evalExtKind P K (ξ ∘ Nat.succ) ρ) ∧ ModelsCtx P Γ (ξ ∘ Nat.succ) ρ

/-- Definitional expansion of `ModelsCtx`. -/
theorem modelsCtx_def (P : PolysetStructure LambdaId) (Γ : ExtCtx)
    (ξ : ℕ → ConstructorVal LambdaId) (ρ : ℕ → LambdaId) :
    ModelsCtx P Γ ξ ρ = match Γ with
      | [] => True
      | (.term, U) :: Γ' =>
          ρ 0 ∈ (evalExtCtor P U ξ (ρ ∘ Nat.succ)).toSet ∧ ModelsCtx P Γ' ξ (ρ ∘ Nat.succ)
      | (.ctor, K) :: Γ' =>
          (ξ 0).Mem P (evalExtKind P K (ξ ∘ Nat.succ) ρ) ∧ ModelsCtx P Γ' (ξ ∘ Nat.succ) ρ := by
  cases Γ with | nil => rfl | cons hd _ => rcases hd with ⟨⟨⟩, _⟩ <;> rfl

@[simp, grind =] theorem modelsCtx_nil (P : PolysetStructure LambdaId)
    (ξ : ℕ → ConstructorVal LambdaId) (ρ : ℕ → LambdaId) :
    ModelsCtx P [] ξ ρ ↔ True := by exact Iff.rfl

@[simp, grind =] theorem modelsCtx_consTerm (P : PolysetStructure LambdaId) (U : ExtTerm)
    (Γ : ExtCtx) (ξ : ℕ → ConstructorVal LambdaId) (ρ : ℕ → LambdaId) :
    ModelsCtx P ((.term, U) :: Γ) ξ ρ ↔
      ρ 0 ∈ (evalExtCtor P U ξ (ρ ∘ Nat.succ)).toSet ∧ ModelsCtx P Γ ξ (ρ ∘ Nat.succ) := by
  exact Iff.rfl

@[simp, grind =] theorem modelsCtx_consCtor (P : PolysetStructure LambdaId) (K : ExtTerm)
    (Γ : ExtCtx) (ξ : ℕ → ConstructorVal LambdaId) (ρ : ℕ → LambdaId) :
    ModelsCtx P ((.ctor, K) :: Γ) ξ ρ ↔
      (ξ 0).Mem P (evalExtKind P K (ξ ∘ Nat.succ) ρ) ∧ ModelsCtx P Γ (ξ ∘ Nat.succ) ρ := by
  exact Iff.rfl

theorem modelsCtx_consTerm_consVal {P : PolysetStructure LambdaId} {U : ExtTerm} {Γ : ExtCtx}
    {ξ : ℕ → ConstructorVal LambdaId} {a : LambdaId} {ρ : ℕ → LambdaId}
    (ha : a ∈ (evalExtCtor P U ξ ρ).toSet) (hΓ : ModelsCtx P Γ ξ ρ) :
    ModelsCtx P ((.term, U) :: Γ) ξ (consVal a ρ) := by
  rw [modelsCtx_consTerm, consVal_zero, consVal_comp_succ]; exact ⟨ha, hΓ⟩

theorem modelsCtx_consCtor_consVal {P : PolysetStructure LambdaId} {K : ExtTerm} {Γ : ExtCtx}
    {c : ConstructorVal LambdaId} {ξ : ℕ → ConstructorVal LambdaId} {ρ : ℕ → LambdaId}
    (hc : c.Mem P (evalExtKind P K ξ ρ)) (hΓ : ModelsCtx P Γ ξ ρ) :
    ModelsCtx P ((.ctor, K) :: Γ) (consVal c ξ) ρ := by
  rw [modelsCtx_consCtor, consVal_zero, consVal_comp_succ]; exact ⟨hc, hΓ⟩

private theorem modelsCtx_lookup_term {P : PolysetStructure LambdaId} :
    ∀ {Γ : ExtCtx} {n : ℕ} {T : ExtTerm} {ξ : ℕ → ConstructorVal LambdaId} {ρ : ℕ → LambdaId},
      ModelsCtx P Γ ξ ρ → lookupVar .term Γ n = some T →
        ρ n ∈ (evalExtCtor P T ξ ρ).toSet
  | [], _, _, _, _, _, hl => by simp at hl
  | (.term, U) :: Γ, 0, T, ξ, ρ, hΓ, hl => by
    simp only [lookupVar_term_cons_term_zero, Option.some.injEq] at hl; subst hl
    rw [shiftT1_def, evalExtCtor_ren]; exact hΓ.1
  | (.term, U) :: Γ, n + 1, T, ξ, ρ, hΓ, hl => by
    simp only [lookupVar_term_cons_term_succ, Option.map_eq_some_iff] at hl
    rcases hl with ⟨T₀, hn, rfl⟩
    rw [shiftT1_def, evalExtCtor_ren]; exact modelsCtx_lookup_term hΓ.2 hn
  | (.ctor, K) :: Γ, n, T, ξ, ρ, hΓ, hl => by
    simp only [lookupVar_term_cons_ctor, Option.map_eq_some_iff] at hl
    rcases hl with ⟨T₀, hn, rfl⟩
    rw [shiftC1_def, evalExtCtor_ren]; exact modelsCtx_lookup_term hΓ.2 hn

private theorem modelsCtx_lookup_ctor {P : PolysetStructure LambdaId} :
    ∀ {Γ : ExtCtx} {n : ℕ} {K : ExtTerm} {ξ : ℕ → ConstructorVal LambdaId} {ρ : ℕ → LambdaId},
      ModelsCtx P Γ ξ ρ → lookupVar .ctor Γ n = some K →
        (ξ n).Mem P (evalExtKind P K ξ ρ)
  | [], _, _, _, _, _, hl => by simp at hl
  | (.ctor, K₀) :: Γ, 0, K, ξ, ρ, hΓ, hl => by
    simp only [lookupVar_ctor_cons_ctor_zero, Option.some.injEq] at hl; subst hl
    rw [shiftC1_def, evalExtKind_ren]; exact hΓ.1
  | (.ctor, K₀) :: Γ, n + 1, K, ξ, ρ, hΓ, hl => by
    simp only [lookupVar_ctor_cons_ctor_succ, Option.map_eq_some_iff] at hl
    rcases hl with ⟨K₀', hn, rfl⟩
    rw [shiftC1_def, evalExtKind_ren]; exact modelsCtx_lookup_ctor hΓ.2 hn
  | (.term, U) :: Γ, n, K, ξ, ρ, hΓ, hl => by
    simp only [lookupVar_ctor_cons_term, Option.map_eq_some_iff] at hl
    rcases hl with ⟨K₀, hn, rfl⟩
    rw [shiftT1_def, evalExtKind_ren]; exact modelsCtx_lookup_ctor hΓ.2 hn

/-- **Lemma 5.8** (`\label{lem.uip}`, `SBpaper.tex:1448-1459`): in every polyset model
`(LambdaId, P)` over `LambdaId` (in fact, for every `P : PolysetStructure LambdaId`),
`LambdaId.reflVal` realizes the $\mathsf{UIP}$ type `uipType`. -/
theorem uip_holds_in_model (P : PolysetStructure LambdaId) (ξ : ℕ → ConstructorVal LambdaId)
    (ρ : ℕ → LambdaId) : LambdaId.reflVal ∈ (evalExtCtor P uipType ξ ρ).toSet := by
  rw [uipType_def, evalExtCtor_pi_ctor, ConstructorVal.toSet_polyset,
    evalExtKind_star, Set.mem_iInter]
  intro c
  rw [Set.mem_iInter]
  intro _
  simp only [evalExtCtor_pi_term, evalExtCtor_idTy, evalExtCtor_cvar, evalExtTerm_tvar,
    consVal_zero, consVal_succ, ConstructorVal.toSet_polyset]
  rw [mem_depProd_iff]; intro x hx
  rw [mem_depProd_iff]; intro y _
  rw [mem_depProd_iff]; intro p hp
  rw [mem_depProd_iff]; intro q hq
  rw [LambdaId.reflVal_mul, LambdaId.reflVal_mul, LambdaId.reflVal_mul, LambdaId.reflVal_mul]
  rcases eq_of_mem_semIdSet hp with rfl
  rcases eq_reflVal_of_mem_semIdSet hp with rfl
  rcases eq_reflVal_of_mem_semIdSet hq with rfl
  exact reflVal_mem_semIdSet P (reflVal_mem_semIdSet P hx)

/-- Nonemptiness form of **Lemma 5.8**: `(evalExtCtor P uipType ξ ρ).toSet`
is always nonempty (inhabited by `LambdaId.reflVal`). -/
theorem uip_nonempty_in_model (P : PolysetStructure LambdaId) (ξ : ℕ → ConstructorVal LambdaId)
    (ρ : ℕ → LambdaId) : (evalExtCtor P uipType ξ ρ).toSet.Nonempty :=
  ⟨LambdaId.reflVal, uip_holds_in_model P ξ ρ⟩

private lemma soundness_jRule_case (P : PolysetStructure LambdaId) {cfg : ExtConfig}
    {Γ : ExtCtx} {σ a b q τ c : ExtTerm} (hid : cfg.hasId = true)
    (hσ : HasType cfg false Γ σ .star) (ha : HasType cfg false Γ a σ)
    (hb : HasType cfg false Γ b σ) (hq : HasType cfg false Γ q (.idTy σ a b))
    (hτ : HasType cfg false
      ((.term, .idTy (shiftT1 (shiftT1 σ)) (.tvar 1) (.tvar 0)) ::
        (.term, shiftT1 σ) :: (.term, σ) :: Γ) τ .star)
    (_hc : HasType cfg false Γ c (.pi .term σ (substJRefl τ)))
    (ihq : ∀ ξ ρ, ModelsCtx P Γ ξ ρ →
      evalExtTerm q ρ ∈ (evalExtCtor P (.idTy σ a b) ξ ρ).toSet)
    (ihτ : ∀ ξ ρ,
      ModelsCtx P ((.term, .idTy (shiftT1 (shiftT1 σ)) (.tvar 1) (.tvar 0)) ::
        (.term, shiftT1 σ) :: (.term, σ) :: Γ) ξ ρ →
      (evalExtCtor P τ ξ ρ).Mem P .star)
    (ihc : ∀ ξ ρ, ModelsCtx P Γ ξ ρ →
      evalExtTerm c ρ ∈ (evalExtCtor P (.pi .term σ (substJRefl τ)) ξ ρ).toSet)
    {ξ : ℕ → ConstructorVal LambdaId} {ρ : ℕ → LambdaId} (hΓ : ModelsCtx P Γ ξ ρ) :
    (substJ a b q τ = .box → (evalExtKind P (.jElim c a b q) ξ ρ).WellFormed P) ∧
    (HasType cfg false Γ (substJ a b q τ) .box →
      (evalExtCtor P (.jElim c a b q) ξ ρ).Mem P (evalExtKind P (substJ a b q τ) ξ ρ)) ∧
    (HasType cfg false Γ (substJ a b q τ) .star →
      evalExtTerm (.jElim c a b q) ρ ∈ (evalExtCtor P (substJ a b q τ) ξ ρ).toSet) := by
  refine ⟨fun h ↦ ?_,
    fun hbox ↦ absurd (ExtConv.refl _)
      (not_extConv_of_hasType_box_star hbox (HasType.substJ hσ ha hb hq hτ)),
    fun _ ↦ ?_⟩
  · have h1 := headClass_substJ (headClass_term ha hσ) (headClass_term hb hσ)
      (headClass_term hq (.idForm hid hσ ha hb)) τ
    rw [h, headClass_ctor hτ (.ax hτ.wfCtx)] at h1; cases h1
  let := Classical.propDecidable
  let σ' := (evalExtCtor P σ ξ ρ).toSet
  let C₀ : LambdaId → LambdaId → LambdaId → Set LambdaId := fun x y r ↦
    if r ∈ semIdSet P σ' x y then
      (evalExtCtor P τ ξ (consVal r (consVal y (consVal x ρ)))).toSet
    else ∅
  have hC₀ : ∀ x ∈ σ', ∀ y ∈ σ', ∀ r : LambdaId, C₀ x y r ∈ P := by
    intro x hx y hy r
    by_cases hr : r ∈ semIdSet P σ' x y
    · simp only [C₀, hr, ↓reduceIte]
      have hΓ1 := modelsCtx_consTerm_consVal hx hΓ
      have hΓ2 : ModelsCtx P ((.term, shiftT1 σ) :: (.term, σ) :: Γ) ξ
          (consVal y (consVal x ρ)) :=
        modelsCtx_consTerm_consVal (by simpa [evalExtCtor_shiftT1] using hy) hΓ1
      have hΓ3 : ModelsCtx P
          ((.term, .idTy (shiftT1 (shiftT1 σ)) (.tvar 1) (.tvar 0)) ::
            (.term, shiftT1 σ) :: (.term, σ) :: Γ)
          ξ (consVal r (consVal y (consVal x ρ))) :=
        modelsCtx_consTerm_consVal (by
          simpa [evalExtCtor_idTy, evalExtCtor_shiftT1, evalExtTerm_tvar] using hr) hΓ2
      exact ConstructorVal.toSet_mem_of_mem_star (ihτ ξ _ hΓ3)
    · simp only [C₀, hr, ↓reduceIte, P.empty_mem]
  have hqm : evalExtTerm q ρ ∈ semIdSet P σ' (evalExtTerm a ρ) (evalExtTerm b ρ) := by
    simpa [evalExtCtor_idTy] using ihq ξ ρ hΓ
  have hcm : evalExtTerm c ρ ∈ depProd σ' (fun z ↦ C₀ z z LambdaId.reflVal) := by
    rw [mem_depProd_iff]; intro z hz
    have hrr := reflVal_mem_semIdSet P hz
    simp only [C₀, hrr, ↓reduceIte, ← evalExtCtor_substJRefl]
    have hcm0 := ihc ξ ρ hΓ
    rw [evalExtCtor_pi_term, ConstructorVal.toSet_polyset, mem_depProd_iff] at hcm0
    exact hcm0 z hz
  have hjmem := (mem_semIdSet_iff.mp hqm) C₀ hC₀ (evalExtTerm c ρ) hcm
  simp only [C₀, hqm, ↓reduceIte] at hjmem
  rw [evalExtTerm_jElim, evalExtCtor_substJ P (headClass_term ha hσ) (headClass_term hb hσ)
    (headClass_term hq (.idForm hid hσ ha hb))]
  exact hjmem

private lemma not_hasType_of_conv_box {cfg : ExtConfig} {Γ : ExtCtx} {U s : ExtTerm}
    (hc : ExtConv .box U) (hU : HasType cfg false Γ U s) : False := by
  rcases isChurchRosser_extStep _ _ hc with ⟨D, h1, h2⟩
  rcases Relation.ReflTransGen.cases_head h1 with rfl | ⟨_, hs, _⟩
  · exact not_hasType_box (hU.subject_reduction_rtc h2)
  · cases hs

private theorem soundness_core (P : PolysetStructure LambdaId) {cfg : ExtConfig}
    (hId : cfg.hasId = true → HasWellDefinedId P)
    (hSig : cfg.hasSigma = true → ∀ X ∈ P, ∀ F : LambdaId → Set LambdaId,
      (∀ t ∈ X, F t ∈ P) → depSum X F ∈ P)
    {Γ : ExtCtx} {M T : ExtTerm} (h : HasType cfg false Γ M T) :
    ∀ ξ ρ, ModelsCtx P Γ ξ ρ →
      (T = .box → (evalExtKind P M ξ ρ).WellFormed P) ∧
      (HasType cfg false Γ T .box → (evalExtCtor P M ξ ρ).Mem P (evalExtKind P T ξ ρ)) ∧
      (HasType cfg false Γ T .star → evalExtTerm M ρ ∈ (evalExtCtor P T ξ ρ).toSet) := by
  refine @HasType.rec cfg false (fun _ _ ↦ True)
    (fun Γ₀ M₀ T₀ _ ↦ ∀ ξ ρ, ModelsCtx P Γ₀ ξ ρ →
      (T₀ = .box → (evalExtKind P M₀ ξ ρ).WellFormed P) ∧
      (HasType cfg false Γ₀ T₀ .box → (evalExtCtor P M₀ ξ ρ).Mem P (evalExtKind P T₀ ξ ρ)) ∧
      (HasType cfg false Γ₀ T₀ .star → evalExtTerm M₀ ρ ∈ (evalExtCtor P T₀ ξ ρ).toSet))
    trivial (fun _ _ _ _ ↦ trivial) (fun _ _ _ _ ↦ trivial)
    (fun _ _ ξ ρ _ ↦ ⟨fun _ ↦ by simp, fun hb ↦ absurd hb not_hasType_box,
      fun hs ↦ absurd hs not_hasType_box⟩)
    (fun hwf hl _ ξ ρ hΓ ↦ ⟨fun hB ↦ absurd (hB ▸ hwf.lookup_term hl) not_hasType_box,
      fun hb ↦ absurd (.refl _) (not_extConv_of_hasType_box_star hb (hwf.lookup_term hl)),
      fun _ ↦ by rw [evalExtTerm_tvar]; exact modelsCtx_lookup_term hΓ hl⟩)
    (fun hwf hl _ ξ ρ hΓ ↦ ⟨fun hB ↦ absurd (hB ▸ hwf.lookup_ctor hl) not_hasType_box,
      fun _ ↦ by rw [evalExtCtor_cvar]; exact modelsCtx_lookup_ctor hΓ hl,
      fun hs ↦ absurd (.refl _) (not_extConv_of_hasType_box_star (hwf.lookup_ctor hl) hs)⟩)
    (fun hU hB ihU ihB ξ ρ hΓ ↦ by
      have hUm := (ihU ξ ρ hΓ).2.1 (.ax hU.wfCtx)
      rw [evalExtKind_star] at hUm
      have hUX := ConstructorVal.toSet_mem_of_mem_star hUm
      refine ⟨(fun h ↦ by cases h), fun _ ↦ ?_, fun hs ↦ ?_⟩
      · rw [evalExtCtor_pi_term, evalExtKind_star, ConstructorVal.mem_polyset_star_iff]
        exact P.depProd_mem hUX fun t ht ↦ ConstructorVal.toSet_mem_of_mem_star
          (by simpa only [evalExtKind_star] using
            (ihB ξ (consVal t ρ) (modelsCtx_consTerm_consVal ht hΓ)).2.1 (.ax hB.wfCtx))
      · exact absurd (.refl .star) (not_extConv_of_hasType_box_star (.ax hs.wfCtx) hs))
    (fun hU hB ihU ihB ξ ρ hΓ ↦ by
      have hUm := (ihU ξ ρ hΓ).2.1 (.ax hU.wfCtx)
      rw [evalExtKind_star] at hUm
      refine ⟨fun _ ↦ ?_, fun hb ↦ absurd hb not_hasType_box, fun hs ↦ absurd hs not_hasType_box⟩
      rw [evalExtKind_pi_term_kind P (headClass_kind hB), KindVal.wellFormed_pi]
      exact ⟨ConstructorVal.toSet_mem_of_mem_star hUm, fun t ht ↦
        (ihB ξ (consVal t ρ) (modelsCtx_consTerm_consVal ht hΓ)).1 rfl⟩)
    (fun _ hB _ ihB ξ ρ hΓ ↦ by
      refine ⟨(fun h ↦ by cases h), fun _ ↦ ?_, fun hs ↦ ?_⟩
      · rw [evalExtCtor_pi_ctor, evalExtKind_star, ConstructorVal.mem_polyset_star_iff]
        exact P.iInter_mem fun c ↦ P.iInter_mem fun hc ↦ ConstructorVal.toSet_mem_of_mem_star
          (by simpa only [evalExtKind_star] using
            (ihB (consVal c ξ) ρ (modelsCtx_consCtor_consVal hc hΓ)).2.1 (.ax hB.wfCtx))
      · exact absurd (.refl .star) (not_extConv_of_hasType_box_star (.ax hs.wfCtx) hs))
    (fun _ _ hb _ ihb ξ ρ hΓ ↦ by
      refine ⟨(fun h ↦ by cases h), fun hbox ↦ ?_, fun hstar ↦ ?_⟩
      · rcases hbox.kind_shape with h | ⟨_, _, heq, _, hB⟩
        · cases h
        · injection heq with _ hUU hTT; subst hUU hTT
          rw [evalExtCtor_lam_term_ctor P (headClass_ctor hb hB),
            evalExtKind_pi_term_kind P (headClass_kind hB), ConstructorVal.mem_lam_pi_iff]
          exact fun t ht ↦ (ihb ξ (consVal t ρ) (modelsCtx_consTerm_consVal ht hΓ)).2.1 hB
      · rcases (gen_pi_term hstar).2 with ⟨hT, _⟩ | ⟨_, hc⟩
        · rw [evalExtCtor_pi_term, ConstructorVal.toSet_polyset, mem_depProd_iff]
          intro t ht; rw [evalExtTerm_lam_term_mul (headClass_term hb hT)]
          exact (ihb ξ (consVal t ρ) (modelsCtx_consTerm_consVal ht hΓ)).2.2 hT
        · exact absurd hc.symm not_extConv_star_box)
    (fun _ _ _ ihb ξ ρ hΓ ↦ by
      refine ⟨(fun h ↦ by cases h), fun hbox ↦ ?_, fun hstar ↦ ?_⟩
      · rcases hbox.kind_shape with h | ⟨_, _, heq, _, _⟩
        · cases h
        · injection heq with hs; cases hs
      · have hT := (gen_pi_ctor hstar).2.1
        rw [evalExtCtor_pi_ctor, ConstructorVal.toSet_polyset, Set.mem_iInter]
        intro c
        rw [Set.mem_iInter]
        intro hc
        rw [evalExtTerm_lam_ctor]
        exact (ihb (consVal c ξ) ρ (modelsCtx_consCtor_consVal hc hΓ)).2.2 hT)
    (fun hf ha ihf iha ξ ρ hΓ ↦ by
      refine ⟨fun hEq ↦ ?_, fun hbox ↦ ?_, fun hstar ↦ ?_⟩
      · rcases (hEq ▸ HasType.appTerm hf ha).kind_shape with hK | ⟨_, _, hK, _⟩ <;> cases hK
      · rcases hf.type_correct with h | ⟨_, hs, hPi⟩
        · cases h
        · rcases hs with rfl | rfl
          · rcases (gen_pi_term hPi).2 with ⟨hB, _⟩ | ⟨_, hc⟩
            · exact absurd (ExtConv.refl _) (not_extConv_of_hasType_box_star hbox (hB.substT0 ha))
            · exact absurd hc.symm not_extConv_star_box
          · rcases hPi.kind_shape with h | ⟨_, _, heq, hU, hB⟩
            · cases h
            · injection heq with _ hUU hBB; subst hUU hBB
              rw [evalExtCtor_app, evalExtKind_substT0 P (headClass_term ha hU)]
              have hfm := (ihf ξ ρ hΓ).2.1 hPi
              rw [evalExtKind_pi_term_kind P (headClass_kind hB)] at hfm
              exact ConstructorVal.app_mem_of_mem_pi hfm ((iha ξ ρ hΓ).2.2 hU)
      · rcases hf.type_correct with h | ⟨_, hs, hPi⟩
        · cases h
        · rcases hs with rfl | rfl
          · rcases gen_pi_term hPi with ⟨hU, ⟨hB, _⟩ | ⟨hB, _⟩⟩
            · have hfm := (ihf ξ ρ hΓ).2.2 hPi
              rw [evalExtCtor_pi_term, ConstructorVal.toSet_polyset, mem_depProd_iff] at hfm
              rw [evalExtTerm_app_term (headClass_term hf hPi) (headClass_term ha hU),
                evalExtCtor_substT0 P (headClass_term ha hU)]
              exact hfm _ ((iha ξ ρ hΓ).2.2 hU)
            · exact absurd (ExtConv.refl _) (not_extConv_of_hasType_box_star (hB.substT0 ha) hstar)
          · rcases hPi.kind_shape with h | ⟨_, _, heq, _, hB⟩
            · cases h
            · injection heq with _ hUU hBB; subst hUU hBB
              exact absurd (ExtConv.refl _) (not_extConv_of_hasType_box_star (hB.substT0 ha) hstar))
    (fun hf hP ihf ihP ξ ρ hΓ ↦ by
      refine ⟨fun hEq ↦ ?_, fun hbox ↦ ?_, fun _ ↦ ?_⟩
      · rcases (hEq ▸ HasType.appCtor hf hP).kind_shape with hK | ⟨_, _, hK, _⟩ <;> cases hK
      · rcases hf.type_correct with h | ⟨_, hs, hPi⟩
        · cases h
        · rcases hs with rfl | rfl
          · exact absurd (ExtConv.refl _)
              (not_extConv_of_hasType_box_star hbox ((gen_pi_ctor hPi).2.1.substC0 hP))
          · rcases hPi.kind_shape with h | ⟨_, _, heq, _, _⟩
            · cases h
            · injection heq with hs; cases hs
      · rcases hf.type_correct with h | ⟨_, hs, hPi⟩
        · cases h
        · rcases hs with rfl | rfl
          · have hK := (gen_pi_ctor hPi).1
            have hfm := (ihf ξ ρ hΓ).2.2 hPi
            rw [evalExtCtor_pi_ctor, ConstructorVal.toSet_polyset, Set.mem_iInter] at hfm
            have hPC := headClass_ctor hP hK
            rw [evalExtTerm_app_nonTerm (by rw [hPC]; decide), evalExtCtor_substC0 P hPC]
            exact Set.mem_iInter.mp (hfm _) ((ihP ξ ρ hΓ).2.1 hK)
          · rcases hPi.kind_shape with h | ⟨_, _, heq, _, _⟩
            · cases h
            · injection heq with hs; cases hs)
    (fun {Γ₀ M₀ T₀ U s} _ hM hU hc ihM _ ξ ρ hΓ ↦ by
      refine ⟨fun h ↦ absurd (h ▸ hU) not_hasType_box, fun hbox ↦ ?_, fun hstar ↦ ?_⟩
      · rcases hM.type_correct with h | ⟨_, hs', hT⟩
        · subst h; exact absurd hbox (not_hasType_of_conv_box hc)
        · rcases hs' with rfl | rfl
          · exact absurd hc.symm (not_extConv_of_hasType_box_star hbox hT)
          · rw [← evalExtKind_extConv P hT hbox hc ξ ρ]; exact (ihM ξ ρ hΓ).2.1 hT
      · rcases hM.type_correct with h | ⟨_, hs', hT⟩
        · subst h; exact absurd hstar (not_hasType_of_conv_box hc)
        · rcases hs' with rfl | rfl
          · rw [← evalExtCtor_extConv P hT (.ax hT.wfCtx) hstar (.ax hstar.wfCtx) hc ξ ρ]
            exact (ihM ξ ρ hΓ).2.2 hT
          · exact absurd hc (not_extConv_of_hasType_box_star hT hstar))
    (fun {Γ₀ σ a b} hid hσ _ _ ihσ iha ihb ξ ρ hΓ ↦ by
      refine ⟨(fun h ↦ by cases h), fun _ ↦ ?_, fun hs ↦ ?_⟩
      · rw [evalExtCtor_idTy, evalExtKind_star, ConstructorVal.mem_polyset_star_iff]
        have hσm : (evalExtCtor P σ ξ ρ).Mem P .star := by
          simpa only [evalExtKind_star] using (ihσ ξ ρ hΓ).2.1 (.ax hσ.wfCtx)
        exact (hasWellDefinedId_iff.mp (hId hid)) _ (ConstructorVal.toSet_mem_of_mem_star hσm)
          _ ((iha ξ ρ hΓ).2.2 hσ) _ ((ihb ξ ρ hΓ).2.2 hσ)
      · exact absurd (.refl .star) (not_extConv_of_hasType_box_star (.ax hs.wfCtx) hs))
    (fun hid hσ ha _ iha ξ ρ hΓ ↦ by
      refine ⟨(fun h ↦ by cases h),
        fun hb ↦ absurd (ExtConv.refl _)
          (not_extConv_of_hasType_box_star hb (.idForm hid hσ ha ha)),
        fun _ ↦ ?_⟩
      rw [evalExtTerm_refl, evalExtCtor_idTy, ConstructorVal.toSet_polyset]
      exact reflVal_mem_semIdSet P ((iha ξ ρ hΓ).2.2 hσ))
    (fun {Γ₀ σ₀ a₀ b₀ q₀ τ₀ c₀} hid hσ ha hb hq hτ hc _ _ _ ihq ihτ ihc ξ ρ hΓ ↦ by
      have hcPi : HasType cfg false Γ₀ (.pi .term σ₀ (substJRefl τ₀)) .star := by
        rcases hc.type_correct with h | ⟨_, hs, hPi⟩
        · cases h
        · rcases hs with rfl | rfl
          · exact hPi
          · exfalso; rcases hPi.kind_shape with h | ⟨_, _, heq, _, hB⟩
            · cases h
            · injection heq with _ hUU hBB; subst hUU hBB
              have hτC := headClass_ctor hτ (.ax hτ.wfCtx)
              have hk := headClass_kind hB; rw [headClass_substJRefl] at hk; cases hk ▸ hτC
      exact soundness_jRule_case P hid hσ ha hb hq hτ hc
        (fun ξ' ρ' hΓ' ↦ (ihq ξ' ρ' hΓ').2.2 (.idForm hid hσ ha hb))
        (fun ξ' ρ' hΓ' ↦ by simpa only [evalExtKind_star] using (ihτ ξ' ρ' hΓ').2.1 (.ax hτ.wfCtx))
        (fun ξ' ρ' hΓ' ↦ (ihc ξ' ρ' hΓ').2.2 hcPi) hΓ)
    (fun hid _ hwf _ ξ ρ _ ↦ by
      refine ⟨(fun h ↦ by cases h),
        fun hb ↦ absurd (ExtConv.refl _)
          (not_extConv_of_hasType_box_star hb (hasType_uipType hid hwf)),
        fun _ ↦ by rw [evalExtTerm_uipAx]; exact uip_holds_in_model P ξ ρ⟩)
    (fun hsig hσ hτ ihσ ihτ ξ ρ hΓ ↦ by
      have hUm := (ihσ ξ ρ hΓ).2.1 (.ax hσ.wfCtx)
      rw [evalExtKind_star] at hUm
      refine ⟨(fun h ↦ by cases h), fun _ ↦ ?_, fun hs ↦ ?_⟩
      · rw [evalExtCtor_sigma, evalExtKind_star, ConstructorVal.mem_polyset_star_iff]
        exact hSig hsig _ (ConstructorVal.toSet_mem_of_mem_star hUm) _ fun t ht ↦
          ConstructorVal.toSet_mem_of_mem_star
            (by simpa only [evalExtKind_star] using
              (ihτ ξ (consVal t ρ) (modelsCtx_consTerm_consVal ht hΓ)).2.1 (.ax hτ.wfCtx))
      · exact absurd (.refl .star) (not_extConv_of_hasType_box_star (.ax hs.wfCtx) hs))
    (fun _ hST ha _ _ iha ihb ξ ρ hΓ ↦ by
      refine ⟨(fun h ↦ by cases h),
        fun hbox ↦ absurd (ExtConv.refl _) (not_extConv_of_hasType_box_star hbox hST),
        fun _ ↦ ?_⟩
      rcases gen_sigma hST with ⟨_, hσ, hτ, _⟩
      rw [evalExtCtor_sigma, ConstructorVal.toSet_polyset, mem_depSum_iff,
        evalExtTerm_pair, LambdaId.fstVal_pairVal, LambdaId.sndVal_pairVal]
      exact ⟨(iha ξ ρ hΓ).2.2 hσ, by
        rw [← evalExtCtor_substT0 P (headClass_term ha hσ)]
        exact (ihb ξ ρ hΓ).2.2 (hτ.substT0 ha)⟩)
    (fun hsig hp ihp ξ ρ hΓ ↦ by
      refine ⟨fun hEq ↦ ?_, fun hbox ↦ ?_, fun _ ↦ ?_⟩
      · rcases (hEq ▸ HasType.fstElim hsig hp).kind_shape with hK | ⟨_, _, hK, _⟩ <;> cases hK
      · rcases hp.type_correct with h | ⟨_, hs, hSig⟩
        · cases h
        · rcases hs with rfl | rfl
          · exact absurd (ExtConv.refl _)
              (not_extConv_of_hasType_box_star hbox (gen_sigma hSig).2.1)
          · rcases hSig.kind_shape with h | ⟨_, _, heq, _, _⟩
            · cases h
            · cases heq
      · rcases hp.type_correct with h | ⟨_, hs, hSig⟩
        · cases h
        · rcases hs with rfl | rfl
          · have hpm := (ihp ξ ρ hΓ).2.2 hSig
            rw [evalExtCtor_sigma, ConstructorVal.toSet_polyset, mem_depSum_iff] at hpm
            rw [evalExtTerm_fst]; exact hpm.1
          · rcases hSig.kind_shape with h | ⟨_, _, heq, _, _⟩
            · cases h
            · cases heq)
    (fun hsig hp ihp ξ ρ hΓ ↦ by
      refine ⟨fun hEq ↦ ?_, fun hbox ↦ ?_, fun _ ↦ ?_⟩
      · rcases (hEq ▸ HasType.sndElim hsig hp).kind_shape with hK | ⟨_, _, hK, _⟩ <;> cases hK
      · rcases hp.type_correct with h | ⟨_, hs, hSig⟩
        · cases h
        · rcases hs with rfl | rfl
          · exact absurd (ExtConv.refl _) (not_extConv_of_hasType_box_star hbox
              ((gen_sigma hSig).2.2.1.substT0 (.fstElim hsig hp)))
          · rcases hSig.kind_shape with h | ⟨_, _, heq, _, _⟩
            · cases h
            · cases heq
      · rcases hp.type_correct with h | ⟨_, hs, hSig⟩
        · cases h
        · rcases hs with rfl | rfl
          · have hpm := (ihp ξ ρ hΓ).2.2 hSig
            rw [evalExtCtor_sigma, ConstructorVal.toSet_polyset, mem_depSum_iff] at hpm
            rw [evalExtTerm_snd,
              evalExtCtor_substT0 P (headClass_term (.fstElim hsig hp) (gen_sigma hSig).2.1),
              evalExtTerm_fst]
            exact hpm.2
          · rcases hSig.kind_shape with h | ⟨_, _, heq, _, _⟩
            · cases h
            · cases heq)
    _ _ _ h

/-- **Lemma 5.7** (`\label{lem.sound}`, `SBpaper.tex:1419-1446`): soundness of $\lambda P2$,
$\lambda P2 + \mathrm{Id}$, and $\lambda P2 + \mathrm{Id} + \mathsf{UIP}$ (`cfg.hasSigma = false`,
for either conversion mode `exactConv`) in any polyset structure `P` over `LambdaId` satisfying
`HasWellDefinedId P`. -/
theorem soundness_id_uip (P : PolysetStructure LambdaId) (hId : HasWellDefinedId P)
    {cfg : ExtConfig} (hSig : cfg.hasSigma = false) {exactConv : Bool}
    {Γ : ExtCtx} {M T : ExtTerm} (h : HasType cfg exactConv Γ M T)
    {ξ : ℕ → ConstructorVal LambdaId} {ρ : ℕ → LambdaId} (hΓ : ModelsCtx P Γ ξ ρ) :
    (T = .box → (evalExtKind P M ξ ρ).WellFormed P) ∧
    (HasType cfg false Γ T .box → (evalExtCtor P M ξ ρ).Mem P (evalExtKind P T ξ ρ)) ∧
    (HasType cfg false Γ T .star → evalExtTerm M ρ ∈ (evalExtCtor P T ξ ρ).toSet) := by
  have h' : HasType cfg false Γ M T := by
    cases exactConv
    · exact h
    · exact h.of_exactConv
  exact soundness_core P (fun _ ↦ hId) (fun hs ↦ absurd hs (by simp [hSig])) h' ξ ρ hΓ

/-- **Sharp Repair 1 for Lemma 5.4**: full
$\lambda P2^{\Sigma, =, \mathsf{UIP}}$ (arbitrary `cfg`, arbitrary `exactConv`) is unconditionally
sound in the full polyset model `PolysetStructure.full LambdaId`. -/
theorem soundness_full {cfg : ExtConfig} {exactConv : Bool} {Γ : ExtCtx} {M T : ExtTerm}
    (h : HasType cfg exactConv Γ M T) {ξ : ℕ → ConstructorVal LambdaId} {ρ : ℕ → LambdaId}
    (hΓ : ModelsCtx (PolysetStructure.full LambdaId) Γ ξ ρ) :
    (T = .box → (evalExtKind (PolysetStructure.full LambdaId) M ξ ρ).WellFormed
      (PolysetStructure.full LambdaId)) ∧
    (HasType cfg false Γ T .box →
      (evalExtCtor (PolysetStructure.full LambdaId) M ξ ρ).Mem (PolysetStructure.full LambdaId)
        (evalExtKind (PolysetStructure.full LambdaId) T ξ ρ)) ∧
    (HasType cfg false Γ T .star →
      evalExtTerm M ρ ∈ (evalExtCtor (PolysetStructure.full LambdaId) T ξ ρ).toSet) := by
  have h' : HasType cfg false Γ M T := by
    cases exactConv
    · exact h
    · exact h.of_exactConv
  exact soundness_core (PolysetStructure.full LambdaId) (fun _ ↦ hasWellDefinedId_full)
    (fun _ _ _ _ _ ↦ PolysetStructure.mem_full_iff.mpr trivial) h' ξ ρ hΓ

/-- **Sharp Repair 2 for Lemma 5.4**: in `genIdRefl`, $\Sigma$-formation
`.sigma σ τ` belongs to `genIdRefl` whenever the base and fiber interpretations lie in `genIdRefl`
and the semantic fiber family is proper (`IsProperFamily`). -/
theorem sigmaForm_mem_genIdRefl_of_proper {σ τ : ExtTerm}
    (ξ : ℕ → ConstructorVal LambdaId) (ρ : ℕ → LambdaId)
    (hσ : (evalExtCtor genIdRefl σ ξ ρ).toSet ∈ genIdRefl)
    (hτ : ∀ t ∈ (evalExtCtor genIdRefl σ ξ ρ).toSet,
      (evalExtCtor genIdRefl τ ξ (consVal t ρ)).toSet ∈ genIdRefl)
    (hprop : IsProperFamily (evalExtCtor genIdRefl σ ξ ρ).toSet
      (fun t ↦ (evalExtCtor genIdRefl τ ξ (consVal t ρ)).toSet)) :
    (evalExtCtor genIdRefl (.sigma σ τ) ξ ρ).Mem genIdRefl .star := by
  rw [evalExtCtor_sigma, ConstructorVal.mem_polyset_star_iff]
  exact depSum_mem_genIdRefl hσ hτ hprop

end Soundness

section BooleansAndErratumCounterexamples

/-- Impredicative boolean type $\mathsf{bool} := \Pi \alpha : \star.\, \alpha \to \alpha \to \alpha$
in `ExtTerm`. -/
def extBoolType : ExtTerm := .pi .ctor .star (extArr (.cvar 0) (extArr (.cvar 0) (.cvar 0)))
theorem extBoolType_def :
    extBoolType = .pi .ctor .star (extArr (.cvar 0) (extArr (.cvar 0) (.cvar 0))) := by rfl
@[simp, grind =] theorem headClass_extBoolType : headClass extBoolType = .ctor := by rfl
@[simp, grind =] theorem ren_extBoolType (rt rc : ℕ → ℕ) :
    ren rt rc extBoolType = extBoolType := by rfl
@[simp, grind =] theorem subst_extBoolType (st sc : ℕ → ExtTerm) :
    subst st sc extBoolType = extBoolType := by rfl

/-- Impredicative boolean $\mathsf{true} := \Lambda \alpha : \star.\, \lambda x, y : \alpha.\, x$ in
`ExtTerm`. -/
def extTrue : ExtTerm :=
  .lam .ctor .star (.lam .term (.cvar 0) (.lam .term (.cvar 0) (.tvar 1)))
theorem extTrue_def :
    extTrue = .lam .ctor .star (.lam .term (.cvar 0) (.lam .term (.cvar 0) (.tvar 1))) := by rfl
@[simp, grind =] theorem headClass_extTrue : headClass extTrue = .term := by rfl
@[simp, grind =] theorem ren_extTrue (rt rc : ℕ → ℕ) : ren rt rc extTrue = extTrue := by rfl
@[simp, grind =] theorem subst_extTrue (st sc : ℕ → ExtTerm) :
    subst st sc extTrue = extTrue := by rfl

/-- Impredicative boolean $\mathsf{false} := \Lambda \alpha : \star.\, \lambda x, y : \alpha.\, y$
in `ExtTerm`. -/
def extFalse : ExtTerm :=
  .lam .ctor .star (.lam .term (.cvar 0) (.lam .term (.cvar 0) (.tvar 0)))
theorem extFalse_def :
    extFalse = .lam .ctor .star (.lam .term (.cvar 0) (.lam .term (.cvar 0) (.tvar 0))) := by rfl
@[simp, grind =] theorem headClass_extFalse : headClass extFalse = .term := by rfl
@[simp, grind =] theorem ren_extFalse (rt rc : ℕ → ℕ) : ren rt rc extFalse = extFalse := by rfl
@[simp, grind =] theorem subst_extFalse (st sc : ℕ → ExtTerm) :
    subst st sc extFalse = extFalse := by rfl

/-- `extBoolType` has sort `.star` in any well-formed context. -/
theorem hasType_extBoolType {cfg : ExtConfig} {exactConv : Bool} {Γ : ExtCtx}
    (hwf : WfCtx cfg exactConv Γ) : HasType cfg exactConv Γ extBoolType .star := by
  have h0 := WfCtx.consCtor hwf (.ax hwf)
  have hα : HasType cfg exactConv ((.ctor, .star) :: Γ) (.cvar 0) .star := .varCtor h0 rfl
  exact .piCT (.ax hwf) (hasType_extArr_any hα (hasType_extArr_any hα hα))

/-- `extTrue` has type `extBoolType` in any well-formed context. -/
theorem hasType_extTrue {cfg : ExtConfig} {exactConv : Bool} {Γ : ExtCtx}
    (hwf : WfCtx cfg exactConv Γ) : HasType cfg exactConv Γ extTrue extBoolType := by
  have h0 := WfCtx.consCtor hwf (.ax hwf)
  have hα : HasType cfg exactConv ((.ctor, .star) :: Γ) (.cvar 0) .star := .varCtor h0 rfl
  have h1 := WfCtx.consTerm h0 hα
  have hα1 : HasType cfg exactConv ((.term, .cvar 0) :: (.ctor, .star) :: Γ) (.cvar 0) .star :=
    .varCtor h1 rfl
  have h2 := WfCtx.consTerm h1 hα1
  have hArr1 : HasType cfg exactConv ((.term, .cvar 0) :: (.ctor, .star) :: Γ)
      (.pi .term (.cvar 0) (ren (liftRen Nat.succ) id (shiftT1 (.cvar 0)))) .star := by
    simpa only [extArr_def, shiftT1_def, ren_pi_term, ren_cvar, liftRen_zero, id_eq] using
      hasType_extArr_any hα1 hα1
  have hArr2 := hasType_extArr_any hα (hasType_extArr_any hα hα)
  have hEq2 : shiftT1 (.cvar 0) = (.cvar 0 : ExtTerm) := by simp [shiftT1_def]
  rw [extTrue_def, extBoolType_def]
  exact .lamCtor (hasType_extBoolType hwf)
    (.lamTerm (.inl rfl) hArr2
      (.lamTerm (.inl rfl) hArr1
        (.varTerm (n := 1) h2 (by simp [hEq2]))))

/-- `extFalse` has type `extBoolType` in any well-formed context. -/
theorem hasType_extFalse {cfg : ExtConfig} {exactConv : Bool} {Γ : ExtCtx}
    (hwf : WfCtx cfg exactConv Γ) : HasType cfg exactConv Γ extFalse extBoolType := by
  have h0 := WfCtx.consCtor hwf (.ax hwf)
  have hα : HasType cfg exactConv ((.ctor, .star) :: Γ) (.cvar 0) .star := .varCtor h0 rfl
  have h1 := WfCtx.consTerm h0 hα
  have hα1 : HasType cfg exactConv ((.term, .cvar 0) :: (.ctor, .star) :: Γ) (.cvar 0) .star :=
    .varCtor h1 rfl
  have h2 := WfCtx.consTerm h1 hα1
  have hArr1 : HasType cfg exactConv ((.term, .cvar 0) :: (.ctor, .star) :: Γ)
      (.pi .term (.cvar 0) (ren (liftRen Nat.succ) id (shiftT1 (.cvar 0)))) .star := by
    simpa only [extArr_def, shiftT1_def, ren_pi_term, ren_cvar, liftRen_zero, id_eq] using
      hasType_extArr_any hα1 hα1
  have hArr2 := hasType_extArr_any hα (hasType_extArr_any hα hα)
  have hEq2 : shiftT1 (.cvar 0) = (.cvar 0 : ExtTerm) := by simp [shiftT1_def]
  rw [extFalse_def, extBoolType_def]
  exact .lamCtor (hasType_extBoolType hwf)
    (.lamTerm (.inl rfl) hArr2
      (.lamTerm (.inl rfl) hArr1
        (.varTerm (n := 0) h2 (by simp [hEq2]))))

@[simp, grind =] theorem evalExtTerm_extTrue (ρ : ℕ → LambdaId) :
    evalExtTerm extTrue ρ = kComb := by
  have hExpr : evalExtTerm extTrue ρ = (sComb : LambdaId) * (kComb * kComb) * iComb := by
    rw [extTrue_def, evalExtTerm_lam_ctor, evalExtTerm_lam2_tvar1]
  have hkk : (kComb : LambdaId) * kComb = LambdaId.lamClass (.lam (.lam (.var 1))) := by
    rw [LambdaId.kComb_eq, LambdaQuot.kTerm_def]
    change LambdaId.lamClass (.lam (.var 1)) * LambdaId.mk (.lam (.lam (.var 1))) = _
    rw [LambdaId.lamClass_mul_mk, LambdaId.lamClass_def]
    simp [LambdaTerm.substZero_def, LambdaTerm.substs_lam, LambdaTerm.substs_var_term,
      LambdaTerm.liftSubst_succ, LambdaTerm.shift1_def]
  have hi : (iComb : LambdaId) = LambdaId.lamClass (.var 0) := by
    rw [iComb_def, LambdaId.kComb_eq, LambdaId.sComb_eq, LambdaQuot.kTerm_def, LambdaQuot.sTerm_def]
    change LambdaId.lamClass
        (.lam (.lam (.app (.app (.var 2) (.var 0)) (.app (.var 1) (.var 0))))) *
      LambdaId.mk (.lam (.lam (.var 1))) * LambdaId.mk (.lam (.lam (.var 1))) = _
    rw [LambdaId.lamClass_mul_mk]
    change LambdaId.lamClass (.lam (.app (.app (.lam (.lam (.var 1))) (.var 0))
      (.app (.var 1) (.var 0)))) * LambdaId.mk (.lam (.lam (.var 1))) = _
    rw [LambdaId.lamClass_mul_mk]
    change LambdaId.mk (.lam (.app (.app (.lam (.lam (.var 1))) (.var 0))
      (.app (.lam (.lam (.var 1))) (.var 0)))) = LambdaId.mk (.lam (.var 0))
    have h1 : IdStep
        (.app (.app (.lam (.lam (.var 1))) (.var 0)) (.app (.lam (.lam (.var 1))) (.var 0)))
        (.app (.lam (.var 1)) (.app (.lam (.lam (.var 1))) (.var 0))) :=
      .appLeft _ (.beta (.lam (.var 1)) (.var 0))
    have h2 : IdStep (.app (.lam (.var 1)) (.app (.lam (.lam (.var 1))) (.var 0))) (.var 0) :=
      .beta (.var 1) _
    exact Quot.sound (IdEqv.lam (.trans _ _ _ (.rel _ _ h1) (.rel _ _ h2)))
  rw [hExpr, hkk, hi, LambdaId.kComb_eq, LambdaId.sComb_eq,
    LambdaQuot.kTerm_def, LambdaQuot.sTerm_def]
  change LambdaId.lamClass
      (.lam (.lam (.app (.app (.var 2) (.var 0)) (.app (.var 1) (.var 0))))) *
    LambdaId.mk (.lam (.lam (.lam (.var 1)))) * LambdaId.mk (.lam (.var 0)) =
    LambdaId.mk (.lam (.lam (.var 1)))
  rw [LambdaId.lamClass_mul_mk]
  change LambdaId.lamClass (.lam (.app (.app (.lam (.lam (.lam (.var 1)))) (.var 0))
    (.app (.var 1) (.var 0)))) * LambdaId.mk (.lam (.var 0)) = LambdaId.mk (.lam (.lam (.var 1)))
  rw [LambdaId.lamClass_mul_mk]
  change LambdaId.mk (.lam (.app (.app (.lam (.lam (.lam (.var 1)))) (.var 0))
    (.app (.lam (.var 0)) (.var 0)))) = LambdaId.mk (.lam (.lam (.var 1)))
  have h1 : IdStep
      (.app (.app (.lam (.lam (.lam (.var 1)))) (.var 0)) (.app (.lam (.var 0)) (.var 0)))
      (.app (.lam (.lam (.var 1))) (.app (.lam (.var 0)) (.var 0))) :=
    .appLeft _ (.beta (.lam (.lam (.var 1))) (.var 0))
  have h2 : IdStep
      (.app (.lam (.lam (.var 1))) (.app (.lam (.var 0)) (.var 0)))
      (.lam (.app (.lam (.var 0)) (.var 1))) :=
    .beta (.lam (.var 1)) (.app (.lam (.var 0)) (.var 0))
  have h3 : IdStep (.lam (.app (.lam (.var 0)) (.var 1))) (.lam (.var 1)) :=
    .lam (.beta (.var 0) (.var 1))
  exact Quot.sound (IdEqv.lam (.trans _ _ _ (.trans _ _ _ (.rel _ _ h1) (.rel _ _ h2))
    (.rel _ _ h3)))

@[simp, grind =] theorem evalExtTerm_extFalse (ρ : ℕ → LambdaId) :
    evalExtTerm extFalse ρ = LambdaId.kStarComb := by
  have hExpr : evalExtTerm extFalse ρ = (kComb : LambdaId) * iComb := by
    rw [extFalse_def, evalExtTerm_lam_ctor, evalExtTerm_lam2_tvar0]
  have hi : (iComb : LambdaId) = LambdaId.lamClass (.var 0) := by
    rw [iComb_def, LambdaId.kComb_eq, LambdaId.sComb_eq, LambdaQuot.kTerm_def, LambdaQuot.sTerm_def]
    change LambdaId.lamClass
        (.lam (.lam (.app (.app (.var 2) (.var 0)) (.app (.var 1) (.var 0))))) *
      LambdaId.mk (.lam (.lam (.var 1))) * LambdaId.mk (.lam (.lam (.var 1))) = _
    rw [LambdaId.lamClass_mul_mk]
    change LambdaId.lamClass (.lam (.app (.app (.lam (.lam (.var 1))) (.var 0))
      (.app (.var 1) (.var 0)))) * LambdaId.mk (.lam (.lam (.var 1))) = _
    rw [LambdaId.lamClass_mul_mk]
    change LambdaId.mk (.lam (.app (.app (.lam (.lam (.var 1))) (.var 0))
      (.app (.lam (.lam (.var 1))) (.var 0)))) = LambdaId.mk (.lam (.var 0))
    have h1 : IdStep
        (.app (.app (.lam (.lam (.var 1))) (.var 0)) (.app (.lam (.lam (.var 1))) (.var 0)))
        (.app (.lam (.var 1)) (.app (.lam (.lam (.var 1))) (.var 0))) :=
      .appLeft _ (.beta (.lam (.var 1)) (.var 0))
    have h2 : IdStep (.app (.lam (.var 1)) (.app (.lam (.lam (.var 1))) (.var 0))) (.var 0) :=
      .beta (.var 1) _
    exact Quot.sound (IdEqv.lam (.trans _ _ _ (.rel _ _ h1) (.rel _ _ h2)))
  rw [hExpr, hi, LambdaId.kComb_eq, LambdaId.kStarComb_def, LambdaQuot.kTerm_def,
    LambdaQuot.kStarTerm_def]
  change LambdaId.lamClass (.lam (.var 1)) * LambdaId.mk (.lam (.var 0)) =
    LambdaId.mk (.lam (.lam (.var 0)))
  rw [LambdaId.lamClass_mul_mk]; rfl

theorem mem_evalExtBoolType_iff (P : PolysetStructure LambdaId)
    (ξ : ℕ → ConstructorVal LambdaId) (ρ : ℕ → LambdaId) (b : LambdaId) :
    b ∈ (evalExtCtor P extBoolType ξ ρ).toSet ↔
      ∀ X ∈ P, ∀ x ∈ X, ∀ y ∈ X, b * x * y ∈ X := by
  rw [extBoolType_def, evalExtCtor_pi_ctor, ConstructorVal.toSet_polyset, evalExtKind_star,
    Set.mem_iInter]
  constructor
  · intro hb X hX x hx y hy
    have hc : (ConstructorVal.polyset X).Mem P .star :=
      (ConstructorVal.mem_polyset_star_iff P X).mpr hX
    have hmem := Set.mem_iInter.mp (hb (.polyset X)) hc
    simp only [extArr_def, evalExtCtor_pi_term, evalExtCtor_cvar, consVal_zero,
      ConstructorVal.toSet_polyset, evalExtCtor_shiftT1, mem_depProd_iff] at hmem
    exact hmem x hx y hy
  · intro hb c
    rw [Set.mem_iInter]; intro hc
    rcases ConstructorVal.mem_star_iff.mp hc with ⟨X, hX, rfl⟩
    simp only [extArr_def, evalExtCtor_pi_term, evalExtCtor_cvar, consVal_zero,
      ConstructorVal.toSet_polyset, evalExtCtor_shiftT1, mem_depProd_iff]
    exact fun x hx y hy ↦ hb X hX x hx y hy

theorem reflVal_mem_evalExtBoolType (ξ : ℕ → ConstructorVal LambdaId) (ρ : ℕ → LambdaId) :
    LambdaId.reflVal ∈ (evalExtCtor genIdRefl extBoolType ξ ρ).toSet := by
  rw [mem_evalExtBoolType_iff]
  intro X hX x hx y _
  rcases mem_genIdRefl_iff.mp hX with rfl | hRefl
  · cases hx
  · rwa [LambdaId.reflVal_mul, LambdaId.reflVal_mul]

theorem kComb_mem_evalExtBoolType (P : PolysetStructure LambdaId)
    (ξ : ℕ → ConstructorVal LambdaId) (ρ : ℕ → LambdaId) :
    (kComb : LambdaId) ∈ (evalExtCtor P extBoolType ξ ρ).toSet := by
  rw [mem_evalExtBoolType_iff]
  intro X _ x hx y _; rwa [kComb_mul_mul]

theorem kStarComb_mem_evalExtBoolType (P : PolysetStructure LambdaId)
    (ξ : ℕ → ConstructorVal LambdaId) (ρ : ℕ → LambdaId) :
    LambdaId.kStarComb ∈ (evalExtCtor P extBoolType ξ ρ).toSet := by
  rw [mem_evalExtBoolType_iff]
  intro X _ x _ y hy; rwa [LambdaId.kStarComb_mul_mul]

/-- Closed counterexample $\Sigma$-type in $\lambda P2^\Sigma$:
$\Sigma x : \mathsf{bool}.\, x =_{\mathsf{bool}} \mathsf{true}$. -/
def sigmaCounterexampleType : ExtTerm :=
  .sigma extBoolType (extLeibnizEq (shiftT1 extBoolType) (.tvar 0) (shiftT1 extTrue))

theorem sigmaCounterexampleType_def : sigmaCounterexampleType =
    .sigma extBoolType
      (extLeibnizEq (shiftT1 extBoolType) (.tvar 0) (shiftT1 extTrue)) := by rfl

/-- `sigmaCounterexampleType` is a closed well-formed type in $\lambda P2^\Sigma$ (`cfgSigma`,
even under verbatim conversion `exactConv = true`). -/
theorem hasType_sigmaCounterexampleType :
    HasType cfgSigma true [] sigmaCounterexampleType .star := by
  have hBool := hasType_extBoolType (cfg := cfgSigma) (exactConv := true) .nil
  have hwf1 := WfCtx.consTerm .nil hBool
  have hBool1 := hasType_extBoolType (cfg := cfgSigma) (exactConv := true) hwf1
  have hTrue1 := hasType_extTrue (cfg := cfgSigma) (exactConv := true) hwf1
  have hShB : shiftT1 extBoolType = extBoolType := by simp [shiftT1_def]
  have hShT : shiftT1 extTrue = extTrue := by simp [shiftT1_def]
  rw [sigmaCounterexampleType_def]
  exact .sigmaForm rfl hBool (hasType_extLeibnizEq_any (hShB ▸ hBool1)
    (.varTerm (n := 0) hwf1 rfl) (hShB ▸ hShT ▸ hTrue1))

/-- The semantic fiber family of `sigmaCounterexampleType` in `genIdRefl` is NOT proper: the fiber
at `reflVal` is empty (`reflVal ≠ kComb`), whereas the fiber at `kComb ∈ ⟦bool⟧` contains
`iComb`. -/
theorem not_isProperFamily_sigmaCounterexample (ξ : ℕ → ConstructorVal LambdaId)
    (ρ : ℕ → LambdaId) :
    ¬ IsProperFamily (evalExtCtor genIdRefl extBoolType ξ ρ).toSet
      (fun t ↦ (evalExtCtor genIdRefl (extLeibnizEq (shiftT1 extBoolType) (.tvar 0)
        (shiftT1 extTrue)) ξ (consVal t ρ)).toSet) := by
  intro hprop
  have hEmpty : (evalExtCtor genIdRefl
      (extLeibnizEq (shiftT1 extBoolType) (.tvar 0) (shiftT1 extTrue))
      ξ (consVal LambdaId.reflVal ρ)).toSet = ∅ := by
    simp only [evalExtCtor_extLeibnizEq_toSet, evalExtTerm_tvar, consVal_zero,
      evalExtTerm_shiftT1, evalExtTerm_extTrue]
    exact leibnizSet_eq_empty_of_ne genIdRefl _ LambdaId.kComb_ne_reflVal.symm
  have hkEq := (isProperFamily_iff.mp hprop) hEmpty kComb
    (kComb_mem_evalExtBoolType genIdRefl ξ ρ)
  have hiMem : (iComb : LambdaId) ∈ (evalExtCtor genIdRefl
      (extLeibnizEq (shiftT1 extBoolType) (.tvar 0) (shiftT1 extTrue))
      ξ (consVal kComb ρ)).toSet := by
    simp only [evalExtCtor_extLeibnizEq_toSet, evalExtTerm_tvar, consVal_zero,
      evalExtTerm_shiftT1, evalExtTerm_extTrue]
    exact iComb_mem_leibnizSet_self genIdRefl _ kComb
  rw [hkEq] at hiMem; exact hiMem

/-- **Type-level counterexample to literal Lemma 5.4**: the closed
$\lambda P2^\Sigma$-type `sigmaCounterexampleType` has interpretation outside `genIdRefl`! -/
theorem evalExtCtor_sigmaCounterexampleType_notMem_genIdRefl
    (ξ : ℕ → ConstructorVal LambdaId) (ρ : ℕ → LambdaId) :
    (evalExtCtor genIdRefl sigmaCounterexampleType ξ ρ).toSet ∉ genIdRefl := by
  rw [sigmaCounterexampleType_def, evalExtCtor_sigma, ConstructorVal.toSet_polyset,
    mem_genIdRefl_iff, not_or]
  constructor
  · have hpair : LambdaId.pairVal * kComb * iComb ∈
        depSum (evalExtCtor genIdRefl extBoolType ξ ρ).toSet
          (fun t ↦ (evalExtCtor genIdRefl
            (extLeibnizEq (shiftT1 extBoolType) (.tvar 0) (shiftT1 extTrue))
            ξ (consVal t ρ)).toSet) := by
      rw [mem_depSum_iff, LambdaId.fstVal_pairVal, LambdaId.sndVal_pairVal]
      refine ⟨kComb_mem_evalExtBoolType genIdRefl ξ ρ, ?_⟩
      simp only [evalExtCtor_extLeibnizEq_toSet, evalExtTerm_tvar, consVal_zero,
        evalExtTerm_shiftT1, evalExtTerm_extTrue]
      exact iComb_mem_leibnizSet_self genIdRefl _ kComb
    exact Set.Nonempty.ne_empty ⟨_, hpair⟩
  · intro hrefl
    rw [mem_depSum_iff, LambdaId.fstVal_reflVal, LambdaId.sndVal_reflVal] at hrefl
    have hMem := hrefl.2
    simp only [evalExtCtor_extLeibnizEq_toSet, evalExtTerm_tvar, consVal_zero,
      evalExtTerm_shiftT1, evalExtTerm_extTrue] at hMem
    rw [leibnizSet_eq_empty_of_ne genIdRefl _ LambdaId.kComb_ne_reflVal.symm] at hMem
    exact hMem

/-- Open term witness in context `b : extBoolType` eliminating `b` at the polymorphic type
`sigmaCounterexampleType` to produce a proof of `fst (...) =_{bool} true`. -/
def sigmaCounterexampleTerm : ExtTerm :=
  .snd (.app (.app (.app (.tvar 0) (shiftT1 sigmaCounterexampleType))
    (.pair (shiftT1 extTrue) (.lam .ctor (.pi .term (shiftT1 extBoolType) .star)
      (.lam .term (.app (.cvar 0) (shiftC1 (shiftT1 extTrue))) (.tvar 0)))))
    (.pair (shiftT1 extTrue) (.lam .ctor (.pi .term (shiftT1 extBoolType) .star)
      (.lam .term (.app (.cvar 0) (shiftC1 (shiftT1 extTrue))) (.tvar 0)))))

theorem sigmaCounterexampleTerm_def : sigmaCounterexampleTerm =
    .snd (.app (.app (.app (.tvar 0) (shiftT1 sigmaCounterexampleType))
      (.pair (shiftT1 extTrue) (.lam .ctor (.pi .term (shiftT1 extBoolType) .star)
        (.lam .term (.app (.cvar 0) (shiftC1 (shiftT1 extTrue))) (.tvar 0)))))
      (.pair (shiftT1 extTrue) (.lam .ctor (.pi .term (shiftT1 extBoolType) .star)
        (.lam .term (.app (.cvar 0) (shiftC1 (shiftT1 extTrue))) (.tvar 0))))) := by rfl

private lemma sigmaCounterexample_targetTy_hasType :
    let Γ := [(.term, extBoolType)]
    let w0 := ExtTerm.pair (shiftT1 extTrue)
      (.lam .ctor (.pi .term (shiftT1 extBoolType) .star)
        (.lam .term (.app (.cvar 0) (shiftC1 (shiftT1 extTrue))) (.tvar 0)))
    let S0 := ExtTerm.app (.app (.app (.tvar 0) (shiftT1 sigmaCounterexampleType)) w0) w0
    let targetTy := extLeibnizEq (shiftT1 extBoolType) (.fst S0) (shiftT1 extTrue)
    HasType cfgSigma true Γ sigmaCounterexampleTerm targetTy ∧
      HasType cfgSigma true Γ targetTy .star := by
  intro Γ w0 S0 targetTy
  have hBool := hasType_extBoolType (cfg := cfgSigma) (exactConv := true) .nil
  have hwf1 := WfCtx.consTerm .nil hBool
  have hBool1 := hasType_extBoolType (cfg := cfgSigma) (exactConv := true) hwf1
  have hSig1 : HasType cfgSigma true Γ (shiftT1 sigmaCounterexampleType) .star := by
    simpa [shiftT1_def] using hasType_weakenTerm_any hasType_sigmaCounterexampleType hBool
  have hTrue1 : HasType cfgSigma true Γ (shiftT1 extTrue) (shiftT1 extBoolType) := by
    simpa [shiftT1_def] using hasType_extTrue (cfg := cfgSigma) (exactConv := true) hwf1
  have hLeibSelf : HasType cfgSigma true Γ
      (extLeibnizEq (shiftT1 extBoolType) (shiftT1 extTrue) (shiftT1 extTrue)) .star :=
    hasType_extLeibnizEq_any (by simpa [shiftT1_def] using hBool1) hTrue1 hTrue1
  have hK : HasType cfgSigma true Γ (.pi .term (shiftT1 extBoolType) .star) .box :=
    .piTK (by simpa [shiftT1_def] using hBool1)
      (.ax (.consTerm hwf1 (by simpa [shiftT1_def] using hBool1)))
  have hwfK := WfCtx.consCtor hwf1 hK
  have hP : HasType cfgSigma true ((.ctor, .pi .term (shiftT1 extBoolType) .star) :: Γ)
      (.cvar 0) (.pi .term (shiftC1 (shiftT1 extBoolType)) .star) :=
    .varCtor hwfK (by simp [shiftC1_def])
  have hTrueK := hasType_extTrue (cfg := cfgSigma) (exactConv := true) hwfK
  have hPt := hasType_appTerm_star (.cvar 0) (shiftC1 (shiftT1 extTrue)) hP
    (by simpa [shiftC1_def, shiftT1_def] using hTrueK)
  have hReflProof : HasType cfgSigma true Γ
      (.lam .ctor (.pi .term (shiftT1 extBoolType) .star)
        (.lam .term (.app (.cvar 0) (shiftC1 (shiftT1 extTrue))) (.tvar 0)))
      (extLeibnizEq (shiftT1 extBoolType) (shiftT1 extTrue) (shiftT1 extTrue)) := by
    rw [extLeibnizEq_def] at hLeibSelf ⊢
    exact .lamCtor hLeibSelf (.lamTerm (.inl rfl)
      (hasType_extArr_any hPt hPt) (.varTerm (n := 0) (.consTerm hwfK hPt) (by simp [shiftT1_def])))
  have hw0 : HasType cfgSigma true Γ w0 (shiftT1 sigmaCounterexampleType) := by
    have hSig0 : shiftT1 sigmaCounterexampleType = sigmaCounterexampleType := by
      simp [sigmaCounterexampleType_def, shiftT1_def]
    have hShB : shiftT1 extBoolType = extBoolType := by simp [shiftT1_def]
    have hSig' : HasType cfgSigma true Γ sigmaCounterexampleType .star := hSig0 ▸ hSig1
    have hw0' : HasType cfgSigma true Γ w0 sigmaCounterexampleType := by
      have hSigBody : HasType cfgSigma true Γ (.sigma extBoolType
          (extLeibnizEq (shiftT1 extBoolType) (.tvar 0) (shiftT1 extTrue))) .star := by
        rw [← sigmaCounterexampleType_def]; exact hSig'
      rw [sigmaCounterexampleType_def]
      refine .pairIntro rfl hSigBody (hShB ▸ hTrue1) ?_
      have hEq2 : substT0 (shiftT1 extTrue)
          (extLeibnizEq (shiftT1 extBoolType) (.tvar 0) (shiftT1 extTrue)) =
          extLeibnizEq (shiftT1 extBoolType) (shiftT1 extTrue) (shiftT1 extTrue) := by
        simp [substT0_def, shiftT1_def]
      rw [hEq2]; exact hReflProof
    rw [hSig0]; exact hw0'
  have hb0 : HasType cfgSigma true Γ (.tvar 0) (shiftT1 extBoolType) :=
    .varTerm (n := 0) hwf1 rfl
  have hb1 := HasType.appCtor (by simpa [shiftT1_def, extBoolType_def] using hb0) hSig1
  have hb1' : HasType cfgSigma true Γ (.app (.tvar 0) (shiftT1 sigmaCounterexampleType))
      (extArr (shiftT1 sigmaCounterexampleType)
        (extArr (shiftT1 sigmaCounterexampleType) (shiftT1 sigmaCounterexampleType))) := by
    rw [substC0_def, subst_extArr, subst_extArr, subst_cvar] at hb1
    simpa [shiftT1_def] using hb1
  have hb2 : HasType cfgSigma true Γ
      (.app (.app (.tvar 0) (shiftT1 sigmaCounterexampleType)) w0)
      (extArr (shiftT1 sigmaCounterexampleType) (shiftT1 sigmaCounterexampleType)) := by
    have h0 := HasType.appTerm hb1' hw0
    simpa [extArr_def, substT0_shiftT1] using h0
  have hS0 : HasType cfgSigma true Γ S0 (shiftT1 sigmaCounterexampleType) := by
    have h0 := HasType.appTerm hb2 hw0
    simpa [extArr_def, substT0_shiftT1] using h0
  have hSnd : HasType cfgSigma true Γ sigmaCounterexampleTerm targetTy := by
    have h0 := HasType.sndElim rfl
      (by simpa [sigmaCounterexampleType_def, shiftT1_def] using hS0)
    simpa [sigmaCounterexampleTerm_def, S0, w0, targetTy, substT0_def, shiftT1_def] using h0
  have hTgt : HasType cfgSigma true Γ targetTy .star :=
    hasType_extLeibnizEq_any (by simpa [shiftT1_def] using hBool1)
      (.fstElim rfl (by simpa [sigmaCounterexampleType_def, shiftT1_def] using hS0)) hTrue1
  exact ⟨hSnd, hTgt⟩

/-- **Term-level counterexample to literal Lemma 5.4**: in
$\lambda P2^\Sigma$, the open term `sigmaCounterexampleTerm` is well-typed in
`[(.term, extBoolType)]`, yet under `ρ 0 = reflVal`
(`ModelsCtx genIdRefl [(.term, extBoolType)] ξ ρ`), its evaluation `reflVal` does NOT belong to
the empty interpretation of its type `fst (...) =_{bool} true`. -/
theorem term_soundness_counterexample_in_genIdRefl :
    let Γ := [(.term, extBoolType)]
    let w0 := ExtTerm.pair (shiftT1 extTrue)
      (.lam .ctor (.pi .term (shiftT1 extBoolType) .star)
        (.lam .term (.app (.cvar 0) (shiftC1 (shiftT1 extTrue))) (.tvar 0)))
    let S0 := ExtTerm.app (.app (.app (.tvar 0) (shiftT1 sigmaCounterexampleType)) w0) w0
    let targetTy := extLeibnizEq (shiftT1 extBoolType) (.fst S0) (shiftT1 extTrue)
    HasType cfgSigma true Γ sigmaCounterexampleTerm targetTy ∧
    ∃ (ξ : ℕ → ConstructorVal LambdaId) (ρ : ℕ → LambdaId),
      ModelsCtx genIdRefl Γ ξ ρ ∧
      evalExtTerm sigmaCounterexampleTerm ρ ∉ (evalExtCtor genIdRefl targetTy ξ ρ).toSet := by
  intro Γ w0 S0 targetTy
  refine ⟨sigmaCounterexample_targetTy_hasType.1, fun _ ↦ .polyset ∅, fun _ ↦ LambdaId.reflVal,
    ?_, ?_⟩
  · simp [Γ, ModelsCtx, reflVal_mem_evalExtBoolType]
  · have hEvalS0 : evalExtTerm S0 (fun _ ↦ LambdaId.reflVal) = LambdaId.reflVal := by
      have hHead : headClass (shiftT1 sigmaCounterexampleType) ≠ .term := by
        rw [shiftT1_def, headClass_ren, sigmaCounterexampleType_def]; decide
      rw [show S0 = .app (.app (.app (.tvar 0) (shiftT1 sigmaCounterexampleType)) w0) w0 from rfl,
        evalExtTerm_app_term (by simp [headClass_app, headClass_tvar])
          (by simp [w0, headClass_pair]),
        evalExtTerm_app_term (by simp [headClass_app, headClass_tvar])
          (by simp [w0, headClass_pair]),
        evalExtTerm_app_nonTerm hHead, evalExtTerm_tvar, LambdaId.reflVal_mul, LambdaId.reflVal_mul]
    have hEvalFst : evalExtTerm (.fst S0) (fun _ ↦ LambdaId.reflVal) = LambdaId.reflVal := by
      rw [evalExtTerm_fst, hEvalS0, LambdaId.fstVal_reflVal]
    rw [evalExtCtor_extLeibnizEq_toSet, hEvalFst]
    have hShT : evalExtTerm (shiftT1 extTrue) (fun _ ↦ LambdaId.reflVal) = kComb := by
      rw [shiftT1_def, evalExtTerm_ren, evalExtTerm_extTrue]
    rw [hShT, leibnizSet_eq_empty_of_ne genIdRefl _ LambdaId.kComb_ne_reflVal.symm]
    exact Set.notMem_empty _

/-- Direct universally quantified refutation of type-soundness in literal Lemma 5.4
(`\label{lem.soundsig}`, `SBpaper.tex:1380-1383`): even under exact syntactic conversion,
`genIdRefl` does not validate $\lambda P2^\Sigma$ type formation. -/
theorem not_soundness_cfgSigma_type_in_genIdRefl :
    ¬ (∀ {exactConv : Bool} {Γ : ExtCtx} {σ : ExtTerm},
        HasType cfgSigma exactConv Γ σ .star →
        ∀ (ξ : ℕ → ConstructorVal LambdaId) (ρ : ℕ → LambdaId),
          ModelsCtx genIdRefl Γ ξ ρ → (evalExtCtor genIdRefl σ ξ ρ).Mem genIdRefl .star) := by
  intro h
  have hm := h hasType_sigmaCounterexampleType (fun _ ↦ .polyset ∅) (fun _ ↦ LambdaId.reflVal)
    (by simp)
  rw [sigmaCounterexampleType_def, evalExtCtor_sigma, ConstructorVal.mem_polyset_star_iff] at hm
  apply evalExtCtor_sigmaCounterexampleType_notMem_genIdRefl
    (fun _ ↦ .polyset ∅) (fun _ ↦ LambdaId.reflVal)
  rw [sigmaCounterexampleType_def, evalExtCtor_sigma, ConstructorVal.toSet_polyset]
  exact hm

/-- Direct universally quantified refutation of term-soundness in literal Lemma 5.4
(`\label{lem.soundsig}`, `SBpaper.tex:1380-1383`): even under exact syntactic conversion,
`genIdRefl` does not validate $\lambda P2^\Sigma$ term typing. -/
theorem not_soundness_cfgSigma_term_in_genIdRefl :
    ¬ (∀ {exactConv : Bool} {Γ : ExtCtx} {t σ : ExtTerm},
        HasType cfgSigma exactConv Γ t σ → HasType cfgSigma exactConv Γ σ .star →
        ∀ (ξ : ℕ → ConstructorVal LambdaId) (ρ : ℕ → LambdaId),
          ModelsCtx genIdRefl Γ ξ ρ → evalExtTerm t ρ ∈ (evalExtCtor genIdRefl σ ξ ρ).toSet) := by
  intro h
  rcases sigmaCounterexample_targetTy_hasType with ⟨ht, hTgt⟩
  rcases term_soundness_counterexample_in_genIdRefl with ⟨_, ξ, ρ, hΓ, hnot⟩
  exact hnot (h ht hTgt ξ ρ hΓ)

/-- Refutation of type-soundness in literal Lemma 5.4 (`\label{lem.soundsig}`,
`SBpaper.tex:1380-1383`) for EVERY conversion mode `exactConv` (both left-linear `ExtConv` and
verbatim `ExactExtConv`). -/
theorem not_soundness_cfgSigma_type_in_genIdRefl_exactConv (exactConv : Bool) :
    ¬ (∀ {Γ : ExtCtx} {σ : ExtTerm},
        HasType cfgSigma exactConv Γ σ .star →
        ∀ (ξ : ℕ → ConstructorVal LambdaId) (ρ : ℕ → LambdaId),
          ModelsCtx genIdRefl Γ ξ ρ → (evalExtCtor genIdRefl σ ξ ρ).Mem genIdRefl .star) := by
  intro h
  have hTy : HasType cfgSigma exactConv [] sigmaCounterexampleType .star := by
    cases exactConv
    · exact hasType_sigmaCounterexampleType.of_exactConv
    · exact hasType_sigmaCounterexampleType
  have hm := h hTy (fun _ ↦ .polyset ∅) (fun _ ↦ LambdaId.reflVal) (by simp)
  rw [sigmaCounterexampleType_def, evalExtCtor_sigma, ConstructorVal.mem_polyset_star_iff] at hm
  apply evalExtCtor_sigmaCounterexampleType_notMem_genIdRefl
    (fun _ ↦ .polyset ∅) (fun _ ↦ LambdaId.reflVal)
  rw [sigmaCounterexampleType_def, evalExtCtor_sigma, ConstructorVal.toSet_polyset]
  exact hm

/-- Refutation of term-soundness in literal Lemma 5.4 (`\label{lem.soundsig}`,
`SBpaper.tex:1380-1383`) for EVERY conversion mode `exactConv` (both left-linear `ExtConv` and
verbatim `ExactExtConv`). -/
theorem not_soundness_cfgSigma_term_in_genIdRefl_exactConv (exactConv : Bool) :
    ¬ (∀ {Γ : ExtCtx} {t σ : ExtTerm},
        HasType cfgSigma exactConv Γ t σ → HasType cfgSigma exactConv Γ σ .star →
        ∀ (ξ : ℕ → ConstructorVal LambdaId) (ρ : ℕ → LambdaId),
          ModelsCtx genIdRefl Γ ξ ρ → evalExtTerm t ρ ∈ (evalExtCtor genIdRefl σ ξ ρ).toSet) := by
  intro h
  rcases sigmaCounterexample_targetTy_hasType with ⟨htTrue, hTgtTrue⟩
  rcases term_soundness_counterexample_in_genIdRefl with ⟨_, ξ, ρ, hΓ, hnot⟩
  cases exactConv
  · exact hnot (h htTrue.of_exactConv hTgtTrue.of_exactConv ξ ρ hΓ)
  · exact hnot (h htTrue hTgtTrue ξ ρ hΓ)

/-- Standing-hypothesis non-vacuity witness for Lemma 5.4 (`cfgSigma` + `genIdRefl`):
`.pair extTrue extFalse : .sigma extBoolType (shiftT1 extBoolType)` is well-typed in `cfgSigma`
and soundly interpreted inside `genIdRefl`. -/
theorem lemma_5_4_hypotheses_nonvacuous :
    ∃ (Γ : ExtCtx) (t σ : ExtTerm) (ξ : ℕ → ConstructorVal LambdaId) (ρ : ℕ → LambdaId),
      HasType cfgSigma false Γ t σ ∧ HasType cfgSigma false Γ σ .star ∧
      ModelsCtx genIdRefl Γ ξ ρ ∧
      (evalExtCtor genIdRefl σ ξ ρ).Mem genIdRefl .star ∧
      evalExtTerm t ρ ∈ (evalExtCtor genIdRefl σ ξ ρ).toSet := by
  have hBool : HasType cfgSigma false [] extBoolType .star := hasType_extBoolType .nil
  have hBool1 : HasType cfgSigma false [(.term, extBoolType)] (shiftT1 extBoolType) .star :=
    hasType_weakenTerm_star hBool hBool
  have hSig : HasType cfgSigma false [] (.sigma extBoolType (shiftT1 extBoolType)) .star :=
    .sigmaForm rfl hBool hBool1
  have hTrue : HasType cfgSigma false [] extTrue extBoolType := hasType_extTrue .nil
  have hFalse : HasType cfgSigma false [] extFalse (substT0 extTrue (shiftT1 extBoolType)) := by
    rw [substT0_shiftT1]; exact hasType_extFalse .nil
  have hPair : HasType cfgSigma false []
      (.pair extTrue extFalse) (.sigma extBoolType (shiftT1 extBoolType)) :=
    .pairIntro rfl hSig hTrue hFalse
  let ξ : ℕ → ConstructorVal LambdaId := fun _ ↦ .polyset ∅
  let ρ : ℕ → LambdaId := fun _ ↦ LambdaId.reflVal
  have hBoolMem : (evalExtCtor genIdRefl extBoolType ξ ρ).toSet ∈ genIdRefl := by
    rw [mem_genIdRefl_iff]; exact Or.inr (reflVal_mem_evalExtBoolType ξ ρ)
  have hFiber : ∀ t ∈ (evalExtCtor genIdRefl extBoolType ξ ρ).toSet,
      (evalExtCtor genIdRefl (shiftT1 extBoolType) ξ (consVal t ρ)).toSet ∈ genIdRefl := by
    intro t _; rw [evalExtCtor_shiftT1]; exact hBoolMem
  have hProp : IsProperFamily (evalExtCtor genIdRefl extBoolType ξ ρ).toSet
      (fun t ↦ (evalExtCtor genIdRefl (shiftT1 extBoolType) ξ (consVal t ρ)).toSet) := by
    rw [isProperFamily_iff]; intro hEmpty; exfalso; rw [evalExtCtor_shiftT1] at hEmpty
    have hMem := reflVal_mem_evalExtBoolType ξ ρ; rw [hEmpty] at hMem; exact hMem
  have hSigMem : (evalExtCtor genIdRefl (.sigma extBoolType (shiftT1 extBoolType)) ξ ρ).Mem
      genIdRefl .star :=
    sigmaForm_mem_genIdRefl_of_proper ξ ρ hBoolMem hFiber hProp
  have hPairMem : evalExtTerm (.pair extTrue extFalse) ρ ∈
      (evalExtCtor genIdRefl (.sigma extBoolType (shiftT1 extBoolType)) ξ ρ).toSet := by
    rw [evalExtTerm_pair, evalExtCtor_sigma, ConstructorVal.toSet_polyset, mem_depSum_iff,
      LambdaId.fstVal_pairVal, LambdaId.sndVal_pairVal, evalExtTerm_extTrue, evalExtTerm_extFalse,
      evalExtCtor_shiftT1]
    exact ⟨kComb_mem_evalExtBoolType genIdRefl ξ ρ, kStarComb_mem_evalExtBoolType genIdRefl ξ ρ⟩
  exact ⟨[], .pair extTrue extFalse, .sigma extBoolType (shiftT1 extBoolType), ξ, ρ,
    hPair, hSig, (modelsCtx_nil genIdRefl ξ ρ).mpr trivial, hSigMem, hPairMem⟩

end BooleansAndErratumCounterexamples


end LambdaP2Ext

end Papers.arxiv_2603_04014
