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


public import Papers.arxiv_2603_04014.ExtMetatheory
public import Papers.arxiv_2603_04014.LambdaId
public import PaperLib.Computability.TypeTheory.PolysetModel

/-!
# Polyset Configurations, Leibniz Equivalence, and Identity Sets over $\Lambda\mathsf{id}$

This module formalizes extension configurations, syntactic logical equivalence between Leibniz
equality and intensional identity types, proper fiber families, semantic dependent sums, and
semantic identity sets over the $\Lambda\mathsf{id}$ weakly extensional combinatory algebra under
standard Lean axioms, following Section 5 of Herman Geuvers,
*Non-Derivability Results in Polymorphic Dependent Type Theory* (`arXiv:2603.04014`, v1;
EPTCS 441, 2026, pp. 148–165).

All declarations reside in `namespace Papers.arxiv_2603_04014.LambdaP2Ext`.

## Main declarations

* `LambdaP2Ext.cfgPure`, `LambdaP2Ext.cfgId`, `LambdaP2Ext.cfgIdUIP`, `LambdaP2Ext.cfgSigma`,
  `LambdaP2Ext.cfgFull`, `LambdaP2Ext.extLeibnizEq`, `LambdaP2Ext.idToLeibnizTerm`,
  `LambdaP2Ext.leibnizToIdTerm`, `LambdaP2Ext.hasType_idToLeibnizTerm`,
  `LambdaP2Ext.hasType_leibnizToIdTerm`: extension configurations and syntactic logical equivalence
  between Leibniz equality and intensional identity types.
* `LambdaP2Ext.IsProperFamily`, `LambdaP2Ext.depSum`, `LambdaP2Ext.depSum_mem_genIdRefl`:
  properness and semantic dependent sums over `LambdaId`, with closure of `genIdRefl` under proper
  dependent sums (`\label{def.sigmainterp}`, Lemma 5.3).
* `LambdaP2Ext.semIdSet`, `LambdaP2Ext.HasWellDefinedId`, `LambdaP2Ext.reflVal_mem_semIdSet`,
  `LambdaP2Ext.eq_reflVal_of_mem_semIdSet`, `LambdaP2Ext.eq_of_mem_semIdSet`,
  `LambdaP2Ext.semIdSet_eq_singleton_or_empty`, `LambdaP2Ext.hasWellDefinedId_full`,
  `LambdaP2Ext.hasWellDefinedId_genIdRefl`: semantic identity sets and well-definedness in the
  full and $\{\mathsf{refl}\}$-generated polyset models.

## Source correspondence

* `arXiv:2603.04014` (v1), Section 5 (`SBpaper.tex`, lines 1343–1394), `\label{def.sigmainterp}`
  and logical equivalence remark: `LambdaP2Ext.IsProperFamily`, `LambdaP2Ext.depSum`,
  `LambdaP2Ext.depSum_mem_genIdRefl`, `LambdaP2Ext.extLeibnizEq`,
  `LambdaP2Ext.hasType_idToLeibnizTerm`, `LambdaP2Ext.hasType_leibnizToIdTerm`.
* `arXiv:2603.04014` (v1), Section 5 (`SBpaper.tex`, lines 1395–1435),
  `\label{lem.interp-id}`: `LambdaP2Ext.semIdSet`, `LambdaP2Ext.HasWellDefinedId`,
  `LambdaP2Ext.hasWellDefinedId_full`, `LambdaP2Ext.hasWellDefinedId_genIdRefl`.
-/

public section

namespace Papers.arxiv_2603_04014

namespace LambdaP2Ext

open CombinatoryAlgebra
open Papers.arxiv_2603_04014.LambdaP2

section ConfigsAndLeibniz

/-- Configuration for pure $\lambda P2$ with no optional extensions enabled. -/
@[expose] def cfgPure : ExtConfig := { hasId := false, hasSigma := false, hasUIP := false }
theorem cfgPure_def : cfgPure = { hasId := false, hasSigma := false, hasUIP := false } := by rfl
@[simp, grind =] theorem cfgPure_hasId : cfgPure.hasId = false := by rfl
@[simp, grind =] theorem cfgPure_hasSigma : cfgPure.hasSigma = false := by rfl
@[simp, grind =] theorem cfgPure_hasUIP : cfgPure.hasUIP = false := by rfl

/-- Configuration for $\lambda P2$ extended with intensional identity types. -/
@[expose] def cfgId : ExtConfig := { hasId := true, hasSigma := false, hasUIP := false }
theorem cfgId_def : cfgId = { hasId := true, hasSigma := false, hasUIP := false } := by rfl
@[simp, grind =] theorem cfgId_hasId : cfgId.hasId = true := by rfl
@[simp, grind =] theorem cfgId_hasSigma : cfgId.hasSigma = false := by rfl
@[simp, grind =] theorem cfgId_hasUIP : cfgId.hasUIP = false := by rfl

/-- Configuration for $\lambda P2$ extended with intensional identity types and $\mathsf{UIP}$. -/
@[expose] def cfgIdUIP : ExtConfig := { hasId := true, hasSigma := false, hasUIP := true }
theorem cfgIdUIP_def : cfgIdUIP = { hasId := true, hasSigma := false, hasUIP := true } := by rfl
@[simp, grind =] theorem cfgIdUIP_hasId : cfgIdUIP.hasId = true := by rfl
@[simp, grind =] theorem cfgIdUIP_hasSigma : cfgIdUIP.hasSigma = false := by rfl
@[simp, grind =] theorem cfgIdUIP_hasUIP : cfgIdUIP.hasUIP = true := by rfl

/-- Configuration for $\lambda P2^\Sigma$, extending $\lambda P2$ with strong $\Sigma$-types. -/
@[expose] def cfgSigma : ExtConfig := { hasId := false, hasSigma := true, hasUIP := false }
theorem cfgSigma_def : cfgSigma = { hasId := false, hasSigma := true, hasUIP := false } := by rfl
@[simp, grind =] theorem cfgSigma_hasId : cfgSigma.hasId = false := by rfl
@[simp, grind =] theorem cfgSigma_hasSigma : cfgSigma.hasSigma = true := by rfl
@[simp, grind =] theorem cfgSigma_hasUIP : cfgSigma.hasUIP = false := by rfl

/-- Configuration for $\lambda P2^{\Sigma, =, \mathsf{UIP}}$ with all extensions enabled. -/
@[expose] def cfgFull : ExtConfig := { hasId := true, hasSigma := true, hasUIP := true }
theorem cfgFull_def : cfgFull = { hasId := true, hasSigma := true, hasUIP := true } := by rfl
@[simp, grind =] theorem cfgFull_hasId : cfgFull.hasId = true := by rfl
@[simp, grind =] theorem cfgFull_hasSigma : cfgFull.hasSigma = true := by rfl
@[simp, grind =] theorem cfgFull_hasUIP : cfgFull.hasUIP = true := by rfl

@[simp, grind =] theorem ren_extArr (rt rc : ℕ → ℕ) (A B : ExtTerm) :
    ren rt rc (extArr A B) = extArr (ren rt rc A) (ren rt rc B) := by
  simp only [extArr_def, ren_pi_term, shiftT1_def, ren_comp]
  exact congrArg (ExtTerm.pi .term (ren rt rc A)) (ren_ext (fun _ ↦ rfl) (fun _ ↦ rfl) B)

@[simp, grind =] theorem subst_extArr (st sc : ℕ → ExtTerm) (A B : ExtTerm) :
    subst st sc (extArr A B) = extArr (subst st sc A) (subst st sc B) := by
  simp only [extArr_def, subst_pi_term, shiftT1_def, subst_ren, ren_subst]
  exact congrArg (ExtTerm.pi .term (subst st sc A)) (subst_ext (fun _ ↦ rfl) (fun _ ↦ rfl) B)

/-- Impredicative Leibniz equality $t =_\sigma q := \Pi P : \sigma \to \star.\, P\,t \to P\,q$ in
`ExtTerm`. -/
def extLeibnizEq (σ t q : ExtTerm) : ExtTerm :=
  .pi .ctor (.pi .term σ .star)
    (extArr (.app (.cvar 0) (shiftC1 t)) (.app (.cvar 0) (shiftC1 q)))

theorem extLeibnizEq_def (σ t q : ExtTerm) : extLeibnizEq σ t q =
    .pi .ctor (.pi .term σ .star)
      (extArr (.app (.cvar 0) (shiftC1 t)) (.app (.cvar 0) (shiftC1 q))) := by rfl

@[simp, grind =] theorem headClass_extLeibnizEq (σ t q : ExtTerm) :
    headClass (extLeibnizEq σ t q) = .ctor := by rfl

@[simp, grind =] theorem ren_extLeibnizEq (rt rc : ℕ → ℕ) (σ t q : ExtTerm) :
    ren rt rc (extLeibnizEq σ t q) = extLeibnizEq (ren rt rc σ) (ren rt rc t) (ren rt rc q) := by
  simp only [extLeibnizEq_def, ren_pi_ctor, ren_pi_term, ren_star, ren_extArr, ren_app, ren_cvar,
    liftRen_zero, shiftC1_def, ren_comp]
  exact congrArg (ExtTerm.pi .ctor (.pi .term (ren rt rc σ) .star)) (congrArg₂ extArr
    (congrArg (ExtTerm.app (.cvar 0)) (ren_ext (fun _ ↦ rfl) (fun _ ↦ rfl) t))
    (congrArg (ExtTerm.app (.cvar 0)) (ren_ext (fun _ ↦ rfl) (fun _ ↦ rfl) q)))

@[simp, grind =] theorem subst_extLeibnizEq (st sc : ℕ → ExtTerm) (σ t q : ExtTerm) :
    subst st sc (extLeibnizEq σ t q) =
      extLeibnizEq (subst st sc σ) (subst st sc t) (subst st sc q) := by
  simp only [extLeibnizEq_def, subst_pi_ctor, subst_pi_term, subst_star, subst_extArr, subst_app,
    subst_cvar, liftSubstC_zero, shiftC1_def, subst_ren, ren_subst]
  exact congrArg (ExtTerm.pi .ctor (.pi .term (subst st sc σ) .star)) (congrArg₂ extArr
    (congrArg (ExtTerm.app (.cvar 0)) (subst_ext (fun _ ↦ rfl) (fun _ ↦ rfl) t))
    (congrArg (ExtTerm.app (.cvar 0)) (subst_ext (fun _ ↦ rfl) (fun _ ↦ rfl) q)))

private theorem convRel_ren {exactConv : Bool} {M N : ExtTerm} (h : ConvRel exactConv M N)
    (rt rc : ℕ → ℕ) : ConvRel exactConv (ren rt rc M) (ren rt rc N) := by
  cases exactConv with
  | false => exact ExtConv.ren h rt rc
  | true =>
    have hsRen : ∀ {A B}, ExactExtStep A B → ExactExtStep (ren rt rc A) (ren rt rc B) := by
      intro A B hs; induction hs generalizing rt rc with
      | betaTerm _ _ _ => rw [ren_substT0]; exact .betaTerm _ _ _
      | betaCtor _ _ _ => rw [ren_substC0]; exact .betaCtor _ _ _
      | jReflExact _ _ => exact .jReflExact _ _
      | fstPair _ _ => exact .fstPair _ _ | sndPair _ _ => exact .sndPair _ _
      | @piDom s _ _ _ _ ih => cases s <;> exact .piDom _ (ih _ _)
      | piBody s _ _ ih => cases s <;> exact .piBody _ _ (ih _ _)
      | @lamDom s _ _ _ _ ih => cases s <;> exact .lamDom _ (ih _ _)
      | lamBody s _ _ ih => cases s <;> exact .lamBody _ _ (ih _ _)
      | appLeft _ _ ih => exact .appLeft _ (ih _ _)
      | appRight _ _ ih => exact .appRight _ (ih _ _)
      | idTyTy _ _ _ ih => exact .idTyTy _ _ (ih _ _)
      | idTyLeft _ _ _ ih => exact .idTyLeft _ _ (ih _ _)
      | idTyRight _ _ _ ih => exact .idTyRight _ _ (ih _ _)
      | jElimC _ _ _ _ ih => exact .jElimC _ _ _ (ih _ _)
      | jElimA _ _ _ _ ih => exact .jElimA _ _ _ (ih _ _)
      | jElimB _ _ _ _ ih => exact .jElimB _ _ _ (ih _ _)
      | jElimQ _ _ _ _ ih => exact .jElimQ _ _ _ (ih _ _)
      | sigmaDom _ _ ih => exact .sigmaDom _ (ih _ _)
      | sigmaBody _ _ ih => exact .sigmaBody _ (ih _ _)
      | pairFst _ _ ih => exact .pairFst _ (ih _ _)
      | pairSnd _ _ ih => exact .pairSnd _ (ih _ _)
      | fstArg _ ih => exact .fstArg (ih _ _) | sndArg _ ih => exact .sndArg (ih _ _)
    induction h with
    | rel _ _ hs => exact .rel _ _ (hsRen hs) | refl _ => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

private theorem renTyped_liftTerm_local {rt rc : ℕ → ℕ} {Γ Δ : ExtCtx} (h : RenTyped rt rc Γ Δ)
    (U : ExtTerm) :
    RenTyped (liftRen rt) rc ((.term, U) :: Γ) ((.term, ren rt rc U) :: Δ) := by
  refine ⟨fun n T hn ↦ ?_, fun n K hn ↦ ?_⟩
  · cases n with
    | zero =>
      simp only [lookupVar_term_cons_term_zero, Option.some.injEq] at hn; subst hn
      simp only [liftRen_zero, lookupVar_term_cons_term_zero, Option.some.injEq, shiftT1_def,
        ren_comp]; exact ren_ext (fun _ ↦ rfl) (fun _ ↦ rfl) U
    | succ k =>
      simp only [lookupVar_term_cons_term_succ, Option.map_eq_some_iff] at hn
      rcases hn with ⟨T₀, hk, rfl⟩
      simp only [liftRen_succ, lookupVar_term_cons_term_succ, h.1 k T₀ hk, Option.map_some,
        Option.some.injEq, shiftT1_def, ren_comp]; exact ren_ext (fun _ ↦ rfl) (fun _ ↦ rfl) T₀
  · simp only [lookupVar_ctor_cons_term, Option.map_eq_some_iff] at hn
    rcases hn with ⟨K₀, hk, rfl⟩
    simp only [lookupVar_ctor_cons_term, h.2 n K₀ hk, Option.map_some, Option.some.injEq,
      shiftT1_def, ren_comp]; exact ren_ext (fun _ ↦ rfl) (fun _ ↦ rfl) K₀

private theorem renTyped_liftCtor_local {rt rc : ℕ → ℕ} {Γ Δ : ExtCtx} (h : RenTyped rt rc Γ Δ)
    (K : ExtTerm) :
    RenTyped rt (liftRen rc) ((.ctor, K) :: Γ) ((.ctor, ren rt rc K) :: Δ) := by
  refine ⟨fun n T hn ↦ ?_, fun n K' hn ↦ ?_⟩
  · simp only [lookupVar_term_cons_ctor, Option.map_eq_some_iff] at hn
    rcases hn with ⟨T₀, hk, rfl⟩
    simp only [lookupVar_term_cons_ctor, h.1 n T₀ hk, Option.map_some, Option.some.injEq,
      shiftC1_def, ren_comp]; exact ren_ext (fun _ ↦ rfl) (fun _ ↦ rfl) T₀
  · cases n with
    | zero =>
      simp only [lookupVar_ctor_cons_ctor_zero, Option.some.injEq] at hn; subst hn
      simp only [liftRen_zero, lookupVar_ctor_cons_ctor_zero, Option.some.injEq, shiftC1_def,
        ren_comp]; exact ren_ext (fun _ ↦ rfl) (fun _ ↦ rfl) K
    | succ k =>
      simp only [lookupVar_ctor_cons_ctor_succ, Option.map_eq_some_iff] at hn
      rcases hn with ⟨K₀, hk, rfl⟩
      simp only [liftRen_succ, lookupVar_ctor_cons_ctor_succ, h.2 k K₀ hk, Option.map_some,
        Option.some.injEq, shiftC1_def, ren_comp]; exact ren_ext (fun _ ↦ rfl) (fun _ ↦ rfl) K₀

private theorem renTyped_shiftT1_local {rt rc : ℕ → ℕ} {Γ Δ : ExtCtx} (h : RenTyped rt rc Γ Δ)
    (V : ExtTerm) : RenTyped (Nat.succ ∘ rt) rc Γ ((.term, V) :: Δ) :=
  ⟨fun n T hn ↦ by simp [h.1 n T hn, shiftT1_def], fun n K hn ↦ by simp [h.2 n K hn, shiftT1_def]⟩

private theorem hasType_ren_any {cfg : ExtConfig} {exactConv : Bool} {Γ Δ : ExtCtx}
    {M T : ExtTerm} (h : HasType cfg exactConv Γ M T) {rt rc : ℕ → ℕ}
    (hΔ : WfCtx cfg exactConv Δ) (hr : RenTyped rt rc Γ Δ) :
    HasType cfg exactConv Δ (ren rt rc M) (ren rt rc T) := by
  let P (Γ₀ : ExtCtx) : Prop := match Γ₀ with
    | [] => True
    | (.term, U) :: Γ' => ∀ {Δ : ExtCtx} {rt rc : ℕ → ℕ}, WfCtx cfg exactConv Δ →
        RenTyped rt rc Γ' Δ → HasType cfg exactConv Δ (ren rt rc U) .star
    | (.ctor, K) :: Γ' => ∀ {Δ : ExtCtx} {rt rc : ℕ → ℕ}, WfCtx cfg exactConv Δ →
        RenTyped rt rc Γ' Δ → HasType cfg exactConv Δ (ren rt rc K) .box
  refine (@HasType.rec cfg exactConv (fun Γ₀ _ ↦ P Γ₀)
    (fun Γ₀ M₀ T₀ _ ↦ P Γ₀ ∧ ∀ {Δ : ExtCtx} {rt rc : ℕ → ℕ}, WfCtx cfg exactConv Δ →
      RenTyped rt rc Γ₀ Δ → HasType cfg exactConv Δ (ren rt rc M₀) (ren rt rc T₀))
    trivial (fun _ _ _ ihT _ _ _ hΔ' hr' ↦ ihT.2 hΔ' hr')
    (fun _ _ _ ihK _ _ _ hΔ' hr' ↦ ihK.2 hΔ' hr') (fun _ ihwf ↦ ⟨ihwf, fun hΔ' _ ↦ .ax hΔ'⟩)
    (fun _ hl ihwf ↦ ⟨ihwf, fun hΔ' hr' ↦ .varTerm hΔ' (hr'.1 _ _ hl)⟩)
    (fun _ hl ihwf ↦ ⟨ihwf, fun hΔ' hr' ↦ .varCtor hΔ' (hr'.2 _ _ hl)⟩)
    (fun _ _ ihU ihB ↦ ⟨ihU.1, fun hΔ' hr' ↦
      let hU' := ihU.2 hΔ' hr'
      .piTT hU' (ihB.2 (.consTerm hΔ' hU') (renTyped_liftTerm_local hr' _))⟩)
    (fun _ _ ihU ihB ↦ ⟨ihU.1, fun hΔ' hr' ↦
      let hU' := ihU.2 hΔ' hr'
      .piTK hU' (ihB.2 (.consTerm hΔ' hU') (renTyped_liftTerm_local hr' _))⟩)
    (fun _ _ ihK ihB ↦ ⟨ihK.1, fun hΔ' hr' ↦
      let hK' := ihK.2 hΔ' hr'
      .piCT hK' (ihB.2 (.consCtor hΔ' hK') (renTyped_liftCtor_local hr' _))⟩)
    (fun {Γ₀ U _ _ s} hs _ _ ihPi ihb ↦ ⟨ihPi.1, fun {_ rt' rc'} hΔ' hr' ↦
      .lamTerm (by rcases hs with rfl | rfl <;> simp) (ihPi.2 hΔ' hr')
        (ihb.2 (.consTerm hΔ' (ihb.1 hΔ' hr')) (renTyped_liftTerm_local hr' U))⟩)
    (fun _ _ ihPi ihb ↦ ⟨ihPi.1, fun hΔ' hr' ↦ .lamCtor (ihPi.2 hΔ' hr')
      (ihb.2 (.consCtor hΔ' (ihb.1 hΔ' hr')) (renTyped_liftCtor_local hr' _))⟩)
    (fun _ _ ihf iha ↦ ⟨ihf.1, fun hΔ' hr' ↦ by
      rw [ren_substT0]; exact .appTerm (ihf.2 hΔ' hr') (iha.2 hΔ' hr')⟩)
    (fun _ _ ihf ihP ↦ ⟨ihf.1, fun hΔ' hr' ↦ by
      rw [ren_substC0]; exact .appCtor (ihf.2 hΔ' hr') (ihP.2 hΔ' hr')⟩)
    (fun {_ _ _ _ s} hs _ _ hc ihM ihU ↦ ⟨ihM.1, fun {_ rt' rc'} hΔ' hr' ↦
      .conv (by rcases hs with rfl | rfl <;> simp) (ihM.2 hΔ' hr') (ihU.2 hΔ' hr')
        (convRel_ren hc rt' rc')⟩)
    (fun hid _ _ _ ihσ iha ihb ↦ ⟨ihσ.1, fun hΔ' hr' ↦
      .idForm hid (ihσ.2 hΔ' hr') (iha.2 hΔ' hr') (ihb.2 hΔ' hr')⟩)
    (fun hid _ _ ihσ iha ↦ ⟨ihσ.1, fun hΔ' hr' ↦ .reflIntro hid (ihσ.2 hΔ' hr') (iha.2 hΔ' hr')⟩)
    (fun {Γ₀ σ a b q τ c} hid _ _ _ _ _ _ ihσ iha ihb ihq ihτ ihc ↦
      ⟨ihσ.1, fun {Δ' rt' rc'} hΔ' hr' ↦ by
        have hσ' := ihσ.2 hΔ' hr'; have hΔ1 := WfCtx.consTerm hΔ' hσ'
        have hσ1 : HasType cfg exactConv ((.term, ren rt' rc' σ) :: Δ')
            (shiftT1 (ren rt' rc' σ)) .star := by
          simpa [shiftT1_def, ren_comp] using ihσ.2 hΔ1 (renTyped_shiftT1_local hr' _)
        have hΔ2 := WfCtx.consTerm hΔ1 hσ1
        have hσ2 : HasType cfg exactConv
            ((.term, shiftT1 (ren rt' rc' σ)) :: (.term, ren rt' rc' σ) :: Δ')
            (shiftT1 (shiftT1 (ren rt' rc' σ))) .star := by
          simpa [shiftT1_def, ren_comp] using ihσ.2 hΔ2
            (renTyped_shiftT1_local (renTyped_shiftT1_local hr' (ren rt' rc' σ))
              (shiftT1 (ren rt' rc' σ)))
        have hid2 := HasType.idForm hid hσ2 (.varTerm (n := 1) hΔ2 rfl) (.varTerm (n := 0) hΔ2 rfl)
        have hEq1 : shiftT1 (ren rt' rc' σ) = ren (liftRen rt') rc' (shiftT1 σ) := by
          simp only [shiftT1_def, ren_comp]; exact ren_ext (fun _ ↦ rfl) (fun _ ↦ rfl) σ
        have hr2 : RenTyped (liftRen (liftRen rt')) rc' ((.term, shiftT1 σ) :: (.term, σ) :: Γ₀)
            ((.term, shiftT1 (ren rt' rc' σ)) :: (.term, ren rt' rc' σ) :: Δ') := by
          rw [hEq1]; exact renTyped_liftTerm_local (renTyped_liftTerm_local hr' σ) (shiftT1 σ)
        have hEq2 : ExtTerm.idTy (shiftT1 (shiftT1 (ren rt' rc' σ))) (.tvar 1) (.tvar 0) =
            ren (liftRen (liftRen rt')) rc' (.idTy (shiftT1 (shiftT1 σ)) (.tvar 1) (.tvar 0)) := by
          simp only [ren_idTy, ren_tvar, liftRen_zero, liftRen_succ, shiftT1_def, ren_comp]
          exact congrArg (ExtTerm.idTy · (.tvar 1) (.tvar 0))
            (ren_ext (fun _ ↦ rfl) (fun _ ↦ rfl) σ)
        have hr3 : RenTyped (liftRen (liftRen (liftRen rt'))) rc'
            ((.term, .idTy (shiftT1 (shiftT1 σ)) (.tvar 1) (.tvar 0)) ::
              (.term, shiftT1 σ) :: (.term, σ) :: Γ₀)
            ((.term, .idTy (shiftT1 (shiftT1 (ren rt' rc' σ))) (.tvar 1) (.tvar 0)) ::
              (.term, shiftT1 (ren rt' rc' σ)) :: (.term, ren rt' rc' σ) :: Δ') := by
          rw [hEq2]; exact renTyped_liftTerm_local hr2 _
        have hc' : HasType cfg exactConv Δ' (ren rt' rc' c)
            (.pi .term (ren rt' rc' σ)
              (substJRefl (ren (liftRen (liftRen (liftRen rt'))) rc' τ))) := by
          rw [← ren_substJRefl]; exact ihc.2 hΔ' hr'
        rw [ren_substJ]; exact .jRule hid hσ' (iha.2 hΔ' hr') (ihb.2 hΔ' hr') (ihq.2 hΔ' hr')
          (ihτ.2 (.consTerm hΔ2 hid2) hr3) hc'⟩)
    (fun hid hu _ ihwf ↦ ⟨ihwf, fun hΔ' _ ↦ by rw [ren_uipType]; exact .uipIntro hid hu hΔ'⟩)
    (fun hsig _ _ ihσ ihτ ↦ ⟨ihσ.1, fun hΔ' hr' ↦
      let hσ' := ihσ.2 hΔ' hr'
      .sigmaForm hsig hσ' (ihτ.2 (.consTerm hΔ' hσ') (renTyped_liftTerm_local hr' _))⟩)
    (fun hsig _ _ _ ihST iha ihb ↦ ⟨ihST.1, fun hΔ' hr' ↦
      .pairIntro hsig (ihST.2 hΔ' hr') (iha.2 hΔ' hr')
        (by rw [← ren_substT0]; exact ihb.2 hΔ' hr')⟩)
    (fun hsig _ ihp ↦ ⟨ihp.1, fun hΔ' hr' ↦ .fstElim hsig (ihp.2 hΔ' hr')⟩)
    (fun hsig _ ihp ↦ ⟨ihp.1, fun hΔ' hr' ↦ by
      rw [ren_substT0]; exact .sndElim hsig (ihp.2 hΔ' hr')⟩)
    _ _ _ h).2 hΔ hr

/-- Term-variable weakening for `HasType` under either conversion mode `exactConv`. -/
theorem hasType_weakenTerm_any {cfg : ExtConfig} {exactConv : Bool} {Γ : ExtCtx}
    {M T U : ExtTerm} (hM : HasType cfg exactConv Γ M T)
    (hU : HasType cfg exactConv Γ U .star) :
    HasType cfg exactConv ((.term, U) :: Γ) (shiftT1 M) (shiftT1 T) := by
  rw [shiftT1_def, shiftT1_def]
  exact hasType_ren_any hM (.consTerm hM.wfCtx hU)
    ⟨fun n A hn ↦ by simp [hn, shiftT1_def], fun n K hn ↦ by simp [hn, shiftT1_def]⟩

/-- Constructor-variable weakening for `HasType` under either conversion mode `exactConv`. -/
theorem hasType_weakenCtor_any {cfg : ExtConfig} {exactConv : Bool} {Γ : ExtCtx}
    {M T K : ExtTerm} (hM : HasType cfg exactConv Γ M T)
    (hK : HasType cfg exactConv Γ K .box) :
    HasType cfg exactConv ((.ctor, K) :: Γ) (shiftC1 M) (shiftC1 T) := by
  rw [shiftC1_def, shiftC1_def]
  exact hasType_ren_any hM (.consCtor hM.wfCtx hK)
    ⟨fun n A hn ↦ by simp [hn, shiftC1_def], fun n B hn ↦ by simp [hn, shiftC1_def]⟩

/-- Term-variable weakening for types (`T = .star`) under either conversion mode `exactConv`. -/
theorem hasType_weakenTerm_star {cfg : ExtConfig} {exactConv : Bool} {Γ : ExtCtx}
    {M U : ExtTerm} (hM : HasType cfg exactConv Γ M .star)
    (hU : HasType cfg exactConv Γ U .star) :
    HasType cfg exactConv ((.term, U) :: Γ) (shiftT1 M) .star := by
  have hw := hasType_weakenTerm_any hM hU; rwa [shiftT1_def (M := .star), ren_star] at hw

/-- Constructor-variable weakening for types (`T = .star`) under either conversion mode. -/
theorem hasType_weakenCtor_star {cfg : ExtConfig} {exactConv : Bool} {Γ : ExtCtx}
    {M K : ExtTerm} (hM : HasType cfg exactConv Γ M .star)
    (hK : HasType cfg exactConv Γ K .box) :
    HasType cfg exactConv ((.ctor, K) :: Γ) (shiftC1 M) .star := by
  have hw := hasType_weakenCtor_any hM hK; rwa [shiftC1_def (M := .star), ren_star] at hw

/-- Formation of non-dependent arrow types `extArr A B` under either conversion mode. -/
theorem hasType_extArr_any {cfg : ExtConfig} {exactConv : Bool} {Γ : ExtCtx}
    {A B : ExtTerm} (hA : HasType cfg exactConv Γ A .star) (hB : HasType cfg exactConv Γ B .star) :
    HasType cfg exactConv Γ (extArr A B) .star := by
  rw [extArr_def]; exact .piTT hA (hasType_weakenTerm_star hB hA)

/-- Application of a predicate `f : Π x : U. ⋆` to `a : U` has sort `.star`. -/
theorem hasType_appTerm_star {cfg : ExtConfig} {exactConv : Bool} {Γ : ExtCtx}
    (f a : ExtTerm) {U : ExtTerm} (hf : HasType cfg exactConv Γ f (.pi .term U .star))
    (ha : HasType cfg exactConv Γ a U) : HasType cfg exactConv Γ (.app f a) .star := by
  have h0 := HasType.appTerm hf ha; rwa [substT0_def, subst_star] at h0

/-- Formation of impredicative Leibniz equality `extLeibnizEq σ t q` under either conversion
mode. -/
theorem hasType_extLeibnizEq_any {cfg : ExtConfig} {exactConv : Bool} {Γ : ExtCtx}
    {σ t q : ExtTerm} (hσ : HasType cfg exactConv Γ σ .star)
    (ht : HasType cfg exactConv Γ t σ) (hq : HasType cfg exactConv Γ q σ) :
    HasType cfg exactConv Γ (extLeibnizEq σ t q) .star := by
  have hK : HasType cfg exactConv Γ (.pi .term σ .star) .box :=
    .piTK hσ (.ax (.consTerm hσ.wfCtx hσ))
  have hP : HasType cfg exactConv ((.ctor, .pi .term σ .star) :: Γ)
      (.cvar 0) (.pi .term (shiftC1 σ) .star) :=
    .varCtor (.consCtor hσ.wfCtx hK) (by simp [shiftC1_def])
  rw [extLeibnizEq_def]
  exact .piCT hK (hasType_extArr_any
    (hasType_appTerm_star (.cvar 0) (shiftC1 t) hP (hasType_weakenCtor_any ht hK))
    (hasType_appTerm_star (.cvar 0) (shiftC1 q) hP (hasType_weakenCtor_any hq hK)))

/-- Witness term for $\Pi x, y : \sigma.\, x =^\sigma y \to x =_\sigma y$
(Section 5, `SBpaper.tex:1388-1391`). -/
def idToLeibnizTerm (σ : ExtTerm) : ExtTerm :=
  let σ3 := shiftT1 (shiftT1 (shiftT1 σ))
  .lam .term σ (.lam .term (shiftT1 σ)
    (.lam .term (.idTy (shiftT1 (shiftT1 σ)) (.tvar 1) (.tvar 0))
      (.lam .ctor (.pi .term σ3 .star)
        (.jElim (.lam .term (shiftC1 σ3) (.lam .term (.app (.cvar 0) (.tvar 0)) (.tvar 0)))
          (.tvar 2) (.tvar 1) (.tvar 0)))))

theorem idToLeibnizTerm_def (σ : ExtTerm) : idToLeibnizTerm σ =
    .lam .term σ (.lam .term (shiftT1 σ)
      (.lam .term (.idTy (shiftT1 (shiftT1 σ)) (.tvar 1) (.tvar 0))
        (.lam .ctor (.pi .term (shiftT1 (shiftT1 (shiftT1 σ))) .star)
          (.jElim (.lam .term (shiftC1 (shiftT1 (shiftT1 (shiftT1 σ))))
              (.lam .term (.app (.cvar 0) (.tvar 0)) (.tvar 0)))
            (.tvar 2) (.tvar 1) (.tvar 0))))) := by rfl

/-- Witness term for $\Pi x, y : \sigma.\, x =_\sigma y \to x =^\sigma y$
(Section 5, `SBpaper.tex:1388-1391`). -/
def leibnizToIdTerm (σ : ExtTerm) : ExtTerm :=
  let σ3 := shiftT1 (shiftT1 (shiftT1 σ))
  .lam .term σ (.lam .term (shiftT1 σ)
    (.lam .term (extLeibnizEq (shiftT1 (shiftT1 σ)) (.tvar 1) (.tvar 0))
      (.app (.app (.tvar 0) (.lam .term σ3 (.idTy (shiftT1 σ3) (.tvar 3) (.tvar 0)))) .refl)))

theorem leibnizToIdTerm_def (σ : ExtTerm) : leibnizToIdTerm σ =
    .lam .term σ (.lam .term (shiftT1 σ)
      (.lam .term (extLeibnizEq (shiftT1 (shiftT1 σ)) (.tvar 1) (.tvar 0))
        (.app (.app (.tvar 0) (.lam .term (shiftT1 (shiftT1 (shiftT1 σ)))
            (.idTy (shiftT1 (shiftT1 (shiftT1 (shiftT1 σ)))) (.tvar 3) (.tvar 0)))) .refl))) := by
  rfl

/-- In $\lambda P2 + \mathrm{Id}$ (under either conversion mode `exactConv`), intensional identity
implies Leibniz equality: $\Gamma \vdash \mathrm{idToLeibnizTerm}\,\sigma :
\Pi x, y : \sigma.\, x =^\sigma y \to x =_\sigma y$. -/
theorem hasType_idToLeibnizTerm {cfg : ExtConfig} {exactConv : Bool} (hid : cfg.hasId = true)
    {Γ : ExtCtx} {σ : ExtTerm} (hσ : HasType cfg exactConv Γ σ .star) :
    HasType cfg exactConv Γ (idToLeibnizTerm σ)
      (.pi .term σ (.pi .term (shiftT1 σ)
        (extArr (.idTy (shiftT1 (shiftT1 σ)) (.tvar 1) (.tvar 0))
          (extLeibnizEq (shiftT1 (shiftT1 σ)) (.tvar 1) (.tvar 0))))) := by
  have hwf1 := WfCtx.consTerm hσ.wfCtx hσ; have hσ1 := hasType_weakenTerm_star hσ hσ
  have hwf2 := WfCtx.consTerm hwf1 hσ1; have hσ2 := hasType_weakenTerm_star hσ1 hσ1
  have hid2 := HasType.idForm hid hσ2 (.varTerm (n := 1) hwf2 rfl) (.varTerm (n := 0) hwf2 rfl)
  have hwf3 := WfCtx.consTerm hwf2 hid2; have hσ3 := hasType_weakenTerm_star hσ2 hid2
  have hK := HasType.piTK hσ3 (.ax (.consTerm hwf3 hσ3))
  have hwf4 := WfCtx.consCtor hwf3 hK; have hσ4 := hasType_weakenCtor_star hσ3 hK
  let Γ4 := (.ctor, .pi .term (shiftT1 (shiftT1 (shiftT1 σ))) .star) ::
    (.term, .idTy (shiftT1 (shiftT1 σ)) (.tvar 1) (.tvar 0)) ::
    (.term, shiftT1 σ) :: (.term, σ) :: Γ
  have hx4 : HasType cfg exactConv Γ4 (.tvar 2) (shiftC1 (shiftT1 (shiftT1 (shiftT1 σ)))) :=
    .varTerm hwf4 (by simp [Γ4, shiftT1_def, shiftC1_def])
  have hy4 : HasType cfg exactConv Γ4 (.tvar 1) (shiftC1 (shiftT1 (shiftT1 (shiftT1 σ)))) :=
    .varTerm hwf4 (by simp [Γ4, shiftT1_def, shiftC1_def])
  have hq4 : HasType cfg exactConv Γ4 (.tvar 0)
      (.idTy (shiftC1 (shiftT1 (shiftT1 (shiftT1 σ)))) (.tvar 2) (.tvar 1)) :=
    .varTerm hwf4 (by simp [Γ4, shiftT1_def, shiftC1_def])
  have hwf4a := WfCtx.consTerm hwf4 hσ4; have hσ4a := hasType_weakenTerm_star hσ4 hσ4
  have hwf4b := WfCtx.consTerm hwf4a hσ4a; have hσ4b := hasType_weakenTerm_star hσ4a hσ4a
  have hid4b := HasType.idForm hid hσ4b (.varTerm (n := 1) hwf4b rfl) (.varTerm (n := 0) hwf4b rfl)
  have hwf4c := WfCtx.consTerm hwf4b hid4b
  have hP4c : HasType cfg exactConv _ (.cvar 0)
      (.pi .term (shiftT1 (shiftT1 (shiftT1 (shiftC1 (shiftT1 (shiftT1 (shiftT1 σ))))))) .star) :=
    .varCtor hwf4c (by simp [shiftT1_def, shiftC1_def])
  have hτ := hasType_extArr_any
    (hasType_appTerm_star (.cvar 0) (.tvar 2) hP4c
      (.varTerm hwf4c (by simp [shiftT1_def, shiftC1_def])))
    (hasType_appTerm_star (.cvar 0) (.tvar 1) hP4c
      (.varTerm hwf4c (by simp [shiftT1_def, shiftC1_def])))
  have hP4a : HasType cfg exactConv _ (.cvar 0)
      (.pi .term (shiftT1 (shiftC1 (shiftT1 (shiftT1 (shiftT1 σ))))) .star) :=
    .varCtor hwf4a (by simp [shiftT1_def, shiftC1_def])
  have hPz4a := hasType_appTerm_star (.cvar 0) (.tvar 0) hP4a
    (.varTerm hwf4a (by simp [shiftT1_def, shiftC1_def]))
  have hPzArr := hasType_extArr_any hPz4a hPz4a
  have hc : HasType cfg exactConv Γ4
      (.lam .term (shiftC1 (shiftT1 (shiftT1 (shiftT1 σ))))
        (.lam .term (.app (.cvar 0) (.tvar 0)) (.tvar 0)))
      (.pi .term (shiftC1 (shiftT1 (shiftT1 (shiftT1 σ))))
        (substJRefl (extArr (.app (.cvar 0) (.tvar 2)) (.app (.cvar 0) (.tvar 1))))) := by
    have hcEq : substJRefl (extArr (.app (.cvar 0) (.tvar 2)) (.app (.cvar 0) (.tvar 1))) =
        extArr (.app (.cvar 0) (.tvar 0)) (.app (.cvar 0) (.tvar 0)) := by simp [substJRefl_def]
    rw [hcEq, extArr_def]
    exact .lamTerm (.inl rfl) (.piTT hσ4 (by rw [← extArr_def]; exact hPzArr))
      (.lamTerm (.inl rfl) (by rw [← extArr_def]; exact hPzArr)
        (.varTerm (n := 0) (.consTerm hwf4a hPz4a) rfl))
  have hj := HasType.jRule hid hσ4 hx4 hy4 hq4 hτ hc
  have hjEq : substJ (.tvar 2) (.tvar 1) (.tvar 0)
      (extArr (.app (.cvar 0) (.tvar 2)) (.app (.cvar 0) (.tvar 1))) =
      extArr (.app (.cvar 0) (.tvar 2)) (.app (.cvar 0) (.tvar 1)) := by simp [substJ_def]
  rw [hjEq] at hj
  have hLeib3 := hasType_extLeibnizEq_any hσ3
    (.varTerm (n := 2) hwf3 (by simp [shiftT1_def]))
    (.varTerm (n := 1) hwf3 (by simp [shiftT1_def]))
  have hEqLeib : shiftT1 (extLeibnizEq (shiftT1 (shiftT1 σ)) (.tvar 1) (.tvar 0)) =
      extLeibnizEq (shiftT1 (shiftT1 (shiftT1 σ))) (.tvar 2) (.tvar 1) := by simp [shiftT1_def]
  have hTy2 : HasType cfg exactConv ((.term, shiftT1 σ) :: (.term, σ) :: Γ)
      (extArr (.idTy (shiftT1 (shiftT1 σ)) (.tvar 1) (.tvar 0))
        (extLeibnizEq (shiftT1 (shiftT1 σ)) (.tvar 1) (.tvar 0))) .star := by
    rw [extArr_def]; exact .piTT hid2 (hEqLeib ▸ hLeib3)
  have hStep4 : HasType cfg exactConv
      ((.term, .idTy (shiftT1 (shiftT1 σ)) (.tvar 1) (.tvar 0)) ::
        (.term, shiftT1 σ) :: (.term, σ) :: Γ)
      (.lam .ctor (.pi .term (shiftT1 (shiftT1 (shiftT1 σ))) .star)
        (.jElim (.lam .term (shiftC1 (shiftT1 (shiftT1 (shiftT1 σ))))
            (.lam .term (.app (.cvar 0) (.tvar 0)) (.tvar 0)))
          (.tvar 2) (.tvar 1) (.tvar 0)))
      (shiftT1 (extLeibnizEq (shiftT1 (shiftT1 σ)) (.tvar 1) (.tvar 0))) := by
    rw [hEqLeib, extLeibnizEq_def, shiftC1_def (M := .tvar 2), ren_tvar,
      shiftC1_def (M := .tvar 1), ren_tvar, id_eq, id_eq]
    exact .lamCtor (by simpa [extLeibnizEq_def, shiftC1_def] using hLeib3) hj
  rw [idToLeibnizTerm_def]
  exact .lamTerm (.inl rfl) (.piTT hσ (.piTT hσ1 hTy2))
    (.lamTerm (.inl rfl) (.piTT hσ1 hTy2)
      (.lamTerm (.inl rfl) hTy2 (by rw [extArr_def] at hTy2; exact hStep4)))

/-- In $\lambda P2 + \mathrm{Id}$ (under either conversion mode `exactConv`), Leibniz equality
implies intensional identity: $\Gamma \vdash \mathrm{leibnizToIdTerm}\,\sigma :
\Pi x, y : \sigma.\, x =_\sigma y \to x =^\sigma y$. -/
theorem hasType_leibnizToIdTerm {cfg : ExtConfig} {exactConv : Bool} (hid : cfg.hasId = true)
    {Γ : ExtCtx} {σ : ExtTerm} (hσ : HasType cfg exactConv Γ σ .star) :
    HasType cfg exactConv Γ (leibnizToIdTerm σ)
      (.pi .term σ (.pi .term (shiftT1 σ)
        (extArr (extLeibnizEq (shiftT1 (shiftT1 σ)) (.tvar 1) (.tvar 0))
          (.idTy (shiftT1 (shiftT1 σ)) (.tvar 1) (.tvar 0))))) := by
  have hwf1 := WfCtx.consTerm hσ.wfCtx hσ; have hσ1 := hasType_weakenTerm_star hσ hσ
  have hwf2 := WfCtx.consTerm hwf1 hσ1; have hσ2 := hasType_weakenTerm_star hσ1 hσ1
  have hLeib2 := hasType_extLeibnizEq_any hσ2
    (.varTerm (n := 1) hwf2 rfl) (.varTerm (n := 0) hwf2 rfl)
  have hwf3 := WfCtx.consTerm hwf2 hLeib2; have hσ3 := hasType_weakenTerm_star hσ2 hLeib2
  let Γ3 := (.term, extLeibnizEq (shiftT1 (shiftT1 σ)) (.tvar 1) (.tvar 0)) ::
    (.term, shiftT1 σ) :: (.term, σ) :: Γ
  have hx3 : HasType cfg exactConv Γ3 (.tvar 2) (shiftT1 (shiftT1 (shiftT1 σ))) :=
    .varTerm hwf3 (by simp [Γ3, shiftT1_def])
  have hy3 : HasType cfg exactConv Γ3 (.tvar 1) (shiftT1 (shiftT1 (shiftT1 σ))) :=
    .varTerm hwf3 (by simp [Γ3, shiftT1_def])
  have hq3 : HasType cfg exactConv Γ3 (.tvar 0)
      (extLeibnizEq (shiftT1 (shiftT1 (shiftT1 σ))) (.tvar 2) (.tvar 1)) :=
    .varTerm hwf3 (by simp [Γ3, shiftT1_def])
  have hwf4 := WfCtx.consTerm hwf3 hσ3; have hσ4 := hasType_weakenTerm_star hσ3 hσ3
  have hPred : HasType cfg exactConv Γ3
      (.lam .term (shiftT1 (shiftT1 (shiftT1 σ)))
        (.idTy (shiftT1 (shiftT1 (shiftT1 (shiftT1 σ)))) (.tvar 3) (.tvar 0)))
      (.pi .term (shiftT1 (shiftT1 (shiftT1 σ))) .star) :=
    .lamTerm (.inr rfl) (.piTK hσ3 (.ax hwf4))
      (.idForm hid hσ4 (.varTerm (n := 3) hwf4 (by simp [Γ3, shiftT1_def]))
        (.varTerm (n := 0) hwf4 rfl))
  have happ1 : HasType cfg exactConv Γ3
      (.app (.tvar 0) (.lam .term (shiftT1 (shiftT1 (shiftT1 σ)))
        (.idTy (shiftT1 (shiftT1 (shiftT1 (shiftT1 σ)))) (.tvar 3) (.tvar 0))))
      (extArr
        (.app (.lam .term (shiftT1 (shiftT1 (shiftT1 σ)))
          (.idTy (shiftT1 (shiftT1 (shiftT1 (shiftT1 σ)))) (.tvar 3) (.tvar 0))) (.tvar 2))
        (.app (.lam .term (shiftT1 (shiftT1 (shiftT1 σ)))
          (.idTy (shiftT1 (shiftT1 (shiftT1 (shiftT1 σ)))) (.tvar 3) (.tvar 0))) (.tvar 1))) := by
    simpa [extLeibnizEq_def, substC0_def, shiftC1_def] using HasType.appCtor hq3 hPred
  have hBetaX : ConvRel exactConv (.idTy (shiftT1 (shiftT1 (shiftT1 σ))) (.tvar 2) (.tvar 2))
      (.app (.lam .term (shiftT1 (shiftT1 (shiftT1 σ)))
        (.idTy (shiftT1 (shiftT1 (shiftT1 (shiftT1 σ)))) (.tvar 3) (.tvar 0))) (.tvar 2)) := by
    have hsub : substT0 (.tvar 2)
        (.idTy (shiftT1 (shiftT1 (shiftT1 (shiftT1 σ)))) (.tvar 3) (.tvar 0)) =
        .idTy (shiftT1 (shiftT1 (shiftT1 σ))) (.tvar 2) (.tvar 2) := by
      rw [substT0_def, subst_idTy, ← substT0_def, substT0_shiftT1]; rfl
    cases exactConv
    · exact Relation.EqvGen.symm _ _ (.rel _ _ (hsub ▸ ExtStep.betaTerm _ _ _))
    · exact Relation.EqvGen.symm _ _ (.rel _ _ (hsub ▸ ExactExtStep.betaTerm _ _ _))
  have hBetaY : ConvRel exactConv
      (.app (.lam .term (shiftT1 (shiftT1 (shiftT1 σ)))
        (.idTy (shiftT1 (shiftT1 (shiftT1 (shiftT1 σ)))) (.tvar 3) (.tvar 0))) (.tvar 1))
      (.idTy (shiftT1 (shiftT1 (shiftT1 σ))) (.tvar 2) (.tvar 1)) := by
    have hsub : substT0 (.tvar 1)
        (.idTy (shiftT1 (shiftT1 (shiftT1 (shiftT1 σ)))) (.tvar 3) (.tvar 0)) =
        .idTy (shiftT1 (shiftT1 (shiftT1 σ))) (.tvar 2) (.tvar 1) := by
      rw [substT0_def, subst_idTy, ← substT0_def, substT0_shiftT1]; rfl
    cases exactConv
    · exact .rel _ _ (hsub ▸ ExtStep.betaTerm _ _ _)
    · exact .rel _ _ (hsub ▸ ExactExtStep.betaTerm _ _ _)
  have hrefl := HasType.conv (.inl rfl) (.reflIntro hid hσ3 hx3)
    (hasType_appTerm_star _ _ hPred hx3) hBetaX
  have happ2 := HasType.conv (.inl rfl)
    (by have h0 := HasType.appTerm happ1 hrefl; rwa [substT0_shiftT1] at h0)
    (.idForm hid hσ3 hx3 hy3) hBetaY
  have hid3Eq : shiftT1 (.idTy (shiftT1 (shiftT1 σ)) (.tvar 1) (.tvar 0)) =
      .idTy (shiftT1 (shiftT1 (shiftT1 σ))) (.tvar 2) (.tvar 1) := by simp [shiftT1_def]
  have hTy2 : HasType cfg exactConv ((.term, shiftT1 σ) :: (.term, σ) :: Γ)
      (extArr (extLeibnizEq (shiftT1 (shiftT1 σ)) (.tvar 1) (.tvar 0))
        (.idTy (shiftT1 (shiftT1 σ)) (.tvar 1) (.tvar 0))) .star :=
    .piTT hLeib2 (hid3Eq ▸ .idForm hid hσ3 hx3 hy3)
  rw [leibnizToIdTerm_def]
  exact .lamTerm (.inl rfl) (.piTT hσ (.piTT hσ1 hTy2))
    (.lamTerm (.inl rfl) (.piTT hσ1 hTy2) (.lamTerm (.inl rfl) hTy2 (hid3Eq ▸ happ2)))

end ConfigsAndLeibniz

section SigmaAndIdentitySets

/-- Definition 5.2: a family $F : X \to \mathcal{P}$ over a subset
$X \subseteq \Lambda\mathsf{id}$ is *proper* if $F(\mathsf{refl}) = \emptyset$ implies
$F(t) = \emptyset$ for every $t \in X$. -/
def IsProperFamily (X : Set LambdaId) (F : LambdaId → Set LambdaId) : Prop :=
  F LambdaId.reflVal = ∅ → ∀ t ∈ X, F t = ∅

theorem isProperFamily_def (X : Set LambdaId) (F : LambdaId → Set LambdaId) :
    IsProperFamily X F = (F LambdaId.reflVal = ∅ → ∀ t ∈ X, F t = ∅) := by rfl

@[simp, grind =] theorem isProperFamily_iff {X : Set LambdaId} {F : LambdaId → Set LambdaId} :
    IsProperFamily X F ↔ (F LambdaId.reflVal = ∅ → ∀ t ∈ X, F t = ∅) := by rfl

/-- Definition 5.2: semantic dependent sum
$\Sigma_{t \in X} F(t) := \{q \in \Lambda\mathsf{id} \mid \pi_1\,q \in X \wedge
\pi_2\,q \in F(\pi_1\,q)\}$. -/
def depSum (X : Set LambdaId) (F : LambdaId → Set LambdaId) : Set LambdaId :=
  {q : LambdaId | LambdaId.fstVal * q ∈ X ∧ LambdaId.sndVal * q ∈ F (LambdaId.fstVal * q)}

theorem depSum_def (X : Set LambdaId) (F : LambdaId → Set LambdaId) : depSum X F =
    {q : LambdaId | LambdaId.fstVal * q ∈ X ∧ LambdaId.sndVal * q ∈ F (LambdaId.fstVal * q)} := by
  rfl

@[simp, grind =] theorem mem_depSum_iff {X : Set LambdaId} {F : LambdaId → Set LambdaId}
    {q : LambdaId} :
    q ∈ depSum X F ↔ LambdaId.fstVal * q ∈ X ∧ LambdaId.sndVal * q ∈ F (LambdaId.fstVal * q) := by
  rfl

/-- Congruence of `depSum` when two families agree pointwise on `X`. -/
theorem depSum_congr {X : Set LambdaId} {F G : LambdaId → Set LambdaId}
    (h : ∀ t ∈ X, F t = G t) : depSum X F = depSum X G := by
  ext q; simp only [mem_depSum_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h _ h1 ▸ h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, (h _ h1).symm ▸ h2⟩⟩

/-- **Lemma 5.3** (`SBpaper.tex:1354-1368`): `genIdRefl` is closed under proper dependent sums. -/
theorem depSum_mem_genIdRefl {X : Set LambdaId} {F : LambdaId → Set LambdaId}
    (hX : X ∈ genIdRefl) (hF : ∀ t ∈ X, F t ∈ genIdRefl) (hprop : IsProperFamily X F) :
    depSum X F ∈ genIdRefl := by
  rw [mem_genIdRefl_iff] at hX ⊢
  rcases hX with rfl | hReflX
  · exact Or.inl (Set.eq_empty_of_forall_notMem fun _ hq ↦ (mem_depSum_iff.mp hq).1)
  · by_cases hFempty : F LambdaId.reflVal = ∅
    · refine Or.inl (Set.eq_empty_of_forall_notMem fun q hq ↦ ?_)
      rcases mem_depSum_iff.mp hq with ⟨hq1, hq2⟩; rw [hprop hFempty _ hq1] at hq2; exact hq2
    · right
      have hReflF := (mem_genIdRefl_iff.mp (hF LambdaId.reflVal hReflX)).resolve_left hFempty
      simp only [mem_depSum_iff, LambdaId.fstVal_reflVal, LambdaId.sndVal_reflVal]
      exact ⟨hReflX, hReflF⟩

/-- Definition 5.5: semantic identity set
$\llbracket a =^\sigma b \rrbracket_{\mathcal{P}} := \bigcap_{C : X \to X \to \Lambda\mathsf{id} \to
\mathcal{P}} \{q \mid \forall t \in \prod_{x \in X} C(x, x, \mathsf{refl}),\,
\mathbf{J}\,t\,a\,b\,q \in C(a, b, q)\}$. -/
def semIdSet (P : PolysetStructure LambdaId) (X : Set LambdaId) (a b : LambdaId) : Set LambdaId :=
  ⋂ (C : LambdaId → LambdaId → LambdaId → Set LambdaId)
    (_ : ∀ x ∈ X, ∀ y ∈ X, ∀ r : LambdaId, C x y r ∈ P),
    {q : LambdaId |
      ∀ t ∈ depProd X (fun x ↦ C x x LambdaId.reflVal),
        LambdaId.jVal * t * a * b * q ∈ C a b q}

theorem semIdSet_def (P : PolysetStructure LambdaId) (X : Set LambdaId) (a b : LambdaId) :
    semIdSet P X a b = ⋂ (C : LambdaId → LambdaId → LambdaId → Set LambdaId)
      (_ : ∀ x ∈ X, ∀ y ∈ X, ∀ r : LambdaId, C x y r ∈ P),
      {q : LambdaId | ∀ t ∈ depProd X (fun x ↦ C x x LambdaId.reflVal),
        LambdaId.jVal * t * a * b * q ∈ C a b q} := by rfl

@[simp, grind =] theorem mem_semIdSet_iff {P : PolysetStructure LambdaId} {X : Set LambdaId}
    {a b q : LambdaId} :
    q ∈ semIdSet P X a b ↔
      ∀ (C : LambdaId → LambdaId → LambdaId → Set LambdaId),
        (∀ x ∈ X, ∀ y ∈ X, ∀ r : LambdaId, C x y r ∈ P) →
        ∀ t ∈ depProd X (fun x ↦ C x x LambdaId.reflVal),
          LambdaId.jVal * t * a * b * q ∈ C a b q := by
  simp only [semIdSet_def, Set.mem_iInter, Set.mem_ofPred_eq]

/-- Well-definedness of semantic identity sets in a polyset structure `P` over `LambdaId`. -/
def HasWellDefinedId (P : PolysetStructure LambdaId) : Prop :=
  ∀ X ∈ P, ∀ a ∈ X, ∀ b ∈ X, semIdSet P X a b ∈ P

theorem hasWellDefinedId_def (P : PolysetStructure LambdaId) :
    HasWellDefinedId P = (∀ X ∈ P, ∀ a ∈ X, ∀ b ∈ X, semIdSet P X a b ∈ P) := by rfl

@[simp, grind =] theorem hasWellDefinedId_iff {P : PolysetStructure LambdaId} :
    HasWellDefinedId P ↔ ∀ X ∈ P, ∀ a ∈ X, ∀ b ∈ X, semIdSet P X a b ∈ P := by rfl

/-- For any polyset structure `P` and `a ∈ X`, `LambdaId.reflVal ∈ semIdSet P X a a`. -/
theorem reflVal_mem_semIdSet (P : PolysetStructure LambdaId) {X : Set LambdaId} {a : LambdaId}
    (ha : a ∈ X) : LambdaId.reflVal ∈ semIdSet P X a a := by
  rw [mem_semIdSet_iff]; intro C _ t ht; rw [LambdaId.jVal_mul_refl]
  exact (mem_depProd_iff.mp ht) a ha

/-- Core of **Lemma 5.8** (`\label{lem.uip}`, `SBpaper.tex:1453-1458`): in every polyset structure
`P` over `LambdaId`, every inhabitant `p ∈ semIdSet P X a b` equals `LambdaId.reflVal`. -/
theorem eq_reflVal_of_mem_semIdSet {P : PolysetStructure LambdaId} {X : Set LambdaId}
    {a b p : LambdaId} (hp : p ∈ semIdSet P X a b) : p = LambdaId.reflVal := by
  classical
  let C : LambdaId → LambdaId → LambdaId → Set LambdaId :=
    fun _ _ r ↦ if r = LambdaId.reflVal then Set.univ else ∅
  have hC : ∀ x ∈ X, ∀ y ∈ X, ∀ r : LambdaId, C x y r ∈ P := fun _ _ _ _ r ↦ by
    by_cases hr : r = LambdaId.reflVal <;> simp [C, hr]
  have ht : (iComb : LambdaId) ∈ depProd X (fun x ↦ C x x LambdaId.reflVal) := by
    rw [mem_depProd_iff]; intro x _; simp [C]
  have hmem := (mem_semIdSet_iff.mp hp) C hC iComb ht
  by_contra hne; simp [C, hne] at hmem

/-- In every polyset structure `P` over `LambdaId`, if `semIdSet P X a b` is inhabited then
`a = b`. -/
theorem eq_of_mem_semIdSet {P : PolysetStructure LambdaId} {X : Set LambdaId} {a b p : LambdaId}
    (hp : p ∈ semIdSet P X a b) : a = b := by
  classical
  let C : LambdaId → LambdaId → LambdaId → Set LambdaId :=
    fun x y _ ↦ if x = y then Set.univ else ∅
  have hC : ∀ x ∈ X, ∀ y ∈ X, ∀ r : LambdaId, C x y r ∈ P := fun x _ y _ _ ↦ by
    by_cases hxy : x = y <;> simp [C, hxy]
  have ht : (iComb : LambdaId) ∈ depProd X (fun x ↦ C x x LambdaId.reflVal) := by
    rw [mem_depProd_iff]; intro x _; simp [C]
  have hmem := (mem_semIdSet_iff.mp hp) C hC iComb ht
  by_contra hne; simp [C, hne] at hmem

/-- Exact characterization of `semIdSet P X a b` for `a ∈ X`: it equals `{LambdaId.reflVal}` when
`a = b` and `∅` otherwise. -/
theorem semIdSet_eq_singleton_or_empty (P : PolysetStructure LambdaId) {X : Set LambdaId}
    {a b : LambdaId} [Decidable (a = b)] (ha : a ∈ X) :
    semIdSet P X a b = if a = b then {LambdaId.reflVal} else ∅ := by
  by_cases hab : a = b
  · subst hab; simp only [↓reduceIte]; ext p; simp only [Set.mem_singleton_iff]
    exact ⟨eq_reflVal_of_mem_semIdSet, fun h ↦ h ▸ reflVal_mem_semIdSet P ha⟩
  · simp only [hab, ↓reduceIte]
    exact Set.eq_empty_of_forall_notMem fun _ hp ↦ hab (eq_of_mem_semIdSet hp)

/-- **Lemma 5.6 (1)**: identity sets are well-defined in the full polyset
model `PolysetStructure.full LambdaId`. -/
theorem hasWellDefinedId_full : HasWellDefinedId (PolysetStructure.full LambdaId) :=
  fun _ _ _ _ _ _ ↦ PolysetStructure.mem_full_iff.mpr trivial

/-- **Lemma 5.6 (2)**: identity sets are well-defined in `genIdRefl`. -/
theorem hasWellDefinedId_genIdRefl : HasWellDefinedId genIdRefl := by
  classical
  intro X _ a ha b _
  rw [semIdSet_eq_singleton_or_empty genIdRefl ha, mem_genIdRefl_iff]
  by_cases hab : a = b <;> simp [hab]

end SigmaAndIdentitySets

end LambdaP2Ext

end Papers.arxiv_2603_04014
