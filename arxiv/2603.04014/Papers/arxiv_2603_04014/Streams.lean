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

public import Papers.arxiv_2603_04014.Encodings

/-!
# Coinductive Streams in $\lambda P2$

This module formalizes the impredicative stream encoding, coalgebra-existential isomorphism,
head/tail destructors, corecursor, stream bisimulation, coinduction, and corecursor-uniqueness
formulas in $\lambda P2$ under standard Lean axioms, following Example 2.5
of Herman Geuvers, *Non-Derivability Results in Polymorphic Dependent Type Theory*
(`arXiv:2603.04014`, v1; EPTCS 441, 2026, pp. 148–165).

All declarations reside in `namespace Papers.arxiv_2603_04014.LambdaP2`.

## Main declarations

* `LambdaP2.streamType`, `LambdaP2.streamStateType`, `LambdaP2.streamExistsType`,
  `LambdaP2.packStream`, `LambdaP2.packStreamExists`, `LambdaP2.streamToExists`,
  `LambdaP2.existsToStream`, `LambdaP2.hdStream`, `LambdaP2.tlStream`, `LambdaP2.corecStream`:
  impredicative stream encoding, existential-coalgebra isomorphism, destructors, corecursor, and
  $\beta$-computation equations (Example 2.5).
* `LambdaP2.isBisimStream`, `LambdaP2.bisimStream`, `LambdaP2.coindStreamType`,
  `LambdaP2.corecUniqueType`: stream bisimulation, coinduction, and corecursor uniqueness
  (Example 2.5(1)–(2)).

## Source correspondence

- `arXiv:2603.04014` (v1), Section 2.1, Example 2.5 (`SBpaper.tex`, lines 754–781):
  `LambdaP2.streamType`, `LambdaP2.hdStream`, `LambdaP2.tlStream`, `LambdaP2.corecStream`,
  `LambdaP2.coindStreamType`, `LambdaP2.corecUniqueType`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2603_04014

namespace LambdaP2

open PTerm

public section

section Helpers

private lemma subst_eq_ren {σt σc : ℕ → PTerm} {ft fc : ℕ → ℕ}
    (ht : ∀ n, σt n = .tvar (ft n)) (hc : ∀ n, σc n = .cvar (fc n)) (M : PTerm) :
    M.subst σt σc = M.ren ft fc := by
  have h1 : σt = fun n ↦ (PTerm.tvar n).ren ft fc := funext ht
  have h2 : σc = fun n ↦ (PTerm.cvar n).ren ft fc := funext hc
  rw [h1, h2, ← ren_subst, subst_id]
private lemma subst_eq_self {σt σc : ℕ → PTerm}
    (ht : ∀ n, σt n = .tvar n) (hc : ∀ n, σc n = .cvar n) (M : PTerm) : M.subst σt σc = M := by
  rw [subst_eq_ren (ft := id) (fc := id) ht hc M, ren_id]
private lemma betaTerm_eq {U b a R : PTerm} (h : PTerm.substT0 a b = R) :
    BetaConv (.app (.lam .term U b) a) R := h ▸ (BetaStep.betaTerm U b a).toBetaConv
private lemma stepT {U b a R : PTerm} (k : BetaConv (PTerm.substT0 a b) R) :
    BetaConv (.app (.lam .term U b) a) R := (BetaStep.betaTerm U b a).toBetaConv.trans k
private lemma stepC {U b P R : PTerm} (k : BetaConv (PTerm.substC0 P b) R) :
    BetaConv (.app (.lam .ctor U b) P) R := (BetaStep.betaCtor U b P).toBetaConv.trans k
private lemma stepApp1 {f f' a R : PTerm} (hf : BetaConv f f') (k : BetaConv (.app f' a) R) :
    BetaConv (.app f a) R := (BetaConv.app hf (.refl a)).trans k
private lemma subst_shiftT1_under (σt σc : ℕ → PTerm) (M : PTerm) :
    M.shiftT1.subst (liftSubstT σt) (fun n ↦ (σc n).shiftT1) = (M.subst σt σc).shiftT1 := by
  simp only [shiftT1_def, subst_ren, ren_subst]; congr 1
private lemma subst_shiftC1_under (σt σc : ℕ → PTerm) (M : PTerm) :
    M.shiftC1.subst (fun n ↦ (σt n).shiftC1) (liftSubstC σc) = (M.subst σt σc).shiftC1 := by
  simp only [shiftC1_def, subst_ren, ren_subst]; congr 1
private lemma subst_shiftC1_shiftT1_under (σt σc : ℕ → PTerm) (M : PTerm) :
    M.shiftC1.shiftT1.subst (liftSubstT fun n ↦ (σt n).shiftC1)
        (fun n ↦ (liftSubstC σc n).shiftT1) = (M.subst σt σc).shiftC1.shiftT1 := by
  rw [← subst_shiftC1_under σt σc M, ← subst_shiftT1_under (fun n ↦ (σt n).shiftC1)
    (liftSubstC σc) M.shiftC1]
private lemma subst_shiftC1_shiftT2_under (σt σc : ℕ → PTerm) (M : PTerm) :
    M.shiftC1.shiftT1.shiftT1.subst (liftSubstT (liftSubstT fun n ↦ (σt n).shiftC1))
        (fun n ↦ (liftSubstC σc n).shiftT1.shiftT1) = (M.subst σt σc).shiftC1.shiftT1.shiftT1 := by
  rw [← subst_shiftC1_shiftT1_under σt σc M,
    ← subst_shiftT1_under (liftSubstT fun n ↦ (σt n).shiftC1) (fun n ↦ (liftSubstC σc n).shiftT1)
      M.shiftC1.shiftT1]
private lemma subst_shiftC1_shiftT3_under (σt σc : ℕ → PTerm) (M : PTerm) :
    M.shiftC1.shiftT1.shiftT1.shiftT1.subst
        (liftSubstT (liftSubstT (liftSubstT fun n ↦ (σt n).shiftC1)))
        (fun n ↦ (liftSubstC σc n).shiftT1.shiftT1.shiftT1) =
      (M.subst σt σc).shiftC1.shiftT1.shiftT1.shiftT1 := by
  rw [← subst_shiftC1_shiftT2_under σt σc M,
    ← subst_shiftT1_under (liftSubstT (liftSubstT fun n ↦ (σt n).shiftC1))
      (fun n ↦ (liftSubstC σc n).shiftT1.shiftT1) M.shiftC1.shiftT1.shiftT1]
private lemma subst_shiftC1_shiftT4_under (σt σc : ℕ → PTerm) (M : PTerm) :
    M.shiftC1.shiftT1.shiftT1.shiftT1.shiftT1.subst
        (liftSubstT (liftSubstT (liftSubstT (liftSubstT fun n ↦ (σt n).shiftC1))))
        (fun n ↦ (liftSubstC σc n).shiftT1.shiftT1.shiftT1.shiftT1) =
      (M.subst σt σc).shiftC1.shiftT1.shiftT1.shiftT1.shiftT1 := by
  rw [← subst_shiftC1_shiftT3_under σt σc M,
    ← subst_shiftT1_under (liftSubstT (liftSubstT (liftSubstT fun n ↦ (σt n).shiftC1)))
      (fun n ↦ (liftSubstC σc n).shiftT1.shiftT1.shiftT1) M.shiftC1.shiftT1.shiftT1.shiftT1]
private lemma subst_ren_liftC (σt σc : ℕ → PTerm) (M : PTerm) :
    (M.ren id (liftRen Nat.succ)).subst (fun n ↦ (σt n).shiftC1.shiftC1)
        (liftSubstC (liftSubstC σc)) =
      (M.subst (fun n ↦ (σt n).shiftC1) (liftSubstC σc)).ren id (liftRen Nat.succ) := by
  simp only [subst_ren, ren_subst]
  congr 1
  · funext n; simp only [Function.comp_apply, shiftC1_def, ren_comp]; rfl
  · funext n; cases n with | zero => rfl | succ k =>
      simp only [Function.comp_apply, liftRen_succ, liftSubstC_succ, shiftC1_def, ren_comp]; rfl
private lemma subst_ren_liftCT (σt σc : ℕ → PTerm) (M : PTerm) :
    ((M.ren id (liftRen Nat.succ)).ren Nat.succ (liftRen Nat.succ)).subst
        (fun n ↦ (liftSubstT (fun n ↦ (σt n).shiftC1) n).shiftC1.shiftC1)
        (liftSubstC (liftSubstC fun n ↦ (liftSubstC σc n).shiftT1)) =
      ((M.subst (fun n ↦ (σt n).shiftC1) (liftSubstC σc)).ren id (liftRen Nat.succ)).ren
        Nat.succ (liftRen Nat.succ) := by
  have h1 := congrArg (PTerm.ren Nat.succ (liftRen Nat.succ)) (subst_ren_liftC σt σc M)
  simp only [ren_subst, subst_ren] at h1 ⊢
  rw [← h1]; congr 1
  · funext n; simp only [Function.comp_apply, liftSubstT_succ, shiftT1_def, shiftC1_def,
      ren_comp]; rfl
  · funext n; cases n with
    | zero => rfl
    | succ k => cases k with
      | zero =>
        simp only [Function.comp_apply, liftRen_succ, liftSubstC_succ, shiftT1_def, shiftC1_def,
          ren_comp]; rfl
      | succ j =>
        simp only [Function.comp_apply, liftRen_succ, liftSubstC_succ, shiftT1_def, shiftC1_def,
          ren_comp]; cases j <;> rfl
private lemma subst_prodPair (σt σc : ℕ → PTerm) (σ τ : PTerm) :
    (prodPair σ τ).subst σt σc = prodPair (σ.subst σt σc) (τ.subst σt σc) := by
  simp only [prodPair_def, subst_lam_term, subst_lam_ctor, subst_star, subst_arr, subst_app,
    subst_tvar, subst_cvar, liftSubstT_zero, liftSubstT_succ, liftSubstC_zero, shiftT1_def,
    shiftC1_def, subst_ren, ren_subst]; rfl
private lemma subst_prodFst (σt σc : ℕ → PTerm) (σ τ : PTerm) :
    (prodFst σ τ).subst σt σc = prodFst (σ.subst σt σc) (τ.subst σt σc) := by
  simp only [prodFst_def, subst_lam_term, subst_prodType, subst_app, subst_tvar, liftSubstT_zero,
    liftSubstT_succ, shiftT1_def, subst_ren, ren_subst]; rfl
private lemma subst_prodSnd (σt σc : ℕ → PTerm) (σ τ : PTerm) :
    (prodSnd σ τ).subst σt σc = prodSnd (σ.subst σt σc) (τ.subst σt σc) := by
  simp only [prodSnd_def, subst_lam_term, subst_prodType, subst_app, subst_tvar, liftSubstT_zero,
    shiftT1_def, subst_ren, ren_subst]; rfl
private abbrev Γ₀_one : Ctx := [(.ctor, .star)]
private lemma wf_one : WfCtx Γ₀_one := .consCtor .ax
private lemma hc0_one : HasType Γ₀_one (.cvar 0) .star := .varCtor .ax
private lemma inst_one_ctor {Γ : Ctx} {M T σ : PTerm}
    (h0 : HasType Γ₀_one M T) (hσ : HasType Γ σ .star) :
    HasType Γ (M.subst tvar (fun _ ↦ σ)) (T.subst tvar (fun _ ↦ σ)) :=
  h0.subst hσ.wfCtx (fun _ _ hk ↦ nomatch hk) (fun n A hk ↦ by
    cases n with
    | zero => simp only [lookupCtor_cons_ctor_zero, Option.some.injEq] at hk; subst hk; exact hσ
    | succ _ => cases hk)
private def AllVarsBound (Γ : Ctx) : PTerm → Prop
  | .star | .box => True
  | .tvar n => (lookupTerm Γ n).isSome
  | .cvar n => (lookupCtor Γ n).isSome
  | .pi vs U T => AllVarsBound Γ U ∧ AllVarsBound ((vs, U) :: Γ) T
  | .lam vs U b => AllVarsBound Γ U ∧ AllVarsBound ((vs, U) :: Γ) b
  | .app f a => AllVarsBound Γ f ∧ AllVarsBound Γ a
private lemma allVarsBound_ren {Γ Δ : Ctx} {ft fc : ℕ → ℕ} {M : PTerm} (h : AllVarsBound Γ M)
    (ht : ∀ n, (lookupTerm Γ n).isSome → (lookupTerm Δ (ft n)).isSome)
    (hc : ∀ n, (lookupCtor Γ n).isSome → (lookupCtor Δ (fc n)).isSome) :
    AllVarsBound Δ (M.ren ft fc) := by
  induction M generalizing Γ Δ ft fc with
  | star | box => trivial
  | tvar n => exact ht n h
  | cvar n => exact hc n h
  | pi vs _ _ ihU ihT =>
    cases vs with
    | term =>
      refine ⟨ihU h.1 ht hc, ihT h.2 (fun | 0, _ => rfl | k + 1, hk => ?_) (fun n hk ↦ ?_)⟩
      · simp only [liftRen_succ, lookupTerm_cons_term_succ, Option.isSome_map] at hk ⊢
        exact ht k hk
      · simp only [lookupCtor_cons_term, Option.isSome_map] at hk ⊢; exact hc n hk
    | ctor =>
      refine ⟨ihU h.1 ht hc, ihT h.2 (fun n hk ↦ ?_) (fun | 0, _ => rfl | k + 1, hk => ?_)⟩
      · simp only [lookupTerm_cons_ctor, Option.isSome_map] at hk ⊢; exact ht n hk
      · simp only [liftRen_succ, lookupCtor_cons_ctor_succ, Option.isSome_map] at hk ⊢
        exact hc k hk
  | lam vs _ _ ihU ihb =>
    cases vs with
    | term =>
      refine ⟨ihU h.1 ht hc, ihb h.2 (fun | 0, _ => rfl | k + 1, hk => ?_) (fun n hk ↦ ?_)⟩
      · simp only [liftRen_succ, lookupTerm_cons_term_succ, Option.isSome_map] at hk ⊢
        exact ht k hk
      · simp only [lookupCtor_cons_term, Option.isSome_map] at hk ⊢; exact hc n hk
    | ctor =>
      refine ⟨ihU h.1 ht hc, ihb h.2 (fun n hk ↦ ?_) (fun | 0, _ => rfl | k + 1, hk => ?_)⟩
      · simp only [lookupTerm_cons_ctor, Option.isSome_map] at hk ⊢; exact ht n hk
      · simp only [liftRen_succ, lookupCtor_cons_ctor_succ, Option.isSome_map] at hk ⊢
        exact hc k hk
  | app _ _ ihf iha => exact ⟨ihf h.1 ht hc, iha h.2 ht hc⟩
private lemma HasType.allVarsBound {Γ : Ctx} {M T : PTerm} (h : HasType Γ M T) :
    AllVarsBound Γ M := by
  induction h with
  | ax => trivial | varTerm _ => rfl | varCtor _ => rfl
  | weakTerm _ _ ih _ =>
    exact allVarsBound_ren ih
      (fun _ hk ↦ by simp only [lookupTerm_cons_term_succ, Option.isSome_map]; exact hk)
      (fun _ hk ↦ by simp only [lookupCtor_cons_term, Option.isSome_map]; exact hk)
  | weakCtor _ _ ih _ =>
    exact allVarsBound_ren ih
      (fun _ hk ↦ by simp only [lookupTerm_cons_ctor, Option.isSome_map]; exact hk)
      (fun _ hk ↦ by simp only [lookupCtor_cons_ctor_succ, Option.isSome_map]; exact hk)
  | conv _ _ _ _ ih _ => exact ih
  | piTT _ _ ihU ihT | piTK _ _ ihU ihT | piCT _ _ ihU ihT => exact ⟨ihU, ihT⟩
  | lamTerm _ _ _ ihPi ihb => exact ⟨ihPi.1, ihb⟩
  | lamCtor _ _ _ ihPi ihb => exact ⟨ihPi.1, ihb⟩
  | appTerm _ _ ihf iha | appCtor _ _ ihf iha => exact ⟨ihf, iha⟩
private lemma subst_congr_allVarsBound {Γ : Ctx} {M : PTerm} (h : AllVarsBound Γ M)
    {σt₁ σt₂ σc₁ σc₂ : ℕ → PTerm}
    (ht : ∀ n, (lookupTerm Γ n).isSome → σt₁ n = σt₂ n)
    (hc : ∀ n, (lookupCtor Γ n).isSome → σc₁ n = σc₂ n) :
    M.subst σt₁ σc₁ = M.subst σt₂ σc₂ := by
  induction M generalizing Γ σt₁ σt₂ σc₁ σc₂ with
  | star | box => rfl
  | tvar n => exact ht n h
  | cvar n => exact hc n h
  | pi vs _ _ ihU ihT =>
    cases vs <;> dsimp only [subst] <;> congr 1
    · exact ihU h.1 ht hc
    · refine ihT h.2 (fun | 0, _ => rfl | k + 1, hk => ?_) (fun n hk ↦ ?_)
      · simp only [lookupTerm_cons_term_succ, Option.isSome_map] at hk
        simp only [liftSubstT_succ, ht k hk]
      · simp only [lookupCtor_cons_term, Option.isSome_map] at hk; simp only [hc n hk]
    · exact ihU h.1 ht hc
    · refine ihT h.2 (fun n hk ↦ ?_) (fun | 0, _ => rfl | k + 1, hk => ?_)
      · simp only [lookupTerm_cons_ctor, Option.isSome_map] at hk; simp only [ht n hk]
      · simp only [lookupCtor_cons_ctor_succ, Option.isSome_map] at hk
        simp only [liftSubstC_succ, hc k hk]
  | lam vs _ _ ihU ihb =>
    cases vs <;> dsimp only [subst] <;> congr 1
    · exact ihU h.1 ht hc
    · refine ihb h.2 (fun | 0, _ => rfl | k + 1, hk => ?_) (fun n hk ↦ ?_)
      · simp only [lookupTerm_cons_term_succ, Option.isSome_map] at hk
        simp only [liftSubstT_succ, ht k hk]
      · simp only [lookupCtor_cons_term, Option.isSome_map] at hk; simp only [hc n hk]
    · exact ihU h.1 ht hc
    · refine ihb h.2 (fun n hk ↦ ?_) (fun | 0, _ => rfl | k + 1, hk => ?_)
      · simp only [lookupTerm_cons_ctor, Option.isSome_map] at hk; simp only [ht n hk]
      · simp only [lookupCtor_cons_ctor_succ, Option.isSome_map] at hk
        simp only [liftSubstC_succ, hc k hk]
  | app _ _ ihf iha => exact congrArg₂ PTerm.app (ihf h.1 ht hc) (iha h.2 ht hc)
/-- Substitution congruence on well-typed terms depending only on variables bound in `Γ`. -/
theorem HasType.subst_congr_lookup {Γ : Ctx} {M T : PTerm} (h : HasType Γ M T)
    {σt₁ σt₂ σc₁ σc₂ : ℕ → PTerm}
    (ht : ∀ n U, lookupTerm Γ n = some U → σt₁ n = σt₂ n)
    (hc : ∀ n A, lookupCtor Γ n = some A → σc₁ n = σc₂ n) :
    M.subst σt₁ σc₁ = M.subst σt₂ σc₂ :=
  subst_congr_allVarsBound h.allVarsBound
    (fun n hk ↦ by rcases Option.isSome_iff_exists.mp hk with ⟨U, hU⟩; exact ht n U hU)
    (fun n hk ↦ by rcases Option.isSome_iff_exists.mp hk with ⟨A, hA⟩; exact hc n A hA)

end Helpers

section Example2_5

/-- Impredicative stream type over $\sigma$, unfolded per Footnote 2 of Example 2.5
(`SBpaper.tex`, lines 755 & 1280–1282). -/
@[expose] def streamType (σ : PTerm) : PTerm :=
  .pi .ctor .star (arr (.pi .ctor .star (arr (.cvar 0)
    (arr (arr (.cvar 0) σ.shiftC1.shiftC1) (arr (arr (.cvar 0) (.cvar 0)) (.cvar 1))))) (.cvar 0))
theorem streamType_def (σ : PTerm) : streamType σ = .pi .ctor .star (arr (.pi .ctor .star
    (arr (.cvar 0) (arr (arr (.cvar 0) σ.shiftC1.shiftC1) (arr (arr (.cvar 0) (.cvar 0))
      (.cvar 1))))) (.cvar 0)) := rfl
@[simp, grind =] theorem ren_streamType (ft fc : ℕ → ℕ) (σ : PTerm) :
    (streamType σ).ren ft fc = streamType (σ.ren ft fc) := by
  simp only [streamType_def, ren_pi_ctor, ren_star, ren_arr, ren_cvar, liftRen_zero, liftRen_succ,
    shiftC1_def, ren_comp]; rfl
@[simp, grind =] theorem shiftT1_streamType (σ : PTerm) :
    (streamType σ).shiftT1 = streamType σ.shiftT1 := ren_streamType Nat.succ id σ
@[simp, grind =] theorem shiftC1_streamType (σ : PTerm) :
    (streamType σ).shiftC1 = streamType σ.shiftC1 := ren_streamType id Nat.succ σ
@[simp, grind =] theorem subst_streamType (σt σc : ℕ → PTerm) (σ : PTerm) :
    (streamType σ).subst σt σc = streamType (σ.subst σt σc) := by
  simp only [streamType_def, subst_pi_ctor, subst_star, subst_arr, subst_cvar, liftSubstC_zero,
    liftSubstC_succ, shiftC1_def, subst_ren, ren_subst]; rfl
@[simp, grind =] theorem substT0_streamType (a σ : PTerm) :
    PTerm.substT0 a (streamType σ) = streamType (PTerm.substT0 a σ) := by
  rw [substT0_def, subst_streamType, ← substT0_def]
@[simp, grind =] theorem substC0_streamType (P σ : PTerm) :
    PTerm.substC0 P (streamType σ) = streamType (PTerm.substC0 P σ) := by
  rw [substC0_def, subst_streamType, ← substC0_def]
/-- Formation of $\mathsf{Stream}_\sigma : \star$. -/
theorem hasType_streamType {Γ : Ctx} {σ : PTerm} (hσ : HasType Γ σ .star) :
    HasType Γ (streamType σ) .star := by
  have hs := hσ.wfCtx.hasType_star
  have hc0 : HasType ((.ctor, .star) :: Γ) (.cvar 0) .star := .varCtor hs
  have hs1 := hc0.wfCtx.hasType_star
  have hc0' : HasType ((.ctor, .star) :: (.ctor, .star) :: Γ) (.cvar 0) .star := .varCtor hs1
  exact .piCT hs (.arrTT (.piCT hs1 (.arrTT hc0' (.arrTT (.arrTT hc0' (.weakCtor (.weakCtor hσ hs)
    hs1)) (.arrTT (.arrTT hc0' hc0') (.weakCtor hc0 hs1))))) hc0)
/-- Coalgebra body $\alpha \times ((\alpha \to \sigma) \times (\alpha \to \alpha))$. -/
@[expose] def streamStateType (σ : PTerm) : PTerm :=
  prodType (.cvar 0) (prodType (arr (.cvar 0) σ.shiftC1) (arr (.cvar 0) (.cvar 0)))
theorem streamStateType_def (σ : PTerm) : streamStateType σ =
    prodType (.cvar 0) (prodType (arr (.cvar 0) σ.shiftC1) (arr (.cvar 0) (.cvar 0))) := rfl
private lemma ren_streamStateType (ft fc : ℕ → ℕ) (σ : PTerm) :
    (streamStateType σ).ren ft (liftRen fc) = streamStateType (σ.ren ft fc) := by
  simp only [streamStateType_def, ren_prodType, ren_arr, ren_cvar, liftRen_zero, shiftC1_def,
    ren_comp]; rfl
private lemma subst_streamStateType (σt σc : ℕ → PTerm) (σ : PTerm) :
    (streamStateType σ).subst (fun n ↦ (σt n).shiftC1) (liftSubstC σc) =
      streamStateType (σ.subst σt σc) := by
  simp only [streamStateType_def, subst_prodType, subst_arr, subst_cvar, liftSubstC_zero]
  rw [subst_shiftC1_under σt σc σ]
private lemma subst_packTerm_state (σt σc : ℕ → PTerm) (σ : PTerm) :
    (packTerm (streamStateType σ)).subst σt σc = packTerm (streamStateType (σ.subst σt σc)) := by
  rw [packTerm_def, packTerm_def]
  simp only [subst_lam_ctor, subst_lam_term, subst_pi_ctor, subst_star, subst_arr, subst_app,
    subst_tvar, subst_cvar, liftSubstT_zero, liftSubstT_succ, liftSubstC_zero, liftSubstC_succ]
  rw [subst_streamStateType]
  refine congrArg (PTerm.lam .ctor .star) (congrArg (PTerm.lam .term _) (congrArg (PTerm.lam .ctor
    .star) (congrArg (fun x ↦ PTerm.lam .term x _) ?_)))
  refine congrArg (PTerm.pi .ctor .star) (congrArg₂ arr ?_ rfl)
  have h1 := subst_ren_liftCT σt σc (streamStateType σ)
  rw [subst_streamStateType] at h1; exact h1
private lemma subst_recExistsTerm_state (σt σc : ℕ → PTerm) (σ : PTerm) :
    (recExistsTerm (streamStateType σ)).subst σt σc =
      recExistsTerm (streamStateType (σ.subst σt σc)) := by
  rw [recExistsTerm_def, recExistsTerm_def]
  simp only [subst_lam_ctor, subst_lam_term, subst_pi_ctor, subst_star, subst_arr, subst_app,
    subst_tvar, subst_cvar, liftSubstT_zero, liftSubstT_succ, liftSubstC_zero, liftSubstC_succ]
  refine congrArg (PTerm.lam .ctor .star) (congrArg₂ (PTerm.lam .term) ?_
    (congrArg₂ (PTerm.lam .term) ?_ rfl))
  · refine congrArg (PTerm.pi .ctor .star) (congrArg₂ arr ?_ rfl)
    have h1 := subst_ren_liftC σt σc (streamStateType σ)
    rw [subst_streamStateType] at h1; exact h1
  · have h1 := subst_shiftC1_shiftT1_under σt σc (existsType (streamStateType σ))
    rw [subst_existsType, subst_streamStateType] at h1; exact h1

/-- Uncurried existential stream type
$\exists \alpha : \star.\, \alpha \times ((\alpha \to \sigma) \times (\alpha \to \alpha))$
(`SBpaper.tex`, line 755). -/
@[expose] def streamExistsType (σ : PTerm) : PTerm := existsType (streamStateType σ)
theorem streamExistsType_def (σ : PTerm) : streamExistsType σ = existsType (streamStateType σ) :=
  rfl
@[simp, grind =] theorem ren_streamExistsType (ft fc : ℕ → ℕ) (σ : PTerm) :
    (streamExistsType σ).ren ft fc = streamExistsType (σ.ren ft fc) := by
  simp only [streamExistsType_def, streamStateType_def, ren_existsType, ren_prodType, ren_arr,
    ren_cvar, liftRen_zero, shiftC1_def, ren_comp]; rfl
@[simp, grind =] theorem subst_streamExistsType (σt σc : ℕ → PTerm) (σ : PTerm) :
    (streamExistsType σ).subst σt σc = streamExistsType (σ.subst σt σc) := by
  simp only [streamExistsType_def, streamStateType_def, subst_existsType, subst_prodType,
    subst_arr, subst_cvar, liftSubstC_zero, shiftC1_def, subst_ren, ren_subst]; rfl
/-- Formation of `streamStateType σ : ⋆` in `(.ctor, .star) :: Γ`. -/
theorem hasType_streamStateType {Γ : Ctx} {σ : PTerm} (hσ : HasType Γ σ .star) :
    HasType ((.ctor, .star) :: Γ) (streamStateType σ) .star := by
  have hs := hσ.wfCtx.hasType_star
  have hc0 : HasType ((.ctor, .star) :: Γ) (.cvar 0) .star := .varCtor hs
  exact hasType_prodType hc0 (hasType_prodType (.arrTT hc0 (.weakCtor hσ hs)) (.arrTT hc0 hc0))
/-- Formation of `streamExistsType σ : ⋆`. -/
theorem hasType_streamExistsType {Γ : Ctx} {σ : PTerm} (hσ : HasType Γ σ .star) :
    HasType Γ (streamExistsType σ) .star := hasType_existsType (hasType_streamStateType hσ)
/-- Direct curried stream packing term $\lambda \beta : \star.\, \lambda k.\, k\ \tau\ a\ h\ t$
(`SBpaper.tex`, lines 1280–1282). -/
@[expose] def packStream (σ τ a h t : PTerm) : PTerm :=
  .lam .ctor .star (.lam .term (.pi .ctor .star (arr (.cvar 0)
      (arr (arr (.cvar 0) σ.shiftC1.shiftC1) (arr (arr (.cvar 0) (.cvar 0)) (.cvar 1)))))
    (.app (.app (.app (.app (.tvar 0) τ.shiftC1.shiftT1) a.shiftC1.shiftT1) h.shiftC1.shiftT1)
      t.shiftC1.shiftT1))
theorem packStream_def (σ τ a h t : PTerm) : packStream σ τ a h t =
    .lam .ctor .star (.lam .term (.pi .ctor .star (arr (.cvar 0)
        (arr (arr (.cvar 0) σ.shiftC1.shiftC1) (arr (arr (.cvar 0) (.cvar 0)) (.cvar 1)))))
      (.app (.app (.app (.app (.tvar 0) τ.shiftC1.shiftT1) a.shiftC1.shiftT1) h.shiftC1.shiftT1)
        t.shiftC1.shiftT1)) := rfl
@[simp, grind =] theorem ren_packStream (ft fc : ℕ → ℕ) (σ τ a h t : PTerm) :
    (packStream σ τ a h t).ren ft fc =
      packStream (σ.ren ft fc) (τ.ren ft fc) (a.ren ft fc) (h.ren ft fc) (t.ren ft fc) := by
  simp only [packStream_def, ren_lam_ctor, ren_lam_term, ren_pi_ctor, ren_star, ren_arr, ren_app,
    ren_tvar, ren_cvar, liftRen_zero, liftRen_succ, shiftT1_def, shiftC1_def, ren_comp]; rfl
@[simp, grind =] theorem subst_packStream (σt σc : ℕ → PTerm) (σ τ a h t : PTerm) :
    (packStream σ τ a h t).subst σt σc = packStream (σ.subst σt σc) (τ.subst σt σc)
      (a.subst σt σc) (h.subst σt σc) (t.subst σt σc) := by
  simp only [packStream_def, subst_lam_ctor, subst_lam_term, subst_pi_ctor, subst_star, subst_arr,
    subst_app, subst_tvar, subst_cvar, liftSubstT_zero, liftSubstC_zero, liftSubstC_succ,
    shiftT1_def, shiftC1_def, subst_ren, ren_subst]; rfl
/-- Congruence of `BetaConv` in the state argument of `packStream`. -/
theorem BetaConv.packStream_state {σ τ a a' h t : PTerm} (ha : BetaConv a a') :
    BetaConv (packStream σ τ a h t) (packStream σ τ a' h t) :=
  .lam (.refl _) (.lam (.refl _) (.app (.app (.app (.refl _) ha.shiftC1.shiftT1) (.refl _))
    (.refl _)))
/-- Uncurried existential stream packing term $\mathsf{pack}\ \tau\ \langle a, \langle h, t \rangle
\rangle$ (`SBpaper.tex`, lines 756–760). -/
@[expose] def packStreamExists (σ τ a h t : PTerm) : PTerm :=
  .app (.app (packTerm (streamStateType σ)) τ)
    (.app (.app (prodPair τ (prodType (arr τ σ) (arr τ τ))) a)
      (.app (.app (prodPair (arr τ σ) (arr τ τ)) h) t))
theorem packStreamExists_def (σ τ a h t : PTerm) : packStreamExists σ τ a h t =
    .app (.app (packTerm (streamStateType σ)) τ)
      (.app (.app (prodPair τ (prodType (arr τ σ) (arr τ τ))) a)
        (.app (.app (prodPair (arr τ σ) (arr τ τ)) h) t)) := rfl
private lemma subst_packStreamExists (σt σc : ℕ → PTerm) (σ τ a h t : PTerm) :
    (packStreamExists σ τ a h t).subst σt σc = packStreamExists (σ.subst σt σc) (τ.subst σt σc)
      (a.subst σt σc) (h.subst σt σc) (t.subst σt σc) := by
  simp only [packStreamExists_def, subst_app, subst_packTerm_state, subst_prodPair,
    subst_prodType, subst_arr]
/-- Typing of `packStreamExists`: $\Gamma \vdash \mathsf{packStreamExists}\ \sigma\ \tau\ a\ h\ t :
\mathsf{streamExistsType}\ \sigma$. -/
theorem hasType_packStreamExists {Γ : Ctx} {σ τ a h t : PTerm}
    (hσ : HasType Γ σ .star) (hτ : HasType Γ τ .star) (ha : HasType Γ a τ)
    (hh : HasType Γ h (arr τ σ)) (ht : HasType Γ t (arr τ τ)) :
    HasType Γ (packStreamExists σ τ a h t) (streamExistsType σ) := by
  have hht := hasType_app_prodPair (.arrTT hτ hσ) (.arrTT hτ hτ) hh ht
  have htriple := hasType_app_prodPair hτ (hasType_prodType (.arrTT hτ hσ) (.arrTT hτ hτ)) ha hht
  refine hasType_app_packTerm (hasType_streamStateType hσ) hτ ?_
  simpa only [streamStateType_def, substC0_prodType, substC0_arr, substC0_cvar_zero,
    substC0_shiftC1] using htriple
/-- Stream corecursor $\mathsf{corec} : \Pi \alpha : \star.\, (\alpha \to \sigma) \to
(\alpha \to \alpha) \to \alpha \to \mathsf{Stream}_\sigma$ (`SBpaper.tex`, lines 759–760). -/
@[expose] def corecStream (σ : PTerm) : PTerm :=
  .lam .ctor .star (.lam .term (arr (.cvar 0) σ.shiftC1) (.lam .term (arr (.cvar 0) (.cvar 0))
    (.lam .term (.cvar 0)
      (packStream σ.shiftC1.shiftT1.shiftT1.shiftT1 (.cvar 0) (.tvar 0) (.tvar 2) (.tvar 1)))))
theorem corecStream_def (σ : PTerm) : corecStream σ =
    .lam .ctor .star (.lam .term (arr (.cvar 0) σ.shiftC1) (.lam .term (arr (.cvar 0) (.cvar 0))
      (.lam .term (.cvar 0)
        (packStream σ.shiftC1.shiftT1.shiftT1.shiftT1 (.cvar 0) (.tvar 0) (.tvar 2) (.tvar 1)))))
    := rfl
@[simp, grind =] theorem ren_corecStream (ft fc : ℕ → ℕ) (σ : PTerm) :
    (corecStream σ).ren ft fc = corecStream (σ.ren ft fc) := by
  simp only [corecStream_def, ren_lam_ctor, ren_lam_term, ren_star, ren_arr, ren_packStream,
    ren_cvar, ren_tvar, liftRen_zero, liftRen_succ, shiftT1_def, shiftC1_def, ren_comp]; rfl
@[simp, grind =] theorem shiftT1_corecStream (σ : PTerm) :
    (corecStream σ).shiftT1 = corecStream σ.shiftT1 := ren_corecStream Nat.succ id σ
@[simp, grind =] theorem shiftC1_corecStream (σ : PTerm) :
    (corecStream σ).shiftC1 = corecStream σ.shiftC1 := ren_corecStream id Nat.succ σ
@[simp, grind =] theorem subst_corecStream (σt σc : ℕ → PTerm) (σ : PTerm) :
    (corecStream σ).subst σt σc = corecStream (σ.subst σt σc) := by
  simp only [corecStream_def, subst_lam_ctor, subst_lam_term, subst_star, subst_arr,
    subst_packStream, subst_cvar, subst_tvar, liftSubstT_zero, liftSubstT_succ, liftSubstC_zero,
    shiftT1_def, shiftC1_def, subst_ren, ren_subst]; rfl
/-- Typing of `packStream`: $\Gamma \vdash \mathsf{packStream}\ \sigma\ \tau\ a\ h\ t :
\mathsf{Stream}_\sigma$. -/
theorem hasType_packStream {Γ : Ctx} {σ τ a h t : PTerm}
    (hσ : HasType Γ σ .star) (hτ : HasType Γ τ .star) (ha : HasType Γ a τ)
    (hh : HasType Γ h (arr τ σ)) (ht : HasType Γ t (arr τ τ)) :
    HasType Γ (packStream σ τ a h t) (streamType σ) := by
  have hs := hσ.wfCtx.hasType_star
  let Γ₁ : Ctx := (.ctor, .star) :: Γ
  have hc0 : HasType Γ₁ (.cvar 0) .star := .varCtor hs
  have hs1 := hc0.wfCtx.hasType_star
  have hc0' : HasType ((.ctor, .star) :: Γ₁) (.cvar 0) .star := .varCtor hs1
  let K : PTerm := .pi .ctor .star (arr (.cvar 0)
    (arr (arr (.cvar 0) σ.shiftC1.shiftC1) (arr (arr (.cvar 0) (.cvar 0)) (.cvar 1))))
  have hK : HasType Γ₁ K .star := .piCT hs1 (.arrTT hc0' (.arrTT (.arrTT hc0'
    (.weakCtor (.weakCtor hσ hs) hs1)) (.arrTT (.arrTT hc0' hc0') (.weakCtor hc0 hs1))))
  let Γ₂ : Ctx := (.term, K) :: Γ₁
  have hk : HasType Γ₂ (.tvar 0) (.pi .ctor .star (arr (.cvar 0)
      (arr (arr (.cvar 0) σ.shiftC1.shiftC1.shiftT1) (arr (arr (.cvar 0) (.cvar 0)) (.cvar 1))))) :=
    by simpa only [K, shiftT1_def, ren_pi_ctor, ren_star, ren_arr, ren_cvar, liftRen_id, id_eq]
      using (HasType.varTerm hK : HasType Γ₂ (.tvar 0) K.shiftT1)
  have hτ2 : HasType Γ₂ τ.shiftC1.shiftT1 .star := .weakTerm (.weakCtor hτ hs) hK
  have hkτ : HasType Γ₂ (.app (.tvar 0) τ.shiftC1.shiftT1)
      (arr τ.shiftC1.shiftT1 (arr (arr τ.shiftC1.shiftT1 σ.shiftC1.shiftT1)
        (arr (arr τ.shiftC1.shiftT1 τ.shiftC1.shiftT1) (.cvar 0)))) := by
    have hsub : PTerm.substC0 τ.shiftC1.shiftT1 σ.shiftC1.shiftC1.shiftT1 = σ.shiftC1.shiftT1 := by
      simp only [substC0_def, shiftT1_def, shiftC1_def, ren_comp, subst_ren]
      exact subst_eq_ren (fun _ ↦ rfl) (fun _ ↦ rfl) σ
    simpa only [substC0_arr, substC0_cvar_zero, substC0_cvar_succ, hsub] using
      HasType.appCtor hk hτ2
  have hh2 : HasType Γ₂ h.shiftC1.shiftT1 (arr τ.shiftC1.shiftT1 σ.shiftC1.shiftT1) := by
    simpa only [shiftC1_arr, shiftT1_arr] using HasType.weakTerm (.weakCtor hh hs) hK
  have ht2 : HasType Γ₂ t.shiftC1.shiftT1 (arr τ.shiftC1.shiftT1 τ.shiftC1.shiftT1) := by
    simpa only [shiftC1_arr, shiftT1_arr] using HasType.weakTerm (.weakCtor ht hs) hK
  exact .lamCtor (hasType_streamType hσ) isSort_star (.lam_arrTT hK hc0
    (HasType.app_arr (HasType.app_arr (HasType.app_arr hkτ (.weakTerm (.weakCtor ha hs) hK)) hh2)
      ht2))
/-- Typing of `corecStream`: $\Gamma \vdash \mathsf{corec} : \Pi \alpha : \star.\,
(\alpha \to \sigma) \to (\alpha \to \alpha) \to \alpha \to \mathsf{Stream}_\sigma$. -/
theorem hasType_corecStream {Γ : Ctx} {σ : PTerm} (hσ : HasType Γ σ .star) :
    HasType Γ (corecStream σ) (.pi .ctor .star (arr (arr (.cvar 0) σ.shiftC1)
      (arr (arr (.cvar 0) (.cvar 0)) (arr (.cvar 0) (streamType σ.shiftC1))))) := by
  let Γ₁ : Ctx := (.ctor, .star) :: Γ₀_one
  have hΓ₁ : WfCtx Γ₁ := .consCtor wf_one.hasType_star
  have hc0 : HasType Γ₁ (.cvar 0) .star := .var_lookupCtor hΓ₁ rfl
  have hc1 : HasType Γ₁ (.cvar 1) .star := .var_lookupCtor hΓ₁ rfl
  have hH := HasType.arrTT hc0 hc1; have hT := HasType.arrTT hc0 hc0
  have hS1 := hasType_streamType hc1; have hT2 := HasType.weakTerm hT hH
  have hc0_3 := HasType.weakTerm (.weakTerm hc0 hH) hT2
  have hΓ₄ : WfCtx ((.term, .cvar 0) :: (.term, arr (.cvar 0) (.cvar 0)) ::
      (.term, arr (.cvar 0) (.cvar 1)) :: Γ₁) := .consTerm hc0_3
  have h0 : HasType Γ₀_one (corecStream (.cvar 0)) (.pi .ctor .star (arr (arr (.cvar 0) (.cvar 1))
      (arr (arr (.cvar 0) (.cvar 0)) (arr (.cvar 0) (streamType (.cvar 1)))))) :=
    .lamCtor (.piCT wf_one.hasType_star (.arrTT hH (.arrTT hT (.arrTT hc0 hS1)))) isSort_star
      (.lam_arrTT hH (.arrTT hT (.arrTT hc0 hS1)) (.lam_arrTT hT2 (.arrTT (.weakTerm hc0 hH)
        (.weakTerm hS1 hH)) (.lam_arrTT hc0_3 (.weakTerm (.weakTerm hS1 hH) hT2)
          (hasType_packStream (.var_lookupCtor (n := 1) hΓ₄ rfl) (.var_lookupCtor (n := 0) hΓ₄ rfl)
            (.var_lookupTerm (n := 0) hΓ₄ rfl) (.var_lookupTerm (n := 2) hΓ₄ rfl)
            (.var_lookupTerm (n := 1) hΓ₄ rfl)))))
  simpa only [subst_corecStream, subst_pi_ctor, subst_star, subst_arr, subst_streamType,
    subst_cvar, liftSubstC_zero, liftSubstC_succ] using inst_one_ctor h0 hσ
/-- Applied typing of `corecStream`. -/
theorem hasType_app_corecStream {Γ : Ctx} {σ τ h t x : PTerm}
    (hσ : HasType Γ σ .star) (hτ : HasType Γ τ .star) (hh : HasType Γ h (arr τ σ))
    (ht : HasType Γ t (arr τ τ)) (hx : HasType Γ x τ) :
    HasType Γ (.app (.app (.app (.app (corecStream σ) τ) h) t) x) (streamType σ) := by
  have h1 : HasType Γ (.app (corecStream σ) τ)
      (arr (arr τ σ) (arr (arr τ τ) (arr τ (streamType σ)))) := by
    simpa only [substC0_arr, substC0_streamType, substC0_cvar_zero, substC0_shiftC1] using
      HasType.appCtor (hasType_corecStream hσ) hτ
  exact HasType.app_arr (HasType.app_arr (HasType.app_arr h1 hh) ht) hx
/-- Stream head destructor $\mathsf{hd} : \mathsf{Stream}_\sigma \to \sigma$
(`SBpaper.tex`, line 756). -/
@[expose] def hdStream (σ : PTerm) : PTerm :=
  .lam .term (streamType σ) (.app (.app (.tvar 0) σ.shiftT1)
    (.lam .ctor .star (.lam .term (.cvar 0) (.lam .term (arr (.cvar 0) σ.shiftT1.shiftC1.shiftT1)
      (.lam .term (arr (.cvar 0) (.cvar 0)) (.app (.tvar 1) (.tvar 2)))))))
theorem hdStream_def (σ : PTerm) : hdStream σ =
    .lam .term (streamType σ) (.app (.app (.tvar 0) σ.shiftT1)
      (.lam .ctor .star (.lam .term (.cvar 0) (.lam .term (arr (.cvar 0) σ.shiftT1.shiftC1.shiftT1)
        (.lam .term (arr (.cvar 0) (.cvar 0)) (.app (.tvar 1) (.tvar 2))))))) := rfl
@[simp, grind =] theorem ren_hdStream (ft fc : ℕ → ℕ) (σ : PTerm) :
    (hdStream σ).ren ft fc = hdStream (σ.ren ft fc) := by
  simp only [hdStream_def, ren_lam_term, ren_lam_ctor, ren_streamType, ren_app, ren_star, ren_arr,
    ren_tvar, ren_cvar, liftRen_zero, liftRen_succ, shiftT1_def, shiftC1_def, ren_comp]; rfl
@[simp, grind =] theorem shiftT1_hdStream (σ : PTerm) :
    (hdStream σ).shiftT1 = hdStream σ.shiftT1 := ren_hdStream Nat.succ id σ
@[simp, grind =] theorem shiftC1_hdStream (σ : PTerm) :
    (hdStream σ).shiftC1 = hdStream σ.shiftC1 := ren_hdStream id Nat.succ σ
@[simp, grind =] theorem subst_hdStream (σt σc : ℕ → PTerm) (σ : PTerm) :
    (hdStream σ).subst σt σc = hdStream (σ.subst σt σc) := by
  simp only [hdStream_def, subst_lam_term, subst_lam_ctor, subst_streamType, subst_app, subst_star,
    subst_arr, subst_tvar, subst_cvar, liftSubstT_zero, liftSubstT_succ, liftSubstC_zero,
    shiftT1_def, shiftC1_def, subst_ren, ren_subst]; rfl
/-- Stream tail destructor $\mathsf{tl} : \mathsf{Stream}_\sigma \to \mathsf{Stream}_\sigma$
(`SBpaper.tex`, line 757). -/
@[expose] def tlStream (σ : PTerm) : PTerm :=
  .lam .term (streamType σ) (.app (.app (.tvar 0) (streamType σ.shiftT1))
    (.lam .ctor .star (.lam .term (.cvar 0) (.lam .term (arr (.cvar 0) σ.shiftT1.shiftC1.shiftT1)
      (.lam .term (arr (.cvar 0) (.cvar 0))
        (packStream σ.shiftT1.shiftC1.shiftT1.shiftT1.shiftT1 (.cvar 0)
          (.app (.tvar 0) (.tvar 2)) (.tvar 1) (.tvar 0)))))))
theorem tlStream_def (σ : PTerm) : tlStream σ =
    .lam .term (streamType σ) (.app (.app (.tvar 0) (streamType σ.shiftT1))
      (.lam .ctor .star (.lam .term (.cvar 0) (.lam .term (arr (.cvar 0) σ.shiftT1.shiftC1.shiftT1)
        (.lam .term (arr (.cvar 0) (.cvar 0))
          (packStream σ.shiftT1.shiftC1.shiftT1.shiftT1.shiftT1 (.cvar 0)
            (.app (.tvar 0) (.tvar 2)) (.tvar 1) (.tvar 0))))))) := rfl
@[simp, grind =] theorem ren_tlStream (ft fc : ℕ → ℕ) (σ : PTerm) :
    (tlStream σ).ren ft fc = tlStream (σ.ren ft fc) := by
  simp only [tlStream_def, ren_lam_term, ren_lam_ctor, ren_streamType, ren_app, ren_star, ren_arr,
    ren_packStream, ren_tvar, ren_cvar, liftRen_zero, liftRen_succ, shiftT1_def, shiftC1_def,
    ren_comp]; rfl
@[simp, grind =] theorem shiftT1_tlStream (σ : PTerm) :
    (tlStream σ).shiftT1 = tlStream σ.shiftT1 := ren_tlStream Nat.succ id σ
@[simp, grind =] theorem shiftC1_tlStream (σ : PTerm) :
    (tlStream σ).shiftC1 = tlStream σ.shiftC1 := ren_tlStream id Nat.succ σ
@[simp, grind =] theorem subst_tlStream (σt σc : ℕ → PTerm) (σ : PTerm) :
    (tlStream σ).subst σt σc = tlStream (σ.subst σt σc) := by
  simp only [tlStream_def, subst_lam_term, subst_lam_ctor, subst_streamType, subst_app, subst_star,
    subst_arr, subst_packStream, subst_tvar, subst_cvar, liftSubstT_zero, liftSubstT_succ,
    liftSubstC_zero, shiftT1_def, shiftC1_def, subst_ren, ren_subst]; rfl
/-- Typing of `hdStream`: $\Gamma \vdash \mathsf{hd} : \mathsf{Stream}_\sigma \to \sigma$. -/
theorem hasType_hdStream {Γ : Ctx} {σ : PTerm} (hσ : HasType Γ σ .star) :
    HasType Γ (hdStream σ) (arr (streamType σ) σ) := by
  have hS := hasType_streamType hc0_one
  let Γ₁ : Ctx := (.term, streamType (.cvar 0)) :: Γ₀_one
  have hc0_1 : HasType Γ₁ (.cvar 0) .star := .weakTerm hc0_one hS
  let Γ₂ : Ctx := (.ctor, .star) :: Γ₁
  have hΓ₂ : WfCtx Γ₂ := .consCtor hc0_1.wfCtx.hasType_star
  have ha : HasType Γ₂ (.cvar 0) .star := .var_lookupCtor hΓ₂ rfl
  have hc1 : HasType Γ₂ (.cvar 1) .star := .var_lookupCtor hΓ₂ rfl
  have hH3 := HasType.weakTerm (.arrTT ha hc1) ha
  have hT4 := HasType.weakTerm (.weakTerm (.arrTT ha ha) ha) hH3
  have hΓ₅ : WfCtx ((.term, arr (.cvar 0) (.cvar 0)) :: (.term, arr (.cvar 0) (.cvar 1)) ::
      (.term, .cvar 0) :: Γ₂) := .consTerm hT4
  have h0 : HasType Γ₀_one (hdStream (.cvar 0)) (arr (streamType (.cvar 0)) (.cvar 0)) :=
    .lam_arrTT hS hc0_one (HasType.app_arr (HasType.appCtor (.varTerm hS) hc0_1)
      (.lamCtor (.piCT hc0_1.wfCtx.hasType_star (.arrTT ha (.arrTT (.arrTT ha hc1)
        (.arrTT (.arrTT ha ha) hc1)))) isSort_star
        (.lam_arrTT ha (.arrTT (.arrTT ha hc1) (.arrTT (.arrTT ha ha) hc1))
          (.lam_arrTT hH3 (.arrTT (.weakTerm (.arrTT ha ha) ha) (.weakTerm hc1 ha))
            (.lam_arrTT hT4 (.weakTerm (.weakTerm hc1 ha) hH3)
              (HasType.app_arr (.var_lookupTerm (n := 1) hΓ₅ rfl)
                (.var_lookupTerm (n := 2) hΓ₅ rfl)))))))
  simpa only [subst_hdStream, subst_arr, subst_streamType, subst_cvar] using inst_one_ctor h0 hσ
/-- Typing of `tlStream`: $\Gamma \vdash \mathsf{tl} :
\mathsf{Stream}_\sigma \to \mathsf{Stream}_\sigma$. -/
theorem hasType_tlStream {Γ : Ctx} {σ : PTerm} (hσ : HasType Γ σ .star) :
    HasType Γ (tlStream σ) (arr (streamType σ) (streamType σ)) := by
  have hS := hasType_streamType hc0_one
  let Γ₁ : Ctx := (.term, streamType (.cvar 0)) :: Γ₀_one
  have hS1 : HasType Γ₁ (streamType (.cvar 0)) .star := .weakTerm hS hS
  let Γ₂ : Ctx := (.ctor, .star) :: Γ₁
  have hΓ₂ : WfCtx Γ₂ := .consCtor hS1.wfCtx.hasType_star
  have ha : HasType Γ₂ (.cvar 0) .star := .var_lookupCtor hΓ₂ rfl
  have hc1 : HasType Γ₂ (.cvar 1) .star := .var_lookupCtor hΓ₂ rfl
  have hS2 := hasType_streamType hc1; have hH3 := HasType.weakTerm (.arrTT ha hc1) ha
  have hT4 := HasType.weakTerm (.weakTerm (.arrTT ha ha) ha) hH3
  have hΓ₅ : WfCtx ((.term, arr (.cvar 0) (.cvar 0)) :: (.term, arr (.cvar 0) (.cvar 1)) ::
      (.term, .cvar 0) :: Γ₂) := .consTerm hT4
  have h0 : HasType Γ₀_one (tlStream (.cvar 0))
      (arr (streamType (.cvar 0)) (streamType (.cvar 0))) :=
    .lam_arrTT hS hS (HasType.app_arr (HasType.appCtor (.varTerm hS) hS1)
      (.lamCtor (.piCT hS1.wfCtx.hasType_star (.arrTT ha (.arrTT (.arrTT ha hc1)
        (.arrTT (.arrTT ha ha) hS2)))) isSort_star
        (.lam_arrTT ha (.arrTT (.arrTT ha hc1) (.arrTT (.arrTT ha ha) hS2))
          (.lam_arrTT hH3 (.arrTT (.weakTerm (.arrTT ha ha) ha) (.weakTerm hS2 ha))
            (.lam_arrTT hT4 (.weakTerm (.weakTerm hS2 ha) hH3)
              (hasType_packStream (.var_lookupCtor (n := 1) hΓ₅ rfl)
                (.var_lookupCtor (n := 0) hΓ₅ rfl)
                (HasType.app_arr (.var_lookupTerm (n := 0) hΓ₅ rfl)
                  (.var_lookupTerm (n := 2) hΓ₅ rfl))
                (.var_lookupTerm (n := 1) hΓ₅ rfl) (.var_lookupTerm (n := 0) hΓ₅ rfl)))))))
  simpa only [subst_tlStream, subst_arr, subst_streamType, subst_cvar] using inst_one_ctor h0 hσ
/-- Map from curried `streamType σ` to uncurried `streamExistsType σ` (Example 2.5, Footnote 2). -/
@[expose] def streamToExists (σ : PTerm) : PTerm :=
  .lam .term (streamType σ) (.app (.app (.tvar 0) (streamExistsType σ.shiftT1))
    (.lam .ctor .star (.lam .term (.cvar 0) (.lam .term (arr (.cvar 0) σ.shiftT1.shiftC1.shiftT1)
      (.lam .term (arr (.cvar 0) (.cvar 0))
        (packStreamExists σ.shiftT1.shiftC1.shiftT1.shiftT1.shiftT1 (.cvar 0)
          (.tvar 2) (.tvar 1) (.tvar 0)))))))
theorem streamToExists_def (σ : PTerm) : streamToExists σ =
    .lam .term (streamType σ) (.app (.app (.tvar 0) (streamExistsType σ.shiftT1))
      (.lam .ctor .star (.lam .term (.cvar 0) (.lam .term (arr (.cvar 0) σ.shiftT1.shiftC1.shiftT1)
        (.lam .term (arr (.cvar 0) (.cvar 0))
          (packStreamExists σ.shiftT1.shiftC1.shiftT1.shiftT1.shiftT1 (.cvar 0)
            (.tvar 2) (.tvar 1) (.tvar 0))))))) := rfl
private lemma subst_streamToExists (σt σc : ℕ → PTerm) (σ : PTerm) :
    (streamToExists σ).subst σt σc = streamToExists (σ.subst σt σc) := by
  simp only [streamToExists_def, subst_lam_term, subst_lam_ctor, subst_streamType,
    subst_streamExistsType, subst_app, subst_star, subst_arr, subst_packStreamExists, subst_tvar,
    subst_cvar, liftSubstT_zero, liftSubstT_succ, liftSubstC_zero, shiftT1_def, shiftC1_def,
    subst_ren, ren_subst]; rfl
private def streamUnpackHandler (σ : PTerm) : PTerm :=
  let HT := prodType (arr (.cvar 0) σ.shiftC1.shiftT1) (arr (.cvar 0) (.cvar 0))
  .lam .ctor .star (.lam .term (streamStateType σ)
    (packStream σ.shiftC1.shiftT1 (.cvar 0)
      (.app (prodFst (.cvar 0) HT) (.tvar 0))
      (.app (prodFst (arr (.cvar 0) σ.shiftC1.shiftT1) (arr (.cvar 0) (.cvar 0)))
        (.app (prodSnd (.cvar 0) HT) (.tvar 0)))
      (.app (prodSnd (arr (.cvar 0) σ.shiftC1.shiftT1) (arr (.cvar 0) (.cvar 0)))
        (.app (prodSnd (.cvar 0) HT) (.tvar 0)))))
/-- Map from uncurried `streamExistsType σ` to curried `streamType σ` (Example 2.5, Footnote 2). -/
@[expose] def existsToStream (σ : PTerm) : PTerm :=
  let HT := prodType (arr (.cvar 0) σ.shiftT1.shiftC1.shiftT1) (arr (.cvar 0) (.cvar 0))
  .lam .term (streamExistsType σ) (.app (.app (.app (recExistsTerm (streamStateType σ.shiftT1))
      (streamType σ.shiftT1))
    (.lam .ctor .star (.lam .term (streamStateType σ.shiftT1)
      (packStream σ.shiftT1.shiftC1.shiftT1 (.cvar 0) (.app (prodFst (.cvar 0) HT) (.tvar 0))
        (.app (prodFst (arr (.cvar 0) σ.shiftT1.shiftC1.shiftT1) (arr (.cvar 0) (.cvar 0)))
          (.app (prodSnd (.cvar 0) HT) (.tvar 0)))
        (.app (prodSnd (arr (.cvar 0) σ.shiftT1.shiftC1.shiftT1) (arr (.cvar 0) (.cvar 0)))
          (.app (prodSnd (.cvar 0) HT) (.tvar 0))))))) (.tvar 0))
theorem existsToStream_def (σ : PTerm) : existsToStream σ =
    .lam .term (streamExistsType σ) (.app (.app (.app (recExistsTerm (streamStateType σ.shiftT1))
        (streamType σ.shiftT1))
      (.lam .ctor .star (.lam .term (streamStateType σ.shiftT1)
        (packStream σ.shiftT1.shiftC1.shiftT1 (.cvar 0)
          (.app (prodFst (.cvar 0) (prodType (arr (.cvar 0) σ.shiftT1.shiftC1.shiftT1)
            (arr (.cvar 0) (.cvar 0)))) (.tvar 0))
          (.app (prodFst (arr (.cvar 0) σ.shiftT1.shiftC1.shiftT1) (arr (.cvar 0) (.cvar 0)))
            (.app (prodSnd (.cvar 0) (prodType (arr (.cvar 0) σ.shiftT1.shiftC1.shiftT1)
              (arr (.cvar 0) (.cvar 0)))) (.tvar 0)))
          (.app (prodSnd (arr (.cvar 0) σ.shiftT1.shiftC1.shiftT1) (arr (.cvar 0) (.cvar 0)))
            (.app (prodSnd (.cvar 0) (prodType (arr (.cvar 0) σ.shiftT1.shiftC1.shiftT1)
              (arr (.cvar 0) (.cvar 0)))) (.tvar 0))))))) (.tvar 0)) := rfl
private lemma subst_existsToStream (σt σc : ℕ → PTerm) (σ : PTerm) :
    (existsToStream σ).subst σt σc = existsToStream (σ.subst σt σc) := by
  simp only [existsToStream_def, subst_lam_term, subst_lam_ctor, subst_streamExistsType,
    subst_streamType, subst_app, subst_recExistsTerm_state, subst_packStream, subst_prodFst,
    subst_prodSnd, subst_prodType, subst_arr, subst_star, subst_tvar, subst_cvar, liftSubstT_zero,
    liftSubstC_zero]
  rw [subst_shiftT1_under σt σc σ]
  have hst : (streamStateType σ.shiftT1).subst (fun n ↦ (liftSubstT σt n).shiftC1)
      (liftSubstC fun n ↦ (σc n).shiftT1) = streamStateType (σ.subst σt σc).shiftT1 := by
    rw [subst_streamStateType, subst_shiftT1_under]
  have hs3 : σ.shiftT1.shiftC1.shiftT1.subst (liftSubstT fun n ↦ (liftSubstT σt n).shiftC1)
      (fun n ↦ (liftSubstC fun n ↦ (σc n).shiftT1) n |>.shiftT1) =
      (σ.subst σt σc).shiftT1.shiftC1.shiftT1 := by
    rw [subst_shiftC1_shiftT1_under, subst_shiftT1_under]
  rw [hst, hs3]; rfl
/-- Typing of `streamToExists`: $\Gamma \vdash \mathsf{streamToExists}\ \sigma :
\mathsf{Stream}_\sigma \to \mathsf{streamExistsType}\ \sigma$. -/
theorem hasType_streamToExists {Γ : Ctx} {σ : PTerm} (hσ : HasType Γ σ .star) :
    HasType Γ (streamToExists σ) (arr (streamType σ) (streamExistsType σ)) := by
  have hS := hasType_streamType hc0_one; have hE := hasType_streamExistsType hc0_one
  let Γ₁ : Ctx := (.term, streamType (.cvar 0)) :: Γ₀_one
  have hE1 : HasType Γ₁ (streamExistsType (.cvar 0)) .star := .weakTerm hE hS
  let Γ₂ : Ctx := (.ctor, .star) :: Γ₁
  have hΓ₂ : WfCtx Γ₂ := .consCtor hE1.wfCtx.hasType_star
  have ha : HasType Γ₂ (.cvar 0) .star := .var_lookupCtor hΓ₂ rfl
  have hc1 : HasType Γ₂ (.cvar 1) .star := .var_lookupCtor hΓ₂ rfl
  have hE2 := hasType_streamExistsType hc1; have hH3 := HasType.weakTerm (.arrTT ha hc1) ha
  have hT4 := HasType.weakTerm (.weakTerm (.arrTT ha ha) ha) hH3
  have hΓ₅ : WfCtx ((.term, arr (.cvar 0) (.cvar 0)) :: (.term, arr (.cvar 0) (.cvar 1)) ::
      (.term, .cvar 0) :: Γ₂) := .consTerm hT4
  have h0 : HasType Γ₀_one (streamToExists (.cvar 0))
      (arr (streamType (.cvar 0)) (streamExistsType (.cvar 0))) :=
    .lam_arrTT hS hE (HasType.app_arr (HasType.appCtor (.varTerm hS) hE1)
      (.lamCtor (.piCT hE1.wfCtx.hasType_star (.arrTT ha (.arrTT (.arrTT ha hc1)
        (.arrTT (.arrTT ha ha) hE2)))) isSort_star
        (.lam_arrTT ha (.arrTT (.arrTT ha hc1) (.arrTT (.arrTT ha ha) hE2))
          (.lam_arrTT hH3 (.arrTT (.weakTerm (.arrTT ha ha) ha) (.weakTerm hE2 ha))
            (.lam_arrTT hT4 (.weakTerm (.weakTerm hE2 ha) hH3)
              (hasType_packStreamExists (.var_lookupCtor (n := 1) hΓ₅ rfl)
                (.var_lookupCtor (n := 0) hΓ₅ rfl) (.var_lookupTerm (n := 2) hΓ₅ rfl)
                (.var_lookupTerm (n := 1) hΓ₅ rfl) (.var_lookupTerm (n := 0) hΓ₅ rfl)))))))
  simpa only [subst_streamToExists, subst_arr, subst_streamType, subst_streamExistsType, subst_cvar]
    using inst_one_ctor h0 hσ
/-- Typing of `existsToStream`: $\Gamma \vdash \mathsf{existsToStream}\ \sigma :
\mathsf{streamExistsType}\ \sigma \to \mathsf{Stream}_\sigma$. -/
theorem hasType_existsToStream {Γ : Ctx} {σ : PTerm} (hσ : HasType Γ σ .star) :
    HasType Γ (existsToStream σ) (arr (streamExistsType σ) (streamType σ)) := by
  have hS := hasType_streamType hc0_one; have hE := hasType_streamExistsType hc0_one
  let Γ₁ : Ctx := (.term, streamExistsType (.cvar 0)) :: Γ₀_one
  have hc0_1 : HasType Γ₁ (.cvar 0) .star := .weakTerm hc0_one hE
  have hSt := hasType_streamStateType hc0_1
  let Γ₃ : Ctx := (.term, streamStateType (.cvar 0)) :: (.ctor, .star) :: Γ₁
  have hΓ₃ : WfCtx Γ₃ := .consTerm hSt
  have ha : HasType Γ₃ (.cvar 0) .star := .var_lookupCtor hΓ₃ rfl
  have hc1 : HasType Γ₃ (.cvar 1) .star := .var_lookupCtor hΓ₃ rfl
  have hH := HasType.arrTT ha hc1; have hT := HasType.arrTT ha ha
  have hp : HasType Γ₃ (.tvar 0) (prodType (.cvar 0) (prodType (arr (.cvar 0) (.cvar 1))
      (arr (.cvar 0) (.cvar 0)))) := .varTerm hSt
  have h23 := HasType.app_arr (hasType_prodSnd ha (hasType_prodType hH hT)) hp
  have hS2 := hasType_streamType (.var_lookupCtor (n := 1) (.consCtor hc0_1.wfCtx.hasType_star) rfl)
  have hg : HasType Γ₁ (streamUnpackHandler (.cvar 0))
      (.pi .ctor .star (arr (streamStateType (.cvar 0)) (streamType (.cvar 1)))) :=
    .lamCtor (.piCT hc0_1.wfCtx.hasType_star (.arrTT hSt hS2)) isSort_star (.lam_arrTT hSt hS2
      (hasType_packStream hc1 ha (HasType.app_arr (hasType_prodFst ha (hasType_prodType hH hT)) hp)
        (HasType.app_arr (hasType_prodFst hH hT) h23)
        (HasType.app_arr (hasType_prodSnd hH hT) h23)))
  have h0 : HasType Γ₀_one (existsToStream (.cvar 0))
      (arr (streamExistsType (.cvar 0)) (streamType (.cvar 0))) :=
    .lam_arrTT hE hS (hasType_app_recExistsTerm hSt (.weakTerm hS hE) hg (.varTerm hE))
  simpa only [subst_existsToStream, subst_arr, subst_streamExistsType, subst_streamType, subst_cvar]
    using inst_one_ctor h0 hσ
/-- $\beta$-computation `corec τ h t x =_β packStream σ τ x h t`. -/
theorem betaConv_corecStream_apply (σ τ h t x : PTerm) :
    BetaConv (.app (.app (.app (.app (corecStream σ) τ) h) t) x) (packStream σ τ x h t) := by
  have h0 : BetaConv (.app (.app (.app (.app (corecStream (.cvar 0)) (.cvar 1)) (.tvar 0))
      (.tvar 1)) (.tvar 2)) (packStream (.cvar 0) (.cvar 1) (.tvar 2) (.tvar 0) (.tvar 1)) :=
    stepApp1 (stepApp1 (stepApp1 (stepC (.refl _)) (stepT (.refl _))) (stepT (.refl _)))
      (stepT (.refl _))
  simpa only [subst_app, subst_corecStream, subst_packStream, subst_cvar, subst_tvar] using
    h0.subst (σt := fun | 0 => h | 1 => t | _ => x) (σc := fun | 0 => σ | _ => τ)
      (fun _ ↦ .refl _) (fun _ ↦ .refl _)
/-- $\beta$-computation `hd (packStream σ τ a h t) =_β h a`. -/
theorem betaConv_hdStream_packStream (σ τ a h t : PTerm) :
    BetaConv (.app (hdStream σ) (packStream σ τ a h t)) (.app h a) := by
  have h0 : BetaConv (.app (hdStream (.cvar 0))
      (packStream (.cvar 0) (.cvar 1) (.tvar 0) (.tvar 1) (.tvar 2))) (.app (.tvar 1) (.tvar 0)) :=
    stepT (stepApp1 (stepC (.refl _)) (stepT (stepApp1 (stepApp1 (stepApp1 (stepC (.refl _))
      (stepT (.refl _))) (stepT (.refl _))) (stepT (.refl _)))))
  simpa only [subst_app, subst_hdStream, subst_packStream, subst_cvar, subst_tvar] using
    h0.subst (σt := fun | 0 => a | 1 => h | _ => t) (σc := fun | 0 => σ | _ => τ)
      (fun _ ↦ .refl _) (fun _ ↦ .refl _)
/-- $\beta$-computation `tl (packStream σ τ a h t) =_β packStream σ τ (t a) h t`. -/
theorem betaConv_tlStream_packStream (σ τ a h t : PTerm) :
    BetaConv (.app (tlStream σ) (packStream σ τ a h t)) (packStream σ τ (.app t a) h t) := by
  have h0 : BetaConv (.app (tlStream (.cvar 0))
      (packStream (.cvar 0) (.cvar 1) (.tvar 0) (.tvar 1) (.tvar 2)))
      (packStream (.cvar 0) (.cvar 1) (.app (.tvar 2) (.tvar 0)) (.tvar 1) (.tvar 2)) :=
    stepT (stepApp1 (stepC (.refl _)) (stepT (stepApp1 (stepApp1 (stepApp1 (stepC (.refl _))
      (stepT (.refl _))) (stepT (.refl _))) (stepT (.refl _)))))
  simpa only [subst_app, subst_tlStream, subst_packStream, subst_cvar, subst_tvar] using
    h0.subst (σt := fun | 0 => a | 1 => h | _ => t) (σc := fun | 0 => σ | _ => τ)
      (fun _ ↦ .refl _) (fun _ ↦ .refl _)
/-- $\beta$-computation `hd (corec τ h t x) =_β h x` (Example 2.5, `SBpaper.tex`, line 764). -/
theorem betaConv_hdStream_corecStream (σ τ h t x : PTerm) :
    BetaConv (.app (hdStream σ) (.app (.app (.app (.app (corecStream σ) τ) h) t) x)) (.app h x) :=
  (BetaConv.app (.refl _) (betaConv_corecStream_apply σ τ h t x)).trans
    (betaConv_hdStream_packStream σ τ x h t)
/-- $\beta$-computation `tl (corec τ h t x) =_β corec τ h t (t x)` (`SBpaper.tex`, line 765). -/
theorem betaConv_tlStream_corecStream (σ τ h t x : PTerm) :
    BetaConv (.app (tlStream σ) (.app (.app (.app (.app (corecStream σ) τ) h) t) x))
      (.app (.app (.app (.app (corecStream σ) τ) h) t) (.app t x)) :=
  ((BetaConv.app (.refl _) (betaConv_corecStream_apply σ τ h t x)).trans
    (betaConv_tlStream_packStream σ τ x h t)).trans
    (betaConv_corecStream_apply σ τ h t (.app t x)).symm
/-- Isomorphism $\beta$-law: `streamToExists` maps `packStream` to `packStreamExists`. -/
theorem betaConv_streamToExists_packStream (σ τ a h t : PTerm) :
    BetaConv (.app (streamToExists σ) (packStream σ τ a h t)) (packStreamExists σ τ a h t) := by
  have h0 : BetaConv (.app (streamToExists (.cvar 0))
      (packStream (.cvar 0) (.cvar 1) (.tvar 0) (.tvar 1) (.tvar 2)))
      (packStreamExists (.cvar 0) (.cvar 1) (.tvar 0) (.tvar 1) (.tvar 2)) :=
    stepT (stepApp1 (stepC (.refl _)) (stepT (stepApp1 (stepApp1 (stepApp1 (stepC (.refl _))
      (stepT (.refl _))) (stepT (.refl _))) (stepT (.refl _)))))
  simpa only [subst_app, subst_streamToExists, subst_packStream, subst_packStreamExists, subst_cvar,
    subst_tvar] using h0.subst (σt := fun | 0 => a | 1 => h | _ => t)
      (σc := fun | 0 => σ | _ => τ) (fun _ ↦ .refl _) (fun _ ↦ .refl _)
/-- Isomorphism $\beta$-law: `existsToStream` maps `packStreamExists` to `packStream`. -/
theorem betaConv_existsToStream_packStreamExists (σ τ a h t : PTerm) :
    BetaConv (.app (existsToStream σ) (packStreamExists σ τ a h t)) (packStream σ τ a h t) := by
  let P0 := packStreamExists (.cvar 0) (.cvar 1) (.tvar 0) (.tvar 1) (.tvar 2)
  let HT := prodType (arr (.cvar 1) (.cvar 0)) (arr (.cvar 1) (.cvar 1))
  let pairHT := PTerm.app (.app (prodPair (arr (.cvar 1) (.cvar 0)) (arr (.cvar 1) (.cvar 1)))
    (.tvar 1)) (.tvar 2)
  let triple := PTerm.app (.app (prodPair (.cvar 1) HT) (.tvar 0)) pairHT
  have hrec := betaConv_recExistsTerm_packTerm (streamStateType (.cvar 0)) (streamType (.cvar 0))
    (streamUnpackHandler (.cvar 0)) (.cvar 1) triple
  have h1 : BetaConv (.app (existsToStream (.cvar 0)) P0)
      (packStream (.cvar 0) (.cvar 1) (.app (prodFst (.cvar 1) HT) triple)
        (.app (prodFst (arr (.cvar 1) (.cvar 0)) (arr (.cvar 1) (.cvar 1)))
          (.app (prodSnd (.cvar 1) HT) triple))
        (.app (prodSnd (arr (.cvar 1) (.cvar 0)) (arr (.cvar 1) (.cvar 1)))
          (.app (prodSnd (.cvar 1) HT) triple))) :=
    stepT (hrec.trans (stepApp1 (stepC (.refl _)) (stepT (.refl _))))
  have hfst := betaConv_prodFst_prodPair (.cvar 1) HT (.tvar 0) pairHT
  have hsnd := betaConv_prodSnd_prodPair (.cvar 1) HT (.tvar 0) pairHT
  have hh := (BetaConv.app (.refl _) hsnd).trans
    (betaConv_prodFst_prodPair (arr (.cvar 1) (.cvar 0)) (arr (.cvar 1) (.cvar 1)) (.tvar 1)
      (.tvar 2))
  have ht' := (BetaConv.app (.refl _) hsnd).trans
    (betaConv_prodSnd_prodPair (arr (.cvar 1) (.cvar 0)) (arr (.cvar 1) (.cvar 1)) (.tvar 1)
      (.tvar 2))
  have h0 : BetaConv (.app (existsToStream (.cvar 0)) P0)
      (packStream (.cvar 0) (.cvar 1) (.tvar 0) (.tvar 1) (.tvar 2)) :=
    h1.trans (.lam (.refl _) (.lam (.refl _) (.app (.app (.app (.refl _) hfst.shiftC1.shiftT1)
      hh.shiftC1.shiftT1) ht'.shiftC1.shiftT1)))
  simpa only [P0, subst_app, subst_existsToStream, subst_packStreamExists, subst_packStream,
    subst_cvar, subst_tvar] using h0.subst (σt := fun | 0 => a | 1 => h | _ => t)
      (σc := fun | 0 => σ | _ => τ) (fun _ ↦ .refl _) (fun _ ↦ .refl _)
/-- Round-trip `existsToStream (streamToExists (packStream ...)) =_β packStream`. -/
theorem betaConv_existsToStream_streamToExists_packStream (σ τ a h t : PTerm) :
    BetaConv (.app (existsToStream σ) (.app (streamToExists σ) (packStream σ τ a h t)))
      (packStream σ τ a h t) :=
  (BetaConv.app (.refl _) (betaConv_streamToExists_packStream σ τ a h t)).trans
    (betaConv_existsToStream_packStreamExists σ τ a h t)
/-- Round-trip `streamToExists (existsToStream (packStreamExists ...)) =_β packStreamExists`. -/
theorem betaConv_streamToExists_existsToStream_packStreamExists (σ τ a h t : PTerm) :
    BetaConv (.app (streamToExists σ) (.app (existsToStream σ) (packStreamExists σ τ a h t)))
      (packStreamExists σ τ a h t) :=
  (BetaConv.app (.refl _) (betaConv_existsToStream_packStreamExists σ τ a h t)).trans
    (betaConv_streamToExists_packStream σ τ a h t)
/-- Stream bisimulation predicate on $R : \mathsf{Stream}_\sigma \to \mathsf{Stream}_\sigma \to
\star$ (`SBpaper.tex`, lines 771–772). -/
@[expose] def isBisimStream (σ R : PTerm) : PTerm :=
  andType
    (.pi .term (streamType σ) (.pi .term (streamType σ.shiftT1)
      (arr (.app (.app R.shiftT1.shiftT1 (.tvar 1)) (.tvar 0))
        (.app (.app R.shiftT1.shiftT1 (.tvar 0)) (.tvar 1)))))
    (.pi .term (streamType σ) (.pi .term (streamType σ.shiftT1)
      (arr (.app (.app R.shiftT1.shiftT1 (.tvar 1)) (.tvar 0))
        (andType
          (leibnizEq σ.shiftT1.shiftT1 (.app (hdStream σ.shiftT1.shiftT1) (.tvar 1))
            (.app (hdStream σ.shiftT1.shiftT1) (.tvar 0)))
          (.app (.app R.shiftT1.shiftT1 (.app (tlStream σ.shiftT1.shiftT1) (.tvar 1)))
            (.app (tlStream σ.shiftT1.shiftT1) (.tvar 0)))))))
theorem isBisimStream_def (σ R : PTerm) : isBisimStream σ R =
    andType
      (.pi .term (streamType σ) (.pi .term (streamType σ.shiftT1)
        (arr (.app (.app R.shiftT1.shiftT1 (.tvar 1)) (.tvar 0))
          (.app (.app R.shiftT1.shiftT1 (.tvar 0)) (.tvar 1)))))
      (.pi .term (streamType σ) (.pi .term (streamType σ.shiftT1)
        (arr (.app (.app R.shiftT1.shiftT1 (.tvar 1)) (.tvar 0))
          (andType
            (leibnizEq σ.shiftT1.shiftT1 (.app (hdStream σ.shiftT1.shiftT1) (.tvar 1))
              (.app (hdStream σ.shiftT1.shiftT1) (.tvar 0)))
            (.app (.app R.shiftT1.shiftT1 (.app (tlStream σ.shiftT1.shiftT1) (.tvar 1)))
              (.app (tlStream σ.shiftT1.shiftT1) (.tvar 0))))))) := rfl
@[simp, grind =] theorem subst_isBisimStream (σt σc : ℕ → PTerm) (σ R : PTerm) :
    (isBisimStream σ R).subst σt σc = isBisimStream (σ.subst σt σc) (R.subst σt σc) := by
  simp only [isBisimStream_def, subst_prodType, subst_pi_term, subst_streamType, subst_arr,
    subst_app, subst_leibnizEq, subst_hdStream, subst_tlStream, subst_tvar, liftSubstT_zero,
    liftSubstT_succ, shiftT1_def, subst_ren, ren_subst]; rfl
@[simp, grind =] theorem substC0_isBisimStream (P σ R : PTerm) :
    PTerm.substC0 P (isBisimStream σ R) =
      isBisimStream (PTerm.substC0 P σ) (PTerm.substC0 P R) := by
  rw [substC0_def, subst_isBisimStream, ← substC0_def, ← substC0_def]
/-- Formation of `isBisimStream σ R : ⋆`. -/
theorem hasType_isBisimStream {Γ : Ctx} {σ R : PTerm}
    (hσ : HasType Γ σ .star) (hR : HasType Γ R (arr (streamType σ) (arr (streamType σ) .star))) :
    HasType Γ (isBisimStream σ R) .star := by
  have hS := hasType_streamType hσ
  have hS1 : HasType ((.term, streamType σ) :: Γ) (streamType σ.shiftT1) .star := by
    simpa only [shiftT1_streamType, shiftT1_star] using HasType.weakTerm hS hS
  let Γ₂ : Ctx := (.term, streamType σ.shiftT1) :: (.term, streamType σ) :: Γ
  have hσ2 : HasType Γ₂ σ.shiftT1.shiftT1 .star := .weakTerm (.weakTerm hσ hS) hS1
  have hx : HasType Γ₂ (.tvar 1) (streamType σ.shiftT1.shiftT1) := by
    simpa only [shiftT1_streamType, shiftT1_tvar] using HasType.weakTerm (.varTerm hS) hS1
  have hy : HasType Γ₂ (.tvar 0) (streamType σ.shiftT1.shiftT1) := by
    simpa only [shiftT1_streamType] using HasType.varTerm hS1
  have hR2 : HasType Γ₂ R.shiftT1.shiftT1
      (arr (streamType σ.shiftT1.shiftT1) (arr (streamType σ.shiftT1.shiftT1) .star)) := by
    simpa only [shiftT1_arr, shiftT1_streamType, shiftT1_star] using
      HasType.weakTerm (.weakTerm hR hS) hS1
  have hRxy := HasType.app_arr (HasType.app_arr hR2 hx) hy
  have hhd := hasType_hdStream hσ2; have htl := hasType_tlStream hσ2
  exact hasType_prodType (.piTT hS (.piTT hS1 (.arrTT hRxy (HasType.app_arr (HasType.app_arr hR2 hy)
      hx)))) (.piTT hS (.piTT hS1 (.arrTT hRxy (hasType_prodType
      (hasType_leibnizEq hσ2 (HasType.app_arr hhd hx) (HasType.app_arr hhd hy))
      (HasType.app_arr (HasType.app_arr hR2 (HasType.app_arr htl hx)) (HasType.app_arr htl hy))))))
/-- Impredicative stream bisimilarity $s \sim t$ (`SBpaper.tex`, line 771). -/
@[expose] def bisimStream (σ s t : PTerm) : PTerm :=
  .pi .ctor .star (arr (.pi .ctor (arr (streamType σ.shiftC1) (arr (streamType σ.shiftC1) .star))
    (arr (isBisimStream σ.shiftC1.shiftC1 (.cvar 0))
      (arr (.app (.app (.cvar 0) s.shiftC1.shiftC1) t.shiftC1.shiftC1) (.cvar 1)))) (.cvar 0))
theorem bisimStream_def (σ s t : PTerm) : bisimStream σ s t =
    .pi .ctor .star (arr (.pi .ctor (arr (streamType σ.shiftC1) (arr (streamType σ.shiftC1) .star))
      (arr (isBisimStream σ.shiftC1.shiftC1 (.cvar 0))
        (arr (.app (.app (.cvar 0) s.shiftC1.shiftC1) t.shiftC1.shiftC1) (.cvar 1)))) (.cvar 0)) :=
  rfl
/-- Formation of $s \sim t : \star$. -/
theorem hasType_bisimStream {Γ : Ctx} {σ s t : PTerm}
    (hσ : HasType Γ σ .star) (hs : HasType Γ s (streamType σ)) (ht : HasType Γ t (streamType σ)) :
    HasType Γ (bisimStream σ s t) .star := by
  have hst := hσ.wfCtx.hasType_star
  let Γ₁ : Ctx := (.ctor, .star) :: Γ
  have hc0 : HasType Γ₁ (.cvar 0) .star := .varCtor hst
  have hσ1 : HasType Γ₁ σ.shiftC1 .star := .weakCtor hσ hst
  have hS1 := hasType_streamType hσ1
  have hRK : HasType Γ₁ (arr (streamType σ.shiftC1) (arr (streamType σ.shiftC1) .star)) .box :=
    .arrTK hS1 (.arrTK hS1 hc0.wfCtx.hasType_star)
  let Γ₂ : Ctx := (.ctor, arr (streamType σ.shiftC1) (arr (streamType σ.shiftC1) .star)) :: Γ₁
  have hR : HasType Γ₂ (.cvar 0)
      (arr (streamType σ.shiftC1.shiftC1) (arr (streamType σ.shiftC1.shiftC1) .star)) := by
    simpa only [shiftC1_arr, shiftC1_streamType, shiftC1_star] using HasType.varCtor hRK
  have hs2 : HasType Γ₂ s.shiftC1.shiftC1 (streamType σ.shiftC1.shiftC1) := by
    simpa only [shiftC1_streamType] using HasType.weakCtor (.weakCtor hs hst) hRK
  have ht2 : HasType Γ₂ t.shiftC1.shiftC1 (streamType σ.shiftC1.shiftC1) := by
    simpa only [shiftC1_streamType] using HasType.weakCtor (.weakCtor ht hst) hRK
  exact .piCT hst (.arrTT (.piCT hRK (.arrTT (hasType_isBisimStream (.weakCtor hσ1 hRK) hR)
    (.arrTT (HasType.app_arr (HasType.app_arr hR hs2) ht2) (.weakCtor hc0 hRK)))) hc0)
/-- Stream coinduction principle $\Pi s, t : \mathsf{Stream}_\sigma.\, s \sim t \to
s =_{\mathsf{Stream}_\sigma} t$ (Example 2.5(1), `SBpaper.tex`, line 770). -/
@[expose] def coindStreamType (σ : PTerm) : PTerm :=
  .pi .term (streamType σ) (.pi .term (streamType σ).shiftT1
    (arr (bisimStream σ.shiftT1.shiftT1 (.tvar 1) (.tvar 0))
      (leibnizEq (streamType σ.shiftT1.shiftT1) (.tvar 1) (.tvar 0))))
theorem coindStreamType_def (σ : PTerm) : coindStreamType σ =
    .pi .term (streamType σ) (.pi .term (streamType σ).shiftT1
      (arr (bisimStream σ.shiftT1.shiftT1 (.tvar 1) (.tvar 0))
        (leibnizEq (streamType σ.shiftT1.shiftT1) (.tvar 1) (.tvar 0)))) := rfl
/-- Formation of `coindStreamType σ : ⋆`. -/
theorem hasType_coindStreamType {Γ : Ctx} {σ : PTerm} (hσ : HasType Γ σ .star) :
    HasType Γ (coindStreamType σ) .star := by
  have hS := hasType_streamType hσ; have hS1 := HasType.weakTerm hS hS
  have hσ2 := HasType.weakTerm (.weakTerm hσ hS) hS1
  have hx : HasType ((.term, (streamType σ).shiftT1) :: (.term, streamType σ) :: Γ) (.tvar 1)
      (streamType σ.shiftT1.shiftT1) := by
    simpa only [shiftT1_streamType, shiftT1_tvar] using HasType.weakTerm (.varTerm hS) hS1
  have hy : HasType ((.term, (streamType σ).shiftT1) :: (.term, streamType σ) :: Γ) (.tvar 0)
      (streamType σ.shiftT1.shiftT1) := by
    simpa only [shiftT1_streamType] using HasType.varTerm hS1
  exact .piTT hS (.piTT hS1 (.arrTT (hasType_bisimStream hσ2 hx hy)
    (hasType_leibnizEq (hasType_streamType hσ2) hx hy)))
/-- Uniqueness of the stream corecursor (Example 2.5(2), `SBpaper.tex`, lines 773–778). -/
@[expose] def corecUniqueType (σ : PTerm) : PTerm :=
  .pi .ctor .star (.pi .term (arr (.cvar 0) σ.shiftC1) (.pi .term (arr (.cvar 0) (.cvar 0))
    (.pi .term (arr (.cvar 0) (streamType σ.shiftC1.shiftT1.shiftT1))
      (arr (.pi .term (.cvar 0) (leibnizEq σ.shiftC1.shiftT1.shiftT1.shiftT1.shiftT1
          (.app (hdStream σ.shiftC1.shiftT1.shiftT1.shiftT1.shiftT1) (.app (.tvar 1) (.tvar 0)))
          (.app (.tvar 3) (.tvar 0))))
        (arr (.pi .term (.cvar 0) (leibnizEq (streamType σ.shiftC1.shiftT1.shiftT1.shiftT1.shiftT1)
            (.app (tlStream σ.shiftC1.shiftT1.shiftT1.shiftT1.shiftT1) (.app (.tvar 1) (.tvar 0)))
            (.app (.tvar 1) (.app (.tvar 2) (.tvar 0)))))
          (leibnizEq (arr (.cvar 0) (streamType σ.shiftC1.shiftT1.shiftT1.shiftT1)) (.tvar 0)
            (.app (.app (.app (corecStream σ.shiftC1.shiftT1.shiftT1.shiftT1) (.cvar 0)) (.tvar 2))
              (.tvar 1))))))))
theorem corecUniqueType_def (σ : PTerm) : corecUniqueType σ =
    .pi .ctor .star (.pi .term (arr (.cvar 0) σ.shiftC1) (.pi .term (arr (.cvar 0) (.cvar 0))
      (.pi .term (arr (.cvar 0) (streamType σ.shiftC1.shiftT1.shiftT1))
        (arr (.pi .term (.cvar 0) (leibnizEq σ.shiftC1.shiftT1.shiftT1.shiftT1.shiftT1
            (.app (hdStream σ.shiftC1.shiftT1.shiftT1.shiftT1.shiftT1) (.app (.tvar 1) (.tvar 0)))
            (.app (.tvar 3) (.tvar 0))))
          (arr (.pi .term (.cvar 0)
            (leibnizEq (streamType σ.shiftC1.shiftT1.shiftT1.shiftT1.shiftT1)
              (.app (tlStream σ.shiftC1.shiftT1.shiftT1.shiftT1.shiftT1) (.app (.tvar 1) (.tvar 0)))
              (.app (.tvar 1) (.app (.tvar 2) (.tvar 0)))))
            (leibnizEq (arr (.cvar 0) (streamType σ.shiftC1.shiftT1.shiftT1.shiftT1)) (.tvar 0)
              (.app (.app (.app (corecStream σ.shiftC1.shiftT1.shiftT1.shiftT1) (.cvar 0))
                (.tvar 2)) (.tvar 1)))))))) := rfl
private lemma subst_corecUniqueType (σt σc : ℕ → PTerm) (σ : PTerm) :
    (corecUniqueType σ).subst σt σc = corecUniqueType (σ.subst σt σc) := by
  simp only [corecUniqueType_def, subst_pi_ctor, subst_pi_term, subst_star, subst_arr,
    subst_streamType, subst_leibnizEq, subst_app, subst_hdStream, subst_tlStream,
    subst_corecStream, subst_tvar, subst_cvar, liftSubstT_zero, liftSubstT_succ, liftSubstC_zero,
    shiftT1_cvar, shiftT1_tvar]
  have h1 := subst_shiftC1_under σt σc σ
  have h2 := subst_shiftC1_shiftT2_under σt σc σ
  have h3 := subst_shiftC1_shiftT3_under σt σc σ
  have h4 := subst_shiftC1_shiftT4_under σt σc σ
  rw [h1, h2, h3, h4]
/-- Formation of `corecUniqueType σ : ⋆`. -/
theorem hasType_corecUniqueType {Γ : Ctx} {σ : PTerm} (hσ : HasType Γ σ .star) :
    HasType Γ (corecUniqueType σ) .star := by
  let Γ₁ : Ctx := (.ctor, .star) :: Γ₀_one
  have hΓ₁ : WfCtx Γ₁ := .consCtor wf_one.hasType_star
  have ha1 : HasType Γ₁ (.cvar 0) .star := .var_lookupCtor hΓ₁ rfl
  have hc1 : HasType Γ₁ (.cvar 1) .star := .var_lookupCtor hΓ₁ rfl
  have hH := HasType.arrTT ha1 hc1; have hT2 := HasType.weakTerm (.arrTT ha1 ha1) hH
  have hG3 := HasType.weakTerm (.weakTerm (.arrTT ha1 (hasType_streamType hc1)) hH) hT2
  let Γ₄ : Ctx := (.term, arr (.cvar 0) (streamType (.cvar 1))) ::
    (.term, arr (.cvar 0) (.cvar 0)) :: (.term, arr (.cvar 0) (.cvar 1)) :: Γ₁
  have hΓ₄ : WfCtx Γ₄ := .consTerm hG3
  have ha4 : HasType Γ₄ (.cvar 0) .star := .var_lookupCtor hΓ₄ rfl
  have hc4 : HasType Γ₄ (.cvar 1) .star := .var_lookupCtor hΓ₄ rfl
  have hΓ₅ : WfCtx ((.term, .cvar 0) :: Γ₄) := .consTerm ha4
  have hc5 : HasType ((.term, .cvar 0) :: Γ₄) (.cvar 1) .star := .var_lookupCtor hΓ₅ rfl
  have hx5 : HasType ((.term, .cvar 0) :: Γ₄) (.tvar 0) (.cvar 0) := .var_lookupTerm hΓ₅ rfl
  have hg5 : HasType ((.term, .cvar 0) :: Γ₄) (.tvar 1) (arr (.cvar 0) (streamType (.cvar 1))) :=
    .var_lookupTerm hΓ₅ rfl
  have hgx := HasType.app_arr hg5 hx5
  have hEq1 := HasType.piTT ha4 (hasType_leibnizEq hc5 (HasType.app_arr (hasType_hdStream hc5) hgx)
    (HasType.app_arr (.var_lookupTerm (n := 3) hΓ₅ rfl) hx5))
  have hEq2 := HasType.piTT ha4 (hasType_leibnizEq (hasType_streamType hc5)
    (HasType.app_arr (hasType_tlStream hc5) hgx)
    (HasType.app_arr hg5 (HasType.app_arr (.var_lookupTerm (n := 2) hΓ₅ rfl) hx5)))
  have hEqG := hasType_leibnizEq (.arrTT ha4 (hasType_streamType hc4))
    (.var_lookupTerm (n := 0) hΓ₄ rfl) (HasType.app_arr (HasType.app_arr
      (HasType.appCtor (hasType_corecStream hc4) ha4) (.var_lookupTerm (n := 2) hΓ₄ rfl))
      (.var_lookupTerm (n := 1) hΓ₄ rfl))
  have h0 : HasType Γ₀_one (corecUniqueType (.cvar 0)) .star :=
    .piCT wf_one.hasType_star (.piTT hH (.piTT hT2 (.piTT hG3 (.arrTT hEq1 (.arrTT hEq2 hEqG)))))
  simpa only [subst_corecUniqueType, subst_cvar, subst_star] using inst_one_ctor h0 hσ

end Example2_5


end

end LambdaP2

end Papers.arxiv_2603_04014
