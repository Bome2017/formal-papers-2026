module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Niederhauser, Aart Middeldorp,
   "Towards an HRS Category in TermCOMP", arXiv:2606.25448, https://arxiv.org/abs/2606.25448.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Relation.Confluence
public import Papers.arxiv_2606_25448.Typing

/-! # Confluence of β-Reduction, Unique β-Normal Forms, and βη-Commutation

This module proves confluence of full $\beta$-reduction (`FullBetaStep`) on Church-style locally
nameless terms via parallel $\beta$-reduction, defines unique $\beta$-normal forms `betaNF`
($s{\downarrow_\beta}$) for well-typed terms (Section 2 of `arXiv:2606.25448`), and establishes
the commutation of full $\beta$- and $\eta$-reduction on well-typed terms.

## Main definitions

* `ParBetaStep`: parallel $\beta$-reduction on `TTerm`.
* `IsBetaNF`: $\beta$-normal form predicate $\mathrm{NF}(\beta)$ (`Relation.Normal FullBetaStep`).
* `betaNF`: unique $\beta$-normal form $s{\downarrow_\beta}$ of a well-typed term.

## Main results

* `confluent_fullBetaStep`: confluence of `FullBetaStep` (via `Cslib`'s `Diamond.to_confluent`).
* `HasType.existsUnique_betaNF`: existence and uniqueness of $\beta$-normal forms for well-typed
  terms.
* `IsBetaNF.abs_iff`, `IsBetaNF.fvar_multiApp_iff`, `betaNF_fvar_multiApp`, `betaNF_abs`:
  structural characterizations of $\mathrm{NF}(\beta)$ and `betaNF`.
* `fullEtaStep_betaNF_steps`: if $M \to_\eta N$ on well-typed terms, then
  $M{\downarrow_\beta} \to_\eta^* N{\downarrow_\beta}$.
-/

public section

namespace Papers.arxiv_2606_25448

open Cslib.LambdaCalculus.LocallyNameless.Stlc

universe u v w

/-! ### Parallel β-Reduction and Confluence -/

section Confluence

variable {S : Type u} {F : Type v} {V : Type w}

/-- Parallel $\beta$-reduction on locally closed `TTerm`s. -/
inductive ParBetaStep : TTerm S F V → TTerm S F V → Prop
  /-- Free head reflexivity. -/
  | fvar (h : F ⊕ V) : ParBetaStep (.fvar h) (.fvar h)
  /-- Application congruence. -/
  | app {M M' N N' : TTerm S F V} :
      ParBetaStep M M' → ParBetaStep N N' → ParBetaStep (.app M N) (.app M' N')
  /-- Abstraction congruence. -/
  | abs (σ : Ty S) {M M' : TTerm S F V} (L : Finset V) :
      (∀ x : V, x ∉ L → ParBetaStep (M.open' (.fvar (.inr x))) (M'.open' (.fvar (.inr x)))) →
      ParBetaStep (.abs σ M) (.abs σ M')
  /-- Parallel $\beta$-contraction. -/
  | beta (σ : Ty S) {M M' N N' : TTerm S F V} (L : Finset V) :
      (∀ x : V, x ∉ L → ParBetaStep (M.open' (.fvar (.inr x))) (M'.open' (.fvar (.inr x)))) →
      ParBetaStep N N' → ParBetaStep (.app (.abs σ M) N) (M'.open' N')

theorem ParBetaStep.lc_l [Infinite V] {M M' : TTerm S F V} (h : ParBetaStep M M') : M.LC := by
  induction h with
  | fvar h => exact TTerm.lc_fvar h
  | app _ _ ihM ihN => exact (TTerm.lc_app_iff _ _).mpr ⟨ihM, ihN⟩
  | abs _ L _ ih =>
    obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset L
    exact (TTerm.lcAt_open_iff (TTerm.lc_fvar (.inr x))).mp (ih x hx)
  | beta _ L _ _ ihM ihN =>
    obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset L
    exact (TTerm.lc_app_iff _ _).mpr
      ⟨(TTerm.lcAt_open_iff (TTerm.lc_fvar (.inr x))).mp (ihM x hx), ihN⟩

theorem ParBetaStep.lc_r [Infinite V] {M M' : TTerm S F V} (h : ParBetaStep M M') : M'.LC := by
  induction h with
  | fvar h => exact TTerm.lc_fvar h
  | app _ _ ihM ihN => exact (TTerm.lc_app_iff _ _).mpr ⟨ihM, ihN⟩
  | abs _ L _ ih =>
    obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset L
    exact (TTerm.lcAt_open_iff (TTerm.lc_fvar (.inr x))).mp (ih x hx)
  | @beta _ _ M' _ _ L _ _ ihM ihN =>
    obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset L
    have hM' : M'.LcAt 1 = true :=
      (TTerm.lcAt_open_iff (TTerm.lc_fvar (.inr x))).mp (ihM x hx)
    exact (TTerm.lcAt_open_iff ihN).mpr hM'

theorem ParBetaStep.lc_refl {M : TTerm S F V} (hM : M.LC) : ParBetaStep M M := by
  induction hn : M.size using Nat.strong_induction_on generalizing M with
  | ind n ih =>
    cases M with
    | bvar i => exact (TTerm.not_lc_bvar i hM).elim
    | fvar h => exact ParBetaStep.fvar h
    | app A B =>
      rw [TTerm.lc_app_iff] at hM
      exact ParBetaStep.app
        (ih A.size (by rw [← hn]; simp) hM.1 rfl)
        (ih B.size (by rw [← hn]; simp) hM.2 rfl)
    | abs σ A =>
      refine ParBetaStep.abs σ ∅ fun x _ ↦ ?_
      exact ih (A.open' (.fvar (.inr x))).size
        (by rw [TTerm.size_open_fvar, ← hn]; simp)
        ((TTerm.lcAt_open_iff (TTerm.lc_fvar (.inr x))).mpr hM) rfl

theorem FullBetaStep.to_parBetaStep {M M' : TTerm S F V} (h : FullBetaStep M M') :
    ParBetaStep M M' := by
  induction h with
  | beta σ M N hM hN =>
    refine ParBetaStep.beta σ ∅ (fun x _ ↦ ?_) (ParBetaStep.lc_refl hN)
    exact ParBetaStep.lc_refl ((TTerm.lcAt_open_iff (TTerm.lc_fvar (.inr x))).mpr hM)
  | appL _ hN ih => exact ParBetaStep.app ih (ParBetaStep.lc_refl hN)
  | appR hM _ ih => exact ParBetaStep.app (ParBetaStep.lc_refl hM) ih
  | abs σ L _ ih => exact ParBetaStep.abs σ L ih

theorem ParBetaStep.to_fullBetaSteps [Infinite V] {M M' : TTerm S F V} (h : ParBetaStep M M') :
    Relation.ReflTransGen FullBetaStep M M' := by
  classical
  induction h with
  | fvar _ => exact .refl
  | app hM hN ihM ihN => exact FullBetaStep.steps_app ihM ihN hM.lc_l hN.lc_l
  | @abs σ M M' L _ ih =>
    obtain ⟨x, hxnot⟩ := Infinite.exists_notMem_finset (L ∪ M.fvVars ∪ M'.fvVars)
    exact FullBetaStep.steps_abs_of_var σ
      (fun hm ↦ hxnot (by simp [hm])) (fun hm ↦ hxnot (by simp [hm]))
      (ih x (fun hm ↦ hxnot (by simp [hm])))
  | @beta σ M M' N N' L hM hN ihM ihN =>
    obtain ⟨x, hxnot⟩ := Infinite.exists_notMem_finset (L ∪ M.fvVars ∪ M'.fvVars)
    have hxL : x ∉ L := fun hm ↦ hxnot (by simp [hm])
    have hxM : x ∉ M.fvVars := fun hm ↦ hxnot (by simp [hm])
    have hxM' : x ∉ M'.fvVars := fun hm ↦ hxnot (by simp [hm])
    have habs : Relation.ReflTransGen FullBetaStep (.abs σ M) (.abs σ M') :=
      FullBetaStep.steps_abs_of_var σ hxM hxM' (ihM x hxL)
    have hMlc : (TTerm.abs σ M).LC :=
      (TTerm.lcAt_open_iff (TTerm.lc_fvar (.inr x))).mp (hM x hxL).lc_l
    have hM'lc : (TTerm.abs σ M').LC :=
      (TTerm.lcAt_open_iff (TTerm.lc_fvar (.inr x))).mp (hM x hxL).lc_r
    exact (FullBetaStep.steps_app habs ihN hMlc hN.lc_l).tail
      (FullBetaStep.beta σ M' N' hM'lc hN.lc_r)

/-- Simultaneous substitution preserves `ParBetaStep`. -/
theorem ParBetaStep.psubst [Infinite V]
    {σ₁ σ₂ : V → TTerm S F V} (hσ : ∀ x, ParBetaStep (σ₁ x) (σ₂ x))
    {M M' : TTerm S F V} (h : ParBetaStep M M') :
    ParBetaStep (M.psubst σ₁) (M'.psubst σ₂) := by
  classical
  have hσ₁ : ∀ x, (σ₁ x).LC := fun x ↦ (hσ x).lc_l
  have hσ₂ : ∀ x, (σ₂ x).LC := fun x ↦ (hσ x).lc_r
  induction h generalizing σ₁ σ₂ with
  | fvar head =>
    cases head with
    | inl f => exact ParBetaStep.fvar (.inl f)
    | inr x => exact hσ x
  | app _ _ ihM ihN => exact ParBetaStep.app (ihM hσ hσ₁ hσ₂) (ihN hσ hσ₁ hσ₂)
  | @abs τ M M' L _ ih =>
    refine ParBetaStep.abs τ (L ∪ M.fvVars ∪ M'.fvVars) fun x hx ↦ ?_
    have hxL : x ∉ L := fun hm ↦ hx (by simp [hm])
    have hxM : x ∉ M.fvVars := fun hm ↦ hx (by simp [hm])
    have hxM' : x ∉ M'.fvVars := fun hm ↦ hx (by simp [hm])
    let σ₁' : V → TTerm S F V := fun y ↦ if y = x then .fvar (.inr x) else σ₁ y
    let σ₂' : V → TTerm S F V := fun y ↦ if y = x then .fvar (.inr x) else σ₂ y
    have hσ' : ∀ y, ParBetaStep (σ₁' y) (σ₂' y) := fun y ↦ by
      by_cases hyx : y = x
      · simp [σ₁', σ₂', hyx, ParBetaStep.fvar]
      · simp [σ₁', σ₂', hyx, hσ y]
    have hstep := ih x hxL hσ' (fun y ↦ (hσ' y).lc_l) (fun y ↦ (hσ' y).lc_r)
    rw [TTerm.psubst_open_var σ₁' (fun y ↦ (hσ' y).lc_l) x (by simp [σ₁']) M,
        TTerm.psubst_open_var σ₂' (fun y ↦ (hσ' y).lc_r) x (by simp [σ₂']) M'] at hstep
    have hcM : M.psubst σ₁' = M.psubst σ₁ :=
      TTerm.psubst_congr fun y hy ↦ by simp [σ₁', show y ≠ x from fun heq ↦ hxM (heq ▸ hy)]
    have hcM' : M'.psubst σ₂' = M'.psubst σ₂ :=
      TTerm.psubst_congr fun y hy ↦ by simp [σ₂', show y ≠ x from fun heq ↦ hxM' (heq ▸ hy)]
    rwa [hcM, hcM'] at hstep
  | @beta τ M M' N N' L _ _ ihM ihN =>
    rw [TTerm.psubst_open σ₂ hσ₂ M' N']
    refine ParBetaStep.beta τ (L ∪ M.fvVars ∪ M'.fvVars) (fun x hx ↦ ?_) (ihN hσ hσ₁ hσ₂)
    have hxL : x ∉ L := fun hm ↦ hx (by simp [hm])
    have hxM : x ∉ M.fvVars := fun hm ↦ hx (by simp [hm])
    have hxM' : x ∉ M'.fvVars := fun hm ↦ hx (by simp [hm])
    let σ₁' : V → TTerm S F V := fun y ↦ if y = x then .fvar (.inr x) else σ₁ y
    let σ₂' : V → TTerm S F V := fun y ↦ if y = x then .fvar (.inr x) else σ₂ y
    have hσ' : ∀ y, ParBetaStep (σ₁' y) (σ₂' y) := fun y ↦ by
      by_cases hyx : y = x
      · simp [σ₁', σ₂', hyx, ParBetaStep.fvar]
      · simp [σ₁', σ₂', hyx, hσ y]
    have hstep := ihM x hxL hσ' (fun y ↦ (hσ' y).lc_l) (fun y ↦ (hσ' y).lc_r)
    rw [TTerm.psubst_open_var σ₁' (fun y ↦ (hσ' y).lc_l) x (by simp [σ₁']) M,
        TTerm.psubst_open_var σ₂' (fun y ↦ (hσ' y).lc_r) x (by simp [σ₂']) M'] at hstep
    have hcM : M.psubst σ₁' = M.psubst σ₁ :=
      TTerm.psubst_congr fun y hy ↦ by simp [σ₁', show y ≠ x from fun heq ↦ hxM (heq ▸ hy)]
    have hcM' : M'.psubst σ₂' = M'.psubst σ₂ :=
      TTerm.psubst_congr fun y hy ↦ by simp [σ₂', show y ≠ x from fun heq ↦ hxM' (heq ▸ hy)]
    rwa [hcM, hcM'] at hstep

theorem ParBetaStep.open_compat [Infinite V] {M M' N N' : TTerm S F V} {L : Finset V}
    (hM : ∀ x ∉ L, ParBetaStep (M.open' (.fvar (.inr x))) (M'.open' (.fvar (.inr x))))
    (hN : ParBetaStep N N') : ParBetaStep (M.open' N) (M'.open' N') := by
  classical
  obtain ⟨x, hxnot⟩ := Infinite.exists_notMem_finset (L ∪ M.fvVars ∪ M'.fvVars)
  have hxL : x ∉ L := fun hm ↦ hxnot (by simp [hm])
  have hxM : x ∉ M.fvVars := fun hm ↦ hxnot (by simp [hm])
  have hxM' : x ∉ M'.fvVars := fun hm ↦ hxnot (by simp [hm])
  rw [TTerm.open_eq_substVar_open x hxM, TTerm.open_eq_substVar_open x hxM']
  refine (hM x hxL).psubst fun y ↦ ?_
  by_cases hyx : y = x
  · subst hyx; simpa using hN
  · simp [hyx, ParBetaStep.fvar]

/-- Lifting `ParBetaStep` back across closing a variable. -/
private theorem parBeta_abs_close [Infinite V] [DecidableEq F] [DecidableEq V] (x : V)
    {A B : TTerm S F V} (h : ParBetaStep A B) :
    ∀ y : V, ParBetaStep ((A.close (.inr x)).open' (.fvar (.inr y)))
      ((B.close (.inr x)).open' (.fvar (.inr y))) := by
  intro y
  rw [TTerm.close_open_eq_psubst x h.lc_l, TTerm.close_open_eq_psubst x h.lc_r]
  exact h.psubst fun z ↦ by split <;> exact ParBetaStep.fvar _

/-- Diamond property for parallel $\beta$-reduction. -/
theorem parBetaStep_diamond [Infinite V] : Relation.Diamond (@ParBetaStep S F V) := by
  classical
  intro M M₁ M₂ h₁ h₂
  induction h₁ generalizing M₂ with
  | fvar h =>
    cases h₂
    exact ⟨.fvar h, ParBetaStep.fvar h, ParBetaStep.fvar h⟩
  | @abs σ M M₁' L₁ _ ih =>
    cases h₂ with
    | @abs _ _ M₂' L₂ h₂' =>
      obtain ⟨x, hxnot⟩ := Infinite.exists_notMem_finset (L₁ ∪ L₂ ∪ M₁'.fvVars ∪ M₂'.fvVars)
      have hx₁ : x ∉ L₁ := fun hm ↦ hxnot (by simp [hm])
      have hx₂ : x ∉ L₂ := fun hm ↦ hxnot (by simp [hm])
      have hxM₁ : x ∉ M₁'.fvVars := fun hm ↦ hxnot (by simp [hm])
      have hxM₂ : x ∉ M₂'.fvVars := fun hm ↦ hxnot (by simp [hm])
      obtain ⟨P, hP₁, hP₂⟩ := ih x hx₁ (h₂' x hx₂)
      refine ⟨.abs σ (P.close (.inr x)), ?_, ?_⟩
      · refine ParBetaStep.abs σ ∅ fun y _ ↦ ?_
        have := parBeta_abs_close x hP₁ y
        rwa [TTerm.open_close_of_notMem (.inr x) M₁' (by rwa [← TTerm.mem_fvVars_iff])] at this
      · refine ParBetaStep.abs σ ∅ fun y _ ↦ ?_
        have := parBeta_abs_close x hP₂ y
        rwa [TTerm.open_close_of_notMem (.inr x) M₂' (by rwa [← TTerm.mem_fvVars_iff])] at this
  | @beta σ M M₁' N N₁' L₁ _ _ ihM ihN =>
    cases h₂ with
    | @beta _ _ M₂' _ N₂' L₂ hM₂ hN₂ =>
      obtain ⟨x, hxnot⟩ := Infinite.exists_notMem_finset (L₁ ∪ L₂ ∪ M₁'.fvVars ∪ M₂'.fvVars)
      have hx₁ : x ∉ L₁ := fun hm ↦ hxnot (by simp [hm])
      have hx₂ : x ∉ L₂ := fun hm ↦ hxnot (by simp [hm])
      have hxM₁ : x ∉ M₁'.fvVars := fun hm ↦ hxnot (by simp [hm])
      have hxM₂ : x ∉ M₂'.fvVars := fun hm ↦ hxnot (by simp [hm])
      obtain ⟨P, hP₁, hP₂⟩ := ihM x hx₁ (hM₂ x hx₂)
      obtain ⟨Q, hQ₁, hQ₂⟩ := ihN hN₂
      refine ⟨(P.close (.inr x)).open' Q, ?_, ?_⟩
      · refine ParBetaStep.open_compat (L := ∅) (fun y _ ↦ ?_) hQ₁
        have := parBeta_abs_close x hP₁ y
        rwa [TTerm.open_close_of_notMem (.inr x) M₁' (by rwa [← TTerm.mem_fvVars_iff])] at this
      · refine ParBetaStep.open_compat (L := ∅) (fun y _ ↦ ?_) hQ₂
        have := parBeta_abs_close x hP₂ y
        rwa [TTerm.open_close_of_notMem (.inr x) M₂' (by rwa [← TTerm.mem_fvVars_iff])] at this
    | app hA₂ hN₂ =>
      cases hA₂ with
      | @abs _ _ M₂' L₂ hM₂ =>
        obtain ⟨x, hxnot⟩ := Infinite.exists_notMem_finset (L₁ ∪ L₂ ∪ M₁'.fvVars ∪ M₂'.fvVars)
        have hx₁ : x ∉ L₁ := fun hm ↦ hxnot (by simp [hm])
        have hx₂ : x ∉ L₂ := fun hm ↦ hxnot (by simp [hm])
        have hxM₁ : x ∉ M₁'.fvVars := fun hm ↦ hxnot (by simp [hm])
        have hxM₂ : x ∉ M₂'.fvVars := fun hm ↦ hxnot (by simp [hm])
        obtain ⟨P, hP₁, hP₂⟩ := ihM x hx₁ (hM₂ x hx₂)
        obtain ⟨Q, hQ₁, hQ₂⟩ := ihN hN₂
        refine ⟨(P.close (.inr x)).open' Q, ?_, ?_⟩
        · refine ParBetaStep.open_compat (L := ∅) (fun y _ ↦ ?_) hQ₁
          have := parBeta_abs_close x hP₁ y
          rwa [TTerm.open_close_of_notMem (.inr x) M₁' (by rwa [← TTerm.mem_fvVars_iff])] at this
        · refine ParBetaStep.beta σ ∅ (fun y _ ↦ ?_) hQ₂
          have := parBeta_abs_close x hP₂ y
          rwa [TTerm.open_close_of_notMem (.inr x) M₂' (by rwa [← TTerm.mem_fvVars_iff])] at this
  | @app A A₁ B B₁ hA₁ hB₁ ihA ihB =>
    cases h₂ with
    | app hA₂ hB₂ =>
      obtain ⟨P, hP₁, hP₂⟩ := ihA hA₂
      obtain ⟨Q, hQ₁, hQ₂⟩ := ihB hB₂
      exact ⟨.app P Q, ParBetaStep.app hP₁ hQ₁, ParBetaStep.app hP₂ hQ₂⟩
    | @beta σ M₀ M₂' _ B₂ L₂ hM₂ hB₂ =>
      cases hA₁ with
      | @abs _ _ A₁' _ _ =>
        have hA₂' : ParBetaStep (.abs σ M₀) (.abs σ M₂') := ParBetaStep.abs σ L₂ hM₂
        obtain ⟨Pabs, hP₁, hP₂⟩ := ihA hA₂'
        cases hP₁ with
        | @abs _ _ P₀ LP₁ hPA₁ =>
          cases hP₂ with
          | abs _ LP₂ hPA₂ =>
            obtain ⟨Q, hQ₁, hQ₂⟩ := ihB hB₂
            refine ⟨P₀.open' Q, ParBetaStep.beta σ LP₁ hPA₁ hQ₁,
              ParBetaStep.open_compat hPA₂ hQ₂⟩

/-- Multi-step parallel $\beta$-reduction equals multi-step full $\beta$-reduction. -/
theorem reflTransGen_parBeta_eq_fullBeta [Infinite V] :
    Relation.ReflTransGen (@ParBetaStep S F V) = Relation.ReflTransGen (@FullBetaStep S F V) := by
  ext M N
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ step ih => exact ih.trans step.to_fullBetaSteps
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ step ih => exact ih.tail step.to_parBetaStep

/-- Church–Rosser / confluence theorem for full $\beta$-reduction on `TTerm`. -/
theorem confluent_fullBetaStep [Infinite V] : Relation.Confluent (@FullBetaStep S F V) := by
  have hconf : Relation.Confluent (@ParBetaStep S F V) := parBetaStep_diamond.to_confluent
  intro a b c hab hac
  rw [← reflTransGen_parBeta_eq_fullBeta] at hab hac ⊢
  exact hconf hab hac

end Confluence

/-! ### β-Normal Forms `IsBetaNF` and Unique β-Normal Form `betaNF` -/

section BetaNF

variable {S : Type u} {F : Type v} {V : Type w}

/-- Predicate $\mathrm{NF}(\beta)$: a term has no outgoing `FullBetaStep`. -/
@[expose] def IsBetaNF (t : TTerm S F V) : Prop :=
  Relation.Normal (@FullBetaStep S F V) t

theorem isBetaNF_iff (t : TTerm S F V) : IsBetaNF t ↔ ∀ t', ¬ FullBetaStep t t' :=
  Relation.normal_iff FullBetaStep t

theorem IsBetaNF.eq_of_steps {t t' : TTerm S F V} (hnf : IsBetaNF t)
    (h : Relation.ReflTransGen FullBetaStep t t') : t' = t :=
  (Relation.Normal.reflTransGen_eq hnf h).symm

theorem IsBetaNF.fvar (h : F ⊕ V) : IsBetaNF (TTerm.fvar h : TTerm S F V) := by
  rw [isBetaNF_iff]
  intro t' hstep
  cases hstep

theorem IsBetaNF.abs_iff [Infinite V] [DecidableEq V] {σ : Ty S} {M : TTerm S F V} :
    IsBetaNF (.abs σ M) ↔ ∀ x : V, x ∉ M.fvVars → IsBetaNF (M.open' (.fvar (.inr x))) := by
  classical
  constructor
  · intro hnf x hx
    rw [isBetaNF_iff] at hnf ⊢
    intro N' hstep
    have habs : FullBetaStep (.abs σ M) (.abs σ (N'.close (.inr x))) := by
      have := hstep.abs_close σ x
      rwa [TTerm.open_close_of_notMem (.inr x) M (by rwa [← TTerm.mem_fvVars_iff])] at this
    exact hnf _ habs
  · intro h
    rw [isBetaNF_iff]
    intro t' hstep
    cases hstep with
    | abs _ L hbody =>
      obtain ⟨x, hxnot⟩ := Infinite.exists_notMem_finset (L ∪ M.fvVars)
      have hxL : x ∉ L := fun hm ↦ hxnot (Finset.mem_union_left _ hm)
      have hxM : x ∉ M.fvVars := fun hm ↦ hxnot (Finset.mem_union_right _ hm)
      exact (isBetaNF_iff _).mp (h x hxM) _ (hbody x hxL)

theorem IsBetaNF.of_open_var [Infinite V] {σ : Ty S} {M : TTerm S F V} {x : V}
    (hnf : IsBetaNF (M.open' (.fvar (.inr x)))) :
    IsBetaNF (.abs σ M) := by
  classical
  rw [IsBetaNF.abs_iff]
  intro y hy
  rw [isBetaNF_iff] at hnf ⊢
  intro N' hstep
  have hsub := hstep.psubst_l (σ := fun z ↦ if z = y then .fvar (.inr x) else .fvar (.inr z))
    (fun z ↦ by split <;> exact TTerm.lc_fvar _)
  change FullBetaStep ((M.open' (.fvar (.inr y))).substVar y (.fvar (.inr x))) _ at hsub
  rw [← TTerm.open_eq_substVar_open y hy] at hsub
  exact hnf _ hsub

theorem IsBetaNF.fvar_multiApp_iff {h : F ⊕ V} {args : List (TTerm S F V)}
    (hlc : ((TTerm.fvar h).multiApp args).LC) :
    IsBetaNF ((TTerm.fvar h).multiApp args) ↔ ∀ a ∈ args, IsBetaNF a := by
  induction args using List.reverseRecOn with
  | nil => simp [IsBetaNF.fvar]
  | append_singleton as a ih =>
    rw [TTerm.multiApp_tail] at hlc ⊢
    rw [TTerm.lc_app_iff] at hlc
    constructor
    · intro hnf b hb
      rw [isBetaNF_iff] at hnf
      rcases List.mem_append.mp hb with hbas | hba
      · refine (ih hlc.1).mp ?_ b hbas
        rw [isBetaNF_iff]
        intro t' hstep
        exact hnf _ (FullBetaStep.appL hstep hlc.2)
      · rw [List.mem_singleton] at hba
        subst hba
        rw [isBetaNF_iff]
        intro t' hstep
        exact hnf _ (FullBetaStep.appR hlc.1 hstep)
    · intro hall
      rw [isBetaNF_iff]
      intro t' hstep
      generalize heq : ((TTerm.fvar h).multiApp as).app a = t0 at hstep
      cases hstep with
      | beta σ M N _ _ =>
        have hL : (TTerm.fvar h).multiApp as = .abs σ M := (TTerm.app.inj heq).1
        have hhead := congrArg TTerm.spineHead hL
        rw [TTerm.spineHead_multiApp] at hhead
        cases hhead
      | appL hstep _ =>
        cases (TTerm.app.inj heq).1
        exact (isBetaNF_iff _).mp
          ((ih hlc.1).mpr fun b hb ↦ hall b (List.mem_append_left _ hb)) _ hstep
      | appR _ hstep =>
        cases (TTerm.app.inj heq).2
        exact (isBetaNF_iff _).mp
          (hall a (List.mem_append_right _ (List.mem_singleton_self a))) _ hstep
      | abs _ _ _ => cases heq

theorem IsBetaNF.not_abs_multiApp {σ : Ty S} {M : TTerm S F V} {args : List (TTerm S F V)}
    (hne : args ≠ []) (hlc : ((TTerm.abs σ M).multiApp args).LC) :
    ¬ IsBetaNF ((TTerm.abs σ M).multiApp args) := by
  cases args with
  | nil => exact (hne rfl).elim
  | cons a as =>
    rw [TTerm.multiApp_cons] at hlc ⊢
    rw [TTerm.lc_multiApp_iff, TTerm.lc_app_iff] at hlc
    rw [isBetaNF_iff]
    push Not
    refine ⟨(M.open' a).multiApp as, ?_⟩
    clear hne
    have hbase : FullBetaStep (.app (.abs σ M) a) (M.open' a) :=
      FullBetaStep.beta σ M a hlc.1.1 hlc.1.2
    have has_lc := hlc.2
    generalize hP : TTerm.app (.abs σ M) a = P at hbase
    generalize hQ : M.open' a = Q at hbase
    clear hP hQ hlc
    induction as generalizing P Q with
    | nil => exact hbase
    | cons b bs ih =>
      exact ih (fun c hc ↦ has_lc c (List.mem_cons_of_mem _ hc)) (P.app b) (Q.app b)
        (FullBetaStep.appL hbase (has_lc b List.mem_cons_self))

theorem IsBetaNF.subterm [DecidableEq V] {sig : Signature S F V} {s u : TTerm S F V}
    (hs : IsBetaNF s) (hs_lc : s.LC) (hsub : Subterm sig s u) : IsBetaNF u := by
  have : Infinite V := sig.infinite_var
  induction hsub with
  | refl => exact hs
  | abs _ hxM _ ih =>
    exact ih ((IsBetaNF.abs_iff.mp hs) _ hxM)
      ((TTerm.lcAt_open_iff (TTerm.lc_fvar _)).mpr hs_lc)
  | @arg h args a _ hh ha _ ih =>
    rw [TTerm.lc_multiApp_iff] at hs_lc
    cases h with
    | bvar i => exact (TTerm.not_lc_bvar i hs_lc.1).elim
    | app _ _ => exact hh.elim
    | fvar hd =>
      exact ih ((IsBetaNF.fvar_multiApp_iff
        ((TTerm.lc_multiApp_iff _ _).mpr hs_lc)).mp hs a ha) (hs_lc.2 a ha)
    | abs σ M =>
      have hne : args ≠ [] := List.ne_nil_of_mem ha
      exact (IsBetaNF.not_abs_multiApp hne ((TTerm.lc_multiApp_iff _ _).mpr hs_lc) hs).elim

/-- Every well-typed term has a unique $\beta$-normal form. -/
theorem HasType.existsUnique_betaNF {sig : Signature S F V} {t : TTerm S F V} {τ : Ty S}
    (ht : HasType sig t τ) :
    ∃! n : TTerm S F V, Relation.ReflTransGen FullBetaStep t n ∧ IsBetaNF n := by
  have : Infinite V := sig.infinite_var
  obtain ⟨n, htn, hnf⟩ := ht.strong_norm.normalizable
  refine ⟨n, ⟨htn, hnf⟩, fun m ⟨htm, hmnf⟩ ↦ ?_⟩
  obtain ⟨p, hnp, hmp⟩ := confluent_fullBetaStep htn htm
  exact (IsBetaNF.eq_of_steps hmnf hmp).symm.trans (IsBetaNF.eq_of_steps hnf hnp)

/-- The unique $\beta$-normal form $s{\downarrow_\beta}$ of a well-typed term `s` (returning `s`
outside well-typed terms). -/
noncomputable def betaNF (sig : Signature S F V) (t : TTerm S F V) : TTerm S F V :=
  by
    classical
    exact if h : ∃ τ, HasType sig t τ then (h.choose_spec.existsUnique_betaNF).choose else t

theorem betaNF_spec {sig : Signature S F V} {t : TTerm S F V} {τ : Ty S}
    (ht : HasType sig t τ) :
    Relation.ReflTransGen FullBetaStep t (betaNF sig t) ∧ IsBetaNF (betaNF sig t) := by
  classical
  have hex : ∃ τ', HasType sig t τ' := ⟨τ, ht⟩
  simp only [betaNF, hex, ↓reduceDIte]
  exact hex.choose_spec.existsUnique_betaNF.choose_spec.1

theorem betaNF_steps {sig : Signature S F V} {t : TTerm S F V} {τ : Ty S}
    (ht : HasType sig t τ) : Relation.ReflTransGen FullBetaStep t (betaNF sig t) :=
  (betaNF_spec ht).1

theorem isBetaNF_betaNF {sig : Signature S F V} {t : TTerm S F V} {τ : Ty S}
    (ht : HasType sig t τ) : IsBetaNF (betaNF sig t) :=
  (betaNF_spec ht).2

theorem betaNF_eq_of_steps_normal {sig : Signature S F V} {t n : TTerm S F V} {τ : Ty S}
    (ht : HasType sig t τ) (hsteps : Relation.ReflTransGen FullBetaStep t n) (hnf : IsBetaNF n) :
    betaNF sig t = n := by
  have : Infinite V := sig.infinite_var
  obtain ⟨h1, hnf1⟩ := betaNF_spec ht
  obtain ⟨p, hp1, hp2⟩ := confluent_fullBetaStep h1 hsteps
  rw [← hnf1.eq_of_steps hp1, hnf.eq_of_steps hp2]

theorem betaNF_eq_self {sig : Signature S F V} {t : TTerm S F V} {τ : Ty S}
    (ht : HasType sig t τ) (hnf : IsBetaNF t) : betaNF sig t = t :=
  betaNF_eq_of_steps_normal ht .refl hnf

theorem betaNF_eq_of_steps {sig : Signature S F V} {t t' : TTerm S F V} {τ : Ty S}
    (ht : HasType sig t τ) (hsteps : Relation.ReflTransGen FullBetaStep t t') :
    betaNF sig t = betaNF sig t' := by
  have ht' : HasType sig t' τ := ht.fullBeta_steps_preserves hsteps
  exact betaNF_eq_of_steps_normal ht (hsteps.trans (betaNF_steps ht')) (isBetaNF_betaNF ht')

theorem hasType_betaNF {sig : Signature S F V} {t : TTerm S F V} {τ : Ty S}
    (ht : HasType sig t τ) : HasType sig (betaNF sig t) τ :=
  ht.fullBeta_steps_preserves (betaNF_steps ht)

theorem fvVars_betaNF_subset [DecidableEq V] {sig : Signature S F V} {t : TTerm S F V} {τ : Ty S}
    (ht : HasType sig t τ) : (betaNF sig t).fvVars ⊆ t.fvVars := by
  have : Infinite V := sig.infinite_var
  exact FullBetaStep.steps_fvVars_subset (betaNF_steps ht)

/-- Structural equation for `betaNF` on head applications $h\,s_1 \cdots s_n$. -/
theorem betaNF_fvar_multiApp {sig : Signature S F V} {h : F ⊕ V} {args : List (TTerm S F V)}
    {τ : Ty S} (ht : HasType sig ((TTerm.fvar h).multiApp args) τ) :
    betaNF sig ((TTerm.fvar h).multiApp args) =
      (TTerm.fvar h).multiApp (args.map (betaNF sig)) := by
  have : Infinite V := sig.infinite_var
  obtain ⟨σs, _, hfa⟩ := HasType.multiApp_iff.mp ht
  have harg_ty : ∀ a ∈ args, ∃ σ, HasType sig a σ := by
    intro a ha
    obtain ⟨hlen, hget⟩ := List.forall₂_iff_get.mp hfa
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    exact ⟨σs[i]'(hlen ▸ hi), hget i hi (hlen ▸ hi)⟩
  have hsteps : List.Forall₂ (Relation.ReflTransGen FullBetaStep) args (args.map (betaNF sig)) := by
    rw [List.forall₂_map_right_iff]
    refine List.forall₂_iff_get.mpr ⟨rfl, fun i hi _ ↦ ?_⟩
    obtain ⟨σ, hσ⟩ := harg_ty args[i] (List.getElem_mem hi)
    exact betaNF_steps hσ
  have hargslc : ∀ a ∈ args, a.LC := fun a ha ↦ (harg_ty a ha).choose_spec.lc
  have hred : Relation.ReflTransGen FullBetaStep ((TTerm.fvar h).multiApp args)
      ((TTerm.fvar h).multiApp (args.map (betaNF sig))) :=
    FullBetaStep.steps_multiApp .refl (TTerm.lc_fvar h) hsteps hargslc
  have hlc' : ((TTerm.fvar h).multiApp (args.map (betaNF sig))).LC :=
    (ht.fullBeta_steps_preserves hred).lc
  have hnf' : IsBetaNF ((TTerm.fvar h).multiApp (args.map (betaNF sig))) := by
    rw [IsBetaNF.fvar_multiApp_iff hlc']
    intro b hb
    rcases List.mem_map.mp hb with ⟨a, ha, rfl⟩
    obtain ⟨σ, hσ⟩ := harg_ty a ha
    exact isBetaNF_betaNF hσ
  exact betaNF_eq_of_steps_normal ht hred hnf'

/-- Structural equation for `betaNF` under a lambda abstraction. -/
theorem betaNF_abs [DecidableEq F] [DecidableEq V] {sig : Signature S F V} {σ τ : Ty S}
    {M : TTerm S F V} {x : V} (ht : HasType sig (.abs σ M) (σ ⤳ τ))
    (hxτ : sig.tyV x = σ) (hxM : x ∉ M.fvVars) :
    betaNF sig (.abs σ M) =
      .abs σ ((betaNF sig (M.open' (.fvar (.inr x)))).close (.inr x)) := by
  have : Infinite V := sig.infinite_var
  obtain ⟨τ', heq, hbody⟩ := ht.abs_inv
  cases (Ty.arrow.inj heq).2
  have hb := hbody x hxτ hxM
  have hred : Relation.ReflTransGen FullBetaStep (.abs σ M)
      (.abs σ ((betaNF sig (M.open' (.fvar (.inr x)))).close (.inr x))) := by
    have h1 := FullBetaStep.steps_abs_close σ x (betaNF_steps hb)
    rwa [TTerm.open_close_of_notMem (.inr x) M (by rwa [← TTerm.mem_fvVars_iff])] at h1
  have hnf : IsBetaNF (.abs σ ((betaNF sig (M.open' (.fvar (.inr x)))).close (.inr x))) := by
    refine IsBetaNF.of_open_var (x := x) ?_
    rw [TTerm.close_open_var x (hasType_betaNF hb).lc]
    exact isBetaNF_betaNF hb
  exact betaNF_eq_of_steps_normal ht hred hnf

end BetaNF

/-! ### Commutation of Full β- and η-Reduction on Well-Typed Terms -/

section BetaEtaCommutation

variable {S : Type u} {F : Type v} {V : Type w}

/-- `FullEtaStep` preserves $\beta$-normal forms (`IsBetaNF`). -/
theorem FullEtaStep.preserves_isBetaNF [Infinite V] {M M' : TTerm S F V}
    (hnf : IsBetaNF M) (hη : FullEtaStep M M') : IsBetaNF M' := by
  classical
  induction hη with
  | eta σ A hA =>
    rw [IsBetaNF.abs_iff] at hnf
    obtain ⟨x, hxA⟩ := Infinite.exists_notMem_finset A.fvVars
    have hnf' := hnf x (by simpa using hxA)
    rw [TTerm.open_app_bvar_zero hA] at hnf'
    rw [isBetaNF_iff] at hnf' ⊢
    intro A' hstep
    exact hnf' _ (FullBetaStep.appL hstep (TTerm.lc_fvar _))
  | @appL M₀ M₀' N₀ hM hN ih =>
    rw [isBetaNF_iff] at hnf ⊢
    intro t' hstep
    have hM_nf : IsBetaNF M₀ := by
      rw [isBetaNF_iff]; intro u hu; exact hnf _ (FullBetaStep.appL hu hN)
    have hN_nf : IsBetaNF N₀ := by
      rw [isBetaNF_iff]; intro u hu; exact hnf _ (FullBetaStep.appR hM.lc_l hu)
    cases hstep with
    | beta σ A B _ _ =>
      have hM_abs : ∃ τ' M₁, M₀ = TTerm.abs τ' M₁ := by
        cases hM with
        | eta τ' _ => exact ⟨τ', _, rfl⟩
        | abs _ _ => exact ⟨σ, _, rfl⟩
      rcases hM_abs with ⟨τ', M₁, heq⟩
      rw [heq] at hnf
      exact hnf _ (FullBetaStep.beta τ' M₁ N₀ (heq ▸ hM.lc_l) hN)
    | appL hM' _ => exact (isBetaNF_iff _).mp (ih hM_nf) _ hM'
    | appR _ hN' => exact (isBetaNF_iff _).mp hN_nf _ hN'
  | @appR M₀ N₀ N₀' hM hN ih =>
    rw [isBetaNF_iff] at hnf ⊢
    intro t' hstep
    have hM_nf : IsBetaNF M₀ := by
      rw [isBetaNF_iff]; intro u hu; exact hnf _ (FullBetaStep.appL hu hN.lc_l)
    have hN_nf : IsBetaNF N₀ := by
      rw [isBetaNF_iff]; intro u hu; exact hnf _ (FullBetaStep.appR hM hu)
    cases hstep with
    | beta σ A _ _ _ => exact hnf _ (FullBetaStep.beta σ A N₀ hM hN.lc_l)
    | appL hM' _ => exact (isBetaNF_iff _).mp hM_nf _ hM'
    | appR _ hN' => exact (isBetaNF_iff _).mp (ih hN_nf) _ hN'
  | @abs σ A A' L _ ih =>
    rw [IsBetaNF.abs_iff] at hnf ⊢
    intro x hxA'
    obtain ⟨y, hynot⟩ := Infinite.exists_notMem_finset (L ∪ A.fvVars ∪ A'.fvVars)
    have hyL : y ∉ L := fun hm ↦ hynot (by simp [hm])
    have hyA : y ∉ A.fvVars := fun hm ↦ hynot (by simp [hm])
    have hnf_y : IsBetaNF (A'.open' (.fvar (.inr y))) := ih y hyL (hnf y hyA)
    exact (IsBetaNF.abs_iff.mp (IsBetaNF.of_open_var (σ := σ) hnf_y)) x hxA'

/-- Multi-step `FullEtaStep` preserves `IsBetaNF`. -/
theorem FullEtaStep.steps_preserves_isBetaNF [Infinite V] {M M' : TTerm S F V}
    (hnf : IsBetaNF M) (hη : Relation.ReflTransGen FullEtaStep M M') : IsBetaNF M' := by
  induction hη with
  | refl => exact hnf
  | tail _ step ih => exact step.preserves_isBetaNF ih

/-- Local commutation of `FullBetaStep` and `FullEtaStep` on well-typed terms. -/
theorem fullBeta_fullEta_local_comm {sig : Signature S F V} {M M₁ M₂ : TTerm S F V} {τ : Ty S}
    (ht : HasType sig M τ) (hβ : FullBetaStep M M₁) (hη : FullEtaStep M M₂) :
    ∃ P, Relation.ReflTransGen FullEtaStep M₁ P ∧ Relation.ReflGen FullBetaStep M₂ P := by
  classical
  have : Infinite V := sig.infinite_var
  induction hβ generalizing M₂ τ with
  | beta σ A B hA hB =>
    cases hη with
    | @appL _ A₀ _ hηA _ =>
      have hA₀lc : A₀.LC := hηA.lc_r
      cases hηA with
      | eta =>
        refine ⟨.app A₀ B, ?_, .refl⟩
        rw [TTerm.open_app_bvar_zero hA₀lc]
      | @abs _ _ A' L hbody =>
        obtain ⟨x, hxnot⟩ := Infinite.exists_notMem_finset (L ∪ A.fvVars ∪ A'.fvVars)
        have hxL : x ∉ L := fun hm ↦ hxnot (by simp [hm])
        have hxA : x ∉ A.fvVars := fun hm ↦ hxnot (by simp [hm])
        have hxA' : x ∉ A'.fvVars := fun hm ↦ hxnot (by simp [hm])
        have hstep := (hbody x hxL).psubst_l
          (σ := fun y ↦ if y = x then B else .fvar (.inr y))
          (fun y ↦ by split <;> [exact hB; exact TTerm.lc_fvar _])
        change FullEtaStep ((A.open' (.fvar (.inr x))).substVar x B)
          ((A'.open' (.fvar (.inr x))).substVar x B) at hstep
        rw [← TTerm.open_eq_substVar_open x hxA, ← TTerm.open_eq_substVar_open x hxA'] at hstep
        have hA'lc : (TTerm.abs σ A').LC :=
          (TTerm.lcAt_open_iff (TTerm.lc_fvar (.inr x))).mp (hbody x hxL).lc_r
        exact ⟨A'.open' B, .single hstep, .single (FullBetaStep.beta σ A' B hA'lc hB)⟩
    | @appR _ _ B' _ hηB =>
      obtain ⟨x, hxA⟩ := Infinite.exists_notMem_finset A.fvVars
      have hsteps : Relation.ReflTransGen FullEtaStep (A.open' B) (A.open' B') := by
        rw [TTerm.open_eq_substVar_open x (u := B) hxA,
            TTerm.open_eq_substVar_open x (u := B') hxA]
        refine FullEtaStep.steps_psubst_r
          (σ₁ := fun y ↦ if y = x then B else .fvar (.inr y))
          (σ₂ := fun y ↦ if y = x then B' else .fvar (.inr y))
          (fun y ↦ by split <;> [exact hB; exact TTerm.lc_fvar _])
          (fun y ↦ by split <;> [exact hηB.lc_r; exact TTerm.lc_fvar _])
          ((TTerm.lcAt_open_iff (TTerm.lc_fvar (.inr x))).mpr hA) fun y _ ↦ ?_
        by_cases hyx : y = x
        · subst hyx; simpa using Relation.ReflTransGen.single hηB
        · simp only [hyx, ↓reduceIte]; exact .refl
      exact ⟨A.open' B', hsteps, .single (FullBetaStep.beta σ A B' hA hηB.lc_r)⟩
  | appL hβM hN ih =>
    cases ht with
    | app hM hNty =>
      cases hη with
      | appL hηM _ =>
        obtain ⟨P, hPη, hPβ⟩ := ih hM hηM
        refine ⟨.app P _, FullEtaStep.steps_appL hPη hN, ?_⟩
        cases hPβ with
        | refl => exact .refl
        | single hstep => exact .single (FullBetaStep.appL hstep hN)
      | appR _ hηN =>
        exact ⟨.app _ _, .single (FullEtaStep.appR hβM.lc_r hηN),
          .single (FullBetaStep.appL hβM hηN.lc_r)⟩
  | appR hM hβN ih =>
    cases ht with
    | app hMty hN =>
      cases hη with
      | appL hηM _ =>
        exact ⟨.app _ _, .single (FullEtaStep.appL hηM hβN.lc_r),
          .single (FullBetaStep.appR hηM.lc_r hβN)⟩
      | appR _ hηN =>
        obtain ⟨P, hPη, hPβ⟩ := ih hN hηN
        refine ⟨.app _ P, FullEtaStep.steps_appR hM hPη, ?_⟩
        cases hPβ with
        | refl => exact .refl
        | single hstep => exact .single (FullBetaStep.appR hM hstep)
  | @abs σ A A' Lβ hβbody ih =>
    obtain ⟨τ', rfl, hbody_ty⟩ := ht.abs_inv
    cases hη with
    | @eta _ _ hB =>
      obtain ⟨x, hxτ, hxnot⟩ := sig.exists_fresh_var σ (Lβ ∪ M₂.fvVars ∪ A'.fvVars)
      have hxL : x ∉ Lβ := fun hm ↦ hxnot (by simp [hm])
      have hxB : x ∉ M₂.fvVars := fun hm ↦ hxnot (by simp [hm])
      have hxA' : x ∉ A'.fvVars := fun hm ↦ hxnot (by simp [hm])
      have hstep := hβbody x hxL
      have hopen : (M₂.app (.bvar 0)).open' (.fvar (.inr x)) = M₂.app (.fvar (.inr x)) :=
        TTerm.open_app_bvar_zero hB _
      rw [hopen] at hstep
      generalize hEq : M₂.app (.fvar (.inr x)) = lhs at hstep
      generalize hEqR : A'.open' (.fvar (.inr x)) = rhs at hstep
      cases hstep with
      | beta σ' B₀ N₀ _ _ =>
        obtain ⟨hM₂eq, hN₀eq⟩ := TTerm.app.inj hEq
        subst hN₀eq
        have hbty := hbody_ty x hxτ (by simpa using hxB)
        rw [hopen, hM₂eq] at hbty
        cases hbty with
        | app hB₀ hx' =>
          cases hx'
          obtain ⟨_, heq, _⟩ := hB₀.abs_inv
          have hσeq : σ' = σ := by
            have := (Ty.arrow.inj heq).1
            simpa [hxτ] using this.symm
          subst hσeq
          have hA'eq : A' = B₀ := by
            refine TTerm.open_injective_var x hxA' ?_ hEqR
            simpa [hM₂eq] using hxB
          subst hA'eq
          rw [hM₂eq]
          exact ⟨.abs σ' A', .refl, .refl⟩
      | @appL _ B' _ hβB _ =>
        obtain ⟨hM₂eq, hN₀eq⟩ := TTerm.app.inj hEq
        subst hM₂eq hN₀eq
        have hxB' : x ∉ B'.fvVars := fun hm ↦ hxB (hβB.fvVars_subset hm)
        have hA'eq : A' = .app B' (.bvar 0) := by
          refine TTerm.open_injective_var x hxA' (by simpa using hxB') ?_
          rw [TTerm.open_app_bvar_zero hβB.lc_r]
          exact hEqR
        subst hA'eq
        exact ⟨B', .single (FullEtaStep.eta σ B' hβB.lc_r), .single hβB⟩
      | appR _ hstepx =>
        obtain ⟨_, hN₀eq⟩ := TTerm.app.inj hEq
        rw [← hN₀eq] at hstepx
        cases hstepx
      | abs _ _ _ => cases hEq
    | @abs _ _ A₂ Lη hηbody =>
      obtain ⟨x, hxτ, hxnot⟩ :=
        sig.exists_fresh_var σ (Lβ ∪ Lη ∪ A.fvVars ∪ A'.fvVars ∪ A₂.fvVars)
      have hxLβ : x ∉ Lβ := fun hm ↦ hxnot (by simp [hm])
      have hxLη : x ∉ Lη := fun hm ↦ hxnot (by simp [hm])
      have hxA : x ∉ A.fvVars := fun hm ↦ hxnot (by simp [hm])
      have hxA' : x ∉ A'.fvVars := fun hm ↦ hxnot (by simp [hm])
      have hxA₂ : x ∉ A₂.fvVars := fun hm ↦ hxnot (by simp [hm])
      obtain ⟨P, hPη, hPβ⟩ := ih x hxLβ (hbody_ty x hxτ hxA) (hηbody x hxLη)
      refine ⟨.abs σ (P.close (.inr x)), ?_, ?_⟩
      · have h1 := FullEtaStep.steps_abs_close σ x hPη
        rwa [TTerm.open_close_of_notMem (.inr x) A' (by rwa [← TTerm.mem_fvVars_iff])] at h1
      · cases hPβ with
        | refl =>
          rw [TTerm.open_close_of_notMem (.inr x) A₂ (by rwa [← TTerm.mem_fvVars_iff])]
        | single hstep =>
          have h1 := hstep.abs_close σ x
          rw [TTerm.open_close_of_notMem (.inr x) A₂ (by rwa [← TTerm.mem_fvVars_iff])] at h1
          exact .single h1

/-- Strip lemma (1): a single `FullBetaStep` commutes with multi-step `FullEtaStep` on
well-typed terms, preserving at most one `FullBetaStep`. -/
theorem fullBetaStep_fullEtaSteps {sig : Signature S F V} {M M₁ M₂ : TTerm S F V} {τ : Ty S}
    (ht : HasType sig M τ) (hβ : FullBetaStep M M₁)
    (hη : Relation.ReflTransGen FullEtaStep M M₂) :
    ∃ P, Relation.ReflTransGen FullEtaStep M₁ P ∧ Relation.ReflGen FullBetaStep M₂ P := by
  induction hη with
  | refl => exact ⟨M₁, .refl, .single hβ⟩
  | @tail U W hMU hUW ih =>
    obtain ⟨R, hM₁R, hUR⟩ := ih
    cases hUR with
    | refl => exact ⟨W, hM₁R.tail hUW, .refl⟩
    | single hβU =>
      have hUty : HasType sig U τ := ht.fullEta_steps_preserves hMU
      obtain ⟨P, hRP, hWP⟩ := fullBeta_fullEta_local_comm hUty hβU hUW
      exact ⟨P, hM₁R.trans hRP, hWP⟩

/-- Full commutation of multi-step `FullBetaStep` and multi-step `FullEtaStep` on well-typed
terms. -/
theorem fullBetaSteps_fullEtaSteps {sig : Signature S F V} {M M₁ M₂ : TTerm S F V} {τ : Ty S}
    (ht : HasType sig M τ) (hβ : Relation.ReflTransGen FullBetaStep M M₁)
    (hη : Relation.ReflTransGen FullEtaStep M M₂) :
    ∃ P, Relation.ReflTransGen FullEtaStep M₁ P ∧ Relation.ReflTransGen FullBetaStep M₂ P := by
  induction hβ generalizing M₂ with
  | refl => exact ⟨M₂, hη, .refl⟩
  | @tail B C hMB hBC ih =>
    obtain ⟨Q, hBQ, hM₂Q⟩ := ih hη
    have hBty : HasType sig B τ := ht.fullBeta_steps_preserves hMB
    obtain ⟨P, hCP, hQP⟩ := fullBetaStep_fullEtaSteps hBty hBC hBQ
    refine ⟨P, hCP, ?_⟩
    cases hQP with
    | refl => exact hM₂Q
    | single hstep => exact hM₂Q.tail hstep

/-- Multi-step $\eta$-reduction commutes into `betaNF`: if $M \to_\eta^* N$ on well-typed terms,
then $M{\downarrow_\beta} \to_\eta^* N{\downarrow_\beta}$. -/
theorem fullEtaSteps_betaNF_steps {sig : Signature S F V} {M N : TTerm S F V} {τ : Ty S}
    (ht : HasType sig M τ) (hη : Relation.ReflTransGen FullEtaStep M N) :
    Relation.ReflTransGen FullEtaStep (betaNF sig M) (betaNF sig N) := by
  have : Infinite V := sig.infinite_var
  obtain ⟨P, hPη, hPβ⟩ := fullBetaSteps_fullEtaSteps ht (betaNF_steps ht) hη
  have hPnf : IsBetaNF P := FullEtaStep.steps_preserves_isBetaNF (isBetaNF_betaNF ht) hPη
  have hNty : HasType sig N τ := ht.fullEta_steps_preserves hη
  have hPeq : betaNF sig N = P := betaNF_eq_of_steps_normal hNty hPβ hPnf
  rwa [hPeq]

end BetaEtaCommutation

end Papers.arxiv_2606_25448
