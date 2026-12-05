module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jun Suzuki, Charles Grellois, Katsuhiko Sano, "Phase Semantic Cut-elimination for Intuitionistic
Linear Logic with Fixed Points", arXiv:2607.20187 (v1), https://arxiv.org/abs/2607.20187,
EPTCS 449, 2026, pp. 221-238, DOI: 10.4204/EPTCS.449.14. Original paper copyright (c) 2026
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2607_20187.PhaseSemantics

/-!
# Syntactic `μ`-Phase Model, Cut-Free Completeness, and Cut-Elimination for `μIMALL`

This module formalizes Section 5 of Suzuki, Grellois, and Sano (2026):
- The syntactic intuitionistic `μ`-phase space and model `(M, D_M, 𝒟, V)` over finite multisets
  of (possibly open) `μIMALL` formulas, with reducibility candidates
  `𝒟 = {X ∈ D_M | ∃ F ∈ ℒ_μ, [F] ∈ X ∧ X ⊆ Pr_cf(F)}` (Definition 5.1,
  `\label{dfn:syntacticMuPhaseModel}`, and Lemma 5.2, `\label{lem:welldefinedSyntacticmu}`).
- The fundamental simultaneous-induction lemma for the syntactic `μ`-phase model (Lemma 5.3,
  `\label{lem:syntacticMuPhase}`): for any formula `H`, any tuple of formulas `B⃗`, distinct
  variables `x⃗`, and closed sets `X⃗` satisfying `[Bᵢ] ∈ Xᵢ ⊆ Pr_cf(Bᵢ)`,
  `[H(B⃗/x⃗)] ∈ ⟦H⟧^{V[x⃗ ↦ X⃗]} ⊆ Pr_cf(H(B⃗/x⃗))`.
- Admissibility of the syntactic intuitionistic `μ`-phase model (Lemma 5.5,
  `\label{lem:admissibilityOfSyntacticModel}`): `[F] ∈ ⟦F⟧^V ⊆ Pr_cf(F)` for all `F ∈ ℒ_μ`,
  so the syntactic `μ`-phase model is admissible.
- Cut-free completeness for `μIMALL` (Lemma 5.6, `\label{lem:CutFreeCompletenessForMuIMALL}`):
  every formula true in all admissible intuitionistic `μ`-phase models is provable in `μIMALL⁻`.
- The main theorem, semantic cut-elimination for `μIMALL` (Theorem 5.7): every sequent `Γ ⊢ C`
  provable in `μIMALL` is provable in cut-free `μIMALL⁻`.

## Main declarations

- `Papers.arxiv_2607_20187.MuCtxMonoid`, `Papers.arxiv_2607_20187.muPrCf`,
  `Papers.arxiv_2607_20187.muSyntacticSpace`, `Papers.arxiv_2607_20187.muSyntacticCandidates`,
  `Papers.arxiv_2607_20187.muSyntacticMuSpace`, `Papers.arxiv_2607_20187.muSyntacticModel`:
  Definition 5.1 and Lemma 5.2.
- `Papers.arxiv_2607_20187.muSyntactic_fundamental_psubst`,
  `Papers.arxiv_2607_20187.muSyntactic_fundamental`: Lemma 5.3 (`\label{lem:syntacticMuPhase}`).
- `Papers.arxiv_2607_20187.muSyntactic_singleton_mem_and_subset`,
  `Papers.arxiv_2607_20187.isAdmissible_muSyntacticModel`: Lemma 5.5
  (`\label{lem:admissibilityOfSyntacticModel}`).
- `Papers.arxiv_2607_20187.muIMALL_cutFree_completeness`: Lemma 5.6
  (`\label{lem:CutFreeCompletenessForMuIMALL}`).
- `Papers.arxiv_2607_20187.muIMALL_cut_elimination`: Theorem 5.7 (Cut-elimination for `μIMALL`).

## Source correspondence

Corresponds to `example.tex` (`arXiv:2607.20187v1`), Section 5:

- Definition 5.1 (`\label{dfn:syntacticMuPhaseModel}`) & Lemma 5.2
  (`\label{lem:welldefinedSyntacticmu}`): `Papers.arxiv_2607_20187.muPrCf`,
  `Papers.arxiv_2607_20187.muSyntacticSpace`, `Papers.arxiv_2607_20187.muSyntacticCandidates`,
  `Papers.arxiv_2607_20187.muSyntacticMuSpace`, `Papers.arxiv_2607_20187.muSyntacticModel`.
- Lemma 5.3 (`\label{lem:syntacticMuPhase}`):
  `Papers.arxiv_2607_20187.muSyntactic_fundamental_psubst`,
  `Papers.arxiv_2607_20187.muSyntactic_fundamental`.
- Lemma 5.5 (`\label{lem:admissibilityOfSyntacticModel}`):
  `Papers.arxiv_2607_20187.muSyntactic_singleton_mem_and_subset`,
  `Papers.arxiv_2607_20187.isAdmissible_muSyntacticModel`.
- Lemma 5.6 (`\label{lem:CutFreeCompletenessForMuIMALL}`):
  `Papers.arxiv_2607_20187.muIMALL_cutFree_completeness`.
- Theorem 5.7 (Cut-elimination for `μIMALL`): `Papers.arxiv_2607_20187.muIMALL_cut_elimination`.
-/

@[expose] public section

open scoped Pointwise
open LinearLogic

namespace Papers.arxiv_2607_20187

/-! ### Syntactic intuitionistic `μ`-phase model (Subsection 5.1) -/

/-- The commutative monoid of finite multisets of `μIMALL` formulas under multiset union (viewed
multiplicatively via `Multiplicative`). -/
abbrev MuCtxMonoid (V A : Type*) := Multiplicative (Multiset (MuIMALLFormula V A))

/-- `Pr_cf(C) = {Γ | Γ ⊢ C is provable in μIMALL⁻}`, viewed as a subset of `MuCtxMonoid V A`. -/
def muPrCf {V A : Type*} [DecidableEq V] (C : MuIMALLFormula V A) : Set (MuCtxMonoid V A) :=
  {Γ | MuIMALLProves false (Multiplicative.toAdd Γ) C}

/-- Membership characterization for `muPrCf`. -/
@[simp, grind =]
theorem mem_muPrCf {V A : Type*} [DecidableEq V] {C : MuIMALLFormula V A} {Γ : MuCtxMonoid V A} :
    Γ ∈ muPrCf C ↔ MuIMALLProves false (Multiplicative.toAdd Γ) C := Iff.rfl

/-- Singleton linear implication on `muPrCf` is represented by `listTensor` implication. -/
theorem mu_setLolli_singleton_prCf {V A : Type*} [DecidableEq V] (Γ : MuCtxMonoid V A)
    (C : MuIMALLFormula V A) :
    ∃ S : Set (MuIMALLFormula V A), setLolli {Γ} (muPrCf C) = ⋂ F ∈ S, muPrCf F := by
  obtain ⟨l, hl⟩ := Quotient.exists_rep (Multiplicative.toAdd Γ)
  have hΓ : Multiplicative.toAdd Γ = Multiset.ofList l := hl.symm
  refine ⟨{(MuIMALLFormula.listTensor l).lolli C}, ?_⟩
  ext Δ
  simp only [mem_setLolli, Set.mem_singleton_iff, forall_eq, mem_muPrCf, Set.mem_iInter,
    toAdd_mul, hΓ]
  constructor
  · intro h
    rcases MuIMALLProves.listTensorL l h with ⟨d⟩
    exact ⟨.lolliR d⟩
  · intro h
    exact MuIMALLProves.inv_listTensorL l (MuIMALLProves.inv_lolliR h)

/-- The syntactic intuitionistic phase space `(M, D_M)` for `μIMALL` (Definition 5.1). -/
def muSyntacticSpace (V A : Type*) [DecidableEq V] :
    IntuitionisticPhaseSpace (MuCtxMonoid V A) :=
  IntuitionisticPhaseSpace.ofGenerator muPrCf mu_setLolli_singleton_prCf

/-- Membership in `D_M` of `muSyntacticSpace V A`. -/
theorem mem_closedSets_muSyntacticSpace {V A : Type*} [DecidableEq V]
    {X : Set (MuCtxMonoid V A)} :
    X ∈ (muSyntacticSpace V A).closedSets ↔
      ∃ F : Set (MuIMALLFormula V A), X = ⋂ C ∈ F, muPrCf C := Iff.rfl

/-- Every `muPrCf C` belongs to `D_M` of `muSyntacticSpace V A`. -/
theorem muPrCf_mem_closedSets {V A : Type*} [DecidableEq V] (C : MuIMALLFormula V A) :
    muPrCf C ∈ (muSyntacticSpace V A).closedSets :=
  IntuitionisticPhaseSpace.mem_closedSets_ofGenerator_base muPrCf mu_setLolli_singleton_prCf C

/-- The collection `𝒟` of reducibility candidates in the syntactic intuitionistic `μ`-phase model
(Definition 5.1): closed sets `X ∈ D_M` satisfying `[F] ∈ X ⊆ Pr_cf(F)` for some `F ∈ ℒ_μ`. -/
def muSyntacticCandidates (V A : Type*) [DecidableEq V] : Set (Set (MuCtxMonoid V A)) :=
  {X ∈ (muSyntacticSpace V A).closedSets |
    ∃ F : MuIMALLFormula V A,
      Multiplicative.ofAdd ({F} : Multiset (MuIMALLFormula V A)) ∈ X ∧ X ⊆ muPrCf F}

/-- Membership characterization for `muSyntacticCandidates`. -/
@[simp, grind =]
theorem mem_muSyntacticCandidates {V A : Type*} [DecidableEq V] {X : Set (MuCtxMonoid V A)} :
    X ∈ muSyntacticCandidates V A ↔
      X ∈ (muSyntacticSpace V A).closedSets ∧
        ∃ F : MuIMALLFormula V A,
          Multiplicative.ofAdd ({F} : Multiset (MuIMALLFormula V A)) ∈ X ∧ X ⊆ muPrCf F :=
  Iff.rfl

/-- Every `muPrCf F` is a reducibility candidate in `𝒟`. -/
theorem muPrCf_mem_candidates {V A : Type*} [DecidableEq V] (F : MuIMALLFormula V A) :
    muPrCf F ∈ muSyntacticCandidates V A :=
  ⟨muPrCf_mem_closedSets F, F, ⟨.id F⟩, Set.Subset.rfl⟩

/-- The syntactic intuitionistic `μ`-phase space `(M, D_M, 𝒟)` (Definition 5.1). -/
def muSyntacticMuSpace (V A : Type*) [DecidableEq V] : MuPhaseSpace (MuCtxMonoid V A) where
  space := muSyntacticSpace V A
  candidates := muSyntacticCandidates V A
  candidates_subset _ h := h.1

@[simp, grind =]
theorem muSyntacticMuSpace_space (V A : Type*) [DecidableEq V] :
    (muSyntacticMuSpace V A).space = muSyntacticSpace V A := rfl

/-- The syntactic `𝒟`-valuation sending each variable `x` to `Pr_cf(x)` and each atom `a` to
`Pr_cf(a)`. -/
def muSyntacticVal (V A : Type*) [DecidableEq V] : V ⊕ A → Set (MuCtxMonoid V A)
  | .inl x => muPrCf (.var x)
  | .inr a => muPrCf (.atom a)

/-- Definition 5.1 & Lemma 5.2 (`lem:welldefinedSyntacticmu`): the syntactic intuitionistic
`μ`-phase model `(M, D_M, 𝒟, V)` is well-defined. -/
def muSyntacticModel (V A : Type*) [DecidableEq V] : MuPhaseModel V A (MuCtxMonoid V A) where
  toMuPhaseSpace := muSyntacticMuSpace V A
  val := muSyntacticVal V A
  val_mem p := by
    cases p with
    | inl x => exact muPrCf_mem_candidates (.var x)
    | inr a => exact muPrCf_mem_candidates (.atom a)

/-! ### Cut-free completeness and semantic cut-elimination (Subsection 5.2) -/

section Completeness

variable {V A : Type*} [DecidableEq V] [Infinite V]

private theorem muSyntactic_fundamental_mu_case {sz : ℕ}
    (ih : ∀ (H : MuIMALLFormula V A), H.size ≤ sz →
      ∀ (S : Finset V) (σ : V → MuIMALLFormula V A) (val : V ⊕ A → Set (MuCtxMonoid V A)),
        (∀ x ∉ S, σ x = .var x ∧ val (.inl x) = muPrCf (.var x)) →
        (∀ a : A, val (.inr a) = muPrCf (.atom a)) →
        (∀ x ∈ S, val (.inl x) ∈ (muSyntacticSpace V A).closedSets ∧
          Multiplicative.ofAdd ({σ x} : Multiset (MuIMALLFormula V A)) ∈ val (.inl x) ∧
          val (.inl x) ⊆ muPrCf (σ x)) →
        Multiplicative.ofAdd ({H.psubst σ} : Multiset (MuIMALLFormula V A)) ∈
          (muSyntacticMuSpace V A).interp val H ∧
        (muSyntacticMuSpace V A).interp val H ⊆ muPrCf (H.psubst σ))
    (B : MuRawFormula V A) (hwfH : (MuRawFormula.mu B).IsWF)
    (hsz : (⟨.mu B, hwfH⟩ : MuIMALLFormula V A).size ≤ sz + 1)
    (S : Finset V) (σ : V → MuIMALLFormula V A) (val : V ⊕ A → Set (MuCtxMonoid V A))
    (hsupp : ∀ x ∉ S, σ x = .var x ∧ val (.inl x) = muPrCf (.var x))
    (hatom : ∀ a : A, val (.inr a) = muPrCf (.atom a))
    (hcand : ∀ x ∈ S, val (.inl x) ∈ (muSyntacticSpace V A).closedSets ∧
      Multiplicative.ofAdd ({σ x} : Multiset (MuIMALLFormula V A)) ∈ val (.inl x) ∧
      val (.inl x) ⊆ muPrCf (σ x)) :
    Multiplicative.ofAdd ({(⟨.mu B, hwfH⟩ : MuIMALLFormula V A).psubst σ} :
        Multiset (MuIMALLFormula V A)) ∈
      (muSyntacticMuSpace V A).interp val ⟨.mu B, hwfH⟩ ∧
    (muSyntacticMuSpace V A).interp val ⟨.mu B, hwfH⟩ ⊆
      muPrCf ((⟨.mu B, hwfH⟩ : MuIMALLFormula V A).psubst σ) := by
  let avoid : Finset V := B.freeVars ∪ S ∪ S.biUnion (fun w ↦ (σ w).freeVars)
  obtain ⟨y, hy_avoid⟩ := Infinite.exists_notMem_finset avoid
  have hyB : y ∉ B.freeVars := fun h ↦ hy_avoid (by simp [avoid, h])
  have hyS : y ∉ S := fun h ↦ hy_avoid (by simp [avoid, h])
  have hyσ : ∀ w, w ≠ y → y ∉ (σ w).freeVars := by
    intro w hwy hmem
    by_cases hwS : w ∈ S
    · exact hy_avoid (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w, hwS, hmem⟩))
    · rw [(hsupp w hwS).1] at hmem
      simp [hwy.symm] at hmem
  obtain ⟨F, hposF, _, hmuEq, hszF, _⟩ := MuIMALLFormula.exists_mu_rep_fresh B hwfH y hyB
  rw [hmuEq, MuIMALLFormula.psubst_mu hposF (hsupp y hyS).1 hyσ]
  let hposFσ := MuIMALLFormula.isPosVar_psubst_of_fixed (hsupp y hyS).1 hyσ hposF
  have hszF' : F.size ≤ sz := by
    rw [hszF]; simp only [MuIMALLFormula.size_mk, MuRawFormula.size_mu] at hsz; omega
  have hval_cl : ∀ p, val p ∈ (muSyntacticSpace V A).closedSets := by
    intro p
    cases p with
    | inl w =>
      by_cases hwS : w ∈ S
      · exact (hcand w hwS).1
      · rw [(hsupp w hwS).2]; exact muPrCf_mem_closedSets _
    | inr a => rw [hatom a]; exact muPrCf_mem_closedSets _
  have hsubst_ext : ∀ (E : MuIMALLFormula V A),
      (F.psubst σ).subst y E = F.psubst (fun w ↦ if w = y then E else σ w) := by
    intro E
    rw [MuIMALLFormula.subst_def, MuIMALLFormula.psubst_psubst]
    refine MuIMALLFormula.psubst_congr fun w _ ↦ ?_
    by_cases hwy : w = y
    · subst hwy; simp [(hsupp w hyS).1]
    · simpa [hwy, MuIMALLFormula.subst_def] using
        MuIMALLFormula.subst_of_notMem_freeVars (hyσ w hwy) E
  have hIH_ext : ∀ (E : MuIMALLFormula V A) (Y : Set (MuCtxMonoid V A)),
      Y ∈ (muSyntacticSpace V A).closedSets →
      Multiplicative.ofAdd ({E} : Multiset (MuIMALLFormula V A)) ∈ Y →
      Y ⊆ muPrCf E →
      Multiplicative.ofAdd ({(F.psubst σ).subst y E} : Multiset (MuIMALLFormula V A)) ∈
        (muSyntacticMuSpace V A).interp (MuPhaseSpace.updateVal val y Y) F ∧
      (muSyntacticMuSpace V A).interp (MuPhaseSpace.updateVal val y Y) F ⊆
        muPrCf ((F.psubst σ).subst y E) := by
    intro E Y hYcl hEY hYE
    rw [hsubst_ext E]
    refine ih F hszF' (insert y S) (fun w ↦ if w = y then E else σ w)
      (MuPhaseSpace.updateVal val y Y) ?_ (fun a ↦ hatom a) ?_
    · intro w hw
      have hwy : w ≠ y := fun h ↦ by subst h; exact hw (Finset.mem_insert_self _ _)
      have hwS : w ∉ S := fun h ↦ hw (Finset.mem_insert_of_mem h)
      simp [hwy, MuPhaseSpace.updateVal_inl_ne, (hsupp w hwS).1, (hsupp w hwS).2]
    · intro w hw
      by_cases hwy : w = y
      · subst hwy; simpa using ⟨hYcl, hEY, hYE⟩
      · have hwS : w ∈ S := (Finset.mem_insert.mp hw).resolve_left hwy
        simpa [hwy, MuPhaseSpace.updateVal_inl_ne] using hcand w hwS
  constructor
  · rw [MuPhaseSpace.interp_mu]
    refine Set.mem_sInter.mpr ?_
    rintro Y ⟨hYcand, hFY⟩
    have hclF : (muSyntacticMuSpace V A).interp (MuPhaseSpace.updateVal val y Y) F ∈
        (muSyntacticSpace V A).closedSets :=
      (muSyntacticMuSpace V A).interp_mem_closedSets (fun p ↦ by
        cases p with
        | inl w =>
          by_cases hwy : w = y
          · subst hwy; simpa using hYcand.1
          · simpa [MuPhaseSpace.updateVal_inl_ne _ hwy] using hval_cl (.inl w)
        | inr a => exact hval_cl (.inr a)) F
    rcases mem_closedSets_muSyntacticSpace.mp hclF with ⟨ℱ, hℱ⟩
    rcases hYcand with ⟨hYcl, E, hEY, hYE⟩
    obtain ⟨hFmem, _⟩ := hIH_ext E Y hYcl hEY hYE
    have hFE_E : MuIMALLProves false {(F.psubst σ).subst y E} E := hYE (hFY hFmem)
    refine hFY ?_
    rw [hℱ] at hFmem ⊢
    simp only [Set.mem_iInter] at hFmem ⊢
    intro C hC
    have hFE_C : MuIMALLProves false {(F.psubst σ).subst y E} C := hFmem C hC
    have hfunc : MuIMALLProves false
        {(F.psubst σ).subst y ((F.psubst σ).subst y E)} ((F.psubst σ).subst y E) :=
      MuIMALLProves.functoriality hFE_E hposFσ
    rcases hfunc with ⟨d₁⟩
    rcases hFE_C with ⟨d₂⟩
    have d₂' : MuIMALLDeriv false (((F.psubst σ).subst y E) ::ₘ 0) C := by simpa using d₂
    exact ⟨.muL hposFσ d₁ d₂'⟩
  · rw [MuPhaseSpace.interp_mu]
    let M0 : MuIMALLFormula V A := .mu y (F.psubst σ) hposFσ
    let Y : Set (MuCtxMonoid V A) :=
      (muSyntacticMuSpace V A).interp (MuPhaseSpace.updateVal val y (muPrCf M0)) F
    have hYcl : Y ∈ (muSyntacticSpace V A).closedSets :=
      (muSyntacticMuSpace V A).interp_mem_closedSets (fun p ↦ by
        cases p with
        | inl w =>
          by_cases hwy : w = y
          · subst hwy; simpa using muPrCf_mem_closedSets M0
          · simpa [MuPhaseSpace.updateVal_inl_ne _ hwy] using hval_cl (.inl w)
        | inr a => exact hval_cl (.inr a)) F
    obtain ⟨hY1, hY2⟩ := hIH_ext M0 (muPrCf M0) (muPrCf_mem_closedSets M0) ⟨.id M0⟩ Set.Subset.rfl
    have hYcand : Y ∈ (muSyntacticMuSpace V A).candidates :=
      ⟨hYcl, (F.psubst σ).subst y M0, hY1, hY2⟩
    have hYsub : Y ⊆ muPrCf M0 := by
      intro Γ hΓ
      rcases hY2 hΓ with ⟨d⟩
      exact ⟨.muR hposFσ d⟩
    have hFY : (muSyntacticMuSpace V A).interp (MuPhaseSpace.updateVal val y Y) F ⊆ Y :=
      (muSyntacticMuSpace V A).interp_mono_pos val hposF hYsub
    have hle : ⋂₀ {X ∈ (muSyntacticMuSpace V A).candidates |
        (muSyntacticMuSpace V A).interp (MuPhaseSpace.updateVal val y X) F ⊆ X} ⊆ Y :=
      Set.sInter_subset_of_mem ⟨hYcand, hFY⟩
    exact hle.trans hYsub

private theorem muSyntactic_fundamental_nu_case {sz : ℕ}
    (ih : ∀ (H : MuIMALLFormula V A), H.size ≤ sz →
      ∀ (S : Finset V) (σ : V → MuIMALLFormula V A) (val : V ⊕ A → Set (MuCtxMonoid V A)),
        (∀ x ∉ S, σ x = .var x ∧ val (.inl x) = muPrCf (.var x)) →
        (∀ a : A, val (.inr a) = muPrCf (.atom a)) →
        (∀ x ∈ S, val (.inl x) ∈ (muSyntacticSpace V A).closedSets ∧
          Multiplicative.ofAdd ({σ x} : Multiset (MuIMALLFormula V A)) ∈ val (.inl x) ∧
          val (.inl x) ⊆ muPrCf (σ x)) →
        Multiplicative.ofAdd ({H.psubst σ} : Multiset (MuIMALLFormula V A)) ∈
          (muSyntacticMuSpace V A).interp val H ∧
        (muSyntacticMuSpace V A).interp val H ⊆ muPrCf (H.psubst σ))
    (B : MuRawFormula V A) (hwfH : (MuRawFormula.nu B).IsWF)
    (hsz : (⟨.nu B, hwfH⟩ : MuIMALLFormula V A).size ≤ sz + 1)
    (S : Finset V) (σ : V → MuIMALLFormula V A) (val : V ⊕ A → Set (MuCtxMonoid V A))
    (hsupp : ∀ x ∉ S, σ x = .var x ∧ val (.inl x) = muPrCf (.var x))
    (hatom : ∀ a : A, val (.inr a) = muPrCf (.atom a))
    (hcand : ∀ x ∈ S, val (.inl x) ∈ (muSyntacticSpace V A).closedSets ∧
      Multiplicative.ofAdd ({σ x} : Multiset (MuIMALLFormula V A)) ∈ val (.inl x) ∧
      val (.inl x) ⊆ muPrCf (σ x)) :
    Multiplicative.ofAdd ({(⟨.nu B, hwfH⟩ : MuIMALLFormula V A).psubst σ} :
        Multiset (MuIMALLFormula V A)) ∈
      (muSyntacticMuSpace V A).interp val ⟨.nu B, hwfH⟩ ∧
    (muSyntacticMuSpace V A).interp val ⟨.nu B, hwfH⟩ ⊆
      muPrCf ((⟨.nu B, hwfH⟩ : MuIMALLFormula V A).psubst σ) := by
  let avoid : Finset V := B.freeVars ∪ S ∪ S.biUnion (fun w ↦ (σ w).freeVars)
  obtain ⟨y, hy_avoid⟩ := Infinite.exists_notMem_finset avoid
  have hyB : y ∉ B.freeVars := fun h ↦ hy_avoid (by simp [avoid, h])
  have hyS : y ∉ S := fun h ↦ hy_avoid (by simp [avoid, h])
  have hyσ : ∀ w, w ≠ y → y ∉ (σ w).freeVars := by
    intro w hwy hmem
    by_cases hwS : w ∈ S
    · exact hy_avoid (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w, hwS, hmem⟩))
    · rw [(hsupp w hwS).1] at hmem
      simp [hwy.symm] at hmem
  obtain ⟨F, hposF, _, hnuEq, hszF, _⟩ := MuIMALLFormula.exists_nu_rep_fresh B hwfH y hyB
  rw [hnuEq, MuIMALLFormula.psubst_nu hposF (hsupp y hyS).1 hyσ]
  let hposFσ := MuIMALLFormula.isPosVar_psubst_of_fixed (hsupp y hyS).1 hyσ hposF
  have hszF' : F.size ≤ sz := by
    rw [hszF]; simp only [MuIMALLFormula.size_mk, MuRawFormula.size_nu] at hsz; omega
  have hval_cl : ∀ p, val p ∈ (muSyntacticSpace V A).closedSets := by
    intro p
    cases p with
    | inl w =>
      by_cases hwS : w ∈ S
      · exact (hcand w hwS).1
      · rw [(hsupp w hwS).2]; exact muPrCf_mem_closedSets _
    | inr a => rw [hatom a]; exact muPrCf_mem_closedSets _
  have hsubst_ext : ∀ (E : MuIMALLFormula V A),
      (F.psubst σ).subst y E = F.psubst (fun w ↦ if w = y then E else σ w) := by
    intro E
    rw [MuIMALLFormula.subst_def, MuIMALLFormula.psubst_psubst]
    refine MuIMALLFormula.psubst_congr fun w _ ↦ ?_
    by_cases hwy : w = y
    · subst hwy; simp [(hsupp w hyS).1]
    · simpa [hwy, MuIMALLFormula.subst_def] using
        MuIMALLFormula.subst_of_notMem_freeVars (hyσ w hwy) E
  have hIH_ext : ∀ (E : MuIMALLFormula V A) (Y : Set (MuCtxMonoid V A)),
      Y ∈ (muSyntacticSpace V A).closedSets →
      Multiplicative.ofAdd ({E} : Multiset (MuIMALLFormula V A)) ∈ Y →
      Y ⊆ muPrCf E →
      Multiplicative.ofAdd ({(F.psubst σ).subst y E} : Multiset (MuIMALLFormula V A)) ∈
        (muSyntacticMuSpace V A).interp (MuPhaseSpace.updateVal val y Y) F ∧
      (muSyntacticMuSpace V A).interp (MuPhaseSpace.updateVal val y Y) F ⊆
        muPrCf ((F.psubst σ).subst y E) := by
    intro E Y hYcl hEY hYE
    rw [hsubst_ext E]
    refine ih F hszF' (insert y S) (fun w ↦ if w = y then E else σ w)
      (MuPhaseSpace.updateVal val y Y) ?_ (fun a ↦ hatom a) ?_
    · intro w hw
      have hwy : w ≠ y := fun h ↦ by subst h; exact hw (Finset.mem_insert_self _ _)
      have hwS : w ∉ S := fun h ↦ hw (Finset.mem_insert_of_mem h)
      simp [hwy, MuPhaseSpace.updateVal_inl_ne, (hsupp w hwS).1, (hsupp w hwS).2]
    · intro w hw
      by_cases hwy : w = y
      · subst hwy; simpa using ⟨hYcl, hEY, hYE⟩
      · have hwS : w ∈ S := (Finset.mem_insert.mp hw).resolve_left hwy
        simpa [hwy, MuPhaseSpace.updateVal_inl_ne] using hcand w hwS
  let N0 : MuIMALLFormula V A := .nu y (F.psubst σ) hposFσ
  constructor
  · rw [MuPhaseSpace.interp_nu]
    refine (muSyntacticSpace V A).subset_closure _ ?_
    let Y : Set (MuCtxMonoid V A) :=
      ⋂ C ∈ {C : MuIMALLFormula V A |
        Multiplicative.ofAdd ({N0} : Multiset (MuIMALLFormula V A)) ∈ muPrCf C}, muPrCf C
    have hYcl : Y ∈ (muSyntacticSpace V A).closedSets := ⟨_, rfl⟩
    have hN0Y : Multiplicative.ofAdd ({N0} : Multiset (MuIMALLFormula V A)) ∈ Y := by
      simp only [Y, Set.mem_iInter]
      exact fun _ hC ↦ hC
    have hYN0 : Y ⊆ muPrCf N0 := by
      intro Γ hΓ
      simp only [Y, Set.mem_iInter] at hΓ
      exact hΓ N0 ⟨.id N0⟩
    have hYcand : Y ∈ (muSyntacticMuSpace V A).candidates := ⟨hYcl, N0, hN0Y, hYN0⟩
    have hYsubF : Y ⊆ (muSyntacticMuSpace V A).interp (MuPhaseSpace.updateVal val y Y) F := by
      have hclF : (muSyntacticMuSpace V A).interp (MuPhaseSpace.updateVal val y Y) F ∈
          (muSyntacticSpace V A).closedSets :=
        (muSyntacticMuSpace V A).interp_mem_closedSets (fun p ↦ by
          cases p with
          | inl w =>
            by_cases hwy : w = y
            · subst hwy; simpa using hYcl
            · simpa [MuPhaseSpace.updateVal_inl_ne _ hwy] using hval_cl (.inl w)
          | inr a => exact hval_cl (.inr a)) F
      rcases mem_closedSets_muSyntacticSpace.mp hclF with ⟨ℱ, hℱ⟩
      obtain ⟨hFmem, _⟩ := hIH_ext N0 Y hYcl hN0Y hYN0
      rw [hℱ] at hFmem ⊢
      simp only [Set.mem_iInter] at hFmem
      intro Γ hΓ
      simp only [Set.mem_iInter]
      intro C hC
      simp only [Y, Set.mem_iInter] at hΓ
      refine hΓ C ?_
      rcases hFmem C hC with ⟨d⟩
      have d' : MuIMALLDeriv false (((F.psubst σ).subst y N0) ::ₘ 0) C := by simpa using d
      exact ⟨.nuL hposFσ d'⟩
    exact Set.mem_sUnion.mpr ⟨Y, ⟨hYcand, hYsubF⟩, hN0Y⟩
  · rw [MuPhaseSpace.interp_nu]
    refine (muSyntacticSpace V A).closure_minimal ?_ (muPrCf_mem_closedSets N0)
    refine Set.sUnion_subset ?_
    rintro Y ⟨⟨hYcl, E, hEY, hYE⟩, hYsubF⟩
    obtain ⟨_, hFsub⟩ := hIH_ext E Y hYcl hEY hYE
    intro Γ hΓ
    have hΓFE : MuIMALLProves false (Multiplicative.toAdd Γ) ((F.psubst σ).subst y E) :=
      hFsub (hYsubF hΓ)
    have hE_FE : MuIMALLProves false {E} ((F.psubst σ).subst y E) :=
      hFsub (hYsubF hEY)
    have hfunc : MuIMALLProves false
        {(F.psubst σ).subst y E} ((F.psubst σ).subst y ((F.psubst σ).subst y E)) :=
      MuIMALLProves.functoriality hE_FE hposFσ
    rcases hΓFE with ⟨d₁⟩
    rcases hfunc with ⟨d₂⟩
    exact ⟨.nuR hposFσ d₁ d₂⟩

private theorem muSyntactic_fundamental_size_aux :
    ∀ (sz : ℕ) (H : MuIMALLFormula V A), H.size ≤ sz →
      ∀ (S : Finset V) (σ : V → MuIMALLFormula V A) (val : V ⊕ A → Set (MuCtxMonoid V A)),
        (∀ x ∉ S, σ x = .var x ∧ val (.inl x) = muPrCf (.var x)) →
        (∀ a : A, val (.inr a) = muPrCf (.atom a)) →
        (∀ x ∈ S, val (.inl x) ∈ (muSyntacticSpace V A).closedSets ∧
          Multiplicative.ofAdd ({σ x} : Multiset (MuIMALLFormula V A)) ∈ val (.inl x) ∧
          val (.inl x) ⊆ muPrCf (σ x)) →
        Multiplicative.ofAdd ({H.psubst σ} : Multiset (MuIMALLFormula V A)) ∈
          (muSyntacticMuSpace V A).interp val H ∧
        (muSyntacticMuSpace V A).interp val H ⊆ muPrCf (H.psubst σ) := by
  intro sz
  induction sz with
  | zero =>
    intro H hsz
    exact absurd hsz (Nat.not_le_of_gt H.size_pos)
  | succ sz ih =>
    intro H hsz S σ val hsupp hatom hcand
    have hval_cl : ∀ p, val p ∈ (muSyntacticSpace V A).closedSets := by
      intro p
      cases p with
      | inl w =>
        by_cases hwS : w ∈ S
        · exact (hcand w hwS).1
        · rw [(hsupp w hwS).2]; exact muPrCf_mem_closedSets _
      | inr a => rw [hatom a]; exact muPrCf_mem_closedSets _
    rcases H with ⟨rawH, hwfH⟩
    cases rawH with
    | fvar x =>
      change Multiplicative.ofAdd ({σ x} : Multiset (MuIMALLFormula V A)) ∈ val (.inl x) ∧
        val (.inl x) ⊆ muPrCf (σ x)
      by_cases hxS : x ∈ S
      · exact ⟨(hcand x hxS).2.1, (hcand x hxS).2.2⟩
      · obtain ⟨hσx, hvx⟩ := hsupp x hxS
        rw [hσx, hvx]
        exact ⟨⟨.id (.var x)⟩, Set.Subset.rfl⟩
    | bvar i => exact absurd hwfH.1 (Nat.not_lt_zero i)
    | atom a =>
      change Multiplicative.ofAdd ({.atom a} : Multiset (MuIMALLFormula V A)) ∈ val (.inr a) ∧
        val (.inr a) ⊆ muPrCf (.atom a)
      rw [hatom a]
      exact ⟨⟨.id (.atom a)⟩, Set.Subset.rfl⟩
    | one =>
      change Multiplicative.ofAdd ({.one} : Multiset (MuIMALLFormula V A)) ∈
          (muSyntacticSpace V A).closure {1} ∧
        (muSyntacticSpace V A).closure {1} ⊆ muPrCf .one
      constructor
      · rw [IntuitionisticPhaseSpace.mem_closure_iff]
        intro Y hY h1
        rcases mem_closedSets_muSyntacticSpace.mp hY with ⟨ℱ, rfl⟩
        simp only [Set.mem_iInter]
        intro C hC
        have h0 : (1 : MuCtxMonoid V A) ∈ ⋂ C ∈ ℱ, muPrCf C := h1 (Set.mem_singleton 1)
        simp only [Set.mem_iInter] at h0
        rcases h0 C hC with ⟨d⟩
        exact ⟨.oneL d⟩
      · refine (muSyntacticSpace V A).closure_minimal ?_ (muPrCf_mem_closedSets .one)
        intro Γ hΓ
        rcases Set.mem_singleton_iff.mp hΓ with rfl
        exact ⟨.oneR⟩
    | top => exact ⟨trivial, fun _ _ ↦ ⟨.topR _⟩⟩
    | zero =>
      change Multiplicative.ofAdd ({.zero} : Multiset (MuIMALLFormula V A)) ∈
          (muSyntacticSpace V A).closure ∅ ∧
        (muSyntacticSpace V A).closure ∅ ⊆ muPrCf .zero
      constructor
      · rw [IntuitionisticPhaseSpace.mem_closure_iff]
        intro Y hY _
        rcases mem_closedSets_muSyntacticSpace.mp hY with ⟨ℱ, rfl⟩
        simp only [Set.mem_iInter]
        exact fun C _ ↦ ⟨.zeroL 0 C⟩
      · exact (muSyntacticSpace V A).closure_minimal (Set.empty_subset _)
          (muPrCf_mem_closedSets .zero)
    | tensor B C =>
      let FB : MuIMALLFormula V A := ⟨B, hwfH.1.1, hwfH.2.1⟩
      let FC : MuIMALLFormula V A := ⟨C, hwfH.1.2, hwfH.2.2⟩
      have hszB : FB.size ≤ sz := by
        rw [MuIMALLFormula.size_mk, MuRawFormula.size_tensor] at hsz
        change B.size ≤ sz; omega
      have hszC : FC.size ≤ sz := by
        rw [MuIMALLFormula.size_mk, MuRawFormula.size_tensor] at hsz
        change C.size ≤ sz; omega
      obtain ⟨hB₁, hB₂⟩ := ih FB hszB S σ val hsupp hatom hcand
      obtain ⟨hC₁, hC₂⟩ := ih FC hszC S σ val hsupp hatom hcand
      change Multiplicative.ofAdd ({(FB.psubst σ).tensor (FC.psubst σ)} :
            Multiset (MuIMALLFormula V A)) ∈
          (muSyntacticSpace V A).closure
            ((muSyntacticMuSpace V A).interp val FB * (muSyntacticMuSpace V A).interp val FC) ∧
        (muSyntacticSpace V A).closure
            ((muSyntacticMuSpace V A).interp val FB * (muSyntacticMuSpace V A).interp val FC) ⊆
          muPrCf ((FB.psubst σ).tensor (FC.psubst σ))
      constructor
      · rw [IntuitionisticPhaseSpace.mem_closure_iff]
        intro Y hY hBC
        rcases mem_closedSets_muSyntacticSpace.mp hY with ⟨ℱ, rfl⟩
        simp only [Set.mem_iInter]
        intro D hD
        have hpair : Multiplicative.ofAdd ({FB.psubst σ} : Multiset (MuIMALLFormula V A)) *
            Multiplicative.ofAdd ({FC.psubst σ} : Multiset (MuIMALLFormula V A)) ∈
            ⋂ D ∈ ℱ, muPrCf D := hBC (Set.mul_mem_mul hB₁ hC₁)
        simp only [Set.mem_iInter] at hpair
        rcases hpair D hD with ⟨d⟩
        have d' : MuIMALLDeriv false (FB.psubst σ ::ₘ FC.psubst σ ::ₘ 0) D := by simpa using d
        exact ⟨.tensorL d'⟩
      · refine (muSyntacticSpace V A).closure_minimal ?_ (muPrCf_mem_closedSets _)
        intro Ω hΩ
        rcases Set.mem_mul.mp hΩ with ⟨Γ, hΓ, Δ, hΔ, rfl⟩
        rcases hB₂ hΓ with ⟨d₁⟩
        rcases hC₂ hΔ with ⟨d₂⟩
        exact ⟨.tensorR d₁ d₂⟩
    | with_ B C =>
      let FB : MuIMALLFormula V A := ⟨B, hwfH.1.1, hwfH.2.1⟩
      let FC : MuIMALLFormula V A := ⟨C, hwfH.1.2, hwfH.2.2⟩
      have hszB : FB.size ≤ sz := by
        rw [MuIMALLFormula.size_mk, MuRawFormula.size_with] at hsz
        change B.size ≤ sz; omega
      have hszC : FC.size ≤ sz := by
        rw [MuIMALLFormula.size_mk, MuRawFormula.size_with] at hsz
        change C.size ≤ sz; omega
      obtain ⟨hB₁, hB₂⟩ := ih FB hszB S σ val hsupp hatom hcand
      obtain ⟨hC₁, hC₂⟩ := ih FC hszC S σ val hsupp hatom hcand
      change Multiplicative.ofAdd ({(FB.psubst σ).with_ (FC.psubst σ)} :
            Multiset (MuIMALLFormula V A)) ∈
          (muSyntacticMuSpace V A).interp val FB ∩ (muSyntacticMuSpace V A).interp val FC ∧
        (muSyntacticMuSpace V A).interp val FB ∩ (muSyntacticMuSpace V A).interp val FC ⊆
          muPrCf ((FB.psubst σ).with_ (FC.psubst σ))
      constructor
      · refine ⟨?_, ?_⟩
        · have hcl := (muSyntacticMuSpace V A).interp_mem_closedSets hval_cl FB
          rcases mem_closedSets_muSyntacticSpace.mp hcl with ⟨ℱ, hℱ⟩
          rw [hℱ] at hB₁ ⊢
          simp only [Set.mem_iInter] at hB₁ ⊢
          intro D hD
          rcases hB₁ D hD with ⟨d⟩
          have d' : MuIMALLDeriv false (FB.psubst σ ::ₘ 0) D := by simpa using d
          exact ⟨.withL₁ d'⟩
        · have hcl := (muSyntacticMuSpace V A).interp_mem_closedSets hval_cl FC
          rcases mem_closedSets_muSyntacticSpace.mp hcl with ⟨ℱ, hℱ⟩
          rw [hℱ] at hC₁ ⊢
          simp only [Set.mem_iInter] at hC₁ ⊢
          intro D hD
          rcases hC₁ D hD with ⟨d⟩
          have d' : MuIMALLDeriv false (FC.psubst σ ::ₘ 0) D := by simpa using d
          exact ⟨.withL₂ d'⟩
      · intro Γ ⟨hΓB, hΓC⟩
        rcases hB₂ hΓB with ⟨d₁⟩
        rcases hC₂ hΓC with ⟨d₂⟩
        exact ⟨.withR d₁ d₂⟩
    | oplus B C =>
      let FB : MuIMALLFormula V A := ⟨B, hwfH.1.1, hwfH.2.1⟩
      let FC : MuIMALLFormula V A := ⟨C, hwfH.1.2, hwfH.2.2⟩
      have hszB : FB.size ≤ sz := by
        rw [MuIMALLFormula.size_mk, MuRawFormula.size_oplus] at hsz
        change B.size ≤ sz; omega
      have hszC : FC.size ≤ sz := by
        rw [MuIMALLFormula.size_mk, MuRawFormula.size_oplus] at hsz
        change C.size ≤ sz; omega
      obtain ⟨hB₁, hB₂⟩ := ih FB hszB S σ val hsupp hatom hcand
      obtain ⟨hC₁, hC₂⟩ := ih FC hszC S σ val hsupp hatom hcand
      change Multiplicative.ofAdd ({(FB.psubst σ).oplus (FC.psubst σ)} :
            Multiset (MuIMALLFormula V A)) ∈
          (muSyntacticSpace V A).closure
            ((muSyntacticMuSpace V A).interp val FB ∪ (muSyntacticMuSpace V A).interp val FC) ∧
        (muSyntacticSpace V A).closure
            ((muSyntacticMuSpace V A).interp val FB ∪ (muSyntacticMuSpace V A).interp val FC) ⊆
          muPrCf ((FB.psubst σ).oplus (FC.psubst σ))
      constructor
      · rw [IntuitionisticPhaseSpace.mem_closure_iff]
        intro Y hY hBC
        rcases mem_closedSets_muSyntacticSpace.mp hY with ⟨ℱ, rfl⟩
        simp only [Set.mem_iInter]
        intro D hD
        have h1 := hBC (Or.inl hB₁)
        have h2 := hBC (Or.inr hC₁)
        simp only [Set.mem_iInter] at h1 h2
        rcases h1 D hD with ⟨d₁⟩
        rcases h2 D hD with ⟨d₂⟩
        have d₁' : MuIMALLDeriv false (FB.psubst σ ::ₘ 0) D := by simpa using d₁
        have d₂' : MuIMALLDeriv false (FC.psubst σ ::ₘ 0) D := by simpa using d₂
        exact ⟨.oplusL d₁' d₂'⟩
      · refine (muSyntacticSpace V A).closure_minimal ?_ (muPrCf_mem_closedSets _)
        intro Γ hΓ
        rcases hΓ with hΓB | hΓC
        · rcases hB₂ hΓB with ⟨d⟩; exact ⟨.oplusR₁ d⟩
        · rcases hC₂ hΓC with ⟨d⟩; exact ⟨.oplusR₂ d⟩
    | lolli B C =>
      let FB : MuIMALLFormula V A := ⟨B, hwfH.1.1, hwfH.2.1⟩
      let FC : MuIMALLFormula V A := ⟨C, hwfH.1.2, hwfH.2.2⟩
      have hszB : FB.size ≤ sz := by
        rw [MuIMALLFormula.size_mk, MuRawFormula.size_lolli] at hsz
        change B.size ≤ sz; omega
      have hszC : FC.size ≤ sz := by
        rw [MuIMALLFormula.size_mk, MuRawFormula.size_lolli] at hsz
        change C.size ≤ sz; omega
      obtain ⟨hB₁, hB₂⟩ := ih FB hszB S σ val hsupp hatom hcand
      obtain ⟨hC₁, hC₂⟩ := ih FC hszC S σ val hsupp hatom hcand
      change Multiplicative.ofAdd ({(FB.psubst σ).lolli (FC.psubst σ)} :
            Multiset (MuIMALLFormula V A)) ∈
          setLolli ((muSyntacticMuSpace V A).interp val FB)
            ((muSyntacticMuSpace V A).interp val FC) ∧
        setLolli ((muSyntacticMuSpace V A).interp val FB)
            ((muSyntacticMuSpace V A).interp val FC) ⊆
          muPrCf ((FB.psubst σ).lolli (FC.psubst σ))
      constructor
      · intro Γ hΓ
        have hcl := (muSyntacticMuSpace V A).interp_mem_closedSets hval_cl FC
        rcases mem_closedSets_muSyntacticSpace.mp hcl with ⟨ℱ, hℱ⟩
        rw [hℱ] at hC₁ ⊢
        simp only [Set.mem_iInter] at hC₁ ⊢
        intro D hD
        rcases hB₂ hΓ with ⟨d₁⟩
        rcases hC₁ D hD with ⟨d₂⟩
        have d₂' : MuIMALLDeriv false (FC.psubst σ ::ₘ 0) D := by simpa using d₂
        have d := MuIMALLDeriv.lolliL d₁ d₂'
        have heq : ((FB.psubst σ).lolli (FC.psubst σ) ::ₘ (Multiplicative.toAdd Γ + 0)) =
            Multiplicative.toAdd
              (Γ * Multiplicative.ofAdd {(FB.psubst σ).lolli (FC.psubst σ)}) := by
          simp [add_comm]
        exact ⟨heq ▸ d⟩
      · intro Δ hΔ
        have hCmem : Multiplicative.ofAdd ({FB.psubst σ} : Multiset (MuIMALLFormula V A)) * Δ ∈
            (muSyntacticMuSpace V A).interp val FC := hΔ _ hB₁
        rcases hC₂ hCmem with ⟨d⟩
        have d' : MuIMALLDeriv false (FB.psubst σ ::ₘ Multiplicative.toAdd Δ) (FC.psubst σ) := by
          simpa using d
        exact ⟨.lolliR d'⟩
    | mu B => exact muSyntactic_fundamental_mu_case ih B hwfH hsz S σ val hsupp hatom hcand
    | nu B => exact muSyntactic_fundamental_nu_case ih B hwfH hsz S σ val hsupp hatom hcand

/-- Parallel-substitution form of Lemma 5.3 (`lem:syntacticMuPhase`): for any formula `H` and
finitely supported substitution `σ` and valuation `val` agreeing with the syntactic valuation
outside `S` and satisfying `[σ x] ∈ val(x) ⊆ Pr_cf(σ x)` with `val(x) ∈ D_M` on `S`, we have
`[H[σ]] ∈ ⟦H⟧^val ⊆ Pr_cf(H[σ])`. -/
theorem muSyntactic_fundamental_psubst (H : MuIMALLFormula V A) (S : Finset V)
    (σ : V → MuIMALLFormula V A) (val : V ⊕ A → Set (MuCtxMonoid V A))
    (hsupp : ∀ x ∉ S, σ x = .var x ∧ val (.inl x) = muPrCf (.var x))
    (hatom : ∀ a : A, val (.inr a) = muPrCf (.atom a))
    (hcand : ∀ x ∈ S, val (.inl x) ∈ (muSyntacticSpace V A).closedSets ∧
      Multiplicative.ofAdd ({σ x} : Multiset (MuIMALLFormula V A)) ∈ val (.inl x) ∧
      val (.inl x) ⊆ muPrCf (σ x)) :
    Multiplicative.ofAdd ({H.psubst σ} : Multiset (MuIMALLFormula V A)) ∈
      (muSyntacticMuSpace V A).interp val H ∧
    (muSyntacticMuSpace V A).interp val H ⊆ muPrCf (H.psubst σ) :=
  muSyntactic_fundamental_size_aux H.size H le_rfl S σ val hsupp hatom hcand

omit [Infinite V] in
private theorem updateValTuple_apply_of_injective :
    ∀ {n : ℕ} (val : V ⊕ A → Set (MuCtxMonoid V A)) (xs : Fin n → V)
      (Xs : Fin n → Set (MuCtxMonoid V A)),
      Function.Injective xs →
      (∀ i : Fin n, MuPhaseSpace.updateValTuple val xs Xs (.inl (xs i)) = Xs i) ∧
      (∀ y : V, (∀ i : Fin n, xs i ≠ y) →
        MuPhaseSpace.updateValTuple val xs Xs (.inl y) = val (.inl y)) ∧
      (∀ a : A, MuPhaseSpace.updateValTuple val xs Xs (.inr a) = val (.inr a))
  | 0, _, _, _, _ => ⟨fun i ↦ i.elim0, fun _ _ ↦ rfl, fun _ ↦ rfl⟩
  | m + 1, val, xs, Xs, hinj => by
    have hinj' : Function.Injective (Fin.init xs) := fun i j hij ↦
      Fin.castSucc_inj.mp (hinj hij)
    obtain ⟨ih₁, ih₂, ih₃⟩ :=
      updateValTuple_apply_of_injective val (Fin.init xs) (Fin.init Xs) hinj'
    refine ⟨fun i ↦ ?_, fun y hy ↦ ?_, fun a ↦ ih₃ a⟩
    · refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · exact MuPhaseSpace.updateVal_inl_self _ _ _
      · have hne : xs j.castSucc ≠ xs (Fin.last m) := fun h ↦
          Fin.castSucc_ne_last j (hinj h)
        rw [MuPhaseSpace.updateValTuple_succ, MuPhaseSpace.updateVal_inl_ne _ hne]
        exact ih₁ j
    · rw [MuPhaseSpace.updateValTuple_succ,
        MuPhaseSpace.updateVal_inl_ne _ (Ne.symm (hy (Fin.last m)))]
      exact ih₂ y fun j ↦ hy j.castSucc

/-- Lemma 5.3 (`lem:syntacticMuPhase`): in the syntactic intuitionistic `μ`-phase model, for any
formula `H`, `n`-tuple of formulas `Bs`, `n`-tuple of distinct variables `xs`, and `n`-tuple of
closed sets `Xs` satisfying `[Bs i] ∈ Xs i ⊆ Pr_cf(Bs i)` for all `i`,
`[H(Bs/xs)] ∈ ⟦H⟧^{V[xs ↦ Xs]} ⊆ Pr_cf(H(Bs/xs))`. -/
theorem muSyntactic_fundamental {n : ℕ} (H : MuIMALLFormula V A)
    (xs : Fin n → V) (Bs : Fin n → MuIMALLFormula V A) (Xs : Fin n → Set (MuCtxMonoid V A))
    (hinj : Function.Injective xs)
    (hXcl : ∀ i : Fin n, Xs i ∈ (muSyntacticSpace V A).closedSets)
    (hXmem : ∀ i : Fin n, Multiplicative.ofAdd ({Bs i} : Multiset (MuIMALLFormula V A)) ∈ Xs i)
    (hXsub : ∀ i : Fin n, Xs i ⊆ muPrCf (Bs i)) :
    Multiplicative.ofAdd ({H.substTuple xs Bs} : Multiset (MuIMALLFormula V A)) ∈
      (muSyntacticMuSpace V A).interp
        (MuPhaseSpace.updateValTuple (muSyntacticVal V A) xs Xs) H ∧
    (muSyntacticMuSpace V A).interp
        (MuPhaseSpace.updateValTuple (muSyntacticVal V A) xs Xs) H ⊆
      muPrCf (H.substTuple xs Bs) := by
  let S : Finset V := Finset.univ.image xs
  let σ : V → MuIMALLFormula V A := fun z ↦ (MuIMALLFormula.var z).substTuple xs Bs
  have hpsubst : H.substTuple xs Bs = H.psubst σ := rfl
  obtain ⟨hup₁, hup₂, hup₃⟩ := updateValTuple_apply_of_injective (muSyntacticVal V A) xs Xs hinj
  rw [hpsubst]
  refine muSyntactic_fundamental_psubst H S σ
    (MuPhaseSpace.updateValTuple (muSyntacticVal V A) xs Xs) ?_ hup₃ ?_
  · intro y hy
    have hy' : ∀ i : Fin n, xs i ≠ y := fun i h ↦ hy (by simp [S, ← h])
    exact ⟨MuIMALLFormula.substTuple_var_of_notMem hy' Bs, hup₂ y hy'⟩
  · intro y hy
    rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
    have hσi : σ (xs i) = Bs i := MuIMALLFormula.substTuple_var_of_injective hinj Bs i
    rw [hσi, hup₁ i]
    exact ⟨hXcl i, hXmem i, hXsub i⟩

/-- Lemma 5.5 (`lem:admissibilityOfSyntacticModel`), part 1: for every formula `F ∈ ℒ_μ`,
`[F] ∈ ⟦F⟧^V ⊆ Pr_cf(F)` in the syntactic intuitionistic `μ`-phase model. -/
theorem muSyntactic_singleton_mem_and_subset (F : MuIMALLFormula V A) :
    Multiplicative.ofAdd ({F} : Multiset (MuIMALLFormula V A)) ∈ (muSyntacticModel V A).interp F ∧
    (muSyntacticModel V A).interp F ⊆ muPrCf F := by
  have h := muSyntactic_fundamental_psubst F ∅ MuIMALLFormula.var (muSyntacticVal V A)
    (fun _ _ ↦ ⟨rfl, rfl⟩) (fun _ ↦ rfl) (fun _ hx ↦ absurd hx (Finset.notMem_empty _))
  simpa [MuPhaseModel.interp_def, muSyntacticModel] using h

end Completeness

/-- Lemma 5.5 (`lem:admissibilityOfSyntacticModel`), part 2: the syntactic intuitionistic
`μ`-phase model is admissible. -/
theorem isAdmissible_muSyntacticModel (V A : Type*) [DecidableEq V] [Infinite V] :
    (muSyntacticModel V A).IsAdmissible := fun F ↦
  ⟨(muSyntacticModel V A).interp_mem_closedSets F, F, muSyntactic_singleton_mem_and_subset F⟩

section MainTheorems

universe u v

/-- Lemma 5.6 (`lem:CutFreeCompletenessForMuIMALL`): if a formula `F ∈ ℒ_μ` is true in every
admissible intuitionistic `μ`-phase model, then `⊢ F` is provable in cut-free `μIMALL⁻`. -/
theorem muIMALL_cutFree_completeness {V : Type u} {A : Type v} [DecidableEq V] [Infinite V]
    {F : MuIMALLFormula V A}
    (hvalid : ∀ (M : Type (max u v)) [CommMonoid M] (ℳ : MuPhaseModel V A M),
      ℳ.IsAdmissible → ℳ.IsTrue F) :
    MuIMALLProves false 0 F := by
  have htrue : (muSyntacticModel V A).IsTrue F :=
    hvalid (MuCtxMonoid V A) (muSyntacticModel V A) (isAdmissible_muSyntacticModel V A)
  exact (muSyntactic_singleton_mem_and_subset F).2 htrue

/-- Theorem 5.7 (Cut-elimination for `μIMALL`): if a sequent `Γ ⊢ C` is provable in `μIMALL`,
then it is provable in cut-free `μIMALL⁻`. -/
theorem muIMALL_cut_elimination {V : Type u} {A : Type v} [DecidableEq V] [Infinite V]
    {Γ : Multiset (MuIMALLFormula V A)} {C : MuIMALLFormula V A}
    (h : MuIMALLProves true Γ C) : MuIMALLProves false Γ C := by
  obtain ⟨l, hl⟩ := Quotient.exists_rep Γ
  have hΓ : Γ = Multiset.ofList l := hl.symm
  rw [hΓ] at h ⊢
  have hpack : MuIMALLProves true (MuIMALLFormula.listTensor l ::ₘ 0) C :=
    MuIMALLProves.listTensorL l (by simpa using h)
  rcases hpack with ⟨d⟩
  have hcf : MuIMALLProves false 0 ((MuIMALLFormula.listTensor l).lolli C) :=
    muIMALL_cutFree_completeness fun _ _ ℳ hadm ↦
      MuIMALLProves.soundness_empty ⟨.lolliR d⟩ ℳ hadm
  simpa using MuIMALLProves.inv_listTensorL l (MuIMALLProves.inv_lolliR hcf)

end MainTheorems

end Papers.arxiv_2607_20187
