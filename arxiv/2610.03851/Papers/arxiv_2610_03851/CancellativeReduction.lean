module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simone Costa, "An Improved Upper Bound for
   Recovering Pairs", arXiv:2610.03851 (v1), https://arxiv.org/abs/2610.03851. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.FangHuang
public import Papers.arxiv_2610_03851.Potentials

import Mathlib.Tactic.Positivity

/-!
# Mond–Souza–Versteegen Reduction, Direct Cancellative Bound, and Minimal-Counterexample Domain

This module formalizes Section 3.2 and Section 4.1 of Simone Costa's paper on recovering pairs
(`arXiv:2610.03851v1`):

1. **Mond–Souza–Versteegen cancellative reduction**: filtering `𝒜` and `ℬ` around a pair
   `C ∈ 𝒜`, `B₀ ∈ ℬ` with `S = C \ B₀` yields injective deletion maps `msvPhi` and `msvPsi`,
   produces a cancellative pair `(msvFilterA 𝒜 C S U, msvFilterB ℬ C S)` supported in `Cᶜ`, and
   guarantees a slice `U ⊆ S` with `#(msvFilterA 𝒜 C S U) ≥ #𝒜 * 2 ^ (- ∑ i ∈ S, h(a_i))`, proved
   under standard Lean axioms.
2. **Fang–Huang bound and direct recovering-pair entropy estimate**: specializing the Fang–Huang
   cancellative-pair bound from `PaperLib.Combinatorics.SetFamily.FangHuang` (proved
   unconditionally under standard Lean axioms) to the filtered families and averaging over
   `Z = A \ B` and `W = B \ A` gives the asymmetric bounds, the direct
   `3 log₂ T ≤ ∑ i, (F(a_i, b_i) + L (2 - a_i - b_i))` bound, and the normalized `Q` bound
   `log₂ T ≤ ∑ i, Q(a_i, b_i)`.
3. **Minimal-counterexample coordinate marginal restriction**: any recovering pair violating
   `T ≤ ρ ^ n` (`ρ > 1`) with minimal ground-set size `n` satisfies `1 ≤ n` and
   `max(a_i, 1 - a_i) * max(b_i, 1 - b_i) < ρ⁻¹`, hence `(a_i, b_i) ∈ 𝓜_ρ`, proved under
   standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_03851.msvDomA`, `Papers.arxiv_2610_03851.msvDomB`,
  `Papers.arxiv_2610_03851.msvPhi`, `Papers.arxiv_2610_03851.msvPsi`,
  `Papers.arxiv_2610_03851.msvFilterA`, `Papers.arxiv_2610_03851.msvFilterB`: filtered
  subfamilies and projection maps for the Mond–Souza–Versteegen construction.
* `Papers.arxiv_2610_03851.msvPhi_injOn`, `Papers.arxiv_2610_03851.msvPsi_injOn`,
  `Papers.arxiv_2610_03851.isCancellativePair_msvFilter`,
  `Papers.arxiv_2610_03851.exists_subset_msvFilter`,
  `Papers.arxiv_2610_03851.msv_reduction`: injectivity, cancellativity, and largest-atom
  existence for the filtered families.
* `Papers.arxiv_2610_03851.fangHuang_cancellative_bound`,
  `Papers.arxiv_2610_03851.fangHuang_cancellative_bound_fin`,
  `Papers.arxiv_2610_03851.logb_card_mul_add_logb_card_left_le`,
  `Papers.arxiv_2610_03851.logb_card_mul_add_logb_card_right_le`,
  `Papers.arxiv_2610_03851.three_mul_logb_card_mul_le_sum_fDirect`,
  `Papers.arxiv_2610_03851.logb_card_mul_le_sum_qBound`: Fang–Huang cancellative-pair bound and
  direct cancellative-pair entropy bounds for recovering pairs.
* `Papers.arxiv_2610_03851.one_le_dim_of_pow_lt_card_mul`,
  `Papers.arxiv_2610_03851.max_margProb_mul_lt_inv_of_minimal_counterexample`,
  `Papers.arxiv_2610_03851.margProb_mem_marginalDomain_of_minimal_counterexample`: minimal
  counterexample positivity and strict/closed marginal-domain bounds.

## Source correspondence

In `recovering_pairs_arxiv_v23.tex`:
* Section 3.2:
  *  (`\eqref{eq:filters}`, `\eqref{eq:largestatom}`): `msvDomA`, `msvDomB`,
    `msvPhi`, `msvPsi`, `msvFilterA`, `msvFilterB`, `msvPhi_injOn`, `msvPsi_injOn`,
    `isCancellativePair_msvFilter`, `exists_subset_msvFilter`, `msv_reduction`.
  *  (`\eqref{eq:FH}`): `fangHuang_cancellative_bound`,
    `fangHuang_cancellative_bound_fin` (recalling
    `Finset.IsCancellativePair.card_mul_le_nine_div_four_pow` from
    `PaperLib.Combinatorics.SetFamily.FangHuang`).
  *  (`\eqref{eq:oneA}`, `\eqref{eq:oneB}`, `\eqref{eq:direct}`):
    `logb_card_mul_add_logb_card_left_le`, `logb_card_mul_add_logb_card_right_le`,
    `three_mul_logb_card_mul_le_sum_fDirect`.
* Section 4 (, `\eqref{eq:global}` first inequality):
  `logb_card_mul_le_sum_qBound`.
* Section 4.1 (, , `\eqref{eq:domain-strict}`):
  `one_le_dim_of_pow_lt_card_mul`,
  `max_margProb_mul_lt_inv_of_minimal_counterexample`,
  `margProb_mem_marginalDomain_of_minimal_counterexample`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Finset
open MeasureTheory ProbabilityTheory InformationTheory Set

namespace Papers.arxiv_2610_03851

/-! ### 1. Mond–Souza–Versteegen Cancellative Reduction -/

section MSVReduction

variable {α : Type*}

/-- Domain subfamily `{A' ∈ 𝒜 : A' ∩ S = U}` for the left Mond–Souza–Versteegen filter. -/
def msvDomA [DecidableEq α] (𝒜 : Finset (Finset α)) (S U : Finset α) : Finset (Finset α) :=
  𝒜.filter fun A' ↦ A' ∩ S = U

/-- Definitional unfolding of `msvDomA`. -/
theorem msvDomA_def [DecidableEq α] (𝒜 : Finset (Finset α)) (S U : Finset α) :
    msvDomA 𝒜 S U = 𝒜.filter fun A' ↦ A' ∩ S = U := by rfl

/-- Membership characterization for `msvDomA`. -/
@[simp, grind =] theorem mem_msvDomA [DecidableEq α] {𝒜 : Finset (Finset α)}
    {S U A' : Finset α} : A' ∈ msvDomA 𝒜 S U ↔ A' ∈ 𝒜 ∧ A' ∩ S = U := by
  simp [msvDomA_def]

/-- Domain subfamily `{B' ∈ ℬ : C \ B' = S}` for the right Mond–Souza–Versteegen filter. -/
def msvDomB [DecidableEq α] (ℬ : Finset (Finset α)) (C S : Finset α) : Finset (Finset α) :=
  ℬ.filter fun B' ↦ C \ B' = S

/-- Definitional unfolding of `msvDomB`. -/
theorem msvDomB_def [DecidableEq α] (ℬ : Finset (Finset α)) (C S : Finset α) :
    msvDomB ℬ C S = ℬ.filter fun B' ↦ C \ B' = S := by rfl

/-- Membership characterization for `msvDomB`. -/
@[simp, grind =] theorem mem_msvDomB [DecidableEq α] {ℬ : Finset (Finset α)}
    {C S B' : Finset α} : B' ∈ msvDomB ℬ C S ↔ B' ∈ ℬ ∧ C \ B' = S := by
  simp [msvDomB_def]

/-- Left deletion map `A' ↦ A' \ C` on `msvDomA 𝒜 S U`. -/
def msvPhi [DecidableEq α] (C A' : Finset α) : Finset α := A' \ C

/-- Definitional unfolding of `msvPhi`. -/
theorem msvPhi_def [DecidableEq α] (C : Finset α) : msvPhi C = (· \ C) := by rfl

/-- Pointwise evaluation of `msvPhi`. -/
@[simp, grind =] theorem msvPhi_apply [DecidableEq α] (C A' : Finset α) :
    msvPhi C A' = A' \ C := by rfl

/-- Right deletion map `B' ↦ B' \ C` on `msvDomB ℬ C S`. -/
def msvPsi [DecidableEq α] (C B' : Finset α) : Finset α := B' \ C

/-- Definitional unfolding of `msvPsi`. -/
theorem msvPsi_def [DecidableEq α] (C : Finset α) : msvPsi C = (· \ C) := by rfl

/-- Pointwise evaluation of `msvPsi`. -/
@[simp, grind =] theorem msvPsi_apply [DecidableEq α] (C B' : Finset α) :
    msvPsi C B' = B' \ C := by rfl

/-- Filtered left image family `{A' \ C : A' ∈ 𝒜, A' ∩ S = U}`. -/
def msvFilterA [DecidableEq α] (𝒜 : Finset (Finset α)) (C S U : Finset α) :
    Finset (Finset α) :=
  (msvDomA 𝒜 S U).image (msvPhi C)

/-- Definitional unfolding of `msvFilterA`. -/
theorem msvFilterA_def [DecidableEq α] (𝒜 : Finset (Finset α)) (C S U : Finset α) :
    msvFilterA 𝒜 C S U = (msvDomA 𝒜 S U).image (msvPhi C) := by rfl

/-- Membership characterization for `msvFilterA`. -/
@[simp, grind =] theorem mem_msvFilterA [DecidableEq α] {𝒜 : Finset (Finset α)}
    {C S U X : Finset α} :
    X ∈ msvFilterA 𝒜 C S U ↔ ∃ A' ∈ 𝒜, A' ∩ S = U ∧ A' \ C = X := by
  simp only [msvFilterA_def, Finset.mem_image, mem_msvDomA, msvPhi_apply, and_assoc]

/-- Every member of `msvFilterA 𝒜 C S U` is disjoint from `C`. -/
theorem disjoint_of_mem_msvFilterA [DecidableEq α] {𝒜 : Finset (Finset α)}
    {C S U X : Finset α} (hX : X ∈ msvFilterA 𝒜 C S U) : Disjoint X C := by
  obtain ⟨A', _, _, rfl⟩ := mem_msvFilterA.mp hX
  exact _root_.disjoint_sdiff_self_left

/-- Every member of `msvFilterA 𝒜 C S U` is a subset of `Cᶜ`. -/
theorem subset_compl_of_mem_msvFilterA [Fintype α] [DecidableEq α] {𝒜 : Finset (Finset α)}
    {C S U X : Finset α} (hX : X ∈ msvFilterA 𝒜 C S U) : X ⊆ Cᶜ :=
  Finset.subset_compl_iff_disjoint_right.mpr (disjoint_of_mem_msvFilterA hX)

/-- Filtered right image family `{B' \ C : B' ∈ ℬ, C \ B' = S}`. -/
def msvFilterB [DecidableEq α] (ℬ : Finset (Finset α)) (C S : Finset α) :
    Finset (Finset α) :=
  (msvDomB ℬ C S).image (msvPsi C)

/-- Definitional unfolding of `msvFilterB`. -/
theorem msvFilterB_def [DecidableEq α] (ℬ : Finset (Finset α)) (C S : Finset α) :
    msvFilterB ℬ C S = (msvDomB ℬ C S).image (msvPsi C) := by rfl

/-- Membership characterization for `msvFilterB`. -/
@[simp, grind =] theorem mem_msvFilterB [DecidableEq α] {ℬ : Finset (Finset α)}
    {C S Y : Finset α} :
    Y ∈ msvFilterB ℬ C S ↔ ∃ B' ∈ ℬ, C \ B' = S ∧ B' \ C = Y := by
  simp only [msvFilterB_def, Finset.mem_image, mem_msvDomB, msvPsi_apply, and_assoc]

/-- Every member of `msvFilterB ℬ C S` is disjoint from `C`. -/
theorem disjoint_of_mem_msvFilterB [DecidableEq α] {ℬ : Finset (Finset α)}
    {C S Y : Finset α} (hY : Y ∈ msvFilterB ℬ C S) : Disjoint Y C := by
  obtain ⟨B', _, _, rfl⟩ := mem_msvFilterB.mp hY
  exact _root_.disjoint_sdiff_self_left

/-- Every member of `msvFilterB ℬ C S` is a subset of `Cᶜ`. -/
theorem subset_compl_of_mem_msvFilterB [Fintype α] [DecidableEq α] {ℬ : Finset (Finset α)}
    {C S Y : Finset α} (hY : Y ∈ msvFilterB ℬ C S) : Y ⊆ Cᶜ :=
  Finset.subset_compl_iff_disjoint_right.mpr (disjoint_of_mem_msvFilterB hY)

/-- Nonemptiness of `msvFilterB ℬ C S` whenever `B₀ ∈ ℬ` witnesses `S = C \ B₀`. -/
theorem msvFilterB_nonempty_of_mem [DecidableEq α] {ℬ : Finset (Finset α)}
    {C B₀ S : Finset α} (hB₀ : B₀ ∈ ℬ) (hS : S = C \ B₀) :
    (msvFilterB ℬ C S).Nonempty :=
  ⟨B₀ \ C, mem_msvFilterB.mpr ⟨B₀, hB₀, hS.symm, rfl⟩⟩

/-- Injectivity of `msvPhi C` on `msvDomA 𝒜 S U` for any cancellative pair `(𝒜, ℬ)` with
`B₀ ∈ ℬ` and `S = C \ B₀`. -/
theorem msvPhi_injOn [DecidableEq α] {𝒜 ℬ : Finset (Finset α)}
    (hcan : Finset.IsCancellativePair 𝒜 ℬ) {C B₀ S U : Finset α}
    (hB₀ : B₀ ∈ ℬ) (hS : S = C \ B₀) :
    Set.InjOn (msvPhi C) (msvDomA 𝒜 S U) := by
  intro A₁ hA₁ A₂ hA₂ hEq
  rw [Finset.mem_coe, mem_msvDomA] at hA₁ hA₂
  rw [msvPhi_apply, msvPhi_apply] at hEq
  have hDiff : A₁ \ B₀ = A₂ \ B₀ := by
    ext x
    by_cases hxC : x ∈ C
    · have h1 : x ∈ A₁ \ B₀ ↔ x ∈ A₁ ∩ S := by
        rw [hS]
        simp only [Finset.mem_sdiff, Finset.mem_inter]
        exact ⟨fun ⟨hx1, hxB⟩ ↦ ⟨hx1, hxC, hxB⟩, fun ⟨hx1, _, hxB⟩ ↦ ⟨hx1, hxB⟩⟩
      have h2 : x ∈ A₂ \ B₀ ↔ x ∈ A₂ ∩ S := by
        rw [hS]
        simp only [Finset.mem_sdiff, Finset.mem_inter]
        exact ⟨fun ⟨hx2, hxB⟩ ↦ ⟨hx2, hxC, hxB⟩, fun ⟨hx2, _, hxB⟩ ↦ ⟨hx2, hxB⟩⟩
      rw [h1, h2, hA₁.2, hA₂.2]
    · have h1 : x ∈ A₁ \ B₀ ↔ x ∈ A₁ \ C ∧ x ∉ B₀ := by
        simp only [Finset.mem_sdiff]
        exact ⟨fun ⟨hx1, hxB⟩ ↦ ⟨⟨hx1, hxC⟩, hxB⟩, fun ⟨⟨hx1, _⟩, hxB⟩ ↦ ⟨hx1, hxB⟩⟩
      have h2 : x ∈ A₂ \ B₀ ↔ x ∈ A₂ \ C ∧ x ∉ B₀ := by
        simp only [Finset.mem_sdiff]
        exact ⟨fun ⟨hx2, hxB⟩ ↦ ⟨⟨hx2, hxC⟩, hxB⟩, fun ⟨⟨hx2, _⟩, hxB⟩ ↦ ⟨hx2, hxB⟩⟩
      rw [h1, h2, hEq]
  exact (Finset.isCancellativePair_iff_sdiff.mp hcan).1 hA₁.1 hA₂.1 hB₀ hDiff

/-- Injectivity of `msvPsi C` on `msvDomB ℬ C S` for any cancellative pair `(𝒜, ℬ)` with
`C ∈ 𝒜`. -/
theorem msvPsi_injOn [DecidableEq α] {𝒜 ℬ : Finset (Finset α)}
    (hcan : Finset.IsCancellativePair 𝒜 ℬ) {C S : Finset α} (hC : C ∈ 𝒜) :
    Set.InjOn (msvPsi C) (msvDomB ℬ C S) := by
  intro B₁ hB₁ B₂ hB₂ hEq
  rw [Finset.mem_coe, mem_msvDomB] at hB₁ hB₂
  rw [msvPsi_apply, msvPsi_apply] at hEq
  exact (Finset.isCancellativePair_iff_sdiff.mp hcan).2 hC hB₁.1 hB₂.1 hEq

/-- The Mond–Souza–Versteegen filtered pair `(msvFilterA 𝒜 C S U, msvFilterB ℬ C S)` is
cancellative whenever `(𝒜, ℬ)` is cancellative. -/
theorem isCancellativePair_msvFilter [DecidableEq α] {𝒜 ℬ : Finset (Finset α)}
    (hcan : Finset.IsCancellativePair 𝒜 ℬ) (C S U : Finset α) :
    Finset.IsCancellativePair (msvFilterA 𝒜 C S U) (msvFilterB ℬ C S) := by
  rw [Finset.isCancellativePair_iff_sdiff]
  refine ⟨?_, ?_⟩
  · intro X₁ X₂ hX₁ hX₂ Y hY hEq
    obtain ⟨A₁, hA₁, hA₁S, rfl⟩ := mem_msvFilterA.mp hX₁
    obtain ⟨A₂, hA₂, hA₂S, rfl⟩ := mem_msvFilterA.mp hX₂
    obtain ⟨B', hB', hB'S, rfl⟩ := mem_msvFilterB.mp hY
    have hDiff : A₁ \ B' = A₂ \ B' := by
      ext x
      by_cases hxC : x ∈ C
      · have h1 : x ∈ A₁ \ B' ↔ x ∈ A₁ ∩ S := by
          rw [← hB'S]
          simp only [Finset.mem_sdiff, Finset.mem_inter]
          exact ⟨fun ⟨hx1, hxB⟩ ↦ ⟨hx1, hxC, hxB⟩, fun ⟨hx1, _, hxB⟩ ↦ ⟨hx1, hxB⟩⟩
        have h2 : x ∈ A₂ \ B' ↔ x ∈ A₂ ∩ S := by
          rw [← hB'S]
          simp only [Finset.mem_sdiff, Finset.mem_inter]
          exact ⟨fun ⟨hx2, hxB⟩ ↦ ⟨hx2, hxC, hxB⟩, fun ⟨hx2, _, hxB⟩ ↦ ⟨hx2, hxB⟩⟩
        rw [h1, h2, hA₁S, hA₂S]
      · have h1 : x ∈ A₁ \ B' ↔ x ∈ (A₁ \ C) \ (B' \ C) := by
          simp only [Finset.mem_sdiff]
          tauto
        have h2 : x ∈ A₂ \ B' ↔ x ∈ (A₂ \ C) \ (B' \ C) := by
          simp only [Finset.mem_sdiff]
          tauto
        rw [h1, h2, hEq]
    rw [(Finset.isCancellativePair_iff_sdiff.mp hcan).1 hA₁ hA₂ hB' hDiff]
  · intro X hX Y₁ Y₂ hY₁ hY₂ hEq
    obtain ⟨A', hA', _, rfl⟩ := mem_msvFilterA.mp hX
    obtain ⟨B₁, hB₁, hB₁S, rfl⟩ := mem_msvFilterB.mp hY₁
    obtain ⟨B₂, hB₂, hB₂S, rfl⟩ := mem_msvFilterB.mp hY₂
    have hDiff : B₁ \ A' = B₂ \ A' := by
      ext x
      by_cases hxC : x ∈ C
      · have h1 : x ∈ B₁ ↔ x ∉ S := by
          rw [← hB₁S, Finset.mem_sdiff]
          exact ⟨fun hxB ⟨_, hnot⟩ ↦ hnot hxB, fun hnot ↦ by_contra fun hn ↦ hnot ⟨hxC, hn⟩⟩
        have h2 : x ∈ B₂ ↔ x ∉ S := by
          rw [← hB₂S, Finset.mem_sdiff]
          exact ⟨fun hxB ⟨_, hnot⟩ ↦ hnot hxB, fun hnot ↦ by_contra fun hn ↦ hnot ⟨hxC, hn⟩⟩
        simp only [Finset.mem_sdiff, h1, h2]
      · have h1 : x ∈ B₁ \ A' ↔ x ∈ (B₁ \ C) \ (A' \ C) := by
          simp only [Finset.mem_sdiff]
          tauto
        have h2 : x ∈ B₂ \ A' ↔ x ∈ (B₂ \ C) \ (A' \ C) := by
          simp only [Finset.mem_sdiff]
          tauto
        rw [h1, h2, hEq]
    rw [(Finset.isCancellativePair_iff_sdiff.mp hcan).2 hA' hB₁ hB₂ hDiff]

private def restrictBoolEquiv {α : Type*} [DecidableEq α] (S : Finset α) :
    ↥S.powerset ≃ (↥S → Bool) where
  toFun U i := decide (i.1 ∈ U.1)
  invFun f :=
    ⟨(Finset.univ.filter fun i : ↥S ↦ f i = true).map ⟨Subtype.val, Subtype.val_injective⟩,
      Finset.mem_powerset.mpr fun x hx ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
        exact i.2⟩
  left_inv U := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨i, hiU, hix⟩ ↦ hix ▸ (decide_eq_true_eq.mp hiU),
      fun hxU ↦ ⟨⟨x, Finset.mem_powerset.mp U.2 hxU⟩, decide_eq_true_eq.mpr hxU, rfl⟩⟩
  right_inv f := by
    ext ⟨i, hi⟩
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk]
    cases hfi : f ⟨i, hi⟩
    · have hne : ¬∃ a : ↥S, f a = true ∧ a.1 = i := by
        rintro ⟨⟨a, ha⟩, hfa, rfl⟩
        rw [hfi] at hfa
        exact Bool.noConfusion hfa
      simp [hne]
    · have hex : ∃ a : ↥S, f a = true ∧ a.1 = i := ⟨⟨i, hi⟩, hfi, rfl⟩
      simp [hex]

private lemma setRestrict_eq_restrictBoolEquiv_iff {α : Type*} [DecidableEq α]
    (S : Finset α) (ω : Finset α × Finset α) (U : ↥S.powerset) :
    setRestrict S fstSet ω = restrictBoolEquiv S U ↔ ω.1 ∩ S = U.1 := by
  have hU : U.1 ⊆ S := Finset.mem_powerset.mp U.2
  simp only [funext_iff, setRestrict_apply, setCoord_def, fstSet_apply, restrictBoolEquiv,
    Equiv.coe_fn_mk, Subtype.forall, Finset.ext_iff, Finset.mem_inter]
  refine ⟨fun h x ↦ ?_, fun h x hxS ↦ ?_⟩
  · by_cases hxS : x ∈ S
    · have heqv : x ∈ ω.1 ↔ x ∈ U.1 := decide_eq_decide.mp (h x hxS)
      exact ⟨fun ⟨hx1, _⟩ ↦ heqv.mp hx1, fun hxU ↦ ⟨heqv.mpr hxU, hxS⟩⟩
    · exact ⟨fun ⟨_, hxS'⟩ ↦ False.elim (hxS hxS'), fun hxU ↦ False.elim (hxS (hU hxU))⟩
  · exact decide_eq_decide.mpr ⟨fun hx1 ↦ (h x).mp ⟨hx1, hxS⟩, fun hxU ↦ ((h x).mpr hxU).1⟩

private lemma measurableSet_inter_eq {α : Type*} [DecidableEq α] (S U : Finset α) :
    MeasurableSet ({A : Finset α | A ∩ S = U} : Set (Finset α)) := by
  by_cases hU : U ⊆ S
  · have heq : ({A : Finset α | A ∩ S = U} : Set (Finset α)) =
        (⋂ i ∈ U, {A : Finset α | i ∈ A}) ∩
          (⋂ i ∈ S \ U, ({A : Finset α | i ∈ A} : Set (Finset α))ᶜ) := by
      ext A
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff,
        Finset.mem_sdiff, Finset.ext_iff, Finset.mem_inter]
      constructor
      · intro h
        exact ⟨fun i hiU ↦ ((h i).mpr hiU).1, fun i ⟨hiS, hiU⟩ hiA ↦ hiU ((h i).mp ⟨hiA, hiS⟩)⟩
      · rintro ⟨h1, h2⟩ i
        exact ⟨fun ⟨hiA, hiS⟩ ↦ by_contra fun hiU ↦ h2 i ⟨hiS, hiU⟩ hiA,
          fun hiU ↦ ⟨h1 i hiU, hU hiU⟩⟩
    rw [heq]
    exact (MeasurableSet.biInter U.countable_toSet fun i _ ↦ measurableSet_mem_finset i).inter
      (MeasurableSet.biInter (S \ U).countable_toSet fun i _ ↦
        (measurableSet_mem_finset i).compl)
  · have heq : ({A : Finset α | A ∩ S = U} : Set (Finset α)) = ∅ := by
      ext A
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h
      exact hU (h ▸ Finset.inter_subset_right)
    rw [heq]
    exact MeasurableSet.empty

private lemma uniformPairMeasure_real_inter_eq {α : Type*} [DecidableEq α]
    {𝒜 ℬ : Finset (Finset α)} (h𝒜 : 𝒜.Nonempty) (hℬ : ℬ.Nonempty) (S U : Finset α) :
    (uniformPairMeasure h𝒜 hℬ).real {ω | ω.1 ∩ S = U} =
      (#(msvDomA 𝒜 S U) : ℝ) / (#𝒜 : ℝ) := by
  have hpre : ({ω : Finset α × Finset α | ω.1 ∩ S = U} : Set (Finset α × Finset α)) =
      fstSet ⁻¹' {A : Finset α | A ∩ S = U} := by
    ext ω; simp
  have hm : MeasurableSet ({A : Finset α | A ∩ S = U} : Set (Finset α)) :=
    measurableSet_inter_eq S U
  have happ := congrArg (fun μ : Measure (Finset α) ↦ μ.real {A : Finset α | A ∩ S = U})
    (map_fstSet_uniformPairMeasure h𝒜 hℬ)
  rw [Measure.real, Measure.map_apply measurable_fstSet hm, ← Measure.real] at happ
  rw [hpre, happ, uniformFamilyPMF_toMeasure_real_apply h𝒜 hm, msvDomA_def]
  congr 2

/-- **Largest-atom existence in the Mond–Souza–Versteegen reduction**: for any nonempty
cancellative pair `(𝒜, ℬ)`, any `C : Finset α`, and `B₀ ∈ ℬ` with `S = C \ B₀`, there exists
`U ⊆ S` such that `msvFilterA 𝒜 C S U` and `msvFilterB ℬ C S` are nonempty, form a cancellative
pair, and satisfy `#𝒜 * 2 ^ (- ∑ i ∈ S, binEntropyTwo (margProb 𝒜 i)) ≤ #(msvFilterA 𝒜 C S U)`. -/
theorem exists_subset_msvFilter [DecidableEq α] {𝒜 ℬ : Finset (Finset α)}
    (h𝒜 : 𝒜.Nonempty) (hℬ : ℬ.Nonempty) (hcan : Finset.IsCancellativePair 𝒜 ℬ)
    {C B₀ S : Finset α} (hB₀ : B₀ ∈ ℬ) (hS : S = C \ B₀) :
    ∃ U ⊆ S, (msvFilterA 𝒜 C S U).Nonempty ∧ (msvFilterB ℬ C S).Nonempty ∧
      Finset.IsCancellativePair (msvFilterA 𝒜 C S U) (msvFilterB ℬ C S) ∧
      (#𝒜 : ℝ) * (2 : ℝ) ^ (- ∑ i ∈ S, binEntropyTwo (margProb 𝒜 i)) ≤ #(msvFilterA 𝒜 C S U) := by
  let P := uniformPairMeasure h𝒜 hℬ
  have hsum_card : ∑ U' ∈ S.powerset, #(msvDomA 𝒜 S U') = #𝒜 := by
    symm
    refine Finset.card_eq_sum_card_fiberwise (fun A _ ↦
      Finset.mem_powerset.mpr Finset.inter_subset_right)
  obtain ⟨U, hU_mem, hU_max⟩ := Finset.exists_max_image S.powerset
    (fun U' ↦ #(msvDomA 𝒜 S U')) (Finset.powerset_nonempty S)
  have hU_sub : U ⊆ S := Finset.mem_powerset.mp hU_mem
  have hU_pos : 0 < #(msvDomA 𝒜 S U) := by
    by_contra hle
    have hzero : #(msvDomA 𝒜 S U) = 0 := Nat.eq_zero_of_not_pos hle
    have hsum0 : ∑ U' ∈ S.powerset, #(msvDomA 𝒜 S U') = 0 :=
      Finset.sum_eq_zero fun U' hU' ↦ Nat.eq_zero_of_le_zero ((hU_max U' hU').trans_eq hzero)
    rw [hsum_card] at hsum0
    exact h𝒜.card_ne_zero hsum0
  have hA_pos : (0 : ℝ) < (#𝒜 : ℝ) := Nat.cast_pos.mpr h𝒜.card_pos
  have hU_rpos : (0 : ℝ) < (#(msvDomA 𝒜 S U) : ℝ) := Nat.cast_pos.mpr hU_pos
  let p : Finset α → ℝ := fun U' ↦ (#(msvDomA 𝒜 S U') : ℝ) / (#𝒜 : ℝ)
  have hp_pos : 0 < p U := div_pos hU_rpos hA_pos
  have hp_sum : ∑ U' ∈ S.powerset, p U' = 1 := by
    simp only [p, ← Finset.sum_div]
    norm_cast
    rw [hsum_card]
    exact div_self hA_pos.ne'
  have hent_eq : setEnt fstSet P S = ∑ U' ∈ S.powerset, -(p U') * Real.logb 2 (p U') := by
    rw [setEnt_eq_shannonEntropyRVTwo_setRestrict,
      shannonEntropyRVTwo_eq_sum (aemeasurable_setRestrict fun i ↦
        aemeasurable_setCoord measurable_fstSet.aemeasurable i),
      ← (restrictBoolEquiv S).sum_comp]
    have hterm : ∀ V : ↥S.powerset,
        -(P.real {ω | setRestrict S fstSet ω = restrictBoolEquiv S V}) *
            Real.logb 2 (P.real {ω | setRestrict S fstSet ω = restrictBoolEquiv S V}) =
          -(p V.1) * Real.logb 2 (p V.1) := fun V ↦ by
      have hev : ({ω : Finset α × Finset α | setRestrict S fstSet ω = restrictBoolEquiv S V} :
          Set (Finset α × Finset α)) = {ω | ω.1 ∩ S = V.1} := by
        ext ω
        exact setRestrict_eq_restrictBoolEquiv_iff S ω V
      rw [hev, uniformPairMeasure_real_inter_eq h𝒜 hℬ S V.1]
    simp_rw [hterm]
    exact Finset.sum_coe_sort S.powerset fun U' ↦ -(p U') * Real.logb 2 (p U')
  have hlower : -Real.logb 2 (p U) ≤ setEnt fstSet P S := by
    rw [hent_eq]
    have h1 : -Real.logb 2 (p U) = ∑ U' ∈ S.powerset, p U' * (-Real.logb 2 (p U)) := by
      rw [← Finset.sum_mul, hp_sum, one_mul]
    rw [h1]
    refine Finset.sum_le_sum fun U' hU' ↦ ?_
    by_cases hp0 : p U' = 0
    · simp [hp0]
    · have hp'_nonneg : 0 ≤ p U' := div_nonneg (Nat.cast_nonneg _) hA_pos.le
      have hp'_pos : 0 < p U' := lt_of_le_of_ne hp'_nonneg (Ne.symm hp0)
      have hp'_le : p U' ≤ p U :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr (hU_max U' hU')) hA_pos.le
      have hlog : Real.logb 2 (p U') ≤ Real.logb 2 (p U) :=
        (Real.logb_le_logb one_lt_two hp'_pos hp_pos).mpr hp'_le
      nlinarith
  have hupper : setEnt fstSet P S ≤ ∑ i ∈ S, binEntropyTwo (margProb 𝒜 i) := by
    have hle := setEnt_le_sum_singleton (P := P)
      (fun i ↦ aemeasurable_setCoord measurable_fstSet.aemeasurable i) S
    refine hle.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [uniformPairMeasure_real_mem_fstSet h𝒜 hℬ i]
  have hrpow : (2 : ℝ) ^ (- ∑ i ∈ S, binEntropyTwo (margProb 𝒜 i)) ≤ p U := by
    have hexp : -(∑ i ∈ S, binEntropyTwo (margProb 𝒜 i)) ≤ Real.logb 2 (p U) := by linarith
    calc (2 : ℝ) ^ (- ∑ i ∈ S, binEntropyTwo (margProb 𝒜 i))
        ≤ (2 : ℝ) ^ Real.logb 2 (p U) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
      _ = p U := Real.rpow_logb zero_lt_two (by norm_num) hp_pos
  have hdom_le : (#𝒜 : ℝ) * (2 : ℝ) ^ (- ∑ i ∈ S, binEntropyTwo (margProb 𝒜 i)) ≤
      (#(msvDomA 𝒜 S U) : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hrpow hA_pos.le
    rwa [show (#𝒜 : ℝ) * p U = (#(msvDomA 𝒜 S U) : ℝ) from
      mul_div_cancel₀ _ hA_pos.ne'] at hmul
  have hinj : Set.InjOn (msvPhi C) (msvDomA 𝒜 S U) := msvPhi_injOn hcan hB₀ hS
  have hcard_eq : #(msvFilterA 𝒜 C S U) = #(msvDomA 𝒜 S U) := by
    rw [msvFilterA_def, Finset.card_image_of_injOn hinj]
  have hAfilt_nonempty : (msvFilterA 𝒜 C S U).Nonempty :=
    Finset.card_pos.mp (hcard_eq.symm ▸ hU_pos)
  refine ⟨U, hU_sub, hAfilt_nonempty, msvFilterB_nonempty_of_mem hB₀ hS,
    isCancellativePair_msvFilter hcan C S U, ?_⟩
  rwa [hcard_eq]

/-- **Full Mond–Souza–Versteegen reduction** for a recovering pair `(𝒜, ℬ)` with fixed
`C ∈ 𝒜` and `B₀ ∈ ℬ` (`S = C \ B₀`): both `msvPhi C` and `msvPsi C` are injective for every
`U ⊆ S`, and there exists `U ⊆ S` making `(msvFilterA 𝒜 C S U, msvFilterB ℬ C S)` a nonempty
cancellative pair satisfying the entropy lower bound on `#(msvFilterA 𝒜 C S U)`. -/
theorem msv_reduction [DecidableEq α] {𝒜 ℬ : Finset (Finset α)}
    (h𝒜 : 𝒜.Nonempty) (hℬ : ℬ.Nonempty) (hrec : Finset.IsRecoveringPair 𝒜 ℬ)
    {C B₀ S : Finset α} (hC : C ∈ 𝒜) (hB₀ : B₀ ∈ ℬ) (hS : S = C \ B₀) :
    (∀ U ⊆ S, Set.InjOn (msvPhi C) (msvDomA 𝒜 S U)) ∧
      Set.InjOn (msvPsi C) (msvDomB ℬ C S) ∧
      ∃ U ⊆ S, (msvFilterA 𝒜 C S U).Nonempty ∧ (msvFilterB ℬ C S).Nonempty ∧
        Finset.IsCancellativePair (msvFilterA 𝒜 C S U) (msvFilterB ℬ C S) ∧
        (#𝒜 : ℝ) * (2 : ℝ) ^ (- ∑ i ∈ S, binEntropyTwo (margProb 𝒜 i)) ≤ #(msvFilterA 𝒜 C S U) :=
  ⟨fun _ _ ↦ msvPhi_injOn hrec.isCancellativePair hB₀ hS,
    msvPsi_injOn hrec.isCancellativePair hC,
    exists_subset_msvFilter h𝒜 hℬ hrec.isCancellativePair hB₀ hS⟩

end MSVReduction

/-! ### 2. Fang–Huang Bound and Direct Recovering-Pair Estimate -/

section DirectEstimate

/-- **Theorem 3.8 (, Fang–Huang bound)**: every cancellative pair `(𝒞, 𝒟)` of
families of subsets of a finite ground type `α` satisfies
`(#𝒞 : ℝ) * (#𝒟 : ℝ) ≤ (9 / 4 : ℝ) ^ Fintype.card α`. -/
theorem fangHuang_cancellative_bound {α : Type*} [Fintype α] [DecidableEq α]
    {𝒞 𝒟 : Finset (Finset α)} (hcan : Finset.IsCancellativePair 𝒞 𝒟) :
    (#𝒞 : ℝ) * (#𝒟 : ℝ) ≤ (9 / 4 : ℝ) ^ Fintype.card α :=
  hcan.card_mul_le_nine_div_four_pow

/-- Specialization of `fangHuang_cancellative_bound` to families on `Fin m`:
`(#𝒞 : ℝ) * (#𝒟 : ℝ) ≤ (9 / 4 : ℝ) ^ m`. -/
theorem fangHuang_cancellative_bound_fin {m : ℕ} {𝒞 𝒟 : Finset (Finset (Fin m))}
    (hcan : Finset.IsCancellativePair 𝒞 𝒟) :
    (#𝒞 : ℝ) * (#𝒟 : ℝ) ≤ (9 / 4 : ℝ) ^ m := by
  simpa only [Fintype.card_fin] using hcan.card_mul_le_nine_div_four_pow

private lemma uniformPairMeasure_real_diffZ_eq {α : Type*} [Finite α] [DecidableEq α]
    {𝒜 ℬ : Finset (Finset α)} (h𝒜 : 𝒜.Nonempty) (hℬ : ℬ.Nonempty) (S : Finset α) :
    (uniformPairMeasure h𝒜 hℬ).real {ω | diffZ ω = S} =
      (#((𝒜 ×ˢ ℬ).filter fun ω ↦ diffZ ω = S) : ℝ) / ((#𝒜 : ℝ) * (#ℬ : ℝ)) := by
  let _inst : Fintype α := Fintype.ofFinite α
  let P := uniformPairMeasure h𝒜 hℬ
  let s : Finset (Finset α × Finset α) := Finset.univ.filter fun ω ↦ diffZ ω = S
  have hs : ({ω : Finset α × Finset α | diffZ ω = S} : Set (Finset α × Finset α)) =
      (s : Set (Finset α × Finset α)) := by
    ext ω
    simp [s]
  have hsum : P.real {ω | diffZ ω = S} = ∑ ω ∈ s, P.real {ω} := by
    rw [hs, Measure.real, ← sum_measure_singleton, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top P _]
    rfl
  rw [hsum, Finset.sum_filter]
  have hterm : ∀ ω : Finset α × Finset α,
      (if diffZ ω = S then P.real {ω} else 0) =
        if ω ∈ (𝒜 ×ˢ ℬ).filter (fun ω ↦ diffZ ω = S) then
          ((#𝒜 : ℝ) * (#ℬ : ℝ))⁻¹ else 0 := fun ω ↦ by
    rw [uniformPairMeasure_real_singleton h𝒜 hℬ ω.1 ω.2]
    by_cases hmem : ω ∈ 𝒜 ×ˢ ℬ <;> by_cases hS : diffZ ω = S
    · rw [Finset.mem_product] at hmem
      simp [hmem.1, hmem.2, hS, mul_comm]
    · simp [hS, hmem]
    · rw [Finset.mem_product, not_and_or] at hmem
      rcases hmem with h1 | h2
      · simp [h1, hS, Finset.mem_product]
      · simp [h2, hS, Finset.mem_product]
    · simp [hS]
  simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
    div_eq_mul_inv]

private lemma sum_diffZ_prob_eq_one {α : Type*} [Fintype α] [DecidableEq α]
    {𝒜 ℬ : Finset (Finset α)} (h𝒜 : 𝒜.Nonempty) (hℬ : ℬ.Nonempty) :
    ∑ S : Finset α, (#((𝒜 ×ˢ ℬ).filter fun ω ↦ diffZ ω = S) : ℝ) /
      ((#𝒜 : ℝ) * (#ℬ : ℝ)) = 1 := by
  have hA_ne : (#𝒜 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h𝒜.card_ne_zero
  have hB_ne : (#ℬ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hℬ.card_ne_zero
  have hcard : ∑ S : Finset α, #((𝒜 ×ˢ ℬ).filter fun ω ↦ diffZ ω = S) = #(𝒜 ×ˢ ℬ) := by
    symm
    exact Finset.card_eq_sum_card_fiberwise fun _ _ ↦ Finset.mem_univ _
  rw [← Finset.sum_div]
  norm_cast
  rw [hcard, Finset.card_product]
  push_cast
  exact div_self (mul_ne_zero hA_ne hB_ne)

private lemma sum_fiberwise_fst_card {α : Type*} [Fintype α] [DecidableEq α]
    {𝒜 ℬ : Finset (Finset α)} (h𝒜 : 𝒜.Nonempty) (hℬ : ℬ.Nonempty)
    (hrec : Finset.IsRecoveringPair 𝒜 ℬ) :
    ∑ S : Finset α,
      (#((𝒜 ×ˢ ℬ).filter fun ω ↦ diffZ ω = S) : ℝ) / ((#𝒜 : ℝ) * (#ℬ : ℝ)) *
        (#(recoverLeft h𝒜 hℬ S) : ℝ) =
      ∑ i : α, margProb 𝒜 i := by
  have hB_ne : (#ℬ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hℬ.card_ne_zero
  have hstep : ∀ S : Finset α,
      (#((𝒜 ×ˢ ℬ).filter fun ω ↦ diffZ ω = S) : ℝ) / ((#𝒜 : ℝ) * (#ℬ : ℝ)) *
          (#(recoverLeft h𝒜 hℬ S) : ℝ) =
        ∑ ω ∈ (𝒜 ×ˢ ℬ).filter (fun ω ↦ diffZ ω = S),
          (#ω.1 : ℝ) / ((#𝒜 : ℝ) * (#ℬ : ℝ)) := fun S ↦ by
    have hcongr : ∑ ω ∈ (𝒜 ×ˢ ℬ).filter (fun ω ↦ diffZ ω = S),
          (#ω.1 : ℝ) / ((#𝒜 : ℝ) * (#ℬ : ℝ)) =
        ∑ _ω ∈ (𝒜 ×ˢ ℬ).filter (fun ω ↦ diffZ ω = S),
          (#(recoverLeft h𝒜 hℬ S) : ℝ) / ((#𝒜 : ℝ) * (#ℬ : ℝ)) := by
      refine Finset.sum_congr rfl fun ω hω ↦ ?_
      obtain ⟨hωmem, hωS⟩ := Finset.mem_filter.mp hω
      obtain ⟨hA, hB⟩ := Finset.mem_product.mp hωmem
      rw [diffZ_def] at hωS
      rw [← hωS, recoverLeft_sdiff h𝒜 hℬ hrec hA hB]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    ring
  simp_rw [hstep, Finset.sum_fiberwise (𝒜 ×ˢ ℬ) diffZ fun ω ↦ (#ω.1 : ℝ) / ((#𝒜 : ℝ) * (#ℬ : ℝ)),
    Finset.sum_product, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_div]
  rw [sum_margProb_eq h𝒜]
  field_simp [hB_ne]

private lemma card_filter_mem_add_card_filter_not_mem {α : Type*} [DecidableEq α]
    (ℬ : Finset (Finset α)) (i : α) :
    #(ℬ.filter (i ∈ ·)) + #(ℬ.filter (i ∉ ·)) = #ℬ := by
  have hdisj : Disjoint (ℬ.filter (i ∈ ·)) (ℬ.filter (i ∉ ·)) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hunion : ℬ.filter (i ∈ ·) ∪ ℬ.filter (i ∉ ·) = ℬ := by
    ext B
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

private lemma sum_fiberwise_sdiff_binEnt {α : Type*} [Fintype α] [DecidableEq α]
    {𝒜 ℬ : Finset (Finset α)} (h𝒜 : 𝒜.Nonempty) (hℬ : ℬ.Nonempty) :
    ∑ S : Finset α,
      (#((𝒜 ×ˢ ℬ).filter fun ω ↦ diffZ ω = S) : ℝ) / ((#𝒜 : ℝ) * (#ℬ : ℝ)) *
        ∑ i ∈ S, binEntropyTwo (margProb 𝒜 i) =
      ∑ i : α, margProb 𝒜 i * (1 - margProb ℬ i) * binEntropyTwo (margProb 𝒜 i) := by
  have hA_ne : (#𝒜 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h𝒜.card_ne_zero
  have hB_ne : (#ℬ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hℬ.card_ne_zero
  have hstep : ∀ S : Finset α,
      (#((𝒜 ×ˢ ℬ).filter fun ω ↦ diffZ ω = S) : ℝ) / ((#𝒜 : ℝ) * (#ℬ : ℝ)) *
          ∑ i ∈ S, binEntropyTwo (margProb 𝒜 i) =
        ∑ ω ∈ (𝒜 ×ˢ ℬ).filter (fun ω ↦ diffZ ω = S),
          (∑ i ∈ diffZ ω, binEntropyTwo (margProb 𝒜 i)) / ((#𝒜 : ℝ) * (#ℬ : ℝ)) := fun S ↦ by
    have hcongr : ∑ ω ∈ (𝒜 ×ˢ ℬ).filter (fun ω ↦ diffZ ω = S),
          (∑ i ∈ diffZ ω, binEntropyTwo (margProb 𝒜 i)) / ((#𝒜 : ℝ) * (#ℬ : ℝ)) =
        ∑ _ω ∈ (𝒜 ×ˢ ℬ).filter (fun ω ↦ diffZ ω = S),
          (∑ i ∈ S, binEntropyTwo (margProb 𝒜 i)) / ((#𝒜 : ℝ) * (#ℬ : ℝ)) := by
      refine Finset.sum_congr rfl fun ω hω ↦ ?_
      rw [(Finset.mem_filter.mp hω).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    ring
  simp_rw [hstep, Finset.sum_fiberwise (𝒜 ×ˢ ℬ) diffZ
    fun ω ↦ (∑ i ∈ diffZ ω, binEntropyTwo (margProb 𝒜 i)) / ((#𝒜 : ℝ) * (#ℬ : ℝ))]
  have hrewrite : ∀ ω : Finset α × Finset α,
      (∑ i ∈ diffZ ω, binEntropyTwo (margProb 𝒜 i)) / ((#𝒜 : ℝ) * (#ℬ : ℝ)) =
        ∑ i : α, if i ∈ diffZ ω then
          binEntropyTwo (margProb 𝒜 i) / ((#𝒜 : ℝ) * (#ℬ : ℝ)) else 0 := fun ω ↦ by
    rw [Finset.sum_div]
    have hite : ∑ i ∈ diffZ ω, binEntropyTwo (margProb 𝒜 i) / ((#𝒜 : ℝ) * (#ℬ : ℝ)) =
        ∑ i ∈ Finset.univ.filter (· ∈ diffZ ω),
          binEntropyTwo (margProb 𝒜 i) / ((#𝒜 : ℝ) * (#ℬ : ℝ)) := by
      congr 1
      ext i
      simp
    rw [hite, Finset.sum_filter]
  simp_rw [hrewrite]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfilter : ((𝒜 ×ˢ ℬ).filter fun ω ↦ i ∈ diffZ ω) =
      (𝒜.filter (i ∈ ·)) ×ˢ (ℬ.filter (i ∉ ·)) := by
    ext ⟨A, B⟩
    simp only [Finset.mem_filter, Finset.mem_product, diffZ_def, Finset.mem_sdiff]
    tauto
  rw [← Finset.sum_filter, hfilter, Finset.sum_const, Finset.card_product, nsmul_eq_mul]
  have hnot : (#(ℬ.filter (i ∉ ·)) : ℝ) = (#ℬ : ℝ) - (#(ℬ.filter (i ∈ ·)) : ℝ) := by
    have hpartR : (#(ℬ.filter (i ∈ ·)) : ℝ) + (#(ℬ.filter (i ∉ ·)) : ℝ) = (#ℬ : ℝ) := by
      exact_mod_cast card_filter_mem_add_card_filter_not_mem ℬ i
    linarith
  rw [Nat.cast_mul, hnot, margProb_def, margProb_def]
  field_simp [hA_ne, hB_ne]

/-- **Asymmetric left cancellative entropy bound**: for a nonempty recovering pair `(𝒜, ℬ)` on a
finite ground type `α`,
`log₂ (|𝒜| * |ℬ|) + log₂ |𝒜| ≤ (|α| - ∑ i, a_i) * log₂(9/4) + ∑ i, (p_i h(a_i) + h(p_i))`
where `a_i = margProb 𝒜 i` and `p_i = a_i (1 - margProb ℬ i)`. -/
theorem logb_card_mul_add_logb_card_left_le {α : Type*} [Fintype α] [DecidableEq α]
    {𝒜 ℬ : Finset (Finset α)} (h𝒜 : 𝒜.Nonempty) (hℬ : ℬ.Nonempty)
    (hrec : Finset.IsRecoveringPair 𝒜 ℬ) :
    Real.logb 2 ((#𝒜 : ℝ) * (#ℬ : ℝ)) + Real.logb 2 (#𝒜 : ℝ) ≤
      (Fintype.card α - ∑ i : α, margProb 𝒜 i) * fhLog +
        ∑ i : α, (margProb 𝒜 i * (1 - margProb ℬ i) * binEntropyTwo (margProb 𝒜 i) +
          binEntropyTwo (margProb 𝒜 i * (1 - margProb ℬ i))) := by
  let P := uniformPairMeasure h𝒜 hℬ
  let pS : Finset α → ℝ := fun S ↦
    (#((𝒜 ×ˢ ℬ).filter fun ω ↦ diffZ ω = S) : ℝ) / ((#𝒜 : ℝ) * (#ℬ : ℝ))
  have hA_pos : (0 : ℝ) < (#𝒜 : ℝ) := Nat.cast_pos.mpr h𝒜.card_pos
  have hB_pos : (0 : ℝ) < (#ℬ : ℝ) := Nat.cast_pos.mpr hℬ.card_pos
  have hT_pos : (0 : ℝ) < (#𝒜 : ℝ) * (#ℬ : ℝ) := mul_pos hA_pos hB_pos
  have hpt : ∀ S : Finset α,
      pS S * (Real.logb 2 ((#𝒜 : ℝ) * (#ℬ : ℝ)) + Real.logb 2 (#𝒜 : ℝ) -
          ((Fintype.card α : ℝ) - (#(recoverLeft h𝒜 hℬ S) : ℝ)) * fhLog -
          ∑ i ∈ S, binEntropyTwo (margProb 𝒜 i)) ≤
        -(pS S) * Real.logb 2 (pS S) := fun S ↦ by
    by_cases hp0 : pS S = 0
    · simp [hp0]
    · have hp_nonneg : 0 ≤ pS S := div_nonneg (Nat.cast_nonneg _) hT_pos.le
      have hp_pos : 0 < pS S := lt_of_le_of_ne hp_nonneg (Ne.symm hp0)
      have hcard_pos : 0 < #((𝒜 ×ˢ ℬ).filter fun ω ↦ diffZ ω = S) := by
        by_contra hle
        have hzero : #((𝒜 ×ˢ ℬ).filter fun ω ↦ diffZ ω = S) = 0 := Nat.eq_zero_of_not_pos hle
        apply hp0
        dsimp [pS]
        rw [hzero, Nat.cast_zero, zero_div]
      obtain ⟨⟨C, B₀⟩, hmem⟩ := Finset.card_pos.mp hcard_pos
      obtain ⟨hCB_mem, hCB_S⟩ := Finset.mem_filter.mp hmem
      obtain ⟨hC, hB₀⟩ := Finset.mem_product.mp hCB_mem
      rw [diffZ_apply] at hCB_S
      have hrecL : recoverLeft h𝒜 hℬ S = C := by
        rw [← hCB_S]
        exact recoverLeft_sdiff h𝒜 hℬ hrec hC hB₀
      have hfib_eq : #((𝒜 ×ˢ ℬ).filter fun ω ↦ diffZ ω = S) = #(msvFilterB ℬ C S) := by
        let f : Finset α → Finset α × Finset α := fun B' ↦ (C, B')
        have hfinj : Function.Injective f := fun _ _ h ↦ (Prod.ext_iff.mp h).2
        have himg : (𝒜 ×ˢ ℬ).filter (fun ω ↦ diffZ ω = S) =
            (msvDomB ℬ C S).image f := by
          ext ⟨A', B'⟩
          simp only [Finset.mem_filter, Finset.mem_product, diffZ_apply, Finset.mem_image,
            mem_msvDomB, f]
          constructor
          · rintro ⟨⟨hA', hB'⟩, hAB⟩
            have hAC : A' = C := hrec.1 hA' hC hB' hB₀ (hAB.trans hCB_S.symm)
            subst hAC
            exact ⟨B', ⟨hB', hAB⟩, rfl⟩
          · rintro ⟨B'', ⟨hB'', hCB''⟩, hEq⟩
            obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hEq
            exact ⟨⟨hC, hB''⟩, hCB''⟩
        rw [himg, Finset.card_image_of_injective _ hfinj, msvFilterB_def,
          Finset.card_image_of_injOn (msvPsi_injOn hrec.isCancellativePair hC)]
      obtain ⟨U, _, hFA_ne, hFB_ne, hcan_filt, hFA_lb⟩ :=
        exists_subset_msvFilter h𝒜 hℬ hrec.isCancellativePair hB₀ hCB_S.symm
      have hFH := hcan_filt.card_mul_le_nine_div_four_pow_of_subset
        (fun _ h ↦ subset_compl_of_mem_msvFilterA h)
        (fun _ h ↦ subset_compl_of_mem_msvFilterB h)
      have hFA_pos : (0 : ℝ) < (#(msvFilterA 𝒜 C S U) : ℝ) := Nat.cast_pos.mpr hFA_ne.card_pos
      have hFB_pos : (0 : ℝ) < (#(msvFilterB ℬ C S) : ℝ) := Nat.cast_pos.mpr hFB_ne.card_pos
      have hpS_eq : pS S = (#(msvFilterB ℬ C S) : ℝ) / ((#𝒜 : ℝ) * (#ℬ : ℝ)) := by
        simp [pS, hfib_eq]
      have hlog_pS : Real.logb 2 (pS S) =
          Real.logb 2 (#(msvFilterB ℬ C S) : ℝ) - Real.logb 2 ((#𝒜 : ℝ) * (#ℬ : ℝ)) := by
        rw [hpS_eq, Real.logb_div hFB_pos.ne' hT_pos.ne']
      have hlog_FH :
          Real.logb 2 (#(msvFilterA 𝒜 C S U) : ℝ) + Real.logb 2 (#(msvFilterB ℬ C S) : ℝ) ≤
          ((Fintype.card α : ℝ) - (#C : ℝ)) * fhLog := by
        have h94_pos : (0 : ℝ) < (9 / 4 : ℝ) ^ #Cᶜ := by positivity
        have hle := (Real.logb_le_logb one_lt_two (mul_pos hFA_pos hFB_pos) h94_pos).mpr hFH
        rw [Real.logb_mul hFA_pos.ne' hFB_pos.ne', Real.logb_pow, Finset.card_compl,
          Nat.cast_sub (Finset.card_le_univ C)] at hle
        exact hle.trans_eq (by rw [fhLog_def])
      have hlog_lb : Real.logb 2 (#𝒜 : ℝ) - ∑ i ∈ S, binEntropyTwo (margProb 𝒜 i) ≤
          Real.logb 2 (#(msvFilterA 𝒜 C S U) : ℝ) := by
        have hrhs_pos :
            (0 : ℝ) < (#𝒜 : ℝ) * (2 : ℝ) ^ (-∑ i ∈ S, binEntropyTwo (margProb 𝒜 i)) := by
          positivity
        have hle := (Real.logb_le_logb one_lt_two hrhs_pos hFA_pos).mpr hFA_lb
        rw [Real.logb_mul hA_pos.ne' (Real.rpow_pos_of_pos zero_lt_two _).ne',
          Real.logb_rpow zero_lt_two (by norm_num)] at hle
        linarith
      have hlog_bound : Real.logb 2 (pS S) ≤
          ((Fintype.card α : ℝ) - (#C : ℝ)) * fhLog - Real.logb 2 (#𝒜 : ℝ) +
            ∑ i ∈ S, binEntropyTwo (margProb 𝒜 i) - Real.logb 2 ((#𝒜 : ℝ) * (#ℬ : ℝ)) := by
        linarith
      have hmul := mul_le_mul_of_nonneg_left hlog_bound hp_nonneg
      rw [hrecL]
      linarith
  have hent_lower :
      Real.logb 2 ((#𝒜 : ℝ) * (#ℬ : ℝ)) + Real.logb 2 (#𝒜 : ℝ) -
          ((Fintype.card α : ℝ) - ∑ i : α, margProb 𝒜 i) * fhLog -
          ∑ i : α, margProb 𝒜 i * (1 - margProb ℬ i) * binEntropyTwo (margProb 𝒜 i) ≤
        shannonEntropyRVTwo diffZ P := by
    have hsum_pt := Finset.sum_le_sum fun S (_ : S ∈ Finset.univ) ↦ hpt S
    have hLHS : ∑ S : Finset α,
          pS S * (Real.logb 2 ((#𝒜 : ℝ) * (#ℬ : ℝ)) + Real.logb 2 (#𝒜 : ℝ) -
            ((Fintype.card α : ℝ) - (#(recoverLeft h𝒜 hℬ S) : ℝ)) * fhLog -
            ∑ i ∈ S, binEntropyTwo (margProb 𝒜 i)) =
        Real.logb 2 ((#𝒜 : ℝ) * (#ℬ : ℝ)) + Real.logb 2 (#𝒜 : ℝ) -
          ((Fintype.card α : ℝ) - ∑ i : α, margProb 𝒜 i) * fhLog -
          ∑ i : α, margProb 𝒜 i * (1 - margProb ℬ i) * binEntropyTwo (margProb 𝒜 i) := by
      have hexp : ∀ S : Finset α,
          pS S * (Real.logb 2 ((#𝒜 : ℝ) * (#ℬ : ℝ)) + Real.logb 2 (#𝒜 : ℝ) -
              ((Fintype.card α : ℝ) - (#(recoverLeft h𝒜 hℬ S) : ℝ)) * fhLog -
              ∑ i ∈ S, binEntropyTwo (margProb 𝒜 i)) =
            pS S * (Real.logb 2 ((#𝒜 : ℝ) * (#ℬ : ℝ)) + Real.logb 2 (#𝒜 : ℝ) -
              (Fintype.card α : ℝ) * fhLog) +
              (pS S * (#(recoverLeft h𝒜 hℬ S) : ℝ)) * fhLog -
              pS S * ∑ i ∈ S, binEntropyTwo (margProb 𝒜 i) := fun S ↦ by ring
      simp_rw [hexp]
      dsimp only [pS]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
        sum_diffZ_prob_eq_one h𝒜 hℬ, one_mul, sum_fiberwise_fst_card h𝒜 hℬ hrec,
        sum_fiberwise_sdiff_binEnt h𝒜 hℬ]
      ring
    have hRHS : ∑ S : Finset α, -(pS S) * Real.logb 2 (pS S) = shannonEntropyRVTwo diffZ P := by
      rw [shannonEntropyRVTwo_eq_sum measurable_diffZ.aemeasurable]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [uniformPairMeasure_real_diffZ_eq h𝒜 hℬ S]
    linarith
  have hent_upper : shannonEntropyRVTwo diffZ P ≤
      ∑ i : α, binEntropyTwo (margProb 𝒜 i * (1 - margProb ℬ i)) := by
    rw [← setEnt_univ_eq_shannonEntropyRVTwo_finset measurable_diffZ.aemeasurable]
    have hsub := setEnt_le_sum_singleton (P := P)
      (fun i ↦ aemeasurable_setCoord measurable_diffZ.aemeasurable i) Finset.univ
    refine hsub.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [uniformPairMeasure_real_mem_diffZ h𝒜 hℬ i]
  have hcomb :
      Real.logb 2 ((#𝒜 : ℝ) * (#ℬ : ℝ)) + Real.logb 2 (#𝒜 : ℝ) -
          ((Fintype.card α : ℝ) - ∑ i : α, margProb 𝒜 i) * fhLog -
          ∑ i : α, margProb 𝒜 i * (1 - margProb ℬ i) * binEntropyTwo (margProb 𝒜 i) ≤
        ∑ i : α, binEntropyTwo (margProb 𝒜 i * (1 - margProb ℬ i)) := hent_lower.trans hent_upper
  rw [Finset.sum_add_distrib]
  linarith

/-- **Asymmetric right cancellative entropy bound**: for a nonempty recovering pair `(𝒜, ℬ)` on a
finite ground type `α`,
`log₂ (|𝒜| * |ℬ|) + log₂ |ℬ| ≤ (|α| - ∑ i, b_i) * log₂(9/4) + ∑ i, (q_i h(b_i) + h(q_i))`
where `b_i = margProb ℬ i` and `q_i = b_i (1 - margProb 𝒜 i)`. -/
theorem logb_card_mul_add_logb_card_right_le {α : Type*} [Fintype α] [DecidableEq α]
    {𝒜 ℬ : Finset (Finset α)} (h𝒜 : 𝒜.Nonempty) (hℬ : ℬ.Nonempty)
    (hrec : Finset.IsRecoveringPair 𝒜 ℬ) :
    Real.logb 2 ((#𝒜 : ℝ) * (#ℬ : ℝ)) + Real.logb 2 (#ℬ : ℝ) ≤
      (Fintype.card α - ∑ i : α, margProb ℬ i) * fhLog +
        ∑ i : α, (margProb ℬ i * (1 - margProb 𝒜 i) * binEntropyTwo (margProb ℬ i) +
          binEntropyTwo (margProb ℬ i * (1 - margProb 𝒜 i))) := by
  simpa only [mul_comm (#ℬ : ℝ) (#𝒜 : ℝ)] using
    logb_card_mul_add_logb_card_left_le hℬ h𝒜 hrec.symm

/-- **Direct cancellative-pair entropy inequality** for a nonempty recovering pair `(𝒜, ℬ)` on a
finite ground type `α`:
`3 log₂(|𝒜| |ℬ|) ≤ ∑ i, (F(a_i, b_i) + log₂(9/4) (2 - a_i - b_i))`. -/
theorem three_mul_logb_card_mul_le_sum_fDirect {α : Type*} [Fintype α] [DecidableEq α]
    {𝒜 ℬ : Finset (Finset α)} (h𝒜 : 𝒜.Nonempty) (hℬ : ℬ.Nonempty)
    (hrec : Finset.IsRecoveringPair 𝒜 ℬ) :
    3 * Real.logb 2 ((#𝒜 : ℝ) * (#ℬ : ℝ)) ≤
      ∑ i : α, (fDirect (margProb 𝒜 i) (margProb ℬ i) +
        fhLog * (2 - margProb 𝒜 i - margProb ℬ i)) := by
  have hA_ne : (#𝒜 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h𝒜.card_ne_zero
  have hB_ne : (#ℬ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hℬ.card_ne_zero
  have hL := logb_card_mul_add_logb_card_left_le h𝒜 hℬ hrec
  have hR := logb_card_mul_add_logb_card_right_le h𝒜 hℬ hrec
  have hLHS : (Real.logb 2 ((#𝒜 : ℝ) * (#ℬ : ℝ)) + Real.logb 2 (#𝒜 : ℝ)) +
      (Real.logb 2 ((#𝒜 : ℝ) * (#ℬ : ℝ)) + Real.logb 2 (#ℬ : ℝ)) =
        3 * Real.logb 2 ((#𝒜 : ℝ) * (#ℬ : ℝ)) := by
    have hsplit : (Real.logb 2 ((#𝒜 : ℝ) * (#ℬ : ℝ)) + Real.logb 2 (#𝒜 : ℝ)) +
        (Real.logb 2 ((#𝒜 : ℝ) * (#ℬ : ℝ)) + Real.logb 2 (#ℬ : ℝ)) =
        2 * Real.logb 2 ((#𝒜 : ℝ) * (#ℬ : ℝ)) +
          (Real.logb 2 (#𝒜 : ℝ) + Real.logb 2 (#ℬ : ℝ)) := by ring
    rw [hsplit, ← Real.logb_mul hA_ne hB_ne]
    ring
  have hsum_two :
      (Fintype.card α - ∑ i : α, margProb 𝒜 i) * fhLog +
          (Fintype.card α - ∑ i : α, margProb ℬ i) * fhLog =
        ∑ i : α, fhLog * (2 - margProb 𝒜 i - margProb ℬ i) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum]
    ring
  have hRHS :
      ((Fintype.card α - ∑ i : α, margProb 𝒜 i) * fhLog +
          ∑ i : α, (margProb 𝒜 i * (1 - margProb ℬ i) * binEntropyTwo (margProb 𝒜 i) +
            binEntropyTwo (margProb 𝒜 i * (1 - margProb ℬ i)))) +
        ((Fintype.card α - ∑ i : α, margProb ℬ i) * fhLog +
          ∑ i : α, (margProb ℬ i * (1 - margProb 𝒜 i) * binEntropyTwo (margProb ℬ i) +
            binEntropyTwo (margProb ℬ i * (1 - margProb 𝒜 i)))) =
      ∑ i : α, (fDirect (margProb 𝒜 i) (margProb ℬ i) +
        fhLog * (2 - margProb 𝒜 i - margProb ℬ i)) := by
    calc _ = ((Fintype.card α - ∑ i : α, margProb 𝒜 i) * fhLog +
              (Fintype.card α - ∑ i : α, margProb ℬ i) * fhLog) +
            (∑ i : α, (margProb 𝒜 i * (1 - margProb ℬ i) * binEntropyTwo (margProb 𝒜 i) +
              binEntropyTwo (margProb 𝒜 i * (1 - margProb ℬ i))) +
             ∑ i : α, (margProb ℬ i * (1 - margProb 𝒜 i) * binEntropyTwo (margProb ℬ i) +
              binEntropyTwo (margProb ℬ i * (1 - margProb 𝒜 i)))) := by ring
      _ = ∑ i : α, fhLog * (2 - margProb 𝒜 i - margProb ℬ i) +
            ∑ i : α, fDirect (margProb 𝒜 i) (margProb ℬ i) := by
          rw [hsum_two, ← Finset.sum_add_distrib]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [fDirect_def]
          ring
      _ = ∑ i : α, (fDirect (margProb 𝒜 i) (margProb ℬ i) +
            fhLog * (2 - margProb 𝒜 i - margProb ℬ i)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

/-- **Global normalized cancellative-pair bound**: for every nonempty recovering pair `(𝒜, ℬ)` on
a finite ground type `α`, `log₂ (|𝒜| * |ℬ|) ≤ ∑ i, Q(a_i, b_i)`. -/
theorem logb_card_mul_le_sum_qBound {α : Type*} [Fintype α] [DecidableEq α]
    {𝒜 ℬ : Finset (Finset α)} (h𝒜 : 𝒜.Nonempty) (hℬ : ℬ.Nonempty)
    (hrec : Finset.IsRecoveringPair 𝒜 ℬ) :
    Real.logb 2 ((#𝒜 : ℝ) * (#ℬ : ℝ)) ≤ ∑ i : α, qBound (margProb 𝒜 i) (margProb ℬ i) := by
  have h := three_mul_logb_card_mul_le_sum_fDirect h𝒜 hℬ hrec
  have hsum : ∑ i : α, qBound (margProb 𝒜 i) (margProb ℬ i) =
      (∑ i : α, (fDirect (margProb 𝒜 i) (margProb ℬ i) +
        fhLog * (2 - margProb 𝒜 i - margProb ℬ i))) / 3 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [qBound_def]
    ring
  linarith

end DirectEstimate

/-! ### 3. Minimal-Counterexample Coordinate Marginal Domain -/

section MarginalDomain

/-- Any pair `(𝒜, ℬ)` of families on `Fin n` with `rho ^ n < #𝒜 * #ℬ` satisfies `1 ≤ n`. -/
theorem one_le_dim_of_pow_lt_card_mul {rho : ℝ} {n : ℕ}
    {𝒜 ℬ : Finset (Finset (Fin n))} (hgt : rho ^ n < (#𝒜 : ℝ) * (#ℬ : ℝ)) :
    1 ≤ n := by
  by_contra hn
  have hn0 : n = 0 := by omega
  subst hn0
  have hle1 : ∀ ℱ : Finset (Finset (Fin 0)), (#ℱ : ℝ) ≤ 1 := fun ℱ ↦ by
    have hcard : #ℱ ≤ 1 := by
      calc #ℱ ≤ #(Finset.univ : Finset (Finset (Fin 0))) := Finset.card_le_univ ℱ
        _ = 2 ^ 0 := by rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
        _ = 1 := by norm_num
    exact_mod_cast hcard
  have hprod1 : (#𝒜 : ℝ) * (#ℬ : ℝ) ≤ 1 := by
    nlinarith [hle1 𝒜, hle1 ℬ, (Nat.cast_nonneg #ℬ : (0 : ℝ) ≤ #ℬ)]
  rw [pow_zero] at hgt
  linarith

private def deleteCoord {m : ℕ} (i : Fin (m + 1)) (A : Finset (Fin (m + 1))) : Finset (Fin m) :=
  Finset.univ.filter fun j : Fin m ↦ i.succAbove j ∈ A

private lemma mem_deleteCoord {m : ℕ} {i : Fin (m + 1)} {A : Finset (Fin (m + 1))} {j : Fin m} :
    j ∈ deleteCoord i A ↔ i.succAbove j ∈ A := by
  simp [deleteCoord]

private lemma deleteCoord_sdiff {m : ℕ} (i : Fin (m + 1)) (A B : Finset (Fin (m + 1))) :
    deleteCoord i (A \ B) = deleteCoord i A \ deleteCoord i B := by
  ext j
  simp [mem_deleteCoord]

private lemma deleteCoord_injOn {m : ℕ} (i : Fin (m + 1))
    (𝒜 : Finset (Finset (Fin (m + 1)))) (s : Bool) :
    Set.InjOn (deleteCoord i) (𝒜.filter fun A ↦ decide (i ∈ A) = s) := by
  intro A₁ hA₁ A₂ hA₂ hEq
  rw [Finset.mem_coe, Finset.mem_filter] at hA₁ hA₂
  ext k
  by_cases hki : k = i
  · subst hki
    have hd : decide (k ∈ A₁) = decide (k ∈ A₂) := hA₁.2.trans hA₂.2.symm
    exact decide_eq_decide.mp hd
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
    have hmem := Finset.ext_iff.mp hEq j
    simpa only [mem_deleteCoord] using hmem

private lemma isRecoveringPair_deleteCoord {m : ℕ} (i : Fin (m + 1))
    {𝒜 ℬ : Finset (Finset (Fin (m + 1)))} (hrec : Finset.IsRecoveringPair 𝒜 ℬ) (s t : Bool) :
    Finset.IsRecoveringPair
      ((𝒜.filter fun A ↦ decide (i ∈ A) = s).image (deleteCoord i))
      ((ℬ.filter fun B ↦ decide (i ∈ B) = t).image (deleteCoord i)) := by
  rw [Finset.isRecoveringPair_iff]
  simp only [Finset.mem_image, Finset.mem_filter]
  refine ⟨?_, ?_⟩
  · rintro _ _ ⟨A₁, ⟨hA₁, hA₁i⟩, rfl⟩ ⟨A₂, ⟨hA₂, hA₂i⟩, rfl⟩
      _ _ ⟨B₁, ⟨hB₁, hB₁i⟩, rfl⟩ ⟨B₂, ⟨hB₂, hB₂i⟩, rfl⟩ hEq
    rw [← deleteCoord_sdiff, ← deleteCoord_sdiff] at hEq
    have hDiff : A₁ \ B₁ = A₂ \ B₂ := by
      ext k
      by_cases hki : k = i
      · subst hki
        have hdA : decide (k ∈ A₁) = decide (k ∈ A₂) := hA₁i.trans hA₂i.symm
        have hdB : decide (k ∈ B₁) = decide (k ∈ B₂) := hB₁i.trans hB₂i.symm
        simp only [Finset.mem_sdiff]
        rw [decide_eq_decide.mp hdA, decide_eq_decide.mp hdB]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
        have hmem := Finset.ext_iff.mp hEq j
        simpa only [mem_deleteCoord] using hmem
    rw [hrec.1 hA₁ hA₂ hB₁ hB₂ hDiff]
  · rintro _ _ ⟨A₁, ⟨hA₁, hA₁i⟩, rfl⟩ ⟨A₂, ⟨hA₂, hA₂i⟩, rfl⟩
      _ _ ⟨B₁, ⟨hB₁, hB₁i⟩, rfl⟩ ⟨B₂, ⟨hB₂, hB₂i⟩, rfl⟩ hEq
    rw [← deleteCoord_sdiff, ← deleteCoord_sdiff] at hEq
    have hDiff : B₁ \ A₁ = B₂ \ A₂ := by
      ext k
      by_cases hki : k = i
      · subst hki
        have hdA : decide (k ∈ A₁) = decide (k ∈ A₂) := hA₁i.trans hA₂i.symm
        have hdB : decide (k ∈ B₁) = decide (k ∈ B₂) := hB₁i.trans hB₂i.symm
        simp only [Finset.mem_sdiff]
        rw [decide_eq_decide.mp hdA, decide_eq_decide.mp hdB]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
        have hmem := Finset.ext_iff.mp hEq j
        simpa only [mem_deleteCoord] using hmem
    rw [hrec.2 hA₁ hA₂ hB₁ hB₂ hDiff]

private lemma card_filter_decide_true_div {β : Type*} [DecidableEq β]
    (𝒜 : Finset (Finset β)) (i : β) :
    (#(𝒜.filter fun A ↦ decide (i ∈ A) = true) : ℝ) / (#𝒜 : ℝ) = margProb 𝒜 i := by
  rw [margProb_def]
  simp only [decide_eq_true_eq]

private lemma card_filter_decide_false_div {β : Type*} [DecidableEq β]
    {𝒜 : Finset (Finset β)} (h𝒜 : 𝒜.Nonempty) (i : β) :
    (#(𝒜.filter fun A ↦ decide (i ∈ A) = false) : ℝ) / (#𝒜 : ℝ) = 1 - margProb 𝒜 i := by
  have hA_ne : (#𝒜 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h𝒜.card_ne_zero
  have hflt : 𝒜.filter (fun A ↦ decide (i ∈ A) = false) = 𝒜.filter (i ∉ ·) := by
    ext A
    simp
  have hpartR : (#(𝒜.filter (i ∈ ·)) : ℝ) + (#(𝒜.filter (i ∉ ·)) : ℝ) = (#𝒜 : ℝ) := by
    exact_mod_cast card_filter_mem_add_card_filter_not_mem 𝒜 i
  rw [hflt, margProb_def]
  field_simp [hA_ne]
  linarith

/-- **Strict coordinate marginal product bound for a minimal counterexample**: if `ρ > 1` and
`(𝒜, ℬ)` is a nonempty recovering pair on `Fin n` with `|𝒜| |ℬ| > ρ ^ n` such that every
nonempty recovering pair `(𝒞, 𝒟)` on `Fin m` with `m < n` satisfies `|𝒞| |𝒟| ≤ ρ ^ m`, then
for every `i : Fin n`, `max(a_i, 1 - a_i) * max(b_i, 1 - b_i) < ρ⁻¹`. -/
theorem max_margProb_mul_lt_inv_of_minimal_counterexample
    {rho : ℝ} (hrho : 1 < rho) {n : ℕ} {𝒜 ℬ : Finset (Finset (Fin n))}
    (h𝒜 : 𝒜.Nonempty) (hℬ : ℬ.Nonempty) (hrec : Finset.IsRecoveringPair 𝒜 ℬ)
    (hgt : rho ^ n < (#𝒜 : ℝ) * (#ℬ : ℝ))
    (hmin : ∀ m < n, ∀ 𝒞 𝒟 : Finset (Finset (Fin m)), 𝒞.Nonempty → 𝒟.Nonempty →
      Finset.IsRecoveringPair 𝒞 𝒟 → (#𝒞 : ℝ) * (#𝒟 : ℝ) ≤ rho ^ m)
    (i : Fin n) :
    max (margProb 𝒜 i) (1 - margProb 𝒜 i) * max (margProb ℬ i) (1 - margProb ℬ i) < rho⁻¹ := by
  have hn_pos : 0 < n := one_le_dim_of_pow_lt_card_mul hgt
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
  have hrho_pos : 0 < rho := lt_trans zero_lt_one hrho
  have hA_pos : (0 : ℝ) < (#𝒜 : ℝ) := Nat.cast_pos.mpr h𝒜.card_pos
  have hB_pos : (0 : ℝ) < (#ℬ : ℝ) := Nat.cast_pos.mpr hℬ.card_pos
  have hT_pos : (0 : ℝ) < (#𝒜 : ℝ) * (#ℬ : ℝ) := mul_pos hA_pos hB_pos
  let pA : Bool → ℝ := fun s ↦ (#(𝒜.filter fun A ↦ decide (i ∈ A) = s) : ℝ) / (#𝒜 : ℝ)
  let pB : Bool → ℝ := fun t ↦ (#(ℬ.filter fun B ↦ decide (i ∈ B) = t) : ℝ) / (#ℬ : ℝ)
  have hp_lt : ∀ s t : Bool, pA s * pB t < rho⁻¹ := fun s t ↦ by
    let 𝒜s := 𝒜.filter fun A ↦ decide (i ∈ A) = s
    let ℬt := ℬ.filter fun B ↦ decide (i ∈ B) = t
    by_cases hAs : 𝒜s.Nonempty
    · by_cases hBt : ℬt.Nonempty
      · let 𝒞 := 𝒜s.image (deleteCoord i)
        let 𝒟 := ℬt.image (deleteCoord i)
        have h𝒞_ne : 𝒞.Nonempty := hAs.image (deleteCoord i)
        have h𝒟_ne : 𝒟.Nonempty := hBt.image (deleteCoord i)
        have hrec_cd : Finset.IsRecoveringPair 𝒞 𝒟 :=
          isRecoveringPair_deleteCoord i hrec s t
        have hbound := hmin m (Nat.lt_succ_self m) 𝒞 𝒟 h𝒞_ne h𝒟_ne hrec_cd
        have hcardC : #𝒞 = #𝒜s := Finset.card_image_of_injOn (deleteCoord_injOn i 𝒜 s)
        have hcardD : #𝒟 = #ℬt := Finset.card_image_of_injOn (deleteCoord_injOn i ℬ t)
        rw [hcardC, hcardD] at hbound
        have hlt_pow : rho ^ m < ((#𝒜 : ℝ) * (#ℬ : ℝ)) * rho⁻¹ := by
          have hpow : rho ^ (m + 1) = rho ^ m * rho := pow_succ rho m
          rw [hpow] at hgt
          exact (lt_mul_inv_iff₀ hrho_pos).mpr hgt
        have hprod_lt : (#𝒜s : ℝ) * (#ℬt : ℝ) < ((#𝒜 : ℝ) * (#ℬ : ℝ)) * rho⁻¹ :=
          hbound.trans_lt hlt_pow
        have hdiv : ((#𝒜s : ℝ) * (#ℬt : ℝ)) / ((#𝒜 : ℝ) * (#ℬ : ℝ)) < rho⁻¹ :=
          (div_lt_iff₀ hT_pos).mpr (by simpa only [mul_comm rho⁻¹] using hprod_lt)
        simpa only [pA, pB, 𝒜s, ℬt, div_mul_div_comm] using hdiv
      · have hB0 : #ℬt = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hBt)
        have hpB0 : pB t = 0 := by simp [pB, ℬt, hB0]
        rw [hpB0, mul_zero]
        exact inv_pos.mpr hrho_pos
    · have hA0 : #𝒜s = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hAs)
      have hpA0 : pA s = 0 := by simp [pA, 𝒜s, hA0]
      rw [hpA0, zero_mul]
      exact inv_pos.mpr hrho_pos
  have hpAt : pA true = margProb 𝒜 i := card_filter_decide_true_div 𝒜 i
  have hpAf : pA false = 1 - margProb 𝒜 i := card_filter_decide_false_div h𝒜 i
  have hpBt : pB true = margProb ℬ i := card_filter_decide_true_div ℬ i
  have hpBf : pB false = 1 - margProb ℬ i := card_filter_decide_false_div hℬ i
  have hmax : max (pA true) (pA false) * max (pB true) (pB false) < rho⁻¹ := by
    rcases le_total (pA true) (pA false) with hA | hA <;>
      rcases le_total (pB true) (pB false) with hB | hB
    · rw [max_eq_right hA, max_eq_right hB]; exact hp_lt false false
    · rw [max_eq_right hA, max_eq_left hB]; exact hp_lt false true
    · rw [max_eq_left hA, max_eq_right hB]; exact hp_lt true false
    · rw [max_eq_left hA, max_eq_left hB]; exact hp_lt true true
  rwa [hpAt, hpAf, hpBt, hpBf] at hmax

/-- **Coordinate marginal domain containment for a minimal counterexample**: under the hypotheses
of `max_margProb_mul_lt_inv_of_minimal_counterexample`, `(margProb 𝒜 i, margProb ℬ i) ∈
marginalDomain rho` for every coordinate `i : Fin n`. -/
theorem margProb_mem_marginalDomain_of_minimal_counterexample
    {rho : ℝ} (hrho : 1 < rho) {n : ℕ} {𝒜 ℬ : Finset (Finset (Fin n))}
    (h𝒜 : 𝒜.Nonempty) (hℬ : ℬ.Nonempty) (hrec : Finset.IsRecoveringPair 𝒜 ℬ)
    (hgt : rho ^ n < (#𝒜 : ℝ) * (#ℬ : ℝ))
    (hmin : ∀ m < n, ∀ 𝒞 𝒟 : Finset (Finset (Fin m)), 𝒞.Nonempty → 𝒟.Nonempty →
      Finset.IsRecoveringPair 𝒞 𝒟 → (#𝒞 : ℝ) * (#𝒟 : ℝ) ≤ rho ^ m)
    (i : Fin n) :
    (margProb 𝒜 i, margProb ℬ i) ∈ marginalDomain rho :=
  mem_marginalDomain.mpr ⟨margProb_mem_Icc h𝒜 i, margProb_mem_Icc hℬ i,
    (max_margProb_mul_lt_inv_of_minimal_counterexample hrho h𝒜 hℬ hrec hgt hmin i).le⟩

end MarginalDomain

end Papers.arxiv_2610_03851

end
