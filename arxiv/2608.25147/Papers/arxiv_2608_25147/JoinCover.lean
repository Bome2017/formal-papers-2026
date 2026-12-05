module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Chenxiao Tian, "Frankl's Union-Closed Sets Conjecture: Height Four and Structural Reductions
at Height Five", arXiv:2608.25147, https://arxiv.org/abs/2608.25147. Original paper copyright
(c) 2026 Chenxiao Tian, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2608_25147.CoatomsTrace

import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.FinCases

/-!
# Section 7.1: Join-Irreducibles, Critical Join-Cover Bounds, and Boolean Fibers

This module formalizes the opening of Section 7 and Section 7.1 of Chenxiao Tian's preprint
(`arXiv:2608.25147`), together with the shared Boolean-fiber API used for both five-covers
and nonfull four-covers:
- join-irreducible members `𝔍(ℱ)`, representation of every member as the union of join-irreducibles
  below it, and preservation of union-closure under deleting subsets of `𝔍(ℱ)`;
- critical join-covers, minimal critical join-covers, and the critical join-cover number
  `ρ_c(ℱ)` (Definition 7.1);
- the a priori bounds `3 ≤ ρ_c(ℱ) ≤ 5`, together with `#ℬ ≤ 4` whenever `⋃ ℬ ≠ U`
  (Proposition 7.2);
- the Boolean-fiber API (`coverSpan`, `privSupport`, `boolFiber`) proved uniformly for arbitrary
  chain-height bounds `familyHeight 𝒜 ≤ s` and instantiated for both `s = 5` (Lemma 7.4) and
  `s = 4` (`V ≠ U`, supporting Theorem 7.8);
- the nonprivate coordinate set `R₀ = U \ X`, coatom tops `S_{[5] \ {i}} = U \ {x_i}`,
  `1 ≤ |R₀|`, and basis-support lower bound `2 ≤ |σ(u)|` for `u ∈ R₀` (Lemma 7.5).

## Main declarations

- `IsJoinIrreducible`, `joinIrreducibles`, `biUnion_joinIrreducibles_subset_eq`,
  `groundSet_eq_biUnion_joinIrreducibles`,
  `criticalSet_subset_biUnion_joinIrreducibles`,
  `isUnionClosed_sdiff_of_subset_joinIrreducibles`: join-irreducible members `𝔍(ℱ)`.
- `IsCriticalJoinCover`, `IsMinimalCriticalJoinCover`, `criticalJoinCoverNum`,
  `exists_isCriticalJoinCover`, `exists_min_card_isCriticalJoinCover`,
  `criticalJoinCoverNum_le_card`, `criticalJoinCoverNum_eq_sInf_fin`,
  `IsMinimalCriticalJoinCover.exists_private_critical`,
  `IsMinimalCriticalJoinCover.exists_fin_indexing`: critical join-cover number `ρ_c(ℱ)` and
  private critical coordinates.
- `IsMinimalCounterexample.three_le_card_of_isCriticalJoinCover`,
  `IsMinimalCounterexample.three_le_criticalJoinCoverNum`,
  `IsMinimalCounterexample.card_le_five_of_isMinimalCriticalJoinCover`,
  `IsMinimalCounterexample.card_le_four_of_isMinimalCriticalJoinCover_of_ne`,
  `IsMinimalCounterexample.biUnion_eq_groundSet_of_card_eq_five`,
  `IsMinimalCounterexample.criticalJoinCoverNum_le_five`: a priori bounds on `ρ_c(ℱ)`.
- `coverSpan`, `privSupport`, `boolFiber`, `privSupport_coverSpan`, `coverSpan_injective`,
  `coverSpan_mem`, `coverSpan_mem_boolFiber`,
  `booleanFiber_properties_of_familyHeight_le`,
  `IsMinimalCounterexample.booleanFiber_properties`,
  `IsMinimalCounterexample.booleanFiber_singleton_eq`,
  `IsMinimalCounterexample.familyHeight_filter_subset_coverSpan_le_four`,
  `IsMinimalCounterexample.booleanFiber_properties_four`: unified Boolean-fiber API for `s = 5`
  and `s = 4`.
- `nonprivateSet`, `basisSupport`, `IsMinimalCounterexample.biUnion_eq_groundSet_of_five`,
  `IsMinimalCounterexample.one_le_card_nonprivateSet`,
  `IsMinimalCounterexample.coverSpan_erase_eq_coatom`,
  `IsMinimalCounterexample.two_le_card_basisSupport`: nonprivate coordinates and support lower
  bound `|σ(u)| ≥ 2`.

## Source correspondence

- Section 7, paragraph 1 (`𝔍(ℱ)`): `IsJoinIrreducible`, `joinIrreducibles`,
  `biUnion_joinIrreducibles_subset_eq`,
  `groundSet_eq_biUnion_joinIrreducibles`,
  `criticalSet_subset_biUnion_joinIrreducibles`,
  `isUnionClosed_sdiff_of_subset_joinIrreducibles`.
- Section 7, Definition 7.1:
  `IsCriticalJoinCover`, `IsMinimalCriticalJoinCover`, `criticalJoinCoverNum`,
  `criticalJoinCoverNum_eq_sInf_fin`, `IsMinimalCriticalJoinCover.exists_private_critical`,
  `IsMinimalCriticalJoinCover.exists_fin_indexing`.
- Section 7, Proposition 7.2:
  `IsMinimalCounterexample.three_le_card_of_isCriticalJoinCover`,
  `IsMinimalCounterexample.three_le_criticalJoinCoverNum`,
  `IsMinimalCounterexample.card_le_five_of_isMinimalCriticalJoinCover`,
  `IsMinimalCounterexample.card_le_four_of_isMinimalCriticalJoinCover_of_ne`,
  `IsMinimalCounterexample.biUnion_eq_groundSet_of_card_eq_five`,
  `IsMinimalCounterexample.criticalJoinCoverNum_le_five`.
- Section 7.1, Equations and
  Lemma 7.4: `coverSpan`, `privSupport`, `boolFiber`,
  `coverSpan_injective`, `privSupport_coverSpan`, `coverSpan_mem`,
  `booleanFiber_properties_of_familyHeight_le`,
  `IsMinimalCounterexample.booleanFiber_properties`,
  `IsMinimalCounterexample.booleanFiber_singleton_eq`, and for `s = 4` (supporting Section 7.6,
  Theorem 7.8 `\label{thm:four-cover-normal}`)
  `IsMinimalCounterexample.booleanFiber_properties_four`.
- Section 7.1, Equations and
  Lemma 7.5: `nonprivateSet`, `basisSupport`,
  `IsMinimalCounterexample.one_le_card_nonprivateSet`,
  `IsMinimalCounterexample.coverSpan_erase_eq_coatom`,
  `IsMinimalCounterexample.two_le_card_basisSupport`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_25147

open Finset

variable {α : Type*}

/-! ### 1. Join-irreducible members -/

section JoinIrreducibles

variable [DecidableEq α]

/-- A member `B` of a finite set family `ℱ` is *join-irreducible* in `ℱ` if `B ∈ ℱ` and
`A₁ ∪ A₂ = B` with `A₁, A₂ ∈ ℱ` forces `B = A₁` or `B = A₂`. -/
@[expose] def IsJoinIrreducible (ℱ : Finset (Finset α)) (B : Finset α) : Prop :=
  B ∈ ℱ ∧ ∀ A₁ ∈ ℱ, ∀ A₂ ∈ ℱ, A₁ ∪ A₂ = B → B = A₁ ∨ B = A₂

lemma isJoinIrreducible_def (ℱ : Finset (Finset α)) (B : Finset α) :
    IsJoinIrreducible ℱ B ↔ B ∈ ℱ ∧ ∀ A₁ ∈ ℱ, ∀ A₂ ∈ ℱ, A₁ ∪ A₂ = B → B = A₁ ∨ B = A₂ := by
  rfl

lemma IsJoinIrreducible.mem {ℱ : Finset (Finset α)} {B : Finset α}
    (h : IsJoinIrreducible ℱ B) : B ∈ ℱ :=
  h.1

lemma IsJoinIrreducible.eq_or_eq {ℱ : Finset (Finset α)} {B A₁ A₂ : Finset α}
    (h : IsJoinIrreducible ℱ B) (h₁ : A₁ ∈ ℱ) (h₂ : A₂ ∈ ℱ) (hu : A₁ ∪ A₂ = B) :
    B = A₁ ∨ B = A₂ :=
  h.2 A₁ h₁ A₂ h₂ hu

/-- The finset `𝔍(ℱ)` of join-irreducible members of `ℱ`. -/
@[expose] def joinIrreducibles (ℱ : Finset (Finset α)) : Finset (Finset α) :=
  ℱ.filter (fun B ↦ ∀ A₁ ∈ ℱ, ∀ A₂ ∈ ℱ, A₁ ∪ A₂ = B → B = A₁ ∨ B = A₂)

lemma joinIrreducibles_def (ℱ : Finset (Finset α)) :
    joinIrreducibles ℱ =
      ℱ.filter (fun B ↦ ∀ A₁ ∈ ℱ, ∀ A₂ ∈ ℱ, A₁ ∪ A₂ = B → B = A₁ ∨ B = A₂) := by
  rfl

@[simp]
lemma mem_joinIrreducibles_iff {ℱ : Finset (Finset α)} {B : Finset α} :
    B ∈ joinIrreducibles ℱ ↔ IsJoinIrreducible ℱ B := by
  simp [joinIrreducibles, IsJoinIrreducible]

lemma joinIrreducibles_subset (ℱ : Finset (Finset α)) : joinIrreducibles ℱ ⊆ ℱ :=
  filter_subset _ _

/-- Every member `A ∈ ℱ` of a finite set family (and in particular a union-closed family) equals
the union of the join-irreducible members of `ℱ` contained in `A`. -/
theorem biUnion_joinIrreducibles_subset_eq {ℱ : Finset (Finset α)} {A : Finset α} (hA : A ∈ ℱ) :
    ((joinIrreducibles ℱ).filter (· ⊆ A)).biUnion id = A := by
  have hstrong : ∀ n : ℕ, ∀ B ∈ ℱ, #B ≤ n →
      ((joinIrreducibles ℱ).filter (· ⊆ B)).biUnion id = B := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro B hB hBn
      refine Subset.antisymm (biUnion_subset.mpr fun J hJ ↦ (mem_filter.mp hJ).2) ?_
      by_cases hJ : IsJoinIrreducible ℱ B
      · intro x hx
        exact mem_biUnion.mpr ⟨B, mem_filter.mpr ⟨mem_joinIrreducibles_iff.mpr hJ, Subset.rfl⟩, hx⟩
      · have hdecomp : ∃ A₁ ∈ ℱ, ∃ A₂ ∈ ℱ, A₁ ∪ A₂ = B ∧ B ≠ A₁ ∧ B ≠ A₂ := by
          by_contra hno
          apply hJ
          refine ⟨hB, fun A₁ hA₁ A₂ hA₂ hu ↦ ?_⟩
          by_contra hor
          rw [not_or] at hor
          exact hno ⟨A₁, hA₁, A₂, hA₂, hu, hor.1, hor.2⟩
        rcases hdecomp with ⟨A₁, hA₁, A₂, hA₂, rfl, hne1, hne2⟩
        have hsub1 : A₁ ⊂ A₁ ∪ A₂ :=
          Finset.ssubset_iff_subset_ne.mpr ⟨subset_union_left, hne1.symm⟩
        have hsub2 : A₂ ⊂ A₁ ∪ A₂ :=
          Finset.ssubset_iff_subset_ne.mpr ⟨subset_union_right, hne2.symm⟩
        have ih1 := ih #A₁ (by have := card_lt_card hsub1; omega) A₁ hA₁ le_rfl
        have ih2 := ih #A₂ (by have := card_lt_card hsub2; omega) A₂ hA₂ le_rfl
        intro x hx
        rcases mem_union.mp hx with hx1 | hx2
        · rw [← ih1] at hx1
          rcases mem_biUnion.mp hx1 with ⟨J, hJmem, hxJ⟩
          rcases mem_filter.mp hJmem with ⟨hJir, hJsub⟩
          exact mem_biUnion.mpr ⟨J, mem_filter.mpr ⟨hJir, hJsub.trans subset_union_left⟩, hxJ⟩
        · rw [← ih2] at hx2
          rcases mem_biUnion.mp hx2 with ⟨J, hJmem, hxJ⟩
          rcases mem_filter.mp hJmem with ⟨hJir, hJsub⟩
          exact mem_biUnion.mpr ⟨J, mem_filter.mpr ⟨hJir, hJsub.trans subset_union_right⟩, hxJ⟩
  exact hstrong #A A hA le_rfl

/-- The ground set of a finite union-closed family equals the union of its join-irreducible
members. -/
theorem groundSet_eq_biUnion_joinIrreducibles {ℱ : Finset (Finset α)} (hℱ : ℱ.IsUnionClosed) :
    groundSet ℱ = (joinIrreducibles ℱ).biUnion id := by
  by_cases hne : ℱ.Nonempty
  · have hfilt : (joinIrreducibles ℱ).filter (· ⊆ groundSet ℱ) = joinIrreducibles ℱ := by
      rw [filter_eq_self]
      intro B hB
      exact subset_groundSet_of_mem (joinIrreducibles_subset ℱ hB)
    have hEq := biUnion_joinIrreducibles_subset_eq (hℱ.biUnion_self_mem hne)
    change ((joinIrreducibles ℱ).filter (· ⊆ groundSet ℱ)).biUnion id = groundSet ℱ at hEq
    rw [hfilt] at hEq
    exact hEq.symm
  · rw [not_nonempty_iff_eq_empty] at hne
    subst hne
    simp [groundSet_def, joinIrreducibles_def]

/-- The critical set of a finite union-closed family is covered by the union of its
join-irreducible members. -/
theorem criticalSet_subset_biUnion_joinIrreducibles {ℱ : Finset (Finset α)}
    (hℱ : ℱ.IsUnionClosed) :
    criticalSet ℱ ⊆ (joinIrreducibles ℱ).biUnion id := by
  rw [← groundSet_eq_biUnion_joinIrreducibles hℱ]
  exact criticalSet_subset_groundSet ℱ

/-- Deleting any subset `ℬ ⊆ 𝔍(ℱ)` of join-irreducible members from a union-closed family `ℱ`
leaves a union-closed family `ℱ \ ℬ`. -/
theorem isUnionClosed_sdiff_of_subset_joinIrreducibles {ℱ ℬ : Finset (Finset α)}
    (hℱ : ℱ.IsUnionClosed) (hsub : ℬ ⊆ joinIrreducibles ℱ) :
    (ℱ \ ℬ).IsUnionClosed := by
  rw [Finset.isUnionClosed_iff]
  intro A₁ hA₁ A₂ hA₂
  rcases mem_sdiff.mp hA₁ with ⟨hA₁mem, hA₁not⟩
  rcases mem_sdiff.mp hA₂ with ⟨hA₂mem, hA₂not⟩
  refine mem_sdiff.mpr ⟨hℱ.union_mem hA₁mem hA₂mem, fun hmem ↦ ?_⟩
  have hIrr : IsJoinIrreducible ℱ (A₁ ∪ A₂) := mem_joinIrreducibles_iff.mp (hsub hmem)
  rcases hIrr.eq_or_eq hA₁mem hA₂mem rfl with heq | heq
  · exact hA₁not (heq ▸ hmem)
  · exact hA₂not (heq ▸ hmem)

end JoinIrreducibles

/-! ### 2. Critical join-cover number and a priori bounds -/

section CriticalJoinCover

variable [DecidableEq α]

/-- A collection `ℬ ⊆ 𝔍(ℱ)` is a *critical join-cover* of `ℱ` if its union covers the critical
set `K = criticalSet ℱ`. -/
@[expose] def IsCriticalJoinCover (ℱ ℬ : Finset (Finset α)) : Prop :=
  ℬ ⊆ joinIrreducibles ℱ ∧ criticalSet ℱ ⊆ ℬ.biUnion id

lemma isCriticalJoinCover_def (ℱ ℬ : Finset (Finset α)) :
    IsCriticalJoinCover ℱ ℬ ↔ ℬ ⊆ joinIrreducibles ℱ ∧ criticalSet ℱ ⊆ ℬ.biUnion id := by
  rfl

/-- A critical join-cover `ℬ` is *minimal* if no proper subfamily of `ℬ` is a critical
join-cover. -/
@[expose] def IsMinimalCriticalJoinCover (ℱ ℬ : Finset (Finset α)) : Prop :=
  IsCriticalJoinCover ℱ ℬ ∧ ∀ ℬ' ⊂ ℬ, ¬ IsCriticalJoinCover ℱ ℬ'

lemma isMinimalCriticalJoinCover_def (ℱ ℬ : Finset (Finset α)) :
    IsMinimalCriticalJoinCover ℱ ℬ ↔
      IsCriticalJoinCover ℱ ℬ ∧ ∀ ℬ' ⊂ ℬ, ¬ IsCriticalJoinCover ℱ ℬ' := by
  rfl

/-- The *critical join-cover number* `ρ_c(ℱ)` is the minimum cardinality of a critical join-cover
of `ℱ`. -/
noncomputable def criticalJoinCoverNum (ℱ : Finset (Finset α)) : ℕ :=
  sInf { s : ℕ | ∃ ℬ : Finset (Finset α), IsCriticalJoinCover ℱ ℬ ∧ #ℬ = s }

lemma criticalJoinCoverNum_def (ℱ : Finset (Finset α)) :
    criticalJoinCoverNum ℱ =
      sInf { s : ℕ | ∃ ℬ : Finset (Finset α), IsCriticalJoinCover ℱ ℬ ∧ #ℬ = s } := by
  rfl

lemma exists_isCriticalJoinCover {ℱ : Finset (Finset α)} (hℱ : ℱ.IsUnionClosed) :
    IsCriticalJoinCover ℱ (joinIrreducibles ℱ) :=
  ⟨Subset.rfl, criticalSet_subset_biUnion_joinIrreducibles hℱ⟩

lemma criticalJoinCoverNum_le_card {ℱ ℬ : Finset (Finset α)} (hℬ : IsCriticalJoinCover ℱ ℬ) :
    criticalJoinCoverNum ℱ ≤ #ℬ :=
  Nat.sInf_le ⟨ℬ, hℬ, rfl⟩

/-- Every finite union-closed family admits a minimal critical join-cover attaining
`criticalJoinCoverNum ℱ`. -/
theorem exists_min_card_isCriticalJoinCover {ℱ : Finset (Finset α)} (hℱ : ℱ.IsUnionClosed) :
    ∃ ℬ : Finset (Finset α), IsMinimalCriticalJoinCover ℱ ℬ ∧ #ℬ = criticalJoinCoverNum ℱ := by
  let S : Set ℕ := { s : ℕ | ∃ ℬ : Finset (Finset α), IsCriticalJoinCover ℱ ℬ ∧ #ℬ = s }
  have hSne : S.Nonempty := ⟨#(joinIrreducibles ℱ), joinIrreducibles ℱ,
    exists_isCriticalJoinCover hℱ, rfl⟩
  obtain ⟨ℬ, hℬ, hcard⟩ := Nat.sInf_mem hSne
  refine ⟨ℬ, ⟨hℬ, fun ℬ' hss hℬ' ↦ ?_⟩, hcard⟩
  have hle : criticalJoinCoverNum ℱ ≤ #ℬ' := criticalJoinCoverNum_le_card hℬ'
  have hlt : #ℬ' < #ℬ := card_lt_card hss
  change #ℬ = criticalJoinCoverNum ℱ at hcard
  omega

/-- Equivalent characterization of `criticalJoinCoverNum ℱ` using indexed `s`-tuples of
join-irreducibles. -/
theorem criticalJoinCoverNum_eq_sInf_fin (ℱ : Finset (Finset α)) :
    criticalJoinCoverNum ℱ =
      sInf { s : ℕ | ∃ B : Fin s → Finset α,
        (∀ i, B i ∈ joinIrreducibles ℱ) ∧ criticalSet ℱ ⊆ univ.biUnion B } := by
  let S₁ : Set ℕ := { s : ℕ | ∃ ℬ : Finset (Finset α), IsCriticalJoinCover ℱ ℬ ∧ #ℬ = s }
  let S₂ : Set ℕ := { s : ℕ | ∃ B : Fin s → Finset α,
    (∀ i, B i ∈ joinIrreducibles ℱ) ∧ criticalSet ℱ ⊆ univ.biUnion B }
  have hsub : S₁ ⊆ S₂ := by
    rintro s ⟨ℬ, hℬ, rfl⟩
    let e : Fin #ℬ ≃ ℬ := (Fintype.equivFinOfCardEq (Fintype.card_coe ℬ)).symm
    refine ⟨fun i ↦ (e i).1, fun i ↦ hℬ.1 (e i).2, ?_⟩
    refine hℬ.2.trans ?_
    intro a ha
    rcases mem_biUnion.mp ha with ⟨B₀, hB₀, haB₀⟩
    refine mem_biUnion.mpr ⟨e.symm ⟨B₀, hB₀⟩, mem_univ _, ?_⟩
    simpa using haB₀
  have hdown : ∀ s ∈ S₂, ∃ s' ∈ S₁, s' ≤ s := by
    rintro s ⟨B, hB, hcov⟩
    let ℬ := univ.image B
    refine ⟨#ℬ, ⟨ℬ, ⟨fun C hC ↦ ?_, ?_⟩, rfl⟩, ?_⟩
    · rcases mem_image.mp hC with ⟨i, _, rfl⟩
      exact hB i
    · intro a ha
      rcases mem_biUnion.mp (hcov ha) with ⟨i, _, hai⟩
      exact mem_biUnion.mpr ⟨B i, mem_image_of_mem B (mem_univ i), hai⟩
    · exact card_image_le.trans (by simp)
  by_cases hS₁ : S₁.Nonempty
  · have hS₂ : S₂.Nonempty := hS₁.mono hsub
    refine le_antisymm ?_ ?_
    · obtain ⟨B, hB, hcov⟩ := Nat.sInf_mem hS₂
      obtain ⟨s', hs', hle⟩ := hdown (sInf S₂) ⟨B, hB, hcov⟩
      exact (Nat.sInf_le hs').trans hle
    · exact Nat.sInf_le (hsub (Nat.sInf_mem hS₁))
  · have hS₂ : ¬ S₂.Nonempty := by
      rintro ⟨s, hs⟩
      obtain ⟨s', hs', _⟩ := hdown s hs
      exact hS₁ ⟨s', hs'⟩
    rw [Set.not_nonempty_iff_eq_empty] at hS₁ hS₂
    rw [criticalJoinCoverNum_def]
    change sInf S₁ = sInf S₂
    rw [hS₁, hS₂]

/-- Every member of a minimal critical join-cover `ℬ` contains a private critical coordinate
not appearing in any other member of `ℬ`. -/
theorem IsMinimalCriticalJoinCover.exists_private_critical {ℱ ℬ : Finset (Finset α)}
    (hℬ : IsMinimalCriticalJoinCover ℱ ℬ) {B : Finset α} (hB : B ∈ ℬ) :
    ∃ x ∈ criticalSet ℱ, x ∈ B ∧ ∀ B' ∈ ℬ, B' ≠ B → x ∉ B' := by
  by_contra hno
  push Not at hno
  apply hℬ.2 (ℬ.erase B) (erase_ssubset hB)
  refine ⟨(erase_subset B ℬ).trans hℬ.1.1, fun x hx ↦ ?_⟩
  rcases mem_biUnion.mp (hℬ.1.2 hx) with ⟨B₀, hB₀, hxB₀⟩
  by_cases hEq : B₀ = B
  · subst hEq
    obtain ⟨B', hB', hne, hxB'⟩ := hno x hx hxB₀
    exact mem_biUnion.mpr ⟨B', mem_erase.mpr ⟨hne, hB'⟩, hxB'⟩
  · exact mem_biUnion.mpr ⟨B₀, mem_erase.mpr ⟨hEq, hB₀⟩, hxB₀⟩

/-- A minimal critical join-cover `ℬ` admits an injective `Fin #ℬ`-indexing `B` together with
private critical coordinates `x i ∈ K` satisfying `x i ∈ B j ↔ j = i`. -/
theorem IsMinimalCriticalJoinCover.exists_fin_indexing {ℱ ℬ : Finset (Finset α)}
    (hℬ : IsMinimalCriticalJoinCover ℱ ℬ) :
    ∃ (B : Fin #ℬ → Finset α) (x : Fin #ℬ → α),
      Function.Injective B ∧ univ.image B = ℬ ∧
        ∀ i, x i ∈ criticalSet ℱ ∧ ∀ j, x i ∈ B j ↔ j = i := by
  let e : Fin #ℬ ≃ ℬ := (Fintype.equivFinOfCardEq (Fintype.card_coe ℬ)).symm
  let B : Fin #ℬ → Finset α := fun i ↦ (e i).1
  have hB_inj : Function.Injective B := fun i j hij ↦
    e.injective (Subtype.ext hij)
  have hB_img : univ.image B = ℬ := by
    ext A
    simp only [mem_image, mem_univ, true_and]
    refine ⟨?_, fun hA ↦ ⟨e.symm ⟨A, hA⟩, by simp [B]⟩⟩
    rintro ⟨i, rfl⟩
    exact (e i).2
  have hpriv_ex : ∀ i : Fin #ℬ, ∃ xi : α,
      xi ∈ criticalSet ℱ ∧ ∀ j : Fin #ℬ, xi ∈ B j ↔ j = i := by
    intro i
    obtain ⟨xi, hxiK, hxiB, hxi_out⟩ := hℬ.exists_private_critical (e i).2
    refine ⟨xi, hxiK, fun j ↦ ⟨fun hxj ↦ ?_, fun hj ↦ hj ▸ hxiB⟩⟩
    by_contra hji
    exact hxi_out (B j) (e j).2 (fun heq ↦ hji (hB_inj heq)) hxj
  choose x hx using hpriv_ex
  exact ⟨B, x, hB_inj, hB_img, hx⟩

/-- Partial-union chain helper: given `B : Fin s → Finset α` with private elements
`x : Fin s → α` (`x i ∈ B j ↔ j = i`) and a subset `K : Finset (Fin s)` disjoint from `S₀` on `x`,
extending `S₀` by the partial unions of `B` over `K` produces a strictly monotone `#K`-chain
above `S₀`. -/
private lemma exists_chain_extend_biUnion {s : ℕ} {𝒜 : Finset (Finset α)}
    {B : Fin s → Finset α} {x : Fin s → α}
    (hpriv : ∀ i j, x i ∈ B j ↔ j = i)
    (S₀ : Finset α) (K : Finset (Fin s))
    (hS₀_union : ∀ J : Finset (Fin s), J.Nonempty → J ⊆ K → S₀ ∪ J.biUnion B ∈ 𝒜)
    (hdisj : ∀ i ∈ K, x i ∉ S₀) :
    ∃ c : Fin #K → Finset α,
      StrictMono c ∧ (∀ r, c r ∈ 𝒜) ∧ (∀ r, S₀ ⊂ c r) ∧
        (∀ (hK : K.Nonempty), c ⟨#K - 1, Nat.sub_lt (card_pos.mpr hK) one_pos⟩ =
          S₀ ∪ K.biUnion B) := by
  let e : Fin #K ≃ K := (Fintype.equivFinOfCardEq (Fintype.card_coe K)).symm
  let J : Fin #K → Finset (Fin s) := fun r ↦ (univ.filter (fun j : Fin #K ↦ j ≤ r)).image
    (fun j ↦ (e j).1)
  have hJ_ne : ∀ r, (J r).Nonempty := fun r ↦
    ⟨(e r).1, mem_image.mpr ⟨r, mem_filter.mpr ⟨mem_univ r, le_rfl⟩, rfl⟩⟩
  have hJ_sub : ∀ r, J r ⊆ K := fun r a ha ↦ by
    rcases mem_image.mp ha with ⟨j, _, rfl⟩
    exact (e j).2
  have hJ_mono : ∀ {r₁ r₂ : Fin #K}, r₁ ≤ r₂ → J r₁ ⊆ J r₂ := fun hr a ha ↦ by
    rcases mem_image.mp ha with ⟨j, hj, rfl⟩
    exact mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ j, (mem_filter.mp hj).2.trans hr⟩, rfl⟩
  let c : Fin #K → Finset α := fun r ↦ S₀ ∪ (J r).biUnion B
  have hmem : ∀ r, c r ∈ 𝒜 := fun r ↦ hS₀_union (J r) (hJ_ne r) (hJ_sub r)
  have hstrict : StrictMono c := by
    intro r₁ r₂ hr
    refine Finset.ssubset_iff_subset_ne.mpr
      ⟨union_subset subset_union_left
        ((biUnion_subset_biUnion_of_subset_left B (hJ_mono hr.le)).trans subset_union_right), ?_⟩
    intro heq
    have hxin : x (e r₂).1 ∈ c r₂ := mem_union_right S₀
      (mem_biUnion.mpr ⟨(e r₂).1,
        mem_image.mpr ⟨r₂, mem_filter.mpr ⟨mem_univ r₂, le_rfl⟩, rfl⟩,
        (hpriv (e r₂).1 (e r₂).1).mpr rfl⟩)
    rw [← heq] at hxin
    rcases mem_union.mp hxin with hxS | hxJ
    · exact hdisj (e r₂).1 (e r₂).2 hxS
    · rcases mem_biUnion.mp hxJ with ⟨k, hkJ, hxk⟩
      rcases mem_image.mp hkJ with ⟨j, hj, rfl⟩
      have heq_idx : e j = e r₂ := Subtype.ext ((hpriv (e r₂).1 (e j).1).mp hxk)
      have hjr : j = r₂ := e.injective heq_idx
      have hjle : j ≤ r₁ := (mem_filter.mp hj).2
      exact absurd (hjr ▸ hjle) (not_le_of_gt hr)
  have habove : ∀ r, S₀ ⊂ c r := fun r ↦ by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨subset_union_left, fun heq ↦ ?_⟩
    have hxin : x (e r).1 ∈ c r := mem_union_right S₀
      (mem_biUnion.mpr ⟨(e r).1,
        mem_image.mpr ⟨r, mem_filter.mpr ⟨mem_univ r, le_rfl⟩, rfl⟩,
        (hpriv (e r).1 (e r).1).mpr rfl⟩)
    exact hdisj (e r).1 (e r).2 (heq ▸ hxin)
  refine ⟨c, hstrict, hmem, habove, fun hK ↦ ?_⟩
  have hJ_top : J ⟨#K - 1, Nat.sub_lt (card_pos.mpr hK) one_pos⟩ = K := by
    ext i
    simp only [J, mem_image, mem_filter, mem_univ, true_and]
    refine ⟨?_, fun hi ↦ ⟨e.symm ⟨i, hi⟩, Fin.le_iff_val_le_val.mpr (by
      dsimp; have := (e.symm ⟨i, hi⟩).isLt; omega), by simp⟩⟩
    rintro ⟨j, _, rfl⟩
    exact (e j).2
  simp [c, hJ_top]

/-- Every critical join-cover of an `h`-minimal counterexample has cardinality at least `3`. -/
theorem IsMinimalCounterexample.three_le_card_of_isCriticalJoinCover {h : ℕ}
    {ℱ ℬ : Finset (Finset α)} (hmin : IsMinimalCounterexample h ℱ)
    (hℬ : IsCriticalJoinCover ℱ ℬ) :
    3 ≤ #ℬ := by
  by_contra hlt
  have hℬsub : ℬ ⊆ ℱ := hℬ.1.trans (joinIrreducibles_subset ℱ)
  have hℬne : ℬ.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    have hKsub : criticalSet ℱ ⊆ ∅ := by simpa using hℬ.2
    have hKcard : #(criticalSet ℱ) = 0 := card_eq_zero.mpr (subset_empty.mp hKsub)
    have hK3 := hmin.three_le_card_criticalSet
    omega
  let ℱ' := ℱ \ ℬ
  have hcard_sum : #ℱ' + #ℬ = #ℱ := by
    rw [← card_union_of_disjoint disjoint_sdiff_self_left, sdiff_union_of_subset hℬsub]
  have hcard_ℱ4 : 4 ≤ #ℱ := by
    have := hmin.card_eq_two_mul_half
    have := hmin.two_le_half_card
    omega
  have hne' : ℱ'.Nonempty := card_pos.mp (by omega)
  have hlt' : #ℱ' < #ℱ := by
    have hℬpos : 0 < #ℬ := card_pos.mpr hℬne
    omega
  have huc' : ℱ'.IsUnionClosed :=
    isUnionClosed_sdiff_of_subset_joinIrreducibles hmin.isUnionClosed hℬ.1
  have hef' : IsEmptyFree ℱ' := fun A hA ↦ hmin.isEmptyFree A (sdiff_subset hA)
  have hh' : familyHeight ℱ' ≤ h := (familyHeight_mono sdiff_subset).trans hmin.familyHeight_le
  obtain ⟨x, hxU', hx_gt⟩ := hmin.exists_two_mul_memberFreq_gt_of_card_lt huc' hne' hef' hh' hlt'
  have heven := hmin.card_eq_two_mul_half
  by_cases hxK : x ∈ criticalSet ℱ
  · obtain ⟨B, hB, hxB⟩ := mem_biUnion.mp (hℬ.2 hxK)
    have hslice_sub : ℱ'.memSlice x ⊆ (ℱ.memSlice x).erase B := fun A hA ↦ by
      rcases Finset.mem_memSlice.mp hA with ⟨hA', hxA⟩
      rcases mem_sdiff.mp hA' with ⟨hAF, hAB⟩
      exact mem_erase.mpr ⟨fun heq ↦ hAB (heq ▸ hB), Finset.mem_memSlice.mpr ⟨hAF, hxA⟩⟩
    have hle := card_le_card hslice_sub
    rw [card_erase_of_mem (Finset.mem_memSlice.mpr ⟨hℬsub hB, hxB⟩),
      ← memberFreq_eq_card_memSlice, ← memberFreq_eq_card_memSlice] at hle
    have hfx : ℱ.memberFreq x = #ℱ / 2 :=
      (mem_criticalSet_iff_of_card_eq_two_mul heven
        (by have := hmin.two_le_half_card; omega)).mp hxK
    omega
  · have hxU : x ∈ groundSet ℱ := groundSet_mono sdiff_subset hxU'
    have hle2 : 2 * ℱ.memberFreq x ≤ #ℱ := hmin.two_mul_memberFreq_le x
    have hne2 : 2 * ℱ.memberFreq x ≠ #ℱ := fun heq ↦ hxK (mem_criticalSet_iff.mpr ⟨hxU, heq⟩)
    have hmono : ℱ'.memberFreq x ≤ ℱ.memberFreq x := memberFreq_mono sdiff_subset x
    omega

/-- In any `h`-minimal counterexample, `3 ≤ ρ_c(ℱ)`. -/
theorem IsMinimalCounterexample.three_le_criticalJoinCoverNum {h : ℕ} {ℱ : Finset (Finset α)}
    (hmin : IsMinimalCounterexample h ℱ) :
    3 ≤ criticalJoinCoverNum ℱ := by
  obtain ⟨ℬ, hℬ, hcard⟩ := exists_min_card_isCriticalJoinCover hmin.isUnionClosed
  rw [← hcard]
  exact hmin.three_le_card_of_isCriticalJoinCover hℬ.1

/-- In a `5`-minimal counterexample, every minimal critical join-cover `ℬ` has `#ℬ ≤ 5`. -/
theorem IsMinimalCounterexample.card_le_five_of_isMinimalCriticalJoinCover {ℱ ℬ : Finset (Finset α)}
    (hmin : IsMinimalCounterexample 5 ℱ) (hℬ : IsMinimalCriticalJoinCover ℱ ℬ) :
    #ℬ ≤ 5 := by
  obtain ⟨B, x, _, hB_img, hx⟩ := hℬ.exists_fin_indexing
  have hBmem : ∀ i, B i ∈ ℱ := fun i ↦
    joinIrreducibles_subset ℱ (hℬ.1.1 (hB_img ▸ mem_image_of_mem B (mem_univ i)))
  have hpriv : ∀ i j, x i ∈ B j ↔ j = i := fun i j ↦ (hx i).2 j
  obtain ⟨c, hc_mono, hc_mem, _, _⟩ := exists_chain_extend_biUnion hpriv ∅ univ
    (fun J hJ _ ↦ by
      rw [empty_union]
      have hsub : J.image B ⊆ ℱ := fun A hA ↦ by
        rcases mem_image.mp hA with ⟨i, _, rfl⟩
        exact hBmem i
      have hEq : J.biUnion B = (J.image B).biUnion id := by
        ext a; simp
      rw [hEq]
      exact hmin.isUnionClosed.biUnion_mem (hJ.image B) hsub)
    (fun _ _ ↦ notMem_empty _)
  have hle : #(univ : Finset (Fin #ℬ)) ≤ familyHeight ℱ :=
    le_familyHeight_iff_exists_strictMono.mpr ⟨c, hc_mono, hc_mem⟩
  rw [card_univ, Fintype.card_fin] at hle
  exact hle.trans hmin.familyHeight_le

/-- In a `5`-minimal counterexample, if a minimal critical join-cover `ℬ` does not cover the
entire ground set (`ℬ.biUnion id ≠ groundSet ℱ`), then `#ℬ ≤ 4`. -/
theorem IsMinimalCounterexample.card_le_four_of_isMinimalCriticalJoinCover_of_ne
    {ℱ ℬ : Finset (Finset α)} (hmin : IsMinimalCounterexample 5 ℱ)
    (hℬ : IsMinimalCriticalJoinCover ℱ ℬ) (hV : ℬ.biUnion id ≠ groundSet ℱ) :
    #ℬ ≤ 4 := by
  have h3 : 3 ≤ #ℬ := hmin.three_le_card_of_isCriticalJoinCover hℬ.1
  have : Nonempty (Fin #ℬ) := Fin.pos_iff_nonempty.mp (by omega)
  obtain ⟨B, x, _, hB_img, hx⟩ := hℬ.exists_fin_indexing
  have hBmem : ∀ i, B i ∈ ℱ := fun i ↦
    joinIrreducibles_subset ℱ (hℬ.1.1 (hB_img ▸ mem_image_of_mem B (mem_univ i)))
  have hpriv : ∀ i j, x i ∈ B j ↔ j = i := fun i j ↦ (hx i).2 j
  obtain ⟨c, hc_mono, hc_mem, _, htop⟩ := exists_chain_extend_biUnion hpriv ∅ univ
    (fun J hJ _ ↦ by
      rw [empty_union]
      have hsub : J.image B ⊆ ℱ := fun A hA ↦ by
        rcases mem_image.mp hA with ⟨i, _, rfl⟩
        exact hBmem i
      have hEq : J.biUnion B = (J.image B).biUnion id := by
        ext a; simp
      rw [hEq]
      exact hmin.isUnionClosed.biUnion_mem (hJ.image B) hsub)
    (fun _ _ ↦ notMem_empty _)
  have hU_sub : univ.biUnion B = ℬ.biUnion id := by
    ext a
    simp only [mem_biUnion, mem_univ, true_and, ← hB_img, mem_image, id_eq]
    exact ⟨fun ⟨i, ha⟩ ↦ ⟨B i, ⟨i, rfl⟩, ha⟩, fun ⟨_, ⟨i, rfl⟩, ha⟩ ↦ ⟨i, ha⟩⟩
  have hlast_eq : c ⟨#(univ : Finset (Fin #ℬ)) - 1,
      Nat.sub_lt (card_pos.mpr univ_nonempty) one_pos⟩ = ℬ.biUnion id := by
    rw [htop univ_nonempty, empty_union, hU_sub]
  have htop_ssub : ℬ.biUnion id ⊂ groundSet ℱ :=
    Finset.ssubset_iff_subset_ne.mpr
      ⟨biUnion_subset.mpr fun A hA ↦ subset_groundSet_of_mem
        (joinIrreducibles_subset ℱ (hℬ.1.1 hA)), hV⟩
  have hcard_univ : #(univ : Finset (Fin #ℬ)) = #ℬ := by rw [card_univ, Fintype.card_fin]
  have hadd := familyHeight_add_le_of_chain_above
    (𝒢 := univ.image c)
    (fun A hA ↦ by rcases mem_image.mp hA with ⟨i, _, rfl⟩; exact hc_mem i)
    (fun _ : Fin 1 ↦ groundSet ℱ)
    (fun i j hij ↦ absurd hij (by fin_cases i; fin_cases j; exact lt_irrefl _))
    (fun _ ↦ hmin.isUnionClosed.biUnion_self_mem hmin.nonempty)
    (fun A hA _ ↦ by
      rcases mem_image.mp hA with ⟨i, _, rfl⟩
      have hle_last : i ≤ ⟨#(univ : Finset (Fin #ℬ)) - 1,
          Nat.sub_lt (card_pos.mpr univ_nonempty) one_pos⟩ :=
        Nat.le_sub_one_of_lt i.isLt
      have hsub_last : c i ⊆ ℬ.biUnion id := by
        rw [← hlast_eq]
        exact (hc_mono.monotone hle_last)
      exact Finset.ssubset_of_subset_of_ssubset hsub_last htop_ssub)
  have hc_height : #ℬ ≤ familyHeight (univ.image c) := by
    let c' : Fin #ℬ → Finset α := fun i ↦ c ⟨i.val, by rw [hcard_univ]; exact i.isLt⟩
    refine le_familyHeight_iff_exists_strictMono.mpr ⟨c', fun i j hij ↦ hc_mono hij, ?_⟩
    intro i
    exact mem_image_of_mem c (mem_univ _)
  have h5 := hmin.familyHeight_le
  omega

/-- If a minimal critical join-cover `ℬ` in a `5`-minimal counterexample has cardinality `5`, then
its union equals the entire ground set `groundSet ℱ`. -/
theorem IsMinimalCounterexample.biUnion_eq_groundSet_of_card_eq_five {ℱ ℬ : Finset (Finset α)}
    (hmin : IsMinimalCounterexample 5 ℱ) (hℬ : IsMinimalCriticalJoinCover ℱ ℬ)
    (hcard : #ℬ = 5) :
    ℬ.biUnion id = groundSet ℱ := by
  by_contra hne
  have h4 := hmin.card_le_four_of_isMinimalCriticalJoinCover_of_ne hℬ hne
  omega

/-- In a `5`-minimal counterexample, `ρ_c(ℱ) ≤ 5`. -/
theorem IsMinimalCounterexample.criticalJoinCoverNum_le_five {ℱ : Finset (Finset α)}
    (hmin : IsMinimalCounterexample 5 ℱ) :
    criticalJoinCoverNum ℱ ≤ 5 := by
  obtain ⟨ℬ, hℬ, hcard⟩ := exists_min_card_isCriticalJoinCover hmin.isUnionClosed
  rw [← hcard]
  exact hmin.card_le_five_of_isMinimalCriticalJoinCover hℬ

end CriticalJoinCover

/-! ### 3. Shared Boolean-fiber API -/

section BooleanFibers

variable [DecidableEq α]

/-- The Boolean top `S_I = ⋃_{i ∈ I} B_i` spanned by an index subset `I ⊆ Fin s`. -/
@[expose] def coverSpan {s : ℕ} (B : Fin s → Finset α) (I : Finset (Fin s)) : Finset α :=
  I.biUnion B

lemma coverSpan_def {s : ℕ} (B : Fin s → Finset α) (I : Finset (Fin s)) :
    coverSpan B I = I.biUnion B := by
  rfl

@[simp]
lemma mem_coverSpan_iff {s : ℕ} {B : Fin s → Finset α} {I : Finset (Fin s)} {a : α} :
    a ∈ coverSpan B I ↔ ∃ i ∈ I, a ∈ B i := by
  simp [coverSpan]

@[simp]
lemma coverSpan_empty {s : ℕ} (B : Fin s → Finset α) :
    coverSpan B ∅ = ∅ := by
  simp [coverSpan]

@[simp]
lemma coverSpan_singleton {s : ℕ} (B : Fin s → Finset α) (i : Fin s) :
    coverSpan B {i} = B i := by
  simp [coverSpan]

lemma coverSpan_mono {s : ℕ} (B : Fin s → Finset α) {I J : Finset (Fin s)} (h : I ⊆ J) :
    coverSpan B I ⊆ coverSpan B J :=
  biUnion_subset_biUnion_of_subset_left B h

lemma coverSpan_union {s : ℕ} (B : Fin s → Finset α) (I J : Finset (Fin s)) :
    coverSpan B (I ∪ J) = coverSpan B I ∪ coverSpan B J := by
  ext a
  simp only [mem_coverSpan_iff, mem_union]
  exact ⟨fun ⟨i, hi, ha⟩ ↦ hi.elim (fun h ↦ Or.inl ⟨i, h, ha⟩) (fun h ↦ Or.inr ⟨i, h, ha⟩),
    fun h ↦ h.elim (fun ⟨i, hi, ha⟩ ↦ ⟨i, Or.inl hi, ha⟩) (fun ⟨i, hi, ha⟩ ↦ ⟨i, Or.inr hi, ha⟩)⟩

/-- The private support `I(A) = {i : Fin s | x i ∈ A}` of a set `A` with respect to private
coordinates `x : Fin s → α`. -/
@[expose] def privSupport {s : ℕ} (x : Fin s → α) (A : Finset α) : Finset (Fin s) :=
  univ.filter (fun i ↦ x i ∈ A)

lemma privSupport_def {s : ℕ} (x : Fin s → α) (A : Finset α) :
    privSupport x A = univ.filter (fun i ↦ x i ∈ A) := by
  rfl

@[simp]
lemma mem_privSupport_iff {s : ℕ} {x : Fin s → α} {A : Finset α} {i : Fin s} :
    i ∈ privSupport x A ↔ x i ∈ A := by
  simp [privSupport]

lemma privSupport_mono {s : ℕ} (x : Fin s → α) {A C : Finset α} (h : A ⊆ C) :
    privSupport x A ⊆ privSupport x C := fun _ hi ↦
  mem_privSupport_iff.mpr (h (mem_privSupport_iff.mp hi))

@[simp]
lemma privSupport_union {s : ℕ} (x : Fin s → α) (A C : Finset α) :
    privSupport x (A ∪ C) = privSupport x A ∪ privSupport x C := by
  ext i
  simp [mem_union]

/-- The Boolean fiber `ℱ_I = {A ∈ ℱ | privSupport x A = I}` over an index subset `I`. -/
@[expose] def boolFiber {s : ℕ} (ℱ : Finset (Finset α)) (x : Fin s → α) (I : Finset (Fin s)) :
    Finset (Finset α) :=
  ℱ.filter (fun A ↦ privSupport x A = I)

lemma boolFiber_def {s : ℕ} (ℱ : Finset (Finset α)) (x : Fin s → α) (I : Finset (Fin s)) :
    boolFiber ℱ x I = ℱ.filter (fun A ↦ privSupport x A = I) := by
  rfl

@[simp]
lemma mem_boolFiber_iff {s : ℕ} {ℱ : Finset (Finset α)} {x : Fin s → α} {I : Finset (Fin s)}
    {A : Finset α} :
    A ∈ boolFiber ℱ x I ↔ A ∈ ℱ ∧ privSupport x A = I := by
  simp [boolFiber]

lemma boolFiber_subset {s : ℕ} (ℱ : Finset (Finset α)) (x : Fin s → α) (I : Finset (Fin s)) :
    boolFiber ℱ x I ⊆ ℱ :=
  filter_subset _ _

lemma boolFiber_disjoint_of_ne {s : ℕ} (ℱ : Finset (Finset α)) (x : Fin s → α)
    {I J : Finset (Fin s)} (hIJ : I ≠ J) :
    Disjoint (boolFiber ℱ x I) (boolFiber ℱ x J) := by
  rw [disjoint_left]
  intro A hAI hAJ
  exact hIJ ((mem_boolFiber_iff.mp hAI).2.symm.trans (mem_boolFiber_iff.mp hAJ).2)

lemma biUnion_boolFiber {s : ℕ} (ℱ : Finset (Finset α)) (x : Fin s → α) :
    (univ : Finset (Finset (Fin s))).biUnion (boolFiber ℱ x) = ℱ := by
  ext A
  simp only [mem_biUnion, mem_univ, true_and, mem_boolFiber_iff]
  exact ⟨fun ⟨_, hA, _⟩ ↦ hA, fun hA ↦ ⟨privSupport x A, hA, rfl⟩⟩

/-- Every Boolean top `coverSpan B I` recovers exact private support `I`. -/
lemma privSupport_coverSpan {s : ℕ} {B : Fin s → Finset α} {x : Fin s → α}
    (hpriv : ∀ i j, x i ∈ B j ↔ j = i) (I : Finset (Fin s)) :
    privSupport x (coverSpan B I) = I := by
  ext i
  simp only [mem_privSupport_iff, mem_coverSpan_iff]
  exact ⟨fun ⟨j, hjI, hxj⟩ ↦ ((hpriv i j).mp hxj) ▸ hjI,
    fun hiI ↦ ⟨i, hiI, (hpriv i i).mpr rfl⟩⟩

/-- Private coordinates force `coverSpan B` to be injective on index subsets. -/
lemma coverSpan_injective {s : ℕ} {B : Fin s → Finset α} {x : Fin s → α}
    (hpriv : ∀ i j, x i ∈ B j ↔ j = i) :
    Function.Injective (coverSpan B) := by
  intro I J hIJ
  have h1 := congrArg (privSupport x) hIJ
  rwa [privSupport_coverSpan hpriv, privSupport_coverSpan hpriv] at h1

/-- Every nonempty Boolean top `coverSpan B I` belongs to any union-closed family containing
every `B i`. -/
lemma coverSpan_mem {s : ℕ} {ℱ : Finset (Finset α)} (hℱ : ℱ.IsUnionClosed)
    {B : Fin s → Finset α} (hB : ∀ i, B i ∈ ℱ) {I : Finset (Fin s)} (hI : I.Nonempty) :
    coverSpan B I ∈ ℱ := by
  have hsub : I.image B ⊆ ℱ := fun A hA ↦ by
    rcases mem_image.mp hA with ⟨i, _, rfl⟩
    exact hB i
  have hEq : coverSpan B I = (I.image B).biUnion id := by
    ext a; simp [coverSpan_def]
  rw [hEq]
  exact hℱ.biUnion_mem (hI.image B) hsub

lemma coverSpan_mem_boolFiber {s : ℕ} {ℱ : Finset (Finset α)} (hℱ : ℱ.IsUnionClosed)
    {B : Fin s → Finset α} {x : Fin s → α}
    (hB : ∀ i, B i ∈ ℱ) (hpriv : ∀ i j, x i ∈ B j ↔ j = i)
    {I : Finset (Fin s)} (hI : I.Nonempty) :
    coverSpan B I ∈ boolFiber ℱ x I :=
  mem_boolFiber_iff.mpr ⟨coverSpan_mem hℱ hB hI, privSupport_coverSpan hpriv I⟩

private lemma privSupport_nonempty_of_familyHeight_le {s : ℕ} {𝒜 : Finset (Finset α)}
    (h𝒜 : 𝒜.IsUnionClosed) (hh : familyHeight 𝒜 ≤ s)
    {B : Fin s → Finset α} {x : Fin s → α}
    (hB : ∀ i, B i ∈ 𝒜) (hpriv : ∀ i j, x i ∈ B j ↔ j = i)
    {A : Finset α} (hA : A ∈ 𝒜) :
    (privSupport x A).Nonempty := by
  by_contra hno
  rw [not_nonempty_iff_eq_empty] at hno
  obtain ⟨c, hc_mono, hc_mem, hc_above, _⟩ := exists_chain_extend_biUnion hpriv A univ
    (fun J hJ _ ↦ h𝒜.union_mem hA (coverSpan_mem h𝒜 hB hJ))
    (fun i _ hiA ↦ by
      have hi_mem : i ∈ privSupport x A := mem_privSupport_iff.mpr hiA
      rw [hno] at hi_mem
      exact notMem_empty i hi_mem)
  have hadd := familyHeight_add_le_of_chain_above
    (𝒢 := {A}) (singleton_subset_iff.mpr hA) c hc_mono hc_mem
    (fun A' hA' r ↦ by rw [mem_singleton.mp hA']; exact hc_above r)
  have h1 : 1 ≤ familyHeight ({A} : Finset (Finset α)) :=
    (one_le_familyHeight_iff ({A} : Finset (Finset α))).mpr (singleton_nonempty A)
  have hcard_u : #(univ : Finset (Fin s)) = s := by rw [card_univ, Fintype.card_fin]
  omega

private lemma subset_coverSpan_of_familyHeight_le {s : ℕ} {𝒜 : Finset (Finset α)}
    (h𝒜 : 𝒜.IsUnionClosed) (hh : familyHeight 𝒜 ≤ s)
    {B : Fin s → Finset α} {x : Fin s → α}
    (hB : ∀ i, B i ∈ 𝒜) (hpriv : ∀ i j, x i ∈ B j ↔ j = i)
    {A : Finset α} (hA : A ∈ 𝒜) :
    A ⊆ coverSpan B (privSupport x A) := by
  let I := privSupport x A
  have hI : I.Nonempty := privSupport_nonempty_of_familyHeight_le h𝒜 hh hB hpriv hA
  by_contra hnot
  let S_I := coverSpan B I
  let T_top := A ∪ S_I
  have hSI_mem : S_I ∈ 𝒜 := coverSpan_mem h𝒜 hB hI
  have hT_mem : T_top ∈ 𝒜 := h𝒜.union_mem hA hSI_mem
  have hSI_ssub_T : S_I ⊂ T_top :=
    Finset.ssubset_iff_subset_ne.mpr ⟨subset_union_right, fun heq ↦
      hnot (subset_union_left.trans heq.symm.subset)⟩
  obtain ⟨c_low, hc_mono, hc_mem, _, hc_top⟩ := exists_chain_extend_biUnion hpriv ∅ I
    (fun J hJ _ ↦ by rw [empty_union]; exact coverSpan_mem h𝒜 hB hJ)
    (fun _ _ ↦ notMem_empty _)
  have hc_last : c_low ⟨#I - 1, Nat.sub_lt (card_pos.mpr hI) one_pos⟩ = S_I := by
    rw [hc_top hI, empty_union]; rfl
  let 𝒢 := insert T_top (univ.image c_low)
  have h𝒢_sub : 𝒢 ⊆ 𝒜 := fun Z hZ ↦ by
    rcases mem_insert.mp hZ with rfl | hZ'
    · exact hT_mem
    · rcases mem_image.mp hZ' with ⟨r, _, rfl⟩
      exact hc_mem r
  let c' : Fin (#I + 1) → Finset α := fun r ↦
    if hr : r.val < #I then c_low ⟨r.val, hr⟩ else T_top
  have hc'_mono : StrictMono c' := by
    intro r₁ r₂ hr
    have hr_val : r₁.val < r₂.val := hr
    by_cases h1 : r₁.val < #I <;> by_cases h2 : r₂.val < #I
    · simp only [c', h1, h2, ↓reduceDIte]
      exact hc_mono (Fin.lt_def.mpr hr_val)
    · simp only [c', h1, h2, ↓reduceDIte]
      have hle : (⟨r₁.val, h1⟩ : Fin #I) ≤ ⟨#I - 1, Nat.sub_lt (card_pos.mpr hI) one_pos⟩ :=
        Fin.le_iff_val_le_val.mpr (by dsimp; omega)
      exact Finset.ssubset_of_subset_of_ssubset (hc_last ▸ hc_mono.monotone hle) hSI_ssub_T
    · omega
    · omega
  have hc'_mem : ∀ r, c' r ∈ 𝒢 := fun r ↦ by
    by_cases hr : r.val < #I
    · simp only [c', hr, ↓reduceDIte]
      exact mem_insert_of_mem (mem_image_of_mem c_low (mem_univ _))
    · simp only [c', hr, ↓reduceDIte]
      exact mem_insert_self _ _
  have h𝒢_h : #I + 1 ≤ familyHeight 𝒢 :=
    le_familyHeight_iff_exists_strictMono.mpr ⟨c', hc'_mono, hc'_mem⟩
  have hdisj_top : ∀ j ∈ univ \ I, x j ∉ T_top := by
    intro j hj hxj
    rw [mem_sdiff] at hj
    rcases mem_union.mp hxj with hxjA | hxjS
    · exact hj.2 (mem_privSupport_iff.mpr hxjA)
    · exact hj.2 ((privSupport_coverSpan hpriv I) ▸ mem_privSupport_iff.mpr hxjS)
  obtain ⟨d, hd_mono, hd_mem, hd_above, _⟩ := exists_chain_extend_biUnion hpriv T_top (univ \ I)
    (fun J hJ _ ↦ h𝒜.union_mem hT_mem (coverSpan_mem h𝒜 hB hJ))
    hdisj_top
  have habove_𝒢 : ∀ Z ∈ 𝒢, ∀ r, Z ⊂ d r := by
    intro Z hZ r
    rcases mem_insert.mp hZ with rfl | hZ'
    · exact hd_above r
    · rcases mem_image.mp hZ' with ⟨q, _, rfl⟩
      have hq_le : q ≤ ⟨#I - 1, Nat.sub_lt (card_pos.mpr hI) one_pos⟩ :=
        Fin.le_iff_val_le_val.mpr (by dsimp; have := q.isLt; omega)
      have hq_sub_T : c_low q ⊆ T_top :=
        (hc_last ▸ hc_mono.monotone hq_le).trans subset_union_right
      exact Finset.ssubset_of_subset_of_ssubset hq_sub_T (hd_above r)
  have hadd := familyHeight_add_le_of_chain_above h𝒢_sub d hd_mono hd_mem habove_𝒢
  have hcard_diff : #(univ \ I) = s - #I := by
    rw [card_sdiff_of_subset (subset_univ I), card_univ, Fintype.card_fin]
  have hI_le : #I ≤ s := by
    simpa [card_univ, Fintype.card_fin] using card_le_univ I
  omega

private lemma familyHeight_boolFiber_le_of_familyHeight_le {s : ℕ} {𝒜 : Finset (Finset α)}
    (h𝒜 : 𝒜.IsUnionClosed) (hh : familyHeight 𝒜 ≤ s)
    {B : Fin s → Finset α} {x : Fin s → α}
    (hB : ∀ i, B i ∈ 𝒜) (hpriv : ∀ i j, x i ∈ B j ↔ j = i)
    (I : Finset (Fin s)) :
    familyHeight (boolFiber 𝒜 x I) ≤ #I := by
  by_contra hlt
  have hle : #I + 1 ≤ familyHeight (boolFiber 𝒜 x I) := by omega
  obtain ⟨c, hc_mono, hc_mem⟩ := le_familyHeight_iff_exists_strictMono.mp hle
  let last : Fin (#I + 1) := ⟨#I, Nat.lt_succ_self #I⟩
  let S₀ := c last
  have hS₀_mem : S₀ ∈ 𝒜 := boolFiber_subset 𝒜 x I (hc_mem last)
  have hS₀_sup : privSupport x S₀ = I := (mem_boolFiber_iff.mp (hc_mem last)).2
  have hdisj_S₀ : ∀ j ∈ univ \ I, x j ∉ S₀ := fun j hj hxj ↦ by
    rw [mem_sdiff] at hj
    have hj_sup : j ∈ privSupport x S₀ := mem_privSupport_iff.mpr hxj
    rw [hS₀_sup] at hj_sup
    exact hj.2 hj_sup
  obtain ⟨d, hd_mono, hd_mem, hd_above, _⟩ := exists_chain_extend_biUnion hpriv S₀ (univ \ I)
    (fun J hJ _ ↦ h𝒜.union_mem hS₀_mem (coverSpan_mem h𝒜 hB hJ))
    hdisj_S₀
  let 𝒢 := univ.image c
  have h𝒢_sub : 𝒢 ⊆ 𝒜 := fun Z hZ ↦ by
    rcases mem_image.mp hZ with ⟨r, _, rfl⟩
    exact boolFiber_subset 𝒜 x I (hc_mem r)
  have h𝒢_h : #I + 1 ≤ familyHeight 𝒢 :=
    le_familyHeight_iff_exists_strictMono.mpr
      ⟨c, hc_mono, fun r ↦ mem_image_of_mem c (mem_univ r)⟩
  have habove_𝒢 : ∀ Z ∈ 𝒢, ∀ r, Z ⊂ d r := fun Z hZ r ↦ by
    rcases mem_image.mp hZ with ⟨q, _, rfl⟩
    have hq_le : q ≤ last :=
      Fin.le_iff_val_le_val.mpr (by dsimp [last]; have := q.isLt; omega)
    exact Finset.ssubset_of_subset_of_ssubset (hc_mono.monotone hq_le) (hd_above r)
  have hadd := familyHeight_add_le_of_chain_above h𝒢_sub d hd_mono hd_mem habove_𝒢
  have hcard_diff : #(univ \ I) = s - #I := by
    rw [card_sdiff_of_subset (subset_univ I), card_univ, Fintype.card_fin]
  have hI_le : #I ≤ s := by
    simpa [card_univ, Fintype.card_fin] using card_le_univ I
  omega

/-- **Unified Boolean-fiber theorem**: for any `s : ℕ` and any union-closed family `𝒜` of height
at most `s` containing `B₀, ..., B_{s-1}` with private coordinates `x₀, ..., x_{s-1}`, every
`A ∈ 𝒜` has nonempty support `I(A)` and satisfies `A ⊆ S_{I(A)}`, each nonempty fiber `𝒜_I`
has maximum `S_I` and height at most `|I|`, and each singleton fiber equals `{B_i}`. -/
theorem booleanFiber_properties_of_familyHeight_le {s : ℕ} {𝒜 : Finset (Finset α)}
    (h𝒜 : 𝒜.IsUnionClosed) (hh : familyHeight 𝒜 ≤ s)
    {B : Fin s → Finset α} {x : Fin s → α}
    (hB : ∀ i, B i ∈ 𝒜) (hpriv : ∀ i j, x i ∈ B j ↔ j = i) :
    (∀ A ∈ 𝒜, (privSupport x A).Nonempty ∧ A ⊆ coverSpan B (privSupport x A)) ∧
      (∀ I : Finset (Fin s), I.Nonempty →
        coverSpan B I ∈ boolFiber 𝒜 x I ∧ ∀ A ∈ boolFiber 𝒜 x I, A ⊆ coverSpan B I) ∧
      (∀ I : Finset (Fin s), familyHeight (boolFiber 𝒜 x I) ≤ #I) ∧
      (∀ i : Fin s, boolFiber 𝒜 x {i} = {B i}) := by
  have hsup_ne : ∀ A ∈ 𝒜, (privSupport x A).Nonempty := fun _ hA ↦
    privSupport_nonempty_of_familyHeight_le h𝒜 hh hB hpriv hA
  have hsub_span : ∀ A ∈ 𝒜, A ⊆ coverSpan B (privSupport x A) := fun _ hA ↦
    subset_coverSpan_of_familyHeight_le h𝒜 hh hB hpriv hA
  have hfiber_max : ∀ I : Finset (Fin s), I.Nonempty →
      coverSpan B I ∈ boolFiber 𝒜 x I ∧ ∀ A ∈ boolFiber 𝒜 x I, A ⊆ coverSpan B I := by
    intro I hI
    refine ⟨coverSpan_mem_boolFiber h𝒜 hB hpriv hI, fun A hA ↦ ?_⟩
    rcases mem_boolFiber_iff.mp hA with ⟨hAmem, hAI⟩
    simpa [hAI] using hsub_span A hAmem
  have hfiber_height : ∀ I : Finset (Fin s), familyHeight (boolFiber 𝒜 x I) ≤ #I :=
    familyHeight_boolFiber_le_of_familyHeight_le h𝒜 hh hB hpriv
  have hsingleton : ∀ i : Fin s, boolFiber 𝒜 x {i} = {B i} := by
    intro i
    have hBi_mem : B i ∈ boolFiber 𝒜 x {i} := by
      simpa using (hfiber_max {i} (singleton_nonempty i)).1
    ext A
    rw [mem_singleton]
    refine ⟨fun hA ↦ ?_, fun hA ↦ hA ▸ hBi_mem⟩
    have hsub : A ⊆ B i := by
      simpa using (hfiber_max {i} (singleton_nonempty i)).2 A hA
    by_contra hne
    have hssub : A ⊂ B i := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
    have h2 : 2 ≤ familyHeight (boolFiber 𝒜 x {i}) :=
      le_familyHeight_iff_exists_strictMono.mpr
        ⟨fun r : Fin 2 ↦ if r = 0 then A else B i,
          fun r₁ r₂ hr ↦ by fin_cases r₁ <;> fin_cases r₂ <;> simp_all,
          fun r ↦ by
            fin_cases r
            · exact hA
            · exact hBi_mem⟩
    have h1 : familyHeight (boolFiber 𝒜 x {i}) ≤ 1 := by
      simpa using hfiber_height {i}
    omega
  exact ⟨fun A hA ↦ ⟨hsup_ne A hA, hsub_span A hA⟩, hfiber_max, hfiber_height, hsingleton⟩

/-- **Saturated Boolean fibers (`s = 5`)**: under five basis sets `B : Fin 5 → ℱ` with private
coordinates `x : Fin 5 → α` (`x i ∈ B j ↔ j = i`), every `A ∈ ℱ` has nonempty private support
and satisfies `A ⊆ S_{I(A)}`, every nonempty fiber `ℱ_I` has maximum `S_I` and height at most
`|I|`, and `ℱ_∅` is empty (hence has height `0`). -/
theorem IsMinimalCounterexample.booleanFiber_properties {ℱ : Finset (Finset α)}
    (hmin : IsMinimalCounterexample 5 ℱ)
    {B : Fin 5 → Finset α} {x : Fin 5 → α}
    (hB : ∀ i, B i ∈ ℱ) (hpriv : ∀ i j, x i ∈ B j ↔ j = i) :
    (∀ A ∈ ℱ, (privSupport x A).Nonempty ∧ A ⊆ coverSpan B (privSupport x A)) ∧
      (∀ I : Finset (Fin 5), I.Nonempty →
        coverSpan B I ∈ boolFiber ℱ x I ∧ ∀ A ∈ boolFiber ℱ x I, A ⊆ coverSpan B I) ∧
      (∀ I : Finset (Fin 5), familyHeight (boolFiber ℱ x I) ≤ #I) ∧
      familyHeight (boolFiber ℱ x ∅) = 0 := by
  obtain ⟨h1, h2, h3, _⟩ := booleanFiber_properties_of_familyHeight_le
    hmin.isUnionClosed hmin.familyHeight_le hB hpriv
  have h0 : familyHeight (boolFiber ℱ x ∅) = 0 := by
    have := h3 ∅
    simp only [card_empty] at this
    omega
  exact ⟨h1, h2, h3, h0⟩

/-- **Singleton Boolean fibers (`s = 5`)**: for each `i : Fin 5`, the singleton-support fiber
`ℱ_{\{i\}}` equals `{B_i}`. -/
theorem IsMinimalCounterexample.booleanFiber_singleton_eq {ℱ : Finset (Finset α)}
    (hmin : IsMinimalCounterexample 5 ℱ)
    {B : Fin 5 → Finset α} {x : Fin 5 → α}
    (hB : ∀ i, B i ∈ ℱ) (hpriv : ∀ i j, x i ∈ B j ↔ j = i) (i : Fin 5) :
    boolFiber ℱ x {i} = {B i} :=
  (booleanFiber_properties_of_familyHeight_le hmin.isUnionClosed
    hmin.familyHeight_le hB hpriv).2.2.2 i

/-- When `B : Fin 4 → ℱ` spans a proper subset `V = ⋃ i, B i ≠ groundSet ℱ`, the sub-family
`𝒜 = {A ∈ ℱ | A ⊆ V}` is union-closed of height at most `4`. -/
theorem IsMinimalCounterexample.familyHeight_filter_subset_coverSpan_le_four
    {ℱ : Finset (Finset α)} (hmin : IsMinimalCounterexample 5 ℱ)
    {B : Fin 4 → Finset α} (hB : ∀ i, B i ∈ ℱ) (hV : univ.biUnion B ≠ groundSet ℱ) :
    familyHeight (ℱ.filter (· ⊆ univ.biUnion B)) ≤ 4 := by
  let V := univ.biUnion B
  let 𝒜 := ℱ.filter (· ⊆ V)
  have hV_sub : V ⊆ groundSet ℱ :=
    biUnion_subset.mpr fun i _ ↦ subset_groundSet_of_mem (hB i)
  have hV_ssub : V ⊂ groundSet ℱ := Finset.ssubset_iff_subset_ne.mpr ⟨hV_sub, hV⟩
  have hadd := familyHeight_add_le_of_chain_above
    (𝒢 := 𝒜) (filter_subset _ ℱ)
    (fun _ : Fin 1 ↦ groundSet ℱ)
    (fun i j hij ↦ absurd hij (by fin_cases i; fin_cases j; exact lt_irrefl _))
    (fun _ ↦ hmin.isUnionClosed.biUnion_self_mem hmin.nonempty)
    (fun A hA _ ↦ Finset.ssubset_of_subset_of_ssubset (mem_filter.mp hA).2 hV_ssub)
  have h5 := hmin.familyHeight_le
  change familyHeight 𝒜 ≤ 4
  change familyHeight 𝒜 + 1 ≤ familyHeight ℱ at hadd
  omega

/-- **Boolean-fiber properties for a nonfull four-cover (`V ≠ U`)**: for `B : Fin 4 → ℱ` with
`V = ⋃ i, B i ≠ groundSet ℱ` and private coordinates `x : Fin 4 → α`, let `𝒜 = {A ∈ ℱ | A ⊆ V}`.
Then `𝒜` is union-closed, every `A ∈ 𝒜` has nonempty support `I(A)` with `A ⊆ S_{I(A)}`, every
nonempty fiber `𝒜_I` has maximum `S_I`, and `H(𝒜_I) ≤ |I|` for all `I`. -/
theorem IsMinimalCounterexample.booleanFiber_properties_four {ℱ : Finset (Finset α)}
    (hmin : IsMinimalCounterexample 5 ℱ)
    {B : Fin 4 → Finset α} {x : Fin 4 → α}
    (hB : ∀ i, B i ∈ ℱ) (hV : univ.biUnion B ≠ groundSet ℱ)
    (hpriv : ∀ i j, x i ∈ B j ↔ j = i) :
    let 𝒜 := ℱ.filter (· ⊆ univ.biUnion B)
    𝒜.IsUnionClosed ∧
      (∀ A ∈ 𝒜, (privSupport x A).Nonempty ∧ A ⊆ coverSpan B (privSupport x A)) ∧
      (∀ I : Finset (Fin 4), I.Nonempty →
        coverSpan B I ∈ boolFiber 𝒜 x I ∧ ∀ A ∈ boolFiber 𝒜 x I, A ⊆ coverSpan B I) ∧
      (∀ I : Finset (Fin 4), familyHeight (boolFiber 𝒜 x I) ≤ #I) ∧
      (∀ i : Fin 4, boolFiber 𝒜 x {i} = {B i}) := by
  intro 𝒜
  have h𝒜_uc : 𝒜.IsUnionClosed := by
    rw [Finset.isUnionClosed_iff]
    intro A₁ hA₁ A₂ hA₂
    rcases mem_filter.mp hA₁ with ⟨hA₁F, hA₁V⟩
    rcases mem_filter.mp hA₂ with ⟨hA₂F, hA₂V⟩
    exact mem_filter.mpr ⟨hmin.isUnionClosed.union_mem hA₁F hA₂F, union_subset hA₁V hA₂V⟩
  have h𝒜_hh : familyHeight 𝒜 ≤ 4 :=
    hmin.familyHeight_filter_subset_coverSpan_le_four hB hV
  have hB_𝒜 : ∀ i, B i ∈ 𝒜 := fun i ↦
    mem_filter.mpr ⟨hB i, subset_biUnion_of_mem B (mem_univ i)⟩
  exact ⟨h𝒜_uc, booleanFiber_properties_of_familyHeight_le h𝒜_uc h𝒜_hh hB_𝒜 hpriv⟩

end BooleanFibers

/-! ### 4. Nonprivate coordinates and basis supports under a five-cover -/

section NonprivateSupport

variable [DecidableEq α]

/-- The set `R₀ = U \ X` of nonprivate coordinates outside a private coordinate set `X`. -/
@[expose] def nonprivateSet (ℱ : Finset (Finset α)) (X : Finset α) : Finset α :=
  groundSet ℱ \ X

lemma nonprivateSet_def (ℱ : Finset (Finset α)) (X : Finset α) :
    nonprivateSet ℱ X = groundSet ℱ \ X := by
  rfl

@[simp]
lemma mem_nonprivateSet_iff {ℱ : Finset (Finset α)} {X : Finset α} {u : α} :
    u ∈ nonprivateSet ℱ X ↔ u ∈ groundSet ℱ ∧ u ∉ X := by
  simp [nonprivateSet]

/-- The basis support `σ(u) = {i : Fin s | u ∈ B_i}` of a coordinate `u` relative to `B`. -/
@[expose] def basisSupport {s : ℕ} (B : Fin s → Finset α) (u : α) : Finset (Fin s) :=
  univ.filter (fun i ↦ u ∈ B i)

lemma basisSupport_def {s : ℕ} (B : Fin s → Finset α) (u : α) :
    basisSupport B u = univ.filter (fun i ↦ u ∈ B i) := by
  rfl

@[simp]
lemma mem_basisSupport_iff {s : ℕ} {B : Fin s → Finset α} {u : α} {i : Fin s} :
    i ∈ basisSupport B u ↔ u ∈ B i := by
  simp [basisSupport]

/-- Under five basis sets `B : Fin 5 → ℱ` with private coordinates `x : Fin 5 → α`, the span
`⋃ i, B_i` equals `groundSet ℱ`. -/
theorem IsMinimalCounterexample.biUnion_eq_groundSet_of_five {ℱ : Finset (Finset α)}
    (hmin : IsMinimalCounterexample 5 ℱ)
    {B : Fin 5 → Finset α} {x : Fin 5 → α}
    (hB : ∀ i, B i ∈ ℱ) (hpriv : ∀ i j, x i ∈ B j ↔ j = i) :
    univ.biUnion B = groundSet ℱ := by
  refine Subset.antisymm (biUnion_subset.mpr fun i _ ↦ subset_groundSet_of_mem (hB i)) ?_
  intro u hu
  rcases mem_groundSet_iff.mp hu with ⟨A, hA, huA⟩
  have hsub := (hmin.booleanFiber_properties hB hpriv).1 A hA
  exact coverSpan_mono B (subset_univ _) (hsub.2 huA)

/-- In a `5`-minimal counterexample with five basis sets `B : Fin 5 → ℱ` and private coordinates
`x : Fin 5 → α`, there is at least one nonprivate coordinate (`1 ≤ |R₀|`). -/
theorem IsMinimalCounterexample.one_le_card_nonprivateSet {ℱ : Finset (Finset α)}
    (hmin : IsMinimalCounterexample 5 ℱ)
    {B : Fin 5 → Finset α} {x : Fin 5 → α}
    (hB : ∀ i, B i ∈ ℱ) (hpriv : ∀ i j, x i ∈ B j ↔ j = i) :
    1 ≤ #(nonprivateSet ℱ (univ.image x)) := by
  by_contra hlt
  have hR0 : nonprivateSet ℱ (univ.image x) = ∅ := card_eq_zero.mp (by omega)
  have hU_sub : groundSet ℱ ⊆ univ.image x := by
    intro u hu
    by_contra hnu
    have hmem : u ∈ nonprivateSet ℱ (univ.image x) := mem_nonprivateSet_iff.mpr ⟨hu, hnu⟩
    rw [hR0] at hmem
    exact notMem_empty u hmem
  have hBi_eq : ∀ j : Fin 5, B j = {x j} := fun j ↦ by
    ext u
    rw [mem_singleton]
    refine ⟨fun huB ↦ ?_, fun hu ↦ hu ▸ (hpriv j j).mpr rfl⟩
    have huU : u ∈ groundSet ℱ := subset_groundSet_of_mem (hB j) huB
    rcases mem_image.mp (hU_sub huU) with ⟨i, _, rfl⟩
    exact congrArg x ((hpriv i j).mp huB).symm
  have hspan_eq : ∀ I : Finset (Fin 5), coverSpan B I = I.image x := fun I ↦ by
    ext u
    simp only [mem_coverSpan_iff, mem_image, hBi_eq, mem_singleton]
    exact ⟨fun ⟨i, hiI, heq⟩ ↦ ⟨i, hiI, heq.symm⟩, fun ⟨i, hiI, heq⟩ ↦ ⟨i, hiI, heq.symm⟩⟩
  let ℐ : Finset (Finset (Fin 5)) := (univ : Finset (Fin 5)).powerset.erase ∅
  have hℱ_eq : ℱ = ℐ.image (coverSpan B) := by
    ext A
    simp only [mem_image, mem_erase, mem_powerset, subset_univ, and_true, ℐ]
    constructor
    · intro hA
      have hprop := (hmin.booleanFiber_properties hB hpriv).1 A hA
      refine ⟨privSupport x A, hprop.1.ne_empty, Subset.antisymm ?_ hprop.2⟩
      rw [hspan_eq]
      intro u hu
      rcases mem_image.mp hu with ⟨i, hi, rfl⟩
      exact mem_privSupport_iff.mp hi
    · rintro ⟨I, hIne, rfl⟩
      exact coverSpan_mem hmin.isUnionClosed hB (nonempty_iff_ne_empty.mpr hIne)
  have hcard_ℐ : #ℐ = 31 := by
    have hpow : #((univ : Finset (Fin 5)).powerset) = 32 := by
      rw [card_powerset, card_univ, Fintype.card_fin]
      decide
    have h0_mem : (∅ : Finset (Fin 5)) ∈ (univ : Finset (Fin 5)).powerset :=
      mem_powerset.mpr (empty_subset _)
    rw [show ℐ = (univ : Finset (Fin 5)).powerset.erase ∅ from rfl,
      card_erase_of_mem h0_mem, hpow]
  have hcard_ℱ : #ℱ = 31 := by
    rw [hℱ_eq, card_image_of_injective ℐ (coverSpan_injective hpriv), hcard_ℐ]
  have heven := hmin.even_card
  rw [hcard_ℱ] at heven
  exact absurd heven (by decide)

/-- **Coatom tops**: for every `i : Fin 5`, `S_{[5] \ {i}} = U \ {x_i} = C_{x_i}`. -/
theorem IsMinimalCounterexample.coverSpan_erase_eq_coatom {ℱ : Finset (Finset α)}
    (hmin : IsMinimalCounterexample 5 ℱ)
    {B : Fin 5 → Finset α} {x : Fin 5 → α}
    (hB : ∀ i, B i ∈ ℱ) (hxK : ∀ i, x i ∈ criticalSet ℱ)
    (hpriv : ∀ i j, x i ∈ B j ↔ j = i) (i : Fin 5) :
    coverSpan B (univ.erase i) = groundSet ℱ \ {x i} := by
  refine Subset.antisymm ?_ ?_
  · intro u hu
    rcases mem_coverSpan_iff.mp hu with ⟨j, hj, huB⟩
    rw [mem_erase] at hj
    refine mem_sdiff.mpr ⟨subset_groundSet_of_mem (hB j) huB, fun hu_eq ↦ ?_⟩
    rw [mem_singleton] at hu_eq
    subst hu_eq
    exact hj.1 ((hpriv i j).mp huB)
  · have hC : maxAvoiding ℱ (x i) = groundSet ℱ \ {x i} :=
      hmin.maxAvoiding_eq_sdiff_singleton_of_mem_criticalSet (hxK i)
    have hCmem : maxAvoiding ℱ (x i) ∈ ℱ :=
      hmin.maxAvoiding_mem (x i)
    have hCsub := (hmin.booleanFiber_properties hB hpriv).1 (maxAvoiding ℱ (x i)) hCmem
    have hsup : privSupport x (maxAvoiding ℱ (x i)) = univ.erase i := by
      ext j
      rw [mem_privSupport_iff, hC, mem_sdiff, mem_singleton, mem_erase, and_iff_left (mem_univ j)]
      refine ⟨fun ⟨_, hne⟩ hji ↦ hne (congrArg x hji), fun hji ↦ ?_⟩
      refine ⟨criticalSet_subset_groundSet ℱ (hxK j), fun hxj_eq ↦ ?_⟩
      have hxjB : x j ∈ B i := hxj_eq ▸ (hpriv i i).mpr rfl
      exact hji ((hpriv j i).mp hxjB).symm
    rw [← hC, ← hsup]
    exact hCsub.2

/-- **Nonprivate support lower bound**: every nonprivate coordinate `u ∈ R₀` lies in at least
two basis sets (`2 ≤ |σ(u)|`). -/
theorem IsMinimalCounterexample.two_le_card_basisSupport {ℱ : Finset (Finset α)}
    (hmin : IsMinimalCounterexample 5 ℱ)
    {B : Fin 5 → Finset α} {x : Fin 5 → α}
    (hB : ∀ i, B i ∈ ℱ) (hxK : ∀ i, x i ∈ criticalSet ℱ)
    (hpriv : ∀ i j, x i ∈ B j ↔ j = i)
    {u : α} (hu : u ∈ nonprivateSet ℱ (univ.image x)) :
    2 ≤ #(basisSupport B u) := by
  rcases mem_nonprivateSet_iff.mp hu with ⟨huU, huX⟩
  have hUeq : univ.biUnion B = groundSet ℱ :=
    hmin.biUnion_eq_groundSet_of_five hB hpriv
  have hne : (basisSupport B u).Nonempty := by
    rw [← hUeq] at huU
    rcases mem_biUnion.mp huU with ⟨i, _, hui⟩
    exact ⟨i, mem_basisSupport_iff.mpr hui⟩
  by_contra hlt
  have hcard1 : #(basisSupport B u) = 1 := by
    have hpos := card_pos.mpr hne
    omega
  obtain ⟨i, hi_eq⟩ := card_eq_one.mp hcard1
  have hu_coatom : u ∈ groundSet ℱ \ {x i} := by
    refine mem_sdiff.mpr ⟨huU, fun hux ↦ ?_⟩
    rw [mem_singleton] at hux
    exact huX (mem_image.mpr ⟨i, mem_univ i, hux.symm⟩)
  rw [← hmin.coverSpan_erase_eq_coatom hB hxK hpriv i, mem_coverSpan_iff] at hu_coatom
  rcases hu_coatom with ⟨j, hj, huBj⟩
  have hj_sup : j ∈ basisSupport B u := mem_basisSupport_iff.mpr huBj
  rw [hi_eq, mem_singleton] at hj_sup
  exact (mem_erase.mp hj).1 hj_sup

end NonprivateSupport

end Papers.arxiv_2608_25147
