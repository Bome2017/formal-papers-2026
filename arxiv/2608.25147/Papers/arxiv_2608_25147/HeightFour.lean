module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Chenxiao Tian, "Frankl's Union-Closed Sets Conjecture: Height Four and Structural Reductions
at Height Five", arXiv:2608.25147, https://arxiv.org/abs/2608.25147. Original paper copyright
(c) 2026 Chenxiao Tian, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2608_25147.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

/-!
# Section 3, Theorem 1.1, and Corollary 1.2: Frankl's Conjecture at Height Four

This module formalizes the double-avoidance fiber `𝒢_{xy}` and its top `T_{xy}`, the extremal
bound and uniqueness characterization for height-two union-closed families, the nonexistence of
`4`-minimal (and hence `4`-height) counterexamples via three-coordinate cube cell counts `M_{ijk}`,
the height-four case of Frankl's conjecture in the empty-set-free normalization, and the bottom-
element height-five corollary. It also records concrete witnesses on `Fin 3` and `Fin 4`.

## Main declarations

- `doubleAvoidFiber`, `doubleAvoidTop`: the double-avoidance fiber `𝒢_{xy}` and its
  union `T_{xy} = ⋃ 𝒢_{xy}`.
- `pairwiseDisjoint_sdiff_of_isUnionClosed_of_familyHeight_le_two`,
  `card_le_card_groundSet_add_one_of_familyHeight_le_two`,
  `eq_insert_image_erase_of_familyHeight_le_two_of_card_eq`: height-two
  extremal bound `|𝒢| ≤ |⋃ 𝒢| + 1` and equality characterization.
- `cubeCount`: three-coordinate cell count `M_{ijk}`.
- `not_isMinimalCounterexample_four`, `not_isHeightCounterexample_four`:
  impossibility of a `4`-minimal or `4`-height counterexample.
- `exists_two_mul_memberFreq_gt_of_familyHeight_le_four`: Frankl's conjecture for nonempty
  empty-set-free union-closed families of height at most four.
- `exists_card_le_two_mul_memberFreq_of_empty_mem_of_familyHeight_le_five`: classical half-
  frequency conclusion for nontrivial union-closed families containing `∅` of height at most five.
- `exampleHeightFourFamily`, `exampleHeightFiveFamily`: concrete non-vacuity
  witnesses on `Fin 4`.

## Source correspondence

- Section 3, Equation:
  `doubleAvoidFiber`, `doubleAvoidTop`, `isUnionClosed_doubleAvoidFiber`,
  `doubleAvoidTop_mem`.
- Section 3, Lemma 3.1:
  `pairwiseDisjoint_sdiff_of_isUnionClosed_of_familyHeight_le_two`,
  `card_le_card_groundSet_add_one_of_familyHeight_le_two`,
  `eq_insert_image_erase_of_familyHeight_le_two_of_card_eq`.
- Section 3, Equations:
  `IsMinimalCounterexample.doubleAvoidFiber_familyHeight_add_two_le`,
  `cubeCount`, `not_isMinimalCounterexample_four`,
  `not_isHeightCounterexample_four`.
- Section 1, Theorem 1.1:
  `exists_two_mul_memberFreq_gt_of_familyHeight_le_four`.
- Section 1, Corollary 1.2:
  `exists_card_le_two_mul_memberFreq_of_empty_mem_of_familyHeight_le_five`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_25147

open Finset

variable {α : Type*}

private lemma sdiff_pair_eq_erase_erase [DecidableEq α] (s : Finset α) (x y : α) :
    s \ {x, y} = (s.erase x).erase y := by
  ext a
  simp only [mem_sdiff, mem_insert, mem_singleton, mem_erase]
  tauto

private lemma card_sdiff_pair_of_mem [DecidableEq α] {s : Finset α} {x y : α}
    (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≠ y) :
    #(s \ {x, y}) = #s - 2 := by
  rw [sdiff_pair_eq_erase_erase, card_erase_of_mem (mem_erase.mpr ⟨hxy.symm, hy⟩),
    card_erase_of_mem hx]
  omega

/-! ### 1. Double-avoidance fiber `𝒢_{xy}` and top `T_{xy}` -/

section DoubleAvoid

variable [DecidableEq α]

/-- The double-avoidance fiber `𝒢_{xy} = {A ∈ ℱ | x ∉ A ∧ y ∉ A}`. -/
@[expose] def doubleAvoidFiber (ℱ : Finset (Finset α)) (x y : α) : Finset (Finset α) :=
  ℱ.filter (fun A ↦ x ∉ A ∧ y ∉ A)

lemma doubleAvoidFiber_def (ℱ : Finset (Finset α)) (x y : α) :
    doubleAvoidFiber ℱ x y = ℱ.filter (fun A ↦ x ∉ A ∧ y ∉ A) := by
  rfl

@[simp]
lemma mem_doubleAvoidFiber_iff {ℱ : Finset (Finset α)} {x y : α} {A : Finset α} :
    A ∈ doubleAvoidFiber ℱ x y ↔ A ∈ ℱ ∧ x ∉ A ∧ y ∉ A := by
  simp [doubleAvoidFiber]

lemma doubleAvoidFiber_subset (ℱ : Finset (Finset α)) (x y : α) :
    doubleAvoidFiber ℱ x y ⊆ ℱ :=
  filter_subset _ _

lemma doubleAvoidFiber_comm (ℱ : Finset (Finset α)) (x y : α) :
    doubleAvoidFiber ℱ x y = doubleAvoidFiber ℱ y x := by
  ext A
  simp only [mem_doubleAvoidFiber_iff]
  tauto

lemma card_doubleAvoidFiber_eq_cellCount (ℱ : Finset (Finset α)) (x y : α) :
    #(doubleAvoidFiber ℱ x y) = cellCount ℱ x y false false := by
  rw [cellCount_false_false_eq_card_filter, doubleAvoidFiber_def]

/-- The double-avoidance fiber `𝒢_{xy}` of a union-closed family `ℱ` is union-closed. -/
lemma isUnionClosed_doubleAvoidFiber {ℱ : Finset (Finset α)} (hℱ : ℱ.IsUnionClosed)
    (x y : α) : (doubleAvoidFiber ℱ x y).IsUnionClosed := by
  rw [Finset.isUnionClosed_iff]
  intro A hA B hB
  rw [mem_doubleAvoidFiber_iff] at hA hB ⊢
  exact ⟨hℱ.union_mem hA.1 hB.1, by simp [hA.2.1, hB.2.1], by simp [hA.2.2, hB.2.2]⟩

/-- The union `T_{xy} = ⋃ 𝒢_{xy}` of all members of `ℱ` avoiding both `x` and `y`. -/
@[expose] def doubleAvoidTop (ℱ : Finset (Finset α)) (x y : α) : Finset α :=
  (doubleAvoidFiber ℱ x y).biUnion id

lemma doubleAvoidTop_def (ℱ : Finset (Finset α)) (x y : α) :
    doubleAvoidTop ℱ x y = (doubleAvoidFiber ℱ x y).biUnion id := by
  rfl

lemma doubleAvoidTop_eq_groundSet (ℱ : Finset (Finset α)) (x y : α) :
    doubleAvoidTop ℱ x y = groundSet (doubleAvoidFiber ℱ x y) := by
  rw [doubleAvoidTop_def, groundSet_def]

lemma mem_doubleAvoidTop_iff {ℱ : Finset (Finset α)} {x y a : α} :
    a ∈ doubleAvoidTop ℱ x y ↔ ∃ A ∈ ℱ, x ∉ A ∧ y ∉ A ∧ a ∈ A := by
  rw [doubleAvoidTop_eq_groundSet, mem_groundSet_iff]
  simp only [mem_doubleAvoidFiber_iff, and_assoc]

lemma doubleAvoidTop_comm (ℱ : Finset (Finset α)) (x y : α) :
    doubleAvoidTop ℱ x y = doubleAvoidTop ℱ y x := by
  rw [doubleAvoidTop_eq_groundSet, doubleAvoidFiber_comm, ← doubleAvoidTop_eq_groundSet]

lemma subset_doubleAvoidTop {ℱ : Finset (Finset α)} {x y : α} {A : Finset α}
    (hA : A ∈ doubleAvoidFiber ℱ x y) : A ⊆ doubleAvoidTop ℱ x y := by
  rw [doubleAvoidTop_eq_groundSet]
  exact subset_groundSet_of_mem hA

lemma notMem_doubleAvoidTop_left (ℱ : Finset (Finset α)) (x y : α) :
    x ∉ doubleAvoidTop ℱ x y := by
  rw [mem_doubleAvoidTop_iff]
  rintro ⟨A, _, hx, _, hxA⟩
  exact hx hxA

lemma notMem_doubleAvoidTop_right (ℱ : Finset (Finset α)) (x y : α) :
    y ∉ doubleAvoidTop ℱ x y := by
  rw [mem_doubleAvoidTop_iff]
  rintro ⟨A, _, _, hy, hyA⟩
  exact hy hyA

lemma doubleAvoidTop_subset_sdiff (ℱ : Finset (Finset α)) (x y : α) :
    doubleAvoidTop ℱ x y ⊆ groundSet ℱ \ {x, y} := by
  intro a ha
  rcases mem_doubleAvoidTop_iff.mp ha with ⟨A, hA, hx, hy, haA⟩
  refine mem_sdiff.mpr ⟨mem_groundSet_iff.mpr ⟨A, hA, haA⟩, ?_⟩
  simp only [mem_insert, mem_singleton, not_or]
  exact ⟨fun h ↦ hx (h ▸ haA), fun h ↦ hy (h ▸ haA)⟩

/-- When the double-avoidance fiber `𝒢_{xy}` of a union-closed family `ℱ` is nonempty, its
union `T_{xy}` belongs to `𝒢_{xy}`. -/
lemma doubleAvoidTop_mem {ℱ : Finset (Finset α)} (hℱ : ℱ.IsUnionClosed) {x y : α}
    (hne : (doubleAvoidFiber ℱ x y).Nonempty) :
    doubleAvoidTop ℱ x y ∈ doubleAvoidFiber ℱ x y := by
  rw [doubleAvoidTop_eq_groundSet, groundSet_def]
  exact (isUnionClosed_doubleAvoidFiber hℱ x y).biUnion_self_mem hne

end DoubleAvoid

/-! ### 2. Height-two extremal bound and equality characterization -/

private lemma not_chain3_of_familyHeight_le_two {𝒢 : Finset (Finset α)}
    (hh : (familyHeight 𝒢) ≤ 2) {A B C : Finset α}
    (hA : A ∈ 𝒢) (hB : B ∈ 𝒢) (hC : C ∈ 𝒢) (hAB : A ⊂ B) (hBC : B ⊂ C) : False := by
  let c : Fin 3 → Finset α := fun i ↦ if i = 0 then A else if i = 1 then B else C
  have hc : StrictMono c := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij
    · exact hAB
    · exact hAB.trans hBC
    · exact hBC
  have hmem : ∀ i : Fin 3, c i ∈ 𝒢 := fun i ↦ by
    fin_cases i <;> assumption
  have hle : 3 ≤ (familyHeight 𝒢) := le_familyHeight_iff_exists_strictMono.mpr ⟨c, hc, hmem⟩
  omega

section HeightTwoExtremal

variable [DecidableEq α]

/-- If `T ∈ 𝒢` contains every member of `𝒢`, then `T` equals the ground set `⋃ 𝒢`. -/
lemma groundSet_eq_of_mem_of_forall_subset {𝒢 : Finset (Finset α)} {T : Finset α}
    (hT : T ∈ 𝒢) (hsub : ∀ A ∈ 𝒢, A ⊆ T) : (groundSet 𝒢) = T := by
  refine Subset.antisymm (fun x hx ↦ ?_) (subset_groundSet_of_mem hT)
  rcases mem_groundSet_iff.mp hx with ⟨A, hA, hxA⟩
  exact hsub A hA hxA

private lemma union_eq_groundSet_of_familyHeight_le_two {𝒢 : Finset (Finset α)}
    (h𝒢 : 𝒢.IsUnionClosed) (hh : familyHeight 𝒢 ≤ 2) {A B : Finset α}
    (hA : A ∈ 𝒢.erase (groundSet 𝒢)) (hB : B ∈ 𝒢.erase (groundSet 𝒢)) (hAB : A ≠ B) :
    A ∪ B = groundSet 𝒢 := by
  rcases mem_erase.mp hA with ⟨hAT, hAmem⟩
  rcases mem_erase.mp hB with ⟨hBT, hBmem⟩
  have hTmem : groundSet 𝒢 ∈ 𝒢 := h𝒢.biUnion_self_mem ⟨A, hAmem⟩
  have hAsub : A ⊂ groundSet 𝒢 :=
    Finset.ssubset_iff_subset_ne.mpr ⟨subset_groundSet_of_mem hAmem, hAT⟩
  have hBsub : B ⊂ groundSet 𝒢 :=
    Finset.ssubset_iff_subset_ne.mpr ⟨subset_groundSet_of_mem hBmem, hBT⟩
  have hnotBA : ¬ B ⊆ A := fun hBA ↦
    not_chain3_of_familyHeight_le_two hh hBmem hAmem hTmem
      (Finset.ssubset_iff_subset_ne.mpr ⟨hBA, hAB.symm⟩) hAsub
  have hABmem : A ∪ B ∈ 𝒢 := h𝒢.union_mem hAmem hBmem
  by_contra hne
  have hABsub : A ∪ B ⊂ groundSet 𝒢 :=
    Finset.ssubset_iff_subset_ne.mpr ⟨subset_groundSet_of_mem hABmem, hne⟩
  have hA_ssub_AB : A ⊂ A ∪ B :=
    Finset.ssubset_iff_subset_ne.mpr
      ⟨subset_union_left, fun heq ↦ hnotBA (heq ▸ subset_union_right)⟩
  exact not_chain3_of_familyHeight_le_two hh hAmem hABmem hTmem hA_ssub_AB hABsub

/-- In a finite union-closed family `𝒢` of height at most two, the complements `⋃ 𝒢 \ A` of
distinct proper members `A ∈ 𝒢.erase (⋃ 𝒢)` are pairwise disjoint. -/
theorem pairwiseDisjoint_sdiff_of_isUnionClosed_of_familyHeight_le_two
    {𝒢 : Finset (Finset α)} (h𝒢 : 𝒢.IsUnionClosed) (hh : familyHeight 𝒢 ≤ 2) :
    (𝒢.erase (groundSet 𝒢) : Set (Finset α)).PairwiseDisjoint (fun A ↦ groundSet 𝒢 \ A) := by
  intro A hA B hB hAB
  rw [coe_erase, Set.mem_sdiff, mem_coe] at hA hB
  have hAm : A ∈ 𝒢.erase (groundSet 𝒢) := mem_erase.mpr ⟨by simpa using hA.2, hA.1⟩
  have hBm : B ∈ 𝒢.erase (groundSet 𝒢) := mem_erase.mpr ⟨by simpa using hB.2, hB.1⟩
  have hunion : A ∪ B = groundSet 𝒢 :=
    union_eq_groundSet_of_familyHeight_le_two h𝒢 hh hAm hBm hAB
  change Disjoint (groundSet 𝒢 \ A) (groundSet 𝒢 \ B)
  rw [disjoint_left]
  intro x hxA hxB
  rw [mem_sdiff] at hxA hxB
  have hxU : x ∈ A ∪ B := hunion ▸ hxA.1
  rcases mem_union.mp hxU with h | h
  · exact hxA.2 h
  · exact hxB.2 h

/-- **Height-two extremal bound**: every finite union-closed family `𝒢` of height at most two
satisfies `|𝒢| ≤ |⋃ 𝒢| + 1`. -/
theorem card_le_card_groundSet_add_one_of_familyHeight_le_two
    {𝒢 : Finset (Finset α)} (h𝒢 : 𝒢.IsUnionClosed) (hh : familyHeight 𝒢 ≤ 2) :
    #𝒢 ≤ #(groundSet 𝒢) + 1 := by
  by_cases hne : 𝒢.Nonempty
  · have hTmem : groundSet 𝒢 ∈ 𝒢 := h𝒢.biUnion_self_mem hne
    have hdisj := pairwiseDisjoint_sdiff_of_isUnionClosed_of_familyHeight_le_two h𝒢 hh
    let 𝒮 := 𝒢.erase (groundSet 𝒢)
    have hge1 : ∀ A ∈ 𝒮, 1 ≤ #(groundSet 𝒢 \ A) := fun A hA ↦ by
      rcases mem_erase.mp hA with ⟨hAT, hAmem⟩
      have hss : A ⊂ groundSet 𝒢 :=
        Finset.ssubset_iff_subset_ne.mpr ⟨subset_groundSet_of_mem hAmem, hAT⟩
      exact card_pos.mpr (sdiff_nonempty.mpr hss.not_subset)
    have hsum_le : #𝒮 ≤ ∑ A ∈ 𝒮, #(groundSet 𝒢 \ A) := by
      calc
        #𝒮 = ∑ _ ∈ 𝒮, 1 := by simp
        _ ≤ ∑ A ∈ 𝒮, #(groundSet 𝒢 \ A) := sum_le_sum hge1
    have hbi_eq : ∑ A ∈ 𝒮, #(groundSet 𝒢 \ A) = #(𝒮.biUnion (fun A ↦ groundSet 𝒢 \ A)) :=
      (card_biUnion hdisj).symm
    have hbi_sub : 𝒮.biUnion (fun A ↦ groundSet 𝒢 \ A) ⊆ groundSet 𝒢 :=
      biUnion_subset.mpr (fun _ _ ↦ sdiff_subset)
    have h𝒮_le : #𝒮 ≤ #(groundSet 𝒢) :=
      hsum_le.trans (hbi_eq ▸ card_le_card hbi_sub)
    have hcard : #𝒮 + 1 = #𝒢 := by
      rw [show 𝒮 = 𝒢.erase (groundSet 𝒢) from rfl, card_erase_add_one hTmem]
    omega
  · rw [not_nonempty_iff_eq_empty] at hne
    subst hne
    simp

/-- **Height-two equality characterization**: if a finite union-closed family `𝒢` of height at
most two achieves `|𝒢| = |⋃ 𝒢| + 1`, then `𝒢` consists of `T = ⋃ 𝒢` together with all coatoms
`T \ {a}` for `a ∈ T`. -/
theorem eq_insert_image_erase_of_familyHeight_le_two_of_card_eq
    {𝒢 : Finset (Finset α)} (h𝒢 : 𝒢.IsUnionClosed) (hh : familyHeight 𝒢 ≤ 2)
    (hcard : #𝒢 = #(groundSet 𝒢) + 1) :
    𝒢 = insert (groundSet 𝒢) ((groundSet 𝒢).image (fun a ↦ (groundSet 𝒢).erase a)) := by
  have hne : 𝒢.Nonempty := card_pos.mp (by omega)
  have hTmem : groundSet 𝒢 ∈ 𝒢 := h𝒢.biUnion_self_mem hne
  let T := groundSet 𝒢
  let 𝒮 := 𝒢.erase T
  have h𝒮_card : #𝒮 = #T := by
    have h1 : #𝒮 + 1 = #𝒢 := card_erase_add_one hTmem
    change #𝒢 = #T + 1 at hcard
    omega
  have hdisj := pairwiseDisjoint_sdiff_of_isUnionClosed_of_familyHeight_le_two h𝒢 hh
  have hge1 : ∀ A ∈ 𝒮, 1 ≤ #(T \ A) := fun A hA ↦ by
    rcases mem_erase.mp hA with ⟨hAT, hAmem⟩
    have hss : A ⊂ T := Finset.ssubset_iff_subset_ne.mpr ⟨subset_groundSet_of_mem hAmem, hAT⟩
    exact card_pos.mpr (sdiff_nonempty.mpr hss.not_subset)
  have hsum_ge : #T ≤ ∑ A ∈ 𝒮, #(T \ A) := by
    calc
      #T = ∑ _ ∈ 𝒮, 1 := by simp [h𝒮_card]
      _ ≤ ∑ A ∈ 𝒮, #(T \ A) := sum_le_sum hge1
  have hbi_eq : ∑ A ∈ 𝒮, #(T \ A) = #(𝒮.biUnion (fun A ↦ T \ A)) :=
    (card_biUnion hdisj).symm
  have hbi_sub : 𝒮.biUnion (fun A ↦ T \ A) ⊆ T :=
    biUnion_subset.mpr (fun _ _ ↦ sdiff_subset)
  have hbi_card_le : #(𝒮.biUnion (fun A ↦ T \ A)) ≤ #T := card_le_card hbi_sub
  have hbi_T : 𝒮.biUnion (fun A ↦ T \ A) = T :=
    eq_of_subset_of_card_le hbi_sub (by omega)
  have hsum_eq : ∑ _ ∈ 𝒮, 1 = ∑ A ∈ 𝒮, #(T \ A) := by
    have h2 : ∑ _ ∈ 𝒮, 1 = #T := by simp [h𝒮_card]
    omega
  have hcard_one : ∀ A ∈ 𝒮, #(T \ A) = 1 := fun A hA ↦
    ((sum_eq_sum_iff_of_le hge1).mp hsum_eq A hA).symm
  have herase_of_sdiff_eq : ∀ {A : Finset α} {a : α}, A ⊆ T → T \ A = {a} →
      a ∈ T ∧ A = T.erase a := by
    intro A a hAT hsdiff
    have haT : a ∈ T := sdiff_subset (hsdiff ▸ mem_singleton_self a)
    refine ⟨haT, ?_⟩
    ext x
    simp only [mem_erase]
    constructor
    · intro hxA
      refine ⟨fun hxa ↦ ?_, hAT hxA⟩
      have hx_sdiff : x ∈ T \ A := hsdiff ▸ (hxa ▸ mem_singleton_self a)
      exact (mem_sdiff.mp hx_sdiff).2 hxA
    · rintro ⟨hxa, hxT⟩
      by_contra hxA
      have hx_sdiff : x ∈ T \ A := mem_sdiff.mpr ⟨hxT, hxA⟩
      rw [hsdiff, mem_singleton] at hx_sdiff
      exact hxa hx_sdiff
  ext A
  simp only [mem_insert, mem_image]
  constructor
  · intro hA
    by_cases hAT : A = T
    · exact Or.inl hAT
    · right
      have hA𝒮 : A ∈ 𝒮 := mem_erase.mpr ⟨hAT, hA⟩
      obtain ⟨a, ha⟩ := card_eq_one.mp (hcard_one A hA𝒮)
      obtain ⟨haT, hAeq⟩ := herase_of_sdiff_eq (subset_groundSet_of_mem hA) ha
      exact ⟨a, haT, hAeq.symm⟩
  · rintro (rfl | ⟨a, haT, rfl⟩)
    · exact hTmem
    · have ha_bi : a ∈ 𝒮.biUnion (fun B ↦ T \ B) := by
        rw [hbi_T]
        exact haT
      rcases mem_biUnion.mp ha_bi with ⟨B, hB, haB⟩
      obtain ⟨b, hb⟩ := card_eq_one.mp (hcard_one B hB)
      have hab : a = b := by
        rw [hb, mem_singleton] at haB
        exact haB
      subst hab
      obtain ⟨_, hBeq⟩ := herase_of_sdiff_eq (subset_groundSet_of_mem (erase_subset _ _ hB)) hb
      rw [← hBeq]
      exact erase_subset _ _ hB

end HeightTwoExtremal

/-! ### 3. Three-coordinate cube cell counts and height-four contradiction -/

section HeightFour

variable [DecidableEq α]

/-- The three-coordinate cube cell count
`M_{ijk} = |{A ∈ ℱ | 1_{x ∈ A} = i, 1_{y ∈ A} = j, 1_{z ∈ A} = k}|`
with Boolean indicators `ix, iy, iz : Bool`. -/
@[expose] def cubeCount (ℱ : Finset (Finset α)) (x y z : α) (ix iy iz : Bool) : ℕ :=
  #(ℱ.filter (fun A ↦ decide (x ∈ A) = ix ∧ decide (y ∈ A) = iy ∧ decide (z ∈ A) = iz))

lemma cubeCount_def (ℱ : Finset (Finset α)) (x y z : α) (ix iy iz : Bool) :
    cubeCount ℱ x y z ix iy iz =
      #(ℱ.filter (fun A ↦ decide (x ∈ A) = ix ∧ decide (y ∈ A) = iy ∧ decide (z ∈ A) = iz)) := by
  rfl

lemma cubeCount_swap_left (ℱ : Finset (Finset α)) (x y z : α) (ix iy iz : Bool) :
    cubeCount ℱ x y z ix iy iz = cubeCount ℱ y x z iy ix iz := by
  simp only [cubeCount]
  congr 1
  ext A
  simp only [mem_filter]
  tauto

lemma cubeCount_swap_right (ℱ : Finset (Finset α)) (x y z : α) (ix iy iz : Bool) :
    cubeCount ℱ x y z ix iy iz = cubeCount ℱ x z y ix iz iy := by
  simp only [cubeCount]
  congr 1
  ext A
  simp only [mem_filter]
  tauto

lemma cubeCount_add_false_true_eq_cellCount (ℱ : Finset (Finset α)) (x y z : α)
    (ix iy : Bool) :
    cubeCount ℱ x y z ix iy false + cubeCount ℱ x y z ix iy true = cellCount ℱ x y ix iy := by
  let S := ℱ.filter (fun A ↦ decide (x ∈ A) = ix ∧ decide (y ∈ A) = iy)
  have h := card_filter_add_card_filter_not (s := S) (p := fun A : Finset α ↦ z ∈ A)
  have h1 : S.filter (fun A ↦ z ∈ A) =
      ℱ.filter (fun A ↦ decide (x ∈ A) = ix ∧ decide (y ∈ A) = iy ∧ decide (z ∈ A) = true) := by
    ext A
    simp only [S, mem_filter, decide_eq_true_eq]
    tauto
  have h2 : S.filter (fun A ↦ z ∉ A) =
      ℱ.filter (fun A ↦ decide (x ∈ A) = ix ∧ decide (y ∈ A) = iy ∧ decide (z ∈ A) = false) := by
    ext A
    simp only [S, mem_filter, decide_eq_false_iff_not]
    tauto
  rw [h1, h2] at h
  dsimp only [S] at h
  rw [cubeCount, cubeCount, cellCount_def]
  omega

lemma cubeCount_sum_left_true (ℱ : Finset (Finset α)) (x y z : α) :
    cubeCount ℱ x y z true false false + cubeCount ℱ x y z true false true +
      cubeCount ℱ x y z true true false + cubeCount ℱ x y z true true true = ℱ.memberFreq x := by
  have h1 := cubeCount_add_false_true_eq_cellCount ℱ x y z true false
  have h2 := cubeCount_add_false_true_eq_cellCount ℱ x y z true true
  have h3 := cellCount_true_false_add_true_true ℱ x y
  omega

/-- For distinct critical coordinates `x, y ∈ K` in an `h`-minimal counterexample, the
double-avoidance fiber `𝒢_{xy}` is nonempty. -/
lemma IsMinimalCounterexample.doubleAvoidFiber_nonempty {h : ℕ} {ℱ : Finset (Finset α)}
    (hmin : IsMinimalCounterexample h ℱ) {x y : α}
    (hx : x ∈ criticalSet ℱ) (hy : y ∈ criticalSet ℱ) (hxy : x ≠ y) :
    (doubleAvoidFiber ℱ x y).Nonempty := by
  have hcard : #(doubleAvoidFiber ℱ x y) = cellCount ℱ x y true true := by
    rw [card_doubleAvoidFiber_eq_cellCount, cellCount_false_false_eq_true_true ℱ hx hy]
  have hn3 : 3 ≤ #(groundSet ℱ) :=
    hmin.three_le_card_criticalSet.trans (card_le_card (criticalSet_subset_groundSet ℱ))
  have hlb := hmin.card_groundSet_sub_one_le_cellCount_true_true hx hy hxy
  exact card_pos.mp (by omega)

/-- For distinct critical coordinates `x, y ∈ K` in an `h`-minimal counterexample, the top
`T_{xy}` belongs to `𝒢_{xy}`. -/
lemma IsMinimalCounterexample.doubleAvoidTop_mem {h : ℕ} {ℱ : Finset (Finset α)}
    (hmin : IsMinimalCounterexample h ℱ) {x y : α}
    (hx : x ∈ criticalSet ℱ) (hy : y ∈ criticalSet ℱ) (hxy : x ≠ y) :
    doubleAvoidTop ℱ x y ∈ doubleAvoidFiber ℱ x y :=
  Papers.arxiv_2608_25147.doubleAvoidTop_mem hmin.isUnionClosed
    (hmin.doubleAvoidFiber_nonempty hx hy hxy)

/-- Every member of `𝒢_{xy}` lies strictly below the two-step chain `C_x ⊂ ⋃ ℱ`, so
`H(𝒢_{xy}) + 2 ≤ H(ℱ)`. -/
lemma IsMinimalCounterexample.doubleAvoidFiber_familyHeight_add_two_le {h : ℕ}
    {ℱ : Finset (Finset α)} (hmin : IsMinimalCounterexample h ℱ) {x y : α}
    (hx : x ∈ criticalSet ℱ) (hy : y ∈ criticalSet ℱ) (hxy : x ≠ y) :
    familyHeight (doubleAvoidFiber ℱ x y) + 2 ≤ familyHeight ℱ := by
  have hxU : x ∈ groundSet ℱ := criticalSet_subset_groundSet ℱ hx
  let d : Fin 2 → Finset α := fun j ↦ if j = 0 then maxAvoiding ℱ x else groundSet ℱ
  have hCx_ssub : maxAvoiding ℱ x ⊂ groundSet ℱ :=
    Finset.ssubset_iff_subset_ne.mpr
      ⟨maxAvoiding_subset_groundSet ℱ x, maxAvoiding_ne_groundSet hxU⟩
  have hd : StrictMono d := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij
    exact hCx_ssub
  have hdmem : ∀ j : Fin 2, d j ∈ ℱ := fun j ↦ by
    fin_cases j
    · exact hmin.maxAvoiding_mem x
    · exact hmin.isUnionClosed.biUnion_self_mem hmin.nonempty
  have hyCx : y ∈ maxAvoiding ℱ x :=
    hmin.mem_maxAvoiding_of_mem_criticalSet hy hxU hxy
  have habove : ∀ A ∈ doubleAvoidFiber ℱ x y, ∀ j : Fin 2, A ⊂ d j := by
    intro A hA j
    rcases mem_doubleAvoidFiber_iff.mp hA with ⟨hAmem, hxA, hyA⟩
    have hACx : A ⊂ maxAvoiding ℱ x :=
      Finset.ssubset_iff_subset_ne.mpr
        ⟨subset_maxAvoiding hAmem hxA, fun heq ↦ hyA (heq ▸ hyCx)⟩
    fin_cases j
    · exact hACx
    · exact hACx.trans hCx_ssub
  exact familyHeight_add_le_of_chain_above (doubleAvoidFiber_subset ℱ x y) d hd hdmem habove

private lemma doubleAvoid_exact_of_h4 {ℱ : Finset (Finset α)}
    (hmin : IsMinimalCounterexample 4 ℱ) {x y : α}
    (hx : x ∈ criticalSet ℱ) (hy : y ∈ criticalSet ℱ) (hxy : x ≠ y) :
    cellCount ℱ x y true true = #(groundSet ℱ) - 1 ∧
      doubleAvoidTop ℱ x y = groundSet ℱ \ {x, y} ∧
      doubleAvoidFiber ℱ x y =
        insert (doubleAvoidTop ℱ x y)
          ((doubleAvoidTop ℱ x y).image (fun a ↦ (doubleAvoidTop ℱ x y).erase a)) := by
  have hxU : x ∈ groundSet ℱ := criticalSet_subset_groundSet ℱ hx
  have hyU : y ∈ groundSet ℱ := criticalSet_subset_groundSet ℱ hy
  have hn3 : 3 ≤ #(groundSet ℱ) :=
    hmin.three_le_card_criticalSet.trans (card_le_card (criticalSet_subset_groundSet ℱ))
  have hh2 : familyHeight (doubleAvoidFiber ℱ x y) ≤ 2 := by
    have hadd := hmin.doubleAvoidFiber_familyHeight_add_two_le hx hy hxy
    have h4 := hmin.familyHeight_le
    omega
  have huc : (doubleAvoidFiber ℱ x y).IsUnionClosed :=
    isUnionClosed_doubleAvoidFiber hmin.isUnionClosed x y
  have hcard_ub := card_le_card_groundSet_add_one_of_familyHeight_le_two huc hh2
  rw [← doubleAvoidTop_eq_groundSet] at hcard_ub
  have hsdiff_sub : doubleAvoidTop ℱ x y ⊆ groundSet ℱ \ {x, y} :=
    doubleAvoidTop_subset_sdiff ℱ x y
  have hsdiff_card : #(groundSet ℱ \ {x, y}) = #(groundSet ℱ) - 2 :=
    card_sdiff_pair_of_mem hxU hyU hxy
  have hT_le : #(doubleAvoidTop ℱ x y) ≤ #(groundSet ℱ) - 2 :=
    hsdiff_card ▸ card_le_card hsdiff_sub
  have hN11_lb := hmin.card_groundSet_sub_one_le_cellCount_true_true hx hy hxy
  have hG_eq : #(doubleAvoidFiber ℱ x y) = cellCount ℱ x y true true := by
    rw [card_doubleAvoidFiber_eq_cellCount, cellCount_false_false_eq_true_true ℱ hx hy]
  have hN11_eq : cellCount ℱ x y true true = #(groundSet ℱ) - 1 := by omega
  have hT_eq : doubleAvoidTop ℱ x y = groundSet ℱ \ {x, y} :=
    eq_of_subset_of_card_le hsdiff_sub (by omega)
  have hG_eq_top : #(doubleAvoidFiber ℱ x y) = #(groundSet (doubleAvoidFiber ℱ x y)) + 1 := by
    rw [← doubleAvoidTop_eq_groundSet]
    omega
  have heq := eq_insert_image_erase_of_familyHeight_le_two_of_card_eq huc hh2 hG_eq_top
  rw [← doubleAvoidTop_eq_groundSet] at heq
  exact ⟨hN11_eq, hT_eq, heq⟩

private lemma four_le_card_groundSet_of_h4 {ℱ : Finset (Finset α)}
    (hmin : IsMinimalCounterexample 4 ℱ) : 4 ≤ #(groundSet ℱ) := by
  have hn3 : 3 ≤ #(groundSet ℱ) :=
    hmin.three_le_card_criticalSet.trans (card_le_card (criticalSet_subset_groundSet ℱ))
  have hK3 := hmin.three_le_card_criticalSet
  obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < #(criticalSet ℱ))
  obtain ⟨y, hy, hyx⟩ := exists_mem_ne (by omega : 1 < #(criticalSet ℱ)) x
  by_contra hlt
  have hn_eq : #(groundSet ℱ) = 3 := by omega
  obtain ⟨_, hTeq, hGeq⟩ := doubleAvoid_exact_of_h4 hmin hx hy hyx.symm
  have hT_card : #(doubleAvoidTop ℱ x y) = 1 := by
    rw [hTeq, card_sdiff_pair_of_mem (criticalSet_subset_groundSet ℱ hx)
      (criticalSet_subset_groundSet ℱ hy) hyx.symm, hn_eq]
  obtain ⟨z, hz⟩ := card_eq_one.mp hT_card
  have hzT : z ∈ doubleAvoidTop ℱ x y := hz ▸ mem_singleton_self z
  have herase_empty : (doubleAvoidTop ℱ x y).erase z = ∅ := by
    rw [hz, erase_singleton]
  have hempty_in_G : ∅ ∈ doubleAvoidFiber ℱ x y := by
    rw [hGeq]
    refine mem_insert_of_mem (mem_image.mpr ⟨z, hzT, herase_empty⟩)
  exact (isEmptyFree_iff_empty_notMem ℱ).mp hmin.isEmptyFree
    (doubleAvoidFiber_subset ℱ x y hempty_in_G)

private lemma upper_filter_eq_of_h4 {ℱ : Finset (Finset α)}
    (hmin : IsMinimalCounterexample 4 ℱ) {x y : α}
    (hx : x ∈ criticalSet ℱ) (hy : y ∈ criticalSet ℱ) (hxy : x ≠ y) :
    ℱ.filter (fun A ↦ x ∈ A ∧ y ∈ A) =
      insert (groundSet ℱ) ((groundSet ℱ \ {x, y}).image (fun a ↦ maxAvoiding ℱ a)) := by
  have hxU : x ∈ groundSet ℱ := criticalSet_subset_groundSet ℱ hx
  have hyU : y ∈ groundSet ℱ := criticalSet_subset_groundSet ℱ hy
  let rest := groundSet ℱ \ {x, y}
  let 𝒯 := insert (groundSet ℱ) (rest.image (fun a ↦ maxAvoiding ℱ a))
  have hrest_card : #rest = #(groundSet ℱ) - 2 := card_sdiff_pair_of_mem hxU hyU hxy
  have hinj : Set.InjOn (fun a : α ↦ maxAvoiding ℱ a) (rest : Set α) := by
    intro a ha b hb hab
    dsimp only at hab
    by_contra hne
    exact hmin.maxAvoiding_ne_of_ne (sdiff_subset ha) (sdiff_subset hb) hne hab
  have hU_notMem : groundSet ℱ ∉ rest.image (fun a ↦ maxAvoiding ℱ a) := by
    simp only [mem_image, not_exists, not_and]
    exact fun a ha heq ↦ maxAvoiding_ne_groundSet (sdiff_subset ha) heq
  have hn3 : 3 ≤ #(groundSet ℱ) :=
    hmin.three_le_card_criticalSet.trans (card_le_card (criticalSet_subset_groundSet ℱ))
  have h𝒯_card : #𝒯 = #(groundSet ℱ) - 1 := by
    rw [show 𝒯 = insert (groundSet ℱ) _ from rfl, card_insert_of_notMem hU_notMem,
      card_image_of_injOn hinj, hrest_card]
    omega
  have h𝒯_sub : 𝒯 ⊆ ℱ.filter (fun A ↦ x ∈ A ∧ y ∈ A) := by
    intro A hA
    rw [mem_filter]
    simp only [𝒯, mem_insert, mem_image] at hA
    rcases hA with rfl | ⟨a, ha, rfl⟩
    · exact ⟨hmin.isUnionClosed.biUnion_self_mem hmin.nonempty, hxU, hyU⟩
    · have haU : a ∈ groundSet ℱ := sdiff_subset ha
      have hax : a ≠ x := fun h ↦ (mem_sdiff.mp ha).2 (by simp [h])
      have hay : a ≠ y := fun h ↦ (mem_sdiff.mp ha).2 (by simp [h])
      exact ⟨hmin.maxAvoiding_mem a,
        hmin.mem_maxAvoiding_of_mem_criticalSet hx haU hax,
        hmin.mem_maxAvoiding_of_mem_criticalSet hy haU hay⟩
  obtain ⟨hN11, _, _⟩ := doubleAvoid_exact_of_h4 hmin hx hy hxy
  have hfilt_card : #(ℱ.filter (fun A ↦ x ∈ A ∧ y ∈ A)) = #𝒯 := by
    rw [← cellCount_true_true_eq_card_filter, hN11, h𝒯_card]
  exact (eq_of_subset_of_card_le h𝒯_sub (by omega)).symm

private lemma cubeCount_false_false_of_h4 {ℱ : Finset (Finset α)}
    (hmin : IsMinimalCounterexample 4 ℱ) {a b c : α}
    (ha : a ∈ criticalSet ℱ) (hb : b ∈ criticalSet ℱ) (hc : c ∈ criticalSet ℱ)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    cubeCount ℱ a b c false false false = 1 ∧
      cubeCount ℱ a b c false false true = #(groundSet ℱ) - 2 := by
  obtain ⟨hN11, hTeq, hGeq⟩ := doubleAvoid_exact_of_h4 hmin ha hb hab
  have hcU : c ∈ groundSet ℱ := criticalSet_subset_groundSet ℱ hc
  have hcT : c ∈ doubleAvoidTop ℱ a b := by
    rw [hTeq, mem_sdiff]
    exact ⟨hcU, by simp [hac.symm, hbc.symm]⟩
  have hfilt_eq :
      ℱ.filter (fun A ↦ decide (a ∈ A) = false ∧ decide (b ∈ A) = false ∧
          decide (c ∈ A) = false) =
        {(doubleAvoidTop ℱ a b).erase c} := by
    ext A
    simp only [mem_filter, decide_eq_false_iff_not, mem_singleton]
    constructor
    · rintro ⟨hA, haA, hbA, hcA⟩
      have hAG : A ∈ doubleAvoidFiber ℱ a b := mem_doubleAvoidFiber_iff.mpr ⟨hA, haA, hbA⟩
      rw [hGeq, mem_insert, mem_image] at hAG
      rcases hAG with rfl | ⟨w, _, rfl⟩
      · exact absurd hcT hcA
      · by_cases hwc : w = c
        · rw [hwc]
        · exact absurd (mem_erase.mpr ⟨Ne.symm hwc, hcT⟩) hcA
    · rintro rfl
      have hmemG : (doubleAvoidTop ℱ a b).erase c ∈ doubleAvoidFiber ℱ a b := by
        rw [hGeq]
        exact mem_insert_of_mem (mem_image.mpr ⟨c, hcT, rfl⟩)
      rcases mem_doubleAvoidFiber_iff.mp hmemG with ⟨hmem, haA, hbA⟩
      exact ⟨hmem, haA, hbA, notMem_erase c _⟩
  have h000 : cubeCount ℱ a b c false false false = 1 := by
    rw [cubeCount, hfilt_eq, card_singleton]
  have hsum := cubeCount_add_false_true_eq_cellCount ℱ a b c false false
  have hN00 : cellCount ℱ a b false false = #(groundSet ℱ) - 1 := by
    rw [cellCount_false_false_eq_true_true ℱ ha hb, hN11]
  have hn4 : 4 ≤ #(groundSet ℱ) := four_le_card_groundSet_of_h4 hmin
  exact ⟨h000, by omega⟩

private lemma cubeCount_true_true_of_h4 {ℱ : Finset (Finset α)}
    (hmin : IsMinimalCounterexample 4 ℱ) {a b c : α}
    (ha : a ∈ criticalSet ℱ) (hb : b ∈ criticalSet ℱ) (hc : c ∈ criticalSet ℱ)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    cubeCount ℱ a b c true true false = 1 ∧
      cubeCount ℱ a b c true true true = #(groundSet ℱ) - 2 := by
  obtain ⟨hN11, _, _⟩ := doubleAvoid_exact_of_h4 hmin ha hb hab
  have hup := upper_filter_eq_of_h4 hmin ha hb hab
  have hcU : c ∈ groundSet ℱ := criticalSet_subset_groundSet ℱ hc
  have hfilt_eq :
      ℱ.filter (fun A ↦ decide (a ∈ A) = true ∧ decide (b ∈ A) = true ∧
          decide (c ∈ A) = false) =
        {maxAvoiding ℱ c} := by
    have hsplit :
        ℱ.filter (fun A ↦ decide (a ∈ A) = true ∧ decide (b ∈ A) = true ∧
            decide (c ∈ A) = false) =
          (ℱ.filter (fun A ↦ a ∈ A ∧ b ∈ A)).filter (fun A ↦ c ∉ A) := by
      ext A
      simp only [mem_filter, decide_eq_true_eq, decide_eq_false_iff_not]
      tauto
    rw [hsplit, hup]
    ext A
    simp only [mem_filter, mem_insert, mem_image, mem_sdiff, mem_singleton, not_or]
    constructor
    · rintro ⟨rfl | ⟨w, ⟨hwU, _⟩, rfl⟩, hcA⟩
      · exact absurd hcU hcA
      · by_cases hwc : w = c
        · rw [hwc]
        · exact absurd (hmin.mem_maxAvoiding_of_mem_criticalSet hc hwU hwc) hcA
    · rintro rfl
      refine ⟨Or.inr ⟨c, ⟨hcU, hac.symm, hbc.symm⟩, rfl⟩, notMem_maxAvoiding ℱ c⟩
  have h110 : cubeCount ℱ a b c true true false = 1 := by
    rw [cubeCount, hfilt_eq, card_singleton]
  have hsum := cubeCount_add_false_true_eq_cellCount ℱ a b c true true
  have hn4 : 4 ≤ #(groundSet ℱ) := four_le_card_groundSet_of_h4 hmin
  exact ⟨h110, by omega⟩

/-- No `4`-minimal counterexample exists. -/
theorem not_isMinimalCounterexample_four (ℱ : Finset (Finset α)) :
    ¬ IsMinimalCounterexample 4 ℱ := by
  intro hmin
  have hK3 := hmin.three_le_card_criticalSet
  obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < #(criticalSet ℱ))
  obtain ⟨y, hy, hyx⟩ := exists_mem_ne (by omega : 1 < #(criticalSet ℱ)) x
  have hxy : x ≠ y := hyx.symm
  have hz_pos : 0 < #(((criticalSet ℱ).erase x).erase y) := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hyx, hy⟩), card_erase_of_mem hx]
    omega
  obtain ⟨z, hz'⟩ := card_pos.mp hz_pos
  rcases mem_erase.mp hz' with ⟨hzy, hz''⟩
  rcases mem_erase.mp hz'' with ⟨hzx, hz⟩
  have hxz : x ≠ z := hzx.symm
  have hyz : y ≠ z := hzy.symm
  have hm100 : cubeCount ℱ x y z true false false = #(groundSet ℱ) - 2 := by
    rw [cubeCount_swap_left, cubeCount_swap_right]
    exact (cubeCount_false_false_of_h4 hmin hy hz hx hyz hyx hzx).2
  have hm101 : cubeCount ℱ x y z true false true = 1 := by
    rw [cubeCount_swap_right]
    exact (cubeCount_true_true_of_h4 hmin hx hz hy hxz hxy hzy).1
  have hm110 : cubeCount ℱ x y z true true false = 1 :=
    (cubeCount_true_true_of_h4 hmin hx hy hz hxy hxz hyz).1
  have hm111 : cubeCount ℱ x y z true true true = #(groundSet ℱ) - 2 :=
    (cubeCount_true_true_of_h4 hmin hx hy hz hxy hxz hyz).2
  have hfx_sum := cubeCount_sum_left_true ℱ x y z
  have hfx_crit : 2 * ℱ.memberFreq x = #ℱ := (mem_criticalSet_iff.mp hx).2
  have hlb := hmin.two_mul_card_groundSet_sub_one_le
  have hn4 := four_le_card_groundSet_of_h4 hmin
  omega

/-- No `4`-height counterexample exists. -/
theorem not_isHeightCounterexample_four (ℱ : Finset (Finset α)) :
    ¬ IsHeightCounterexample 4 ℱ := by
  intro hce
  obtain ⟨ℱ', hmin⟩ := exists_isMinimalCounterexample_of_isHeightCounterexample hce
  exact not_isMinimalCounterexample_four ℱ' hmin

end HeightFour

/-! ### 4. Theorem 1.1 and Corollary 1.2 -/

section MainTheorems

variable [DecidableEq α]

/-- **Height-four theorem**: every nonempty finite union-closed family of nonempty sets with
inclusion-chain height at most `4` has a ground-set element occurring in strictly more than half
of its members. -/
theorem exists_two_mul_memberFreq_gt_of_familyHeight_le_four {ℱ : Finset (Finset α)}
    (huc : ℱ.IsUnionClosed) (hne : ℱ.Nonempty) (hef : IsEmptyFree ℱ)
    (hh : familyHeight ℱ ≤ 4) :
    ∃ x ∈ groundSet ℱ, #ℱ < 2 * ℱ.memberFreq x := by
  by_contra hno
  push Not at hno
  exact not_isHeightCounterexample_four ℱ
    ((isHeightCounterexample_def 4 ℱ).mpr ⟨huc, hne, hef, hh, hno⟩)

/-- **Height-five with a bottom element**: every nontrivial finite union-closed family `𝒜`
containing `∅` and having inclusion-chain height at most `5` has a ground-set element occurring
in at least half of its members (`|𝒜| ≤ 2 * f(x)`). -/
theorem exists_card_le_two_mul_memberFreq_of_empty_mem_of_familyHeight_le_five
    {𝒜 : Finset (Finset α)} (huc : 𝒜.IsUnionClosed) (hem : ∅ ∈ 𝒜) (hnt : 𝒜 ≠ {∅})
    (hh : familyHeight 𝒜 ≤ 5) :
    ∃ x ∈ groundSet 𝒜, #𝒜 ≤ 2 * 𝒜.memberFreq x := by
  let ℱ := 𝒜.erase ∅
  have hℱne : ℱ.Nonempty := by
    by_contra hnot
    rw [not_nonempty_iff_eq_empty] at hnot
    have hinsert : insert ∅ ℱ = 𝒜 := insert_erase hem
    rw [hnot, insert_empty_eq] at hinsert
    exact hnt hinsert.symm
  have hℱef : IsEmptyFree ℱ := (isEmptyFree_iff_empty_notMem ℱ).mpr (notMem_erase ∅ 𝒜)
  have hℱhh : familyHeight ℱ ≤ 4 := by
    have h1 := familyHeight_erase_empty hem
    change familyHeight ℱ + 1 = familyHeight 𝒜 at h1
    omega
  obtain ⟨x, hxℱ, hgt⟩ :=
    exists_two_mul_memberFreq_gt_of_familyHeight_le_four huc.erase_empty hℱne hℱef hℱhh
  change #ℱ < 2 * ℱ.memberFreq x at hgt
  have h𝒜_eq : adjoinEmpty ℱ = 𝒜 := by
    rw [adjoinEmpty_def]
    exact insert_erase hem
  have hcard : #𝒜 = #ℱ + 1 := by
    rw [← h𝒜_eq, card_adjoinEmpty (notMem_erase ∅ 𝒜)]
  have hfreq : 𝒜.memberFreq x = ℱ.memberFreq x := by
    rw [← h𝒜_eq, memberFreq_adjoinEmpty]
  refine ⟨x, groundSet_mono (erase_subset ∅ 𝒜) hxℱ, ?_⟩
  omega

end MainTheorems

/-! ### 5. Concrete non-vacuity and sharpness witnesses -/

section NonVacuityWitnesses

/-- Concrete nonempty empty-set-free union-closed family on `Fin 4` of exact height `4`:
`{{0}, {1}, {0, 1}, {0, 1, 2}, {0, 1, 2, 3}}`. -/
@[expose] def exampleHeightFourFamily : Finset (Finset (Fin 4)) :=
  {{0}, {1}, {0, 1}, {0, 1, 2}, {0, 1, 2, 3}}

lemma isUnionClosed_exampleHeightFourFamily : exampleHeightFourFamily.IsUnionClosed := by
  rw [Finset.isUnionClosed_iff]
  intro A hA B hB
  revert A B hA hB
  decide

lemma nonempty_exampleHeightFourFamily : exampleHeightFourFamily.Nonempty := by
  decide

lemma isEmptyFree_exampleHeightFourFamily : IsEmptyFree exampleHeightFourFamily := by
  rw [isEmptyFree_iff_empty_notMem]
  decide

lemma familyHeight_exampleHeightFourFamily : familyHeight exampleHeightFourFamily = 4 := by
  apply le_antisymm
  · rw [familyHeight_le_iff_not_exists_strictMono]
    rintro ⟨c, hc, hmem⟩
    have h01 : #(c 0) < #(c 1) := card_lt_card (hc (by decide : (0 : Fin 5) < 1))
    have h12 : #(c 1) < #(c 2) := card_lt_card (hc (by decide : (1 : Fin 5) < 2))
    have h23 : #(c 2) < #(c 3) := card_lt_card (hc (by decide : (2 : Fin 5) < 3))
    have h34 : #(c 3) < #(c 4) := card_lt_card (hc (by decide : (3 : Fin 5) < 4))
    have hcard_range : ∀ A ∈ exampleHeightFourFamily, 1 ≤ #A ∧ #A ≤ 4 := by decide
    have h0 := (hcard_range (c 0) (hmem 0)).1
    have h4 := (hcard_range (c 4) (hmem 4)).2
    omega
  · rw [le_familyHeight_iff_exists_strictMono]
    let c : Fin 4 → Finset (Fin 4) :=
      fun i ↦ if i = 0 then {0} else if i = 1 then {0, 1} else
        if i = 2 then {0, 1, 2} else {0, 1, 2, 3}
    refine ⟨c, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij
      all_goals dsimp [c]; decide
    · intro i
      fin_cases i <;> dsimp [c] <;> decide

/-- Explicit verification of all four hypotheses and strict-majority witness for
`exampleHeightFourFamily`. -/
lemma exampleHeightFourFamily_majority_witness :
    (∃ x ∈ groundSet exampleHeightFourFamily,
        #exampleHeightFourFamily < 2 * exampleHeightFourFamily.memberFreq x) ∧
      ((0 : Fin 4) ∈ groundSet exampleHeightFourFamily ∧
        #exampleHeightFourFamily < 2 * exampleHeightFourFamily.memberFreq 0) := by
  refine ⟨exists_two_mul_memberFreq_gt_of_familyHeight_le_four isUnionClosed_exampleHeightFourFamily
    nonempty_exampleHeightFourFamily isEmptyFree_exampleHeightFourFamily
    familyHeight_exampleHeightFourFamily.le, ?_⟩
  decide

/-- Concrete nontrivial union-closed family on `Fin 4` containing `∅` of exact height `5`:
`{∅, {0}, {1}, {0, 1}, {0, 1, 2}, {0, 1, 2, 3}}`. -/
@[expose] def exampleHeightFiveFamily : Finset (Finset (Fin 4)) :=
  adjoinEmpty exampleHeightFourFamily

lemma isUnionClosed_exampleHeightFiveFamily : exampleHeightFiveFamily.IsUnionClosed :=
  isUnionClosed_adjoinEmpty isUnionClosed_exampleHeightFourFamily

lemma empty_mem_exampleHeightFiveFamily : ∅ ∈ exampleHeightFiveFamily := by
  rw [exampleHeightFiveFamily, mem_adjoinEmpty_iff]
  exact Or.inl rfl

lemma exampleHeightFiveFamily_ne_singleton_empty : exampleHeightFiveFamily ≠ {∅} := by
  decide

lemma familyHeight_exampleHeightFiveFamily : familyHeight exampleHeightFiveFamily = 5 := by
  have hempty : ∅ ∉ exampleHeightFourFamily :=
    (isEmptyFree_iff_empty_notMem _).mp isEmptyFree_exampleHeightFourFamily
  rw [exampleHeightFiveFamily, familyHeight_adjoinEmpty hempty,
    familyHeight_exampleHeightFourFamily]

/-- Explicit verification of all hypotheses and half-frequency witness for
`exampleHeightFiveFamily`. -/
lemma exampleHeightFiveFamily_half_witness :
    (∃ x ∈ groundSet exampleHeightFiveFamily,
        #exampleHeightFiveFamily ≤ 2 * exampleHeightFiveFamily.memberFreq x) ∧
      ((0 : Fin 4) ∈ groundSet exampleHeightFiveFamily ∧
        #exampleHeightFiveFamily ≤ 2 * exampleHeightFiveFamily.memberFreq 0) := by
  refine ⟨exists_card_le_two_mul_memberFreq_of_empty_mem_of_familyHeight_le_five
    isUnionClosed_exampleHeightFiveFamily empty_mem_exampleHeightFiveFamily
    exampleHeightFiveFamily_ne_singleton_empty familyHeight_exampleHeightFiveFamily.le, ?_⟩
  decide

/-- `exampleHeightTwoFamily` attains equality `#𝒢 = #(groundSet 𝒢) + 1 = 4` in the height-two
extremal bound. -/
lemma card_exampleHeightTwoFamily_eq :
    #exampleHeightTwoFamily = #(groundSet exampleHeightTwoFamily) + 1 ∧
      #exampleHeightTwoFamily = 4 := by
  decide

/-- Equality characterization instantiated on `exampleHeightTwoFamily`. -/
lemma exampleHeightTwoFamily_eq_extremal :
    exampleHeightTwoFamily =
      insert (groundSet exampleHeightTwoFamily)
        ((groundSet exampleHeightTwoFamily).image
          (fun a ↦ (groundSet exampleHeightTwoFamily).erase a)) :=
  eq_insert_image_erase_of_familyHeight_le_two_of_card_eq isUnionClosed_exampleHeightTwoFamily
    familyHeight_exampleHeightTwoFamily.le card_exampleHeightTwoFamily_eq.1

/-- Sharpness check for the nontriviality hypothesis `𝒜 ≠ {∅}`: the trivial family `{∅}`
contains `∅` and has height `1 ≤ 5`, yet admits no ground-set element. -/
lemma singleton_empty_not_exists_half_memberFreq :
    ¬ ∃ x ∈ groundSet ({∅} : Finset (Finset (Fin 4))),
      #({∅} : Finset (Finset (Fin 4))) ≤
        2 * ({∅} : Finset (Finset (Fin 4))).memberFreq x := by
  decide

end NonVacuityWitnesses

end Papers.arxiv_2608_25147
