module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kada Williams, "Three-Layer Intersecting
   Temperate Families", arXiv:2609.24747, https://arxiv.org/abs/2609.24747. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_24747.ShadowRigidity
public import Papers.arxiv_2609_24747.TemperateChains

import Mathlib.Data.Fintype.Card
import Papers.arxiv_2609_24747.ThreeLayerBound

/-!
# Main Three-Layer Bound and Lightning Uniqueness Theorems

This module assembles the unconditional maximum-cardinality upper bound, lightning uniqueness
theorems, and largest-family characterizations for intersecting temperate subfamilies of the
three-layer ambient family `[2k]^{(k)} ∪ [2k]^{(k+1)} ∪ [2k]^{(k+2)}` on an even ground set of
size `2 * k`, together with injectivity of the lightning construction and a concrete non-vacuity
witness on `Fin 6` (`k = 3`). All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_24747.card_le_maxThreeLayerCard` and
  `Papers.arxiv_2609_24747.card_le_half_choose_add`: unconditional sharp upper bound
  `#𝒜 ≤ maxThreeLayerCard k` (and its rational binomial form) for all `1 ≤ k`.
* `Papers.arxiv_2609_24747.card_eq_maxThreeLayerCard_iff_exists_lightning` and
  `Papers.arxiv_2609_24747.card_eq_maxThreeLayerCard_iff_exists_lightning_of_ne_two`:
  characterization of equality `#𝒜 = maxThreeLayerCard k` as `𝒜 = lightning k a` for `3 ≤ k` and
  more generally for `1 ≤ k` with `k ≠ 2`.
* `Papers.arxiv_2609_24747.IsLargestThreeLayer`,
  `Papers.arxiv_2609_24747.isLargestThreeLayer_def`,
  `Papers.arxiv_2609_24747.isLargestThreeLayer_iff_card_eq`,
  `Papers.arxiv_2609_24747.isLargestThreeLayer_iff_exists_lightning`,
  `Papers.arxiv_2609_24747.exists_elem_subset_largestThreeLayer`, and
  `Papers.arxiv_2609_24747.isLargestThreeLayer_two_iff`: predicate and complete structural
  characterizations of largest intersecting temperate three-layer families for `3 ≤ k` and at the
  boundary parameter `k = 2`.
* `Papers.arxiv_2609_24747.lightning_injective` and
  `Papers.arxiv_2609_24747.exists_intended_domain_lightning_fin_six`: injectivity of
  `a ↦ lightning k a` for `1 ≤ k` and explicit intended-domain witness at `k = 3` on `Fin 6`.

## Source correspondence

* Abstract (`main_3_.tex`, lines 35–37): `IsLargestThreeLayer`,
  `isLargestThreeLayer_iff_card_eq`, `isLargestThreeLayer_iff_exists_lightning`,
  `exists_elem_subset_largestThreeLayer`, and `isLargestThreeLayer_two_iff`.
* Section 1 (`main_3_.tex`, line 48), Section 2 (`main_3_.tex`, line 72), and Section 3
  (`main_3_.tex`, line 76): `card_le_half_choose_add` and `lightning_injective`.
* Section 5 (`main_3_.tex`, lines 160–163): `card_le_maxThreeLayerCard`,
  `card_eq_maxThreeLayerCard_iff_exists_lightning`, and
  `card_eq_maxThreeLayerCard_iff_exists_lightning_of_ne_two`.

## Formalization Notes

* While the cardinality upper bound `#𝒜 ≤ maxThreeLayerCard k` holds for all `1 ≤ k`, at `k = 2`
  (`Fintype.card α = 4`, where `(2 * k - 1).choose (k + 2) = Nat.choose 3 4 = 0`) the four
  triangle-plus-`3`-layer families `triangleThreeLayer T` (`#T = 3`) also achieve the maximum
  cardinality `7` alongside the four lightnings (`isLargestThreeLayer_two_iff`), whereas lightnings
  are the unique maximizers for all `3 ≤ k` (`isLargestThreeLayer_iff_exists_lightning`) and for
  `k = 1` (`card_eq_maxThreeLayerCard_iff_exists_lightning_of_ne_two`).
-/

public section

open scoped Finset

namespace Papers.arxiv_2609_24747

/-! ### 1. Unconditional three-layer cardinality upper bound (`1 ≤ k`) -/

/-- Every intersecting temperate subfamily `𝒜 ⊆ threeLayer α k` on a finite ground set `α` of
cardinality `2 * k` (`1 ≤ k`) has cardinality at most `maxThreeLayerCard k`. -/
theorem card_le_maxThreeLayerCard {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    (hk : 1 ≤ k) (hcard : Fintype.card α = 2 * k) {𝒜 : Finset (Finset α)}
    (hSub : 𝒜 ⊆ threeLayer α k) (hInt : (𝒜 : Set (Finset α)).Intersecting)
    (hTemp : IsTemperate 𝒜) :
    #𝒜 ≤ maxThreeLayerCard k := by
  rcases lt_trichotomy k 2 with hk1 | rfl | hk3
  · obtain rfl : k = 1 := by omega
    exact card_le_maxThreeLayerCard_one (by omega) hSub hInt
  · exact card_le_maxThreeLayerCard_two (by omega) hSub hInt hTemp
  · exact card_le_maxThreeLayerCard_of_three_le (by omega) hcard hSub hInt hTemp

/-- Rational binomial form of the sharp upper bound on `#𝒜` for every intersecting temperate
subfamily `𝒜 ⊆ threeLayer α k` on a finite ground set `α` of cardinality `2 * k` (`1 ≤ k`). -/
theorem card_le_half_choose_add {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    (hk : 1 ≤ k) (hcard : Fintype.card α = 2 * k) {𝒜 : Finset (Finset α)}
    (hSub : 𝒜 ⊆ threeLayer α k) (hInt : (𝒜 : Set (Finset α)).Intersecting)
    (hTemp : IsTemperate 𝒜) :
    (#𝒜 : ℚ) ≤
      (1 / 2 : ℚ) * ((2 * k).choose k : ℚ) + ((2 * k).choose (k + 1) : ℚ) +
        ((2 * k - 1).choose (k + 2) : ℚ) := by
  rw [← cast_maxThreeLayerCard hk]
  exact Nat.cast_le.mpr (card_le_maxThreeLayerCard hk hcard hSub hInt hTemp)

/-! ### 2. Exact lightning uniqueness (`3 ≤ k` and `k ≠ 2`) -/

private lemma eq_union_inter_layers_of_subset_threeLayer {α : Type*} [Fintype α] [DecidableEq α]
    {k : ℕ} {𝒜 : Finset (Finset α)} (hSub : 𝒜 ⊆ threeLayer α k) :
    𝒜 =
      (𝒜 ∩ Finset.univ.powersetCard k) ∪
        (𝒜 ∩ Finset.univ.powersetCard (k + 1)) ∪
        (𝒜 ∩ Finset.univ.powersetCard (k + 2)) := by
  ext A
  simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_powersetCard, Finset.subset_univ,
    true_and]
  refine ⟨fun hA ↦ ?_, ?_⟩
  · rcases mem_threeLayer.mp (hSub hA) with hk0 | hk1 | hk2
    · exact Or.inl (Or.inl ⟨hA, hk0⟩)
    · exact Or.inl (Or.inr ⟨hA, hk1⟩)
    · exact Or.inr ⟨hA, hk2⟩
  · rintro ((⟨hA, _⟩ | ⟨hA, _⟩) | ⟨hA, _⟩) <;> exact hA

/-- For `3 ≤ k` on a ground set `α` of cardinality `2 * k`, an intersecting temperate subfamily
`𝒜 ⊆ threeLayer α k` attains `maxThreeLayerCard k` if and only if `𝒜 = lightning k a` for some
element `a : α`. -/
theorem card_eq_maxThreeLayerCard_iff_exists_lightning {α : Type*} [Fintype α] [DecidableEq α]
    {k : ℕ} (hk : 3 ≤ k) (hcard : Fintype.card α = 2 * k) {𝒜 : Finset (Finset α)}
    (hSub : 𝒜 ⊆ threeLayer α k) (hInt : (𝒜 : Set (Finset α)).Intersecting)
    (hTemp : IsTemperate 𝒜) :
    #𝒜 = maxThreeLayerCard k ↔ ∃ a : α, 𝒜 = lightning k a := by
  refine ⟨fun hEq ↦ ?_, ?_⟩
  · obtain ⟨hL0_card, hL1_sub, hL2_card, hAvoid⟩ :=
      eq_conditions_of_card_eq_maxThreeLayerCard_of_three_le hk hcard hSub hInt hTemp hEq
    obtain ⟨a, hL2_eq, hL0_eq⟩ :=
      exists_avoiding_element_of_shadow_two_avoidance hk hcard
        Finset.inter_subset_right Finset.inter_subset_right hL2_card hL0_card hAvoid
    have hL1_eq : 𝒜 ∩ Finset.univ.powersetCard (k + 1) = Finset.univ.powersetCard (k + 1) :=
      Finset.inter_eq_right.mpr hL1_sub
    refine ⟨a, ?_⟩
    rw [eq_union_inter_layers_of_subset_threeLayer hSub, hL0_eq, hL1_eq, hL2_eq, ← lightning_def]
  · rintro ⟨a, rfl⟩
    exact card_lightning hcard a

/-- For `1 ≤ k` with `k ≠ 2` on a ground set `α` of cardinality `2 * k`, an intersecting temperate
subfamily `𝒜 ⊆ threeLayer α k` attains `maxThreeLayerCard k` if and only if `𝒜 = lightning k a`
for some `a : α`. -/
theorem card_eq_maxThreeLayerCard_iff_exists_lightning_of_ne_two {α : Type*} [Fintype α]
    [DecidableEq α] {k : ℕ} (hk : 1 ≤ k) (hk2 : k ≠ 2) (hcard : Fintype.card α = 2 * k)
    {𝒜 : Finset (Finset α)} (hSub : 𝒜 ⊆ threeLayer α k)
    (hInt : (𝒜 : Set (Finset α)).Intersecting) (hTemp : IsTemperate 𝒜) :
    #𝒜 = maxThreeLayerCard k ↔ ∃ a : α, 𝒜 = lightning k a := by
  rcases eq_or_lt_of_le hk with rfl | hk_gt
  · exact card_eq_maxThreeLayerCard_one_iff (by omega) hSub hInt hTemp
  · exact card_eq_maxThreeLayerCard_iff_exists_lightning (by omega) hcard hSub hInt hTemp

/-! ### 3. Largest intersecting temperate three-layer family characterizations -/

/-- A family `𝒜` is a largest intersecting temperate three-layer family at parameter `k` if it is
an intersecting temperate subfamily of `threeLayer α k` of maximum cardinality among all such
subfamilies. -/
def IsLargestThreeLayer {α : Type*} [Fintype α] [DecidableEq α] (k : ℕ)
    (𝒜 : Finset (Finset α)) : Prop :=
  𝒜 ⊆ threeLayer α k ∧ (𝒜 : Set (Finset α)).Intersecting ∧ IsTemperate 𝒜 ∧
    ∀ ℬ : Finset (Finset α),
      ℬ ⊆ threeLayer α k → (ℬ : Set (Finset α)).Intersecting → IsTemperate ℬ → #ℬ ≤ #𝒜

/-- Unfolding characterization of `IsLargestThreeLayer`. -/
theorem isLargestThreeLayer_def {α : Type*} [Fintype α] [DecidableEq α] (k : ℕ)
    (𝒜 : Finset (Finset α)) :
    IsLargestThreeLayer k 𝒜 ↔
      𝒜 ⊆ threeLayer α k ∧ (𝒜 : Set (Finset α)).Intersecting ∧ IsTemperate 𝒜 ∧
        ∀ ℬ : Finset (Finset α),
          ℬ ⊆ threeLayer α k → (ℬ : Set (Finset α)).Intersecting → IsTemperate ℬ →
            #ℬ ≤ #𝒜 := by
  rfl

/-- For `1 ≤ k` on a ground set `α` of cardinality `2 * k`, a family `𝒜` is a largest intersecting
temperate three-layer family if and only if it is an intersecting temperate subfamily of
`threeLayer α k` of cardinality `maxThreeLayerCard k`. -/
theorem isLargestThreeLayer_iff_card_eq {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    (hk : 1 ≤ k) (hcard : Fintype.card α = 2 * k) {𝒜 : Finset (Finset α)} :
    IsLargestThreeLayer k 𝒜 ↔
      𝒜 ⊆ threeLayer α k ∧ (𝒜 : Set (Finset α)).Intersecting ∧ IsTemperate 𝒜 ∧
        #𝒜 = maxThreeLayerCard k := by
  rw [isLargestThreeLayer_def]
  constructor
  · rintro ⟨hSub, hInt, hTemp, hMax⟩
    obtain ⟨a⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card α)
    have hle : #𝒜 ≤ maxThreeLayerCard k :=
      card_le_maxThreeLayerCard hk hcard hSub hInt hTemp
    have hge : maxThreeLayerCard k ≤ #𝒜 := by
      rw [← card_lightning hcard a]
      exact hMax (lightning k a) (lightning_subset_threeLayer k a)
        (intersecting_lightning hcard a) (isTemperate_lightning k a)
    exact ⟨hSub, hInt, hTemp, le_antisymm hle hge⟩
  · rintro ⟨hSub, hInt, hTemp, hCard⟩
    refine ⟨hSub, hInt, hTemp, fun ℬ hℬSub hℬInt hℬTemp ↦ ?_⟩
    rw [hCard]
    exact card_le_maxThreeLayerCard hk hcard hℬSub hℬInt hℬTemp

/-- For `3 ≤ k` on a ground set `α` of cardinality `2 * k`, a family `𝒜` is a largest intersecting
temperate three-layer family if and only if `𝒜 = lightning k a` for some `a : α`. -/
theorem isLargestThreeLayer_iff_exists_lightning {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    (hk : 3 ≤ k) (hcard : Fintype.card α = 2 * k) {𝒜 : Finset (Finset α)} :
    IsLargestThreeLayer k 𝒜 ↔ ∃ a : α, 𝒜 = lightning k a := by
  rw [isLargestThreeLayer_iff_card_eq (by omega : 1 ≤ k) hcard]
  constructor
  · rintro ⟨hSub, hInt, hTemp, hCard⟩
    exact (card_eq_maxThreeLayerCard_iff_exists_lightning hk hcard hSub hInt hTemp).mp hCard
  · rintro ⟨a, rfl⟩
    exact ⟨lightning_subset_threeLayer k a, intersecting_lightning hcard a,
      isTemperate_lightning k a, card_lightning hcard a⟩

/-- Every largest intersecting temperate subfamily `𝒜 ⊆ threeLayer α k` on a ground set `α` of
cardinality `2 * k` (`3 ≤ k`) includes all `k`-sets containing some given `a : α`, all
`(k + 1)`-sets, and all `(k + 2)`-sets not containing `a`. -/
theorem exists_elem_subset_largestThreeLayer {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    (hk : 3 ≤ k) (hcard : Fintype.card α = 2 * k) {𝒜 : Finset (Finset α)}
    (hMax : IsLargestThreeLayer k 𝒜) :
    ∃ a : α,
      (∀ A : Finset α, #A = k → a ∈ A → A ∈ 𝒜) ∧
        (∀ A : Finset α, #A = k + 1 → A ∈ 𝒜) ∧
        (∀ A : Finset α, #A = k + 2 → a ∉ A → A ∈ 𝒜) := by
  obtain ⟨a, rfl⟩ := (isLargestThreeLayer_iff_exists_lightning hk hcard).mp hMax
  refine ⟨a, ?_, ?_, ?_⟩
  · intro A hAk haA
    exact mem_lightning.mpr (Or.inl ⟨hAk, haA⟩)
  · intro A hAk1
    exact mem_lightning.mpr (Or.inr (Or.inl hAk1))
  · intro A hAk2 haA
    exact mem_lightning.mpr (Or.inr (Or.inr ⟨hAk2, haA⟩))

/-- On a `4`-element ground set (`k = 2`), a family `𝒜` is a largest intersecting temperate
three-layer family if and only if either `𝒜 = lightning 2 a` for some `a : α` or
`𝒜 = triangleThreeLayer T` for some `3`-element subset `T : Finset α`. -/
theorem isLargestThreeLayer_two_iff {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : Fintype.card α = 4) {𝒜 : Finset (Finset α)} :
    IsLargestThreeLayer 2 𝒜 ↔
      (∃ a : α, 𝒜 = lightning 2 a) ∨ (∃ T : Finset α, #T = 3 ∧ 𝒜 = triangleThreeLayer T) := by
  rw [isLargestThreeLayer_iff_card_eq (by decide : 1 ≤ 2) (by omega : Fintype.card α = 2 * 2)]
  constructor
  · rintro ⟨hSub, hInt, hTemp, hCard⟩
    exact (card_eq_maxThreeLayerCard_two_iff hcard hSub hInt hTemp).mp hCard
  · rintro (⟨a, rfl⟩ | ⟨T, hT, rfl⟩)
    · exact ⟨lightning_subset_threeLayer 2 a,
        intersecting_lightning (by omega : Fintype.card α = 2 * 2) a,
        isTemperate_lightning 2 a,
        card_lightning (by omega : Fintype.card α = 2 * 2) a⟩
    · exact ⟨triangleThreeLayer_subset_threeLayer T,
        intersecting_triangleThreeLayer hcard hT,
        isTemperate_triangleThreeLayer T,
        card_triangleThreeLayer hcard hT⟩

/-! ### 4. Lightning injectivity and concrete intended-domain witness on `Fin 6` -/

/-- On a ground set `α` of cardinality `2 * k` (`1 ≤ k`), distinct centers determine distinct
lightning families. -/
theorem lightning_injective {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    (hk : 1 ≤ k) (hcard : Fintype.card α = 2 * k) :
    Function.Injective (lightning (α := α) k) := by
  intro a b heq
  by_contra hab
  let U : Finset α := ({a, b} : Finset α)ᶜ
  have hUcard : #U = 2 * k - 2 := by
    rw [Finset.card_compl, hcard, Finset.card_pair hab]
  have hpow_pos : 0 < #(U.powersetCard (k - 1)) := by
    rw [Finset.card_powersetCard, hUcard]
    exact Nat.choose_pos (by omega)
  obtain ⟨S, hS⟩ := Finset.card_pos.mp hpow_pos
  obtain ⟨hSU, hScard⟩ := Finset.mem_powersetCard.mp hS
  have haS : a ∉ S := fun ha ↦
    Finset.mem_compl.mp (hSU ha) (Finset.mem_insert_self a {b})
  have hbS : b ∉ S := fun hb ↦
    Finset.mem_compl.mp (hSU hb) (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
  let A : Finset α := insert a S
  have hAcard : #A = k := by
    rw [Finset.card_insert_of_notMem haS, hScard]
    omega
  have hbA : b ∉ A := by
    intro hb
    rcases Finset.mem_insert.mp hb with rfl | hb'
    · exact hab rfl
    · exact hbS hb'
  have hA_in_a : A ∈ lightning k a :=
    mem_lightning.mpr (Or.inl ⟨hAcard, Finset.mem_insert_self a S⟩)
  rw [heq, mem_lightning] at hA_in_a
  rcases hA_in_a with ⟨_, hb_in⟩ | hAk1 | ⟨hAk2, _⟩
  · exact hbA hb_in
  · omega
  · omega

private lemma card_lightning_layers {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    (hcard : Fintype.card α = 2 * k) (a : α) :
    #(lightning k a ∩ Finset.univ.powersetCard (k + 1)) = (2 * k).choose (k + 1) ∧
      #(lightning k a ∩ Finset.univ.powersetCard (k + 2)) = (2 * k - 1).choose (k + 2) := by
  have hL1 : lightning k a ∩ Finset.univ.powersetCard (k + 1) =
      Finset.univ.powersetCard (k + 1) := by
    ext A
    simp only [Finset.mem_inter, mem_lightning, Finset.mem_powersetCard, Finset.subset_univ,
      true_and]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨Or.inr (Or.inl h), h⟩⟩
  have hL2 : lightning k a ∩ Finset.univ.powersetCard (k + 2) =
      (Finset.univ.erase a).powersetCard (k + 2) := by
    ext A
    simp only [Finset.mem_inter, mem_lightning, Finset.mem_powersetCard, Finset.subset_univ,
      true_and]
    constructor
    · rintro ⟨hAl, hAk2⟩
      rcases hAl with ⟨hAk, _⟩ | hAk1 | ⟨_, haA⟩
      · omega
      · omega
      · refine ⟨fun x hx ↦ Finset.mem_erase.mpr ⟨?_, Finset.mem_univ x⟩, hAk2⟩
        rintro rfl
        exact haA hx
    · rintro ⟨hAsub, hAk2⟩
      have haA : a ∉ A := fun ha ↦ (Finset.mem_erase.mp (hAsub ha)).1 rfl
      exact ⟨Or.inr (Or.inr ⟨hAk2, haA⟩), hAk2⟩
  refine ⟨?_, ?_⟩
  · rw [hL1, Finset.card_powersetCard, Finset.card_univ, hcard]
  · rw [hL2, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_univ, hcard]

/-- Joint intended-domain witness on `Fin 6` (`k = 3`): `lightning 3 0` is a largest intersecting
temperate subfamily of `threeLayer (Fin 6) 3` of total cardinality `26` with layer sizes `10`,
`15`, and `1`, and is distinct from `lightning 3 1`. -/
theorem exists_intended_domain_lightning_fin_six :
    IsLargestThreeLayer 3 (lightning 3 (0 : Fin 6)) ∧
      #(lightning 3 (0 : Fin 6)) = 26 ∧
      #(lightning 3 (0 : Fin 6) ∩ Finset.univ.powersetCard 3) = 10 ∧
      #(lightning 3 (0 : Fin 6) ∩ Finset.univ.powersetCard 4) = 15 ∧
      #(lightning 3 (0 : Fin 6) ∩ Finset.univ.powersetCard 5) = 1 ∧
      lightning 3 (0 : Fin 6) ≠ lightning 3 (1 : Fin 6) := by
  let L := lightning 3 (0 : Fin 6)
  have hcard : Fintype.card (Fin 6) = 2 * 3 := Fintype.card_fin 6
  have hMax : IsLargestThreeLayer 3 L :=
    (isLargestThreeLayer_iff_exists_lightning (by decide : 3 ≤ 3) hcard).mpr ⟨0, rfl⟩
  have htot : #L = 26 := by
    rw [card_lightning hcard (0 : Fin 6), maxThreeLayerCard_def]
    decide
  obtain ⟨hL1_raw, hL2_raw⟩ := card_lightning_layers hcard (0 : Fin 6)
  have hL1 : #(L ∩ Finset.univ.powersetCard 4) = 15 := by
    have hc : (2 * 3).choose 4 = 15 := by decide
    exact hL1_raw.trans hc
  have hL2 : #(L ∩ Finset.univ.powersetCard 5) = 1 := by
    have hc : (2 * 3 - 1).choose 5 = 1 := by decide
    exact hL2_raw.trans hc
  have hdisj01 : Disjoint (L ∩ Finset.univ.powersetCard 3) (L ∩ Finset.univ.powersetCard 4) := by
    refine Finset.disjoint_left.mpr fun A h0 h1 ↦ ?_
    have hc0 := (Finset.mem_powersetCard.mp (Finset.mem_inter.mp h0).2).2
    have hc1 := (Finset.mem_powersetCard.mp (Finset.mem_inter.mp h1).2).2
    omega
  have hdisj012 : Disjoint
      ((L ∩ Finset.univ.powersetCard 3) ∪ (L ∩ Finset.univ.powersetCard 4))
      (L ∩ Finset.univ.powersetCard 5) := by
    refine Finset.disjoint_left.mpr fun A h01 h2 ↦ ?_
    have hc2 := (Finset.mem_powersetCard.mp (Finset.mem_inter.mp h2).2).2
    rcases Finset.mem_union.mp h01 with h0 | h1
    · have hc0 := (Finset.mem_powersetCard.mp (Finset.mem_inter.mp h0).2).2
      omega
    · have hc1 := (Finset.mem_powersetCard.mp (Finset.mem_inter.mp h1).2).2
      omega
  have hLsub : L ⊆ threeLayer (Fin 6) 3 := lightning_subset_threeLayer 3 (0 : Fin 6)
  have hsum : #L =
      #(L ∩ Finset.univ.powersetCard 3) + #(L ∩ Finset.univ.powersetCard 4) +
        #(L ∩ Finset.univ.powersetCard 5) := by
    conv_lhs => rw [eq_union_inter_layers_of_subset_threeLayer hLsub]
    rw [Finset.card_union_of_disjoint hdisj012, Finset.card_union_of_disjoint hdisj01]
  have hL0 : #(L ∩ Finset.univ.powersetCard 3) = 10 := by omega
  have hne : lightning 3 (0 : Fin 6) ≠ lightning 3 (1 : Fin 6) := fun h ↦
    (by decide : (0 : Fin 6) ≠ 1) (lightning_injective (by decide : 1 ≤ 3) hcard h)
  exact ⟨hMax, htot, hL0, hL1, hL2, hne⟩

end Papers.arxiv_2609_24747

end
