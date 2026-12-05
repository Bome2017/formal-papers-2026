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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Combinatorics.SetFamily.Intersecting
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Temperate Families, Chain Bounds, and Lightnings

This module formalizes the foundational definitions, sunflower criteria, chain inequality,
complementary-pair bounds, odd-order maximum theorem, and three-layer lightning construction
for intersecting temperate set families under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_24747.IsTemperate`: predicate that every member `A ∈ 𝒜` contains at most
  `#A` proper subsets belonging to `𝒜`.
* `Papers.arxiv_2609_24747.intersecting_coe_iff`: equivalence between
  `(𝒜 : Set (Finset α)).Intersecting` and pairwise nonempty intersection `(A ∩ B).Nonempty`.
* `Papers.arxiv_2609_24747.IsRSunflower`, `Papers.arxiv_2609_24747.IsRSunflowerFree`,
  `Papers.arxiv_2609_24747.IsOddSunflower`, `Papers.arxiv_2609_24747.IsOddSunflowerFree`:
  `r`-sunflowers, odd sunflowers, and the corresponding avoidance predicates.
* `Papers.arxiv_2609_24747.isRSunflowerFree_three_of_isOddSunflowerFree` and
  `Papers.arxiv_2609_24747.isTemperate_of_isOddSunflowerFree`: odd-sunflower-free families are
  both `3`-sunflower-free and temperate.
* `Papers.arxiv_2609_24747.sum_one_div_choose_le_two`: Lubell-type reciprocal binomial sum bound
  `∑ A ∈ 𝒜, 1 / n.choose #A ≤ 2` for temperate families not containing `∅`.
* `Papers.arxiv_2609_24747.IsComplementaryPair`,
  `Papers.arxiv_2609_24747.two_mul_card_inter_pairLayers_le`,
  `Papers.arxiv_2609_24747.two_mul_card_inter_middleLayer_le`: complementary pairs and half-size
  bounds on paired and middle hypercube layers.
* `Papers.arxiv_2609_24747.oddTwoLayer_props` and
  `Papers.arxiv_2609_24747.card_le_choose_add_choose_of_odd`: optimality of the two middle-above
  layers `powersetCard k ∪ powersetCard (k + 1)` on an odd ground set of size `2 * k - 1`.
* `Papers.arxiv_2609_24747.threeLayer`, `Papers.arxiv_2609_24747.lightning`, and
  `Papers.arxiv_2609_24747.maxThreeLayerCard`: the three-layer ambient family, the lightning
  family centered at an element `a`, and verification that every lightning on `2 * k` elements is
  an intersecting temperate three-layer family of cardinality `maxThreeLayerCard k`.

## Source correspondence

* Section 1 (`main_3_.tex`, lines 44–47): `IsTemperate`, `intersecting_coe_iff`, `elemMult`,
  `IsRSunflower`, `IsRSunflowerFree`, `IsOddSunflower`, `IsOddSunflowerFree`,
  `isRSunflowerFree_three_of_isOddSunflowerFree`, `isTemperate_of_isOddSunflowerFree`.
* Section 2, Lemma 1 (`\label{chains}`, `main_3_.tex`, lines 54–66): `sum_one_div_choose_le_two`.
* Section 2 (`main_3_.tex`, lines 68–73): `IsComplementaryPair`,
  `not_isComplementaryPair_of_intersecting`, `two_mul_card_inter_pairLayers_le`,
  `two_mul_card_inter_middleLayer_le`, `oddTwoLayer_props`, `card_le_choose_add_choose_of_odd`.
* Section 3 (`main_3_.tex`, line 76): `threeLayer`, `lightning`, `maxThreeLayerCard`,
  `lightning_subset_threeLayer`, `intersecting_lightning`, `isTemperate_lightning`,
  `card_lightning`.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2609_24747

/-! ### Section 1: Temperate and intersecting families -/

section Temperate

variable {α : Type*} [DecidableEq α]

/-- A finite family `𝒜` of finite sets is temperate if every member `A ∈ 𝒜` contains at most `#A`
proper subsets belonging to `𝒜`. -/
def IsTemperate (𝒜 : Finset (Finset α)) : Prop :=
  ∀ A ∈ 𝒜, #(𝒜.filter (· ⊂ A)) ≤ #A

/-- Unfolding characterization of `IsTemperate`. -/
theorem isTemperate_def (𝒜 : Finset (Finset α)) :
    IsTemperate 𝒜 ↔ ∀ A ∈ 𝒜, #(𝒜.filter (· ⊂ A)) ≤ #A := by
  rfl

@[simp]
theorem isTemperate_empty : IsTemperate (∅ : Finset (Finset α)) := by
  intro A hA
  exact False.elim (Finset.notMem_empty A hA)

@[simp]
theorem isTemperate_singleton (A : Finset α) : IsTemperate ({A} : Finset (Finset α)) := by
  intro B hB
  rcases Finset.mem_singleton.mp hB with rfl
  have hfilter : ({B} : Finset (Finset α)).filter (· ⊂ B) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro C hC
    rcases Finset.mem_singleton.mp hC with rfl
    exact ssubset_irrefl C
  rw [hfilter, Finset.card_empty]
  exact Nat.zero_le _

/-- Subfamilies of a temperate family are temperate. -/
theorem IsTemperate.mono {𝒜 ℬ : Finset (Finset α)} (hsub : 𝒜 ⊆ ℬ) (hℬ : IsTemperate ℬ) :
    IsTemperate 𝒜 :=
  fun A hA ↦ (Finset.card_le_card (Finset.filter_subset_filter _ hsub)).trans (hℬ A (hsub hA))

/-- Every member `A` of a temperate family `𝒜` has at most `#A` proper subsets in `𝒜`. -/
theorem IsTemperate.card_filter_ssubset_le {𝒜 : Finset (Finset α)} (h𝒜 : IsTemperate 𝒜)
    {A : Finset α} (hA : A ∈ 𝒜) : #(𝒜.filter (· ⊂ A)) ≤ #A :=
  h𝒜 A hA

/-- A family `𝒜 : Finset (Finset α)` is intersecting if and only if every pair of members has
nonempty intersection. -/
theorem intersecting_coe_iff {𝒜 : Finset (Finset α)} :
    (𝒜 : Set (Finset α)).Intersecting ↔ ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, (A ∩ B).Nonempty := by
  constructor
  · intro h A hA B hB
    exact Finset.not_disjoint_iff_nonempty_inter.mp (h hA hB)
  · intro h A hA B hB
    exact Finset.not_disjoint_iff_nonempty_inter.mpr (h A hA B hB)

end Temperate

/-! ### Section 1: Sunflowers and odd sunflowers -/

section Sunflowers

private lemma zmod2_add_self (z : ZMod 2) : z + z = 0 := by
  fin_cases z <;> rfl

private lemma pi_zmod2_add_self {ι : Type*} (v : ι → ZMod 2) : v + v = 0 := by
  ext x
  exact zmod2_add_self (v x)

private lemma odd_succ_of_zmod2_eq_zero {m : ℕ} (hm : (m : ZMod 2) = 0) : Odd (m + 1) := by
  have hval : (m : ZMod 2).val = 0 := by rw [hm]; rfl
  rw [ZMod.val_natCast] at hval
  exact ⟨m / 2, by omega⟩

private lemma odd_of_zmod2_eq_one {m : ℕ} (hm : (m : ZMod 2) = 1) : Odd m := by
  have hval : (m : ZMod 2).val = 1 := by rw [hm]; rfl
  rw [ZMod.val_natCast] at hval
  exact ⟨m / 2, by omega⟩

variable {α : Type*} [DecidableEq α]

/-- The multiplicity of an element `x` in a set family `𝒮`, i.e., the number of sets in `𝒮`
containing `x`. -/
def elemMult (𝒮 : Finset (Finset α)) (x : α) : ℕ :=
  #(𝒮.filter (x ∈ ·))

/-- Unfolding characterization of `elemMult`. -/
theorem elemMult_def (𝒮 : Finset (Finset α)) (x : α) :
    elemMult 𝒮 x = #(𝒮.filter (x ∈ ·)) := by
  rfl

@[simp]
theorem elemMult_empty (x : α) : elemMult (∅ : Finset (Finset α)) x = 0 := by
  rfl

@[simp]
theorem elemMult_singleton (A : Finset α) (x : α) :
    elemMult ({A} : Finset (Finset α)) x = if x ∈ A then 1 else 0 := by
  rw [elemMult, Finset.filter_singleton]
  split_ifs <;> simp

/-- A family `𝒮` is an `r`-sunflower if `#𝒮 = r` and every element of `α` lies in `0`, `1`, or `r`
members of `𝒮`. -/
def IsRSunflower (r : ℕ) (𝒮 : Finset (Finset α)) : Prop :=
  #𝒮 = r ∧ ∀ x : α, elemMult 𝒮 x = 0 ∨ elemMult 𝒮 x = 1 ∨ elemMult 𝒮 x = r

/-- Unfolding characterization of `IsRSunflower`. -/
theorem isRSunflower_def (r : ℕ) (𝒮 : Finset (Finset α)) :
    IsRSunflower r 𝒮 ↔
      #𝒮 = r ∧ ∀ x : α, elemMult 𝒮 x = 0 ∨ elemMult 𝒮 x = 1 ∨ elemMult 𝒮 x = r := by
  rfl

/-- A family `𝒞` is `r`-sunflower-free if no subfamily `𝒮 ⊆ 𝒞` is an `r`-sunflower. -/
def IsRSunflowerFree (r : ℕ) (𝒞 : Finset (Finset α)) : Prop :=
  ∀ 𝒮 ⊆ 𝒞, ¬IsRSunflower r 𝒮

/-- Unfolding characterization of `IsRSunflowerFree`. -/
theorem isRSunflowerFree_def (r : ℕ) (𝒞 : Finset (Finset α)) :
    IsRSunflowerFree r 𝒞 ↔ ∀ 𝒮 ⊆ 𝒞, ¬IsRSunflower r 𝒮 := by
  rfl

/-- A family `𝒮` is an odd sunflower if `3 ≤ #𝒮` and every element of `α` appears in either `0` or
an odd number of sets in `𝒮`. -/
def IsOddSunflower (𝒮 : Finset (Finset α)) : Prop :=
  3 ≤ #𝒮 ∧ ∀ x : α, elemMult 𝒮 x = 0 ∨ Odd (elemMult 𝒮 x)

/-- Unfolding characterization of `IsOddSunflower`. -/
theorem isOddSunflower_def (𝒮 : Finset (Finset α)) :
    IsOddSunflower 𝒮 ↔ 3 ≤ #𝒮 ∧ ∀ x : α, elemMult 𝒮 x = 0 ∨ Odd (elemMult 𝒮 x) := by
  rfl

/-- A family `𝒞` is odd-sunflower-free if no subfamily `𝒮 ⊆ 𝒞` is an odd sunflower. -/
def IsOddSunflowerFree (𝒞 : Finset (Finset α)) : Prop :=
  ∀ 𝒮 ⊆ 𝒞, ¬IsOddSunflower 𝒮

/-- Unfolding characterization of `IsOddSunflowerFree`. -/
theorem isOddSunflowerFree_def (𝒞 : Finset (Finset α)) :
    IsOddSunflowerFree 𝒞 ↔ ∀ 𝒮 ⊆ 𝒞, ¬IsOddSunflower 𝒮 := by
  rfl

/-- Every odd-sunflower-free set family is `3`-sunflower-free. -/
theorem isRSunflowerFree_three_of_isOddSunflowerFree {𝒞 : Finset (Finset α)}
    (h : IsOddSunflowerFree 𝒞) : IsRSunflowerFree 3 𝒞 := by
  intro 𝒮 hsub ⟨hcard, hmult⟩
  refine h 𝒮 hsub ⟨by omega, fun x ↦ ?_⟩
  rcases hmult x with hx0 | hx1 | hx3
  · exact Or.inl hx0
  · exact Or.inr (hx1 ▸ odd_one)
  · exact Or.inr (hx3 ▸ ⟨1, rfl⟩)

private def subsetInd (A B : Finset α) : A → ZMod 2 :=
  fun x ↦ if x.1 ∈ B then 1 else 0

private def xorSum (A : Finset α) (𝒯 : Finset (Finset α)) : A → ZMod 2 :=
  ∑ B ∈ 𝒯, subsetInd A B

private lemma subsetInd_eq_iff {A B₁ B₂ : Finset α} (h₁ : B₁ ⊆ A) (h₂ : B₂ ⊆ A) :
    subsetInd A B₁ = subsetInd A B₂ ↔ B₁ = B₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  ext y
  by_cases hy : y ∈ A
  · have hy' := congr_fun h ⟨y, hy⟩
    by_cases hB₁ : y ∈ B₁ <;> by_cases hB₂ : y ∈ B₂ <;> simp [subsetInd, hB₁, hB₂] at hy' ⊢
  · exact iff_of_false (fun hB ↦ hy (h₁ hB)) (fun hB ↦ hy (h₂ hB))

private lemma xorSum_apply_eq_elemMult (A : Finset α) (𝒯 : Finset (Finset α)) (x : A) :
    xorSum A 𝒯 x = (elemMult 𝒯 x.1 : ZMod 2) := by
  induction 𝒯 using Finset.induction_on with
  | empty => simp [xorSum, elemMult]
  | insert B 𝒯 hB ih =>
    rw [xorSum, Finset.sum_insert hB, Pi.add_apply, ← xorSum, ih, elemMult, elemMult,
      Finset.filter_insert]
    split_ifs with hx
    · rw [Finset.card_insert_of_notMem (by simp [hB]), Nat.cast_add, Nat.cast_one, add_comm]
      simp [subsetInd, hx]
    · simp [subsetInd, hx]

private lemma oddSunflower_insert_of_xorSum_eq_zero {𝒞 : Finset (Finset α)} {A : Finset α}
    (hA : A ∈ 𝒞) {𝒯 : Finset (Finset α)} (h𝒯𝒞 : 𝒯 ⊆ 𝒞.filter (· ⊂ A))
    (hEmpty : ∅ ∉ 𝒯) (hne : 𝒯.Nonempty) (hsum : xorSum A 𝒯 = 0) :
    insert A 𝒯 ⊆ 𝒞 ∧ IsOddSunflower (insert A 𝒯) := by
  have hsubA : ∀ B ∈ 𝒯, B ⊂ A := fun B hB ↦ (Finset.mem_filter.mp (h𝒯𝒞 hB)).2
  have hsub𝒞 : insert A 𝒯 ⊆ 𝒞 :=
    Finset.insert_subset hA (h𝒯𝒞.trans (Finset.filter_subset _ _))
  have hAnot : A ∉ 𝒯 := fun hmem ↦ (hsubA A hmem).ne rfl
  have hcard3 : 3 ≤ #𝒯 := by
    have hpos : 0 < #𝒯 := Finset.card_pos.mpr hne
    rcases hcard : #𝒯 with _ | _ | _ | n
    · omega
    · obtain ⟨B, rfl⟩ := Finset.card_eq_one.mp hcard
      rw [xorSum, Finset.sum_singleton] at hsum
      have h0eq : subsetInd A ∅ = 0 := by
        ext y
        simp [subsetInd]
      have hB0 : subsetInd A B = subsetInd A ∅ := hsum.trans h0eq.symm
      have hBeq : B = ∅ :=
        (subsetInd_eq_iff (hsubA B (Finset.mem_singleton_self B)).subset
            (Finset.empty_subset A)).mp hB0
      exact False.elim (hEmpty (hBeq ▸ Finset.mem_singleton_self B))
    · obtain ⟨B₁, B₂, hne12, rfl⟩ := Finset.card_eq_two.mp hcard
      have hadd : subsetInd A B₁ + subsetInd A B₂ = 0 := by
        simpa [xorSum, Finset.sum_pair hne12] using hsum
      have heq : subsetInd A B₁ = subsetInd A B₂ := by
        calc
          subsetInd A B₁ = subsetInd A B₁ + 0 := (add_zero _).symm
          _ = subsetInd A B₁ + (subsetInd A B₁ + subsetInd A B₂) := by rw [hadd]
          _ = (subsetInd A B₁ + subsetInd A B₁) + subsetInd A B₂ := (add_assoc _ _ _).symm
          _ = subsetInd A B₂ := by rw [pi_zmod2_add_self, zero_add]
      have hB1 : B₁ ⊆ A := (hsubA B₁ (by simp)).subset
      have hB2 : B₂ ⊆ A := (hsubA B₂ (by simp)).subset
      exact False.elim (hne12 ((subsetInd_eq_iff hB1 hB2).mp heq))
    · omega
  refine ⟨hsub𝒞, ?_, fun x ↦ ?_⟩
  · rw [Finset.card_insert_of_notMem hAnot]
    omega
  · by_cases hx : x ∈ A
    · right
      have hmult : elemMult (insert A 𝒯) x = elemMult 𝒯 x + 1 := by
        simp [elemMult, Finset.filter_insert, hx, hAnot]
      rw [hmult]
      apply odd_succ_of_zmod2_eq_zero
      rw [← xorSum_apply_eq_elemMult A 𝒯 ⟨x, hx⟩, hsum]
      rfl
    · left
      rw [elemMult, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro B hB hxB
      rcases Finset.mem_insert.mp hB with rfl | hB𝒯
      · exact hx hxB
      · exact hx ((hsubA B hB𝒯).subset hxB)

/-- Every odd-sunflower-free set family is temperate. -/
theorem isTemperate_of_isOddSunflowerFree {𝒞 : Finset (Finset α)}
    (h : IsOddSunflowerFree 𝒞) : IsTemperate 𝒞 := by
  intro A hA
  by_contra! hlt
  let P : Finset (Finset α) := 𝒞.filter (· ⊂ A)
  have hltP : #A < #P := hlt
  have hPsub : P ⊆ A.powerset.erase A := by
    intro B hB
    have hss : B ⊂ A := (Finset.mem_filter.mp hB).2
    exact Finset.mem_erase.mpr ⟨hss.ne, Finset.mem_powerset.mpr hss.subset⟩
  have hcardPle : #P ≤ 2 ^ #A - 1 := by
    calc
      #P ≤ #(A.powerset.erase A) := Finset.card_le_card hPsub
      _ = #A.powerset - 1 := Finset.card_erase_of_mem (Finset.mem_powerset_self A)
      _ = 2 ^ #A - 1 := by rw [Finset.card_powerset]
  have hA2 : 2 ≤ #A := by
    rcases hAc : #A with _ | _ | n
    · rw [hAc] at hltP hcardPle; omega
    · rw [hAc] at hltP hcardPle; omega
    · omega
  let P' : Finset (Finset α) := P.erase ∅
  have hP'sub : P' ⊆ P := Finset.erase_subset ∅ P
  have hEmptyNot : ∅ ∉ P' := Finset.notMem_erase ∅ P
  have hcardP' : #A ≤ #P' := by
    by_cases h0 : ∅ ∈ P
    · have hc : #P' = #P - 1 := Finset.card_erase_of_mem h0
      omega
    · have hc : #P' = #P := congrArg Finset.card (Finset.erase_eq_of_notMem h0)
      omega
  by_cases hInj : Set.InjOn (xorSum A) (P'.powerset : Set (Finset (Finset α)))
  · have himg : #(P'.powerset.image (xorSum A)) = 2 ^ #P' := by
      rw [Finset.card_image_of_injOn hInj, Finset.card_powerset]
    have huniv : #(Finset.univ : Finset (A → ZMod 2)) = 2 ^ #A := by
      simp [Fintype.card_pi]
    have hle_pow : 2 ^ #P' ≤ 2 ^ #A := by
      rw [← himg, ← huniv]
      exact Finset.card_le_card (Finset.subset_univ _)
    have hge_pow : 2 ^ #A ≤ 2 ^ #P' := Nat.pow_le_pow_right (by decide) hcardP'
    have heq_pow : 2 ^ #P' = 2 ^ #A := le_antisymm hle_pow hge_pow
    have heq_card : #P' = #A := Nat.pow_right_injective (by decide) heq_pow
    have h0mem : ∅ ∈ P := by
      by_contra h0
      have hc : #P' = #P := congrArg Finset.card (Finset.erase_eq_of_notMem h0)
      omega
    have himg_univ : P'.powerset.image (xorSum A) = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [himg, huniv, heq_pow])
    have h1mem : (fun _ : A ↦ (1 : ZMod 2)) ∈ P'.powerset.image (xorSum A) := by
      rw [himg_univ]
      exact Finset.mem_univ _
    obtain ⟨𝒯, h𝒯pow, h𝒯one⟩ := Finset.mem_image.mp h1mem
    have h𝒯sub : 𝒯 ⊆ P' := Finset.mem_powerset.mp h𝒯pow
    have h𝒯card2 : 2 ≤ #𝒯 := by
      rcases h𝒯c : #𝒯 with _ | _ | n
      · rw [Finset.card_eq_zero] at h𝒯c
        subst h𝒯c
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < #A)
        have hx1 := congr_fun h𝒯one ⟨x, hx⟩
        simp [xorSum] at hx1
      · obtain ⟨B, rfl⟩ := Finset.card_eq_one.mp h𝒯c
        have hBss : B ⊂ A :=
          (Finset.mem_filter.mp (hP'sub (h𝒯sub (Finset.mem_singleton_self B)))).2
        obtain ⟨x, hxA, hxB⟩ := Finset.exists_of_ssubset hBss
        have hx1 := congr_fun h𝒯one ⟨x, hxA⟩
        simp [xorSum, subsetInd, hxB] at hx1
      · omega
    have h𝒯mult : ∀ x : α, elemMult 𝒯 x = 0 ∨ Odd (elemMult 𝒯 x) := by
      intro x
      by_cases hx : x ∈ A
      · right
        apply odd_of_zmod2_eq_one
        rw [← xorSum_apply_eq_elemMult A 𝒯 ⟨x, hx⟩, h𝒯one]
      · left
        rw [elemMult, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro B hB hxB
        have hBss : B ⊂ A := (Finset.mem_filter.mp (hP'sub (h𝒯sub hB))).2
        exact hx (hBss.subset hxB)
    by_cases h𝒯3 : 3 ≤ #𝒯
    · exact h 𝒯 (h𝒯sub.trans (hP'sub.trans (Finset.filter_subset _ _))) ⟨h𝒯3, h𝒯mult⟩
    · have h0𝒞 : ∅ ∈ 𝒞 := (Finset.mem_filter.mp h0mem).1
      have h0not𝒯 : ∅ ∉ 𝒯 := fun h0𝒯 ↦ hEmptyNot (h𝒯sub h0𝒯)
      have hsub𝒮 : insert ∅ 𝒯 ⊆ 𝒞 :=
        Finset.insert_subset h0𝒞 (h𝒯sub.trans (hP'sub.trans (Finset.filter_subset _ _)))
      refine h (insert ∅ 𝒯) hsub𝒮 ⟨?_, fun x ↦ ?_⟩
      · rw [Finset.card_insert_of_notMem h0not𝒯]
        omega
      · have hmeq : elemMult (insert ∅ 𝒯) x = elemMult 𝒯 x := by
          simp [elemMult, Finset.filter_insert]
        rw [hmeq]
        exact h𝒯mult x
  · simp only [Set.InjOn, Finset.mem_coe, Finset.mem_powerset, not_forall] at hInj
    obtain ⟨𝒯₁, h𝒯₁, 𝒯₂, h𝒯₂, hsumEq, hne12⟩ := hInj
    let 𝒯 := (𝒯₁ \ 𝒯₂) ∪ (𝒯₂ \ 𝒯₁)
    have h𝒯sub : 𝒯 ⊆ P' :=
      Finset.union_subset (Finset.sdiff_subset.trans h𝒯₁) (Finset.sdiff_subset.trans h𝒯₂)
    have h𝒯ne : 𝒯.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      rw [Finset.union_eq_empty, Finset.sdiff_eq_empty_iff_subset,
        Finset.sdiff_eq_empty_iff_subset] at hempty
      exact hne12 (Finset.Subset.antisymm hempty.1 hempty.2)
    have hdisj : Disjoint (𝒯₁ \ 𝒯₂) (𝒯₂ \ 𝒯₁) :=
      Finset.disjoint_left.mpr fun _ hB1 hB2 ↦
        (Finset.mem_sdiff.mp hB2).2 (Finset.mem_sdiff.mp hB1).1
    have hsdiffEq : xorSum A (𝒯₁ \ 𝒯₂) = xorSum A (𝒯₂ \ 𝒯₁) := by
      have h1 : xorSum A (𝒯₁ \ 𝒯₂) + xorSum A (𝒯₁ ∩ 𝒯₂) = xorSum A 𝒯₁ := by
        rw [xorSum, xorSum, ← Finset.sum_union (Finset.disjoint_sdiff_inter 𝒯₁ 𝒯₂),
          Finset.sdiff_union_inter, ← xorSum]
      have h2 : xorSum A (𝒯₂ \ 𝒯₁) + xorSum A (𝒯₁ ∩ 𝒯₂) = xorSum A 𝒯₂ := by
        rw [Finset.inter_comm, xorSum, xorSum,
          ← Finset.sum_union (Finset.disjoint_sdiff_inter 𝒯₂ 𝒯₁),
          Finset.sdiff_union_inter, ← xorSum]
      exact add_right_cancel (h1.trans (hsumEq.trans h2.symm))
    have h𝒯sum : xorSum A 𝒯 = 0 := by
      rw [xorSum, Finset.sum_union hdisj, ← xorSum, ← xorSum, hsdiffEq]
      exact pi_zmod2_add_self _
    obtain ⟨hsub𝒞, hOdd⟩ :=
      oddSunflower_insert_of_xorSum_eq_zero hA (h𝒯sub.trans hP'sub)
        (fun h0 ↦ hEmptyNot (h𝒯sub h0)) h𝒯ne h𝒯sum
    exact h (insert A 𝒯) hsub𝒞 hOdd

end Sunflowers

/-! ### Section 2: Lubell chain bound for temperate families -/

section ChainBound

private lemma self_le_choose_of_lt {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k < m) : m ≤ m.choose k := by
  induction m generalizing k with
  | zero => omega
  | succ m ih =>
    rcases k with _ | _ | j
    · omega
    · simp
    · rw [Nat.choose_succ_succ]
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hkm) with hjm | hjm
      · subst hjm
        rw [Nat.choose_self, Nat.choose_succ_self_right]
      · have h1 : m ≤ m.choose (j + 1) := ih (by omega) (by omega)
        have h2 : m ≤ m.choose (j + 2) := ih (by omega) hjm
        change m + 1 ≤ m.choose (j + 1) + m.choose (j + 2)
        omega

private def initFin (n k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n ↦ i.1 < k)

private lemma card_initFin {n k : ℕ} (hk : k ≤ n) : #(initFin n k) = k := by
  have hbij : #(initFin n k) = #(Finset.univ : Finset (Fin k)) := by
    refine Finset.card_bij (fun (i : Fin n) hi ↦ (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin k))
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro i₁ _ i₂ _ heq
      simp only [Fin.mk.injEq] at heq
      exact Fin.ext heq
    · intro j _
      exact ⟨⟨j.1, j.2.trans_le hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩
  rw [hbij, Finset.card_fin]

private lemma initFin_subset {n j k : ℕ} (hjk : j ≤ k) : initFin n j ⊆ initFin n k := by
  intro i hi
  rw [initFin, Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, hi.2.trans_le hjk⟩

section ChainPrefixNoDec

variable {α : Type*} [Fintype α]

private def chainPrefix (σ : Fin (Fintype.card α) ≃ α) (k : ℕ) : Finset α :=
  (initFin (Fintype.card α) k).map σ.toEmbedding

private lemma card_chainPrefix (σ : Fin (Fintype.card α) ≃ α) {k : ℕ} (hk : k ≤ Fintype.card α) :
    #(chainPrefix σ k) = k := by
  rw [chainPrefix, Finset.card_map, card_initFin hk]

private lemma chainPrefix_subset (σ : Fin (Fintype.card α) ≃ α) {j k : ℕ} (hjk : j ≤ k) :
    chainPrefix σ j ⊆ chainPrefix σ k :=
  Finset.map_subset_map.mpr (initFin_subset hjk)

private lemma chainPrefix_trans (σ : Fin (Fintype.card α) ≃ α) (π : α ≃ α) (k : ℕ) :
    chainPrefix (σ.trans π) k = (chainPrefix σ k).map π.toEmbedding := by
  rw [chainPrefix, chainPrefix, Finset.map_map]
  rfl

private def onChain (σ : Fin (Fintype.card α) ≃ α) (A : Finset α) : Prop :=
  chainPrefix σ #A = A

end ChainPrefixNoDec

section SwapSubsets

variable {α : Type*} [DecidableEq α]

/-- Construct a permutation of `α` sending `A` to `A'` and fixing every element outside `M`,
given `A ⊆ M`, `A' ⊆ M`, and `#A = #A'`. -/
private noncomputable def swapSubsetsIn (M A A' : Finset α)
    (hAM : A ⊆ M) (hA'M : A' ⊆ M) (hcard : #A = #A') : α ≃ α :=
  let hcardDiff : #(M \ A) = #(M \ A') := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hAM, Finset.card_sdiff,
      Finset.inter_eq_left.mpr hA'M, hcard]
  let e₁ : {x // x ∈ A} ≃ {x // x ∈ A'} :=
    Fintype.equivOfCardEq ((Fintype.card_coe A).trans (hcard.trans (Fintype.card_coe A').symm))
  let e₂ : {x // x ∈ M \ A} ≃ {x // x ∈ M \ A'} :=
    Fintype.equivOfCardEq
      ((Fintype.card_coe (M \ A)).trans (hcardDiff.trans (Fintype.card_coe (M \ A')).symm))
  { toFun := fun x ↦
      if hxA : x ∈ A then (e₁ ⟨x, hxA⟩).1
      else if hxM : x ∈ M then (e₂ ⟨x, Finset.mem_sdiff.mpr ⟨hxM, hxA⟩⟩).1
      else x
    invFun := fun y ↦
      if hyA : y ∈ A' then (e₁.symm ⟨y, hyA⟩).1
      else if hyM : y ∈ M then (e₂.symm ⟨y, Finset.mem_sdiff.mpr ⟨hyM, hyA⟩⟩).1
      else y
    left_inv := fun x ↦ by
      by_cases hxA : x ∈ A
      · have hmem : (e₁ ⟨x, hxA⟩).1 ∈ A' := (e₁ ⟨x, hxA⟩).2
        simp [hxA, hmem]
      · by_cases hxM : x ∈ M
        · have hmem := Finset.mem_sdiff.mp (e₂ ⟨x, Finset.mem_sdiff.mpr ⟨hxM, hxA⟩⟩).2
          simp [hxA, hxM, hmem.1, hmem.2]
        · have hyA : x ∉ A' := fun h ↦ hxM (hA'M h)
          simp [hxA, hxM, hyA]
    right_inv := fun y ↦ by
      by_cases hyA : y ∈ A'
      · have hmem : (e₁.symm ⟨y, hyA⟩).1 ∈ A := (e₁.symm ⟨y, hyA⟩).2
        simp [hyA, hmem]
      · by_cases hyM : y ∈ M
        · have hmem := Finset.mem_sdiff.mp (e₂.symm ⟨y, Finset.mem_sdiff.mpr ⟨hyM, hyA⟩⟩).2
          simp [hyA, hyM, hmem.1, hmem.2]
        · have hxA : y ∉ A := fun h ↦ hyM (hAM h)
          simp [hyA, hyM, hxA] }

private lemma map_swapSubsetsIn_self (M A A' : Finset α)
    (hAM : A ⊆ M) (hA'M : A' ⊆ M) (hcard : #A = #A') :
    A.map (swapSubsetsIn M A A' hAM hA'M hcard).toEmbedding = A' := by
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    change swapSubsetsIn M A A' hAM hA'M hcard x ∈ A'
    simp [swapSubsetsIn, hx]
  · rw [Finset.card_map, hcard]

private lemma map_swapSubsetsIn_of_superset {M A A' S : Finset α}
    (hAM : A ⊆ M) (hA'M : A' ⊆ M) (hcard : #A = #A') (hMS : M ⊆ S) :
    S.map (swapSubsetsIn M A A' hAM hA'M hcard).toEmbedding = S := by
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨x, hxS, rfl⟩ := Finset.mem_map.mp hy
    change swapSubsetsIn M A A' hAM hA'M hcard x ∈ S
    dsimp [swapSubsetsIn]
    split_ifs with hxA hxM
    · exact hMS (hA'M (Subtype.prop _))
    · exact hMS ((Finset.mem_sdiff.mp (Subtype.prop _)).1)
    · exact hxS
  · rw [Finset.card_map]

end SwapSubsets

section ChainHelpers

variable {α : Type*} [Fintype α] [DecidableEq α]

private instance instDecidablePredOnChain (σ : Fin (Fintype.card α) ≃ α) :
    DecidablePred (onChain σ) :=
  fun A ↦ inferInstanceAs (Decidable (chainPrefix σ #A = A))

private def isMaxOnChain (𝒜 : Finset (Finset α)) (σ : Fin (Fintype.card α) ≃ α)
    (M : Finset α) : Prop :=
  onChain σ M ∧ ∀ B ∈ 𝒜, #M < #B → ¬onChain σ B

private instance instDecidablePredIsMaxOnChain (𝒜 : Finset (Finset α))
    (M : Finset α) : DecidablePred (fun σ ↦ isMaxOnChain 𝒜 σ M) :=
  fun σ ↦ inferInstanceAs (Decidable (onChain σ M ∧ ∀ B ∈ 𝒜, #M < #B → ¬onChain σ B))

private def maxEvent (𝒜 : Finset (Finset α)) (M : Finset α) :
    Finset (Fin (Fintype.card α) ≃ α) :=
  Finset.univ.filter (fun σ ↦ isMaxOnChain 𝒜 σ M)

private lemma choose_mul_card_filter_onChain (A : Finset α) :
    (Fintype.card α).choose #A *
        #(Finset.univ.filter (fun σ : Fin (Fintype.card α) ≃ α ↦ onChain σ A)) =
      #(Finset.univ : Finset (Fin (Fintype.card α) ≃ α)) := by
  have hk : #A ≤ Fintype.card α := A.card_le_univ
  have hpart : #(Finset.univ : Finset (Fin (Fintype.card α) ≃ α)) =
      ∑ B ∈ (Finset.univ : Finset α).powersetCard #A,
        #(Finset.univ.filter (fun σ : Fin (Fintype.card α) ≃ α ↦ chainPrefix σ #A = B)) := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext σ
      simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_powersetCard, Finset.mem_filter,
        true_and, true_iff]
      exact ⟨chainPrefix σ #A, ⟨Finset.subset_univ _, card_chainPrefix σ hk⟩, rfl⟩
    · intro B₁ _ B₂ _ hne
      refine Finset.disjoint_left.mpr fun σ h₁ h₂ ↦ ?_
      exact hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
  rw [hpart]
  have hfib : ∀ B ∈ (Finset.univ : Finset α).powersetCard #A,
      #(Finset.univ.filter (fun σ : Fin (Fintype.card α) ≃ α ↦ chainPrefix σ #A = B)) =
        #(Finset.univ.filter (fun σ : Fin (Fintype.card α) ≃ α ↦ onChain σ A)) := by
    intro B hB
    have hBcard : #A = #B := (Finset.mem_powersetCard.mp hB).2.symm
    let π := swapSubsetsIn Finset.univ A B (Finset.subset_univ _) (Finset.subset_univ _) hBcard
    have hπA : A.map π.toEmbedding = B :=
      map_swapSubsetsIn_self Finset.univ A B (Finset.subset_univ _) (Finset.subset_univ _) hBcard
    symm
    refine Finset.card_bij (fun σ _ ↦ σ.trans π) ?_ ?_ ?_
    · intro σ hσ
      have hAσ : chainPrefix σ #A = A := (Finset.mem_filter.mp hσ).2
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by rw [chainPrefix_trans, hAσ, hπA]⟩
    · intro σ₁ _ σ₂ _ heq
      ext i
      exact π.injective (Equiv.congr_fun heq i)
    · intro τ hτ
      have hBτ : chainPrefix τ #A = B := (Finset.mem_filter.mp hτ).2
      refine ⟨τ.trans π.symm, ?_, by ext i; simp⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      change chainPrefix (τ.trans π.symm) #A = A
      apply Finset.map_injective π.toEmbedding
      rw [← chainPrefix_trans, hπA]
      have htr : (τ.trans π.symm).trans π = τ := by ext i; simp
      rw [htr, hBτ]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    smul_eq_mul]

private lemma choose_mul_card_maxEvent_filter_onChain {𝒜 : Finset (Finset α)} {M A : Finset α}
    (hAM : A ⊂ M) :
    (#M).choose #A * #((maxEvent 𝒜 M).filter (fun σ ↦ onChain σ A)) = #(maxEvent 𝒜 M) := by
  have hkM : #A ≤ #M := Finset.card_le_card hAM.subset
  have hpart : #(maxEvent 𝒜 M) =
      ∑ A' ∈ M.powersetCard #A,
        #((maxEvent 𝒜 M).filter (fun σ ↦ chainPrefix σ #A = A')) := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext σ
      simp only [Finset.mem_biUnion, Finset.mem_powersetCard, Finset.mem_filter]
      refine ⟨fun hσ ↦ ?_, fun ⟨_, _, hσ, _⟩ ↦ hσ⟩
      have hMσ : chainPrefix σ #M = M := (Finset.mem_filter.mp hσ).2.1
      refine ⟨chainPrefix σ #A, ⟨?_, card_chainPrefix σ (hkM.trans M.card_le_univ)⟩, hσ, rfl⟩
      rw [← hMσ]
      exact chainPrefix_subset σ hkM
    · intro B₁ _ B₂ _ hne
      refine Finset.disjoint_left.mpr fun σ h₁ h₂ ↦ ?_
      exact hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
  rw [hpart]
  have hfib : ∀ A' ∈ M.powersetCard #A,
      #((maxEvent 𝒜 M).filter (fun σ ↦ chainPrefix σ #A = A')) =
        #((maxEvent 𝒜 M).filter (fun σ ↦ onChain σ A)) := by
    intro A' hA'
    obtain ⟨hA'M, hA'card⟩ := Finset.mem_powersetCard.mp hA'
    let π := swapSubsetsIn M A A' hAM.subset hA'M hA'card.symm
    have hπA : A.map π.toEmbedding = A' :=
      map_swapSubsetsIn_self M A A' hAM.subset hA'M hA'card.symm
    have hπSup : ∀ S : Finset α, M ⊆ S → S.map π.toEmbedding = S :=
      fun S hMS ↦ map_swapSubsetsIn_of_superset hAM.subset hA'M hA'card.symm hMS
    have hMaxPres : ∀ (ρ : Fin (Fintype.card α) ≃ α) (ψ : α ≃ α),
        (∀ S : Finset α, M ⊆ S → S.map ψ.toEmbedding = S) →
        isMaxOnChain 𝒜 ρ M → isMaxOnChain 𝒜 (ρ.trans ψ) M := by
      intro ρ ψ hψ ⟨hMρ, hBρ⟩
      have hMψ : chainPrefix (ρ.trans ψ) #M = M := by
        rw [chainPrefix_trans, hMρ, hψ M Finset.Subset.rfl]
      refine ⟨hMψ, fun B hB hMB hBon ↦ hBρ B hB hMB ?_⟩
      have hMsub : M ⊆ chainPrefix ρ #B := by
        rw [← hMρ]
        exact chainPrefix_subset ρ hMB.le
      have hEq : chainPrefix (ρ.trans ψ) #B = chainPrefix ρ #B := by
        rw [chainPrefix_trans, hψ _ hMsub]
      exact hEq.symm.trans hBon
    have hπSymmSup : ∀ S : Finset α, M ⊆ S → S.map π.symm.toEmbedding = S := by
      intro S hMS
      apply Finset.map_injective π.toEmbedding
      have hcomp : (S.map π.symm.toEmbedding).map π.toEmbedding = S := by
        ext x
        simp
      rw [hcomp, hπSup S hMS]
    symm
    refine Finset.card_bij (fun σ _ ↦ σ.trans π) ?_ ?_ ?_
    · intro σ hσ
      obtain ⟨hσMax, hσA⟩ := Finset.mem_filter.mp hσ
      rw [Finset.mem_filter, maxEvent, Finset.mem_filter]
      exact ⟨⟨Finset.mem_univ _, hMaxPres σ π hπSup (Finset.mem_filter.mp hσMax).2⟩,
        by rw [chainPrefix_trans, hσA, hπA]⟩
    · intro σ₁ _ σ₂ _ heq
      ext i
      exact π.injective (Equiv.congr_fun heq i)
    · intro τ hτ
      obtain ⟨hτMax, hτA'⟩ := Finset.mem_filter.mp hτ
      refine ⟨τ.trans π.symm, ?_, by ext i; simp⟩
      rw [Finset.mem_filter, maxEvent, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ _, hMaxPres τ π.symm hπSymmSup (Finset.mem_filter.mp hτMax).2⟩, ?_⟩
      change chainPrefix (τ.trans π.symm) #A = A
      apply Finset.map_injective π.toEmbedding
      rw [← chainPrefix_trans, hπA]
      have htr : (τ.trans π.symm).trans π = τ := by ext i; simp
      rw [htr, hτA']
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]

private lemma sum_maxEvent_card_filter_le_two {𝒜 : Finset (Finset α)}
    (hTemp : IsTemperate 𝒜) (hEmpty : ∅ ∉ 𝒜) {M : Finset α} (hM : M ∈ 𝒜) :
    ∑ σ ∈ maxEvent 𝒜 M, #(𝒜.filter (onChain σ)) ≤ 2 * #(maxEvent 𝒜 M) := by
  have hm1 : 1 ≤ #M := by
    have hne : M.Nonempty := Finset.nonempty_iff_ne_empty.mpr (fun h ↦ hEmpty (h ▸ hM))
    exact Finset.card_pos.mpr hne
  have hdecomp : ∀ σ ∈ maxEvent 𝒜 M,
      #(𝒜.filter (onChain σ)) = 1 + #((𝒜.filter (· ⊂ M)).filter (onChain σ)) := by
    intro σ hσ
    obtain ⟨hMσ, hMax⟩ := (Finset.mem_filter.mp hσ).2
    have heq : 𝒜.filter (onChain σ) = insert M ((𝒜.filter (· ⊂ M)).filter (onChain σ)) := by
      ext A
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hA, hAσ⟩
        have hle : #A ≤ #M := by
          by_contra! hlt
          exact hMax A hA hlt hAσ
        have hsub : A ⊆ M := by
          rw [← hAσ, ← hMσ]
          exact chainPrefix_subset σ hle
        rcases eq_or_ssubset_of_subset hsub with rfl | hss
        · exact Or.inl rfl
        · exact Or.inr ⟨⟨hA, hss⟩, hAσ⟩
      · rintro (rfl | ⟨⟨hA, _⟩, hAσ⟩)
        · exact ⟨hM, hMσ⟩
        · exact ⟨hA, hAσ⟩
    rw [heq, Finset.card_insert_of_notMem (by simp), add_comm]
  rw [Finset.sum_congr rfl hdecomp, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  have hswap : ∑ σ ∈ maxEvent 𝒜 M, #((𝒜.filter (· ⊂ M)).filter (onChain σ)) =
      ∑ A ∈ 𝒜.filter (· ⊂ M), #((maxEvent 𝒜 M).filter (fun σ ↦ onChain σ A)) := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  rw [hswap, two_mul]
  gcongr
  have hmul : #M * ∑ A ∈ 𝒜.filter (· ⊂ M), #((maxEvent 𝒜 M).filter (fun σ ↦ onChain σ A)) ≤
      #M * #(maxEvent 𝒜 M) := by
    rw [Finset.mul_sum]
    have hterm : ∀ A ∈ 𝒜.filter (· ⊂ M),
        #M * #((maxEvent 𝒜 M).filter (fun σ ↦ onChain σ A)) ≤ #(maxEvent 𝒜 M) := by
      intro A hA
      obtain ⟨hA𝒜, hAM⟩ := Finset.mem_filter.mp hA
      have hA1 : 1 ≤ #A :=
        Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (fun h ↦ hEmpty (h ▸ hA𝒜)))
      have hchoose : #M ≤ (#M).choose #A :=
        self_le_choose_of_lt hA1 (Finset.card_lt_card hAM)
      calc
        #M * #((maxEvent 𝒜 M).filter (fun σ ↦ onChain σ A)) ≤
            (#M).choose #A * #((maxEvent 𝒜 M).filter (fun σ ↦ onChain σ A)) :=
          Nat.mul_le_mul_right _ hchoose
        _ = #(maxEvent 𝒜 M) := choose_mul_card_maxEvent_filter_onChain hAM
    calc
      ∑ A ∈ 𝒜.filter (· ⊂ M), #M * #((maxEvent 𝒜 M).filter (fun σ ↦ onChain σ A)) ≤
          ∑ _A ∈ 𝒜.filter (· ⊂ M), #(maxEvent 𝒜 M) := Finset.sum_le_sum hterm
      _ = #(𝒜.filter (· ⊂ M)) * #(maxEvent 𝒜 M) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ #M * #(maxEvent 𝒜 M) := Nat.mul_le_mul_right _ (hTemp M hM)
  exact Nat.le_of_mul_le_mul_left hmul (by omega)

end ChainHelpers

/-- For any temperate family `𝒜` of subsets of a finite type `α` with `∅ ∉ 𝒜`, the sum of
`1 / (Fintype.card α).choose #A` over `A ∈ 𝒜` is at most `2`. -/
theorem sum_one_div_choose_le_two {α : Type*} [Fintype α] [DecidableEq α]
    {𝒜 : Finset (Finset α)} (hTemp : IsTemperate 𝒜) (hEmpty : ∅ ∉ 𝒜) :
    ∑ A ∈ 𝒜, (1 : ℚ) / ((Fintype.card α).choose #A : ℚ) ≤ 2 := by
  let Ω := Fin (Fintype.card α) ≃ α
  let N : ℕ := #(Finset.univ : Finset Ω)
  have hNpos : 0 < N := Finset.card_pos.mpr ⟨(Fintype.equivFin α).symm, Finset.mem_univ _⟩
  have hNposQ : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr hNpos
  have hdisj : (𝒜 : Set (Finset α)).PairwiseDisjoint (maxEvent 𝒜) := by
    intro M₁ hM₁ M₂ hM₂ hne
    refine Finset.disjoint_left.mpr fun σ h₁ h₂ ↦ ?_
    obtain ⟨h1on, h1max⟩ := (Finset.mem_filter.mp h₁).2
    obtain ⟨h2on, h2max⟩ := (Finset.mem_filter.mp h₂).2
    rcases lt_trichotomy #M₁ #M₂ with hlt | heq | hgt
    · exact h1max M₂ hM₂ hlt h2on
    · exact hne (h1on.symm.trans (heq ▸ h2on))
    · exact h2max M₁ hM₁ hgt h1on
  have hsumNat : ∑ A ∈ 𝒜, #(Finset.univ.filter (fun σ : Ω ↦ onChain σ A)) ≤ 2 * N := by
    have hswap : ∑ A ∈ 𝒜, #(Finset.univ.filter (fun σ : Ω ↦ onChain σ A)) =
        ∑ σ ∈ (Finset.univ : Finset Ω), #(𝒜.filter (onChain σ)) := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap]
    have hsub : ∑ σ ∈ (Finset.univ : Finset Ω), #(𝒜.filter (onChain σ)) =
        ∑ σ ∈ 𝒜.biUnion (maxEvent 𝒜), #(𝒜.filter (onChain σ)) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro σ _ hnot
      rw [Finset.card_eq_zero]
      by_contra hne
      obtain ⟨M, hMfil, hMmax⟩ :=
        Finset.exists_max_image (𝒜.filter (onChain σ)) Finset.card
          (Finset.nonempty_iff_ne_empty.mpr hne)
      obtain ⟨hM𝒜, hMon⟩ := Finset.mem_filter.mp hMfil
      apply hnot
      rw [Finset.mem_biUnion]
      refine ⟨M, hM𝒜, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hMon, ?_⟩⟩
      intro B hB hlt hBon
      exact not_le_of_gt hlt (hMmax B (Finset.mem_filter.mpr ⟨hB, hBon⟩))
    rw [hsub, Finset.sum_biUnion hdisj]
    calc
      ∑ M ∈ 𝒜, ∑ σ ∈ maxEvent 𝒜 M, #(𝒜.filter (onChain σ)) ≤
          ∑ M ∈ 𝒜, 2 * #(maxEvent 𝒜 M) :=
        Finset.sum_le_sum (fun M hM ↦ sum_maxEvent_card_filter_le_two hTemp hEmpty hM)
      _ = 2 * ∑ M ∈ 𝒜, #(maxEvent 𝒜 M) := (Finset.mul_sum _ _ _).symm
      _ = 2 * #(𝒜.biUnion (maxEvent 𝒜)) := by rw [Finset.card_biUnion hdisj]
      _ ≤ 2 * N := Nat.mul_le_mul_left 2 (Finset.card_le_card (Finset.subset_univ _))
  have htermQ : ∀ A ∈ 𝒜,
      (1 : ℚ) / ((Fintype.card α).choose #A : ℚ) =
        (#(Finset.univ.filter (fun σ : Ω ↦ onChain σ A)) : ℚ) / (N : ℚ) := by
    intro A _
    have hchoosePos : (0 : ℚ) < ((Fintype.card α).choose #A : ℚ) :=
      Nat.cast_pos.mpr (Nat.choose_pos A.card_le_univ)
    rw [div_eq_div_iff (ne_of_gt hchoosePos) (ne_of_gt hNposQ), one_mul]
    have hid := choose_mul_card_filter_onChain A
    exact_mod_cast hid.symm.trans (mul_comm _ _)
  rw [Finset.sum_congr rfl htermQ]
  have hdivSum : ∑ A ∈ 𝒜, (#(Finset.univ.filter (fun σ : Ω ↦ onChain σ A)) : ℚ) / (N : ℚ) =
      (∑ A ∈ 𝒜, (#(Finset.univ.filter (fun σ : Ω ↦ onChain σ A)) : ℚ)) / (N : ℚ) := by
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
  rw [hdivSum, div_le_iff₀ hNposQ]
  exact_mod_cast hsumNat

end ChainBound

/-! ### Section 2: Complementary pairs and odd-order maximum theorem -/

section ComplementaryPairs

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Two finite sets `A, B : Finset α` form a complementary pair if they are disjoint and their union
is the entire ground set `Finset.univ`. -/
def IsComplementaryPair (A B : Finset α) : Prop :=
  Disjoint A B ∧ A ∪ B = Finset.univ

/-- Unfolding characterization of `IsComplementaryPair`. -/
theorem isComplementaryPair_def (A B : Finset α) :
    IsComplementaryPair A B ↔ Disjoint A B ∧ A ∪ B = Finset.univ := by
  rfl

/-- Two sets form a complementary pair if and only if the second is the complement of the first. -/
theorem isComplementaryPair_iff_eq_compl {A B : Finset α} :
    IsComplementaryPair A B ↔ B = Aᶜ := by
  rw [isComplementaryPair_def]
  constructor
  · rintro ⟨hdisj, hunion⟩
    ext x
    rw [Finset.mem_compl]
    constructor
    · intro hxB hxA
      exact Finset.disjoint_left.mp hdisj hxA hxB
    · intro hxA
      have hx : x ∈ A ∪ B := hunion ▸ Finset.mem_univ x
      exact (Finset.mem_union.mp hx).resolve_left hxA
  · rintro rfl
    exact ⟨disjoint_compl_right, Finset.union_compl A⟩

/-- An intersecting set family contains no complementary pair of members. -/
theorem not_isComplementaryPair_of_intersecting {𝒜 : Finset (Finset α)}
    (hInt : (𝒜 : Set (Finset α)).Intersecting) {A B : Finset α} (hA : A ∈ 𝒜) (hB : B ∈ 𝒜) :
    ¬IsComplementaryPair A B :=
  fun h ↦ hInt hA hB h.1

/-- An intersecting family contains at most half of the sets in any pair of complementary layers
`powersetCard i ∪ powersetCard (Fintype.card α - i)`. -/
theorem two_mul_card_inter_pairLayers_le {𝒜 : Finset (Finset α)}
    (hInt : (𝒜 : Set (Finset α)).Intersecting) (i : ℕ) :
    2 * #(𝒜 ∩ (Finset.univ.powersetCard i ∪
        Finset.univ.powersetCard (Fintype.card α - i))) ≤
      #((Finset.univ : Finset α).powersetCard i ∪
        (Finset.univ : Finset α).powersetCard (Fintype.card α - i)) := by
  let L : Finset (Finset α) :=
    Finset.univ.powersetCard i ∪ Finset.univ.powersetCard (Fintype.card α - i)
  let S : Finset (Finset α) := 𝒜 ∩ L
  change 2 * #S ≤ #L
  by_cases hi : i ≤ Fintype.card α
  · have hSInt : (S : Set (Finset α)).Intersecting :=
      hInt.mono (Finset.coe_subset.mpr Finset.inter_subset_left)
    have hdisj := hSInt.disjoint_map_compl
    have hsub : S.disjUnion (S.map ⟨compl, compl_injective⟩) hdisj ⊆ L := by
      rw [Finset.disjUnion_eq_union]
      refine Finset.union_subset Finset.inter_subset_right ?_
      intro B hB
      obtain ⟨A, hA, rfl⟩ := Finset.mem_map.mp hB
      have hAL : A ∈ L := (Finset.mem_inter.mp hA).2
      simp only [L, Function.Embedding.coeFn_mk, Finset.mem_union, Finset.mem_powersetCard,
        Finset.subset_univ, true_and] at hAL ⊢
      rcases hAL with hAi | hAni
      · right
        rw [Finset.card_compl, hAi]
      · left
        rw [Finset.card_compl, hAni, Nat.sub_sub_self hi]
    have hle := Finset.card_le_card hsub
    rw [Finset.card_disjUnion, Finset.card_map, ← two_mul] at hle
    exact hle
  · have hni : Fintype.card α - i = 0 := by omega
    have hSempty : S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro A hA
      obtain ⟨hA𝒜, hAL⟩ := Finset.mem_inter.mp hA
      simp only [L, hni, Finset.mem_union, Finset.mem_powersetCard, Finset.subset_univ,
        true_and] at hAL
      rcases hAL with hAi | hA0
      · have := A.card_le_univ
        omega
      · rw [Finset.card_eq_zero] at hA0
        subst hA0
        exact hInt.bot_notMem hA𝒜
    rw [hSempty, Finset.card_empty, mul_zero]
    exact Nat.zero_le _

/-- On an even ground set of size `2 * k`, an intersecting family contains at most half of the
middle layer `powersetCard k`. -/
theorem two_mul_card_inter_middleLayer_le {k : ℕ} (hcard : Fintype.card α = 2 * k)
    {𝒜 : Finset (Finset α)} (hInt : (𝒜 : Set (Finset α)).Intersecting) :
    2 * #(𝒜 ∩ Finset.univ.powersetCard k) ≤ (2 * k).choose k := by
  have h := two_mul_card_inter_pairLayers_le hInt k
  have hsub : Fintype.card α - k = k := by omega
  rw [hsub, Finset.union_idempotent, Finset.card_powersetCard, Finset.card_univ, hcard] at h
  exact h

/-- On an odd ground set of size `2 * k - 1` (`1 ≤ k`), the union of the `k`-layer and
`(k + 1)`-layer is intersecting, temperate, and has cardinality
`(2 * k - 1).choose k + (2 * k - 1).choose (k + 1)`. -/
theorem oddTwoLayer_props {k : ℕ} (hk : 1 ≤ k) (hcard : Fintype.card α = 2 * k - 1) :
    ((Finset.univ.powersetCard k ∪ Finset.univ.powersetCard (k + 1) :
        Finset (Finset α)) : Set (Finset α)).Intersecting ∧
      IsTemperate (Finset.univ.powersetCard k ∪ Finset.univ.powersetCard (k + 1) :
        Finset (Finset α)) ∧
      #(Finset.univ.powersetCard k ∪ Finset.univ.powersetCard (k + 1) :
        Finset (Finset α)) =
        (2 * k - 1).choose k + (2 * k - 1).choose (k + 1) := by
  let ℬ : Finset (Finset α) := Finset.univ.powersetCard k ∪ Finset.univ.powersetCard (k + 1)
  have hmem : ∀ {A : Finset α}, A ∈ ℬ ↔ #A = k ∨ #A = k + 1 := by
    intro A
    simp [ℬ]
  refine ⟨?_, ?_, ?_⟩
  · intro A hA B hB hdisj
    have hA' := hmem.mp hA
    have hB' := hmem.mp hB
    have hunion : #(A ∪ B) = #A + #B := Finset.card_union_of_disjoint hdisj
    have hle : #(A ∪ B) ≤ Fintype.card α := (A ∪ B).card_le_univ
    omega
  · intro A hA
    rcases hmem.mp hA with hAk | hAk1
    · have hempty : ℬ.filter (· ⊂ A) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro B hB hBA
        have hB' := hmem.mp hB
        have hlt : #B < #A := Finset.card_lt_card hBA
        omega
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le _
    · have hsub : ℬ.filter (· ⊂ A) ⊆ A.powersetCard k := by
        intro B hB
        obtain ⟨hBℬ, hBA⟩ := Finset.mem_filter.mp hB
        have hB' := hmem.mp hBℬ
        have hlt : #B < #A := Finset.card_lt_card hBA
        exact Finset.mem_powersetCard.mpr ⟨hBA.subset, by omega⟩
      calc
        #(ℬ.filter (· ⊂ A)) ≤ #(A.powersetCard k) := Finset.card_le_card hsub
        _ = (#A).choose k := Finset.card_powersetCard k A
        _ = #A := by rw [hAk1, Nat.choose_succ_self_right]
  · have hdisj : Disjoint (Finset.univ.powersetCard k : Finset (Finset α))
        (Finset.univ.powersetCard (k + 1)) := by
      rw [Finset.disjoint_left]
      intro A hA1 hA2
      have h1 := (Finset.mem_powersetCard.mp hA1).2
      have h2 := (Finset.mem_powersetCard.mp hA2).2
      omega
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_powersetCard, Finset.card_powersetCard,
      Finset.card_univ, hcard]

private lemma choose_mono_of_two_mul_le {n i j : ℕ} (hij : i ≤ j) (hjn : 2 * j ≤ n) :
    n.choose i ≤ n.choose j := by
  induction hij with
  | refl => exact le_rfl
  | @step m _ ih =>
    refine (ih (by omega)).trans ?_
    have hstep := Nat.choose_succ_right_eq n m
    have hm : m + 1 ≤ n - m := by omega
    have hmul : n.choose m * (m + 1) ≤ n.choose (m + 1) * (m + 1) := by
      rw [hstep]
      exact Nat.mul_le_mul_left _ hm
    exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos m)

private lemma sum_le_of_div_add_div_le_two {C1 C2 S y : ℚ}
    (hC1 : 0 < C1) (hC2 : 0 < C2) (hC21 : C2 ≤ C1) (hy : y ≤ C1)
    (hlub : S / C2 + y / C1 ≤ 2) : S + y ≤ C1 + C2 := by
  have hpos : 0 < C1 * C2 := mul_pos hC1 hC2
  have h1 : (S / C2 + y / C1) * (C1 * C2) ≤ 2 * (C1 * C2) :=
    mul_le_mul_of_nonneg_right hlub hpos.le
  have hC1ne : C1 ≠ 0 := ne_of_gt hC1
  have hC2ne : C2 ≠ 0 := ne_of_gt hC2
  have heq : (S / C2 + y / C1) * (C1 * C2) = C1 * S + C2 * y := by
    calc
      (S / C2 + y / C1) * (C1 * C2) = (S / C2 * C2) * C1 + (y / C1 * C1) * C2 := by ring
      _ = C1 * S + C2 * y := by
        rw [div_mul_cancel₀ _ hC2ne, div_mul_cancel₀ _ hC1ne]
        ring
  have hdiff : (C1 - C2) * y ≤ (C1 - C2) * C1 :=
    mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hC21)
  exact le_of_mul_le_mul_left (by nlinarith : C1 * (S + y) ≤ C1 * (C1 + C2)) hC1

/-- On an odd ground set of size `2 * k - 1` (`1 ≤ k`), every intersecting temperate family has
cardinality at most `(2 * k - 1).choose k + (2 * k - 1).choose (k + 1)`. -/
theorem card_le_choose_add_choose_of_odd {k : ℕ} (hk : 1 ≤ k)
    (hcard : Fintype.card α = 2 * k - 1) {𝒜 : Finset (Finset α)}
    (hInt : (𝒜 : Set (Finset α)).Intersecting) (hTemp : IsTemperate 𝒜) :
    #𝒜 ≤ (2 * k - 1).choose k + (2 * k - 1).choose (k + 1) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · have hcard1 : Fintype.card α = 1 := by omega
    have hhalf : 2 * #𝒜 ≤ Fintype.card (Finset α) := hInt.card_le
    rw [Fintype.card_finset, hcard1] at hhalf
    norm_num
    omega
  · let n := 2 * k - 1
    have hcardn : Fintype.card α = n := hcard
    let pairLayer (i : ℕ) : Finset (Finset α) :=
      Finset.univ.powersetCard i ∪ Finset.univ.powersetCard (n - i)
    let x (i : ℕ) : ℕ := #(𝒜 ∩ pairLayer i)
    have hdisj : (Finset.range k : Set ℕ).PairwiseDisjoint (fun i ↦ 𝒜 ∩ pairLayer i) := by
      intro i hi j hj hij
      rw [Finset.mem_coe, Finset.mem_range] at hi hj
      refine Finset.disjoint_left.mpr fun A hAi hAj ↦ ?_
      have hiA := (Finset.mem_inter.mp hAi).2
      have hjA := (Finset.mem_inter.mp hAj).2
      simp only [pairLayer, Finset.mem_union, Finset.mem_powersetCard, Finset.subset_univ,
        true_and] at hiA hjA
      omega
    have hbiUnion : (Finset.range k).biUnion (fun i ↦ 𝒜 ∩ pairLayer i) = 𝒜 := by
      ext A
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_inter]
      refine ⟨fun ⟨_, _, hA, _⟩ ↦ hA, fun hA ↦ ?_⟩
      have hAle : #A ≤ n := by have := A.card_le_univ; omega
      by_cases hlt : #A < k
      · exact ⟨#A, hlt, hA, by simp [pairLayer]⟩
      · have hsub : n - (n - #A) = #A := by omega
        exact ⟨n - #A, by omega, hA, by simp [pairLayer, hsub]⟩
    have hcardSum : #𝒜 = ∑ i ∈ Finset.range k, x i := by
      rw [← hbiUnion, Finset.card_biUnion hdisj]
    have hlubell : ∑ i ∈ Finset.range k, (x i : ℚ) / (n.choose i : ℚ) ≤ 2 := by
      have hbase := sum_one_div_choose_le_two hTemp hInt.bot_notMem
      rw [hcardn, ← hbiUnion, Finset.sum_biUnion hdisj] at hbase
      refine le_trans (le_of_eq ?_) hbase
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      have hterm : ∀ A ∈ 𝒜 ∩ pairLayer i,
          (1 : ℚ) / (n.choose #A : ℚ) = (1 : ℚ) / (n.choose i : ℚ) := by
        intro A hA
        have hAmem := (Finset.mem_inter.mp hA).2
        simp only [pairLayer, Finset.mem_union, Finset.mem_powersetCard, Finset.subset_univ,
          true_and] at hAmem
        rcases hAmem with h1 | h2
        · rw [h1]
        · rw [h2, Nat.choose_symm (by omega : i ≤ n)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      change (x i : ℚ) / (n.choose i : ℚ) = (x i : ℚ) * (1 / (n.choose i : ℚ))
      ring
    have hx_last : x (k - 1) ≤ n.choose (k - 1) := by
      have h2 := two_mul_card_inter_pairLayers_le hInt (k - 1)
      rw [hcardn] at h2
      change 2 * x (k - 1) ≤ #((Finset.univ : Finset α).powersetCard (k - 1) ∪
        (Finset.univ : Finset α).powersetCard (n - (k - 1))) at h2
      have hnk : n - (k - 1) = k := by omega
      have hdisjP : Disjoint ((Finset.univ : Finset α).powersetCard (k - 1))
          ((Finset.univ : Finset α).powersetCard (n - (k - 1))) := by
        rw [hnk, Finset.disjoint_left]
        intro A h1 h2A
        have := (Finset.mem_powersetCard.mp h1).2
        have := (Finset.mem_powersetCard.mp h2A).2
        omega
      rw [Finset.card_union_of_disjoint hdisjP, Finset.card_powersetCard, Finset.card_powersetCard,
        Finset.card_univ, hcardn, hnk] at h2
      have hsymm : n.choose k = n.choose (k - 1) := by
        have hsub : n - k = k - 1 := by omega
        rw [← hsub, Nat.choose_symm (by omega : k ≤ n)]
      omega
    have hk_split : k = (k - 1) + 1 := by omega
    let C1 : ℚ := (n.choose (k - 1) : ℚ)
    let C2 : ℚ := (n.choose (k - 2) : ℚ)
    have hC1pos : 0 < C1 := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hC2pos : 0 < C2 := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hC2_le_C1 : C2 ≤ C1 :=
      Nat.cast_le.mpr (choose_mono_of_two_mul_le (by omega : k - 2 ≤ k - 1)
        (by omega : 2 * (k - 1) ≤ n))
    let S : ℚ := ∑ i ∈ Finset.range (k - 1), (x i : ℚ)
    have hSdiv : S / C2 ≤ ∑ i ∈ Finset.range (k - 1), (x i : ℚ) / (n.choose i : ℚ) := by
      have hdivSum : S / C2 = ∑ i ∈ Finset.range (k - 1), (x i : ℚ) / C2 := by
        dsimp [S]
        simp_rw [div_eq_mul_inv, Finset.sum_mul]
      rw [hdivSum]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      have hciPos : (0 : ℚ) < (n.choose i : ℚ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      have hciLe : (n.choose i : ℚ) ≤ C2 :=
        Nat.cast_le.mpr (choose_mono_of_two_mul_le (by omega : i ≤ k - 2)
          (by omega : 2 * (k - 2) ≤ n))
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hciPos hciLe
    have hlubell' : S / C2 + (x (k - 1) : ℚ) / C1 ≤ 2 := by
      have hsplit : ∑ i ∈ Finset.range k, (x i : ℚ) / (n.choose i : ℚ) =
          (∑ i ∈ Finset.range (k - 1), (x i : ℚ) / (n.choose i : ℚ)) +
            (x (k - 1) : ℚ) / C1 := by
        conv_lhs => rw [hk_split]
        rw [Finset.sum_range_succ]
      linarith
    have htotQ : S + (x (k - 1) : ℚ) ≤ C1 + C2 :=
      sum_le_of_div_add_div_le_two hC1pos hC2pos hC2_le_C1 (Nat.cast_le.mpr hx_last) hlubell'
    have hcardQ : (#𝒜 : ℚ) = S + (x (k - 1) : ℚ) := by
      rw [hcardSum]
      conv_lhs => rw [hk_split]
      rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_sum]
    have hsymm1 : n.choose (k - 1) = n.choose k := by
      have hsub : n - k = k - 1 := by omega
      rw [← hsub, Nat.choose_symm (by omega : k ≤ n)]
    have hsymm2 : n.choose (k - 2) = n.choose (k + 1) := by
      have hsub : n - (k + 1) = k - 2 := by omega
      rw [← hsub, Nat.choose_symm (by omega : k + 1 ≤ n)]
    have hgoalQ : (#𝒜 : ℚ) ≤ ((n.choose k + n.choose (k + 1) : ℕ) : ℚ) := by
      rw [hcardQ, Nat.cast_add]
      change S + (x (k - 1) : ℚ) ≤ (n.choose (k - 1) : ℚ) + (n.choose (k - 2) : ℚ) at htotQ
      rw [hsymm1, hsymm2] at htotQ
      exact htotQ
    exact_mod_cast hgoalQ

end ComplementaryPairs

/-! ### Section 3: Three-layer ambient family and lightning construction -/

section Lightnings

/-- The three-layer ambient family `powersetCard k ∪ powersetCard (k + 1) ∪ powersetCard (k + 2)`
of subsets of `α`. -/
def threeLayer (α : Type*) [Fintype α] [DecidableEq α] (k : ℕ) : Finset (Finset α) :=
  Finset.univ.powersetCard k ∪ Finset.univ.powersetCard (k + 1) ∪
    Finset.univ.powersetCard (k + 2)

/-- Unfolding characterization of `threeLayer`. -/
theorem threeLayer_def (α : Type*) [Fintype α] [DecidableEq α] (k : ℕ) :
    threeLayer α k =
      Finset.univ.powersetCard k ∪ Finset.univ.powersetCard (k + 1) ∪
        Finset.univ.powersetCard (k + 2) := by
  rfl

@[simp]
theorem mem_threeLayer {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ} {A : Finset α} :
    A ∈ threeLayer α k ↔ #A = k ∨ #A = k + 1 ∨ #A = k + 2 := by
  simp [threeLayer]

/-- The lightning family centered at `a : α` at parameter `k`, consisting of all `k`-sets containing
`a`, all `(k + 1)`-sets, and all `(k + 2)`-sets avoiding `a`. -/
def lightning {α : Type*} [Fintype α] [DecidableEq α] (k : ℕ) (a : α) : Finset (Finset α) :=
  (Finset.univ.powersetCard k).filter (a ∈ ·) ∪
    Finset.univ.powersetCard (k + 1) ∪
    (Finset.univ.powersetCard (k + 2)).filter (a ∉ ·)

/-- Unfolding characterization of `lightning`. -/
theorem lightning_def {α : Type*} [Fintype α] [DecidableEq α] (k : ℕ) (a : α) :
    lightning k a =
      (Finset.univ.powersetCard k).filter (a ∈ ·) ∪
        Finset.univ.powersetCard (k + 1) ∪
        (Finset.univ.powersetCard (k + 2)).filter (a ∉ ·) := by
  rfl

@[simp]
theorem mem_lightning {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ} {a : α} {A : Finset α} :
    A ∈ lightning k a ↔
      (#A = k ∧ a ∈ A) ∨ #A = k + 1 ∨ (#A = k + 2 ∧ a ∉ A) := by
  simp [lightning]

/-- Maximum cardinality `(2 * k).choose k / 2 + (2 * k).choose (k + 1) + (2 * k - 1).choose (k + 2)`
of an intersecting temperate family in `threeLayer α k` on a ground set of size `2 * k`. -/
def maxThreeLayerCard (k : ℕ) : ℕ :=
  (2 * k).choose k / 2 + (2 * k).choose (k + 1) + (2 * k - 1).choose (k + 2)

/-- Unfolding characterization of `maxThreeLayerCard`. -/
theorem maxThreeLayerCard_def (k : ℕ) :
    maxThreeLayerCard k =
      (2 * k).choose k / 2 + (2 * k).choose (k + 1) + (2 * k - 1).choose (k + 2) := by
  rfl

private lemma central_choose_eq_two_mul {k : ℕ} (hk : 1 ≤ k) :
    (2 * k).choose k = 2 * (2 * k - 1).choose (k - 1) := by
  rcases k with _ | m
  · omega
  · have hsymm : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
      rw [← Nat.choose_symm (by omega : m ≤ 2 * m + 1)]
      congr 1
      omega
    have hstep : (2 * (m + 1)).choose (m + 1) =
        (2 * m + 1).choose m + (2 * m + 1).choose (m + 1) := by
      change (2 * m + 1 + 1).choose (m + 1) = _
      exact Nat.choose_succ_succ (2 * m + 1) m
    have hsub1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    have hsub2 : m + 1 - 1 = m := by omega
    rw [hstep, hsub1, hsub2, hsymm]
    omega

/-- Binomial expression for `maxThreeLayerCard k` without division when `1 ≤ k`. -/
theorem maxThreeLayerCard_eq_choose {k : ℕ} (hk : 1 ≤ k) :
    maxThreeLayerCard k =
      (2 * k - 1).choose (k - 1) + (2 * k).choose (k + 1) + (2 * k - 1).choose (k + 2) := by
  rw [maxThreeLayerCard, central_choose_eq_two_mul hk, Nat.mul_div_right _ (by decide)]

/-- Rational cast formula for `maxThreeLayerCard k` when `1 ≤ k`. -/
theorem cast_maxThreeLayerCard {k : ℕ} (hk : 1 ≤ k) :
    (maxThreeLayerCard k : ℚ) =
      (1 / 2 : ℚ) * ((2 * k).choose k : ℚ) + ((2 * k).choose (k + 1) : ℚ) +
        ((2 * k - 1).choose (k + 2) : ℚ) := by
  rw [maxThreeLayerCard_eq_choose hk, Nat.cast_add, Nat.cast_add, central_choose_eq_two_mul hk,
    Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- Every lightning family `lightning k a` is contained in `threeLayer α k`. -/
theorem lightning_subset_threeLayer {α : Type*} [Fintype α] [DecidableEq α] (k : ℕ) (a : α) :
    lightning k a ⊆ threeLayer α k := by
  intro A hA
  rw [mem_lightning] at hA
  rw [mem_threeLayer]
  rcases hA with ⟨h, _⟩ | h | ⟨h, _⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-- On an even ground set of size `2 * k`, every lightning family `lightning k a` is
intersecting. -/
theorem intersecting_lightning {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    (hcard : Fintype.card α = 2 * k) (a : α) :
    (lightning k a : Set (Finset α)).Intersecting := by
  intro A hA B hB hdisj
  rw [Finset.mem_coe, mem_lightning] at hA hB
  have hunion : #(A ∪ B) = #A + #B := Finset.card_union_of_disjoint hdisj
  have hle : #(A ∪ B) ≤ Fintype.card α := (A ∪ B).card_le_univ
  rcases hA with ⟨hAk, haA⟩ | hAk1 | ⟨hAk2, _⟩ <;>
    rcases hB with ⟨hBk, haB⟩ | hBk1 | ⟨hBk2, _⟩
  · exact Finset.disjoint_left.mp hdisj haA haB
  all_goals omega

/-- Every lightning family `lightning k a` is temperate. -/
theorem isTemperate_lightning {α : Type*} [Fintype α] [DecidableEq α] (k : ℕ) (a : α) :
    IsTemperate (lightning k a) := by
  intro A hA
  rw [mem_lightning] at hA
  rcases hA with ⟨hAk, _⟩ | hAk1 | ⟨hAk2, haA⟩
  · have hempty : (lightning k a).filter (· ⊂ A) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro B hB hBA
      rw [mem_lightning] at hB
      have hlt : #B < #A := Finset.card_lt_card hBA
      rcases hB with ⟨hBk, _⟩ | hBk1 | ⟨hBk2, _⟩ <;> omega
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le _
  · have hsub : (lightning k a).filter (· ⊂ A) ⊆ A.powersetCard k := by
      intro B hB
      obtain ⟨hBl, hBA⟩ := Finset.mem_filter.mp hB
      rw [mem_lightning] at hBl
      have hlt : #B < #A := Finset.card_lt_card hBA
      refine Finset.mem_powersetCard.mpr ⟨hBA.subset, ?_⟩
      rcases hBl with ⟨hBk, _⟩ | hBk1 | ⟨hBk2, _⟩ <;> omega
    calc
      #((lightning k a).filter (· ⊂ A)) ≤ #(A.powersetCard k) := Finset.card_le_card hsub
      _ = (#A).choose k := Finset.card_powersetCard k A
      _ = #A := by rw [hAk1, Nat.choose_succ_self_right]
  · have hsub : (lightning k a).filter (· ⊂ A) ⊆ A.powersetCard (k + 1) := by
      intro B hB
      obtain ⟨hBl, hBA⟩ := Finset.mem_filter.mp hB
      rw [mem_lightning] at hBl
      have hlt : #B < #A := Finset.card_lt_card hBA
      refine Finset.mem_powersetCard.mpr ⟨hBA.subset, ?_⟩
      rcases hBl with ⟨_, haB⟩ | hBk1 | ⟨hBk2, _⟩
      · exact False.elim (haA (hBA.subset haB))
      · exact hBk1
      · omega
    calc
      #((lightning k a).filter (· ⊂ A)) ≤ #(A.powersetCard (k + 1)) := Finset.card_le_card hsub
      _ = (#A).choose (k + 1) := Finset.card_powersetCard (k + 1) A
      _ = #A := by rw [hAk2, Nat.choose_succ_self_right]

/-- On an even ground set of size `2 * k`, every lightning family `lightning k a` has cardinality
`maxThreeLayerCard k`. -/
theorem card_lightning {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    (hcard : Fintype.card α = 2 * k) (a : α) :
    #(lightning k a) = maxThreeLayerCard k := by
  have hpos : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨a⟩
  have hk : 1 ≤ k := by omega
  let L₀ := (Finset.univ.powersetCard k).filter (a ∈ ·)
  let L₁ := (Finset.univ.powersetCard (k + 1) : Finset (Finset α))
  let L₂ := (Finset.univ.powersetCard (k + 2)).filter (a ∉ ·)
  have hdisj01 : Disjoint L₀ L₁ := by
    rw [Finset.disjoint_left]
    intro A h0 h1
    have hc0 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h0).1).2
    have hc1 := (Finset.mem_powersetCard.mp h1).2
    omega
  have hdisj012 : Disjoint (L₀ ∪ L₁) L₂ := by
    rw [Finset.disjoint_left]
    intro A h01 h2
    have hc2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h2).1).2
    rcases Finset.mem_union.mp h01 with h0 | h1
    · have hc0 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h0).1).2
      omega
    · have hc1 := (Finset.mem_powersetCard.mp h1).2
      omega
  have hcardU : #(Finset.univ.erase a) = 2 * k - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, hcard]
  have hcard0 : #L₀ = (2 * k - 1).choose (k - 1) := by
    have hbij : #L₀ = #((Finset.univ.erase a).powersetCard (k - 1)) := by
      refine Finset.card_bij (fun B _ ↦ B.erase a) ?_ ?_ ?_
      · intro B hB
        obtain ⟨hBk, haB⟩ := Finset.mem_filter.mp hB
        have hBcard := (Finset.mem_powersetCard.mp hBk).2
        rw [Finset.mem_powersetCard]
        refine ⟨?_, by rw [Finset.card_erase_of_mem haB, hBcard]⟩
        intro x hx
        exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ x⟩
      · intro B₁ h₁ B₂ h₂ heq
        have ha₁ := (Finset.mem_filter.mp h₁).2
        have ha₂ := (Finset.mem_filter.mp h₂).2
        rw [← Finset.insert_erase ha₁, ← Finset.insert_erase ha₂, heq]
      · intro C hC
        obtain ⟨hCsub, hCcard⟩ := Finset.mem_powersetCard.mp hC
        have haC : a ∉ C := fun h ↦ (Finset.mem_erase.mp (hCsub h)).1 rfl
        refine ⟨insert a C, ?_, Finset.erase_insert haC⟩
        rw [Finset.mem_filter, Finset.mem_powersetCard]
        refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self a C⟩
        rw [Finset.card_insert_of_notMem haC, hCcard]
        omega
    rw [hbij, Finset.card_powersetCard, hcardU]
  have hcard1 : #L₁ = (2 * k).choose (k + 1) := by
    rw [Finset.card_powersetCard, Finset.card_univ, hcard]
  have hcard2 : #L₂ = (2 * k - 1).choose (k + 2) := by
    have heq : L₂ = (Finset.univ.erase a).powersetCard (k + 2) := by
      ext B
      simp only [L₂, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      constructor
      · rintro ⟨hBk, haB⟩
        refine ⟨fun x hx ↦ Finset.mem_erase.mpr ⟨?_, Finset.mem_univ x⟩, hBk⟩
        rintro rfl
        exact haB hx
      · rintro ⟨hBsub, hBk⟩
        exact ⟨hBk, fun haB ↦ (Finset.mem_erase.mp (hBsub haB)).1 rfl⟩
    rw [heq, Finset.card_powersetCard, hcardU]
  change #(L₀ ∪ L₁ ∪ L₂) = maxThreeLayerCard k
  rw [Finset.card_union_of_disjoint hdisj012, Finset.card_union_of_disjoint hdisj01,
    hcard0, hcard1, hcard2, maxThreeLayerCard_eq_choose hk]

end Lightnings

end Papers.arxiv_2609_24747
