module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paulo Henrique Cunha Gomes, "A 920-block
   explicit construction guaranteeing a triple intersection with every 6-subset of [60]",
   arXiv:2601.06179 (v1), https://arxiv.org/abs/2601.06179. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Rat.Floor
public import Mathlib.Order.Lattice.Nat
public import Papers.arxiv_2601_06179.Construction

/-!
# Bounds, Minimality, `(5, 5)` Partition Viewpoint, and `(3, 3, 4)` Obstruction on `[60]`

This module formalizes Sections 4–6 of Paulo Henrique Cunha Gomes, *"A 920-block explicit
construction guaranteeing a triple intersection with every 6-subset of [60]"*
(`arXiv:2601.06179v1`), under standard Lean axioms:

1. **Single-block covering count, lower bound, and minimality bounds**: every `6`-subset
   `B ⊆ groundSet` covers `singleBlockCoverCount = 517,870` `6`-subsets of `groundSet` in
   radius `3`. Dividing `Nat.choose 60 6 = 50,063,860` by `517,870` yields the ceiling lower bound
   `97 ≤ #ℱ` for every triple-intersecting family `ℱ`, and hence `97 ≤ minTripleCoverSize ≤ 910`
   (sharpening the `97 ≤ M ≤ 920` bound).
2. **`(5, 5)` partition viewpoint**: splitting `baseBlocks` into `baseBlocksFirstHalf` (`1..5`) and
   `baseBlocksSecondHalf` (`6..10`) recovers `halfA` and `halfC`, splits every `6`-subset by
   pigeonhole (`3 ≤ max #(S ∩ halfA) #(S ∩ halfC)`), and decomposes each base block `G_m` into
   three disjoint pairs `baseBlockPairs m` whose union over each half recovers `pairsAFamily` and
   `pairsCFamily`. More generally, ANY `(5, 5)` partition `(𝒢₁, 𝒢₂)` of `baseBlocks` equipped with
   internal pair partitions produces a `910`-block triple-intersecting family.
3. **`(3, 3, 4)` partition obstruction**: for EVERY `(3, 3, 4)` partition `(𝒢₁, 𝒢₂, 𝒢₃)` of
   `baseBlocks`, there exists a balanced `6`-subset `S ⊆ groundSet` with `#(S ∩ 𝒢_r.biUnion id) = 2`
   for `r = 1, 2, 3`, so no single group contains a triple of `S` and any family whose blocks lie
   wholly within single groups (in particular any union of `Finset.pairTriples` formed inside the
   three groups) misses `S` (`#(S ∩ B) ≤ 2` for all blocks). A concrete canonical witness on
   `S = {1, 2, 19, 20, 37, 38}` confirms non-vacuity.

## Main declarations

- `singleBlockCoverCount`, `singleBlockCoverCount_def`, `singleBlockCoverCount_eq`,
  `card_powersetCard_filter_triple_inter_eq`, `card_sixSubsets_groundSet`, `choose_60_6_eq`,
  `ceil_div_sixSubsets_singleBlockCoverCount`, `rat_div_sixSubsets_singleBlockCoverCount_gt_96`,
  `rat_div_sixSubsets_singleBlockCoverCount_le_97`,
  `nat_ceil_rat_div_sixSubsets_singleBlockCoverCount`, `card_ge_97_of_isTripleIntersectingFamily`
- `minTripleCoverSize`, `minTripleCoverSize_def`,
  `exists_isTripleIntersectingFamily_card_eq_minTripleCoverSize`,
  `minTripleCoverSize_le_card_of_isTripleIntersectingFamily`, `ninetySeven_le_minTripleCoverSize`,
  `minTripleCoverSize_le_910`, `minTripleCoverSize_le_920`,
  `minTripleCoverSize_mem_Icc_97_910`, `minTripleCoverSize_mem_Icc_97_920`
- `baseBlocksFirstHalf`, `baseBlocksFirstHalf_def`, `baseBlocksSecondHalf`,
  `baseBlocksSecondHalf_def`, `card_baseBlocksFirstHalf`, `card_baseBlocksSecondHalf`,
  `disjoint_baseBlocksFirstHalf_baseBlocksSecondHalf`,
  `baseBlocksFirstHalf_union_baseBlocksSecondHalf`, `biUnion_baseBlocksFirstHalf`,
  `biUnion_baseBlocksSecondHalf`, `card_inter_halfA_add_card_inter_halfC`,
  `baseBlockPairs`, `baseBlockPairs_def`, `card_baseBlockPairs`,
  `pairwiseDisjoint_baseBlockPairs`, `biUnion_baseBlockPairs`,
  `biUnion_Icc_baseBlockPairs_firstHalf`, `biUnion_Icc_baseBlockPairs_secondHalf`,
  `isTripleIntersectingFamily_pairTriples_of_five_five_partition`,
  `isTripleIntersectingFamily_of_five_five_partition`, `constructedBlocks_eq_five_five_partition`
- `exists_balanced_sixSubset_of_three_three_four_partition`,
  `obstruction_of_three_three_four_partition`,
  `not_isTripleIntersectingFamily_pairTriples_of_three_three_four_partition`,
  `canonical_three_three_four_obstruction`, `canonical_three_three_four_pairTriples_obstruction`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2601.06179v1`):
- **Section 4 (Bounds and minimality)**: `singleBlockCoverCount`, `singleBlockCoverCount_eq`,
  `card_powersetCard_filter_triple_inter_eq`, `card_sixSubsets_groundSet`, `choose_60_6_eq`,
  `ceil_div_sixSubsets_singleBlockCoverCount`, `nat_ceil_rat_div_sixSubsets_singleBlockCoverCount`,
  `card_ge_97_of_isTripleIntersectingFamily`, `minTripleCoverSize`,
  `ninetySeven_le_minTripleCoverSize`, `minTripleCoverSize_le_910`, `minTripleCoverSize_le_920`,
  `minTripleCoverSize_mem_Icc_97_910`, `minTripleCoverSize_mem_Icc_97_920`.
- **Section 5 (A (5,5) partition viewpoint)**: `baseBlocksFirstHalf`, `baseBlocksSecondHalf`,
  `biUnion_baseBlocksFirstHalf`, `biUnion_baseBlocksSecondHalf`,
  `card_inter_halfA_add_card_inter_halfC`, `baseBlockPairs`, `card_baseBlockPairs`,
  `pairwiseDisjoint_baseBlockPairs`, `biUnion_baseBlockPairs`,
  `biUnion_Icc_baseBlockPairs_firstHalf`, `biUnion_Icc_baseBlockPairs_secondHalf`,
  `isTripleIntersectingFamily_of_five_five_partition`.
- **Section 6 (A (3,3,4) partition and an obstruction)**:
  `exists_balanced_sixSubset_of_three_three_four_partition`,
  `obstruction_of_three_three_four_partition`,
  `not_isTripleIntersectingFamily_pairTriples_of_three_three_four_partition`,
  `canonical_three_three_four_obstruction`, `canonical_three_three_four_pairTriples_obstruction`.

## Upper-bound note

In Section 4 of `arXiv:2601.06179v1`, the paper records the bound `97 ≤ M ≤ 920`, inheriting the
Section 2 upper bound `920`. Because the constructed family `constructedBlocks` has exact
cardinality `910` (all `10` base blocks already belong to `blocksA ∪ blocksC`), the upper bound on
the minimum covering size `M` (`minTripleCoverSize`) provided by this construction sharpens to
`97 ≤ minTripleCoverSize ≤ 910` (`minTripleCoverSize_mem_Icc_97_910`), while
`97 ≤ minTripleCoverSize ≤ 920` (`minTripleCoverSize_mem_Icc_97_920`) remains valid as a
consequence.
-/

@[expose] public section

namespace Papers.arxiv_2601_06179

open Finset

/-! ### 1. Bounds and Minimality -/

/-- Number of `6`-subsets of a `60`-element set meeting a fixed `6`-subset in at least `3`
elements: `∑ i ∈ Finset.Icc 3 6, Nat.choose 6 i * Nat.choose 54 (6 - i)`. -/
def singleBlockCoverCount : ℕ :=
  ∑ i ∈ Finset.Icc 3 6, Nat.choose 6 i * Nat.choose 54 (6 - i)

/-- Definitional unfolding of `singleBlockCoverCount`. -/
theorem singleBlockCoverCount_def :
    singleBlockCoverCount = ∑ i ∈ Finset.Icc 3 6, Nat.choose 6 i * Nat.choose 54 (6 - i) := rfl

private lemma choose_54_values :
    Nat.choose 54 0 = 1 ∧ Nat.choose 54 1 = 54 ∧
      Nat.choose 54 2 = 1431 ∧ Nat.choose 54 3 = 24804 := by
  have h0 : Nat.choose 54 0 = 1 := Nat.choose_zero_right 54
  have h1 : Nat.choose 54 1 = 54 := Nat.choose_one_right 54
  have h2 : Nat.choose 54 2 * 2 = Nat.choose 54 1 * 53 := Nat.choose_succ_right_eq 54 1
  have h3 : Nat.choose 54 3 * 3 = Nat.choose 54 2 * 52 := Nat.choose_succ_right_eq 54 2
  omega

/-- Exact value `singleBlockCoverCount = 517870`. -/
theorem singleBlockCoverCount_eq : singleBlockCoverCount = 517870 := by
  rw [singleBlockCoverCount_def]
  have hIcc : Finset.Icc 3 6 = {3, 4, 5, 6} := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  have h6 : Nat.choose 6 3 = 20 ∧ Nat.choose 6 4 = 15 ∧
      Nat.choose 6 5 = 6 ∧ Nat.choose 6 6 = 1 := by decide
  obtain ⟨c0, c1, c2, c3⟩ := choose_54_values
  simp only [Nat.reduceSub, h6.1, h6.2.1, h6.2.2.1, h6.2.2.2, c0, c1, c2, c3]
  omega

/-- Any `6`-element subset `B` of `groundSet` covers exactly `singleBlockCoverCount` `6`-subsets
of `groundSet` with intersection size at least `3`. -/
theorem card_powersetCard_filter_triple_inter_eq {B : Finset ℕ}
    (hB : B ∈ groundSet.powersetCard 6) :
    #((groundSet.powersetCard 6).filter fun S ↦ 3 ≤ #(S ∩ B)) = singleBlockCoverCount := by
  rw [Finset.card_powersetCard_filter_le_card_inter hB, card_groundSet, singleBlockCoverCount_def]

/-- Exact binomial value `Nat.choose 60 6 = 50063860`. -/
theorem choose_60_6_eq : Nat.choose 60 6 = 50063860 := by
  have h1 : Nat.choose 60 1 = 60 := Nat.choose_one_right 60
  have h2 : Nat.choose 60 2 * 2 = Nat.choose 60 1 * 59 := Nat.choose_succ_right_eq 60 1
  have h3 : Nat.choose 60 3 * 3 = Nat.choose 60 2 * 58 := Nat.choose_succ_right_eq 60 2
  have h4 : Nat.choose 60 4 * 4 = Nat.choose 60 3 * 57 := Nat.choose_succ_right_eq 60 3
  have h5 : Nat.choose 60 5 * 5 = Nat.choose 60 4 * 56 := Nat.choose_succ_right_eq 60 4
  have h6 : Nat.choose 60 6 * 6 = Nat.choose 60 5 * 55 := Nat.choose_succ_right_eq 60 5
  omega

/-- Exact count of `6`-subsets of `groundSet`: `#(groundSet.powersetCard 6) = 50063860`. -/
theorem card_sixSubsets_groundSet : #(groundSet.powersetCard 6) = 50063860 := by
  rw [Finset.card_powersetCard, card_groundSet, choose_60_6_eq]

/-- Ceiling-division ratio `(Nat.choose 60 6 + singleBlockCoverCount - 1) / singleBlockCoverCount`
equals `97`. -/
theorem ceil_div_sixSubsets_singleBlockCoverCount :
    (Nat.choose 60 6 + singleBlockCoverCount - 1) / singleBlockCoverCount = 97 := by
  rw [choose_60_6_eq, singleBlockCoverCount_eq]

/-- Strict lower rational bound `96 < (Nat.choose 60 6 : ℚ) / singleBlockCoverCount`. -/
theorem rat_div_sixSubsets_singleBlockCoverCount_gt_96 :
    (96 : ℚ) < (Nat.choose 60 6 : ℚ) / singleBlockCoverCount := by
  rw [choose_60_6_eq, singleBlockCoverCount_eq]
  norm_num

/-- Upper rational bound `(Nat.choose 60 6 : ℚ) / singleBlockCoverCount ≤ 97`. -/
theorem rat_div_sixSubsets_singleBlockCoverCount_le_97 :
    (Nat.choose 60 6 : ℚ) / singleBlockCoverCount ≤ 97 := by
  rw [choose_60_6_eq, singleBlockCoverCount_eq]
  norm_num

/-- Exact rational ceiling `Nat.ceil ((Nat.choose 60 6 : ℚ) / singleBlockCoverCount) = 97`. -/
theorem nat_ceil_rat_div_sixSubsets_singleBlockCoverCount :
    Nat.ceil ((Nat.choose 60 6 : ℚ) / singleBlockCoverCount) = 97 := by
  rw [Nat.ceil_eq_iff (by norm_num)]
  refine ⟨?_, rat_div_sixSubsets_singleBlockCoverCount_le_97⟩
  simpa using rat_div_sixSubsets_singleBlockCoverCount_gt_96

/-- Every triple-intersecting family `ℱ` on `groundSet` contains at least `97` blocks. -/
theorem card_ge_97_of_isTripleIntersectingFamily {ℱ : Finset (Finset ℕ)}
    (hℱ : IsTripleIntersectingFamily ℱ) : 97 ≤ #ℱ := by
  rw [isTripleIntersectingFamily_def] at hℱ
  have hpos : 0 < ∑ i ∈ Finset.Icc 3 6, Nat.choose 6 i * Nat.choose (#groundSet - 6) (6 - i) := by
    rw [card_groundSet, ← singleBlockCoverCount_def, singleBlockCoverCount_eq]
    omega
  have hbound := hℱ.ceil_div_le_card hpos
  rw [card_groundSet, ← singleBlockCoverCount_def,
    ceil_div_sixSubsets_singleBlockCoverCount] at hbound
  exact hbound

/-- Minimum possible cardinality of a triple-intersecting family of `6`-subsets of `groundSet`. -/
noncomputable def minTripleCoverSize : ℕ :=
  sInf {#ℱ | (ℱ : Finset (Finset ℕ)) (_ : IsTripleIntersectingFamily ℱ)}

/-- Definitional unfolding of `minTripleCoverSize`. -/
theorem minTripleCoverSize_def :
    minTripleCoverSize =
      sInf {#ℱ | (ℱ : Finset (Finset ℕ)) (_ : IsTripleIntersectingFamily ℱ)} := rfl

private lemma tripleCoverSizes_nonempty :
    ({#ℱ | (ℱ : Finset (Finset ℕ)) (_ : IsTripleIntersectingFamily ℱ)} : Set ℕ).Nonempty :=
  ⟨#constructedBlocks, constructedBlocks, isTripleIntersectingFamily_constructedBlocks, rfl⟩

/-- The infimum `minTripleCoverSize` is attained by a genuine triple-intersecting family. -/
theorem exists_isTripleIntersectingFamily_card_eq_minTripleCoverSize :
    ∃ ℱ : Finset (Finset ℕ), IsTripleIntersectingFamily ℱ ∧ #ℱ = minTripleCoverSize := by
  rw [minTripleCoverSize_def]
  obtain ⟨ℱ, hℱ, hcard⟩ := Nat.sInf_mem tripleCoverSizes_nonempty
  exact ⟨ℱ, hℱ, hcard⟩

/-- Every triple-intersecting family `ℱ` has cardinality at least `minTripleCoverSize`. -/
theorem minTripleCoverSize_le_card_of_isTripleIntersectingFamily {ℱ : Finset (Finset ℕ)}
    (hℱ : IsTripleIntersectingFamily ℱ) : minTripleCoverSize ≤ #ℱ := by
  rw [minTripleCoverSize_def]
  exact Nat.sInf_le ⟨ℱ, hℱ, rfl⟩

/-- Lower bound `97 ≤ minTripleCoverSize`. -/
theorem ninetySeven_le_minTripleCoverSize : 97 ≤ minTripleCoverSize := by
  obtain ⟨ℱ, hℱ, hcard⟩ := exists_isTripleIntersectingFamily_card_eq_minTripleCoverSize
  exact hcard ▸ card_ge_97_of_isTripleIntersectingFamily hℱ

/-- Sharp upper bound `minTripleCoverSize ≤ 910` from `#constructedBlocks = 910`. -/
theorem minTripleCoverSize_le_910 : minTripleCoverSize ≤ 910 :=
  (minTripleCoverSize_le_card_of_isTripleIntersectingFamily
    isTripleIntersectingFamily_constructedBlocks).trans_eq card_constructedBlocks

/-- Upper bound `minTripleCoverSize ≤ 920`. -/
theorem minTripleCoverSize_le_920 : minTripleCoverSize ≤ 920 :=
  minTripleCoverSize_le_910.trans (by omega)

/-- Sharp two-sided bound `97 ≤ minTripleCoverSize ≤ 910`. -/
theorem minTripleCoverSize_mem_Icc_97_910 :
    97 ≤ minTripleCoverSize ∧ minTripleCoverSize ≤ 910 :=
  ⟨ninetySeven_le_minTripleCoverSize, minTripleCoverSize_le_910⟩

/-- Two-sided bound `97 ≤ minTripleCoverSize ≤ 920`. -/
theorem minTripleCoverSize_mem_Icc_97_920 :
    97 ≤ minTripleCoverSize ∧ minTripleCoverSize ≤ 920 :=
  ⟨ninetySeven_le_minTripleCoverSize, minTripleCoverSize_le_920⟩

/-! ### 2. A `(5, 5)` Partition Viewpoint -/

/-- The first five base blocks `baseBlock 1` through `baseBlock 5`. -/
def baseBlocksFirstHalf : Finset (Finset ℕ) := (Finset.Icc 1 5).image baseBlock

/-- Definitional unfolding of `baseBlocksFirstHalf`. -/
theorem baseBlocksFirstHalf_def :
    baseBlocksFirstHalf = (Finset.Icc 1 5).image baseBlock := rfl

/-- The last five base blocks `baseBlock 6` through `baseBlock 10`. -/
def baseBlocksSecondHalf : Finset (Finset ℕ) := (Finset.Icc 6 10).image baseBlock

/-- Definitional unfolding of `baseBlocksSecondHalf`. -/
theorem baseBlocksSecondHalf_def :
    baseBlocksSecondHalf = (Finset.Icc 6 10).image baseBlock := rfl

private lemma baseBlock_injOn_Icc_one_ten : Set.InjOn baseBlock (Finset.Icc 1 10 : Set ℕ) := by
  intro m hm n hn heq
  by_contra hmn
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hmem : 6 * m ∈ baseBlock m := by
    simp only [baseBlock_def, Finset.mem_Icc]
    omega
  exact Finset.disjoint_left.mp (disjoint_baseBlock hm1 hn1 hmn) hmem (heq ▸ hmem)

/-- `baseBlocksFirstHalf` has cardinality `5`. -/
@[simp]
theorem card_baseBlocksFirstHalf : #baseBlocksFirstHalf = 5 := by
  rw [baseBlocksFirstHalf_def,
    Finset.card_image_of_injOn (baseBlock_injOn_Icc_one_ten.mono fun m hm ↦ by
      simp only [Finset.mem_coe, Finset.mem_Icc] at hm ⊢; omega),
    Nat.card_Icc]

/-- `baseBlocksSecondHalf` has cardinality `5`. -/
@[simp]
theorem card_baseBlocksSecondHalf : #baseBlocksSecondHalf = 5 := by
  rw [baseBlocksSecondHalf_def,
    Finset.card_image_of_injOn (baseBlock_injOn_Icc_one_ten.mono fun m hm ↦ by
      simp only [Finset.mem_coe, Finset.mem_Icc] at hm ⊢; omega),
    Nat.card_Icc]

/-- `baseBlocksFirstHalf` and `baseBlocksSecondHalf` are disjoint. -/
theorem disjoint_baseBlocksFirstHalf_baseBlocksSecondHalf :
    Disjoint baseBlocksFirstHalf baseBlocksSecondHalf := by
  refine Finset.disjoint_left.mpr fun G hG₁ hG₂ ↦ ?_
  rw [baseBlocksFirstHalf_def, Finset.mem_image] at hG₁
  rw [baseBlocksSecondHalf_def, Finset.mem_image] at hG₂
  obtain ⟨m, hm, rfl⟩ := hG₁
  obtain ⟨n, hn, heq⟩ := hG₂
  simp only [Finset.mem_Icc] at hm hn
  have hmem : 6 * m ∈ baseBlock m := by
    simp only [baseBlock_def, Finset.mem_Icc]
    omega
  exact Finset.disjoint_left.mp (disjoint_baseBlock hm.1 (by omega) (by omega)) hmem (heq ▸ hmem)

/-- The union of `baseBlocksFirstHalf` and `baseBlocksSecondHalf` is `baseBlocks`. -/
theorem baseBlocksFirstHalf_union_baseBlocksSecondHalf :
    baseBlocksFirstHalf ∪ baseBlocksSecondHalf = baseBlocks := by
  rw [baseBlocksFirstHalf_def, baseBlocksSecondHalf_def, baseBlocks_def, ← Finset.image_union]
  congr 1

private lemma biUnion_image_baseBlock_Icc {a b : ℕ} (ha : 1 ≤ a) :
    ((Finset.Icc a b).image baseBlock).biUnion id = Finset.Icc (6 * a - 5) (6 * b) := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_Icc, id_eq]
  constructor
  · rintro ⟨_, ⟨m, hm, rfl⟩, hx⟩
    simp only [baseBlock_def, Finset.mem_Icc] at hx
    omega
  · rintro ⟨hx1, hx2⟩
    refine ⟨baseBlock ((x + 5) / 6), ⟨(x + 5) / 6, ⟨by omega, by omega⟩, rfl⟩, ?_⟩
    simp only [baseBlock_def, Finset.mem_Icc]
    omega

/-- The union of the first five base blocks equals `halfA`. -/
theorem biUnion_baseBlocksFirstHalf : baseBlocksFirstHalf.biUnion id = halfA := by
  rw [baseBlocksFirstHalf_def, halfA_def]
  exact biUnion_image_baseBlock_Icc (by omega)

/-- The union of the last five base blocks equals `halfC`. -/
theorem biUnion_baseBlocksSecondHalf : baseBlocksSecondHalf.biUnion id = halfC := by
  rw [baseBlocksSecondHalf_def, halfC_def]
  exact biUnion_image_baseBlock_Icc (by omega)

/-- Any `6`-subset `S ⊆ groundSet` satisfies `#(S ∩ halfA) + #(S ∩ halfC) = 6`, so at least one
half contains at least `3` elements of `S`. -/
theorem card_inter_halfA_add_card_inter_halfC {S : Finset ℕ}
    (hS_sub : S ⊆ groundSet) (hS_card : #S = 6) :
    #(S ∩ halfA) + #(S ∩ halfC) = 6 ∧ 3 ≤ max #(S ∩ halfA) #(S ∩ halfC) := by
  have hdisj : Disjoint (S ∩ halfA) (S ∩ halfC) :=
    disjoint_halfA_halfC.mono Finset.inter_subset_right Finset.inter_subset_right
  have hun : (S ∩ halfA) ∪ (S ∩ halfC) = S := by
    rw [← Finset.inter_union_distrib_left, halfA_union_halfC, Finset.inter_eq_left.mpr hS_sub]
  have hsum : #(S ∩ halfA) + #(S ∩ halfC) = 6 := by
    rw [← Finset.card_union_of_disjoint hdisj, hun, hS_card]
  exact ⟨hsum, by omega⟩

/-- Internal partition of `baseBlock m` (`1 ≤ m ≤ 10`) into three disjoint pairs. -/
def baseBlockPairs (m : ℕ) : Finset (Finset ℕ) :=
  if m ≤ 5 then {pairA (3 * m - 2), pairA (3 * m - 1), pairA (3 * m)}
  else {pairC (3 * (m - 5) - 2), pairC (3 * (m - 5) - 1), pairC (3 * (m - 5))}

/-- Definitional unfolding of `baseBlockPairs`. -/
theorem baseBlockPairs_def (m : ℕ) :
    baseBlockPairs m =
      if m ≤ 5 then {pairA (3 * m - 2), pairA (3 * m - 1), pairA (3 * m)}
      else {pairC (3 * (m - 5) - 2), pairC (3 * (m - 5) - 1), pairC (3 * (m - 5))} := rfl

/-- Each `baseBlockPairs m` (`1 ≤ m ≤ 10`) consists of exactly `3` pairs. -/
theorem card_baseBlockPairs {m : ℕ} (hm : m ∈ Finset.Icc 1 10) : #(baseBlockPairs m) = 3 := by
  simp only [Finset.mem_Icc] at hm
  rw [baseBlockPairs_def]
  split_ifs with hm5
  · have h12 : pairA (3 * m - 2) ≠ pairA (3 * m - 1) := by
      intro h
      have hmem : 2 * (3 * m - 2) ∈ pairA (3 * m - 2) := by simp [pairA_def]
      exact Finset.disjoint_left.mp (disjoint_pairA (by omega) (by omega) (by omega)) hmem
        (h ▸ hmem)
    have h13 : pairA (3 * m - 2) ≠ pairA (3 * m) := by
      intro h
      have hmem : 2 * (3 * m - 2) ∈ pairA (3 * m - 2) := by simp [pairA_def]
      exact Finset.disjoint_left.mp (disjoint_pairA (by omega) (by omega) (by omega)) hmem
        (h ▸ hmem)
    have h23 : pairA (3 * m - 1) ≠ pairA (3 * m) := by
      intro h
      have hmem : 2 * (3 * m - 1) ∈ pairA (3 * m - 1) := by simp [pairA_def]
      exact Finset.disjoint_left.mp (disjoint_pairA (by omega) (by omega) (by omega)) hmem
        (h ▸ hmem)
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
      Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
  · have h12 : pairC (3 * (m - 5) - 2) ≠ pairC (3 * (m - 5) - 1) := by
      intro h
      have hmem : 30 + 2 * (3 * (m - 5) - 2) ∈ pairC (3 * (m - 5) - 2) := by simp [pairC_def]
      exact Finset.disjoint_left.mp (disjoint_pairC (by omega) (by omega) (by omega)) hmem
        (h ▸ hmem)
    have h13 : pairC (3 * (m - 5) - 2) ≠ pairC (3 * (m - 5)) := by
      intro h
      have hmem : 30 + 2 * (3 * (m - 5) - 2) ∈ pairC (3 * (m - 5) - 2) := by simp [pairC_def]
      exact Finset.disjoint_left.mp (disjoint_pairC (by omega) (by omega) (by omega)) hmem
        (h ▸ hmem)
    have h23 : pairC (3 * (m - 5) - 1) ≠ pairC (3 * (m - 5)) := by
      intro h
      have hmem : 30 + 2 * (3 * (m - 5) - 1) ∈ pairC (3 * (m - 5) - 1) := by simp [pairC_def]
      exact Finset.disjoint_left.mp (disjoint_pairC (by omega) (by omega) (by omega)) hmem
        (h ▸ hmem)
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
      Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]

/-- The three pairs in `baseBlockPairs m` (`1 ≤ m ≤ 10`) are pairwise disjoint. -/
theorem pairwiseDisjoint_baseBlockPairs {m : ℕ} (hm : m ∈ Finset.Icc 1 10) :
    (baseBlockPairs m : Set (Finset ℕ)).PairwiseDisjoint id := by
  simp only [Finset.mem_Icc] at hm
  rw [baseBlockPairs_def]
  split_ifs with hm5
  · intro P hP Q hQ hPQ
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hP hQ
    rcases hP with rfl | rfl | rfl <;> rcases hQ with rfl | rfl | rfl
    · exact (hPQ rfl).elim
    · exact disjoint_pairA (by omega) (by omega) (by omega)
    · exact disjoint_pairA (by omega) (by omega) (by omega)
    · exact disjoint_pairA (by omega) (by omega) (by omega)
    · exact (hPQ rfl).elim
    · exact disjoint_pairA (by omega) (by omega) (by omega)
    · exact disjoint_pairA (by omega) (by omega) (by omega)
    · exact disjoint_pairA (by omega) (by omega) (by omega)
    · exact (hPQ rfl).elim
  · intro P hP Q hQ hPQ
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hP hQ
    rcases hP with rfl | rfl | rfl <;> rcases hQ with rfl | rfl | rfl
    · exact (hPQ rfl).elim
    · exact disjoint_pairC (by omega) (by omega) (by omega)
    · exact disjoint_pairC (by omega) (by omega) (by omega)
    · exact disjoint_pairC (by omega) (by omega) (by omega)
    · exact (hPQ rfl).elim
    · exact disjoint_pairC (by omega) (by omega) (by omega)
    · exact disjoint_pairC (by omega) (by omega) (by omega)
    · exact disjoint_pairC (by omega) (by omega) (by omega)
    · exact (hPQ rfl).elim

/-- The union of `baseBlockPairs m` (`1 ≤ m ≤ 10`) equals `baseBlock m`. -/
theorem biUnion_baseBlockPairs {m : ℕ} (hm : m ∈ Finset.Icc 1 10) :
    (baseBlockPairs m).biUnion id = baseBlock m := by
  simp only [Finset.mem_Icc] at hm
  rw [baseBlockPairs_def]
  split_ifs with hm5
  · rw [baseBlock_eq_union_pairA (Finset.mem_Icc.mpr ⟨hm.1, hm5⟩)]
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, id_eq,
      Finset.mem_union]
    aesop
  · rw [baseBlock_eq_union_pairC (Finset.mem_Icc.mpr ⟨by omega, hm.2⟩)]
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, id_eq,
      Finset.mem_union]
    aesop

/-- Collecting `baseBlockPairs m` for `1 ≤ m ≤ 5` yields `pairsAFamily`. -/
theorem biUnion_Icc_baseBlockPairs_firstHalf :
    (Finset.Icc 1 5).biUnion baseBlockPairs = pairsAFamily := by
  rw [pairsAFamily_def]
  ext Q
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨m, ⟨hm1, hm5⟩, hQ⟩
    rw [baseBlockPairs_def] at hQ
    split_ifs at hQ
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hQ
      rcases hQ with rfl | rfl | rfl
      · exact ⟨3 * m - 2, ⟨by omega, by omega⟩, rfl⟩
      · exact ⟨3 * m - 1, ⟨by omega, by omega⟩, rfl⟩
      · exact ⟨3 * m, ⟨by omega, by omega⟩, rfl⟩
    · omega
  · rintro ⟨i, ⟨hi1, hi15⟩, rfl⟩
    refine ⟨(i + 2) / 3, ⟨by omega, by omega⟩, ?_⟩
    rw [baseBlockPairs_def]
    split_ifs
    · have hrem : i = 3 * ((i + 2) / 3) - 2 ∨ i = 3 * ((i + 2) / 3) - 1 ∨
          i = 3 * ((i + 2) / 3) := by omega
      rcases hrem with h | h | h <;> rw [← h] <;>
        simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
    · omega

/-- Collecting `baseBlockPairs m` for `6 ≤ m ≤ 10` yields `pairsCFamily`. -/
theorem biUnion_Icc_baseBlockPairs_secondHalf :
    (Finset.Icc 6 10).biUnion baseBlockPairs = pairsCFamily := by
  rw [pairsCFamily_def]
  ext Q
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨m, ⟨hm6, hm10⟩, hQ⟩
    rw [baseBlockPairs_def] at hQ
    split_ifs at hQ
    · omega
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hQ
      rcases hQ with rfl | rfl | rfl
      · exact ⟨3 * (m - 5) - 2, ⟨by omega, by omega⟩, rfl⟩
      · exact ⟨3 * (m - 5) - 1, ⟨by omega, by omega⟩, rfl⟩
      · exact ⟨3 * (m - 5), ⟨by omega, by omega⟩, rfl⟩
  · rintro ⟨j, ⟨hj1, hj15⟩, rfl⟩
    refine ⟨(j + 2) / 3 + 5, ⟨by omega, by omega⟩, ?_⟩
    rw [baseBlockPairs_def]
    split_ifs
    · omega
    · have hrem : j = 3 * ((j + 2) / 3 + 5 - 5) - 2 ∨
          j = 3 * ((j + 2) / 3 + 5 - 5) - 1 ∨
          j = 3 * ((j + 2) / 3 + 5 - 5) := by omega
      rcases hrem with h | h | h <;> rw [← h] <;>
        simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]

private lemma card_baseBlock_of_mem_baseBlocks {G : Finset ℕ} (hG : G ∈ baseBlocks) : #G = 6 := by
  rw [baseBlocks_def, Finset.mem_image] at hG
  obtain ⟨m, hm, rfl⟩ := hG
  exact card_baseBlock (Finset.mem_Icc.mp hm).1

private lemma disjoint_biUnion_of_disjoint_baseBlocks {𝒢₁ 𝒢₂ : Finset (Finset ℕ)}
    (hdisj : Disjoint 𝒢₁ 𝒢₂) (hsub₁ : 𝒢₁ ⊆ baseBlocks) (hsub₂ : 𝒢₂ ⊆ baseBlocks) :
    Disjoint (𝒢₁.biUnion id) (𝒢₂.biUnion id) := by
  refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
  obtain ⟨G₁, hG₁, hxG₁⟩ := Finset.mem_biUnion.mp hx₁
  obtain ⟨G₂, hG₂, hxG₂⟩ := Finset.mem_biUnion.mp hx₂
  have hne : G₁ ≠ G₂ := fun h ↦ Finset.disjoint_left.mp hdisj hG₁ (h ▸ hG₂)
  exact Finset.disjoint_left.mp (pairwiseDisjoint_baseBlocks (hsub₁ hG₁) (hsub₂ hG₂) hne)
    hxG₁ hxG₂

private lemma card_biUnion_baseBlocks_sub {𝒢 : Finset (Finset ℕ)} (hsub : 𝒢 ⊆ baseBlocks) :
    #(𝒢.biUnion id) = #𝒢 * 6 := by
  have hpw : (𝒢 : Set (Finset ℕ)).PairwiseDisjoint id := pairwiseDisjoint_baseBlocks.subset hsub
  rw [Finset.card_biUnion hpw]
  calc
    ∑ G ∈ 𝒢, #G = ∑ _G ∈ 𝒢, 6 := Finset.sum_congr rfl fun G hG ↦
      card_baseBlock_of_mem_baseBlocks (hsub hG)
    _ = #𝒢 * 6 := by rw [Finset.sum_const, smul_eq_mul]

private lemma card_pairPartition_eq_fifteen {U : Finset ℕ} (hU : #U = 30)
    {P : Finset (Finset ℕ)} (hpair : ∀ Q ∈ P, #Q = 2)
    (hpw : (P : Set (Finset ℕ)).PairwiseDisjoint id) (hcov : P.biUnion id = U) :
    #P = 15 := by
  have hcard : #U = #P * 2 := by
    rw [← hcov, Finset.card_biUnion hpw]
    calc
      ∑ Q ∈ P, #Q = ∑ _Q ∈ P, 2 := Finset.sum_congr rfl fun Q hQ ↦ hpair Q hQ
      _ = #P * 2 := by rw [Finset.sum_const, smul_eq_mul]
  omega

/-- General `(5, 5)` covering theorem: for ANY `(5, 5)` partition `(𝒢₁, 𝒢₂)` of `baseBlocks` and
any pair partitions `𝒫₁, 𝒫₂` of `𝒢₁.biUnion id` and `𝒢₂.biUnion id`, the union
`Finset.pairTriples 𝒫₁ ∪ Finset.pairTriples 𝒫₂` is a `910`-block triple-intersecting family on
`groundSet`. -/
theorem isTripleIntersectingFamily_pairTriples_of_five_five_partition
    {𝒢₁ 𝒢₂ : Finset (Finset ℕ)} (hdisj : Disjoint 𝒢₁ 𝒢₂)
    (hun : 𝒢₁ ∪ 𝒢₂ = baseBlocks) (hcard₁ : #𝒢₁ = 5) (hcard₂ : #𝒢₂ = 5)
    {𝒫₁ 𝒫₂ : Finset (Finset ℕ)}
    (hP₁_pair : ∀ Q ∈ 𝒫₁, #Q = 2) (hP₁_pw : (𝒫₁ : Set (Finset ℕ)).PairwiseDisjoint id)
    (hP₁_cov : 𝒫₁.biUnion id = 𝒢₁.biUnion id)
    (hP₂_pair : ∀ Q ∈ 𝒫₂, #Q = 2) (hP₂_pw : (𝒫₂ : Set (Finset ℕ)).PairwiseDisjoint id)
    (hP₂_cov : 𝒫₂.biUnion id = 𝒢₂.biUnion id) :
    IsTripleIntersectingFamily (Finset.pairTriples 𝒫₁ ∪ Finset.pairTriples 𝒫₂) ∧
      #(Finset.pairTriples 𝒫₁ ∪ Finset.pairTriples 𝒫₂) = 910 := by
  have hsub₁ : 𝒢₁ ⊆ baseBlocks := hun ▸ Finset.subset_union_left
  have hsub₂ : 𝒢₂ ⊆ baseBlocks := hun ▸ Finset.subset_union_right
  have hU_disj : Disjoint (𝒢₁.biUnion id) (𝒢₂.biUnion id) :=
    disjoint_biUnion_of_disjoint_baseBlocks hdisj hsub₁ hsub₂
  have hU_cov : groundSet = 𝒢₁.biUnion id ∪ 𝒢₂.biUnion id := by
    rw [← biUnion_baseBlocks, ← hun]
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_union]
    exact ⟨fun ⟨G, hG, hx⟩ ↦ hG.elim (fun h ↦ Or.inl ⟨G, h, hx⟩) (fun h ↦ Or.inr ⟨G, h, hx⟩),
      fun h ↦ h.elim (fun ⟨G, h, hx⟩ ↦ ⟨G, Or.inl h, hx⟩) (fun ⟨G, h, hx⟩ ↦ ⟨G, Or.inr h, hx⟩)⟩
  have hU₁_card : #(𝒢₁.biUnion id) = 30 := by
    rw [card_biUnion_baseBlocks_sub hsub₁, hcard₁]
  have hU₂_card : #(𝒢₂.biUnion id) = 30 := by
    rw [card_biUnion_baseBlocks_sub hsub₂, hcard₂]
  have hP₁_card : #𝒫₁ = 15 := card_pairPartition_eq_fifteen hU₁_card hP₁_pair hP₁_pw hP₁_cov
  have hP₂_card : #𝒫₂ = 15 := card_pairPartition_eq_fifteen hU₂_card hP₂_pair hP₂_pw hP₂_cov
  obtain ⟨hcov, hcard⟩ := Finset.isInterCovering_pairTriples_union hU_disj hU_cov
    hP₁_pair hP₁_pw hP₁_cov (by rw [hP₁_card]; omega)
    hP₂_pair hP₂_pw hP₂_cov (by rw [hP₂_card]; omega)
  rw [isTripleIntersectingFamily_def]
  refine ⟨hcov, ?_⟩
  rw [hcard, hP₁_card, hP₂_card]
  have hc1 : Nat.choose 15 1 = 15 := Nat.choose_one_right 15
  have hc2 : Nat.choose 15 2 * 2 = Nat.choose 15 1 * 14 := Nat.choose_succ_right_eq 15 1
  have hc3 : Nat.choose 15 3 * 3 = Nat.choose 15 2 * 13 := Nat.choose_succ_right_eq 15 2
  omega

/-- General `(5, 5)` internal block-partition theorem: for ANY `(5, 5)` partition `(𝒢₁, 𝒢₂)` of
`baseBlocks` and ANY internal partition `π G` of each base block `G ∈ baseBlocks` into disjoint
pairs, recombining triples of pairs from `𝒢₁.biUnion π` and `𝒢₂.biUnion π` produces a `910`-block
triple-intersecting family on `groundSet`. -/
theorem isTripleIntersectingFamily_of_five_five_partition
    {𝒢₁ 𝒢₂ : Finset (Finset ℕ)} (hdisj : Disjoint 𝒢₁ 𝒢₂)
    (hun : 𝒢₁ ∪ 𝒢₂ = baseBlocks) (hcard₁ : #𝒢₁ = 5) (hcard₂ : #𝒢₂ = 5)
    {π : Finset ℕ → Finset (Finset ℕ)}
    (hπ_pair : ∀ G ∈ baseBlocks, ∀ Q ∈ π G, #Q = 2)
    (hπ_pw : ∀ G ∈ baseBlocks, (π G : Set (Finset ℕ)).PairwiseDisjoint id)
    (hπ_cov : ∀ G ∈ baseBlocks, (π G).biUnion id = G) :
    IsTripleIntersectingFamily
        (Finset.pairTriples (𝒢₁.biUnion π) ∪ Finset.pairTriples (𝒢₂.biUnion π)) ∧
      #(Finset.pairTriples (𝒢₁.biUnion π) ∪ Finset.pairTriples (𝒢₂.biUnion π)) = 910 := by
  have hsub₁ : 𝒢₁ ⊆ baseBlocks := hun ▸ Finset.subset_union_left
  have hsub₂ : 𝒢₂ ⊆ baseBlocks := hun ▸ Finset.subset_union_right
  have aux : ∀ 𝒢 : Finset (Finset ℕ), 𝒢 ⊆ baseBlocks →
      (∀ Q ∈ 𝒢.biUnion π, #Q = 2) ∧
        ((𝒢.biUnion π : Set (Finset ℕ)).PairwiseDisjoint id) ∧
        (𝒢.biUnion π).biUnion id = 𝒢.biUnion id := by
    intro 𝒢 h𝒢
    refine ⟨?_, ?_, ?_⟩
    · intro Q hQ
      obtain ⟨G, hG, hQG⟩ := Finset.mem_biUnion.mp hQ
      exact hπ_pair G (h𝒢 hG) Q hQG
    · intro P hP Q hQ hPQ
      obtain ⟨G₁, hG₁, hPG₁⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hP)
      obtain ⟨G₂, hG₂, hQG₂⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hQ)
      by_cases hG : G₁ = G₂
      · subst hG
        exact hπ_pw G₁ (h𝒢 hG₁) hPG₁ hQG₂ hPQ
      · have hdisjG := pairwiseDisjoint_baseBlocks (h𝒢 hG₁) (h𝒢 hG₂) hG
        have hPsub : P ⊆ G₁ := (hπ_cov G₁ (h𝒢 hG₁)) ▸ Finset.subset_biUnion_of_mem id hPG₁
        have hQsub : Q ⊆ G₂ := (hπ_cov G₂ (h𝒢 hG₂)) ▸ Finset.subset_biUnion_of_mem id hQG₂
        exact hdisjG.mono hPsub hQsub
    · ext x
      simp only [Finset.mem_biUnion, id_eq]
      constructor
      · rintro ⟨Q, ⟨G, hG, hQG⟩, hxQ⟩
        refine ⟨G, hG, ?_⟩
        rw [← hπ_cov G (h𝒢 hG)]
        exact Finset.mem_biUnion.mpr ⟨Q, hQG, hxQ⟩
      · rintro ⟨G, hG, hxG⟩
        rw [← hπ_cov G (h𝒢 hG)] at hxG
        obtain ⟨Q, hQG, hxQ⟩ := Finset.mem_biUnion.mp hxG
        exact ⟨Q, ⟨G, hG, hQG⟩, hxQ⟩
  obtain ⟨h1a, h1b, h1c⟩ := aux 𝒢₁ hsub₁
  obtain ⟨h2a, h2b, h2c⟩ := aux 𝒢₂ hsub₂
  exact isTripleIntersectingFamily_pairTriples_of_five_five_partition hdisj hun hcard₁ hcard₂
    h1a h1b h1c h2a h2b h2c

/-- Non-vacuity recovery: instantiating `isTripleIntersectingFamily_of_five_five_partition` on
`(baseBlocksFirstHalf, baseBlocksSecondHalf)` and `baseBlockPairs` recovers `constructedBlocks`. -/
theorem constructedBlocks_eq_five_five_partition :
    let π : Finset ℕ → Finset (Finset ℕ) :=
      fun G ↦ ((Finset.Icc 1 10).filter fun m ↦ baseBlock m = G).biUnion baseBlockPairs
    Finset.pairTriples (baseBlocksFirstHalf.biUnion π) ∪
        Finset.pairTriples (baseBlocksSecondHalf.biUnion π) = constructedBlocks ∧
      IsTripleIntersectingFamily constructedBlocks ∧ #constructedBlocks = 910 := by
  intro π
  have hπ_eq : ∀ {m : ℕ}, m ∈ Finset.Icc 1 10 → π (baseBlock m) = baseBlockPairs m := by
    intro m hm
    have hflt : ((Finset.Icc 1 10).filter fun n ↦ baseBlock n = baseBlock m) = {m} := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_singleton]
      refine ⟨fun ⟨hn, hmn⟩ ↦ baseBlock_injOn_Icc_one_ten hn hm hmn, ?_⟩
      rintro rfl
      exact ⟨hm, rfl⟩
    dsimp only [π]
    rw [hflt, Finset.singleton_biUnion]
  have h₁ : baseBlocksFirstHalf.biUnion π = pairsAFamily := by
    rw [← biUnion_Icc_baseBlockPairs_firstHalf]
    ext Q
    simp only [baseBlocksFirstHalf_def, Finset.mem_biUnion, Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨_, ⟨m, ⟨hm1, hm5⟩, rfl⟩, hQ⟩
      rw [hπ_eq (Finset.mem_Icc.mpr ⟨hm1, by omega⟩)] at hQ
      exact ⟨m, ⟨hm1, hm5⟩, hQ⟩
    · rintro ⟨m, ⟨hm1, hm5⟩, hQ⟩
      refine ⟨baseBlock m, ⟨m, ⟨hm1, hm5⟩, rfl⟩, ?_⟩
      rwa [hπ_eq (Finset.mem_Icc.mpr ⟨hm1, by omega⟩)]
  have h₂ : baseBlocksSecondHalf.biUnion π = pairsCFamily := by
    rw [← biUnion_Icc_baseBlockPairs_secondHalf]
    ext Q
    simp only [baseBlocksSecondHalf_def, Finset.mem_biUnion, Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨_, ⟨m, ⟨hm6, hm10⟩, rfl⟩, hQ⟩
      rw [hπ_eq (Finset.mem_Icc.mpr ⟨by omega, hm10⟩)] at hQ
      exact ⟨m, ⟨hm6, hm10⟩, hQ⟩
    · rintro ⟨m, ⟨hm6, hm10⟩, hQ⟩
      refine ⟨baseBlock m, ⟨m, ⟨hm6, hm10⟩, rfl⟩, ?_⟩
      rwa [hπ_eq (Finset.mem_Icc.mpr ⟨by omega, hm10⟩)]
  have heq : Finset.pairTriples (baseBlocksFirstHalf.biUnion π) ∪
      Finset.pairTriples (baseBlocksSecondHalf.biUnion π) = constructedBlocks := by
    rw [h₁, h₂, ← blocksA_eq_pairTriples, ← blocksC_eq_pairTriples,
      constructedBlocks_eq_blocksA_union_blocksC]
  refine ⟨heq, ?_⟩
  have hres := isTripleIntersectingFamily_of_five_five_partition
    disjoint_baseBlocksFirstHalf_baseBlocksSecondHalf
    baseBlocksFirstHalf_union_baseBlocksSecondHalf
    card_baseBlocksFirstHalf card_baseBlocksSecondHalf
    (π := π)
    (fun G hG Q hQ ↦ by
      rw [baseBlocks_def, Finset.mem_image] at hG
      obtain ⟨m, hm, rfl⟩ := hG
      rw [hπ_eq hm, baseBlockPairs_def] at hQ
      split_ifs at hQ with hm5
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hQ
        simp only [Finset.mem_Icc] at hm
        rcases hQ with rfl | rfl | rfl <;> exact card_pairA (by omega)
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hQ
        simp only [Finset.mem_Icc] at hm
        rcases hQ with rfl | rfl | rfl <;> exact card_pairC (by omega))
    (fun G hG ↦ by
      rw [baseBlocks_def, Finset.mem_image] at hG
      obtain ⟨m, hm, rfl⟩ := hG
      rw [hπ_eq hm]
      exact pairwiseDisjoint_baseBlockPairs hm)
    (fun G hG ↦ by
      rw [baseBlocks_def, Finset.mem_image] at hG
      obtain ⟨m, hm, rfl⟩ := hG
      rw [hπ_eq hm]
      exact biUnion_baseBlockPairs hm)
  rw [heq] at hres
  exact hres

/-! ### 3. A `(3, 3, 4)` Partition and an Obstruction -/

/-- For EVERY `(3, 3, 4)` partition `(𝒢₁, 𝒢₂, 𝒢₃)` of `baseBlocks`, there exists a `6`-subset
`S ⊆ groundSet` with the balanced `(2, 2, 2)` intersection distribution across the three groups
`𝒢₁.biUnion id`, `𝒢₂.biUnion id`, and `𝒢₃.biUnion id`. -/
theorem exists_balanced_sixSubset_of_three_three_four_partition
    {𝒢₁ 𝒢₂ 𝒢₃ : Finset (Finset ℕ)}
    (h₁₂ : Disjoint 𝒢₁ 𝒢₂) (h₁₃ : Disjoint 𝒢₁ 𝒢₃) (h₂₃ : Disjoint 𝒢₂ 𝒢₃)
    (hun : 𝒢₁ ∪ 𝒢₂ ∪ 𝒢₃ = baseBlocks)
    (hc₁ : #𝒢₁ = 3) (hc₂ : #𝒢₂ = 3) (hc₃ : #𝒢₃ = 4) :
    ∃ S ∈ groundSet.powersetCard 6,
      #(S ∩ 𝒢₁.biUnion id) = 2 ∧
        #(S ∩ 𝒢₂.biUnion id) = 2 ∧
        #(S ∩ 𝒢₃.biUnion id) = 2 := by
  have hsub₁ : 𝒢₁ ⊆ baseBlocks := hun ▸ Finset.subset_union_left.trans Finset.subset_union_left
  have hsub₂ : 𝒢₂ ⊆ baseBlocks := hun ▸ Finset.subset_union_right.trans Finset.subset_union_left
  have hsub₃ : 𝒢₃ ⊆ baseBlocks := hun ▸ Finset.subset_union_right
  have hU₁_card : #(𝒢₁.biUnion id) = 18 := by rw [card_biUnion_baseBlocks_sub hsub₁, hc₁]
  have hU₂_card : #(𝒢₂.biUnion id) = 18 := by rw [card_biUnion_baseBlocks_sub hsub₂, hc₂]
  have hU₃_card : #(𝒢₃.biUnion id) = 24 := by rw [card_biUnion_baseBlocks_sub hsub₃, hc₃]
  obtain ⟨S₁, hS₁_sub, hS₁_card⟩ :=
    (𝒢₁.biUnion id).exists_subset_card_eq (by omega : 2 ≤ #(𝒢₁.biUnion id))
  obtain ⟨S₂, hS₂_sub, hS₂_card⟩ :=
    (𝒢₂.biUnion id).exists_subset_card_eq (by omega : 2 ≤ #(𝒢₂.biUnion id))
  obtain ⟨S₃, hS₃_sub, hS₃_card⟩ :=
    (𝒢₃.biUnion id).exists_subset_card_eq (by omega : 2 ≤ #(𝒢₃.biUnion id))
  have hU₁₂ : Disjoint (𝒢₁.biUnion id) (𝒢₂.biUnion id) :=
    disjoint_biUnion_of_disjoint_baseBlocks h₁₂ hsub₁ hsub₂
  have hU₁₃ : Disjoint (𝒢₁.biUnion id) (𝒢₃.biUnion id) :=
    disjoint_biUnion_of_disjoint_baseBlocks h₁₃ hsub₁ hsub₃
  have hU₂₃ : Disjoint (𝒢₂.biUnion id) (𝒢₃.biUnion id) :=
    disjoint_biUnion_of_disjoint_baseBlocks h₂₃ hsub₂ hsub₃
  have hS₁₂ : Disjoint S₁ S₂ := hU₁₂.mono hS₁_sub hS₂_sub
  have hS₁₃ : Disjoint S₁ S₃ := hU₁₃.mono hS₁_sub hS₃_sub
  have hS₂₃ : Disjoint S₂ S₃ := hU₂₃.mono hS₂_sub hS₃_sub
  have hU₁_ground : 𝒢₁.biUnion id ⊆ groundSet := by
    rw [← biUnion_baseBlocks]
    exact Finset.biUnion_subset_biUnion_of_subset_left id hsub₁
  have hU₂_ground : 𝒢₂.biUnion id ⊆ groundSet := by
    rw [← biUnion_baseBlocks]
    exact Finset.biUnion_subset_biUnion_of_subset_left id hsub₂
  have hU₃_ground : 𝒢₃.biUnion id ⊆ groundSet := by
    rw [← biUnion_baseBlocks]
    exact Finset.biUnion_subset_biUnion_of_subset_left id hsub₃
  refine ⟨S₁ ∪ S₂ ∪ S₃, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · exact Finset.union_subset
      (Finset.union_subset (hS₁_sub.trans hU₁_ground) (hS₂_sub.trans hU₂_ground))
      (hS₃_sub.trans hU₃_ground)
  · rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hS₁₃, hS₂₃⟩),
      Finset.card_union_of_disjoint hS₁₂, hS₁_card, hS₂_card, hS₃_card]
  · have hinter₁ : (S₁ ∪ S₂ ∪ S₃) ∩ 𝒢₁.biUnion id = S₁ := by
      rw [Finset.union_inter_distrib_right, Finset.union_inter_distrib_right,
        Finset.inter_eq_left.mpr hS₁_sub,
        Finset.disjoint_iff_inter_eq_empty.mp (hU₁₂.symm.mono_left hS₂_sub),
        Finset.disjoint_iff_inter_eq_empty.mp (hU₁₃.symm.mono_left hS₃_sub),
        Finset.union_empty, Finset.union_empty]
    rw [hinter₁, hS₁_card]
  · have hinter₂ : (S₁ ∪ S₂ ∪ S₃) ∩ 𝒢₂.biUnion id = S₂ := by
      rw [Finset.union_inter_distrib_right, Finset.union_inter_distrib_right,
        Finset.disjoint_iff_inter_eq_empty.mp (hU₁₂.mono_left hS₁_sub),
        Finset.inter_eq_left.mpr hS₂_sub,
        Finset.disjoint_iff_inter_eq_empty.mp (hU₂₃.symm.mono_left hS₃_sub),
        Finset.empty_union, Finset.union_empty]
    rw [hinter₂, hS₂_card]
  · have hinter₃ : (S₁ ∪ S₂ ∪ S₃) ∩ 𝒢₃.biUnion id = S₃ := by
      rw [Finset.union_inter_distrib_right, Finset.union_inter_distrib_right,
        Finset.disjoint_iff_inter_eq_empty.mp (hU₁₃.mono_left hS₁_sub),
        Finset.disjoint_iff_inter_eq_empty.mp (hU₂₃.mono_left hS₂_sub),
        Finset.inter_eq_left.mpr hS₃_sub,
        Finset.empty_union, Finset.empty_union]
    rw [hinter₃, hS₃_card]

/-- General `(3, 3, 4)` obstruction theorem: for EVERY `(3, 3, 4)` partition `(𝒢₁, 𝒢₂, 𝒢₃)` of
`baseBlocks`, there exists `S ∈ groundSet.powersetCard 6` with balanced `(2, 2, 2)` distribution
(hence no group meets `S` in `3` elements) such that EVERY family `ℱ` whose blocks each lie
wholly within one of the three groups meets `S` in at most `2` elements per block and therefore
fails to be a triple-intersecting family. -/
theorem obstruction_of_three_three_four_partition
    {𝒢₁ 𝒢₂ 𝒢₃ : Finset (Finset ℕ)}
    (h₁₂ : Disjoint 𝒢₁ 𝒢₂) (h₁₃ : Disjoint 𝒢₁ 𝒢₃) (h₂₃ : Disjoint 𝒢₂ 𝒢₃)
    (hun : 𝒢₁ ∪ 𝒢₂ ∪ 𝒢₃ = baseBlocks)
    (hc₁ : #𝒢₁ = 3) (hc₂ : #𝒢₂ = 3) (hc₃ : #𝒢₃ = 4) :
    ∃ S ∈ groundSet.powersetCard 6,
      #(S ∩ 𝒢₁.biUnion id) = 2 ∧ #(S ∩ 𝒢₂.biUnion id) = 2 ∧ #(S ∩ 𝒢₃.biUnion id) = 2 ∧
      #(S ∩ 𝒢₁.biUnion id) < 3 ∧ #(S ∩ 𝒢₂.biUnion id) < 3 ∧ #(S ∩ 𝒢₃.biUnion id) < 3 ∧
      ∀ ℱ : Finset (Finset ℕ),
        (∀ B ∈ ℱ, B ⊆ 𝒢₁.biUnion id ∨ B ⊆ 𝒢₂.biUnion id ∨ B ⊆ 𝒢₃.biUnion id) →
          (∀ B ∈ ℱ, #(S ∩ B) ≤ 2) ∧ (¬ ∃ B ∈ ℱ, 3 ≤ #(S ∩ B)) ∧
            ¬ IsTripleIntersectingFamily ℱ := by
  obtain ⟨S, hS_mem, hS₁, hS₂, hS₃⟩ :=
    exists_balanced_sixSubset_of_three_three_four_partition h₁₂ h₁₃ h₂₃ hun hc₁ hc₂ hc₃
  refine ⟨S, hS_mem, hS₁, hS₂, hS₃, by omega, by omega, by omega, fun ℱ hℱ_within ↦ ?_⟩
  have hle : ∀ B ∈ ℱ, #(S ∩ B) ≤ 2 := by
    intro B hB
    rcases hℱ_within B hB with hB₁ | hB₂ | hB₃
    · exact (Finset.card_le_card (Finset.inter_subset_inter_left hB₁)).trans_eq hS₁
    · exact (Finset.card_le_card (Finset.inter_subset_inter_left hB₂)).trans_eq hS₂
    · exact (Finset.card_le_card (Finset.inter_subset_inter_left hB₃)).trans_eq hS₃
  refine ⟨hle, fun ⟨B, hB, hge⟩ ↦ by have := hle B hB; omega, fun hcov ↦ ?_⟩
  obtain ⟨B, hB, hge⟩ := (isTripleIntersectingFamily_iff.mp hcov).2 S hS_mem
  have := hle B hB
  omega

/-- Specialization of the `(3, 3, 4)` obstruction to pair-triple recombination within groups: for
EVERY `(3, 3, 4)` partition `(𝒢₁, 𝒢₂, 𝒢₃)` of `baseBlocks` and ANY internal pair partitions
`𝒫₁, 𝒫₂, 𝒫₃` of the three groups, the `388`-block `6`-uniform family
`Finset.pairTriples 𝒫₁ ∪ Finset.pairTriples 𝒫₂ ∪ Finset.pairTriples 𝒫₃` is NOT triple-intersecting,
and a single balanced `6`-subset `S` fails to triple-intersect every block of it. -/
theorem not_isTripleIntersectingFamily_pairTriples_of_three_three_four_partition
    {𝒢₁ 𝒢₂ 𝒢₃ : Finset (Finset ℕ)}
    (h₁₂ : Disjoint 𝒢₁ 𝒢₂) (h₁₃ : Disjoint 𝒢₁ 𝒢₃) (h₂₃ : Disjoint 𝒢₂ 𝒢₃)
    (hun : 𝒢₁ ∪ 𝒢₂ ∪ 𝒢₃ = baseBlocks)
    (hc₁ : #𝒢₁ = 3) (hc₂ : #𝒢₂ = 3) (hc₃ : #𝒢₃ = 4)
    {𝒫₁ 𝒫₂ 𝒫₃ : Finset (Finset ℕ)}
    (hP₁_pair : ∀ Q ∈ 𝒫₁, #Q = 2) (hP₁_pw : (𝒫₁ : Set (Finset ℕ)).PairwiseDisjoint id)
    (hP₁_cov : 𝒫₁.biUnion id = 𝒢₁.biUnion id)
    (hP₂_pair : ∀ Q ∈ 𝒫₂, #Q = 2) (hP₂_pw : (𝒫₂ : Set (Finset ℕ)).PairwiseDisjoint id)
    (hP₂_cov : 𝒫₂.biUnion id = 𝒢₂.biUnion id)
    (hP₃_pair : ∀ Q ∈ 𝒫₃, #Q = 2) (hP₃_pw : (𝒫₃ : Set (Finset ℕ)).PairwiseDisjoint id)
    (hP₃_cov : 𝒫₃.biUnion id = 𝒢₃.biUnion id) :
    let ℱ := Finset.pairTriples 𝒫₁ ∪ Finset.pairTriples 𝒫₂ ∪ Finset.pairTriples 𝒫₃
    ℱ ⊆ groundSet.powersetCard 6 ∧ #ℱ = 388 ∧ ¬ IsTripleIntersectingFamily ℱ ∧
      ∃ S ∈ groundSet.powersetCard 6,
        #(S ∩ 𝒢₁.biUnion id) = 2 ∧ #(S ∩ 𝒢₂.biUnion id) = 2 ∧ #(S ∩ 𝒢₃.biUnion id) = 2 ∧
        ∀ B ∈ ℱ, #(S ∩ B) ≤ 2 := by
  intro ℱ
  have hsub₁ : 𝒢₁ ⊆ baseBlocks := hun ▸ Finset.subset_union_left.trans Finset.subset_union_left
  have hsub₂ : 𝒢₂ ⊆ baseBlocks := hun ▸ Finset.subset_union_right.trans Finset.subset_union_left
  have hsub₃ : 𝒢₃ ⊆ baseBlocks := hun ▸ Finset.subset_union_right
  have hU₁_sub : 𝒢₁.biUnion id ⊆ groundSet := by
    rw [← biUnion_baseBlocks]
    exact Finset.biUnion_subset_biUnion_of_subset_left id hsub₁
  have hU₂_sub : 𝒢₂.biUnion id ⊆ groundSet := by
    rw [← biUnion_baseBlocks]
    exact Finset.biUnion_subset_biUnion_of_subset_left id hsub₂
  have hU₃_sub : 𝒢₃.biUnion id ⊆ groundSet := by
    rw [← biUnion_baseBlocks]
    exact Finset.biUnion_subset_biUnion_of_subset_left id hsub₃
  have hT₁_sub : Finset.pairTriples 𝒫₁ ⊆ (𝒢₁.biUnion id).powersetCard 6 :=
    Finset.pairTriples_subset_powersetCard
      (fun Q hQ ↦ ⟨hP₁_cov ▸ Finset.subset_biUnion_of_mem id hQ, hP₁_pair Q hQ⟩) hP₁_pw
  have hT₂_sub : Finset.pairTriples 𝒫₂ ⊆ (𝒢₂.biUnion id).powersetCard 6 :=
    Finset.pairTriples_subset_powersetCard
      (fun Q hQ ↦ ⟨hP₂_cov ▸ Finset.subset_biUnion_of_mem id hQ, hP₂_pair Q hQ⟩) hP₂_pw
  have hT₃_sub : Finset.pairTriples 𝒫₃ ⊆ (𝒢₃.biUnion id).powersetCard 6 :=
    Finset.pairTriples_subset_powersetCard
      (fun Q hQ ↦ ⟨hP₃_cov ▸ Finset.subset_biUnion_of_mem id hQ, hP₃_pair Q hQ⟩) hP₃_pw
  have hℱ_sub : ℱ ⊆ groundSet.powersetCard 6 :=
    Finset.union_subset
      (Finset.union_subset
        (hT₁_sub.trans (Finset.powersetCard_mono hU₁_sub))
        (hT₂_sub.trans (Finset.powersetCard_mono hU₂_sub)))
      (hT₃_sub.trans (Finset.powersetCard_mono hU₃_sub))
  have card_part : ∀ {U : Finset ℕ} {P : Finset (Finset ℕ)},
      (∀ Q ∈ P, #Q = 2) → (P : Set (Finset ℕ)).PairwiseDisjoint id → P.biUnion id = U →
      #U = #P * 2 := by
    intro U P hp hpw hcov
    rw [← hcov, Finset.card_biUnion hpw]
    calc
      ∑ Q ∈ P, #Q = ∑ _Q ∈ P, 2 := Finset.sum_congr rfl fun Q hQ ↦ hp Q hQ
      _ = #P * 2 := by rw [Finset.sum_const, smul_eq_mul]
  have hP₁_card : #𝒫₁ = 9 := by
    have hU := card_part hP₁_pair hP₁_pw hP₁_cov
    rw [card_biUnion_baseBlocks_sub hsub₁, hc₁] at hU
    omega
  have hP₂_card : #𝒫₂ = 9 := by
    have hU := card_part hP₂_pair hP₂_pw hP₂_cov
    rw [card_biUnion_baseBlocks_sub hsub₂, hc₂] at hU
    omega
  have hP₃_card : #𝒫₃ = 12 := by
    have hU := card_part hP₃_pair hP₃_pw hP₃_cov
    rw [card_biUnion_baseBlocks_sub hsub₃, hc₃] at hU
    omega
  have hU₁₂ : Disjoint (𝒢₁.biUnion id) (𝒢₂.biUnion id) :=
    disjoint_biUnion_of_disjoint_baseBlocks h₁₂ hsub₁ hsub₂
  have hU₁₃ : Disjoint (𝒢₁.biUnion id) (𝒢₃.biUnion id) :=
    disjoint_biUnion_of_disjoint_baseBlocks h₁₃ hsub₁ hsub₃
  have hU₂₃ : Disjoint (𝒢₂.biUnion id) (𝒢₃.biUnion id) :=
    disjoint_biUnion_of_disjoint_baseBlocks h₂₃ hsub₂ hsub₃
  have disj_triples : ∀ {A B : Finset ℕ} {𝒯₁ 𝒯₂ : Finset (Finset ℕ)},
      Disjoint A B → 𝒯₁ ⊆ A.powersetCard 6 → 𝒯₂ ⊆ B.powersetCard 6 → Disjoint 𝒯₁ 𝒯₂ := by
    intro A B 𝒯₁ 𝒯₂ hAB h₁ h₂
    refine Finset.disjoint_left.mpr fun X hX₁ hX₂ ↦ ?_
    obtain ⟨hXA, hX6⟩ := Finset.mem_powersetCard.mp (h₁ hX₁)
    obtain ⟨hXB, _⟩ := Finset.mem_powersetCard.mp (h₂ hX₂)
    have hemp : X = ∅ := Finset.subset_empty.mp fun x hx ↦
      (Finset.disjoint_left.mp hAB (hXA hx) (hXB hx)).elim
    rw [hemp, Finset.card_empty] at hX6
    omega
  have hT₁₂ : Disjoint (Finset.pairTriples 𝒫₁) (Finset.pairTriples 𝒫₂) :=
    disj_triples hU₁₂ hT₁_sub hT₂_sub
  have hT₁₃ : Disjoint (Finset.pairTriples 𝒫₁) (Finset.pairTriples 𝒫₃) :=
    disj_triples hU₁₃ hT₁_sub hT₃_sub
  have hT₂₃ : Disjoint (Finset.pairTriples 𝒫₂) (Finset.pairTriples 𝒫₃) :=
    disj_triples hU₂₃ hT₂_sub hT₃_sub
  have hℱ_card : #ℱ = 388 := by
    dsimp only [ℱ]
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hT₁₃, hT₂₃⟩),
      Finset.card_union_of_disjoint hT₁₂,
      Finset.card_pairTriples_eq hP₁_pair hP₁_pw,
      Finset.card_pairTriples_eq hP₂_pair hP₂_pw,
      Finset.card_pairTriples_eq hP₃_pair hP₃_pw,
      hP₁_card, hP₂_card, hP₃_card]
    have h9 : Nat.choose 9 3 = 84 := by decide
    have h12 : Nat.choose 12 3 = 220 := by decide
    rw [h9, h12]
  obtain ⟨S, hS_mem, hS₁, hS₂, hS₃, _, _, _, hobs⟩ :=
    obstruction_of_three_three_four_partition h₁₂ h₁₃ h₂₃ hun hc₁ hc₂ hc₃
  have hwithin : ∀ B ∈ ℱ, B ⊆ 𝒢₁.biUnion id ∨ B ⊆ 𝒢₂.biUnion id ∨ B ⊆ 𝒢₃.biUnion id := by
    intro B hB
    simp only [ℱ, Finset.mem_union] at hB
    rcases hB with (hB₁ | hB₂) | hB₃
    · exact Or.inl (Finset.mem_powersetCard.mp (hT₁_sub hB₁)).1
    · exact Or.inr (Or.inl (Finset.mem_powersetCard.mp (hT₂_sub hB₂)).1)
    · exact Or.inr (Or.inr (Finset.mem_powersetCard.mp (hT₃_sub hB₃)).1)
  obtain ⟨hle, _, hnot⟩ := hobs ℱ hwithin
  exact ⟨hℱ_sub, hℱ_card, hnot, S, hS_mem, hS₁, hS₂, hS₃, hle⟩

/-- Concrete canonical `(3, 3, 4)` partition and balanced obstruction witness on
`𝒢₁ = (Finset.Icc 1 3).image baseBlock`, `𝒢₂ = (Finset.Icc 4 6).image baseBlock`,
`𝒢₃ = (Finset.Icc 7 10).image baseBlock`, and `S = {1, 2, 19, 20, 37, 38}`. -/
theorem canonical_three_three_four_obstruction :
    let 𝒢₁ := (Finset.Icc 1 3).image baseBlock
    let 𝒢₂ := (Finset.Icc 4 6).image baseBlock
    let 𝒢₃ := (Finset.Icc 7 10).image baseBlock
    let S : Finset ℕ := {1, 2, 19, 20, 37, 38}
    Disjoint 𝒢₁ 𝒢₂ ∧ Disjoint 𝒢₁ 𝒢₃ ∧ Disjoint 𝒢₂ 𝒢₃ ∧
      𝒢₁ ∪ 𝒢₂ ∪ 𝒢₃ = baseBlocks ∧ #𝒢₁ = 3 ∧ #𝒢₂ = 3 ∧ #𝒢₃ = 4 ∧
      S ∈ groundSet.powersetCard 6 ∧
      #(S ∩ 𝒢₁.biUnion id) = 2 ∧
      #(S ∩ 𝒢₂.biUnion id) = 2 ∧
      #(S ∩ 𝒢₃.biUnion id) = 2 ∧
      ∀ ℱ : Finset (Finset ℕ),
        (∀ B ∈ ℱ, B ⊆ 𝒢₁.biUnion id ∨ B ⊆ 𝒢₂.biUnion id ∨ B ⊆ 𝒢₃.biUnion id) →
          (∀ B ∈ ℱ, #(S ∩ B) ≤ 2) ∧ ¬ IsTripleIntersectingFamily ℱ := by
  intro 𝒢₁ 𝒢₂ 𝒢₃ S
  have hdisj : ∀ a b c d : ℕ, 1 ≤ a → b < c →
      Disjoint ((Finset.Icc a b).image baseBlock) ((Finset.Icc c d).image baseBlock) := by
    intro a b c d ha hbc
    refine Finset.disjoint_left.mpr fun G hG₁ hG₂ ↦ ?_
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hG₁
    obtain ⟨n, hn, heq⟩ := Finset.mem_image.mp hG₂
    simp only [Finset.mem_Icc] at hm hn
    have hmem : 6 * m ∈ baseBlock m := by
      simp only [baseBlock_def, Finset.mem_Icc]
      omega
    exact Finset.disjoint_left.mp (disjoint_baseBlock (by omega) (by omega) (by omega)) hmem
      (heq ▸ hmem)
  have h₁₂ : Disjoint 𝒢₁ 𝒢₂ := hdisj 1 3 4 6 (by omega) (by omega)
  have h₁₃ : Disjoint 𝒢₁ 𝒢₃ := hdisj 1 3 7 10 (by omega) (by omega)
  have h₂₃ : Disjoint 𝒢₂ 𝒢₃ := hdisj 4 6 7 10 (by omega) (by omega)
  have hun : 𝒢₁ ∪ 𝒢₂ ∪ 𝒢₃ = baseBlocks := by
    dsimp only [𝒢₁, 𝒢₂, 𝒢₃]
    rw [baseBlocks_def, ← Finset.image_union, ← Finset.image_union]
    congr 1
  have hc₁ : #𝒢₁ = 3 := by
    dsimp only [𝒢₁]
    rw [Finset.card_image_of_injOn (baseBlock_injOn_Icc_one_ten.mono fun m hm ↦ by
      simp only [Finset.mem_coe, Finset.mem_Icc] at hm ⊢; omega), Nat.card_Icc]
  have hc₂ : #𝒢₂ = 3 := by
    dsimp only [𝒢₂]
    rw [Finset.card_image_of_injOn (baseBlock_injOn_Icc_one_ten.mono fun m hm ↦ by
      simp only [Finset.mem_coe, Finset.mem_Icc] at hm ⊢; omega), Nat.card_Icc]
  have hc₃ : #𝒢₃ = 4 := by
    dsimp only [𝒢₃]
    rw [Finset.card_image_of_injOn (baseBlock_injOn_Icc_one_ten.mono fun m hm ↦ by
      simp only [Finset.mem_coe, Finset.mem_Icc] at hm ⊢; omega), Nat.card_Icc]
  have hS_sub : S ⊆ groundSet := by
    intro x hx
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [mem_groundSet]
    omega
  have hS_card : #S = 6 := by decide
  have hS_mem : S ∈ groundSet.powersetCard 6 := Finset.mem_powersetCard.mpr ⟨hS_sub, hS_card⟩
  have hU₁ : 𝒢₁.biUnion id = Finset.Icc 1 18 := biUnion_image_baseBlock_Icc (by omega)
  have hU₂ : 𝒢₂.biUnion id = Finset.Icc 19 36 := biUnion_image_baseBlock_Icc (by omega)
  have hU₃ : 𝒢₃.biUnion id = Finset.Icc 37 60 := biUnion_image_baseBlock_Icc (by omega)
  have hS₁ : #(S ∩ 𝒢₁.biUnion id) = 2 := by rw [hU₁]; decide
  have hS₂ : #(S ∩ 𝒢₂.biUnion id) = 2 := by rw [hU₂]; decide
  have hS₃ : #(S ∩ 𝒢₃.biUnion id) = 2 := by rw [hU₃]; decide
  refine ⟨h₁₂, h₁₃, h₂₃, hun, hc₁, hc₂, hc₃, hS_mem, hS₁, hS₂, hS₃, fun ℱ hℱ ↦ ?_⟩
  have hle : ∀ B ∈ ℱ, #(S ∩ B) ≤ 2 := by
    intro B hB
    rcases hℱ B hB with hB₁ | hB₂ | hB₃
    · exact (Finset.card_le_card (Finset.inter_subset_inter_left hB₁)).trans_eq hS₁
    · exact (Finset.card_le_card (Finset.inter_subset_inter_left hB₂)).trans_eq hS₂
    · exact (Finset.card_le_card (Finset.inter_subset_inter_left hB₃)).trans_eq hS₃
  refine ⟨hle, fun hcov ↦ ?_⟩
  obtain ⟨B, hB, hge⟩ := (isTripleIntersectingFamily_iff.mp hcov).2 S hS_mem
  have := hle B hB
  omega

private lemma biUnion_image_pairA_Icc {a b : ℕ} (ha : 1 ≤ a) :
    ((Finset.Icc a b).image pairA).biUnion id = Finset.Icc (2 * a - 1) (2 * b) := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_Icc, id_eq]
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, hx⟩
    simp only [pairA_def, Finset.mem_insert, Finset.mem_singleton] at hx
    omega
  · rintro ⟨hx1, hx2⟩
    refine ⟨pairA ((x + 1) / 2), ⟨(x + 1) / 2, ⟨by omega, by omega⟩, rfl⟩, ?_⟩
    simp only [pairA_def, Finset.mem_insert, Finset.mem_singleton]
    omega

private lemma biUnion_image_pairC_Icc {a b : ℕ} (ha : 1 ≤ a) :
    ((Finset.Icc a b).image pairC).biUnion id = Finset.Icc (30 + 2 * a - 1) (30 + 2 * b) := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_Icc, id_eq]
  constructor
  · rintro ⟨_, ⟨j, hj, rfl⟩, hx⟩
    simp only [pairC_def, Finset.mem_insert, Finset.mem_singleton] at hx
    omega
  · rintro ⟨hx1, hx2⟩
    refine ⟨pairC ((x - 29) / 2), ⟨(x - 29) / 2, ⟨by omega, by omega⟩, rfl⟩, ?_⟩
    simp only [pairC_def, Finset.mem_insert, Finset.mem_singleton]
    omega

/-- Concrete non-vacuity witness for pair-triple recombination on the canonical `(3, 3, 4)`
partition: partitioning the three groups `{1..18}`, `{19..36}`, `{37..60}` into `9`, `9`, and `12`
pairs yields a `388`-block `6`-uniform family failing `IsTripleIntersectingFamily`. -/
theorem canonical_three_three_four_pairTriples_obstruction :
    let 𝒫₁ := (Finset.Icc 1 9).image pairA
    let 𝒫₂ := (Finset.Icc 10 15).image pairA ∪ (Finset.Icc 1 3).image pairC
    let 𝒫₃ := (Finset.Icc 4 15).image pairC
    let ℱ := Finset.pairTriples 𝒫₁ ∪ Finset.pairTriples 𝒫₂ ∪ Finset.pairTriples 𝒫₃
    ℱ ⊆ groundSet.powersetCard 6 ∧ #ℱ = 388 ∧ ¬ IsTripleIntersectingFamily ℱ := by
  intro 𝒫₁ 𝒫₂ 𝒫₃ ℱ
  let 𝒢₁ := (Finset.Icc 1 3).image baseBlock
  let 𝒢₂ := (Finset.Icc 4 6).image baseBlock
  let 𝒢₃ := (Finset.Icc 7 10).image baseBlock
  obtain ⟨h₁₂, h₁₃, h₂₃, hun, hc₁, hc₂, hc₃, _⟩ := canonical_three_three_four_obstruction
  have hU₁ : 𝒢₁.biUnion id = Finset.Icc 1 18 := biUnion_image_baseBlock_Icc (by omega)
  have hU₂ : 𝒢₂.biUnion id = Finset.Icc 19 36 := biUnion_image_baseBlock_Icc (by omega)
  have hU₃ : 𝒢₃.biUnion id = Finset.Icc 37 60 := biUnion_image_baseBlock_Icc (by omega)
  have hP₁_pair : ∀ Q ∈ 𝒫₁, #Q = 2 := by
    intro Q hQ
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hQ
    exact card_pairA (Finset.mem_Icc.mp hi).1
  have hP₁_pw : (𝒫₁ : Set (Finset ℕ)).PairwiseDisjoint id := by
    intro P hP Q hQ hPQ
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hQ
    exact disjoint_pairA (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hj).1
      (fun h ↦ hPQ (congrArg pairA h))
  have hP₁_cov : 𝒫₁.biUnion id = 𝒢₁.biUnion id := by
    rw [hU₁]
    exact biUnion_image_pairA_Icc (by omega)
  have hP₂_pair : ∀ Q ∈ 𝒫₂, #Q = 2 := by
    intro Q hQ
    simp only [𝒫₂, Finset.mem_union, Finset.mem_image, Finset.mem_Icc] at hQ
    rcases hQ with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
    · exact card_pairA (by omega)
    · exact card_pairC (by omega)
  have hP₂_pw : (𝒫₂ : Set (Finset ℕ)).PairwiseDisjoint id := by
    intro P hP Q hQ hPQ
    simp only [𝒫₂, Finset.mem_coe, Finset.mem_union, Finset.mem_image, Finset.mem_Icc] at hP hQ
    rcases hP with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;> rcases hQ with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
    · exact disjoint_pairA (by omega) (by omega) (fun h ↦ hPQ (congrArg pairA h))
    · exact disjoint_halfA_halfC.mono
        (pairA_subset_halfA (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
        (pairC_subset_halfC (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
    · exact disjoint_halfA_halfC.symm.mono
        (pairC_subset_halfC (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
        (pairA_subset_halfA (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
    · exact disjoint_pairC (by omega) (by omega) (fun h ↦ hPQ (congrArg pairC h))
  have hP₂_cov : 𝒫₂.biUnion id = 𝒢₂.biUnion id := by
    have hun₂ : 𝒫₂.biUnion id =
        ((Finset.Icc 10 15).image pairA).biUnion id ∪
          ((Finset.Icc 1 3).image pairC).biUnion id := by
      ext x
      simp only [𝒫₂, Finset.mem_biUnion, Finset.mem_union]
      exact ⟨fun ⟨Q, hQ, hx⟩ ↦ hQ.elim (fun h ↦ Or.inl ⟨Q, h, hx⟩) (fun h ↦ Or.inr ⟨Q, h, hx⟩),
        fun h ↦ h.elim (fun ⟨Q, h, hx⟩ ↦ ⟨Q, Or.inl h, hx⟩) (fun ⟨Q, h, hx⟩ ↦ ⟨Q, Or.inr h, hx⟩)⟩
    rw [hun₂, hU₂, biUnion_image_pairA_Icc (by omega), biUnion_image_pairC_Icc (by omega)]
    ext x
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  have hP₃_pair : ∀ Q ∈ 𝒫₃, #Q = 2 := by
    intro Q hQ
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hQ
    simp only [Finset.mem_Icc] at hj
    exact card_pairC (by omega)
  have hP₃_pw : (𝒫₃ : Set (Finset ℕ)).PairwiseDisjoint id := by
    intro P hP Q hQ hPQ
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hQ
    simp only [Finset.mem_Icc] at hi hj
    exact disjoint_pairC (by omega) (by omega) (fun h ↦ hPQ (congrArg pairC h))
  have hP₃_cov : 𝒫₃.biUnion id = 𝒢₃.biUnion id := by
    rw [hU₃]
    exact biUnion_image_pairC_Icc (by omega)
  obtain ⟨hsub, hcard, hnot, _⟩ :=
    not_isTripleIntersectingFamily_pairTriples_of_three_three_four_partition
      h₁₂ h₁₃ h₂₃ hun hc₁ hc₂ hc₃ hP₁_pair hP₁_pw hP₁_cov hP₂_pair hP₂_pw hP₂_cov
      hP₃_pair hP₃_pw hP₃_cov
  exact ⟨hsub, hcard, hnot⟩

end Papers.arxiv_2601_06179
