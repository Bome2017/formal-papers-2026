module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Florath, "A Lean-Certified Proof of
   $K_8(4, 2) = 23$", arXiv:2606.16688 (v1), https://arxiv.org/abs/2606.16688v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_16688.BinaryStrengthTwo
public import Papers.arxiv_2606_16688.ProfileClassifier
public import Papers.arxiv_2606_16688.UpperBound

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.EquivFin

/-!
# Common Block Contradiction and Exact Value $K_8(4, 2) = 23$

This module completes the lower-bound contradiction for hypothetical 22-word octonary radius-two
covering codes of length four and combines the matching lower and upper bounds to determine
$K_8(4, 2) = 23$ under standard Lean axioms.

Given a common `3+3+2` block system `A` for the missing-pair graphs `missingPairGraph C`, the
code `C` partitions into three disjoint block components `blockComponent C A r` (`r : Fin 3`), each
realizing every same-block pair `A i r × A j r` (`i < j`). When `C.card ≤ 22`, the two
three-symbol components (`r = 0, 1`) each contain at least `9` codewords, forcing the two-symbol
component `blockComponent C A 2` to have cardinality at most `4`. Pulling `blockComponent C A 2`
back along coordinatewise bijections `Fin 2 ≃ A i 2` yields a length-`4` binary strength-two array
with at most `4` rows, contradicting `no_binary_four_column_strength_two_at_most_four_rows`.

## Main declarations
* `Papers.arxiv_2606_16688.blockComponent`, `Papers.arxiv_2606_16688.blockComponent_def`,
  `Papers.arxiv_2606_16688.mem_blockComponent`, `Papers.arxiv_2606_16688.blockComponent_subset`:
  the `r`-th block component `C⁽ʳ⁾` of `C` with respect to `A` and its membership API.
* `Papers.arxiv_2606_16688.disjoint_blockComponent`,
  `Papers.arxiv_2606_16688.exists_mem_blockComponent_of_hasCommonThreeThreeTwoBlocks`,
  `Papers.arxiv_2606_16688.sum_card_blockComponent_eq`: partition of `C` into its three block
  components.
* `Papers.arxiv_2606_16688.exists_mem_blockComponent_pair_eq`,
  `Papers.arxiv_2606_16688.nine_le_card_blockComponent`,
  `Papers.arxiv_2606_16688.card_blockComponent_two_le_four`: full same-block pair realization
  and component cardinality bounds (`9 ≤ |C⁽⁰⁾|, |C⁽¹⁾|` and `|C⁽²⁾| ≤ 4` for `|C| ≤ 22`).
* `Papers.arxiv_2606_16688.not_card_le_twenty_two_of_hasCommonThreeThreeTwoBlocks`:
  common-block contradiction via pullback to a binary strength-two array of length `4`.
* `Papers.arxiv_2606_16688.not_card_le_twenty_two_of_cover`,
  `Papers.arxiv_2606_16688.twenty_three_le_card_of_cover_eight_four_two`,
  `Papers.arxiv_2606_16688.twenty_three_le_minCoveringCard_eight_four_two`: exact lower bound
  `23 ≤ TauCeti.minCoveringCard 8 4 2`.
* `Papers.arxiv_2606_16688.minCoveringCard_eight_four_two`: exact covering number
  `TauCeti.minCoveringCard 8 4 2 = 23`.

## Source correspondence
* `K8_4_2_exact23_draft.tex` (`arXiv:2606.16688v1`):
  * `\label{subsec:common-block-contradiction}`: `blockComponent`, `disjoint_blockComponent`,
    `exists_mem_blockComponent_of_hasCommonThreeThreeTwoBlocks`, `sum_card_blockComponent_eq`,
    `exists_mem_blockComponent_pair_eq`, `nine_le_card_blockComponent`,
    `card_blockComponent_two_le_four`.
  * `\label{prop:block-contradiction}`:
    `not_card_le_twenty_two_of_hasCommonThreeThreeTwoBlocks`.
  * `\label{thm:k842-lower}`: `not_card_le_twenty_two_of_cover`,
    `twenty_three_le_card_of_cover_eight_four_two`,
    `twenty_three_le_minCoveringCard_eight_four_two`.
  * Introduction ($K_8(4, 2) = 23$): `minCoveringCard_eight_four_two`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2606_16688

section BlockComponents

/-- The `r`-th block component `C⁽ʳ⁾` of `C : Finset (Fin 4 → Fin 8)` relative to a family of
coordinate partitions `A : Fin 4 → Fin 3 → Finset (Fin 8)`: all codewords `c ∈ C` with
`c i ∈ A i r` for every coordinate `i : Fin 4`. -/
def blockComponent (C : Finset (Fin 4 → Fin 8)) (A : Fin 4 → Fin 3 → Finset (Fin 8))
    (r : Fin 3) : Finset (Fin 4 → Fin 8) :=
  C.filter fun c ↦ ∀ i : Fin 4, c i ∈ A i r

/-- Definitional unfolding lemma for `blockComponent`. -/
theorem blockComponent_def (C : Finset (Fin 4 → Fin 8)) (A : Fin 4 → Fin 3 → Finset (Fin 8))
    (r : Fin 3) :
    blockComponent C A r = C.filter fun c ↦ ∀ i : Fin 4, c i ∈ A i r := by
  rfl

/-- Membership characterization for `blockComponent`. -/
@[simp, grind =]
theorem mem_blockComponent {C : Finset (Fin 4 → Fin 8)}
    {A : Fin 4 → Fin 3 → Finset (Fin 8)} {r : Fin 3} {c : Fin 4 → Fin 8} :
    c ∈ blockComponent C A r ↔ c ∈ C ∧ ∀ i : Fin 4, c i ∈ A i r := by
  simp [blockComponent_def]

/-- Every codeword in `blockComponent C A r` belongs to `C`. -/
theorem blockComponent_subset (C : Finset (Fin 4 → Fin 8))
    (A : Fin 4 → Fin 3 → Finset (Fin 8)) (r : Fin 3) :
    blockComponent C A r ⊆ C :=
  Finset.filter_subset _ C

private lemma eq_of_mem_threeThreeTwoBlock {B : Fin 3 → Finset (Fin 8)}
    (hB : IsThreeThreeTwoBlockPartition B) {r s : Fin 3} {u : Fin 8}
    (hr : u ∈ B r) (hs : u ∈ B s) : r = s := by
  by_contra hrs
  have hdisj := (isThreeThreeTwoBlockPartition_iff.mp hB).1 (Set.mem_univ r) (Set.mem_univ s) hrs
  exact Finset.disjoint_left.mp hdisj hr hs

private lemma exists_mem_threeThreeTwoBlock {B : Fin 3 → Finset (Fin 8)}
    (hB : IsThreeThreeTwoBlockPartition B) (u : Fin 8) :
    ∃ r : Fin 3, u ∈ B r := by
  have huniv : u ∈ Finset.univ.biUnion B := by
    rw [(isThreeThreeTwoBlockPartition_iff.mp hB).2.1]
    exact Finset.mem_univ u
  rcases Finset.mem_biUnion.mp huniv with ⟨r, _, hr⟩
  exact ⟨r, hr⟩

/-- Distinct block components `blockComponent C A r` and `blockComponent C A s` (`r ≠ s`) are
disjoint whenever each coordinate `A i` is a `3+3+2` block partition. -/
theorem disjoint_blockComponent {C : Finset (Fin 4 → Fin 8)}
    {A : Fin 4 → Fin 3 → Finset (Fin 8)}
    (hA : ∀ i : Fin 4, IsThreeThreeTwoBlockPartition (A i)) {r s : Fin 3} (hrs : r ≠ s) :
    Disjoint (blockComponent C A r) (blockComponent C A s) := by
  rw [Finset.disjoint_left]
  intro c hcr hcs
  rw [mem_blockComponent] at hcr hcs
  exact hrs (eq_of_mem_threeThreeTwoBlock (hA 0) (hcr.2 0) (hcs.2 0))

/-- When `missingPairGraph C` admits a common `3+3+2` block system `A`, every codeword `c ∈ C`
lies in `blockComponent C A r` for some block index `r : Fin 3`. -/
theorem exists_mem_blockComponent_of_hasCommonThreeThreeTwoBlocks
    {C : Finset (Fin 4 → Fin 8)} {A : Fin 4 → Fin 3 → Finset (Fin 8)}
    (hA : HasCommonThreeThreeTwoBlocks (missingPairGraph C) A)
    {c : Fin 4 → Fin 8} (hc : c ∈ C) :
    ∃ r : Fin 3, c ∈ blockComponent C A r := by
  rw [hasCommonThreeThreeTwoBlocks_iff] at hA
  obtain ⟨r, hr⟩ := exists_mem_threeThreeTwoBlock (hA.1 0) (c 0)
  refine ⟨r, mem_blockComponent.mpr ⟨hc, fun i ↦ ?_⟩⟩
  by_cases hi : i = 0
  · simpa [hi] using hr
  · have h0i : (0 : Fin 4) < i := Fin.pos_iff_ne_zero.mpr hi
    obtain ⟨s, hs⟩ := exists_mem_threeThreeTwoBlock (hA.1 i) (c i)
    have hrs : r = s := by
      by_contra hne
      have hmiss : (c 0, c i) ∈ missingPairGraph C 0 i :=
        (isCrossBlockEdge_iff.mp (hA.2 0 i h0i) (c 0) (c i)).mpr ⟨r, s, hne, hr, hs⟩
      exact (mem_missingPairGraph.mp hmiss) ⟨c, hc, rfl, rfl⟩
    exact hrs ▸ hs

/-- When `missingPairGraph C` admits a common `3+3+2` block system `A`, the cardinalities of the
three block components sum to `C.card`. -/
theorem sum_card_blockComponent_eq {C : Finset (Fin 4 → Fin 8)}
    {A : Fin 4 → Fin 3 → Finset (Fin 8)}
    (hA : HasCommonThreeThreeTwoBlocks (missingPairGraph C) A) :
    ∑ r : Fin 3, (blockComponent C A r).card = C.card := by
  have hdisj :
      (↑(Finset.univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint (blockComponent C A) := by
    intro r _ s _ hrs
    exact disjoint_blockComponent (hasCommonThreeThreeTwoBlocks_iff.mp hA).1 hrs
  have hunion : Finset.univ.biUnion (blockComponent C A) = C := by
    ext c
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨r, hr⟩
      exact (mem_blockComponent.mp hr).1
    · intro hc
      exact exists_mem_blockComponent_of_hasCommonThreeThreeTwoBlocks hA hc
  rw [← Finset.card_biUnion hdisj, hunion]

/-- Every same-block pair `(u, v) ∈ A i r × A j r` (`i < j`) is realized by some codeword in
`blockComponent C A r`. -/
theorem exists_mem_blockComponent_pair_eq {C : Finset (Fin 4 → Fin 8)}
    {A : Fin 4 → Fin 3 → Finset (Fin 8)}
    (hA : HasCommonThreeThreeTwoBlocks (missingPairGraph C) A) (r : Fin 3) {i j : Fin 4}
    (hij : i < j) {u v : Fin 8} (hu : u ∈ A i r) (hv : v ∈ A j r) :
    ∃ e ∈ blockComponent C A r, e i = u ∧ e j = v := by
  have hA_unfold := hasCommonThreeThreeTwoBlocks_iff.mp hA
  have hnot_miss : (u, v) ∉ missingPairGraph C i j := by
    intro hmiss
    obtain ⟨r', s', hrs', hu', hv'⟩ :=
      (isCrossBlockEdge_iff.mp (hA_unfold.2 i j hij) u v).mp hmiss
    have hrr' : r = r' := eq_of_mem_threeThreeTwoBlock (hA_unfold.1 i) hu hu'
    have hrs'2 : r = s' := eq_of_mem_threeThreeTwoBlock (hA_unfold.1 j) hv hv'
    exact hrs' (hrr'.symm.trans hrs'2)
  rw [mem_missingPairGraph] at hnot_miss
  push Not at hnot_miss
  obtain ⟨e, heC, hei, hej⟩ := hnot_miss
  obtain ⟨s, hes⟩ := exists_mem_blockComponent_of_hasCommonThreeThreeTwoBlocks hA heC
  have hes_mem := (mem_blockComponent.mp hes).2 i
  rw [hei] at hes_mem
  have hrs : r = s := eq_of_mem_threeThreeTwoBlock (hA_unfold.1 i) hu hes_mem
  exact ⟨e, hrs ▸ hes, hei, hej⟩

/-- A block component whose first two coordinate blocks have cardinality `3` contains at least `9`
codewords. -/
theorem nine_le_card_blockComponent {C : Finset (Fin 4 → Fin 8)}
    {A : Fin 4 → Fin 3 → Finset (Fin 8)}
    (hA : HasCommonThreeThreeTwoBlocks (missingPairGraph C) A) {r : Fin 3}
    (hr0 : (A 0 r).card = 3) (hr1 : (A 1 r).card = 3) :
    9 ≤ (blockComponent C A r).card := by
  have hsub : A 0 r ×ˢ A 1 r ⊆ (blockComponent C A r).image fun e ↦ (e 0, e 1) := by
    rintro ⟨u, v⟩ huv
    rw [Finset.mem_product] at huv
    obtain ⟨e, he, he0, he1⟩ :=
      exists_mem_blockComponent_pair_eq hA r (by decide : (0 : Fin 4) < 1) huv.1 huv.2
    exact Finset.mem_image.mpr ⟨e, he, Prod.ext he0 he1⟩
  have hprod : 9 ≤ (A 0 r ×ˢ A 1 r).card := by
    rw [Finset.card_product, hr0, hr1]
  exact hprod.trans ((Finset.card_le_card hsub).trans Finset.card_image_le)

/-- When `C.card ≤ 22` and `missingPairGraph C` admits a common `3+3+2` block system `A`, the
two-symbol component `blockComponent C A 2` has cardinality at most `4`. -/
theorem card_blockComponent_two_le_four {C : Finset (Fin 4 → Fin 8)}
    {A : Fin 4 → Fin 3 → Finset (Fin 8)} (hcard : C.card ≤ 22)
    (hA : HasCommonThreeThreeTwoBlocks (missingPairGraph C) A) :
    (blockComponent C A 2).card ≤ 4 := by
  have hpart := (hasCommonThreeThreeTwoBlocks_iff.mp hA).1
  have hc0 : 9 ≤ (blockComponent C A 0).card :=
    nine_le_card_blockComponent hA
      (isThreeThreeTwoBlockPartition_iff.mp (hpart 0)).2.2.1
      (isThreeThreeTwoBlockPartition_iff.mp (hpart 1)).2.2.1
  have hc1 : 9 ≤ (blockComponent C A 1).card :=
    nine_le_card_blockComponent hA
      (isThreeThreeTwoBlockPartition_iff.mp (hpart 0)).2.2.2.1
      (isThreeThreeTwoBlockPartition_iff.mp (hpart 1)).2.2.2.1
  have hsum := sum_card_blockComponent_eq hA
  rw [Fin.sum_univ_three] at hsum
  omega

end BlockComponents

section BlockContradictionAndLowerBound

/-- Common block contradiction: no finset `C ⊆ Fin 4 → Fin 8` with `C.card ≤ 22` can have a
common `3+3+2` block system for `missingPairGraph C`. -/
theorem not_card_le_twenty_two_of_hasCommonThreeThreeTwoBlocks
    {C : Finset (Fin 4 → Fin 8)} {A : Fin 4 → Fin 3 → Finset (Fin 8)}
    (hcard : C.card ≤ 22) (hA : HasCommonThreeThreeTwoBlocks (missingPairGraph C) A) :
    False := by
  have hpart := (hasCommonThreeThreeTwoBlocks_iff.mp hA).1
  have hcard2 : ∀ i : Fin 4, Fintype.card (Fin 2) = Fintype.card {x : Fin 8 // x ∈ A i 2} :=
    fun i ↦ by
      rw [Fintype.card_fin, Fintype.card_coe,
        (isThreeThreeTwoBlockPartition_iff.mp (hpart i)).2.2.2.2]
  let e : (i : Fin 4) → Fin 2 ≃ {x : Fin 8 // x ∈ A i 2} :=
    fun i ↦ Fintype.equivOfCardEq (hcard2 i)
  let encode : (Fin 4 → Fin 2) → (Fin 4 → Fin 8) := fun d i ↦ (e i (d i)).1
  have hencode_inj : Function.Injective encode := by
    intro d₁ d₂ h
    funext i
    have hi : e i (d₁ i) = e i (d₂ i) := Subtype.ext (congrFun h i)
    exact (e i).injective hi
  let D : Finset (Fin 4 → Fin 2) := Finset.univ.filter fun d ↦ encode d ∈ blockComponent C A 2
  have himg : D.image encode = blockComponent C A 2 := by
    ext c
    simp only [Finset.mem_image, D, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨d, hd, rfl⟩
      exact hd
    · intro hc
      have hci : ∀ i : Fin 4, c i ∈ A i 2 := (mem_blockComponent.mp hc).2
      let d : Fin 4 → Fin 2 := fun i ↦ (e i).symm ⟨c i, hci i⟩
      have hd_eq : encode d = c := by
        funext i
        simp [encode, d]
      exact ⟨d, hd_eq ▸ hc, hd_eq⟩
  have hD_card : D.card ≤ 4 := by
    rw [← Finset.card_image_of_injective D hencode_inj, himg]
    exact card_blockComponent_two_le_four hcard hA
  have hD_strength : IsStrengthTwoBinaryArray D := by
    rw [isStrengthTwoBinaryArray_iff]
    intro i j hij a b
    obtain ⟨c, hc, hci, hcj⟩ :=
      exists_mem_blockComponent_pair_eq hA 2 hij (e i a).2 (e j b).2
    have hmem_img : c ∈ D.image encode := himg.symm ▸ hc
    obtain ⟨d, hdD, hdc⟩ := Finset.mem_image.mp hmem_img
    have hdi : d i = a := by
      apply (e i).injective
      apply Subtype.ext
      calc
        (e i (d i)).1 = encode d i := rfl
        _ = c i := congrFun hdc i
        _ = (e i a).1 := hci
    have hdj : d j = b := by
      apply (e j).injective
      apply Subtype.ext
      calc
        (e j (d j)).1 = encode d j := rfl
        _ = c j := congrFun hdc j
        _ = (e j b).1 := hcj
    exact ⟨d, hdD, hdi, hdj⟩
  exact no_binary_four_column_strength_two_at_most_four_rows hD_strength hD_card

/-- No radius-`2` covering code `C ⊆ Fin 4 → Fin 8` has cardinality at most `22`. -/
theorem not_card_le_twenty_two_of_cover {C : Finset (Fin 4 → Fin 8)}
    (hcov : ∀ x : Fin 4 → Fin 8, ∃ c ∈ C, hammingDist x c ≤ 2) :
    ¬ C.card ≤ 22 := by
  intro hle
  have hge : 22 ≤ C.card := twenty_two_le_card_of_cover_eight_four_two hcov
  have hcard : C.card = 22 := by omega
  obtain ⟨A, hA⟩ := exists_commonThreeThreeTwoBlocks_of_cover_card_eq_twenty_two hcov hcard
  exact not_card_le_twenty_two_of_hasCommonThreeThreeTwoBlocks hle hA

/-- Any radius-`2` covering code `C ⊆ Fin 4 → Fin 8` has cardinality at least `23`. -/
theorem twenty_three_le_card_of_cover_eight_four_two {C : Finset (Fin 4 → Fin 8)}
    (hcov : ∀ x : Fin 4 → Fin 8, ∃ c ∈ C, hammingDist x c ≤ 2) :
    23 ≤ C.card := by
  by_contra hlt
  push Not at hlt
  exact not_card_le_twenty_two_of_cover hcov (by omega)

/-- **Lower bound on $K_8(4, 2)$**: `23 ≤ TauCeti.minCoveringCard 8 4 2`. -/
theorem twenty_three_le_minCoveringCard_eight_four_two :
    23 ≤ TauCeti.minCoveringCard 8 4 2 :=
  le_minCoveringCard_of_forall_cover (by decide) 4 2 23
    fun _ hcov ↦ twenty_three_le_card_of_cover_eight_four_two hcov

/-- **Exact value $K_8(4, 2) = 23$**: `TauCeti.minCoveringCard 8 4 2 = 23`. -/
theorem minCoveringCard_eight_four_two :
    TauCeti.minCoveringCard 8 4 2 = 23 :=
  le_antisymm minCoveringCard_eight_four_two_le twenty_three_le_minCoveringCard_eight_four_two

end BlockContradictionAndLowerBound

end Papers.arxiv_2606_16688
