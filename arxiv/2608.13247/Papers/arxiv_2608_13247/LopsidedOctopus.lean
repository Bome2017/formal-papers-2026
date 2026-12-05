module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishna Menon, "Gamma-positivity for
   octopuses: a bijective proof", arXiv:2608.13247, https://arxiv.org/abs/2608.13247v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Krishna Menon,
"Gamma-positivity for octopuses: a bijective proof", arXiv:2608.13247 (v1),
https://arxiv.org/abs/2608.13247v1. Original paper copyright (c) 2026 Krishna Menon,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv_2608_13247/README.md.
-/

public import PaperLib.Algebra.Polynomial.GammaPositivity
public import PaperLib.Algebra.Polynomial.GammaUnimodality
public import Papers.arxiv_2608_13247.LopsidedPrimitive

/-!
# Lopsided Octopus Enumeration and Bijective Proof of Proposition 3.4

This module completes Section 3 of Krishna Menon, *"Gamma-positivity for
octopuses: a bijective proof"*, `arXiv:2608.13247v1`, enumerating primitive lopsided diagrams
and proving $\gamma$-positivity of Chapoton's generating polynomial $h(\tau_{n, k_1, k_2})$
together with its closed $\gamma$-coefficient formula (Proposition 3.4):

1. **Primitive enumeration** (`lopsidedGammaCoeff`, `card_primitive_lopsidedDiagram`):
   stratifying primitive diagrams in $\mathcal{O}_{n, k_1, k_2}$ with $j$ circled dots by box
   count $i$ yields $\sum_{i = 0}^{\min(k_2, j)} 2^i \binom{k_2}{i} \binom{n - k}{j - i}
   \binom{n - j - i}{j - i}$.
2. **$\gamma$-expansion and Chapoton's Conjecture 0.1** (Proposition 3.4):
   `lopsidedOctopusBlockTree_hPoly_eq_gammaExpand`, `lopsidedOctopusBlockTree_hPoly_eq`,
   `lopsidedOctopusArbor_hPoly_eq_gammaExpand`, `lopsidedOctopusArbor_hPoly_eq`,
   `isGammaPositiveAt_lopsidedOctopusArbor_hPoly`,
   `eq_lopsidedGammaCoeff_of_hPoly_eq_gammaExpand`,
   `isSelfReciprocal_lopsidedOctopusArbor_hPoly`, `isUnimodalFin_lopsidedOctopusArbor_hPoly`,
   `isLefschetzAt_lopsidedOctopusArbor_hPoly`, and `example31Arbor_sanity_check` on
   `example31Arbor` ($\tau_{10, 3, 2}$).

## Main declarations

- `Papers.arxiv_2608_13247.lopsidedGammaCoeff`,
  `Papers.arxiv_2608_13247.lopsidedGammaCoeff_def`,
  `Papers.arxiv_2608_13247.lopsidedGammaCoeff_eq_sum_range_ite`,
  `Papers.arxiv_2608_13247.lopsidedGammaCoeff_zero_k2`,
  `Papers.arxiv_2608_13247.card_primitive_lopsidedDiagram`
- `Papers.arxiv_2608_13247.lopsidedOctopusBlockTree_hPoly_eq_gammaExpand`,
  `Papers.arxiv_2608_13247.lopsidedOctopusBlockTree_hPoly_eq`,
  `Papers.arxiv_2608_13247.lopsidedOctopusArbor_hPoly_eq_gammaExpand`,
  `Papers.arxiv_2608_13247.lopsidedOctopusArbor_hPoly_eq`,
  `Papers.arxiv_2608_13247.isGammaPositiveAt_lopsidedOctopusBlockTree_hPoly`,
  `Papers.arxiv_2608_13247.isGammaPositiveAt_lopsidedOctopusArbor_hPoly`,
  `Papers.arxiv_2608_13247.eq_lopsidedGammaCoeff_of_hPoly_eq_gammaExpand`,
  `Papers.arxiv_2608_13247.isSelfReciprocal_lopsidedOctopusBlockTree_hPoly`,
  `Papers.arxiv_2608_13247.isSelfReciprocal_lopsidedOctopusArbor_hPoly`,
  `Papers.arxiv_2608_13247.isUnimodalFin_lopsidedOctopusBlockTree_hPoly`,
  `Papers.arxiv_2608_13247.isUnimodalFin_lopsidedOctopusArbor_hPoly`,
  `Papers.arxiv_2608_13247.isLefschetzAt_lopsidedOctopusBlockTree_hPoly`,
  `Papers.arxiv_2608_13247.isLefschetzAt_lopsidedOctopusArbor_hPoly`,
  `Papers.arxiv_2608_13247.example31Arbor_sanity_check`

## Source correspondence

- `arXiv:2608.13247v1`, Section 3 (`\label{lopsec}`, primitive enumeration and Proposition 3.4):
  `lopsidedGammaCoeff`, `card_primitive_lopsidedDiagram`,
  `lopsidedOctopusBlockTree_hPoly_eq_gammaExpand`, `lopsidedOctopusBlockTree_hPoly_eq`,
  `lopsidedOctopusArbor_hPoly_eq_gammaExpand`, `lopsidedOctopusArbor_hPoly_eq`,
  `isGammaPositiveAt_lopsidedOctopusBlockTree_hPoly`,
  `isGammaPositiveAt_lopsidedOctopusArbor_hPoly`,
  `eq_lopsidedGammaCoeff_of_hPoly_eq_gammaExpand`,
  `isSelfReciprocal_lopsidedOctopusArbor_hPoly`, `isUnimodalFin_lopsidedOctopusArbor_hPoly`,
  `isLefschetzAt_lopsidedOctopusArbor_hPoly`, `example31Arbor_sanity_check`.

## Formalization Notes

- In Proposition 3.4 of `arXiv:2608.13247v1`, $\sum_{i = 0}^{k_2} 2^i \binom{k_2}{i}
  \binom{n - k}{j - i} \binom{n - j - i}{j - i}$ uses the integer convention $\binom{m}{r} = 0$
  for $r < 0$ ($i > j$). Since `Nat.sub` truncates $j - i$ to $0$ when $i > j$,
  `lopsidedGammaCoeff` sums over `Finset.range (min k₂ j + 1)` (equivalently guarded with
  `if i ≤ j`, see `lopsidedGammaCoeff_eq_sum_range_ite`).
-/

@[expose] public section

namespace Papers.arxiv_2608_13247

open Polynomial PaperLib PaperLib.Combinatorics

/-! ### 1. Primitive enumeration by box count -/

section Enumeration

/-- The $j$-th $\gamma$-coefficient of the lopsided octopus $\tau_{n, k_1, k_2}$:
$$\gamma_j(\tau_{n, k_1, k_2}) = \sum_{i = 0}^{\min(k_2, j)} 2^i \binom{k_2}{i}
  \binom{n - (k_1 + 2 k_2)}{j - i} \binom{n - j - i}{j - i}.$$ -/
def lopsidedGammaCoeff (n k₁ k₂ j : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (min k₂ j + 1),
    2 ^ i * k₂.choose i * (n - (k₁ + 2 * k₂)).choose (j - i) * (n - j - i).choose (j - i)

/-- Definitional expansion of `lopsidedGammaCoeff`. -/
theorem lopsidedGammaCoeff_def (n k₁ k₂ j : ℕ) :
    lopsidedGammaCoeff n k₁ k₂ j =
      ∑ i ∈ Finset.range (min k₂ j + 1),
        2 ^ i * k₂.choose i * (n - (k₁ + 2 * k₂)).choose (j - i) * (n - j - i).choose (j - i) :=
  rfl

/-- Formulation of `lopsidedGammaCoeff` as a sum over `0 ≤ i ≤ k₂` guarded by `i ≤ j`. -/
theorem lopsidedGammaCoeff_eq_sum_range_ite (n k₁ k₂ j : ℕ) :
    lopsidedGammaCoeff n k₁ k₂ j =
      ∑ i ∈ Finset.range (k₂ + 1),
        if i ≤ j then
          2 ^ i * k₂.choose i * (n - (k₁ + 2 * k₂)).choose (j - i) * (n - j - i).choose (j - i)
        else 0 := by
  symm; rw [lopsidedGammaCoeff_def,
    ← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (min_le_left k₂ j)))]
  · exact Finset.sum_congr rfl fun i hi ↦ ite_eq_left (by have := Finset.mem_range.mp hi; omega)
  · intro i hi hnot
    exact ite_eq_right (by have := Finset.mem_range.mp hi; rw [Finset.mem_range] at hnot; omega)

/-- At $k_2 = 0$, `lopsidedGammaCoeff n k₁ 0 j` equals $\binom{n - k_1}{j} \binom{n - j}{j}$. -/
@[simp]
theorem lopsidedGammaCoeff_zero_k2 (n k₁ j : ℕ) :
    lopsidedGammaCoeff n k₁ 0 j = (n - k₁).choose j * (n - j).choose j := by
  simp [lopsidedGammaCoeff_def]

private def boxedDotsOf {n k₁ k₂ : ℕ} (hk : k₁ + 2 * k₂ ≤ n) (B : Finset (Fin k₂)) :
    Finset (Fin n) :=
  B.biUnion fun j ↦ {lopsidedPairLeft hk j, lopsidedPairRight hk j}

private lemma mem_boxedDotsOf {n k₁ k₂ : ℕ} {hk : k₁ + 2 * k₂ ≤ n} {B : Finset (Fin k₂)}
    {d : Fin n} :
    d ∈ boxedDotsOf hk B ↔
      ∃ j ∈ B, d = lopsidedPairLeft hk j ∨ d = lopsidedPairRight hk j := by simp [boxedDotsOf]

private lemma card_boxedDotsOf {n k₁ k₂ : ℕ} (hk : k₁ + 2 * k₂ ≤ n) (B : Finset (Fin k₂)) :
    (boxedDotsOf hk B).card = 2 * B.card := by
  rw [boxedDotsOf, Finset.card_biUnion (fun _ _ _ _ ↦ disjoint_lopsidedPair hk)]
  simp [Finset.card_pair (lopsidedPairLeft_ne_right hk _), Nat.mul_comm]

private def lop_blackOfSubset {n k₁ k₂ : ℕ} (hk : k₁ + 2 * k₂ ≤ n)
    (B C : Finset (Fin k₂)) : Finset (Fin n) :=
  C.image (lopsidedPairRight hk) ∪ (B \ C).image (lopsidedPairLeft hk)

private lemma lop_right_mem_blackOfSubset {n k₁ k₂ : ℕ} {hk : k₁ + 2 * k₂ ≤ n}
    {B C : Finset (Fin k₂)} {u : Fin k₂} :
    lopsidedPairRight hk u ∈ lop_blackOfSubset hk B C ↔ u ∈ C := by simp [lop_blackOfSubset]

private lemma lop_left_mem_blackOfSubset {n k₁ k₂ : ℕ} {hk : k₁ + 2 * k₂ ≤ n}
    {B C : Finset (Fin k₂)} {u : Fin k₂} :
    lopsidedPairLeft hk u ∈ lop_blackOfSubset hk B C ↔ u ∈ B ∧ u ∉ C := by simp [lop_blackOfSubset]

private lemma lop_card_blackOfSubset {n k₁ k₂ : ℕ} (hk : k₁ + 2 * k₂ ≤ n)
    {B C : Finset (Fin k₂)} (hCB : C ⊆ B) :
    (lop_blackOfSubset hk B C).card = B.card := by
  rw [lop_blackOfSubset, Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective _ (lopsidedPairRight_injective hk),
      Finset.card_image_of_injective _ (lopsidedPairLeft_injective hk),
      Nat.add_comm, Finset.card_sdiff_add_card_eq_card hCB]
  · rw [Finset.disjoint_left]; intro d h1 h2
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨v, -, heq⟩ := Finset.mem_image.mp h2
    exact lopsidedPairLeft_ne_lopsidedPairRight hk v u heq

private lemma lop_blackOfSubset_subset_boxedDotsOf {n k₁ k₂ : ℕ} (hk : k₁ + 2 * k₂ ≤ n)
    {B C : Finset (Fin k₂)} (hCB : C ⊆ B) :
    lop_blackOfSubset hk B C ⊆ boxedDotsOf hk B := fun d hd ↦ by
  simp only [lop_blackOfSubset, Finset.mem_union, Finset.mem_image, Finset.mem_sdiff] at hd
  rcases hd with ⟨u, huC, rfl⟩ | ⟨u, ⟨huB, -⟩, rfl⟩
  · exact mem_boxedDotsOf.mpr ⟨u, hCB huC, Or.inr rfl⟩
  · exact mem_boxedDotsOf.mpr ⟨u, huB, Or.inl rfl⟩

private lemma lop_card_primitive_fiber_blk_lbl {n k₁ k₂ : ℕ} (hk : k₁ + 2 * k₂ ≤ n)
    {j i : ℕ} (hij : i ≤ j) {B C : Finset (Fin k₂)} (hB : B.card = i) (hCB : C ⊆ B)
    {L : Finset (Fin n)} (hL : L ∈ (lopsidedRootBlock n k₁ k₂).powersetCard (j - i)) :
    ((Finset.univ.filter fun P : LopsidedDiagram n k₁ k₂ hk ↦
        (P.IsPrimitive ∧ P.circledDotCount = j) ∧ P.boxes = B ∧
          P.blackDots = lop_blackOfSubset hk B C ∧ P.redLabels = L)).card =
      (n - j - i).choose (j - i) := by
  obtain ⟨hL_sub, hL_card⟩ := Finset.mem_powersetCard.mp hL
  let blk := lop_blackOfSubset hk B C
  let bx := boxedDotsOf hk B
  have hdisj_bxL : Disjoint bx L := Finset.disjoint_left.mpr fun d hd hl ↦ by
    obtain ⟨u, -, rfl | rfl⟩ := mem_boxedDotsOf.mp hd
    · exact not_lt_of_ge (mem_lopsidedRootBlock.mp (hL_sub hl)) (val_lopsidedPairLeft_lt hk u)
    · exact not_lt_of_ge (mem_lopsidedRootBlock.mp (hL_sub hl)) (val_lopsidedPairRight_lt hk u)
  have havail_card : (Finset.univ \ (bx ∪ L)).card = n - j - i := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_union_of_disjoint hdisj_bxL, card_boxedDotsOf hk B, hB, hL_card]; omega
  rw [← havail_card, ← Finset.card_powersetCard]
  refine Finset.card_bij (fun P _ ↦ P.redDots) ?_ ?_ ?_
  · intro P hP
    obtain ⟨_, ⟨hprim, hcnt⟩, rfl, _, rfl⟩ := Finset.mem_filter.mp hP
    exact Finset.mem_powersetCard.mpr
      ⟨fun d hd ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ d, fun h ↦ (Finset.mem_union.mp h).elim
        (fun hbx ↦ Finset.disjoint_left.mp P.disjoint_boxedDots_redDots hbx hd)
        (Finset.disjoint_left.mp hprim.2 hd)⟩, by rw [hprim.card_redDots, hcnt, hB]⟩
  · intro P₁ hP₁ P₂ hP₂ hD
    obtain ⟨_, _, hB₁, hblk₁, hL₁⟩ := Finset.mem_filter.mp hP₁
    obtain ⟨_, _, hB₂, hblk₂, hL₂⟩ := Finset.mem_filter.mp hP₂
    exact LopsidedDiagram.ext (hblk₁.trans hblk₂.symm) hD (hL₁.trans hL₂.symm)
      (hB₁.trans hB₂.symm)
  · intro D hD
    obtain ⟨hD_sub, hD_card⟩ := Finset.mem_powersetCard.mp hD
    have hD_disj : Disjoint (bx ∪ L) D :=
      Finset.disjoint_right.mpr fun _ hd hbxL ↦ (Finset.mem_sdiff.mp (hD_sub hd)).2 hbxL
    have hblk_sub_bx : blk ⊆ bx := lop_blackOfSubset_subset_boxedDotsOf hk hCB
    let P : LopsidedDiagram n k₁ k₂ hk :=
      { blackDots := blk, redDots := D, redLabels := L, boxes := B
        disjoint_dots := hD_disj.mono_left (hblk_sub_bx.trans Finset.subset_union_left)
        blackDots_lt := fun d hd ↦ by
          obtain ⟨u, -, rfl | rfl⟩ := mem_boxedDotsOf.mp (hblk_sub_bx hd)
          · exact val_lopsidedPairLeft_lt hk u
          · exact val_lopsidedPairRight_lt hk u
        le_redLabels := fun x hx ↦ mem_lopsidedRootBlock.mp (hL_sub hx)
        card_redLabels := hL_card.trans hD_card.symm
        box_spec := fun u hu ↦ by
          have hl_nD : lopsidedPairLeft hk u ∉ D := fun hd ↦ Finset.disjoint_left.mp hD_disj
            (Finset.mem_union.mpr (Or.inl (mem_boxedDotsOf.mpr ⟨u, hu, Or.inl rfl⟩))) hd
          have hr_nD : lopsidedPairRight hk u ∉ D := fun hd ↦ Finset.disjoint_left.mp hD_disj
            (Finset.mem_union.mpr (Or.inl (mem_boxedDotsOf.mpr ⟨u, hu, Or.inr rfl⟩))) hd
          by_cases huC : u ∈ C
          · exact Or.inr ⟨lop_right_mem_blackOfSubset.mpr huC,
              fun h ↦ (lop_left_mem_blackOfSubset.mp h).2 huC, hl_nD⟩
          · exact Or.inl ⟨lop_left_mem_blackOfSubset.mpr ⟨hu, huC⟩,
              fun h ↦ huC (lop_right_mem_blackOfSubset.mp h), hr_nD⟩ }
    refine ⟨P, Finset.mem_filter.mpr ⟨Finset.mem_univ P,
      ⟨⟨hblk_sub_bx, (hD_disj.mono_left Finset.subset_union_right).symm⟩, ?_⟩, rfl, rfl, rfl⟩, rfl⟩
    rw [P.circledDotCount_eq_add]; change blk.card + D.card = j
    rw [lop_card_blackOfSubset hk hCB, hB, hD_card]; omega

private lemma lop_card_primitive_fiber_boxes {n k₁ k₂ : ℕ} (hk : k₁ + 2 * k₂ ≤ n)
    {j i : ℕ} (hij : i ≤ j) {B : Finset (Fin k₂)} (hB_card : B.card = i) :
    ((Finset.univ.filter fun P : LopsidedDiagram n k₁ k₂ hk ↦
        (P.IsPrimitive ∧ P.circledDotCount = j) ∧ P.boxes = B)).card =
      2 ^ i * (n - (k₁ + 2 * k₂)).choose (j - i) * (n - j - i).choose (j - i) := by
  let S₂ := Finset.univ.filter fun P : LopsidedDiagram n k₁ k₂ hk ↦
    (P.IsPrimitive ∧ P.circledDotCount = j) ∧ P.boxes = B
  let blkChoices := B.powerset.image (lop_blackOfSubset hk B)
  have hblkChoices_card : blkChoices.card = 2 ^ i := by
    rw [Finset.card_image_of_injOn, Finset.card_powerset, hB_card]
    intro C₁ _ C₂ _ heq; ext u
    exact ⟨fun hu ↦ lop_right_mem_blackOfSubset.mp (heq ▸ lop_right_mem_blackOfSubset.mpr hu),
      fun hu ↦ lop_right_mem_blackOfSubset.mp (heq.symm ▸ lop_right_mem_blackOfSubset.mpr hu)⟩
  change S₂.card = _
  rw [Finset.card_eq_sum_card_fiberwise (f := fun P ↦ P.blackDots) (t := blkChoices)]
  · have hblk_const : ∀ blk ∈ blkChoices,
        (S₂.filter (fun P ↦ P.blackDots = blk)).card =
          (n - (k₁ + 2 * k₂)).choose (j - i) * (n - j - i).choose (j - i) := by
      intro blk hblk_mem
      obtain ⟨C, hCPow, rfl⟩ := Finset.mem_image.mp hblk_mem
      have hCB : C ⊆ B := Finset.mem_powerset.mp hCPow
      let S₃ := S₂.filter (fun P ↦ P.blackDots = lop_blackOfSubset hk B C)
      change S₃.card = _
      rw [Finset.card_eq_sum_card_fiberwise (f := fun P ↦ P.redLabels)
        (t := (lopsidedRootBlock n k₁ k₂).powersetCard (j - i))]
      · have hL_const : ∀ L ∈ (lopsidedRootBlock n k₁ k₂).powersetCard (j - i),
            (S₃.filter (fun P ↦ P.redLabels = L)).card = (n - j - i).choose (j - i) :=
          fun L hL ↦ by
            rw [show S₃.filter (fun P ↦ P.redLabels = L) =
                Finset.univ.filter (fun P : LopsidedDiagram n k₁ k₂ hk ↦
                  (P.IsPrimitive ∧ P.circledDotCount = j) ∧ P.boxes = B ∧
                    P.blackDots = lop_blackOfSubset hk B C ∧ P.redLabels = L) by
              ext P; simp only [S₃, S₂, Finset.mem_filter, Finset.mem_univ, true_and]; tauto]
            exact lop_card_primitive_fiber_blk_lbl hk hij hB_card hCB hL
        rw [Finset.sum_congr rfl hL_const, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard,
          card_lopsidedRootBlock hk]
      · intro P hP
        simp only [Finset.mem_coe, S₃, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hP
        exact Finset.mem_powersetCard.mpr
          ⟨fun x hx ↦ mem_lopsidedRootBlock.mpr (P.le_redLabels x hx),
            by rw [hP.1.1.1.card_redLabels, hP.1.1.2, hP.1.2, hB_card]⟩
    rw [Finset.sum_congr rfl hblk_const, Finset.sum_const, smul_eq_mul, hblkChoices_card,
      mul_assoc]
  · intro P hP
    simp only [Finset.mem_coe, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hP
    obtain ⟨⟨hprim, -⟩, hP_B⟩ := hP
    let C := B.filter (fun u ↦ lopsidedPairRight hk u ∈ P.blackDots)
    refine Finset.mem_image.mpr ⟨C, Finset.mem_powerset.mpr (Finset.filter_subset _ B), ?_⟩
    ext d; refine ⟨fun hd ↦ ?_, fun hd ↦ ?_⟩
    · obtain ⟨u, huB, rfl | rfl⟩ := mem_boxedDotsOf.mp
        (lop_blackOfSubset_subset_boxedDotsOf hk (Finset.filter_subset _ B) hd)
      · rcases P.box_spec u (hP_B ▸ huB) with ⟨hl, -, -⟩ | ⟨hr, -, -⟩
        · exact hl
        · exact absurd hr fun hr' ↦
            (lop_left_mem_blackOfSubset.mp hd).2 (Finset.mem_filter.mpr ⟨huB, hr'⟩)
      · exact (Finset.mem_filter.mp (lop_right_mem_blackOfSubset.mp hd)).2
    · have hbx := hprim.1 hd; rw [LopsidedDiagram.boxedDots_def, hP_B] at hbx
      obtain ⟨u, huB, hp⟩ := Finset.mem_biUnion.mp hbx
      rcases Finset.mem_insert.mp hp with rfl | hr_eq
      · rcases P.box_spec u (hP_B ▸ huB) with ⟨-, hr, -⟩ | ⟨-, hl, -⟩
        · exact lop_left_mem_blackOfSubset.mpr ⟨huB, fun hC ↦ hr (Finset.mem_filter.mp hC).2⟩
        · exact absurd hd hl
      · rw [Finset.mem_singleton.mp hr_eq] at hd ⊢
        exact lop_right_mem_blackOfSubset.mpr (Finset.mem_filter.mpr ⟨huB, hd⟩)

/-- Exact enumeration of primitive diagrams in $\mathcal{O}_{n, k_1, k_2}$ with $j$ circled dots:
the cardinality equals `lopsidedGammaCoeff n k₁ k₂ j`. -/
theorem card_primitive_lopsidedDiagram {n k₁ k₂ : ℕ} (hk : k₁ + 2 * k₂ ≤ n) (j : ℕ) :
    (Finset.univ.filter fun P : LopsidedDiagram n k₁ k₂ hk ↦
      P.IsPrimitive ∧ P.circledDotCount = j).card = lopsidedGammaCoeff n k₁ k₂ j := by
  let S := Finset.univ.filter fun P : LopsidedDiagram n k₁ k₂ hk ↦
    P.IsPrimitive ∧ P.circledDotCount = j
  change S.card = _
  rw [lopsidedGammaCoeff_def,
    Finset.card_eq_sum_card_fiberwise (f := fun P ↦ P.boxes.card)
      (t := Finset.range (min k₂ j + 1))]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hij : i ≤ j := by have := Finset.mem_range.mp hi; omega
    let S₁ := S.filter (fun P ↦ P.boxes.card = i)
    change S₁.card = _
    rw [Finset.card_eq_sum_card_fiberwise (f := fun P ↦ P.boxes)
      (t := (Finset.univ : Finset (Fin k₂)).powersetCard i)]
    · have hB_const : ∀ B ∈ (Finset.univ : Finset (Fin k₂)).powersetCard i,
          (S₁.filter (fun P ↦ P.boxes = B)).card =
            2 ^ i * (n - (k₁ + 2 * k₂)).choose (j - i) * (n - j - i).choose (j - i) :=
        fun B hB ↦ by
          have hB_card : B.card = i := (Finset.mem_powersetCard.mp hB).2
          rw [show S₁.filter (fun P ↦ P.boxes = B) =
              Finset.univ.filter (fun P : LopsidedDiagram n k₁ k₂ hk ↦
                (P.IsPrimitive ∧ P.circledDotCount = j) ∧ P.boxes = B) by
            ext P; simp only [S₁, S, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun ⟨⟨h, _⟩, hPB⟩ ↦ ⟨h, hPB⟩, fun ⟨h, hPB⟩ ↦ ⟨⟨h, hPB ▸ hB_card⟩, hPB⟩⟩]
          exact lop_card_primitive_fiber_boxes hk hij hB_card
      rw [Finset.sum_congr rfl hB_const, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin]; ring
    · exact fun _ hP ↦ Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, (Finset.mem_filter.mp hP).2⟩
  · intro P hP
    obtain ⟨_, hprim, hcnt⟩ := Finset.mem_filter.mp hP
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (le_min
      (by simpa using Finset.card_le_univ P.boxes) (hcnt ▸ hprim.boxes_card_le_circledDotCount)))

end Enumeration

/-! ### 2. $\gamma$-expansion, $\gamma$-positivity, and Chapoton's Conjecture 0.1 -/

section MainResults

/-- Explicit $\gamma$-expansion of Chapoton's generating polynomial `hPoly` for
`lopsidedOctopusBlockTree n k₁ k₂ hk` ($k_1 + 2 k_2 \le n$) over any semiring `R`. -/
theorem lopsidedOctopusBlockTree_hPoly_eq_gammaExpand (R : Type*) [Semiring R] {n k₁ k₂ : ℕ}
    (hk : k₁ + 2 * k₂ ≤ n) :
    (lopsidedOctopusBlockTree n k₁ k₂ hk).hPoly R =
      Polynomial.gammaExpand n (fun j ↦ (lopsidedGammaCoeff n k₁ k₂ j : R)) := by
  rw [lopsidedOctopusBlockTree_hPoly_eq_sum_lopsidedDiagram]
  let primAll := Finset.univ.filter fun P : LopsidedDiagram n k₁ k₂ hk ↦ P.IsPrimitive
  have hfib1 : (∑ O : LopsidedDiagram n k₁ k₂ hk, (X : R[X]) ^ O.circledDotCount) =
      ∑ P ∈ primAll, Polynomial.gammaBasis R n P.circledDotCount := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun O : LopsidedDiagram n k₁ k₂ hk ↦ O.toPrimitive)
      (fun O _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, O.isPrimitive_toPrimitive⟩)]
    exact Finset.sum_congr rfl fun _ hP ↦
      sum_fiber_lopsidedToPrimitive R (Finset.mem_filter.mp hP).2
  rw [hfib1, Polynomial.gammaExpand_def,
    ← Finset.sum_fiberwise_of_maps_to (g := fun P ↦ P.circledDotCount)
      (t := Finset.range (n / 2 + 1))]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_congr rfl (fun P hP ↦ by
        rw [(Finset.mem_filter.mp hP).2] :
        ∀ P ∈ primAll.filter (fun P ↦ P.circledDotCount = j),
          Polynomial.gammaBasis R n P.circledDotCount = Polynomial.gammaBasis R n j),
      Finset.sum_const, show primAll.filter (fun P ↦ P.circledDotCount = j) =
        Finset.univ.filter (fun P : LopsidedDiagram n k₁ k₂ hk ↦
          P.IsPrimitive ∧ P.circledDotCount = j) by ext P; simp [primAll, and_assoc],
      card_primitive_lopsidedDiagram hk j, nsmul_eq_mul, ← Polynomial.C_eq_natCast]
  · intro P hP
    have hle := (Finset.mem_filter.mp (Finset.mem_coe.mp hP)).2.two_mul_circledDotCount_le
    have hlt : P.circledDotCount < n / 2 + 1 := by omega
    exact Finset.mem_range.mpr hlt

/-- Explicit sum formula for `(lopsidedOctopusBlockTree n k₁ k₂ hk).hPoly R` in the
$\gamma$-basis $X^j (1 + X)^{n - 2j}$. -/
theorem lopsidedOctopusBlockTree_hPoly_eq (R : Type*) [Semiring R] {n k₁ k₂ : ℕ}
    (hk : k₁ + 2 * k₂ ≤ n) :
    (lopsidedOctopusBlockTree n k₁ k₂ hk).hPoly R =
      ∑ j ∈ Finset.range (n / 2 + 1),
        Polynomial.C (lopsidedGammaCoeff n k₁ k₂ j : R) *
          (Polynomial.X : R[X]) ^ j * (1 + Polynomial.X) ^ (n - 2 * j) := by
  rw [lopsidedOctopusBlockTree_hPoly_eq_gammaExpand, Polynomial.gammaExpand_def]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Polynomial.gammaBasis_def, mul_assoc]

/-- Explicit $\gamma$-expansion of Chapoton's generating polynomial `hPoly` for the strict lopsided
octopus arbor `lopsidedOctopusArbor n k₁ k₂ hkn` ($k_1 + 2 k_2 < n$) over any semiring `R`. -/
theorem lopsidedOctopusArbor_hPoly_eq_gammaExpand (R : Type*) [Semiring R] {n k₁ k₂ : ℕ}
    (hkn : k₁ + 2 * k₂ < n) :
    (lopsidedOctopusArbor n k₁ k₂ hkn).hPoly R =
      Polynomial.gammaExpand n (fun j ↦ (lopsidedGammaCoeff n k₁ k₂ j : R)) := by
  rw [lopsidedOctopusArbor_hPoly, lopsidedOctopusBlockTree_hPoly_eq_gammaExpand]

/-- Explicit sum formula for `(lopsidedOctopusArbor n k₁ k₂ hkn).hPoly R` in the
$\gamma$-basis $X^j (1 + X)^{n - 2j}$. -/
theorem lopsidedOctopusArbor_hPoly_eq (R : Type*) [Semiring R] {n k₁ k₂ : ℕ}
    (hkn : k₁ + 2 * k₂ < n) :
    (lopsidedOctopusArbor n k₁ k₂ hkn).hPoly R =
      ∑ j ∈ Finset.range (n / 2 + 1),
        Polynomial.C (lopsidedGammaCoeff n k₁ k₂ j : R) *
          (Polynomial.X : R[X]) ^ j * (1 + Polynomial.X) ^ (n - 2 * j) := by
  rw [lopsidedOctopusArbor_hPoly, lopsidedOctopusBlockTree_hPoly_eq]

/-- Over any ordered semiring `R`, `(lopsidedOctopusBlockTree n k₁ k₂ hk).hPoly R` is
$\gamma$-positive at formal degree `n`. -/
theorem isGammaPositiveAt_lopsidedOctopusBlockTree_hPoly (R : Type*) [Semiring R] [PartialOrder R]
    [IsOrderedRing R] {n k₁ k₂ : ℕ} (hk : k₁ + 2 * k₂ ≤ n) :
    Polynomial.IsGammaPositiveAt n ((lopsidedOctopusBlockTree n k₁ k₂ hk).hPoly R) := by
  rw [lopsidedOctopusBlockTree_hPoly_eq_gammaExpand]
  exact Polynomial.isGammaPositiveAt_gammaExpand_of_nonneg fun _ _ ↦ Nat.cast_nonneg _

/-- Over any ordered semiring `R`, `(lopsidedOctopusArbor n k₁ k₂ hkn).hPoly R` is
$\gamma$-positive at formal degree `n`. -/
theorem isGammaPositiveAt_lopsidedOctopusArbor_hPoly (R : Type*) [Semiring R] [PartialOrder R]
    [IsOrderedRing R] {n k₁ k₂ : ℕ} (hkn : k₁ + 2 * k₂ < n) :
    Polynomial.IsGammaPositiveAt n ((lopsidedOctopusArbor n k₁ k₂ hkn).hPoly R) := by
  rw [lopsidedOctopusArbor_hPoly]
  exact isGammaPositiveAt_lopsidedOctopusBlockTree_hPoly R hkn.le

/-- Uniqueness of $\gamma$-coefficients: over any additively cancellative semiring `R`, any
degree-`n` $\gamma$-expansion of `(lopsidedOctopusBlockTree n k₁ k₂ hk).hPoly R` agrees with
`lopsidedGammaCoeff n k₁ k₂` on `{0, ..., n / 2}`. -/
theorem eq_lopsidedGammaCoeff_of_hPoly_eq_gammaExpand {R : Type*} [Semiring R] [IsCancelAdd R]
    {n k₁ k₂ : ℕ} (hk : k₁ + 2 * k₂ ≤ n) {γ : ℕ → R}
    (h : (lopsidedOctopusBlockTree n k₁ k₂ hk).hPoly R = Polynomial.gammaExpand n γ) :
    ∀ j ≤ n / 2, γ j = (lopsidedGammaCoeff n k₁ k₂ j : R) :=
  Polynomial.eq_of_gammaExpand_eq
    (h.symm.trans (lopsidedOctopusBlockTree_hPoly_eq_gammaExpand R hk))

/-- Chapoton's Conjecture 0.1 (self-reciprocity) for all lopsided octopus block trees over `ℤ`. -/
theorem isSelfReciprocal_lopsidedOctopusBlockTree_hPoly {n k₁ k₂ : ℕ} (hk : k₁ + 2 * k₂ ≤ n) :
    ((lopsidedOctopusBlockTree n k₁ k₂ hk).hPoly ℤ).IsSelfReciprocal :=
  (isGammaPositiveAt_lopsidedOctopusBlockTree_hPoly ℤ hk).isSelfReciprocal_of_coeff_ne_zero
    (by simpa using (lopsidedOctopusBlockTree n k₁ k₂ hk).coeff_card_hPoly_ne_zero ℤ)

/-- Chapoton's Conjecture 0.1 (self-reciprocity) for all strict lopsided octopus arbors over
`ℤ`. -/
theorem isSelfReciprocal_lopsidedOctopusArbor_hPoly {n k₁ k₂ : ℕ} (hkn : k₁ + 2 * k₂ < n) :
    ((lopsidedOctopusArbor n k₁ k₂ hkn).hPoly ℤ).IsSelfReciprocal := by
  rw [lopsidedOctopusArbor_hPoly]; exact isSelfReciprocal_lopsidedOctopusBlockTree_hPoly hkn.le

/-- Chapoton's Conjecture 0.1 (unimodality) for all lopsided octopus block trees over `ℤ`. -/
theorem isUnimodalFin_lopsidedOctopusBlockTree_hPoly {n k₁ k₂ : ℕ} (hk : k₁ + 2 * k₂ ≤ n) :
    IsUnimodalFin
      (fun i : Fin (n + 1) ↦ ((lopsidedOctopusBlockTree n k₁ k₂ hk).hPoly ℤ).coeff i.1) :=
  (isGammaPositiveAt_lopsidedOctopusBlockTree_hPoly ℤ hk).isUnimodalFin_coeff

/-- Chapoton's Conjecture 0.1 (unimodality) for all strict lopsided octopus arbors over `ℤ`. -/
theorem isUnimodalFin_lopsidedOctopusArbor_hPoly {n k₁ k₂ : ℕ} (hkn : k₁ + 2 * k₂ < n) :
    IsUnimodalFin
      (fun i : Fin (n + 1) ↦ ((lopsidedOctopusArbor n k₁ k₂ hkn).hPoly ℤ).coeff i.1) := by
  rw [lopsidedOctopusArbor_hPoly]; exact isUnimodalFin_lopsidedOctopusBlockTree_hPoly hkn.le

/-- Lefschetz property at formal degree `n` for all lopsided octopus block trees over `ℤ`. -/
theorem isLefschetzAt_lopsidedOctopusBlockTree_hPoly {n k₁ k₂ : ℕ} (hk : k₁ + 2 * k₂ ≤ n) :
    ((lopsidedOctopusBlockTree n k₁ k₂ hk).hPoly ℤ).IsLefschetzAt n :=
  (isGammaPositiveAt_lopsidedOctopusBlockTree_hPoly ℤ hk).isLefschetzAt

/-- Lefschetz property at formal degree `n` for all strict lopsided octopus arbors over `ℤ`. -/
theorem isLefschetzAt_lopsidedOctopusArbor_hPoly {n k₁ k₂ : ℕ} (hkn : k₁ + 2 * k₂ < n) :
    ((lopsidedOctopusArbor n k₁ k₂ hkn).hPoly ℤ).IsLefschetzAt n := by
  rw [lopsidedOctopusArbor_hPoly]; exact isLefschetzAt_lopsidedOctopusBlockTree_hPoly hkn.le

/-- Concrete non-degenerate intended-domain check on `example31Arbor` ($\tau_{10, 3, 2}$): its
$\gamma$-vector on `{0, ..., 5}` is `(1, 31, 172, 275, 112, 4)`, its polytope contains `24820`
integer lattice points, and `example31Arbor.hPoly ℤ` is $\gamma$-positive at degree `10`,
self-reciprocal, and unimodal on `Fin 11`. -/
theorem example31Arbor_sanity_check :
    (fun j : Fin 6 ↦ lopsidedGammaCoeff 10 3 2 j.1) = ![1, 31, 172, 275, 112, 4] ∧
      example31Arbor.latticeFinset.card = 24820 ∧
      Polynomial.IsGammaPositiveAt 10 (example31Arbor.hPoly ℤ) ∧
      (example31Arbor.hPoly ℤ).IsSelfReciprocal ∧
      IsUnimodalFin (fun i : Fin 11 ↦ (example31Arbor.hPoly ℤ).coeff i.1) := by
  have hvec : (fun j : Fin 6 ↦ lopsidedGammaCoeff 10 3 2 j.1) = ![1, 31, 172, 275, 112, 4] := by
    ext j; fin_cases j <;> decide
  have hcard : example31Arbor.latticeFinset.card = 24820 := by
    have hev : (example31Arbor.hPoly ℕ).eval 1 = example31Arbor.latticeFinset.card := by simp
    have hp : example31Arbor.hPoly ℕ =
        Polynomial.gammaExpand 10 (fun j ↦ lopsidedGammaCoeff 10 3 2 j) :=
      lopsidedOctopusArbor_hPoly_eq_gammaExpand ℕ (by decide : 3 + 2 * 2 < 10)
    rw [hp, Polynomial.gammaExpand_def] at hev
    let ev1 : ℕ[X] →+ ℕ :=
      { toFun := Polynomial.eval 1, map_zero' := Polynomial.eval_zero,
        map_add' := fun _ _ ↦ Polynomial.eval_add }
    have hsum : Polynomial.eval 1
        (∑ j ∈ Finset.range (10 / 2 + 1),
          Polynomial.C (lopsidedGammaCoeff 10 3 2 j) * Polynomial.gammaBasis ℕ 10 j) =
        ∑ j ∈ Finset.range 6, lopsidedGammaCoeff 10 3 2 j * 2 ^ (10 - 2 * j) := by
      change ev1 _ = _; rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      change Polynomial.eval 1 _ = _
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one_gammaBasis]
    have hval : (∑ j ∈ Finset.range 6, lopsidedGammaCoeff 10 3 2 j * 2 ^ (10 - 2 * j)) =
        24820 := by decide
    omega
  exact ⟨hvec, hcard,
    isGammaPositiveAt_lopsidedOctopusArbor_hPoly ℤ (by decide),
    isSelfReciprocal_lopsidedOctopusArbor_hPoly (by decide),
    isUnimodalFin_lopsidedOctopusArbor_hPoly (by decide)⟩

end MainResults

end Papers.arxiv_2608_13247
