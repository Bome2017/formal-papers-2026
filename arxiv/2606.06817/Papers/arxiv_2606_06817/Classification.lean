module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy Myers, Stephen J. Curran,
   "C4-face-magic labeling on a 4x4 Klein bottle grid graph", arXiv:2606.06817,
   https://arxiv.org/abs/2606.06817. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_06817.HorizontalStandard
public import Papers.arxiv_2606_06817.VerticalStandard

import Mathlib.Tactic.FinCases

/-!
# Full Classification and Enumeration of $C_4$-Face-Magic Labelings on $\mathcal{K}_{4,4}$

This module completes the classification and exact enumeration under standard Lean axioms of
$C_4$-face-magic labelings on the $4 \times 4$ Klein bottle grid graph $\mathcal{K}_{4,4}$:

1. **Mutual exclusivity and standard labeling dichotomy (`24 = 12 + 12`)**: proves that no
   $C_4$-face-magic labeling on $\mathcal{K}_{4,4}$ is simultaneously horizontally and vertically
   pairwise balanced, establishes the exclusive dichotomy on standard $C_4$-face-magic labelings,
   and proves that there are `24` standard $C_4$-face-magic labelings
   (`natCard_standard_c4FaceMagicK44`).
2. **Properly symmetrized enumeration (`192 = 96 + 96`)**: constructs the explicit equivalence
   `standardProdComboEquivProperlySymmetrized` multiplying the `24` standard labelings by the `8`
   commuting vertical-cycle combinations `vertCycleCombo`, proves that there are `192` properly
   symmetrized $C_4$-face-magic labelings (`natCard_properlySymmetrized_c4FaceMagicK44`), and
   establishes the `96 + 96` binary-difference parametrizations via `schemeOneLabeling` and
   `schemeTwoLabeling`.
3. **Quotient up to Klein bottle symmetries (`192`)**: defines the symmetry setoids
   `kleinBottleMagicSetoid` and `kleinBottleMagicSetoid34` under `IsKleinBottleLabelingEquiv`,
   constructs the canonical equivalence `properlySymmetrizedEquivQuotient` from properly
   symmetrized labelings onto `KleinBottleMagicQuotient`, and proves that $\mathcal{K}_{4,4}$ has
   `192` distinct $C_4$-face-magic labelings up to symmetries of the Klein bottle
   (`natCard_kleinBottleMagicQuotient`).
4. **Total unsymmetrized count (`6144 = 192 × 32`) and canonical classification**: constructs the
   free orbit equivalence `properlySymmetrizedProdKbls4EquivMagic` with `kbls4`, proves that there
   are `6144` total $C_4$-face-magic labelings on $\mathcal{K}_{4,4}$ (`natCard_c4FaceMagicK44`),
   and proves the canonical two-stage reduction and balance classification theorem
   `c4FaceMagicK44_canonical_classification`.

## Main declarations

* `Papers.arxiv_2606_06817.not_horizontally_and_vertically_pairwiseBalanced`,
  `isStandard_horizontally_or_vertically_balanced`, `standardHorizSumVertEquiv`,
  `natCard_standard_c4FaceMagicK44`, `natCard_standard_c4FaceMagicK44_exists_val`.
* `Papers.arxiv_2606_06817.vertCycleCombo_involutive`,
  `standardProdComboEquivProperlySymmetrized`, `natCard_properlySymmetrized_c4FaceMagicK44`,
  `schemeOneComboEquivHorizBranch`, `natCard_properlySymmetrized_horizBranch`,
  `schemeTwoComboEquivVerticallyBalanced`, `natCard_properlySymmetrized_verticallyBalanced`,
  `properlySymmetrized_horizBranch_or_verticallyBalanced`.
* `Papers.arxiv_2606_06817.kleinBottleMagicSetoid`, `KleinBottleMagicQuotient`,
  `properlySymmetrizedEquivQuotient`, `natCard_kleinBottleMagicQuotient`,
  `kleinBottleMagicSetoid34`, `properlySymmetrizedEquivQuotient34`,
  `kleinBottleMagicQuotient34Equiv`, `natCard_kleinBottleMagicQuotient34`.
* `Papers.arxiv_2606_06817.properlySymmetrizedProdKbls4EquivMagic`,
  `natCard_c4FaceMagicK44`, `natCard_c4FaceMagicK44_exists_val`,
  `c4FaceMagicK44_canonical_classification`.

## Source correspondence

* `C_4_face_magic_labelings_on_a_4x4_Klein_bottle_grid_graph.TEX`
  (`arXiv:2606.06817v1`, Abstract lines 68–91 and Section 3 lines 2422–2450):
  * Abstract classification into horizontally vs. vertically pairwise balanced families (lines
    68–91): `not_horizontally_and_vertically_pairwiseBalanced`,
    `isStandard_horizontally_or_vertically_balanced`,
    `properlySymmetrized_horizBranch_or_verticallyBalanced`,
    `c4FaceMagicK44_canonical_classification`.
  * Theorem 27 (lines 2422–2450):
    `standardProdComboEquivProperlySymmetrized`, `natCard_properlySymmetrized_c4FaceMagicK44`,
    `schemeOneComboEquivHorizBranch`, `natCard_properlySymmetrized_horizBranch`,
    `schemeTwoComboEquivVerticallyBalanced`, `natCard_properlySymmetrized_verticallyBalanced`,
    `KleinBottleMagicQuotient`, `properlySymmetrizedEquivQuotient`,
    `natCard_kleinBottleMagicQuotient`, `natCard_kleinBottleMagicQuotient34`,
    `properlySymmetrizedProdKbls4EquivMagic`, `natCard_c4FaceMagicK44`.
-/

public section

namespace Papers.arxiv_2606_06817

/-! ### 1. Mutual Exclusivity and Standard Labeling Dichotomy (`24 = 12 + 12`) -/

/-- No $C_4$-face-magic labeling `x` on `kleinGridGraph44` can be simultaneously horizontally
pairwise balanced and vertically pairwise balanced: at `(0, 0)`, horizontal balance forces
`x (0, 0) + x (1, 0) = 17` while vertical balance forces `x (0, 0) + x (0, 1) = 17`, which would
give `x (1, 0) = x (0, 1)` and contradict injectivity of `x`. -/
theorem not_horizontally_and_vertically_pairwiseBalanced
    {x : Fin 4 × Fin 4 → ℕ} {val : ℕ} (hx : IsC4FaceMagicK44 x val) :
    ¬ (IsHorizontallyPairwiseBalanced x val ∧ IsVerticallyPairwiseBalanced x val) := by
  obtain rfl := hx.eq_thirtyFour
  rintro ⟨hhb, hvpb⟩
  have hinj : Function.Injective x := (isC4FaceMagicK44_iff.mp hx).1.1
  have hh00 : x (0, 0) + x (1, 0) = 17 :=
    (isHorizontallyPairwiseBalanced_thirtyFour_iff.mp hhb) 0 0
  have hv00 : x (0, 0) + x (0, 1) = 17 :=
    (isVerticallyPairwiseBalanced_thirtyFour_iff.mp hvpb) 0 0
  have heq : x (1, 0) = x (0, 1) := by omega
  exact absurd (hinj heq) (by decide)

/-- Exclusive pairwise-balance dichotomy for standard $C_4$-face-magic labelings on
`kleinGridGraph44`: every standard $C_4$-face-magic labeling is either horizontally pairwise
balanced (and not vertically pairwise balanced) or vertically pairwise balanced (and not
horizontally pairwise balanced). -/
theorem isStandard_horizontally_or_vertically_balanced
    {x : Fin 4 × Fin 4 → ℕ} {val : ℕ} (hx : IsC4FaceMagicK44 x val)
    (hstd : IsStandardLabeling x) :
    (IsHorizontallyPairwiseBalanced x val ∧ ¬ IsVerticallyPairwiseBalanced x val) ∨
      (IsVerticallyPairwiseBalanced x val ∧ ¬ IsHorizontallyPairwiseBalanced x val) := by
  by_cases ha1 : edgeSumA1 x = 17
  · have hvpb : IsVerticallyPairwiseBalanced x val :=
      (isVerticallyPairwiseBalanced_iff_edgeSumA1_eq_seventeen hx).mpr ha1
    exact Or.inr ⟨hvpb,
      fun hhb ↦ not_horizontally_and_vertically_pairwiseBalanced hx ⟨hhb, hvpb⟩⟩
  · have hhb : IsHorizontallyPairwiseBalanced x val :=
      (isStandard_edgeSumA1_ne_seventeen_iff_horizontallyBalanced hx hstd).mp ha1
    exact Or.inl ⟨hhb,
      fun hvpb ↦ not_horizontally_and_vertically_pairwiseBalanced hx ⟨hhb, hvpb⟩⟩

/-- Computable sum-type decomposition of standard $C_4$-face-magic labelings on `kleinGridGraph44`
into horizontally pairwise balanced and vertically pairwise balanced standard labelings. -/
@[expose] def standardHorizSumVertEquiv :
    {x : Fin 4 × Fin 4 → ℕ //
      IsC4FaceMagicK44 x 34 ∧ IsStandardLabeling x ∧ IsHorizontallyPairwiseBalanced x 34} ⊕
    {x : Fin 4 × Fin 4 → ℕ //
      IsC4FaceMagicK44 x 34 ∧ IsStandardLabeling x ∧ IsVerticallyPairwiseBalanced x 34} ≃
    {x : Fin 4 × Fin 4 → ℕ // IsC4FaceMagicK44 x 34 ∧ IsStandardLabeling x} where
  toFun
    | .inl ⟨x, hx, hstd, _⟩ => ⟨x, hx, hstd⟩
    | .inr ⟨x, hx, hstd, _⟩ => ⟨x, hx, hstd⟩
  invFun := fun ⟨x, hx, hstd⟩ ↦
    if ha1 : edgeSumA1 x = 17 then
      .inr ⟨x, hx, hstd, (isVerticallyPairwiseBalanced_iff_edgeSumA1_eq_seventeen hx).mpr ha1⟩
    else
      .inl ⟨x, hx, hstd,
        (isStandard_edgeSumA1_ne_seventeen_iff_horizontallyBalanced hx hstd).mp ha1⟩
  left_inv := by
    rintro (⟨x, hx, hstd, hhb⟩ | ⟨x, hx, hstd, hvpb⟩)
    · have ha1 : edgeSumA1 x ≠ 17 :=
        (isStandard_edgeSumA1_ne_seventeen_iff_horizontallyBalanced hx hstd).mpr hhb
      dsimp only; rw [dite_eq_right ha1]
    · have ha1 : edgeSumA1 x = 17 :=
        (isVerticallyPairwiseBalanced_iff_edgeSumA1_eq_seventeen hx).mp hvpb
      dsimp only; rw [dite_eq_left ha1]
  right_inv := by
    rintro ⟨x, hx, hstd⟩
    dsimp only; split_ifs <;> rfl

/-- Left-branch underlying labeling of `standardHorizSumVertEquiv`. -/
@[simp, grind =] theorem standardHorizSumVertEquiv_inl_val
    (x : {x : Fin 4 × Fin 4 → ℕ //
      IsC4FaceMagicK44 x 34 ∧ IsStandardLabeling x ∧ IsHorizontallyPairwiseBalanced x 34}) :
    (standardHorizSumVertEquiv (.inl x)).1 = x.1 := rfl

/-- Right-branch underlying labeling of `standardHorizSumVertEquiv`. -/
@[simp, grind =] theorem standardHorizSumVertEquiv_inr_val
    (x : {x : Fin 4 × Fin 4 → ℕ //
      IsC4FaceMagicK44 x 34 ∧ IsStandardLabeling x ∧ IsVerticallyPairwiseBalanced x 34}) :
    (standardHorizSumVertEquiv (.inr x)).1 = x.1 := rfl

private lemma exists_val_isC4FaceMagicK44_iff {x : Fin 4 × Fin 4 → ℕ} :
    (∃ val, IsC4FaceMagicK44 x val) ↔ IsC4FaceMagicK44 x 34 :=
  ⟨fun ⟨_, hx⟩ ↦ hx.eq_thirtyFour ▸ hx, fun hx ↦ ⟨34, hx⟩⟩

/-- There are `24` standard $C_4$-face-magic labelings on `kleinGridGraph44` with magic value
`34` (`12` horizontally pairwise balanced and `12` vertically pairwise balanced). -/
theorem natCard_standard_c4FaceMagicK44 :
    Nat.card {x : Fin 4 × Fin 4 → ℕ // IsC4FaceMagicK44 x 34 ∧ IsStandardLabeling x} = 24 := by
  have _ : Finite {x : Fin 4 × Fin 4 → ℕ //
      IsC4FaceMagicK44 x 34 ∧ IsStandardLabeling x ∧ IsHorizontallyPairwiseBalanced x 34} :=
    Nat.finite_of_card_ne_zero (by rw [natCard_standard_horizontallyBalanced]; decide)
  have _ : Finite {x : Fin 4 × Fin 4 → ℕ //
      IsC4FaceMagicK44 x 34 ∧ IsStandardLabeling x ∧ IsVerticallyPairwiseBalanced x 34} :=
    Nat.finite_of_card_ne_zero (by rw [natCard_standard_verticallyBalanced]; decide)
  rw [← Nat.card_congr standardHorizSumVertEquiv, Nat.card_sum,
    natCard_standard_horizontallyBalanced, natCard_standard_verticallyBalanced]

/-- Unspecified-value formulation: there are `24` standard $C_4$-face-magic labelings on
`kleinGridGraph44`. -/
theorem natCard_standard_c4FaceMagicK44_exists_val :
    Nat.card {x : Fin 4 × Fin 4 → ℕ //
      (∃ val, IsC4FaceMagicK44 x val) ∧ IsStandardLabeling x} = 24 := by
  let e : {x : Fin 4 × Fin 4 → ℕ // (∃ val, IsC4FaceMagicK44 x val) ∧ IsStandardLabeling x} ≃
      {x : Fin 4 × Fin 4 → ℕ // IsC4FaceMagicK44 x 34 ∧ IsStandardLabeling x} :=
    Equiv.subtypeEquivRight fun _ ↦ and_congr_left' exists_val_isC4FaceMagicK44_iff
  rw [Nat.card_congr e, natCard_standard_c4FaceMagicK44]

/-! ### 2. Properly Symmetrized Labelings (`192 = 96 + 96`) -/

/-- Every vertical-cycle combination `vertCycleCombo b` is an involution on vertex labelings. -/
@[simp, grind =] theorem vertCycleCombo_involutive (b : Bool × Bool × Bool)
    (x : Fin 4 × Fin 4 → ℕ) : vertCycleCombo b (vertCycleCombo b x) = x := by
  rcases b with ⟨b₁, b₂, b₃⟩
  ext ⟨i, j⟩
  fin_cases i
  · simp
  · cases b₁ <;> [simp; simp [Fin.rev_rev]]
  · cases b₂ <;> [simp; simp [Fin.rev_rev]]
  · cases b₃ <;> [simp; simp [Fin.rev_rev]]

private def stdComboOf (y : Fin 4 × Fin 4 → ℕ) : Bool × Bool × Bool :=
  (decide (y (1, 0) < y (1, 3)), decide (y (2, 3) < y (2, 0)), decide (y (3, 0) < y (3, 3)))

private lemma stdComboOf_vertCycleCombo {z : Fin 4 × Fin 4 → ℕ}
    (hstd : IsStandardLabeling z) (b : Bool × Bool × Bool) :
    stdComboOf (vertCycleCombo b z) = b := by
  obtain ⟨-, h1, h2, h3⟩ := isStandardLabeling_iff.mp hstd
  rcases b with ⟨b₁, b₂, b₃⟩
  have hrev0 : (0 : Fin 4).rev = 3 := rfl
  have hrev3 : (3 : Fin 4).rev = 0 := rfl
  dsimp only [stdComboOf]
  simp only [vertCycleCombo_one, vertCycleCombo_two, vertCycleCombo_three, hrev0, hrev3]
  have hb₁ : decide ((if b₁ then z (1, 3) else z (1, 0)) <
      (if b₁ then z (1, 0) else z (1, 3))) = b₁ := by
    cases b₁ <;> simp <;> omega
  have hb₂ : decide ((if b₂ then z (2, 0) else z (2, 3)) <
      (if b₂ then z (2, 3) else z (2, 0))) = b₂ := by
    cases b₂ <;> simp <;> omega
  have hb₃ : decide ((if b₃ then z (3, 3) else z (3, 0)) <
      (if b₃ then z (3, 0) else z (3, 3))) = b₃ := by
    cases b₃ <;> simp <;> omega
  exact Prod.ext hb₁ (Prod.ext hb₂ hb₃)

private lemma isStandardLabeling_vertCycleCombo_stdComboOf {y : Fin 4 × Fin 4 → ℕ}
    (hy : IsC4FaceMagicK44 y 34) (hps : IsProperlySymmetrized y) :
    IsStandardLabeling (vertCycleCombo (stdComboOf y) y) := by
  have hinj : Function.Injective y := (isC4FaceMagicK44_iff.mp hy).1.1
  have hne1 : y (1, 0) ≠ y (1, 3) := fun h ↦ absurd (hinj h) (by decide)
  have hne2 : y (2, 3) ≠ y (2, 0) := fun h ↦ absurd (hinj h) (by decide)
  have hne3 : y (3, 0) ≠ y (3, 3) := fun h ↦ absurd (hinj h) (by decide)
  have hrev0 : (0 : Fin 4).rev = 3 := rfl
  have hrev3 : (3 : Fin 4).rev = 0 := rfl
  refine isStandardLabeling_iff.mpr ⟨isProperlySymmetrized_vertCycleCombo (stdComboOf y) hps, ?_⟩
  dsimp only [stdComboOf]
  simp only [vertCycleCombo_one, vertCycleCombo_two, vertCycleCombo_three, hrev0, hrev3]
  refine ⟨?_, ?_, ?_⟩
  · by_cases h : y (1, 0) < y (1, 3) <;> simp [h]; omega
  · by_cases h : y (2, 3) < y (2, 0) <;> simp [h]; omega
  · by_cases h : y (3, 0) < y (3, 3) <;> simp [h]; omega

/-- Explicit computable equivalence between pairs `(z, b)` of a standard $C_4$-face-magic labeling
`z` and a 3-column vertical-cycle combination `b : Bool × Bool × Bool`, and properly symmetrized
$C_4$-face-magic labelings `y = vertCycleCombo b z.1`. -/
def standardProdComboEquivProperlySymmetrized :
    {z : Fin 4 × Fin 4 → ℕ // IsC4FaceMagicK44 z 34 ∧ IsStandardLabeling z} ×
      (Bool × Bool × Bool) ≃
    {y : Fin 4 × Fin 4 → ℕ // IsC4FaceMagicK44 y 34 ∧ IsProperlySymmetrized y} where
  toFun p :=
    ⟨vertCycleCombo p.2 p.1.1,
     isC4FaceMagicK44_vertCycleCombo p.2 p.1.2.1,
     isProperlySymmetrized_vertCycleCombo p.2 (isStandardLabeling_iff.mp p.1.2.2).1⟩
  invFun y :=
    (⟨vertCycleCombo (stdComboOf y.1) y.1,
      isC4FaceMagicK44_vertCycleCombo (stdComboOf y.1) y.2.1,
      isStandardLabeling_vertCycleCombo_stdComboOf y.2.1 y.2.2⟩,
     stdComboOf y.1)
  left_inv := by
    rintro ⟨⟨z, hz, hstd⟩, b⟩
    have hb : stdComboOf (vertCycleCombo b z) = b := stdComboOf_vertCycleCombo hstd b
    refine Prod.ext (Subtype.ext ?_) hb
    change vertCycleCombo (stdComboOf (vertCycleCombo b z)) (vertCycleCombo b z) = z
    rw [hb, vertCycleCombo_involutive]
  right_inv := by
    rintro ⟨y, hy, hps⟩
    exact Subtype.ext (vertCycleCombo_involutive (stdComboOf y) y)

/-- Underlying labeling of `standardProdComboEquivProperlySymmetrized (z, b)`. -/
@[simp, grind =] theorem standardProdComboEquivProperlySymmetrized_val
    (z : {z : Fin 4 × Fin 4 → ℕ // IsC4FaceMagicK44 z 34 ∧ IsStandardLabeling z})
    (b : Bool × Bool × Bool) :
    (standardProdComboEquivProperlySymmetrized (z, b)).1 = vertCycleCombo b z.1 := by rfl

private lemma natCard_bool3 : Nat.card (Bool × Bool × Bool) = 8 := by
  rw [Nat.card_eq_fintype_card]; decide

private lemma natCard_binaryPowerPairs :
    Nat.card {p : ℕ × ℕ // p.1 ∈ binaryPowers ∧ p.2 ∈ binaryPowers \ {p.1}} = 12 := by
  let e : {p : ℕ × ℕ // p.1 ∈ binaryPowers ∧ p.2 ∈ binaryPowers \ {p.1}} ≃
      ↥binaryPowers.offDiag :=
    Equiv.subtypeEquivRight fun ⟨d₁, d₂⟩ ↦ by
      rw [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_offDiag, ne_comm]
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]; decide

/-- There are `192` properly symmetrized $C_4$-face-magic labelings on `kleinGridGraph44` with
magic value `34` (`24` standard labelings times `8` vertical-cycle combinations). -/
theorem natCard_properlySymmetrized_c4FaceMagicK44 :
    Nat.card {y : Fin 4 × Fin 4 → ℕ //
      IsC4FaceMagicK44 y 34 ∧ IsProperlySymmetrized y} = 192 := by
  rw [← Nat.card_congr standardProdComboEquivProperlySymmetrized, Nat.card_prod,
    natCard_standard_c4FaceMagicK44, natCard_bool3]

/-- Equivalence between binary-power parameter triples `((d₁, d₂), b)` and properly symmetrized
$C_4$-face-magic labelings vertical cycle equivalent to a standard horizontally pairwise balanced
labeling, realized via `vertCycleCombo b (schemeOneLabeling d₁ d₂ ...)`. -/
noncomputable def schemeOneComboEquivHorizBranch :
    {p : ℕ × ℕ // p.1 ∈ binaryPowers ∧ p.2 ∈ binaryPowers \ {p.1}} ×
      (Bool × Bool × Bool) ≃
    {y : Fin 4 × Fin 4 → ℕ //
      IsC4FaceMagicK44 y 34 ∧ IsProperlySymmetrized y ∧
      ∃ z, IsC4FaceMagicK44 z 34 ∧ IsStandardLabeling z ∧
        IsHorizontallyPairwiseBalanced z 34 ∧ IsVerticalCycleEquiv y z} := by
  let toBranch :
      {p : ℕ × ℕ // p.1 ∈ binaryPowers ∧ p.2 ∈ binaryPowers \ {p.1}} ×
        (Bool × Bool × Bool) →
      {y : Fin 4 × Fin 4 → ℕ //
        IsC4FaceMagicK44 y 34 ∧ IsProperlySymmetrized y ∧
        ∃ z, IsC4FaceMagicK44 z 34 ∧ IsStandardLabeling z ∧
          IsHorizontallyPairwiseBalanced z 34 ∧ IsVerticalCycleEquiv y z} :=
    fun ⟨p, b⟩ ↦
      let z := schemeOneLabeling p.1.1 p.1.2 p.2.1 p.2.2
      have hz := isStandard_horizontallyBalanced_iff_schemeOne.mpr
        ⟨p.1.1, p.2.1, p.1.2, p.2.2, rfl⟩
      ⟨vertCycleCombo b z,
       isC4FaceMagicK44_vertCycleCombo b hz.1,
       isProperlySymmetrized_vertCycleCombo b (isStandardLabeling_iff.mp hz.2.1).1,
       z, hz.1, hz.2.1, hz.2.2,
       isVerticalCycleEquiv_iff_exists_combo.mpr ⟨b, vertCycleCombo_involutive b z⟩⟩
  refine Equiv.ofBijective toBranch ⟨?_, ?_⟩
  · rintro ⟨⟨⟨d₁, d₂⟩, hd₁, hd₂⟩, b⟩ ⟨⟨⟨d₁', d₂'⟩, hd₁', hd₂'⟩, b'⟩ heq
    have hy : vertCycleCombo b (schemeOneLabeling d₁ d₂ hd₁ hd₂) =
        vertCycleCombo b' (schemeOneLabeling d₁' d₂' hd₁' hd₂') := congrArg Subtype.val heq
    have hz := isStandard_horizontallyBalanced_iff_schemeOne.mpr ⟨d₁, hd₁, d₂, hd₂, rfl⟩
    have hz' := isStandard_horizontallyBalanced_iff_schemeOne.mpr ⟨d₁', hd₁', d₂', hd₂', rfl⟩
    have hy_magic := isC4FaceMagicK44_vertCycleCombo b hz.1
    have hy_ps := isProperlySymmetrized_vertCycleCombo b (isStandardLabeling_iff.mp hz.2.1).1
    have hzeq : schemeOneLabeling d₁ d₂ hd₁ hd₂ = schemeOneLabeling d₁' d₂' hd₁' hd₂' :=
      (existsUnique_standardLabeling_vertCycleEquiv hy_magic hy_ps).unique
        ⟨hz.1, hz.2.1, isVerticalCycleEquiv_iff_exists_combo.mpr
          ⟨b, vertCycleCombo_involutive b _⟩⟩
        ⟨hz'.1, hz'.2.1, hy ▸ isVerticalCycleEquiv_iff_exists_combo.mpr
          ⟨b', vertCycleCombo_involutive b' _⟩⟩
    obtain ⟨rfl, rfl⟩ := (schemeOneLabeling_eq_iff hd₁ hd₂ hd₁' hd₂').mp hzeq
    have hb : b = b' :=
      vertCycleCombo_injective_of_injective (isC4FaceMagicK44_iff.mp hz.1).1.1 hy
    subst hb; rfl
  · rintro ⟨y, hy_magic, hy_ps, z, hz_magic, hz_std, hz_hb, heqv_yz⟩
    obtain ⟨d₁, hd₁, d₂, hd₂, rfl⟩ :=
      isStandard_horizontallyBalanced_iff_schemeOne.mp ⟨hz_magic, hz_std, hz_hb⟩
    obtain ⟨b, hb⟩ :=
      isVerticalCycleEquiv_iff_exists_combo.mp (equivalence_isVerticalCycleEquiv.symm heqv_yz)
    exact ⟨(⟨(d₁, d₂), hd₁, hd₂⟩, b), Subtype.ext hb⟩

/-- Underlying labeling of `schemeOneComboEquivHorizBranch (p, b)`. -/
@[simp, grind =] theorem schemeOneComboEquivHorizBranch_val
    (p : {p : ℕ × ℕ // p.1 ∈ binaryPowers ∧ p.2 ∈ binaryPowers \ {p.1}})
    (b : Bool × Bool × Bool) :
    (schemeOneComboEquivHorizBranch (p, b)).1 =
      vertCycleCombo b (schemeOneLabeling p.1.1 p.1.2 p.2.1 p.2.2) := by rfl

/-- There are `96` properly symmetrized $C_4$-face-magic labelings on `kleinGridGraph44` arising by
vertical cycle equivalence from the `12` standard horizontally pairwise balanced labelings. -/
theorem natCard_properlySymmetrized_horizBranch :
    Nat.card {y : Fin 4 × Fin 4 → ℕ //
      IsC4FaceMagicK44 y 34 ∧ IsProperlySymmetrized y ∧
      ∃ z, IsC4FaceMagicK44 z 34 ∧ IsStandardLabeling z ∧
        IsHorizontallyPairwiseBalanced z 34 ∧ IsVerticalCycleEquiv y z} = 96 := by
  rw [← Nat.card_congr schemeOneComboEquivHorizBranch, Nat.card_prod,
    natCard_binaryPowerPairs, natCard_bool3]

/-- Equivalence between binary-power parameter triples `((d₁, d₂), b)` and properly symmetrized
vertically pairwise balanced $C_4$-face-magic labelings, realized via
`vertCycleCombo b (schemeTwoLabeling d₁ d₂ ...)`. -/
noncomputable def schemeTwoComboEquivVerticallyBalanced :
    {p : ℕ × ℕ // p.1 ∈ binaryPowers ∧ p.2 ∈ binaryPowers \ {p.1}} ×
      (Bool × Bool × Bool) ≃
    {y : Fin 4 × Fin 4 → ℕ //
      IsC4FaceMagicK44 y 34 ∧ IsProperlySymmetrized y ∧
      IsVerticallyPairwiseBalanced y 34} := by
  let toVert :
      {p : ℕ × ℕ // p.1 ∈ binaryPowers ∧ p.2 ∈ binaryPowers \ {p.1}} ×
        (Bool × Bool × Bool) →
      {y : Fin 4 × Fin 4 → ℕ //
        IsC4FaceMagicK44 y 34 ∧ IsProperlySymmetrized y ∧
        IsVerticallyPairwiseBalanced y 34} :=
    fun ⟨p, b⟩ ↦
      have hd₁ : p.1.1 ∈ ({1, 2, 4, 8} : Finset ℕ) := binaryPowers_def ▸ p.2.1
      have hd₂ : p.1.2 ∈ ({1, 2, 4, 8} : Finset ℕ) \ {p.1.1} := binaryPowers_def ▸ p.2.2
      let w := schemeTwoLabeling p.1.1 p.1.2 hd₁ hd₂
      ⟨vertCycleCombo b w,
       isC4FaceMagicK44_vertCycleCombo b (schemeTwoLabeling_isC4FaceMagicK44 hd₁ hd₂),
       isProperlySymmetrized_vertCycleCombo b (schemeTwoLabeling_isProperlySymmetrized hd₁ hd₂),
       isVerticallyPairwiseBalanced_vertCycleCombo b
         (schemeTwoLabeling_isVerticallyPairwiseBalanced hd₁ hd₂)⟩
  refine Equiv.ofBijective toVert ⟨?_, ?_⟩
  · rintro ⟨⟨⟨d₁, d₂⟩, hd₁, hd₂⟩, b⟩ ⟨⟨⟨d₁', d₂'⟩, hd₁', hd₂'⟩, b'⟩ heq
    have hd₁₀ : d₁ ∈ ({1, 2, 4, 8} : Finset ℕ) := binaryPowers_def ▸ hd₁
    have hd₂₀ : d₂ ∈ ({1, 2, 4, 8} : Finset ℕ) \ {d₁} := binaryPowers_def ▸ hd₂
    have hd₁₀' : d₁' ∈ ({1, 2, 4, 8} : Finset ℕ) := binaryPowers_def ▸ hd₁'
    have hd₂₀' : d₂' ∈ ({1, 2, 4, 8} : Finset ℕ) \ {d₁'} := binaryPowers_def ▸ hd₂'
    have hy : vertCycleCombo b (schemeTwoLabeling d₁ d₂ hd₁₀ hd₂₀) =
        vertCycleCombo b' (schemeTwoLabeling d₁' d₂' hd₁₀' hd₂₀') := congrArg Subtype.val heq
    have heqv_w : IsVerticalCycleEquiv (schemeTwoLabeling d₁ d₂ hd₁₀ hd₂₀)
        (schemeTwoLabeling d₁' d₂' hd₁₀' hd₂₀') :=
      equivalence_isVerticalCycleEquiv.trans
        (isVerticalCycleEquiv_iff_exists_combo.mpr ⟨b, hy⟩)
        (isVerticalCycleEquiv_iff_exists_combo.mpr ⟨b', vertCycleCombo_involutive b' _⟩)
    obtain ⟨rfl, rfl⟩ := schemeTwoLabeling_vertCycleEquiv_iff.mp heqv_w
    have hw_magic := schemeTwoLabeling_isC4FaceMagicK44 hd₁₀ hd₂₀
    have hb : b = b' :=
      vertCycleCombo_injective_of_injective (isC4FaceMagicK44_iff.mp hw_magic).1.1 hy
    subst hb; rfl
  · rintro ⟨y, hy_magic, hy_ps, hy_vpb⟩
    obtain ⟨d₁, hd₁₀, d₂, hd₂₀, heqv_yw⟩ :=
      isVerticallyPairwiseBalanced_exists_schemeTwoLabeling hy_magic hy_ps hy_vpb
    obtain ⟨b, hb⟩ :=
      isVerticalCycleEquiv_iff_exists_combo.mp (equivalence_isVerticalCycleEquiv.symm heqv_yw)
    exact ⟨(⟨(d₁, d₂), binaryPowers_def.symm ▸ hd₁₀, binaryPowers_def.symm ▸ hd₂₀⟩, b),
      Subtype.ext hb⟩

/-- Underlying labeling of `schemeTwoComboEquivVerticallyBalanced (p, b)`. -/
@[simp, grind =] theorem schemeTwoComboEquivVerticallyBalanced_val
    (p : {p : ℕ × ℕ // p.1 ∈ binaryPowers ∧ p.2 ∈ binaryPowers \ {p.1}})
    (b : Bool × Bool × Bool) :
    (schemeTwoComboEquivVerticallyBalanced (p, b)).1 =
      vertCycleCombo b (schemeTwoLabeling p.1.1 p.1.2
        (binaryPowers_def ▸ p.2.1) (binaryPowers_def ▸ p.2.2)) := by rfl

/-- There are `96` properly symmetrized vertically pairwise balanced $C_4$-face-magic labelings on
`kleinGridGraph44` with magic value `34`. -/
theorem natCard_properlySymmetrized_verticallyBalanced :
    Nat.card {y : Fin 4 × Fin 4 → ℕ //
      IsC4FaceMagicK44 y 34 ∧ IsProperlySymmetrized y ∧
      IsVerticallyPairwiseBalanced y 34} = 96 := by
  rw [← Nat.card_congr schemeTwoComboEquivVerticallyBalanced, Nat.card_prod,
    natCard_binaryPowerPairs, natCard_bool3]

/-- Disjoint `96 + 96` partition of properly symmetrized $C_4$-face-magic labelings: every properly
symmetrized $C_4$-face-magic labeling `y` is either vertical cycle equivalent to a standard
horizontally pairwise balanced labeling (and not vertically pairwise balanced) or vertically
pairwise balanced (and not vertical cycle equivalent to any horizontally pairwise balanced
$C_4$-face-magic labeling). -/
theorem properlySymmetrized_horizBranch_or_verticallyBalanced
    {y : Fin 4 × Fin 4 → ℕ} (hy : IsC4FaceMagicK44 y 34) (hps : IsProperlySymmetrized y) :
    ((∃ z, IsC4FaceMagicK44 z 34 ∧ IsStandardLabeling z ∧
        IsHorizontallyPairwiseBalanced z 34 ∧ IsVerticalCycleEquiv y z) ∧
      ¬ IsVerticallyPairwiseBalanced y 34) ∨
    (IsVerticallyPairwiseBalanced y 34 ∧
      ¬ ∃ z, IsC4FaceMagicK44 z 34 ∧ IsStandardLabeling z ∧
        IsHorizontallyPairwiseBalanced z 34 ∧ IsVerticalCycleEquiv y z) := by
  by_cases hvpb : IsVerticallyPairwiseBalanced y 34
  · refine Or.inr ⟨hvpb, ?_⟩
    rintro ⟨z, hz_magic, -, hz_hb, heqv_yz⟩
    exact not_horizontally_and_vertically_pairwiseBalanced hz_magic
      ⟨hz_hb, isVerticallyPairwiseBalanced_of_vertCycleEquiv heqv_yz hvpb⟩
  · refine Or.inl ⟨?_, hvpb⟩
    obtain ⟨z, ⟨hz_magic, hz_std, heqv_yz⟩, -⟩ :=
      existsUnique_standardLabeling_vertCycleEquiv hy hps
    rcases isStandard_horizontally_or_vertically_balanced hz_magic hz_std with
      ⟨hz_hb, -⟩ | ⟨hz_vpb, -⟩
    · exact ⟨z, hz_magic, hz_std, hz_hb, heqv_yz⟩
    · exact absurd (isVerticallyPairwiseBalanced_of_vertCycleEquiv
        (equivalence_isVerticalCycleEquiv.symm heqv_yz) hz_vpb) hvpb

/-! ### 3. Quotient Up to Symmetries of the Klein Bottle (`192`) -/

/-- Setoid on all $C_4$-face-magic labelings of `kleinGridGraph44` identifying labelings that are
Klein bottle labeling equivalent (`IsKleinBottleLabelingEquiv`). -/
@[expose] def kleinBottleMagicSetoid :
    Setoid {x : Fin 4 × Fin 4 → ℕ // ∃ val, IsC4FaceMagicK44 x val} where
  r x y := IsKleinBottleLabelingEquiv x.1 y.1
  iseqv := by
    exact ⟨fun x ↦ equivalence_isKleinBottleLabelingEquiv.refl x.1,
      fun h ↦ equivalence_isKleinBottleLabelingEquiv.symm h,
      fun h₁ h₂ ↦ equivalence_isKleinBottleLabelingEquiv.trans h₁ h₂⟩

/-- Definitional unfolding of the relation of `kleinBottleMagicSetoid`. -/
theorem kleinBottleMagicSetoid_def :
    kleinBottleMagicSetoid.r = fun x y ↦ IsKleinBottleLabelingEquiv x.1 y.1 := rfl

/-- Explicit equivalence-relation characterization of `kleinBottleMagicSetoid.r`. -/
theorem kleinBottleMagicSetoid_rel_iff
    (x y : {x : Fin 4 × Fin 4 → ℕ // ∃ val, IsC4FaceMagicK44 x val}) :
    kleinBottleMagicSetoid.r x y ↔ IsKleinBottleLabelingEquiv x.1 y.1 := Iff.rfl

/-- Quotient type of $C_4$-face-magic labelings of `kleinGridGraph44` modulo symmetries of the
Klein bottle (`IsKleinBottleLabelingEquiv`). -/
@[expose] def KleinBottleMagicQuotient : Type := Quotient kleinBottleMagicSetoid

/-- Definitional unfolding of `KleinBottleMagicQuotient`. -/
theorem kleinBottleMagicQuotient_def :
    KleinBottleMagicQuotient = Quotient kleinBottleMagicSetoid := rfl

/-- Explicit bijection between properly symmetrized $C_4$-face-magic labelings on
`kleinGridGraph44` and symmetry equivalence classes in `KleinBottleMagicQuotient`. -/
noncomputable def properlySymmetrizedEquivQuotient :
    {y : Fin 4 × Fin 4 → ℕ // IsC4FaceMagicK44 y 34 ∧ IsProperlySymmetrized y} ≃
    KleinBottleMagicQuotient := by
  refine Equiv.ofBijective
    (fun y ↦ Quotient.mk kleinBottleMagicSetoid ⟨y.1, 34, y.2.1⟩) ⟨?_, ?_⟩
  · rintro ⟨y₁, hy₁_magic, hy₁_ps⟩ ⟨y₂, hy₂_magic, hy₂_ps⟩ hq
    have heqv : IsKleinBottleLabelingEquiv y₁ y₂ := Quotient.exact hq
    have hy_eq : y₁ = y₂ :=
      (existsUnique_properlySymmetrized_equiv hy₁_magic).unique
        ⟨hy₁_magic, equivalence_isKleinBottleLabelingEquiv.refl y₁, hy₁_ps⟩
        ⟨hy₂_magic, heqv, hy₂_ps⟩
    exact Subtype.ext hy_eq
  · intro q
    refine Quotient.inductionOn q fun ⟨x, _, hx⟩ ↦ ?_
    have hx34 : IsC4FaceMagicK44 x 34 := hx.eq_thirtyFour ▸ hx
    obtain ⟨y, ⟨hy_magic, heqv_xy, hy_ps⟩, -⟩ :=
      existsUnique_properlySymmetrized_equiv hx34
    exact ⟨⟨y, hy_magic, hy_ps⟩,
      Quotient.sound (equivalence_isKleinBottleLabelingEquiv.symm heqv_xy)⟩

/-- Quotient projection formula for `properlySymmetrizedEquivQuotient`. -/
@[simp, grind =] theorem properlySymmetrizedEquivQuotient_apply
    (y : {y : Fin 4 × Fin 4 → ℕ // IsC4FaceMagicK44 y 34 ∧ IsProperlySymmetrized y}) :
    properlySymmetrizedEquivQuotient y =
      Quotient.mk kleinBottleMagicSetoid ⟨y.1, 34, y.2.1⟩ := by rfl

/-- There are `192` distinct $C_4$-face-magic labelings of `kleinGridGraph44` up to symmetries of
the Klein bottle. -/
theorem natCard_kleinBottleMagicQuotient : Nat.card KleinBottleMagicQuotient = 192 := by
  rw [← Nat.card_congr properlySymmetrizedEquivQuotient,
    natCard_properlySymmetrized_c4FaceMagicK44]

/-- Setoid on magic-value-`34` $C_4$-face-magic labelings of `kleinGridGraph44` under
`IsKleinBottleLabelingEquiv`. -/
@[expose] def kleinBottleMagicSetoid34 :
    Setoid {x : Fin 4 × Fin 4 → ℕ // IsC4FaceMagicK44 x 34} where
  r x y := IsKleinBottleLabelingEquiv x.1 y.1
  iseqv := by
    exact ⟨fun x ↦ equivalence_isKleinBottleLabelingEquiv.refl x.1,
      fun h ↦ equivalence_isKleinBottleLabelingEquiv.symm h,
      fun h₁ h₂ ↦ equivalence_isKleinBottleLabelingEquiv.trans h₁ h₂⟩

/-- Definitional unfolding of the relation of `kleinBottleMagicSetoid34`. -/
theorem kleinBottleMagicSetoid34_def :
    kleinBottleMagicSetoid34.r = fun x y ↦ IsKleinBottleLabelingEquiv x.1 y.1 := rfl

/-- Explicit equivalence-relation characterization of `kleinBottleMagicSetoid34.r`. -/
theorem kleinBottleMagicSetoid34_rel_iff
    (x y : {x : Fin 4 × Fin 4 → ℕ // IsC4FaceMagicK44 x 34}) :
    kleinBottleMagicSetoid34.r x y ↔ IsKleinBottleLabelingEquiv x.1 y.1 := Iff.rfl

/-- Explicit bijection between properly symmetrized $C_4$-face-magic labelings on
`kleinGridGraph44` and `Quotient kleinBottleMagicSetoid34`. -/
noncomputable def properlySymmetrizedEquivQuotient34 :
    {y : Fin 4 × Fin 4 → ℕ // IsC4FaceMagicK44 y 34 ∧ IsProperlySymmetrized y} ≃
    Quotient kleinBottleMagicSetoid34 := by
  refine Equiv.ofBijective
    (fun y ↦ Quotient.mk kleinBottleMagicSetoid34 ⟨y.1, y.2.1⟩) ⟨?_, ?_⟩
  · rintro ⟨y₁, hy₁_magic, hy₁_ps⟩ ⟨y₂, hy₂_magic, hy₂_ps⟩ hq
    have heqv : IsKleinBottleLabelingEquiv y₁ y₂ := Quotient.exact hq
    have hy_eq : y₁ = y₂ :=
      (existsUnique_properlySymmetrized_equiv hy₁_magic).unique
        ⟨hy₁_magic, equivalence_isKleinBottleLabelingEquiv.refl y₁, hy₁_ps⟩
        ⟨hy₂_magic, heqv, hy₂_ps⟩
    exact Subtype.ext hy_eq
  · intro q
    refine Quotient.inductionOn q fun ⟨x, hx⟩ ↦ ?_
    obtain ⟨y, ⟨hy_magic, heqv_xy, hy_ps⟩, -⟩ := existsUnique_properlySymmetrized_equiv hx
    exact ⟨⟨y, hy_magic, hy_ps⟩,
      Quotient.sound (equivalence_isKleinBottleLabelingEquiv.symm heqv_xy)⟩

/-- Quotient projection formula for `properlySymmetrizedEquivQuotient34`. -/
@[simp, grind =] theorem properlySymmetrizedEquivQuotient34_apply
    (y : {y : Fin 4 × Fin 4 → ℕ // IsC4FaceMagicK44 y 34 ∧ IsProperlySymmetrized y}) :
    properlySymmetrizedEquivQuotient34 y =
      Quotient.mk kleinBottleMagicSetoid34 ⟨y.1, y.2.1⟩ := by rfl

/-- Canonical equivalence between the magic-value-`34` quotient `Quotient kleinBottleMagicSetoid34`
and `KleinBottleMagicQuotient`. -/
def kleinBottleMagicQuotient34Equiv :
    Quotient kleinBottleMagicSetoid34 ≃ KleinBottleMagicQuotient where
  toFun := Quotient.lift (fun x ↦ Quotient.mk kleinBottleMagicSetoid ⟨x.1, 34, x.2⟩)
    fun _ _ h ↦ Quotient.sound h
  invFun := Quotient.lift
    (fun x ↦ Quotient.mk kleinBottleMagicSetoid34
      ⟨x.1, exists_val_isC4FaceMagicK44_iff.mp x.2⟩)
    fun _ _ h ↦ Quotient.sound h
  left_inv := Quotient.ind fun _ ↦ rfl
  right_inv := Quotient.ind fun _ ↦ rfl

/-- Evaluation of `kleinBottleMagicQuotient34Equiv` on a quotient class `Quotient.mk`. -/
@[simp, grind =] theorem kleinBottleMagicQuotient34Equiv_mk
    (x : {x : Fin 4 × Fin 4 → ℕ // IsC4FaceMagicK44 x 34}) :
    kleinBottleMagicQuotient34Equiv (Quotient.mk kleinBottleMagicSetoid34 x) =
      Quotient.mk kleinBottleMagicSetoid ⟨x.1, 34, x.2⟩ := by rfl

/-- Evaluation of `kleinBottleMagicQuotient34Equiv.symm` on a quotient class `Quotient.mk`. -/
@[simp, grind =] theorem kleinBottleMagicQuotient34Equiv_symm_mk
    (x : {x : Fin 4 × Fin 4 → ℕ // ∃ val, IsC4FaceMagicK44 x val}) :
    kleinBottleMagicQuotient34Equiv.symm (Quotient.mk kleinBottleMagicSetoid x) =
      Quotient.mk kleinBottleMagicSetoid34
        ⟨x.1, x.2.choose_spec.eq_thirtyFour ▸ x.2.choose_spec⟩ := by rfl

/-- Magic-value-`34` quotient formulation: `Quotient kleinBottleMagicSetoid34` has cardinality
`192`. -/
theorem natCard_kleinBottleMagicQuotient34 :
    Nat.card (Quotient kleinBottleMagicSetoid34) = 192 := by
  rw [← Nat.card_congr properlySymmetrizedEquivQuotient34,
    natCard_properlySymmetrized_c4FaceMagicK44]

/-! ### 4. Total Unsymmetrized Labelings (`6144 = 192 × 32`) and Canonical Classification -/

/-- Free orbit equivalence identifying pairs `(y, φ)` of a properly symmetrized $C_4$-face-magic
labeling `y` and a Klein bottle symmetry `φ ∈ kbls4` with all $C_4$-face-magic labelings on
`kleinGridGraph44` via `labelAct φ.1 y.1`. -/
noncomputable def properlySymmetrizedProdKbls4EquivMagic :
    {y : Fin 4 × Fin 4 → ℕ // IsC4FaceMagicK44 y 34 ∧ IsProperlySymmetrized y} × kbls4 ≃
    {x : Fin 4 × Fin 4 → ℕ // IsC4FaceMagicK44 x 34} := by
  refine Equiv.ofBijective
    (fun ⟨y, φ⟩ ↦ ⟨labelAct φ.1 y.1, (isC4FaceMagicK44_labelAct_iff φ.1).mpr y.2.1⟩)
    ⟨?_, ?_⟩
  · rintro ⟨⟨y₁, hy₁_magic, hy₁_ps⟩, ⟨φ₁, hφ₁⟩⟩ ⟨⟨y₂, hy₂_magic, hy₂_ps⟩, ⟨φ₂, hφ₂⟩⟩ heq
    have hact : labelAct φ₁ y₁ = labelAct φ₂ y₂ := congrArg Subtype.val heq
    have hx_magic : IsC4FaceMagicK44 (labelAct φ₁ y₁) 34 :=
      (isC4FaceMagicK44_labelAct_iff φ₁).mpr hy₁_magic
    have heqv₁ : IsKleinBottleLabelingEquiv (labelAct φ₁ y₁) y₁ :=
      isKleinBottleLabelingEquiv_iff_exists_kbls4.mpr
        ⟨φ₁⁻¹, inv_mem hφ₁, (labelAct_inv_self φ₁ y₁).symm⟩
    have heqv₂ : IsKleinBottleLabelingEquiv (labelAct φ₁ y₁) y₂ :=
      hact ▸ isKleinBottleLabelingEquiv_iff_exists_kbls4.mpr
        ⟨φ₂⁻¹, inv_mem hφ₂, (labelAct_inv_self φ₂ y₂).symm⟩
    have hy_eq : y₁ = y₂ :=
      (existsUnique_properlySymmetrized_equiv hx_magic).unique
        ⟨hy₁_magic, heqv₁, hy₁_ps⟩ ⟨hy₂_magic, heqv₂, hy₂_ps⟩
    subst hy_eq
    have hφ_eq : φ₁ = φ₂ :=
      labelAct_injective_of_injective (isC4FaceMagicK44_iff.mp hy₁_magic).1.1 hact
    subst hφ_eq; rfl
  · rintro ⟨x, hx⟩
    obtain ⟨y, ⟨hy_magic, heqv_xy, hy_ps⟩, -⟩ := existsUnique_properlySymmetrized_equiv hx
    obtain ⟨ψ, hψ, rfl⟩ := isKleinBottleLabelingEquiv_iff_exists_kbls4.mp heqv_xy
    exact ⟨(⟨labelAct ψ x, hy_magic, hy_ps⟩, ⟨ψ⁻¹, inv_mem hψ⟩),
      Subtype.ext (labelAct_inv_self ψ x)⟩

/-- Underlying labeling of `properlySymmetrizedProdKbls4EquivMagic (y, φ)`. -/
@[simp, grind =] theorem properlySymmetrizedProdKbls4EquivMagic_val
    (y : {y : Fin 4 × Fin 4 → ℕ // IsC4FaceMagicK44 y 34 ∧ IsProperlySymmetrized y})
    (φ : kbls4) :
    (properlySymmetrizedProdKbls4EquivMagic (y, φ)).1 = labelAct φ.1 y.1 := by rfl

/-- There are `6144` total unsymmetrized $C_4$-face-magic labelings on `kleinGridGraph44` with
magic value `34` (`192` symmetry classes times `32` symmetries in `kbls4`). -/
theorem natCard_c4FaceMagicK44 :
    Nat.card {x : Fin 4 × Fin 4 → ℕ // IsC4FaceMagicK44 x 34} = 6144 := by
  rw [← Nat.card_congr properlySymmetrizedProdKbls4EquivMagic, Nat.card_prod,
    natCard_properlySymmetrized_c4FaceMagicK44, natCard_kbls4]

/-- Unspecified-value formulation: there are `6144` total $C_4$-face-magic labelings on
`kleinGridGraph44`. -/
theorem natCard_c4FaceMagicK44_exists_val :
    Nat.card {x : Fin 4 × Fin 4 → ℕ // ∃ val, IsC4FaceMagicK44 x val} = 6144 := by
  let e : {x : Fin 4 × Fin 4 → ℕ // ∃ val, IsC4FaceMagicK44 x val} ≃
      {x : Fin 4 × Fin 4 → ℕ // IsC4FaceMagicK44 x 34} :=
    Equiv.subtypeEquivRight fun _ ↦ exists_val_isC4FaceMagicK44_iff
  rw [Nat.card_congr e, natCard_c4FaceMagicK44]

/-- Canonical two-stage classification of every $C_4$-face-magic labeling `x` on
`kleinGridGraph44`: its face-magic value is `34`, `x` is Klein bottle labeling equivalent to a
unique properly symmetrized $C_4$-face-magic labeling `y`, `y` is vertical cycle equivalent to a
unique standard $C_4$-face-magic labeling `z`, and `z` is exclusively either horizontally pairwise
balanced or vertically pairwise balanced. -/
theorem c4FaceMagicK44_canonical_classification
    {x : Fin 4 × Fin 4 → ℕ} {val : ℕ} (hx : IsC4FaceMagicK44 x val) :
    val = 34 ∧
      ∃! y : Fin 4 × Fin 4 → ℕ,
        IsC4FaceMagicK44 y 34 ∧ IsKleinBottleLabelingEquiv x y ∧ IsProperlySymmetrized y ∧
          ∃! z : Fin 4 × Fin 4 → ℕ,
            IsC4FaceMagicK44 z 34 ∧ IsStandardLabeling z ∧ IsVerticalCycleEquiv y z ∧
              ((IsHorizontallyPairwiseBalanced z 34 ∧ ¬ IsVerticallyPairwiseBalanced z 34) ∨
                (IsVerticallyPairwiseBalanced z 34 ∧ ¬ IsHorizontallyPairwiseBalanced z 34)) := by
  obtain rfl := hx.eq_thirtyFour
  refine ⟨rfl, ?_⟩
  have hz_uniq : ∀ {w : Fin 4 × Fin 4 → ℕ},
      IsC4FaceMagicK44 w 34 → IsProperlySymmetrized w →
      ∃! z : Fin 4 × Fin 4 → ℕ,
        IsC4FaceMagicK44 z 34 ∧ IsStandardLabeling z ∧ IsVerticalCycleEquiv w z ∧
          ((IsHorizontallyPairwiseBalanced z 34 ∧ ¬ IsVerticallyPairwiseBalanced z 34) ∨
            (IsVerticallyPairwiseBalanced z 34 ∧ ¬ IsHorizontallyPairwiseBalanced z 34)) := by
    intro w hw_magic hw_ps
    obtain ⟨z, ⟨hz_magic, hz_std, heqv_wz⟩, hz_u⟩ :=
      existsUnique_standardLabeling_vertCycleEquiv hw_magic hw_ps
    refine ⟨z, ⟨hz_magic, hz_std, heqv_wz,
      isStandard_horizontally_or_vertically_balanced hz_magic hz_std⟩, ?_⟩
    rintro z' ⟨hz'_magic, hz'_std, heqv_wz', -⟩
    exact hz_u z' ⟨hz'_magic, hz'_std, heqv_wz'⟩
  obtain ⟨y, ⟨hy_magic, heqv_xy, hy_ps⟩, hy_u⟩ := existsUnique_properlySymmetrized_equiv hx
  refine ⟨y, ⟨hy_magic, heqv_xy, hy_ps, hz_uniq hy_magic hy_ps⟩, ?_⟩
  rintro y' ⟨hy'_magic, heqv_xy', hy'_ps, -⟩
  exact hy_u y' ⟨hy'_magic, heqv_xy', hy'_ps⟩

end Papers.arxiv_2606_06817
