module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilya Lobatskii, Yakov Shubin, "On the
   maximum number of vectors in $\{0,\pm1\}^n$ with forbidden inner products", arXiv:2606.12178,
   https://arxiv.org/abs/2606.12178. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_12178.PositionBounds

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bound on Equivalence Classes and Existence of Two Disjoint Serpentaria

Formalizes Sections 4.3 and 4.4 of Lobatskii and Shubin (`arXiv:2606.12178`) under standard Lean
axioms: the upper bound `(quotClasses M).card < 30` when `|M| ≥ 8n - 48`,
signed position sets `p_{±}(v)` and `p_{±}(F)`, the bad position sets `H₁, H₂, H₃, H₄` and
good positions `H`, existence of `a ∈ H` with `f(a) = f(-a) = 4` for `n > 309`, and existence of
two disjoint serpentaria.

## Main declarations

- `sum_posUsage_fiveCluster_bound`, `sum_posUsage_ge_card_add`: double-counting bounds via
  5-clusters and class sizes.
- `card_quotClasses_lt_thirty`: Lemma `\label{mainlem}` showing `(quotClasses M).card < 30`.
- `signedPosSet`, `signedFamilyPosSet`: signed position sets `p_{±}(v)` and `p_{±}(F)`.
- `badHeadPositions`, `badFiveClusterPositions`, `badSinglePositions`, `badSmallSnakePositions`,
  `goodPositions`: excluded sets `H₁, H₂, H₃, H₄` and complement `H = P \ (H₁ ∪ H₂ ∪ H₃ ∪ H₄)`.
- `exists_pos_mem_goodPositions_posUsage_four`: existence of `a ∈ goodPositions M` with
  `posUsage M a = 4` and `posUsage M (-a) = 4` for `n > 309`.
- `exists_two_disjoint_serpentaria`, `exists_two_disjoint_serpentaria_eventually`: Lemma
  `\label{thm3}` constructing two disjoint serpentaria in `M`.

## Source correspondence

`eng_main.tex`, Sections 4.3–4.4 (lines 301–373):
- `\label{mainlem}` (lines 305–329): `sum_posUsage_fiveCluster_bound`,
  `sum_posUsage_ge_card_add`, `card_quotClasses_lt_thirty`.
- Line 342: `signedPosSet`, `signedFamilyPosSet`.
- Lines 343–362: `badHeadPositions`, `badFiveClusterPositions`, `badSinglePositions`,
  `badSmallSnakePositions`, `goodPositions`, `card_goodPositions_ge`.
- Lines 364–370: `exists_pos_mem_goodPositions_posUsage_four`.
- `\label{thm3}` (lines 337–339, 370–373): `exists_two_disjoint_serpentaria`,
  `exists_two_disjoint_serpentaria_eventually`.

## Formalization Notes

None for Sections 4.3–4.4.
-/

public section

namespace Papers.arxiv_2606_12178

/-! ### Section 4.3: Upper bound on the number of equivalence classes (Lemma `mainlem`) -/

/-- Position-usage bounds involving `P' := (fiveClusterClasses M).biUnion familyPosSet`:
`5 * |fiveClusterClasses M| ≤ 3 * |P'|` and `∑ a ∈ P, f(a) ≤ 8n - |P'|`. -/
theorem sum_posUsage_fiveCluster_bound {n : ℕ} {M : Finset (Fin n → ℤ)}
    (hM : IsSuitable M) :
    5 * ((fiveClusterClasses M).card : ℤ) ≤
        3 * (((fiveClusterClasses M).biUnion familyPosSet).card : ℤ) ∧
      ∑ a ∈ positions n, (posUsage M a : ℤ) ≤
        8 * (n : ℤ) - (((fiveClusterClasses M).biUnion familyPosSet).card : ℤ) := by
  set P' := (fiveClusterClasses M).biUnion familyPosSet
  have hP'_sub : P' ⊆ positions n :=
    Finset.biUnion_subset.mpr fun K _ ↦ familyPosSet_subset_positions K
  have h5_sum :
      ∑ C ∈ fiveClusterClasses M, (familyPosSet C).card = 5 * (fiveClusterClasses M).card := by
    have hconst : ∑ C ∈ fiveClusterClasses M, (familyPosSet C).card =
        ∑ _C ∈ fiveClusterClasses M, 5 := Finset.sum_congr rfl fun C hC ↦
      (card_familyPosSet_of_isFiveCluster hM (mem_fiveClusterClasses_iff.mp hC).2).2
    rw [hconst, Finset.sum_const, smul_eq_mul, mul_comm]
  have hle_sum : 5 * (fiveClusterClasses M).card ≤ ∑ a ∈ P', posUsage M a := by
    rw [← h5_sum]
    exact sum_card_familyPosSet_subset_le_sum_posUsage
      (fun _ hC ↦ (mem_fiveClusterClasses_iff.mp hC).1)
      (fun K hK ↦ Finset.subset_biUnion_of_mem familyPosSet hK)
  have hP'_le_three : ∀ a ∈ P', posUsage M a ≤ 3 := by
    intro a ha
    rcases Finset.mem_biUnion.mp ha with ⟨C, hC, haC⟩
    rw [mem_fiveClusterClasses_iff] at hC
    exact posUsage_le_three_of_mem_fiveCluster hM hC.2 haC
  have hsum_P'_nat : ∑ a ∈ P', posUsage M a ≤ 3 * P'.card := by
    simpa [Finset.sum_const, smul_eq_mul, mul_comm] using Finset.sum_le_sum hP'_le_three
  have hsum_P' : ∑ a ∈ P', (posUsage M a : ℤ) ≤ 3 * (P'.card : ℤ) := by
    exact_mod_cast hsum_P'_nat
  have hsum_rest :
      ∑ a ∈ positions n \ P', (posUsage M a : ℤ) ≤ 4 * ((positions n \ P').card : ℤ) := by
    have hnat : ∑ a ∈ positions n \ P', posUsage M a ≤ 4 * (positions n \ P').card := by
      simpa [Finset.sum_const, smul_eq_mul, mul_comm] using
        Finset.sum_le_sum fun a (ha : a ∈ positions n \ P') ↦
          posUsage_le_four hM (Finset.sdiff_subset ha)
    exact_mod_cast hnat
  have hsplit := Finset.sum_sdiff hP'_sub (f := fun a ↦ (posUsage M a : ℤ))
  have hcard_split : ((positions n \ P').card : ℤ) + (P'.card : ℤ) = 2 * (n : ℤ) := by
    have hnat : (positions n \ P').card + P'.card = (positions n).card := by
      rw [Finset.card_sdiff_of_subset hP'_sub]
      exact Nat.sub_add_cancel (Finset.card_le_card hP'_sub)
    rw [card_positions] at hnat
    exact_mod_cast hnat
  exact ⟨by exact_mod_cast le_trans hle_sum hsum_P'_nat, by linarith⟩

/-- Double-counting lower bound: `|M| + 3 * (k + m) ≤ ∑ a ∈ P, f(a)`. -/
theorem sum_posUsage_ge_card_add {n : ℕ} {M : Finset (Fin n → ℤ)} (hM : IsSuitable M) :
    (M.card : ℤ) + 3 * ((snakeClasses M).card + (singleVectors M).card : ℤ) ≤
      ∑ a ∈ positions n, (posUsage M a : ℤ) := by
  rw [sum_posUsage_int_eq_sum_card_familyPosSet, sum_quotClasses_eq_split hM]
  have hM_eq : (M.card : ℤ) = ∑ F ∈ quotClasses M, (F.card : ℤ) := by
    exact_mod_cast (sum_card_quotClasses hM).symm
  rw [sum_quotClasses_eq_split hM] at hM_eq
  have hsnake :
      ∑ S ∈ snakeClasses M, ((familyPosSet S).card : ℤ) =
        (∑ S ∈ snakeClasses M, (S.card : ℤ)) + 3 * ((snakeClasses M).card : ℤ) := by
    have hterm : ∑ S ∈ snakeClasses M, ((familyPosSet S).card : ℤ) =
        ∑ S ∈ snakeClasses M, ((S.card : ℤ) + 3) := Finset.sum_congr rfl fun S hS ↦ by
      exact_mod_cast card_familyPosSet_of_isSnake hM (mem_snakeClasses_iff.mp hS).2
    rw [hterm, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hfive :
      ∑ C ∈ fiveClusterClasses M, (C.card : ℤ) ≤
        ∑ C ∈ fiveClusterClasses M, ((familyPosSet C).card : ℤ) :=
    Finset.sum_le_sum fun C hC ↦ by
      exact_mod_cast (card_familyPosSet_of_isFiveCluster hM
        (mem_fiveClusterClasses_iff.mp hC).2).1
  have hsingle :
      ∑ v ∈ singleVectors M, ((familyPosSet ({v} : Finset (Fin n → ℤ))).card : ℤ) =
        (∑ v ∈ singleVectors M, (({v} : Finset (Fin n → ℤ)).card : ℤ)) +
          3 * ((singleVectors M).card : ℤ) := by
    have hterm :
        ∑ v ∈ singleVectors M, ((familyPosSet ({v} : Finset (Fin n → ℤ))).card : ℤ) =
          ∑ v ∈ singleVectors M, ((({v} : Finset (Fin n → ℤ)).card : ℤ) + 3) := by
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hmem : ({v} : Finset (Fin n → ℤ)) ∈ singleClasses M := by
        rw [singleClasses_eq_image_singleton hM]
        exact Finset.mem_image_of_mem _ hv
      rw [mem_singleClasses_iff] at hmem
      exact_mod_cast card_familyPosSet_of_card_eq_one hM hmem.1 hmem.2
    rw [hterm, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm]
  linarith

/-- If `M` is suitable and `|M| ≥ 8n - 48`, then the number of equivalence classes in `M / ~`
is strictly less than `30`. -/
theorem card_quotClasses_lt_thirty {n : ℕ} {M : Finset (Fin n → ℤ)}
    (hM : IsSuitable M) (hcard : 8 * (n : ℤ) - 48 ≤ (M.card : ℤ)) :
    (quotClasses M).card < 30 := by
  obtain ⟨hfive, hupper⟩ := sum_posUsage_fiveCluster_bound hM
  have hlower := sum_posUsage_ge_card_add hM
  have hsplit := card_quotClasses_eq_split hM
  omega

/-! ### Section 4.4: Signed position sets `p_{±}(v)` and `p_{±}(F)` -/

/-- The signed position set `p_{±}(v) = p(v) ∪ -p(v)` of a vector `v : Fin n → ℤ`. -/
def signedPosSet {n : ℕ} (v : Fin n → ℤ) : Finset (Fin n → ℤ) :=
  posSet v ∪ (posSet v).image Neg.neg

theorem signedPosSet_def {n : ℕ} (v : Fin n → ℤ) :
    signedPosSet v = posSet v ∪ (posSet v).image Neg.neg := by
  rfl

@[simp]
theorem mem_signedPosSet_iff {n : ℕ} {v a : Fin n → ℤ} :
    a ∈ signedPosSet v ↔ a ∈ posSet v ∨ -a ∈ posSet v := by
  rw [signedPosSet_def, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (ha | ⟨b, hb, rfl⟩)
    · exact Or.inl ha
    · rw [neg_neg]
      exact Or.inr hb
  · rintro (ha | ha)
    · exact Or.inl ha
    · exact Or.inr ⟨-a, ha, neg_neg a⟩

theorem posSet_subset_signedPosSet {n : ℕ} (v : Fin n → ℤ) : posSet v ⊆ signedPosSet v :=
  fun _ ha ↦ mem_signedPosSet_iff.mpr (Or.inl ha)

theorem signedPosSet_subset_positions {n : ℕ} (v : Fin n → ℤ) :
    signedPosSet v ⊆ positions n := by
  intro a ha
  rcases mem_signedPosSet_iff.mp ha with ha' | ha'
  · exact posSet_subset_positions v ha'
  · exact neg_mem_positions_iff.mp (posSet_subset_positions v ha')

theorem neg_mem_signedPosSet_iff {n : ℕ} {v a : Fin n → ℤ} :
    -a ∈ signedPosSet v ↔ a ∈ signedPosSet v := by
  rw [mem_signedPosSet_iff, mem_signedPosSet_iff, neg_neg, or_comm]

theorem card_signedPosSet {n : ℕ} (v : Fin n → ℤ) :
    (signedPosSet v).card = 2 * (posSet v).card := by
  rw [signedPosSet_def, Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective _ neg_injective]
    omega
  · rw [Finset.disjoint_left]
    intro a ha himg
    rcases Finset.mem_image.mp himg with ⟨b, hb, rfl⟩
    exact neg_not_mem_posSet hb ha

/-- The signed position set `p_{±}(F) = ⋃_{v ∈ F} p_{±}(v)` of a family `F`. -/
def signedFamilyPosSet {n : ℕ} (F : Finset (Fin n → ℤ)) : Finset (Fin n → ℤ) :=
  F.biUnion signedPosSet

theorem signedFamilyPosSet_def {n : ℕ} (F : Finset (Fin n → ℤ)) :
    signedFamilyPosSet F = F.biUnion signedPosSet := by
  rfl

@[simp]
theorem mem_signedFamilyPosSet_iff {n : ℕ} {F : Finset (Fin n → ℤ)} {a : Fin n → ℤ} :
    a ∈ signedFamilyPosSet F ↔ ∃ v ∈ F, a ∈ signedPosSet v := by
  rw [signedFamilyPosSet_def, Finset.mem_biUnion]

theorem familyPosSet_subset_signedFamilyPosSet {n : ℕ} (F : Finset (Fin n → ℤ)) :
    familyPosSet F ⊆ signedFamilyPosSet F := by
  intro a ha
  rcases mem_familyPosSet_iff.mp ha with ⟨v, hv, hav⟩
  exact mem_signedFamilyPosSet_iff.mpr ⟨v, hv, posSet_subset_signedPosSet v hav⟩

theorem signedFamilyPosSet_eq_familyPosSet_union_neg {n : ℕ} (F : Finset (Fin n → ℤ)) :
    signedFamilyPosSet F = familyPosSet F ∪ (familyPosSet F).image Neg.neg := by
  ext a
  simp only [mem_signedFamilyPosSet_iff, mem_signedPosSet_iff, Finset.mem_union,
    Finset.mem_image, mem_familyPosSet_iff]
  constructor
  · rintro ⟨v, hv, ha | hneg⟩
    · exact Or.inl ⟨v, hv, ha⟩
    · exact Or.inr ⟨-a, ⟨v, hv, hneg⟩, neg_neg a⟩
  · rintro (⟨v, hv, ha⟩ | ⟨b, ⟨v, hv, hb⟩, rfl⟩)
    · exact ⟨v, hv, Or.inl ha⟩
    · exact ⟨v, hv, Or.inr (by rw [neg_neg]; exact hb)⟩

theorem signedFamilyPosSet_subset_positions {n : ℕ} (F : Finset (Fin n → ℤ)) :
    signedFamilyPosSet F ⊆ positions n := by
  intro a ha
  rcases mem_signedFamilyPosSet_iff.mp ha with ⟨v, _, hav⟩
  exact signedPosSet_subset_positions v hav

theorem neg_mem_signedFamilyPosSet_iff {n : ℕ} {F : Finset (Fin n → ℤ)} {a : Fin n → ℤ} :
    -a ∈ signedFamilyPosSet F ↔ a ∈ signedFamilyPosSet F := by
  simp only [mem_signedFamilyPosSet_iff, neg_mem_signedPosSet_iff]

theorem card_signedFamilyPosSet_le {n : ℕ} (F : Finset (Fin n → ℤ)) :
    (signedFamilyPosSet F).card ≤ 2 * (familyPosSet F).card := by
  rw [signedFamilyPosSet_eq_familyPosSet_union_neg]
  calc
    (familyPosSet F ∪ (familyPosSet F).image Neg.neg).card
        ≤ (familyPosSet F).card + ((familyPosSet F).image Neg.neg).card :=
          Finset.card_union_le _ _
    _ ≤ (familyPosSet F).card + (familyPosSet F).card :=
          Nat.add_le_add_left Finset.card_image_le _
    _ = 2 * (familyPosSet F).card := by omega

theorem card_signedFamilyPosSet_le_sum {n : ℕ} (F : Finset (Fin n → ℤ)) :
    (signedFamilyPosSet F).card ≤ ∑ v ∈ F, (signedPosSet v).card := by
  rw [signedFamilyPosSet_def]
  exact Finset.card_biUnion_le

/-! ### Bad and good position sets (`H₁, H₂, H₃, H₄, H`) -/

/-- The set `H₁` of signed positions appearing in snake heads. -/
noncomputable def badHeadPositions {n : ℕ} (M : Finset (Fin n → ℤ)) : Finset (Fin n → ℤ) :=
  signedFamilyPosSet ((snakeClasses M).image snakeHead)

theorem badHeadPositions_def {n : ℕ} (M : Finset (Fin n → ℤ)) :
    badHeadPositions M = signedFamilyPosSet ((snakeClasses M).image snakeHead) := by
  rfl

@[simp]
theorem mem_badHeadPositions_iff {n : ℕ} {M : Finset (Fin n → ℤ)} {a : Fin n → ℤ} :
    a ∈ badHeadPositions M ↔ ∃ S ∈ snakeClasses M, a ∈ signedPosSet (snakeHead S) := by
  rw [badHeadPositions_def, mem_signedFamilyPosSet_iff]
  constructor
  · rintro ⟨h, hh, hah⟩
    rcases Finset.mem_image.mp hh with ⟨S, hS, rfl⟩
    exact ⟨S, hS, hah⟩
  · rintro ⟨S, hS, haS⟩
    exact ⟨snakeHead S, Finset.mem_image_of_mem snakeHead hS, haS⟩

theorem badHeadPositions_subset_positions {n : ℕ} (M : Finset (Fin n → ℤ)) :
    badHeadPositions M ⊆ positions n := by
  rw [badHeadPositions_def]
  exact signedFamilyPosSet_subset_positions _

theorem neg_mem_badHeadPositions_iff {n : ℕ} {M : Finset (Fin n → ℤ)} {a : Fin n → ℤ} :
    -a ∈ badHeadPositions M ↔ a ∈ badHeadPositions M := by
  rw [badHeadPositions_def, neg_mem_signedFamilyPosSet_iff]

theorem card_badHeadPositions_le {n : ℕ} (M : Finset (Fin n → ℤ)) :
    (badHeadPositions M).card ≤ 6 * (snakeClasses M).card := by
  rw [badHeadPositions_def]
  calc
    (signedFamilyPosSet ((snakeClasses M).image snakeHead)).card
        ≤ ∑ h ∈ (snakeClasses M).image snakeHead, (signedPosSet h).card :=
          card_signedFamilyPosSet_le_sum _
    _ ≤ ∑ _h ∈ (snakeClasses M).image snakeHead, 6 := by
          refine Finset.sum_le_sum fun h hh ↦ ?_
          rcases Finset.mem_image.mp hh with ⟨S, hS, rfl⟩
          have hSnake := (mem_snakeClasses_iff.mp hS).2
          rw [card_signedPosSet, hSnake.card_posSet_snakeHead]
    _ = 6 * ((snakeClasses M).image snakeHead).card := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ 6 * (snakeClasses M).card := Nat.mul_le_mul_left 6 Finset.card_image_le

/-- The set `H₂` of signed positions appearing in 5-clusters. -/
noncomputable def badFiveClusterPositions {n : ℕ} (M : Finset (Fin n → ℤ)) :
    Finset (Fin n → ℤ) :=
  (fiveClusterClasses M).biUnion signedFamilyPosSet

theorem badFiveClusterPositions_def {n : ℕ} (M : Finset (Fin n → ℤ)) :
    badFiveClusterPositions M = (fiveClusterClasses M).biUnion signedFamilyPosSet := by
  rfl

@[simp]
theorem mem_badFiveClusterPositions_iff {n : ℕ} {M : Finset (Fin n → ℤ)} {a : Fin n → ℤ} :
    a ∈ badFiveClusterPositions M ↔
      ∃ C ∈ fiveClusterClasses M, a ∈ signedFamilyPosSet C := by
  rw [badFiveClusterPositions_def, Finset.mem_biUnion]

theorem badFiveClusterPositions_subset_positions {n : ℕ} (M : Finset (Fin n → ℤ)) :
    badFiveClusterPositions M ⊆ positions n := by
  intro a ha
  rcases mem_badFiveClusterPositions_iff.mp ha with ⟨C, _, haC⟩
  exact signedFamilyPosSet_subset_positions C haC

theorem neg_mem_badFiveClusterPositions_iff {n : ℕ} {M : Finset (Fin n → ℤ)}
    {a : Fin n → ℤ} :
    -a ∈ badFiveClusterPositions M ↔ a ∈ badFiveClusterPositions M := by
  simp only [mem_badFiveClusterPositions_iff, neg_mem_signedFamilyPosSet_iff]

theorem card_badFiveClusterPositions_le {n : ℕ} {M : Finset (Fin n → ℤ)}
    (hM : IsSuitable M) :
    (badFiveClusterPositions M).card ≤ 10 * (fiveClusterClasses M).card := by
  rw [badFiveClusterPositions_def]
  calc
    ((fiveClusterClasses M).biUnion signedFamilyPosSet).card
        ≤ ∑ C ∈ fiveClusterClasses M, (signedFamilyPosSet C).card := Finset.card_biUnion_le
    _ ≤ ∑ _C ∈ fiveClusterClasses M, 10 := by
          refine Finset.sum_le_sum fun C hC ↦ ?_
          have hFC := (mem_fiveClusterClasses_iff.mp hC).2
          have hc5 := (card_familyPosSet_of_isFiveCluster hM hFC).2
          exact (card_signedFamilyPosSet_le C).trans (by rw [hc5])
    _ = 10 * (fiveClusterClasses M).card := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- The set `H₃` of signed positions appearing in single vectors. -/
def badSinglePositions {n : ℕ} (M : Finset (Fin n → ℤ)) : Finset (Fin n → ℤ) :=
  signedFamilyPosSet (singleVectors M)

theorem badSinglePositions_def {n : ℕ} (M : Finset (Fin n → ℤ)) :
    badSinglePositions M = signedFamilyPosSet (singleVectors M) := by
  rfl

@[simp]
theorem mem_badSinglePositions_iff {n : ℕ} {M : Finset (Fin n → ℤ)} {a : Fin n → ℤ} :
    a ∈ badSinglePositions M ↔ ∃ v ∈ singleVectors M, a ∈ signedPosSet v := by
  rw [badSinglePositions_def, mem_signedFamilyPosSet_iff]

theorem badSinglePositions_subset_positions {n : ℕ} (M : Finset (Fin n → ℤ)) :
    badSinglePositions M ⊆ positions n := by
  rw [badSinglePositions_def]
  exact signedFamilyPosSet_subset_positions _

theorem neg_mem_badSinglePositions_iff {n : ℕ} {M : Finset (Fin n → ℤ)} {a : Fin n → ℤ} :
    -a ∈ badSinglePositions M ↔ a ∈ badSinglePositions M := by
  rw [badSinglePositions_def, neg_mem_signedFamilyPosSet_iff]

theorem card_badSinglePositions_le {n : ℕ} {M : Finset (Fin n → ℤ)} (hM : IsSuitable M) :
    (badSinglePositions M).card ≤ 8 * (singleVectors M).card := by
  rw [badSinglePositions_def]
  calc
    (signedFamilyPosSet (singleVectors M)).card
        ≤ ∑ v ∈ singleVectors M, (signedPosSet v).card := card_signedFamilyPosSet_le_sum _
    _ ≤ ∑ _v ∈ singleVectors M, 8 := by
          refine Finset.sum_le_sum fun v hv ↦ ?_
          have hvM := (mem_singleVectors_iff.mp hv).1
          rw [card_signedPosSet, hM.card_posSet hvM]
    _ = 8 * (singleVectors M).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- The set `H₄` of signed positions appearing in snakes of cardinality at most `3`. -/
noncomputable def badSmallSnakePositions {n : ℕ} (M : Finset (Fin n → ℤ)) :
    Finset (Fin n → ℤ) :=
  ((snakeClasses M).filter fun S ↦ S.card ≤ 3).biUnion signedFamilyPosSet

theorem badSmallSnakePositions_def {n : ℕ} (M : Finset (Fin n → ℤ)) :
    badSmallSnakePositions M =
      ((snakeClasses M).filter fun S ↦ S.card ≤ 3).biUnion signedFamilyPosSet := by
  rfl

@[simp]
theorem mem_badSmallSnakePositions_iff {n : ℕ} {M : Finset (Fin n → ℤ)} {a : Fin n → ℤ} :
    a ∈ badSmallSnakePositions M ↔
      ∃ S ∈ snakeClasses M, S.card ≤ 3 ∧ a ∈ signedFamilyPosSet S := by
  rw [badSmallSnakePositions_def, Finset.mem_biUnion]
  simp only [Finset.mem_filter, and_assoc]

theorem badSmallSnakePositions_subset_positions {n : ℕ} (M : Finset (Fin n → ℤ)) :
    badSmallSnakePositions M ⊆ positions n := by
  intro a ha
  rcases mem_badSmallSnakePositions_iff.mp ha with ⟨S, _, _, haS⟩
  exact signedFamilyPosSet_subset_positions S haS

theorem neg_mem_badSmallSnakePositions_iff {n : ℕ} {M : Finset (Fin n → ℤ)}
    {a : Fin n → ℤ} :
    -a ∈ badSmallSnakePositions M ↔ a ∈ badSmallSnakePositions M := by
  simp only [mem_badSmallSnakePositions_iff, neg_mem_signedFamilyPosSet_iff]

theorem card_badSmallSnakePositions_le {n : ℕ} {M : Finset (Fin n → ℤ)}
    (hM : IsSuitable M) :
    (badSmallSnakePositions M).card ≤ 12 * (snakeClasses M).card := by
  rw [badSmallSnakePositions_def]
  calc
    (((snakeClasses M).filter fun S ↦ S.card ≤ 3).biUnion signedFamilyPosSet).card
        ≤ ∑ S ∈ (snakeClasses M).filter fun S ↦ S.card ≤ 3, (signedFamilyPosSet S).card :=
          Finset.card_biUnion_le
    _ ≤ ∑ _S ∈ (snakeClasses M).filter fun S ↦ S.card ≤ 3, 12 := by
          refine Finset.sum_le_sum fun S hS ↦ ?_
          rcases Finset.mem_filter.mp hS with ⟨hS_snake, hS3⟩
          have hSn := (mem_snakeClasses_iff.mp hS_snake).2
          have hc := card_familyPosSet_of_isSnake hM hSn
          exact (card_signedFamilyPosSet_le S).trans (by omega)
    _ = 12 * ((snakeClasses M).filter fun S ↦ S.card ≤ 3).card := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ 12 * (snakeClasses M).card := Nat.mul_le_mul_left 12 (Finset.card_filter_le _ _)

/-- The set `H = P \ (H₁ ∪ H₂ ∪ H₃ ∪ H₄)` of good positions. -/
noncomputable def goodPositions {n : ℕ} (M : Finset (Fin n → ℤ)) : Finset (Fin n → ℤ) :=
  positions n \
    (badHeadPositions M ∪ badFiveClusterPositions M ∪ badSinglePositions M ∪
      badSmallSnakePositions M)

theorem goodPositions_def {n : ℕ} (M : Finset (Fin n → ℤ)) :
    goodPositions M =
      positions n \
        (badHeadPositions M ∪ badFiveClusterPositions M ∪ badSinglePositions M ∪
          badSmallSnakePositions M) := by
  rfl

@[simp]
theorem mem_goodPositions_iff {n : ℕ} {M : Finset (Fin n → ℤ)} {a : Fin n → ℤ} :
    a ∈ goodPositions M ↔
      a ∈ positions n ∧ a ∉ badHeadPositions M ∧ a ∉ badFiveClusterPositions M ∧
        a ∉ badSinglePositions M ∧ a ∉ badSmallSnakePositions M := by
  rw [goodPositions_def, Finset.mem_sdiff]
  simp only [Finset.mem_union, not_or, and_assoc]

theorem goodPositions_subset_positions {n : ℕ} (M : Finset (Fin n → ℤ)) :
    goodPositions M ⊆ positions n := by
  rw [goodPositions_def]
  exact Finset.sdiff_subset

theorem neg_mem_goodPositions_iff {n : ℕ} {M : Finset (Fin n → ℤ)} {a : Fin n → ℤ} :
    -a ∈ goodPositions M ↔ a ∈ goodPositions M := by
  simp only [mem_goodPositions_iff, neg_mem_positions_iff, neg_mem_badHeadPositions_iff,
    neg_mem_badFiveClusterPositions_iff, neg_mem_badSinglePositions_iff,
    neg_mem_badSmallSnakePositions_iff]

theorem card_badPositions_union_le {n : ℕ} {M : Finset (Fin n → ℤ)}
    (hM : IsSuitable M) (hcard : 8 * (n : ℤ) - 48 ≤ (M.card : ℤ)) :
    (badHeadPositions M ∪ badFiveClusterPositions M ∪ badSinglePositions M ∪
      badSmallSnakePositions M).card ≤ 522 := by
  have hlt : (quotClasses M).card < 30 := card_quotClasses_lt_thirty hM hcard
  have hsplit := card_quotClasses_eq_split hM
  have h1 := card_badHeadPositions_le M
  have h2 := card_badFiveClusterPositions_le hM
  have h3 := card_badSinglePositions_le hM
  have h4 := card_badSmallSnakePositions_le hM
  have u1 := Finset.card_union_le (badHeadPositions M) (badFiveClusterPositions M)
  have u2 := Finset.card_union_le
    (badHeadPositions M ∪ badFiveClusterPositions M) (badSinglePositions M)
  have u3 := Finset.card_union_le
    (badHeadPositions M ∪ badFiveClusterPositions M ∪ badSinglePositions M)
    (badSmallSnakePositions M)
  omega

/-- For a suitable family `M` with `|M| ≥ 8n - 48`, at least `2n - 522` positions belong to
`goodPositions M`. -/
theorem card_goodPositions_ge {n : ℕ} {M : Finset (Fin n → ℤ)}
    (hM : IsSuitable M) (hcard : 8 * (n : ℤ) - 48 ≤ (M.card : ℤ)) :
    2 * (n : ℤ) - 522 ≤ ((goodPositions M).card : ℤ) := by
  have hbad := card_badPositions_union_le hM hcard
  have hsub :
      badHeadPositions M ∪ badFiveClusterPositions M ∪ badSinglePositions M ∪
        badSmallSnakePositions M ⊆ positions n :=
    Finset.union_subset
      (Finset.union_subset
        (Finset.union_subset (badHeadPositions_subset_positions M)
          (badFiveClusterPositions_subset_positions M))
        (badSinglePositions_subset_positions M))
      (badSmallSnakePositions_subset_positions M)
  rw [goodPositions_def, Finset.card_sdiff_of_subset hsub, card_positions]
  have hle :
      (badHeadPositions M ∪ badFiveClusterPositions M ∪ badSinglePositions M ∪
        badSmallSnakePositions M).card ≤ 2 * n := by
    simpa [card_positions] using Finset.card_le_card hsub
  omega

/-! ### Existence of a doubly 4-used good position and two disjoint serpentaria (Lemma `thm3`) -/

/-- A snake in `M / ~` cannot use both `a` and `-a` simultaneously. -/
theorem IsSnake.not_mem_familyPosSet_neg {n : ℕ} {M S : Finset (Fin n → ℤ)}
    (hM : IsSuitable M) (hS_class : S ∈ quotClasses M) (hS : IsSnake M S)
    {a : Fin n → ℤ} (ha : a ∈ familyPosSet S) : -a ∉ familyPosSet S := by
  intro hneg
  rcases mem_familyPosSet_iff.mp ha with ⟨v₁, hv₁, ha₁⟩
  rcases mem_familyPosSet_iff.mp hneg with ⟨v₂, hv₂, ha₂⟩
  obtain ⟨b₁, hb₁P, hb₁h, hb₁nh, hv₁_eq⟩ := hS.mem_eq_head_add hM hv₁
  obtain ⟨b₂, hb₂P, hb₂h, hb₂nh, hv₂_eq⟩ := hS.mem_eq_head_add hM hv₂
  have hs := snakeHead_spec hS
  have hpos₁ : posSet v₁ = insert b₁ (posSet (snakeHead S)) :=
    hv₁_eq ▸ (add_pos_of_isTernarySeq hs.1 hb₁P hb₁h hb₁nh).2.2
  have hpos₂ : posSet v₂ = insert b₂ (posSet (snakeHead S)) :=
    hv₂_eq ▸ (add_pos_of_isTernarySeq hs.1 hb₂P hb₂h hb₂nh).2.2
  rw [hpos₁, Finset.mem_insert] at ha₁
  rw [hpos₂, Finset.mem_insert] at ha₂
  rcases ha₁ with rfl | hah <;> rcases ha₂ with h2 | hnegh
  · have hv_ne : v₁ ≠ v₂ := by
      intro heq; subst heq; rw [hv₁_eq] at hv₂_eq
      exact neg_ne_self_of_mem_positions hb₁P (h2.trans (add_left_cancel hv₂_eq).symm)
    have hdot3 := quotClasses_pairwise_dot_three hM hS_class hv₁ hv₂ hv_ne
    have haa : a ⬝ᵥ a = 1 := dotProduct_self_of_mem_positions hb₁P
    have hha : snakeHead S ⬝ᵥ a = 0 := by
      have hv1_norm := hM.dotProduct_self ((isSnake_iff.mp hS).1 hv₁)
      rw [hv₁_eq, add_dotProduct, dotProduct_add, dotProduct_add,
        dotProduct_comm a (snakeHead S), hs.2.1, haa] at hv1_norm
      omega
    have hdot_calc : v₁ ⬝ᵥ v₂ = 2 := by
      rw [hv₁_eq, hv₂_eq, ← h2, add_dotProduct, dotProduct_add, dotProduct_add,
        dotProduct_neg, dotProduct_neg, hs.2.1, dotProduct_comm a (snakeHead S), hha, haa]
      ring
    omega
  · exact hb₁nh hnegh
  · exact hb₂nh (by rw [← h2, neg_neg]; exact hah)
  · exact neg_not_mem_posSet hah hnegh

/-- For `n > 309` and `|M| ≥ 8n - 48`, there exists `a ∈ goodPositions M` with
`posUsage M a = 4` and `posUsage M (-a) = 4`. -/
theorem exists_pos_mem_goodPositions_posUsage_four {n : ℕ} {M : Finset (Fin n → ℤ)}
    (hM : IsSuitable M) (hn : 309 < n) (hcard : 8 * (n : ℤ) - 48 ≤ (M.card : ℤ)) :
    ∃ a ∈ goodPositions M, posUsage M a = 4 ∧ posUsage M (-a) = 4 := by
  by_contra hnone
  push Not at hnone
  have hpair_le : ∀ a ∈ goodPositions M, posUsage M a + posUsage M (-a) ≤ 7 := by
    intro a ha
    have haP := goodPositions_subset_positions M ha
    have h1 := posUsage_le_four hM haP
    have h2 := posUsage_le_four hM (neg_mem_positions_iff.mpr haP)
    have hne := hnone a ha
    omega
  have himg : (goodPositions M).image Neg.neg = goodPositions M := by
    ext x; simp only [Finset.mem_image]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ neg_mem_goodPositions_iff.mpr hy,
      fun hx ↦ ⟨-x, neg_mem_goodPositions_iff.mpr hx, neg_neg x⟩⟩
  have hsum_neg :
      ∑ a ∈ goodPositions M, posUsage M (-a) = ∑ a ∈ goodPositions M, posUsage M a := by
    conv_rhs => rw [← himg]
    exact (Finset.sum_image (fun x _ y _ h ↦ neg_inj.mp h)).symm
  have hsum_good_le : 2 * ∑ a ∈ goodPositions M, posUsage M a ≤ 7 * (goodPositions M).card := by
    have hle : ∑ a ∈ goodPositions M, (posUsage M a + posUsage M (-a)) ≤
        7 * (goodPositions M).card := by
      simpa [Finset.sum_const, smul_eq_mul, mul_comm] using Finset.sum_le_sum hpair_le
    rw [Finset.sum_add_distrib, hsum_neg, ← two_mul] at hle
    exact hle
  have hsum_rest_le :
      ∑ a ∈ positions n \ goodPositions M, posUsage M a ≤
        4 * (positions n \ goodPositions M).card := by
    simpa [Finset.sum_const, smul_eq_mul, mul_comm] using
      Finset.sum_le_sum fun a (ha : a ∈ positions n \ goodPositions M) ↦
        posUsage_le_four hM (Finset.sdiff_subset ha)
  have hsplit := Finset.sum_sdiff (goodPositions_subset_positions M) (f := posUsage M)
  have hcard_split :
      (positions n \ goodPositions M).card + (goodPositions M).card = 2 * n := by
    rw [Finset.card_sdiff_of_subset (goodPositions_subset_positions M),
      Nat.sub_add_cancel (Finset.card_le_card (goodPositions_subset_positions M)), card_positions]
  have hgood_ge := card_goodPositions_ge hM hcard
  have hlower := sum_posUsage_ge_card_add hM
  have hnat :
      2 * ∑ a ∈ positions n, posUsage M a ≤
        8 * (positions n \ goodPositions M).card + 7 * (goodPositions M).card := by
    omega
  have h1 :
      (2 * ∑ a ∈ positions n, (posUsage M a : ℤ)) ≤
        8 * ((positions n \ goodPositions M).card : ℤ) + 7 * ((goodPositions M).card : ℤ) := by
    exact_mod_cast hnat
  have h2 :
      ((positions n \ goodPositions M).card : ℤ) + ((goodPositions M).card : ℤ) =
        2 * (n : ℤ) := by
    exact_mod_cast hcard_split
  linarith

private theorem isSerpentarium_filter_of_mem_goodPositions {n : ℕ} {M : Finset (Fin n → ℤ)}
    (hM : IsSuitable M) {a : Fin n → ℤ} (ha : a ∈ goodPositions M) (h4 : posUsage M a = 4) :
    IsSerpentarium M ((quotClasses M).filter fun K ↦ a ∈ familyPosSet K) := by
  set 𝒮 := (quotClasses M).filter fun K ↦ a ∈ familyPosSet K
  have ha_mem := mem_goodPositions_iff.mp ha
  have hsnake_props :
      ∀ S ∈ 𝒮, IsSnake M S ∧ 4 ≤ S.card ∧ snakeHead S + a ∈ S := by
    intro S hS
    rcases Finset.mem_filter.mp hS with ⟨hS_class, haS⟩
    have hSn : IsSnake M S := by
      rcases quotClass_classification hM hS_class with h1 | hSn | hFC
      · exfalso
        have hsing : S ∈ singleClasses M := mem_singleClasses_iff.mpr ⟨hS_class, h1⟩
        rw [singleClasses_eq_image_singleton hM] at hsing
        rcases Finset.mem_image.mp hsing with ⟨v, hv, rfl⟩
        have hav : a ∈ posSet v := by
          rcases mem_familyPosSet_iff.mp haS with ⟨w, hw, haw⟩
          rw [Finset.mem_singleton] at hw
          exact hw ▸ haw
        exact ha_mem.2.2.2.1 (mem_badSinglePositions_iff.mpr
          ⟨v, hv, posSet_subset_signedPosSet v hav⟩)
      · exact hSn
      · exfalso
        have hFC_mem : S ∈ fiveClusterClasses M := mem_fiveClusterClasses_iff.mpr ⟨hS_class, hFC⟩
        exact ha_mem.2.2.1 (mem_badFiveClusterPositions_iff.mpr
          ⟨S, hFC_mem, familyPosSet_subset_signedFamilyPosSet S haS⟩)
    have hS_mem : S ∈ snakeClasses M := mem_snakeClasses_iff.mpr ⟨hS_class, hSn⟩
    have h4_le : 4 ≤ S.card := by
      by_contra hlt
      push Not at hlt
      exact ha_mem.2.2.2.2 (mem_badSmallSnakePositions_iff.mpr
        ⟨S, hS_mem, by omega, familyPosSet_subset_signedFamilyPosSet S haS⟩)
    have ha_not_head : a ∉ posSet (snakeHead S) := fun hah ↦
      ha_mem.2.1 (mem_badHeadPositions_iff.mpr ⟨S, hS_mem, posSet_subset_signedPosSet _ hah⟩)
    rcases mem_familyPosSet_iff.mp haS with ⟨v, hvS, hav⟩
    obtain ⟨b, hbP, hbh, hbnh, hv_eq⟩ := hSn.mem_eq_head_add hM hvS
    have hpos_v : posSet v = insert b (posSet (snakeHead S)) := by
      rw [hv_eq]
      exact (add_pos_of_isTernarySeq (snakeHead_spec hSn).1 hbP hbh hbnh).2.2
    rw [hpos_v, Finset.mem_insert] at hav
    rcases hav with rfl | hah
    · exact ⟨hSn, h4_le, hv_eq ▸ hvS⟩
    · exact absurd hah ha_not_head
  refine isSerpentarium_iff.mpr ⟨Finset.filter_subset _ _, ?_, ?_, ?_⟩
  · rw [← posUsage_def, h4]
  · intro S hS
    exact ⟨(hsnake_props S hS).1, (hsnake_props S hS).2.1⟩
  · intro S₁ hS₁ S₂ hS₂ hne
    have h1 := hsnake_props S₁ hS₁
    have h2 := hsnake_props S₂ hS₂
    have hS₁_class : S₁ ∈ quotClasses M := (Finset.mem_filter.mp hS₁).1
    have hS₂_class : S₂ ∈ quotClasses M := (Finset.mem_filter.mp hS₂).1
    have hdot_v := quotClasses_dot_le_zero_of_ne hM hS₁_class hS₂_class hne h1.2.2 h2.2.2
    have haa : a ⬝ᵥ a = 1 := dotProduct_self_of_mem_positions ha_mem.1
    have hh₁a : snakeHead S₁ ⬝ᵥ a = 0 := by
      have hv1 := hM.dotProduct_self ((isSnake_iff.mp h1.1).1 h1.2.2)
      rw [add_dotProduct, dotProduct_add, dotProduct_add,
        dotProduct_comm a (snakeHead S₁), (snakeHead_spec h1.1).2.1, haa] at hv1
      omega
    have hh₂a : snakeHead S₂ ⬝ᵥ a = 0 := by
      have hv2 := hM.dotProduct_self ((isSnake_iff.mp h2.1).1 h2.2.2)
      rw [add_dotProduct, dotProduct_add, dotProduct_add,
        dotProduct_comm a (snakeHead S₂), (snakeHead_spec h2.1).2.1, haa] at hv2
      omega
    have hcomp_dot : snakeHead S₁ ⬝ᵥ snakeHead S₂ ≤ -1 := by
      rw [add_dotProduct, dotProduct_add, dotProduct_add, hh₁a, dotProduct_comm a (snakeHead S₂),
        hh₂a, haa] at hdot_v
      omega
    exact areCompatibleSnakes_iff.mpr ⟨h1.1, h2.1, hcomp_dot⟩

/-- Explicit-threshold serpentarium existence: if `M` is suitable and `|M| ≥ 8n - 48` with
`n > 309`, then `M` contains two disjoint serpentaria. -/
theorem exists_two_disjoint_serpentaria {n : ℕ} {M : Finset (Fin n → ℤ)}
    (hn : 309 < n) (hM : IsSuitable M) (hcard : 8 * (n : ℤ) - 48 ≤ (M.card : ℤ)) :
    ∃ 𝒮₁ 𝒮₂ : Finset (Finset (Fin n → ℤ)),
      IsSerpentarium M 𝒮₁ ∧ IsSerpentarium M 𝒮₂ ∧ Disjoint 𝒮₁ 𝒮₂ := by
  obtain ⟨a, ha, hpos_a, hpos_neg⟩ :=
    exists_pos_mem_goodPositions_posUsage_four hM hn hcard
  have hneg_ha : -a ∈ goodPositions M := neg_mem_goodPositions_iff.mpr ha
  have hS₁_serp := isSerpentarium_filter_of_mem_goodPositions hM ha hpos_a
  refine ⟨(quotClasses M).filter fun K ↦ a ∈ familyPosSet K,
    (quotClasses M).filter fun K ↦ -a ∈ familyPosSet K,
    hS₁_serp, isSerpentarium_filter_of_mem_goodPositions hM hneg_ha hpos_neg, ?_⟩
  rw [Finset.disjoint_left]
  intro S hS₁ hS₂
  have hS_class : S ∈ quotClasses M := (Finset.mem_filter.mp hS₁).1
  have haS : a ∈ familyPosSet S := (Finset.mem_filter.mp hS₁).2
  have hnegS : -a ∈ familyPosSet S := (Finset.mem_filter.mp hS₂).2
  have hSn : IsSnake M S := ((isSerpentarium_iff.mp hS₁_serp).2.2.1 S hS₁).1
  exact hSn.not_mem_familyPosSet_neg hM hS_class haS hnegS

/-- Asymptotic serpentarium existence: there exists `n₀` such that for all `n > n₀`, any suitable
family `M` with `|M| ≥ 8n - 48` contains two disjoint serpentaria. -/
theorem exists_two_disjoint_serpentaria_eventually :
    ∃ n₀ : ℕ, ∀ {n : ℕ} {M : Finset (Fin n → ℤ)},
      n₀ < n → IsSuitable M → 8 * (n : ℤ) - 48 ≤ (M.card : ℤ) →
        ∃ 𝒮₁ 𝒮₂ : Finset (Finset (Fin n → ℤ)),
          IsSerpentarium M 𝒮₁ ∧ IsSerpentarium M 𝒮₂ ∧ Disjoint 𝒮₁ 𝒮₂ :=
  ⟨309, fun hn hM hcard ↦ exists_two_disjoint_serpentaria hn hM hcard⟩

end Papers.arxiv_2606_12178
