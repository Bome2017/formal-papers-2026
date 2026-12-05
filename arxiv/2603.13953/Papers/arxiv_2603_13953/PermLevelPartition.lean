module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damjana Kokol Bukovšek, Blaž Mojškerc,
   Nik Stopar, "Random discrete copulas", arXiv:2603.13953, https://arxiv.org/abs/2603.13953,
   DOI: https://doi.org/10.1016/j.fss.2026.110101. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_13953.RandomPermutationCopula

/-!
# Permutation Checkerboard Extension and Five-Part Level Set Partition

This module defines the bilinear extension `\widehat{X}_k(u, v)` of the random permutation
discrete copula `X_k` over the unit square `[0, 1]²`, proves its cellwise bilinear expansion and
expected value `\mathbb{E}[\widehat{X}_k(u, v)] = u v`, constructs the five-part partition
`L_{ij\ell}^1, \dots, L_{ij\ell}^5` of `L_{ij\ell}` (`i, j < k`), and establishes the exact
corner-value characterizations of each part under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2603.13953».randomPermCheckerboard`,
  `Papers.«arxiv-2603.13953».randomPermCheckerboard_eq_bilinear`,
  `Papers.«arxiv-2603.13953».expected_randomPermCheckerboard`: random permutation checkerboard
  copula `\widehat{X}_k(u, v)`, cellwise bilinear interpolation, and expectation `u v`.
* `Papers.«arxiv-2603.13953».permLevelPart1`, ..., `Papers.«arxiv-2603.13953».permLevelPart5`,
  `Papers.«arxiv-2603.13953».pairwiseDisjoint_permLevelPart`,
  `Papers.«arxiv-2603.13953».union_permLevelPart_eq`: five-subset partition of `L_{ij\ell}`.
* `Papers.«arxiv-2603.13953».mem_permLevelPart1_iff_corners`, ...,
  `Papers.«arxiv-2603.13953».mem_permLevelPart5_iff_corners`: exact corner-value characterizations
  of `L_{ij\ell}^1, \dots, L_{ij\ell}^5`.

## Source correspondence

* Section 5 (`Random_discrete_copulas_revision_2.tex`, `arXiv:2603.13953v3`):
  random checkerboard copula `\widehat{X}_k(u, v)`, expectation `u v`, and five-part level-set
  partition `L_{ij\ell}^1, \dots, L_{ij\ell}^5`.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_13953

open Finset Function MeasureTheory ProbabilityTheory Set

/-! ### 1. Random Permutation Checkerboard Copula `\widehat{X}_k` and Expectation -/

section RandomPermCheckerboard

/-- The **random permutation checkerboard copula** `\widehat{X}_k(u, v)(C) = \widehat{C}(u, v)`,
defined as the piecewise bilinear extension of `C : DiscreteCopula k` evaluated at `(u, v)`. -/
def randomPermCheckerboard (k : ℕ) [NeZero k] (u v : unitInterval) (C : DiscreteCopula k) : ℝ :=
  C.checkerboard u v

/-- Definitional unfolding of `randomPermCheckerboard`. -/
theorem randomPermCheckerboard_def (k : ℕ) [NeZero k] (u v : unitInterval) :
    randomPermCheckerboard k u v = fun C ↦ C.checkerboard u v := (rfl)

/-- Pointwise evaluation of `randomPermCheckerboard`. -/
@[simp] theorem randomPermCheckerboard_apply (k : ℕ) [NeZero k] (u v : unitInterval)
    (C : DiscreteCopula k) :
    randomPermCheckerboard k u v C = C.checkerboard u v := (rfl)

/-- On the equidistant mesh `\Delta_k`, `\widehat{X}_k(u, v)` agrees with `X_k(u, v)`. -/
theorem randomPermCheckerboard_eq_randomPermCopula_of_mem {k : ℕ} [NeZero k] {u v : unitInterval}
    (hu : u ∈ discreteGrid k) (hv : v ∈ discreteGrid k) (C : DiscreteCopula k) :
    randomPermCheckerboard k u v C = randomPermCopula k u v C := by
  rw [randomPermCheckerboard_apply, DiscreteCopula.checkerboard_eq_evalMesh_of_mem C hu hv,
    randomPermCopula_apply]

/-- **Bilinear expansion of `\widehat{X}_k(u, v)`** across the four cell corners of
`(finCellIndex k u, finCellIndex k v)`. -/
theorem randomPermCheckerboard_eq_bilinear {k : ℕ} [NeZero k] (u v : unitInterval)
    (C : DiscreteCopula k) :
    let i := finCellIndex k u
    let j := finCellIndex k v
    let t := finCellFrac k u
    let s := finCellFrac k v
    randomPermCheckerboard k u v C =
      (1 - t) * (1 - s) *
          randomPermCopula k (copulaGridPoint k i.castSucc) (copulaGridPoint k j.castSucc) C +
        t * (1 - s) *
          randomPermCopula k (copulaGridPoint k i.succ) (copulaGridPoint k j.castSucc) C +
        (1 - t) * s *
          randomPermCopula k (copulaGridPoint k i.castSucc) (copulaGridPoint k j.succ) C +
        t * s *
          randomPermCopula k (copulaGridPoint k i.succ) (copulaGridPoint k j.succ) C := by
  simp only [randomPermCheckerboard_apply, randomPermCopula_copulaGridPoint]
  exact C.checkerboard_eq_bilinear u v

/-- **Bilinear expansion of `\widehat{X}_k(u, v)`** on `[0, 1)²` using floor coordinates
`i = ⌊k u⌋₊`, `j = ⌊k v⌋₊` and fractional coordinates `t = k u - i`, `s = k v - j`. -/
theorem randomPermCheckerboard_eq_bilinear_of_lt_one {k : ℕ} [NeZero k] {u v : unitInterval}
    (hu : (u : ℝ) < 1) (hv : (v : ℝ) < 1) (C : DiscreteCopula k) :
    let i : Fin k := ⟨⌊(k : ℝ) * u⌋₊, floor_mul_lt_of_lt_one k hu⟩
    let j : Fin k := ⟨⌊(k : ℝ) * v⌋₊, floor_mul_lt_of_lt_one k hv⟩
    let t : ℝ := (k : ℝ) * u - ⌊(k : ℝ) * u⌋₊
    let s : ℝ := (k : ℝ) * v - ⌊(k : ℝ) * v⌋₊
    randomPermCheckerboard k u v C =
      (1 - t) * (1 - s) *
          randomPermCopula k (copulaGridPoint k i.castSucc) (copulaGridPoint k j.castSucc) C +
        t * (1 - s) *
          randomPermCopula k (copulaGridPoint k i.succ) (copulaGridPoint k j.castSucc) C +
        (1 - t) * s *
          randomPermCopula k (copulaGridPoint k i.castSucc) (copulaGridPoint k j.succ) C +
        t * s *
          randomPermCopula k (copulaGridPoint k i.succ) (copulaGridPoint k j.succ) C := by
  simp only [randomPermCheckerboard_apply, randomPermCopula_copulaGridPoint]
  exact C.checkerboard_eq_bilinear_of_lt_one hu hv

/-- Every value of `randomPermCheckerboard k u v C` lies in `Set.Icc 0 1`. -/
theorem randomPermCheckerboard_mem_Icc {k : ℕ} [NeZero k] (u v : unitInterval)
    (C : DiscreteCopula k) :
    randomPermCheckerboard k u v C ∈ Set.Icc 0 1 :=
  C.checkerboard.mem_Icc u v

private lemma integral_four_perm {k : ℕ} [NeZero k] (w₀ w₁ w₂ w₃ : ℝ)
    (f₀ f₁ f₂ f₃ : DiscreteCopula k → ℝ) :
    ∫ C, (w₀ * f₀ C + w₁ * f₁ C + w₂ * f₂ C + w₃ * f₃ C) ∂permCopulaMeasure k =
      w₀ * (∫ C, f₀ C ∂permCopulaMeasure k) + w₁ * (∫ C, f₁ C ∂permCopulaMeasure k) +
        w₂ * (∫ C, f₂ C ∂permCopulaMeasure k) + w₃ * (∫ C, f₃ C ∂permCopulaMeasure k) := by
  have h₀ : Integrable (fun C ↦ w₀ * f₀ C) (permCopulaMeasure k) := integrable_permCopulaMeasure _
  have h₁ : Integrable (fun C ↦ w₁ * f₁ C) (permCopulaMeasure k) := integrable_permCopulaMeasure _
  have h₂ : Integrable (fun C ↦ w₂ * f₂ C) (permCopulaMeasure k) := integrable_permCopulaMeasure _
  have h₃ : Integrable (fun C ↦ w₃ * f₃ C) (permCopulaMeasure k) := integrable_permCopulaMeasure _
  have h₀₁ : Integrable (fun C ↦ w₀ * f₀ C + w₁ * f₁ C) (permCopulaMeasure k) := h₀.add h₁
  have h₀₁₂ : Integrable (fun C ↦ w₀ * f₀ C + w₁ * f₁ C + w₂ * f₂ C) (permCopulaMeasure k) :=
    h₀₁.add h₂
  rw [integral_add h₀₁₂ h₃, integral_add h₀₁ h₂, integral_add h₀ h₁]
  simp only [integral_const_mul]

/-- **Expected value of `\widehat{X}_k(u, v)`**: for every `(u, v) : unitInterval²`,
`\mathbb{E}[\widehat{X}_k(u, v)] = u v`. -/
theorem expected_randomPermCheckerboard {k : ℕ} [NeZero k] (u v : unitInterval) :
    ∫ C, randomPermCheckerboard k u v C ∂permCopulaMeasure k = (u : ℝ) * v := by
  let i := finCellIndex k u
  let j := finCellIndex k v
  let t := finCellFrac k u
  let s := finCellFrac k v
  simp_rw [randomPermCheckerboard_eq_bilinear u v]
  rw [integral_four_perm, expected_randomPermCopula_copulaGridPoint,
    expected_randomPermCopula_copulaGridPoint, expected_randomPermCopula_copulaGridPoint,
    expected_randomPermCopula_copulaGridPoint,
    coe_eq_finCellIndex_add_finCellFrac k u, coe_eq_finCellIndex_add_finCellFrac k v]
  simp only [coe_copulaGridPoint, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  change (1 - t) * (1 - s) * (((i : ℝ) / k) * ((j : ℝ) / k)) +
      t * (1 - s) * ((((i : ℝ) + 1) / k) * ((j : ℝ) / k)) +
      (1 - t) * s * (((i : ℝ) / k) * (((j : ℝ) + 1) / k)) +
      t * s * ((((i : ℝ) + 1) / k) * (((j : ℝ) + 1) / k)) =
    ((i : ℝ) / k + t / k) * ((j : ℝ) / k + s / k)
  field_simp [hk]
  ring

end RandomPermCheckerboard

/-! ### 2. Five-Subset Partition `L_{ij\ell}^1 .. L_{ij\ell}^5` and Corner Characterizations -/

section FivePartition

/-- Part 1 of `L_{ij\ell}`: `{π ∈ L_{ij\ell} | π(i) < j ∧ π⁻¹(j) < i}` (0-based `Fin k`). -/
def permLevelPart1 (k : ℕ) (i j : Fin k) (ℓ : ℕ) : Finset (Equiv.Perm (Fin k)) :=
  (permLevelSet k i j ℓ).filter fun π ↦ (π i : ℕ) < j ∧ (π.symm j : ℕ) < i

/-- Part 2 of `L_{ij\ell}`: `{π ∈ L_{ij\ell} | π(i) < j ∧ i < π⁻¹(j)}` (0-based `Fin k`). -/
def permLevelPart2 (k : ℕ) (i j : Fin k) (ℓ : ℕ) : Finset (Equiv.Perm (Fin k)) :=
  (permLevelSet k i j ℓ).filter fun π ↦ (π i : ℕ) < j ∧ (i : ℕ) < π.symm j

/-- Part 3 of `L_{ij\ell}`: `{π ∈ L_{ij\ell} | j < π(i) ∧ π⁻¹(j) < i}` (0-based `Fin k`). -/
def permLevelPart3 (k : ℕ) (i j : Fin k) (ℓ : ℕ) : Finset (Equiv.Perm (Fin k)) :=
  (permLevelSet k i j ℓ).filter fun π ↦ (j : ℕ) < π i ∧ (π.symm j : ℕ) < i

/-- Part 4 of `L_{ij\ell}`: `{π ∈ L_{ij\ell} | j < π(i) ∧ i < π⁻¹(j)}` (0-based `Fin k`). -/
def permLevelPart4 (k : ℕ) (i j : Fin k) (ℓ : ℕ) : Finset (Equiv.Perm (Fin k)) :=
  (permLevelSet k i j ℓ).filter fun π ↦ (j : ℕ) < π i ∧ (i : ℕ) < π.symm j

/-- Part 5 of `L_{ij\ell}`: `{π ∈ L_{ij\ell} | π(i) = j}` (0-based `Fin k`). -/
def permLevelPart5 (k : ℕ) (i j : Fin k) (ℓ : ℕ) : Finset (Equiv.Perm (Fin k)) :=
  (permLevelSet k i j ℓ).filter fun π ↦ π i = j

/-- Definitional unfolding of `permLevelPart1`. -/
theorem permLevelPart1_def (k : ℕ) (i j : Fin k) (ℓ : ℕ) : permLevelPart1 k i j ℓ =
    (permLevelSet k i j ℓ).filter fun π ↦ (π i : ℕ) < j ∧ (π.symm j : ℕ) < i := (rfl)

/-- Definitional unfolding of `permLevelPart2`. -/
theorem permLevelPart2_def (k : ℕ) (i j : Fin k) (ℓ : ℕ) : permLevelPart2 k i j ℓ =
    (permLevelSet k i j ℓ).filter fun π ↦ (π i : ℕ) < j ∧ (i : ℕ) < π.symm j := (rfl)

/-- Definitional unfolding of `permLevelPart3`. -/
theorem permLevelPart3_def (k : ℕ) (i j : Fin k) (ℓ : ℕ) : permLevelPart3 k i j ℓ =
    (permLevelSet k i j ℓ).filter fun π ↦ (j : ℕ) < π i ∧ (π.symm j : ℕ) < i := (rfl)

/-- Definitional unfolding of `permLevelPart4`. -/
theorem permLevelPart4_def (k : ℕ) (i j : Fin k) (ℓ : ℕ) : permLevelPart4 k i j ℓ =
    (permLevelSet k i j ℓ).filter fun π ↦ (j : ℕ) < π i ∧ (i : ℕ) < π.symm j := (rfl)

/-- Definitional unfolding of `permLevelPart5`. -/
theorem permLevelPart5_def (k : ℕ) (i j : Fin k) (ℓ : ℕ) : permLevelPart5 k i j ℓ =
    (permLevelSet k i j ℓ).filter fun π ↦ π i = j := (rfl)

/-- Membership characterization for `permLevelPart1`. -/
@[simp] theorem mem_permLevelPart1_iff {k : ℕ} {i j : Fin k} {ℓ : ℕ} {π : Equiv.Perm (Fin k)} :
    π ∈ permLevelPart1 k i j ℓ ↔
      π ∈ permLevelSet k i j ℓ ∧ (π i : ℕ) < j ∧ (π.symm j : ℕ) < i := by
  simp [permLevelPart1_def]

/-- Membership characterization for `permLevelPart2`. -/
@[simp] theorem mem_permLevelPart2_iff {k : ℕ} {i j : Fin k} {ℓ : ℕ} {π : Equiv.Perm (Fin k)} :
    π ∈ permLevelPart2 k i j ℓ ↔
      π ∈ permLevelSet k i j ℓ ∧ (π i : ℕ) < j ∧ (i : ℕ) < π.symm j := by
  simp [permLevelPart2_def]

/-- Membership characterization for `permLevelPart3`. -/
@[simp] theorem mem_permLevelPart3_iff {k : ℕ} {i j : Fin k} {ℓ : ℕ} {π : Equiv.Perm (Fin k)} :
    π ∈ permLevelPart3 k i j ℓ ↔
      π ∈ permLevelSet k i j ℓ ∧ (j : ℕ) < π i ∧ (π.symm j : ℕ) < i := by
  simp [permLevelPart3_def]

/-- Membership characterization for `permLevelPart4`. -/
@[simp] theorem mem_permLevelPart4_iff {k : ℕ} {i j : Fin k} {ℓ : ℕ} {π : Equiv.Perm (Fin k)} :
    π ∈ permLevelPart4 k i j ℓ ↔
      π ∈ permLevelSet k i j ℓ ∧ (j : ℕ) < π i ∧ (i : ℕ) < π.symm j := by
  simp [permLevelPart4_def]

/-- Membership characterization for `permLevelPart5`. -/
@[simp] theorem mem_permLevelPart5_iff {k : ℕ} {i j : Fin k} {ℓ : ℕ} {π : Equiv.Perm (Fin k)} :
    π ∈ permLevelPart5 k i j ℓ ↔ π ∈ permLevelSet k i j ℓ ∧ π i = j := by
  simp [permLevelPart5_def]

/-- The five parts `L_{ij\ell}^1 .. L_{ij\ell}^5` are pairwise disjoint. -/
theorem pairwiseDisjoint_permLevelPart (k : ℕ) (i j : Fin k) (ℓ : ℕ) :
    Disjoint (permLevelPart1 k i j ℓ) (permLevelPart2 k i j ℓ) ∧
      Disjoint (permLevelPart1 k i j ℓ) (permLevelPart3 k i j ℓ) ∧
      Disjoint (permLevelPart1 k i j ℓ) (permLevelPart4 k i j ℓ) ∧
      Disjoint (permLevelPart1 k i j ℓ) (permLevelPart5 k i j ℓ) ∧
      Disjoint (permLevelPart2 k i j ℓ) (permLevelPart3 k i j ℓ) ∧
      Disjoint (permLevelPart2 k i j ℓ) (permLevelPart4 k i j ℓ) ∧
      Disjoint (permLevelPart2 k i j ℓ) (permLevelPart5 k i j ℓ) ∧
      Disjoint (permLevelPart3 k i j ℓ) (permLevelPart4 k i j ℓ) ∧
      Disjoint (permLevelPart3 k i j ℓ) (permLevelPart5 k i j ℓ) ∧
      Disjoint (permLevelPart4 k i j ℓ) (permLevelPart5 k i j ℓ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · rw [Finset.disjoint_left]
    intro π h₁ h₂
    simp only [mem_permLevelPart1_iff, mem_permLevelPart2_iff, mem_permLevelPart3_iff,
      mem_permLevelPart4_iff, mem_permLevelPart5_iff] at h₁ h₂
    have hsym : π i = j ↔ π.symm j = i := ⟨fun h ↦ by simp [← h], fun h ↦ by simp [← h]⟩
    omega

/-- The disjoint union of `L_{ij\ell}^1 .. L_{ij\ell}^5` equals `permLevelSet k i j ℓ`. -/
theorem union_permLevelPart_eq (k : ℕ) (i j : Fin k) (ℓ : ℕ) :
    permLevelPart1 k i j ℓ ∪ permLevelPart2 k i j ℓ ∪ permLevelPart3 k i j ℓ ∪
        permLevelPart4 k i j ℓ ∪ permLevelPart5 k i j ℓ =
      permLevelSet k i j ℓ := by
  ext π
  simp only [Finset.mem_union, mem_permLevelPart1_iff, mem_permLevelPart2_iff,
    mem_permLevelPart3_iff, mem_permLevelPart4_iff, mem_permLevelPart5_iff]
  constructor
  · rintro ((((h | h) | h) | h) | h) <;> exact h.1
  · intro h
    rcases lt_trichotomy (π i : ℕ) (j : ℕ) with hpi | hpi | hpi
    · have hne : π.symm j ≠ i := fun he ↦ hpi.ne (by simp [← he])
      have hne' : (π.symm j : ℕ) ≠ (i : ℕ) := fun he ↦ hne (Fin.ext he)
      rcases lt_or_gt_of_ne hne' with hsym | hsym
      · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨h, hpi, hsym⟩)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨h, hpi, hsym⟩)))
    · exact Or.inr ⟨h, Fin.ext hpi⟩
    · have hne : π.symm j ≠ i := fun he ↦ hpi.ne' (by simp [← he])
      have hne' : (π.symm j : ℕ) ≠ (i : ℕ) := fun he ↦ hne (Fin.ext he)
      rcases lt_or_gt_of_ne hne' with hsym | hsym
      · exact Or.inl (Or.inl (Or.inr ⟨h, hpi, hsym⟩))
      · exact Or.inl (Or.inr ⟨h, hpi, hsym⟩)

/-- Sum of cardinalities of the five parts `L_{ij\ell}^1 .. L_{ij\ell}^5` equals
`(permLevelSet k i j ℓ).card`. -/
theorem sum_card_permLevelPart_eq (k : ℕ) (i j : Fin k) (ℓ : ℕ) :
    (permLevelPart1 k i j ℓ).card + (permLevelPart2 k i j ℓ).card +
        (permLevelPart3 k i j ℓ).card + (permLevelPart4 k i j ℓ).card +
        (permLevelPart5 k i j ℓ).card =
      (permLevelSet k i j ℓ).card := by
  obtain ⟨d12, d13, d14, d15, d23, d24, d25, d34, d35, d45⟩ :=
    pairwiseDisjoint_permLevelPart k i j ℓ
  rw [← union_permLevelPart_eq,
    Finset.card_union_of_disjoint (by simp [d15, d25, d35, d45]),
    Finset.card_union_of_disjoint (by simp [d14, d24, d34]),
    Finset.card_union_of_disjoint (by simp [d13, d23]),
    Finset.card_union_of_disjoint d12]

private lemma card_filter_succ_left_nat {k : ℕ} (i : Fin k) (j : ℕ) (π : Equiv.Perm (Fin k)) :
    (Finset.univ.filter fun a : Fin k ↦ (a : ℕ) < (i : ℕ) + 1 ∧ (π a : ℕ) < j).card =
      (Finset.univ.filter fun a : Fin k ↦ (a : ℕ) < i ∧ (π a : ℕ) < j).card +
        if (π i : ℕ) < j then 1 else 0 := by
  have hsplit : (Finset.univ.filter fun a : Fin k ↦ (a : ℕ) < (i : ℕ) + 1 ∧ (π a : ℕ) < j) =
      (Finset.univ.filter fun a : Fin k ↦ (a : ℕ) < i ∧ (π a : ℕ) < j) ∪
        (if (π i : ℕ) < j then {i} else ∅) := by
    ext a
    split_ifs with hp
    · simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      refine ⟨fun ⟨ha, hpa⟩ ↦ (lt_or_eq_of_le (Nat.lt_succ_iff.mp ha)).imp
        (fun hlt ↦ ⟨hlt, hpa⟩) Fin.ext, ?_⟩
      rintro (⟨hlt, hpa⟩ | rfl)
      · exact ⟨Nat.lt_succ_of_lt hlt, hpa⟩
      · exact ⟨Nat.lt_succ_self _, hp⟩
    · simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, or_false]
      refine ⟨fun ⟨ha, hpa⟩ ↦ ⟨?_, hpa⟩, fun ⟨ha, hpa⟩ ↦ ⟨Nat.lt_succ_of_lt ha, hpa⟩⟩
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp ha) with hlt | heq
      · exact hlt
      · exact absurd (Fin.ext heq ▸ hpa) hp
  rw [hsplit, Finset.card_union_of_disjoint]
  · split_ifs <;> simp
  · split_ifs
    · simp [Finset.disjoint_singleton_right]
    · simp

private lemma card_filter_succ_right_nat {k : ℕ} (i : ℕ) (j : Fin k) (π : Equiv.Perm (Fin k)) :
    (Finset.univ.filter fun a : Fin k ↦ (a : ℕ) < i ∧ (π a : ℕ) < (j : ℕ) + 1).card =
      (Finset.univ.filter fun a : Fin k ↦ (a : ℕ) < i ∧ (π a : ℕ) < j).card +
        if (π.symm j : ℕ) < i then 1 else 0 := by
  have hsplit : (Finset.univ.filter fun a : Fin k ↦ (a : ℕ) < i ∧ (π a : ℕ) < (j : ℕ) + 1) =
      (Finset.univ.filter fun a : Fin k ↦ (a : ℕ) < i ∧ (π a : ℕ) < j) ∪
        (if (π.symm j : ℕ) < i then {π.symm j} else ∅) := by
    ext a
    split_ifs with hp
    · simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · intro ⟨ha, hpa⟩
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hpa) with hlt | heq
        · exact Or.inl ⟨ha, hlt⟩
        · exact Or.inr (π.injective (by simp [Fin.ext heq]))
      · rintro (⟨ha, hlt⟩ | rfl)
        · exact ⟨ha, Nat.lt_succ_of_lt hlt⟩
        · exact ⟨hp, by simp⟩
    · simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, or_false]
      refine ⟨fun ⟨ha, hpa⟩ ↦ ⟨ha, ?_⟩, fun ⟨ha, hpa⟩ ↦ ⟨ha, Nat.lt_succ_of_lt hpa⟩⟩
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hpa) with hlt | heq
      · exact hlt
      · have : π.symm j = a := π.injective (by simp [(Fin.ext heq).symm])
        exact absurd (this ▸ ha) hp
  rw [hsplit, Finset.card_union_of_disjoint]
  · split_ifs <;> simp
  · split_ifs
    · simp [Finset.disjoint_singleton_right]
    · simp

private lemma corners_eq_nat_iff {k : ℕ} [NeZero k] (i j : Fin k) {ℓ : ℕ}
    {π : Equiv.Perm (Fin k)} (hπ : π ∈ permLevelSet k i j ℓ) (a b c : ℕ) :
    (discreteCopulaPerm k π i.succ j.castSucc = (a : ℝ) / k ∧
        discreteCopulaPerm k π i.castSucc j.succ = (b : ℝ) / k ∧
        discreteCopulaPerm k π i.succ j.succ = (c : ℝ) / k) ↔
      ((ℓ + (if (π i : ℕ) < j then 1 else 0) = a) ∧
        (ℓ + (if (π.symm j : ℕ) < i then 1 else 0) = b) ∧
        (ℓ + (if (π.symm j : ℕ) < i then 1 else 0) +
          (if (π i : ℕ) < (j : ℕ) + 1 then 1 else 0) = c)) := by
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  have hL := mem_permLevelSet_iff.mp hπ
  simp only [discreteCopulaPerm_apply, Fin.val_succ, Fin.val_castSucc, div_left_inj₀ hk,
    Nat.cast_inj, card_filter_succ_left_nat, card_filter_succ_right_nat, hL]

private lemma corner_indicators_iff {k : ℕ} (i j : Fin k) (ℓ : ℕ) (π : Equiv.Perm (Fin k)) :
    let a₁ := if (π i : ℕ) < j then 1 else 0
    let a₂ := if (π.symm j : ℕ) < i then 1 else 0
    let a₃ := if (π i : ℕ) < (j : ℕ) + 1 then 1 else 0
    ((π i : ℕ) < j ∧ (π.symm j : ℕ) < i ↔
        ℓ + a₁ = ℓ + 1 ∧ ℓ + a₂ = ℓ + 1 ∧ ℓ + a₂ + a₃ = ℓ + 2) ∧
      ((π i : ℕ) < j ∧ (i : ℕ) < π.symm j ↔
        ℓ + a₁ = ℓ + 1 ∧ ℓ + a₂ = ℓ ∧ ℓ + a₂ + a₃ = ℓ + 1) ∧
      ((j : ℕ) < π i ∧ (π.symm j : ℕ) < i ↔
        ℓ + a₁ = ℓ ∧ ℓ + a₂ = ℓ + 1 ∧ ℓ + a₂ + a₃ = ℓ + 1) ∧
      ((j : ℕ) < π i ∧ (i : ℕ) < π.symm j ↔
        ℓ + a₁ = ℓ ∧ ℓ + a₂ = ℓ ∧ ℓ + a₂ + a₃ = ℓ) ∧
      (π i = j ↔
        ℓ + a₁ = ℓ ∧ ℓ + a₂ = ℓ ∧ ℓ + a₂ + a₃ = ℓ + 1) := by
  have hne : π i = j ↔ π.symm j = i := ⟨fun h ↦ by simp [← h], fun h ↦ by simp [← h]⟩
  rcases lt_trichotomy (π i : ℕ) (j : ℕ) with hpi | hpi | hpi
  · have hns : (π.symm j : ℕ) ≠ i := fun h ↦ hpi.ne (congrArg Fin.val (hne.mpr (Fin.ext h)))
    rcases lt_or_gt_of_ne hns with hsym | hsym
    · simp [hpi, hsym, Nat.lt_succ_of_lt hpi]; omega
    · simp [hpi, not_lt_of_gt hsym, Nat.lt_succ_of_lt hpi]; omega
  · have hpi' : π i = j := Fin.ext hpi
    have hsym' : (π.symm j : ℕ) = i := congrArg Fin.val (hne.mp hpi')
    simp [hpi', hsym']
  · have hns : (π.symm j : ℕ) ≠ i := fun h ↦ hpi.ne' (congrArg Fin.val (hne.mpr (Fin.ext h)))
    rcases lt_or_gt_of_ne hns with hsym | hsym
    · simp [not_lt_of_gt hpi, hsym, show ¬ (π i : ℕ) < (j : ℕ) + 1 by omega]; omega
    · simp [not_lt_of_gt hpi, not_lt_of_gt hsym, show ¬ (π i : ℕ) < (j : ℕ) + 1 by omega]; omega

/-- Corner characterization of `permLevelPart1 k i j ℓ` for `π ∈ permLevelSet k i j ℓ`. -/
theorem mem_permLevelPart1_iff_corners {k : ℕ} [NeZero k] (i j : Fin k) {ℓ : ℕ}
    {π : Equiv.Perm (Fin k)} (hπ : π ∈ permLevelSet k i j ℓ) :
    π ∈ permLevelPart1 k i j ℓ ↔
      discreteCopulaPerm k π i.succ j.castSucc = ((ℓ + 1 : ℕ) : ℝ) / k ∧
        discreteCopulaPerm k π i.castSucc j.succ = ((ℓ + 1 : ℕ) : ℝ) / k ∧
        discreteCopulaPerm k π i.succ j.succ = ((ℓ + 2 : ℕ) : ℝ) / k := by
  rw [mem_permLevelPart1_iff, and_iff_right hπ, corners_eq_nat_iff i j hπ]
  exact (corner_indicators_iff i j ℓ π).1

/-- Corner characterization of `permLevelPart2 k i j ℓ` for `π ∈ permLevelSet k i j ℓ`. -/
theorem mem_permLevelPart2_iff_corners {k : ℕ} [NeZero k] (i j : Fin k) {ℓ : ℕ}
    {π : Equiv.Perm (Fin k)} (hπ : π ∈ permLevelSet k i j ℓ) :
    π ∈ permLevelPart2 k i j ℓ ↔
      discreteCopulaPerm k π i.succ j.castSucc = ((ℓ + 1 : ℕ) : ℝ) / k ∧
        discreteCopulaPerm k π i.castSucc j.succ = (ℓ : ℝ) / k ∧
        discreteCopulaPerm k π i.succ j.succ = ((ℓ + 1 : ℕ) : ℝ) / k := by
  rw [mem_permLevelPart2_iff, and_iff_right hπ, corners_eq_nat_iff i j hπ]
  exact (corner_indicators_iff i j ℓ π).2.1

/-- Corner characterization of `permLevelPart3 k i j ℓ` for `π ∈ permLevelSet k i j ℓ`. -/
theorem mem_permLevelPart3_iff_corners {k : ℕ} [NeZero k] (i j : Fin k) {ℓ : ℕ}
    {π : Equiv.Perm (Fin k)} (hπ : π ∈ permLevelSet k i j ℓ) :
    π ∈ permLevelPart3 k i j ℓ ↔
      discreteCopulaPerm k π i.succ j.castSucc = (ℓ : ℝ) / k ∧
        discreteCopulaPerm k π i.castSucc j.succ = ((ℓ + 1 : ℕ) : ℝ) / k ∧
        discreteCopulaPerm k π i.succ j.succ = ((ℓ + 1 : ℕ) : ℝ) / k := by
  rw [mem_permLevelPart3_iff, and_iff_right hπ, corners_eq_nat_iff i j hπ]
  exact (corner_indicators_iff i j ℓ π).2.2.1

/-- Corner characterization of `permLevelPart4 k i j ℓ` for `π ∈ permLevelSet k i j ℓ`. -/
theorem mem_permLevelPart4_iff_corners {k : ℕ} [NeZero k] (i j : Fin k) {ℓ : ℕ}
    {π : Equiv.Perm (Fin k)} (hπ : π ∈ permLevelSet k i j ℓ) :
    π ∈ permLevelPart4 k i j ℓ ↔
      discreteCopulaPerm k π i.succ j.castSucc = (ℓ : ℝ) / k ∧
        discreteCopulaPerm k π i.castSucc j.succ = (ℓ : ℝ) / k ∧
        discreteCopulaPerm k π i.succ j.succ = (ℓ : ℝ) / k := by
  rw [mem_permLevelPart4_iff, and_iff_right hπ, corners_eq_nat_iff i j hπ]
  exact (corner_indicators_iff i j ℓ π).2.2.2.1

/-- Corner characterization of `permLevelPart5 k i j ℓ` for `π ∈ permLevelSet k i j ℓ`. -/
theorem mem_permLevelPart5_iff_corners {k : ℕ} [NeZero k] (i j : Fin k) {ℓ : ℕ}
    {π : Equiv.Perm (Fin k)} (hπ : π ∈ permLevelSet k i j ℓ) :
    π ∈ permLevelPart5 k i j ℓ ↔
      discreteCopulaPerm k π i.succ j.castSucc = (ℓ : ℝ) / k ∧
        discreteCopulaPerm k π i.castSucc j.succ = (ℓ : ℝ) / k ∧
        discreteCopulaPerm k π i.succ j.succ = ((ℓ + 1 : ℕ) : ℝ) / k := by
  rw [mem_permLevelPart5_iff, and_iff_right hπ, corners_eq_nat_iff i j hπ]
  exact (corner_indicators_iff i j ℓ π).2.2.2.2

end FivePartition

end Papers.arxiv_2603_13953
