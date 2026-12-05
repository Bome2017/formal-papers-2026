module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Zhu, "On a Conjecture of D. B.
   Shapiro", arXiv:2606.10391, https://arxiv.org/abs/2606.10391. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_10391/README.md.
-/

public import Papers.arxiv_2606_10391.Restriction

/-!
# Yiu's `[10, 10, 16]_ℤ` Composition Matrix and Signing Uniqueness

This module connects the explicit `10 × 10` matrix and bilinear forms `z₁, …, z₁₆` from Section 4
of Jun Zhu's *On a Conjecture of D. B. Shapiro* (`arXiv:2606.10391`) to the canonical
`Matrix.yiuIntercalateMatrix` and `Matrix.yiuIntercalateSign` from
`PaperLib.LinearAlgebra.QuadraticForm.IntercalateMatrix`, proves `FormulaEquiv` transport
lemmas under row/column/color permutations and sign flips, and proves that any consistent signing
of `Matrix.yiuIntercalateMatrix` is flip-equivalent to `Matrix.yiuIntercalateSign`.

## Main declarations

- `Papers.arxiv_2606_10391.yiuMatrix`: the literal `10 × 10` unsigned color table (`0..15`)
  matching the paper's display, proved equal to `Matrix.yiuIntercalateMatrix.map Fin.val` via
  `yiuMatrix_eq_yiuIntercalateMatrix`.
- `Papers.arxiv_2606_10391.yiuIntBilin`, `Papers.arxiv_2606_10391.yiuBilin`: the
  `[10, 10, 16]_ℤ` integer bilinear map and its real extension `ℝ^10 × ℝ^10 → ℝ^16`.
- `Papers.arxiv_2606_10391.isIntComposition_yiuIntBilin`: verification of `[10, 10, 16]_ℤ`.
- `Papers.arxiv_2606_10391.bilinCoeff_yiuBilin`, `Papers.arxiv_2606_10391.yiuIntBilin_eval`:
  exact coordinate-coefficient evaluation and explicit forms `z₁, …, z₁₆`.
- `Papers.arxiv_2606_10391.formulaEquiv_intBilinOfFinMatrix`: orthogonal equivalence under
  row, column, and color permutations and sign flips.
- `Papers.arxiv_2606_10391.yiuSign_unique`: every consistent signing of
  `Matrix.yiuIntercalateMatrix` is flip-equivalent to `Matrix.yiuIntercalateSign`.

## Source correspondence

- `On_a_Conjecture_of_Shapiro.tex` (Section 4, lines 208–255):
  - Lines 212–227: `yiuMatrix`, `yiuMatrix_eq_yiuIntercalateMatrix`, `isIntercalate_yiuMatrix`,
    `colorCount_yiuMatrix`, `isConsistentlySigned_yiuMatrix`.
  - Lines 230–255: `yiuIntBilin`, `yiuBilin`, `bilinCoeff_yiuBilin`, `appears_yiuBilin_iff`,
    `yiuIntBilin_eval`.
- Cited uniqueness reference `[Yiu1987]`: signing uniqueness `yiuSign_unique` and structural
  helpers `eq_intBilinOfFinMatrix_of_isIntComposition`, `formulaEquiv_intBilinOfFinMatrix`
  (completed in `Papers/arxiv_2606_10391/YiuUniqueness.lean`).
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2606_10391

/-! ### Yiu's `10 × 10` matrix and bilinear map -/

section YiuDefinition

/-- Literal `10 × 10` unsigned intercalate matrix (`0..15`, corresponding to `1..16` in the
paper display). -/
def yiuMatrix : Matrix (Fin 10) (Fin 10) ℕ :=
  Matrix.of fun i j ↦ match i.val, j.val with
    | 0, 0 => 0  | 0, 1 => 1  | 0, 2 => 2  | 0, 3 => 3  | 0, 4 => 4
    | 0, 5 => 5  | 0, 6 => 6  | 0, 7 => 7  | 0, 8 => 8  | 0, 9 => 9
    | 1, 0 => 1  | 1, 1 => 0  | 1, 2 => 3  | 1, 3 => 2  | 1, 4 => 5
    | 1, 5 => 4  | 1, 6 => 7  | 1, 7 => 6  | 1, 8 => 9  | 1, 9 => 8
    | 2, 0 => 2  | 2, 1 => 3  | 2, 2 => 0  | 2, 3 => 1  | 2, 4 => 6
    | 2, 5 => 7  | 2, 6 => 4  | 2, 7 => 5  | 2, 8 => 10 | 2, 9 => 11
    | 3, 0 => 3  | 3, 1 => 2  | 3, 2 => 1  | 3, 3 => 0  | 3, 4 => 7
    | 3, 5 => 6  | 3, 6 => 5  | 3, 7 => 4  | 3, 8 => 11 | 3, 9 => 10
    | 4, 0 => 4  | 4, 1 => 5  | 4, 2 => 6  | 4, 3 => 7  | 4, 4 => 0
    | 4, 5 => 1  | 4, 6 => 2  | 4, 7 => 3  | 4, 8 => 12 | 4, 9 => 13
    | 5, 0 => 5  | 5, 1 => 4  | 5, 2 => 7  | 5, 3 => 6  | 5, 4 => 1
    | 5, 5 => 0  | 5, 6 => 3  | 5, 7 => 2  | 5, 8 => 13 | 5, 9 => 12
    | 6, 0 => 6  | 6, 1 => 7  | 6, 2 => 4  | 6, 3 => 5  | 6, 4 => 2
    | 6, 5 => 3  | 6, 6 => 0  | 6, 7 => 1  | 6, 8 => 14 | 6, 9 => 15
    | 7, 0 => 7  | 7, 1 => 6  | 7, 2 => 5  | 7, 3 => 4  | 7, 4 => 3
    | 7, 5 => 2  | 7, 6 => 1  | 7, 7 => 0  | 7, 8 => 15 | 7, 9 => 14
    | 8, 0 => 8  | 8, 1 => 9  | 8, 2 => 10 | 8, 3 => 11 | 8, 4 => 12
    | 8, 5 => 13 | 8, 6 => 14 | 8, 7 => 15 | 8, 8 => 0  | 8, 9 => 1
    | 9, 0 => 9  | 9, 1 => 8  | 9, 2 => 11 | 9, 3 => 10 | 9, 4 => 13
    | 9, 5 => 12 | 9, 6 => 15 | 9, 7 => 14 | 9, 8 => 1  | 9, 9 => 0
    | _, _ => 0

private def yiuMatrixMatchBool : Bool :=
  (List.finRange 10).all fun i ↦ (List.finRange 10).all fun j ↦
    yiuMatrix i j == (Matrix.yiuIntercalateMatrix i j).val

private theorem yiuMatrixMatchBool_true : yiuMatrixMatchBool = true := by decide

/-- The paper's literal `10 × 10` color table agrees entrywise with
`Matrix.yiuIntercalateMatrix`. -/
theorem yiuMatrix_eq_yiuIntercalateMatrix :
    yiuMatrix = Matrix.yiuIntercalateMatrix.map Fin.val := by
  have h := yiuMatrixMatchBool_true
  simp only [yiuMatrixMatchBool, List.all_eq_true, List.mem_finRange, beq_iff_eq,
    forall_true_left] at h
  ext i j
  exact h i j

/-- `yiuMatrix` is an intercalate matrix with `16` colors. -/
theorem isIntercalate_yiuMatrix : yiuMatrix.IsIntercalate := by
  rw [yiuMatrix_eq_yiuIntercalateMatrix]
  exact Matrix.isIntercalate_yiuIntercalateMatrix.map Fin.val_injective

/-- `yiuMatrix` uses exactly `16` colors. -/
theorem colorCount_yiuMatrix : yiuMatrix.colorCount = 16 := by
  rw [yiuMatrix_eq_yiuIntercalateMatrix,
    Matrix.colorCount_map_of_injective _ Fin.val_injective]
  exact Matrix.colorCount_yiuIntercalateMatrix

/-- `yiuMatrix` is consistently signed by `Matrix.yiuIntercalateSign`. -/
theorem isConsistentlySigned_yiuMatrix :
    yiuMatrix.IsConsistentlySigned Matrix.yiuIntercalateSign := by
  rw [yiuMatrix_eq_yiuIntercalateMatrix]
  exact Matrix.isConsistentlySigned_yiuIntercalateMatrix.map Fin.val_injective

/-- The integer `[10, 10, 16]_ℤ` composition formula associated to
`Matrix.yiuIntercalateMatrix` and `Matrix.yiuIntercalateSign`. -/
def yiuIntBilin : (Fin 10 → ℤ) →ₗ[ℤ] (Fin 10 → ℤ) →ₗ[ℤ] (Fin 16 → ℤ) :=
  intBilinOfFinMatrix Matrix.yiuIntercalateMatrix Matrix.yiuIntercalateSign

/-- `yiuIntBilin` is an integer `[10, 10, 16]_ℤ` composition formula. -/
theorem isIntComposition_yiuIntBilin : IsIntComposition yiuIntBilin :=
  isIntComposition_intBilinOfFinMatrix Matrix.yiuIntercalateMatrix Matrix.yiuIntercalateSign
    Matrix.isIntercalate_yiuIntercalateMatrix Matrix.isConsistentlySigned_yiuIntercalateMatrix

/-- The real `[10, 10, 16]_ℝ` normed bilinear map extending `yiuIntBilin`. -/
noncomputable def yiuBilin :
    EuclideanSpace ℝ (Fin 10) →ₗ[ℝ] EuclideanSpace ℝ (Fin 10) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 16) :=
  realOfIntBilin yiuIntBilin

/-- Unapplied definitional unfolding of `yiuBilin`. -/
theorem yiuBilin_def : yiuBilin = realOfIntBilin yiuIntBilin := rfl

@[simp]
theorem yiuBilin_apply (x y : EuclideanSpace ℝ (Fin 10)) :
    yiuBilin x y = realOfIntBilin yiuIntBilin x y := rfl

/-- `yiuBilin` is a normed bilinear map. -/
theorem isNormedBilinearMap_yiuBilin : IsNormedBilinearMap yiuBilin :=
  isIntComposition_yiuIntBilin

/-- Exact coefficient formula for `yiuBilin` on standard basis vectors:
`bilinCoeff yiuBilin i j k` equals `Matrix.yiuIntercalateSign i j` if
`Matrix.yiuIntercalateMatrix i j = k`, and `0` otherwise. -/
theorem bilinCoeff_yiuBilin (i j : Fin 10) (k : Fin 16) :
    bilinCoeff yiuBilin i j k =
      if Matrix.yiuIntercalateMatrix i j = k then (Matrix.yiuIntercalateSign i j : ℝ) else 0 := by
  rw [bilinCoeff_def, yiuBilin, realOfIntBilin_stdBasis, yiuIntBilin, intBilinOfFinMatrix_apply]
  have hsingle : ∀ i₀ : Fin 10,
      (∑ j₀ : Fin 10, if Matrix.yiuIntercalateMatrix i₀ j₀ = k then
        Matrix.yiuIntercalateSign i₀ j₀ * (Pi.single i (1 : ℤ) : Fin 10 → ℤ) i₀ *
          (Pi.single j (1 : ℤ) : Fin 10 → ℤ) j₀ else 0) =
      if i₀ = i ∧ Matrix.yiuIntercalateMatrix i j = k then
        Matrix.yiuIntercalateSign i j else 0 := by
    intro i₀
    rw [Finset.sum_eq_single j]
    · by_cases hi : i₀ = i
      · subst hi
        by_cases hk : Matrix.yiuIntercalateMatrix i₀ j = k <;> simp [hk]
      · simp [hi]
    · intro j₀ _ hj₀
      simp [Pi.single_apply, hj₀]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  simp_rw [hsingle]
  rw [Finset.sum_eq_single i]
  · by_cases hk : Matrix.yiuIntercalateMatrix i j = k <;> simp [hk]
  · intro i₀ _ hi₀
    simp [hi₀]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Exact characterization of when `x_i y_j` appears in `z_k` for `yiuBilin`. -/
theorem appears_yiuBilin_iff (i j : Fin 10) (k : Fin 16) :
    Appears yiuBilin i j k ↔ Matrix.yiuIntercalateMatrix i j = k := by
  rw [appears_iff, bilinCoeff_yiuBilin]
  by_cases hk : Matrix.yiuIntercalateMatrix i j = k
  · simp only [hk, ↓reduceIte, iff_true]
    have hpm := Matrix.isConsistentlySigned_yiuIntercalateMatrix.pm_one i j
    rcases hpm with h1 | h1 <;> simp [h1]
  · simp [hk]

private lemma yiuRowSum_hit (x y : Fin 10 → ℤ) (k : Fin 16) (i j : Fin 10) (s : ℤ)
    (hjk : Matrix.yiuIntercalateMatrix i j = k) (hs : Matrix.yiuIntercalateSign i j = s) :
    (∑ j' : Fin 10,
      if Matrix.yiuIntercalateMatrix i j' = k then
        Matrix.yiuIntercalateSign i j' * x i * y j' else 0) = s * x i * y j := by
  rw [Finset.sum_eq_single j]
  · simp [hjk, hs]
  · intro j' _ hj'
    have hne : Matrix.yiuIntercalateMatrix i j' ≠ k := fun heq ↦
      hj' (Matrix.isIntercalate_yiuIntercalateMatrix.inj_row i (heq.trans hjk.symm))
    simp [hne]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma yiuRowSum_miss (x y : Fin 10 → ℤ) (k : Fin 16) (i : Fin 10)
    (hm : ((List.finRange 10).all fun j ↦ Matrix.yiuIntercalateMatrix i j != k) = true) :
    (∑ j' : Fin 10,
      if Matrix.yiuIntercalateMatrix i j' = k then
        Matrix.yiuIntercalateSign i j' * x i * y j' else 0) = 0 := by
  simp only [List.all_eq_true, List.mem_finRange, bne_iff_ne, ne_eq, forall_true_left] at hm
  exact Finset.sum_eq_zero fun j _ ↦ by simp [hm j]

private lemma yiuSum10 (f : Fin 10 → ℤ) :
    ∑ i : Fin 10, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 + 0))))))))) = _
  ring

/-- Explicit coordinate bilinear forms `z₁, …, z₁₆` of Yiu's `[10, 10, 16]_ℤ` composition formula
(Section 4, lines 235–254 of `On_a_Conjecture_of_Shapiro.tex`, with
0-indexed coordinates `0..15` corresponding to `1..16`). -/
theorem yiuIntBilin_eval (x y : Fin 10 → ℤ) :
    yiuIntBilin x y 0 =
      x 0 * y 0 - x 1 * y 1 - x 2 * y 2 - x 3 * y 3 - x 4 * y 4 -
        x 5 * y 5 - x 6 * y 6 - x 7 * y 7 - x 8 * y 8 - x 9 * y 9 ∧
    yiuIntBilin x y 1 =
      x 0 * y 1 + x 1 * y 0 + x 2 * y 3 - x 3 * y 2 + x 4 * y 5 -
        x 5 * y 4 - x 6 * y 7 + x 7 * y 6 + x 8 * y 9 - x 9 * y 8 ∧
    yiuIntBilin x y 2 =
      x 0 * y 2 - x 1 * y 3 + x 2 * y 0 + x 3 * y 1 + x 4 * y 6 +
        x 5 * y 7 - x 6 * y 4 - x 7 * y 5 ∧
    yiuIntBilin x y 3 =
      x 0 * y 3 + x 1 * y 2 - x 2 * y 1 + x 3 * y 0 + x 4 * y 7 -
        x 5 * y 6 + x 6 * y 5 - x 7 * y 4 ∧
    yiuIntBilin x y 4 =
      x 0 * y 4 - x 1 * y 5 - x 2 * y 6 - x 3 * y 7 + x 4 * y 0 +
        x 5 * y 1 + x 6 * y 2 + x 7 * y 3 ∧
    yiuIntBilin x y 5 =
      x 0 * y 5 + x 1 * y 4 - x 2 * y 7 + x 3 * y 6 - x 4 * y 1 +
        x 5 * y 0 - x 6 * y 3 + x 7 * y 2 ∧
    yiuIntBilin x y 6 =
      x 0 * y 6 + x 1 * y 7 + x 2 * y 4 - x 3 * y 5 - x 4 * y 2 +
        x 5 * y 3 + x 6 * y 0 - x 7 * y 1 ∧
    yiuIntBilin x y 7 =
      x 0 * y 7 - x 1 * y 6 + x 2 * y 5 + x 3 * y 4 - x 4 * y 3 -
        x 5 * y 2 + x 6 * y 1 + x 7 * y 0 ∧
    yiuIntBilin x y 8 = x 0 * y 8 - x 1 * y 9 + x 8 * y 0 + x 9 * y 1 ∧
    yiuIntBilin x y 9 = x 0 * y 9 + x 1 * y 8 - x 8 * y 1 + x 9 * y 0 ∧
    yiuIntBilin x y 10 = x 2 * y 8 - x 3 * y 9 - x 8 * y 2 + x 9 * y 3 ∧
    yiuIntBilin x y 11 = x 2 * y 9 + x 3 * y 8 - x 8 * y 3 - x 9 * y 2 ∧
    yiuIntBilin x y 12 = x 4 * y 8 - x 5 * y 9 - x 8 * y 4 + x 9 * y 5 ∧
    yiuIntBilin x y 13 = x 4 * y 9 + x 5 * y 8 - x 8 * y 5 - x 9 * y 4 ∧
    yiuIntBilin x y 14 = x 6 * y 8 + x 7 * y 9 - x 8 * y 6 - x 9 * y 7 ∧
    yiuIntBilin x y 15 = -x 6 * y 9 + x 7 * y 8 - x 8 * y 7 + x 9 * y 6 := by
  have expand (k : Fin 16) :
      yiuIntBilin x y k =
        (∑ j, if Matrix.yiuIntercalateMatrix 0 j = k then
          Matrix.yiuIntercalateSign 0 j * x 0 * y j else 0) +
        (∑ j, if Matrix.yiuIntercalateMatrix 1 j = k then
          Matrix.yiuIntercalateSign 1 j * x 1 * y j else 0) +
        (∑ j, if Matrix.yiuIntercalateMatrix 2 j = k then
          Matrix.yiuIntercalateSign 2 j * x 2 * y j else 0) +
        (∑ j, if Matrix.yiuIntercalateMatrix 3 j = k then
          Matrix.yiuIntercalateSign 3 j * x 3 * y j else 0) +
        (∑ j, if Matrix.yiuIntercalateMatrix 4 j = k then
          Matrix.yiuIntercalateSign 4 j * x 4 * y j else 0) +
        (∑ j, if Matrix.yiuIntercalateMatrix 5 j = k then
          Matrix.yiuIntercalateSign 5 j * x 5 * y j else 0) +
        (∑ j, if Matrix.yiuIntercalateMatrix 6 j = k then
          Matrix.yiuIntercalateSign 6 j * x 6 * y j else 0) +
        (∑ j, if Matrix.yiuIntercalateMatrix 7 j = k then
          Matrix.yiuIntercalateSign 7 j * x 7 * y j else 0) +
        (∑ j, if Matrix.yiuIntercalateMatrix 8 j = k then
          Matrix.yiuIntercalateSign 8 j * x 8 * y j else 0) +
        (∑ j, if Matrix.yiuIntercalateMatrix 9 j = k then
          Matrix.yiuIntercalateSign 9 j * x 9 * y j else 0) := by
    rw [yiuIntBilin, intBilinOfFinMatrix_apply, yiuSum10]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [expand 0,
      yiuRowSum_hit x y 0 0 0 1 (by decide) (by decide),
      yiuRowSum_hit x y 0 1 1 (-1) (by decide) (by decide),
      yiuRowSum_hit x y 0 2 2 (-1) (by decide) (by decide),
      yiuRowSum_hit x y 0 3 3 (-1) (by decide) (by decide),
      yiuRowSum_hit x y 0 4 4 (-1) (by decide) (by decide),
      yiuRowSum_hit x y 0 5 5 (-1) (by decide) (by decide),
      yiuRowSum_hit x y 0 6 6 (-1) (by decide) (by decide),
      yiuRowSum_hit x y 0 7 7 (-1) (by decide) (by decide),
      yiuRowSum_hit x y 0 8 8 (-1) (by decide) (by decide),
      yiuRowSum_hit x y 0 9 9 (-1) (by decide) (by decide)]; ring
  · rw [expand 1,
      yiuRowSum_hit x y 1 0 1 1 (by decide) (by decide),
      yiuRowSum_hit x y 1 1 0 1 (by decide) (by decide),
      yiuRowSum_hit x y 1 2 3 1 (by decide) (by decide),
      yiuRowSum_hit x y 1 3 2 (-1) (by decide) (by decide),
      yiuRowSum_hit x y 1 4 5 1 (by decide) (by decide),
      yiuRowSum_hit x y 1 5 4 (-1) (by decide) (by decide),
      yiuRowSum_hit x y 1 6 7 (-1) (by decide) (by decide),
      yiuRowSum_hit x y 1 7 6 1 (by decide) (by decide),
      yiuRowSum_hit x y 1 8 9 1 (by decide) (by decide),
      yiuRowSum_hit x y 1 9 8 (-1) (by decide) (by decide)]; ring
  · rw [expand 2,
      yiuRowSum_hit x y 2 0 2 1 (by decide) (by decide),
      yiuRowSum_hit x y 2 1 3 (-1) (by decide) (by decide),
      yiuRowSum_hit x y 2 2 0 1 (by decide) (by decide),
      yiuRowSum_hit x y 2 3 1 1 (by decide) (by decide),
      yiuRowSum_hit x y 2 4 6 1 (by decide) (by decide),
      yiuRowSum_hit x y 2 5 7 1 (by decide) (by decide),
      yiuRowSum_hit x y 2 6 4 (-1) (by decide) (by decide),
      yiuRowSum_hit x y 2 7 5 (-1) (by decide) (by decide),
      yiuRowSum_miss x y 2 8 (by decide), yiuRowSum_miss x y 2 9 (by decide)]; ring
  · rw [expand 3,
      yiuRowSum_hit x y 3 0 3 1 (by decide) (by decide),
      yiuRowSum_hit x y 3 1 2 1 (by decide) (by decide),
      yiuRowSum_hit x y 3 2 1 (-1) (by decide) (by decide),
      yiuRowSum_hit x y 3 3 0 1 (by decide) (by decide),
      yiuRowSum_hit x y 3 4 7 1 (by decide) (by decide),
      yiuRowSum_hit x y 3 5 6 (-1) (by decide) (by decide),
      yiuRowSum_hit x y 3 6 5 1 (by decide) (by decide),
      yiuRowSum_hit x y 3 7 4 (-1) (by decide) (by decide),
      yiuRowSum_miss x y 3 8 (by decide), yiuRowSum_miss x y 3 9 (by decide)]; ring
  · rw [expand 4,
      yiuRowSum_hit x y 4 0 4 1 (by decide) (by decide),
      yiuRowSum_hit x y 4 1 5 (-1) (by decide) (by decide),
      yiuRowSum_hit x y 4 2 6 (-1) (by decide) (by decide),
      yiuRowSum_hit x y 4 3 7 (-1) (by decide) (by decide),
      yiuRowSum_hit x y 4 4 0 1 (by decide) (by decide),
      yiuRowSum_hit x y 4 5 1 1 (by decide) (by decide),
      yiuRowSum_hit x y 4 6 2 1 (by decide) (by decide),
      yiuRowSum_hit x y 4 7 3 1 (by decide) (by decide),
      yiuRowSum_miss x y 4 8 (by decide), yiuRowSum_miss x y 4 9 (by decide)]; ring
  · rw [expand 5,
      yiuRowSum_hit x y 5 0 5 1 (by decide) (by decide),
      yiuRowSum_hit x y 5 1 4 1 (by decide) (by decide),
      yiuRowSum_hit x y 5 2 7 (-1) (by decide) (by decide),
      yiuRowSum_hit x y 5 3 6 1 (by decide) (by decide),
      yiuRowSum_hit x y 5 4 1 (-1) (by decide) (by decide),
      yiuRowSum_hit x y 5 5 0 1 (by decide) (by decide),
      yiuRowSum_hit x y 5 6 3 (-1) (by decide) (by decide),
      yiuRowSum_hit x y 5 7 2 1 (by decide) (by decide),
      yiuRowSum_miss x y 5 8 (by decide), yiuRowSum_miss x y 5 9 (by decide)]; ring
  · rw [expand 6,
      yiuRowSum_hit x y 6 0 6 1 (by decide) (by decide),
      yiuRowSum_hit x y 6 1 7 1 (by decide) (by decide),
      yiuRowSum_hit x y 6 2 4 1 (by decide) (by decide),
      yiuRowSum_hit x y 6 3 5 (-1) (by decide) (by decide),
      yiuRowSum_hit x y 6 4 2 (-1) (by decide) (by decide),
      yiuRowSum_hit x y 6 5 3 1 (by decide) (by decide),
      yiuRowSum_hit x y 6 6 0 1 (by decide) (by decide),
      yiuRowSum_hit x y 6 7 1 (-1) (by decide) (by decide),
      yiuRowSum_miss x y 6 8 (by decide), yiuRowSum_miss x y 6 9 (by decide)]; ring
  · rw [expand 7,
      yiuRowSum_hit x y 7 0 7 1 (by decide) (by decide),
      yiuRowSum_hit x y 7 1 6 (-1) (by decide) (by decide),
      yiuRowSum_hit x y 7 2 5 1 (by decide) (by decide),
      yiuRowSum_hit x y 7 3 4 1 (by decide) (by decide),
      yiuRowSum_hit x y 7 4 3 (-1) (by decide) (by decide),
      yiuRowSum_hit x y 7 5 2 (-1) (by decide) (by decide),
      yiuRowSum_hit x y 7 6 1 1 (by decide) (by decide),
      yiuRowSum_hit x y 7 7 0 1 (by decide) (by decide),
      yiuRowSum_miss x y 7 8 (by decide), yiuRowSum_miss x y 7 9 (by decide)]; ring
  · rw [expand 8,
      yiuRowSum_hit x y 8 0 8 1 (by decide) (by decide),
      yiuRowSum_hit x y 8 1 9 (-1) (by decide) (by decide),
      yiuRowSum_miss x y 8 2 (by decide), yiuRowSum_miss x y 8 3 (by decide),
      yiuRowSum_miss x y 8 4 (by decide), yiuRowSum_miss x y 8 5 (by decide),
      yiuRowSum_miss x y 8 6 (by decide), yiuRowSum_miss x y 8 7 (by decide),
      yiuRowSum_hit x y 8 8 0 1 (by decide) (by decide),
      yiuRowSum_hit x y 8 9 1 1 (by decide) (by decide)]; ring
  · rw [expand 9,
      yiuRowSum_hit x y 9 0 9 1 (by decide) (by decide),
      yiuRowSum_hit x y 9 1 8 1 (by decide) (by decide),
      yiuRowSum_miss x y 9 2 (by decide), yiuRowSum_miss x y 9 3 (by decide),
      yiuRowSum_miss x y 9 4 (by decide), yiuRowSum_miss x y 9 5 (by decide),
      yiuRowSum_miss x y 9 6 (by decide), yiuRowSum_miss x y 9 7 (by decide),
      yiuRowSum_hit x y 9 8 1 (-1) (by decide) (by decide),
      yiuRowSum_hit x y 9 9 0 1 (by decide) (by decide)]; ring
  · rw [expand 10,
      yiuRowSum_miss x y 10 0 (by decide), yiuRowSum_miss x y 10 1 (by decide),
      yiuRowSum_hit x y 10 2 8 1 (by decide) (by decide),
      yiuRowSum_hit x y 10 3 9 (-1) (by decide) (by decide),
      yiuRowSum_miss x y 10 4 (by decide), yiuRowSum_miss x y 10 5 (by decide),
      yiuRowSum_miss x y 10 6 (by decide), yiuRowSum_miss x y 10 7 (by decide),
      yiuRowSum_hit x y 10 8 2 (-1) (by decide) (by decide),
      yiuRowSum_hit x y 10 9 3 1 (by decide) (by decide)]; ring
  · rw [expand 11,
      yiuRowSum_miss x y 11 0 (by decide), yiuRowSum_miss x y 11 1 (by decide),
      yiuRowSum_hit x y 11 2 9 1 (by decide) (by decide),
      yiuRowSum_hit x y 11 3 8 1 (by decide) (by decide),
      yiuRowSum_miss x y 11 4 (by decide), yiuRowSum_miss x y 11 5 (by decide),
      yiuRowSum_miss x y 11 6 (by decide), yiuRowSum_miss x y 11 7 (by decide),
      yiuRowSum_hit x y 11 8 3 (-1) (by decide) (by decide),
      yiuRowSum_hit x y 11 9 2 (-1) (by decide) (by decide)]; ring
  · rw [expand 12,
      yiuRowSum_miss x y 12 0 (by decide), yiuRowSum_miss x y 12 1 (by decide),
      yiuRowSum_miss x y 12 2 (by decide), yiuRowSum_miss x y 12 3 (by decide),
      yiuRowSum_hit x y 12 4 8 1 (by decide) (by decide),
      yiuRowSum_hit x y 12 5 9 (-1) (by decide) (by decide),
      yiuRowSum_miss x y 12 6 (by decide), yiuRowSum_miss x y 12 7 (by decide),
      yiuRowSum_hit x y 12 8 4 (-1) (by decide) (by decide),
      yiuRowSum_hit x y 12 9 5 1 (by decide) (by decide)]; ring
  · rw [expand 13,
      yiuRowSum_miss x y 13 0 (by decide), yiuRowSum_miss x y 13 1 (by decide),
      yiuRowSum_miss x y 13 2 (by decide), yiuRowSum_miss x y 13 3 (by decide),
      yiuRowSum_hit x y 13 4 9 1 (by decide) (by decide),
      yiuRowSum_hit x y 13 5 8 1 (by decide) (by decide),
      yiuRowSum_miss x y 13 6 (by decide), yiuRowSum_miss x y 13 7 (by decide),
      yiuRowSum_hit x y 13 8 5 (-1) (by decide) (by decide),
      yiuRowSum_hit x y 13 9 4 (-1) (by decide) (by decide)]; ring
  · rw [expand 14,
      yiuRowSum_miss x y 14 0 (by decide), yiuRowSum_miss x y 14 1 (by decide),
      yiuRowSum_miss x y 14 2 (by decide), yiuRowSum_miss x y 14 3 (by decide),
      yiuRowSum_miss x y 14 4 (by decide), yiuRowSum_miss x y 14 5 (by decide),
      yiuRowSum_hit x y 14 6 8 1 (by decide) (by decide),
      yiuRowSum_hit x y 14 7 9 1 (by decide) (by decide),
      yiuRowSum_hit x y 14 8 6 (-1) (by decide) (by decide),
      yiuRowSum_hit x y 14 9 7 (-1) (by decide) (by decide)]; ring
  · rw [expand 15,
      yiuRowSum_miss x y 15 0 (by decide), yiuRowSum_miss x y 15 1 (by decide),
      yiuRowSum_miss x y 15 2 (by decide), yiuRowSum_miss x y 15 3 (by decide),
      yiuRowSum_miss x y 15 4 (by decide), yiuRowSum_miss x y 15 5 (by decide),
      yiuRowSum_hit x y 15 6 9 (-1) (by decide) (by decide),
      yiuRowSum_hit x y 15 7 8 1 (by decide) (by decide),
      yiuRowSum_hit x y 15 8 7 (-1) (by decide) (by decide),
      yiuRowSum_hit x y 15 9 6 1 (by decide) (by decide)]; ring

end YiuDefinition

/-! ### Permutation and sign-flip equivalence for matrix composition formulas -/

section EquivalenceHelpers

/-- Linear isometry equivalence on `EuclideanSpace ℝ (Fin d)` induced by a coordinate permutation
`p` and sign vector `σ : Fin d → ℤ` (`σ i = ±1`), mapping
`stdBasis d i ↦ (σ i : ℝ) • stdBasis d (p i)`. -/
noncomputable def permSignEquiv {d : ℕ} (p : Equiv.Perm (Fin d)) (σ : Fin d → ℤ)
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun x := WithLp.toLp 2 fun k ↦ (σ (p.symm k) : ℝ) * x (p.symm k)
  invFun y := WithLp.toLp 2 fun i ↦ (σ i : ℝ) * y (p i)
  left_inv x := by
    ext i
    simp only [Equiv.symm_apply_apply]
    rcases hσ i with h1 | h1 <;> simp [h1]
  right_inv y := by
    ext k
    simp only [Equiv.apply_symm_apply]
    rcases hσ (p.symm k) with h1 | h1 <;> simp [h1]
  map_add' x y := by ext k; simp [mul_add]
  map_smul' c x := by ext k; simp [mul_left_comm]
  norm_map' x := by
    have hsq : ‖(WithLp.toLp 2 fun k ↦ (σ (p.symm k) : ℝ) * x (p.symm k))‖ ^ 2 = ‖x‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
      refine Fintype.sum_equiv p.symm _ _ fun k ↦ ?_
      have hσsq : ((σ (p.symm k) : ℝ)) ^ 2 = 1 := by
        rcases hσ (p.symm k) with h1 | h1 <;> rw [h1] <;> norm_num
      rw [mul_pow, hσsq, one_mul]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

@[simp]
theorem permSignEquiv_stdBasis {d : ℕ} (p : Equiv.Perm (Fin d)) (σ : Fin d → ℤ)
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1) (i : Fin d) :
    permSignEquiv p σ hσ (stdBasis d i) = (σ i : ℝ) • stdBasis d (p i) := by
  ext k
  change (σ (p.symm k) : ℝ) * stdBasis d i (p.symm k) =
    (σ i : ℝ) * stdBasis d (p i) k
  by_cases hk : k = p i
  · subst hk
    simp [stdBasis_apply]
  · have hne : p.symm k ≠ i := fun h ↦ hk (by rw [← h, Equiv.apply_symm_apply])
    simp [stdBasis_apply, hk, hne]

/-- Every integer composition formula `B` equals `intBilinOfFinMatrix M ε` for an intercalate
color matrix `M : Matrix (Fin r) (Fin s) (Fin n)` and consistent sign table
`ε : Fin r → Fin s → ℤ`. -/
theorem eq_intBilinOfFinMatrix_of_isIntComposition {r s n : ℕ}
    {B : (Fin r → ℤ) →ₗ[ℤ] (Fin s → ℤ) →ₗ[ℤ] (Fin n → ℤ)}
    (hB : IsIntComposition B) :
    ∃ (M : Matrix (Fin r) (Fin s) (Fin n)) (ε : Fin r → Fin s → ℤ),
      B = intBilinOfFinMatrix M ε ∧ M.IsIntercalate ∧ M.IsConsistentlySigned ε := by
  classical
  have hlem1 := fun (i : Fin r) (j : Fin s) ↦
    coeff_pm_one_and_unique_of_isIntComposition hB i j
  let kFn : Matrix (Fin r) (Fin s) (Fin n) := Matrix.of fun i j ↦ (hlem1 i j).1.exists.choose
  have hkFn_ne : ∀ i j, B (Pi.single i 1) (Pi.single j 1) (kFn i j) ≠ 0 :=
    fun i j ↦ (hlem1 i j).1.exists.choose_spec
  have hkFn_spec : ∀ i j, B (Pi.single i 1) (Pi.single j 1) (kFn i j) ≠ 0 ∧
      (B (Pi.single i 1) (Pi.single j 1) (kFn i j) = 1 ∨
        B (Pi.single i 1) (Pi.single j 1) (kFn i j) = -1) :=
    fun i j ↦ ⟨hkFn_ne i j, (hlem1 i j).2 (kFn i j) (hkFn_ne i j)⟩
  have hkFn_zero : ∀ i j k, k ≠ kFn i j →
      B (Pi.single i 1) (Pi.single j 1) k = 0 := by
    intro i j k hk
    by_contra hne
    exact hk ((hlem1 i j).1.unique hne (hkFn_ne i j))
  let ε : Fin r → Fin s → ℤ := fun i j ↦ B (Pi.single i 1) (Pi.single j 1) (kFn i j)
  have hB_eq : B = intBilinOfFinMatrix kFn ε := by
    refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ funext fun k ↦ ?_
    have hx : x = ∑ i : Fin r, x i • (Pi.single i (1 : ℤ) : Fin r → ℤ) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    have hy : y = ∑ j : Fin s, y j • (Pi.single j (1 : ℤ) : Fin s → ℤ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx, hy]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
      Finset.sum_apply, Finset.smul_sum, Pi.smul_apply, smul_eq_mul, intBilinOfFinMatrix_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr (M := ℤ) rfl fun i _ ↦ ?_
    refine Finset.sum_congr (M := ℤ) rfl fun j _ ↦ ?_
    by_cases hk : kFn i j = k
    · subst hk
      simp only [↓reduceIte, ε]
      ring
    · rw [hkFn_zero i j k (Ne.symm hk)]
      simp [hk]
  have hinner : ∀ i₁ j₁ i₂ j₂,
      ⟪realOfIntBilin B (stdBasis r i₁) (stdBasis s j₁),
        realOfIntBilin B (stdBasis r i₂) (stdBasis s j₂)⟫ =
      if kFn i₁ j₁ = kFn i₂ j₂ then ((ε i₁ j₁ * ε i₂ j₂ : ℤ) : ℝ) else 0 := by
    intro i₁ j₁ i₂ j₂
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, realOfIntBilin_stdBasis]
    rw [Finset.sum_eq_single (kFn i₁ j₁)]
    · by_cases heq : kFn i₁ j₁ = kFn i₂ j₂
      · simp only [heq, ↓reduceIte, ε]
        push_cast
        ring
      · simp [heq, hkFn_zero i₂ j₂ (kFn i₁ j₁) heq]
    · intro k _ hk
      rw [hkFn_zero i₁ j₁ k hk]
      simp
    · intro hk; exact absurd (Finset.mem_univ _) hk
  have hI : kFn.IsIntercalate := by
    refine ⟨fun i j₁ j₂ h ↦ ?_, fun j i₁ i₂ h ↦ ?_, fun i j i' j' h ↦ ?_⟩
    · by_contra hne
      have ho := hB.inner_basis_eq_zero_of_ne_right i hne
      simp only [hinner, h, ↓reduceIte] at ho
      rcases (hkFn_spec i j₁).2 with h1 | h1 <;> rcases (hkFn_spec i j₂).2 with h2 | h2 <;>
        simp [ε, h1, h2] at ho
    · by_contra hne
      have ho := hB.inner_basis_eq_zero_of_ne_left hne j
      simp only [hinner, h, ↓reduceIte] at ho
      rcases (hkFn_spec i₁ j).2 with h1 | h1 <;> rcases (hkFn_spec i₂ j).2 with h2 | h2 <;>
        simp [ε, h1, h2] at ho
    · by_cases hi : i = i'
      · subst hi
        have hj : j = j' := by
          by_contra hne
          have ho := hB.inner_basis_eq_zero_of_ne_right i hne
          simp only [hinner, h, ↓reduceIte] at ho
          rcases (hkFn_spec i j).2 with h1 | h1 <;>
            rcases (hkFn_spec i j').2 with h2 | h2 <;> simp [ε, h1, h2] at ho
        subst hj; rfl
      · by_cases hj : j = j'
        · subst hj
          exfalso
          have ho := hB.inner_basis_eq_zero_of_ne_left hi j
          simp only [hinner, h, ↓reduceIte] at ho
          rcases (hkFn_spec i j).2 with h1 | h1 <;>
            rcases (hkFn_spec i' j).2 with h2 | h2 <;> simp [ε, h1, h2] at ho
        · have hs := hB.inner_basis_add_flip_eq_zero hi hj
          simp only [hinner, h, ↓reduceIte] at hs
          by_cases hk2 : kFn i j' = kFn i' j
          · exact hk2
          · simp only [hk2, ↓reduceIte, add_zero] at hs
            rcases (hkFn_spec i j).2 with h1 | h1 <;>
              rcases (hkFn_spec i' j').2 with h2 | h2 <;> simp [ε, h1, h2] at hs
  have hε : kFn.IsConsistentlySigned ε := by
    refine ⟨fun i j ↦ (hkFn_spec i j).2, fun i j i' j' hii' hjj' hMeq ↦ ?_⟩
    have hs := hB.inner_basis_add_flip_eq_zero hii' hjj'
    have hk2 : kFn i j' = kFn i' j := hI.intercalate hMeq
    simp only [hinner, hMeq, hk2, ↓reduceIte] at hs
    have hsum : ε i j * ε i' j' + ε i j' * ε i' j = 0 := by exact_mod_cast hs
    have hsq1 : ε i j' ^ 2 = 1 := by
      rcases (hkFn_spec i j').2 with h1 | h1 <;> dsimp only [ε] <;> rw [h1] <;> norm_num
    have hsq2 : ε i' j ^ 2 = 1 := by
      rcases (hkFn_spec i' j).2 with h1 | h1 <;> dsimp only [ε] <;> rw [h1] <;> norm_num
    calc
      ε i j * ε i j' * ε i' j * ε i' j'
          = (ε i j * ε i' j') * (ε i j' * ε i' j) := by ring
      _ = -(ε i j' * ε i' j) * (ε i j' * ε i' j) := by
            rw [show ε i j * ε i' j' = -(ε i j' * ε i' j) by omega]
      _ = -((ε i j' ^ 2) * (ε i' j ^ 2)) := by ring
      _ = -1 := by rw [hsq1, hsq2]; ring
  exact ⟨kFn, ε, hB_eq, hI, hε⟩

/-- Evaluating `realOfIntBilin (intBilinOfFinMatrix M ε)` on standard basis vectors. -/
theorem realOfIntBilin_intBilinOfFinMatrix_stdBasis {r s n : ℕ}
    (M : Matrix (Fin r) (Fin s) (Fin n)) (ε : Fin r → Fin s → ℤ) (i : Fin r) (j : Fin s) :
    realOfIntBilin (intBilinOfFinMatrix M ε) (stdBasis r i) (stdBasis s j) =
      (ε i j : ℝ) • stdBasis n (M i j) := by
  ext k
  rw [realOfIntBilin_stdBasis, intBilinOfFinMatrix_apply]
  have hinner : ∀ i₀ : Fin r,
      (∑ j₀ : Fin s, if M i₀ j₀ = k then
        ε i₀ j₀ * (Pi.single i (1 : ℤ) : Fin r → ℤ) i₀ *
          (Pi.single j (1 : ℤ) : Fin s → ℤ) j₀ else 0) =
      if i₀ = i ∧ M i j = k then ε i j else 0 := by
    intro i₀
    rw [Finset.sum_eq_single j]
    · by_cases hi : i₀ = i
      · subst hi
        by_cases hk : M i₀ j = k <;> simp [hk]
      · simp [hi]
    · intro j₀ _ hj₀
      simp [Pi.single_apply, hj₀]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  simp_rw [hinner]
  rw [Finset.sum_eq_single i]
  · by_cases hk : M i j = k
    · subst hk; simp [stdBasis_apply]
    · simp [hk, stdBasis_apply, Ne.symm hk]
  · intro i₀ _ hi₀; simp [hi₀]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Orthogonal equivalence of `intBilinOfFinMatrix` formulas under row, column, and color
permutations and sign flips. -/
theorem formulaEquiv_intBilinOfFinMatrix {r s n : ℕ}
    (M₁ M₂ : Matrix (Fin r) (Fin s) (Fin n)) (ε₁ ε₂ : Fin r → Fin s → ℤ)
    (p : Equiv.Perm (Fin r)) (q : Equiv.Perm (Fin s)) (π : Equiv.Perm (Fin n))
    (σr : Fin r → ℤ) (hσr : ∀ i, σr i = 1 ∨ σr i = -1)
    (σc : Fin s → ℤ) (hσc : ∀ j, σc j = 1 ∨ σc j = -1)
    (σk : Fin n → ℤ) (hσk : ∀ k, σk k = 1 ∨ σk k = -1)
    (hM : ∀ i j, π (M₁ i j) = M₂ (p i) (q j))
    (hε : ∀ i j, σk (M₁ i j) * ε₁ i j = σr i * σc j * ε₂ (p i) (q j)) :
    FormulaEquiv
      (realOfIntBilin (intBilinOfFinMatrix M₁ ε₁))
      (realOfIntBilin (intBilinOfFinMatrix M₂ ε₂)) := by
  refine FormulaEquiv.symm ⟨permSignEquiv p σr hσr, permSignEquiv q σc hσc,
    permSignEquiv π σk hσk, fun x y ↦ ?_⟩
  have hx : x = ∑ i : Fin r, x i • stdBasis r i := by
    ext i; simp [Finset.sum_apply, stdBasis_apply]
  have hy : y = ∑ j : Fin s, y j • stdBasis s j := by
    ext j; simp [Finset.sum_apply, stdBasis_apply]
  conv_lhs => rw [hx, hy]
  conv_rhs => rw [hx, hy]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    Finset.smul_sum, permSignEquiv_stdBasis, realOfIntBilin_intBilinOfFinMatrix_stdBasis, smul_smul]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hM i j]
  have heq : (σk (M₁ i j) : ℝ) * (ε₁ i j : ℝ) =
      (σr i : ℝ) * (σc j : ℝ) * (ε₂ (p i) (q j) : ℝ) := by exact_mod_cast hε i j
  congr 1
  calc
    y j * (x i * (ε₁ i j : ℝ)) * (σk (M₁ i j) : ℝ)
        = x i * y j * ((σk (M₁ i j) : ℝ) * (ε₁ i j : ℝ)) := by ring
    _ = x i * y j * ((σr i : ℝ) * (σc j : ℝ) * (ε₂ (p i) (q j) : ℝ)) := by rw [heq]
    _ = y j * (σc j : ℝ) * (x i * (σr i : ℝ) * (ε₂ (p i) (q j) : ℝ)) := by ring

end EquivalenceHelpers

/-! ### Signing uniqueness of `Matrix.yiuIntercalateMatrix` -/

section SigningUniqueness

/-- The `30` base entries whose signs determine a consistent signing of
`Matrix.yiuIntercalateMatrix` up to flips. -/
private def yiuBaseMask (i j : Fin 10) : Bool :=
  i == 0 || j == 0 ||
  (i == 1 && (j == 2 || j == 4 || j == 6 || j == 8)) ||
  (i == 2 && (j == 4 || j == 8 || j == 9)) ||
  (i == 4 && (j == 8 || j == 9)) ||
  (i == 6 && (j == 8 || j == 9))

/-- The `70`-step rectangle deduction order propagating agreement with `Matrix.yiuIntercalateSign`
from `yiuBaseMask` to all `100` entries of `Matrix.yiuIntercalateMatrix`. -/
private def yiuPropSteps : List (Fin 10 × Fin 10 × Fin 10 × Fin 10) :=
  [ (1, 1, 0, 0), (1, 3, 0, 2), (1, 5, 0, 4), (1, 7, 0, 6), (1, 9, 0, 8),
    (2, 2, 0, 0), (2, 3, 1, 0), (2, 6, 0, 4), (2, 7, 1, 4), (3, 2, 1, 0),
    (3, 3, 0, 0), (4, 4, 0, 0), (4, 5, 1, 0), (4, 6, 2, 0), (5, 4, 1, 0),
    (5, 5, 0, 0), (5, 7, 2, 0), (6, 4, 2, 0), (6, 6, 0, 0), (6, 7, 1, 0),
    (7, 6, 1, 0), (7, 7, 0, 0), (8, 8, 0, 0), (8, 9, 1, 0), (9, 8, 1, 0),
    (9, 9, 0, 0), (2, 1, 0, 3), (2, 5, 0, 7), (3, 1, 0, 2), (4, 1, 0, 5),
    (4, 2, 0, 6), (4, 3, 1, 6), (4, 7, 0, 3), (5, 1, 0, 4), (5, 2, 0, 7),
    (5, 3, 1, 7), (5, 6, 0, 3), (6, 1, 0, 7), (6, 2, 0, 4), (6, 3, 1, 4),
    (6, 5, 0, 3), (7, 1, 0, 6), (7, 2, 2, 7), (7, 3, 2, 6), (7, 4, 0, 3),
    (7, 5, 0, 2), (8, 1, 0, 9), (8, 2, 2, 8), (8, 3, 2, 9), (8, 4, 4, 8),
    (8, 5, 4, 9), (8, 6, 6, 8), (8, 7, 6, 9), (9, 1, 0, 8), (9, 2, 2, 9),
    (9, 3, 2, 8), (9, 4, 4, 9), (9, 5, 4, 8), (9, 6, 6, 9), (9, 7, 6, 8),
    (3, 4, 4, 3), (3, 5, 2, 4), (3, 6, 0, 5), (3, 7, 0, 4), (3, 8, 8, 3),
    (3, 9, 2, 8), (5, 8, 8, 5), (5, 9, 4, 8), (7, 8, 8, 7), (7, 9, 6, 8) ]

private def checkPropStepsAux (steps : List (Fin 10 × Fin 10 × Fin 10 × Fin 10))
    (known : Fin 10 → Fin 10 → Bool) : Bool :=
  match steps with
  | [] => (List.finRange 10).all fun i ↦ (List.finRange 10).all fun j ↦ known i j
  | (i, j, i', j') :: rest =>
    (i != i') && (j != j') &&
    (Matrix.yiuIntercalateMatrix i j == Matrix.yiuIntercalateMatrix i' j') &&
    known i j' && known i' j && known i' j' &&
    checkPropStepsAux rest (fun a b ↦ known a b || (a == i && b == j))

private theorem checkPropStepsAux_true :
    checkPropStepsAux yiuPropSteps yiuBaseMask = true := by decide

private theorem eq_of_checkPropStepsAux {ε : Fin 10 → Fin 10 → ℤ}
    (hε : Matrix.yiuIntercalateMatrix.IsConsistentlySigned ε)
    (steps : List (Fin 10 × Fin 10 × Fin 10 × Fin 10))
    (known : Fin 10 → Fin 10 → Bool)
    (hknown : ∀ i j, known i j = true → ε i j = Matrix.yiuIntercalateSign i j)
    (hcheck : checkPropStepsAux steps known = true) :
    ∀ i j, ε i j = Matrix.yiuIntercalateSign i j := by
  induction steps generalizing known with
  | nil =>
    simp only [checkPropStepsAux, List.all_eq_true, List.mem_finRange,
      forall_true_left] at hcheck
    exact fun i j ↦ hknown i j (hcheck i j)
  | cons hd tl ih =>
    rcases hd with ⟨i, j, i', j'⟩
    simp only [checkPropStepsAux, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hcheck
    rcases hcheck with ⟨⟨⟨⟨⟨⟨hi, hj⟩, hm⟩, hk1⟩, hk2⟩, hk3⟩, hrest⟩
    have hrect1 := hε.rect_neg_one hi hj hm
    have hrect2 := Matrix.isConsistentlySigned_yiuIntercalateMatrix.rect_neg_one hi hj hm
    have h1 := hknown i j' hk1
    have h2 := hknown i' j hk2
    have h3 := hknown i' j' hk3
    have hij : ε i j = Matrix.yiuIntercalateSign i j := by
      rw [h1, h2, h3] at hrect1
      rcases hε.pm_one i j with ha | ha <;>
        rcases Matrix.isConsistentlySigned_yiuIntercalateMatrix.pm_one i j with hb | hb <;>
        rcases Matrix.isConsistentlySigned_yiuIntercalateMatrix.pm_one i j' with hc | hc <;>
        rcases Matrix.isConsistentlySigned_yiuIntercalateMatrix.pm_one i' j with hd | hd <;>
        rcases Matrix.isConsistentlySigned_yiuIntercalateMatrix.pm_one i' j' with he | he <;>
        simp_all
    refine ih (fun a b ↦ known a b || (a == i && b == j)) (fun a b hab ↦ ?_) hrest
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hab
    rcases hab with hab | ⟨rfl, rfl⟩
    · exact hknown a b hab
    · exact hij

/-- Any consistent signing `ε` of `Matrix.yiuIntercalateMatrix` is flip-equivalent to
`Matrix.yiuIntercalateSign`: there exist row, column, and color signs `σr, σc, σk ∈ {1, -1}`
transforming `ε` into `Matrix.yiuIntercalateSign`. -/
theorem yiuSign_unique {ε : Fin 10 → Fin 10 → ℤ}
    (hε : Matrix.yiuIntercalateMatrix.IsConsistentlySigned ε) :
    ∃ (σr : Fin 10 → ℤ) (σc : Fin 10 → ℤ) (σk : Fin 16 → ℤ),
      (∀ i, σr i = 1 ∨ σr i = -1) ∧
      (∀ j, σc j = 1 ∨ σc j = -1) ∧
      (∀ k, σk k = 1 ∨ σk k = -1) ∧
      ∀ i j, σk (Matrix.yiuIntercalateMatrix i j) * ε i j =
        σr i * σc j * Matrix.yiuIntercalateSign i j := by
  let pm : ∀ x : ℤ, x = 1 ∨ x = -1 → ∀ y : ℤ, y = 1 ∨ y = -1 →
      x * y = 1 ∨ x * y = -1 := by
    rintro x (rfl | rfl) y (rfl | rfl) <;> simp
  let sq1 : ∀ x : ℤ, (x = 1 ∨ x = -1) → x * x = 1 := by
    rintro x (rfl | rfl) <;> rfl
  have hyS_pm := Matrix.isConsistentlySigned_yiuIntercalateMatrix.pm_one
  let σc₀ : Fin 10 → ℤ := fun j ↦ ε 0 j
  have hσc₀ : ∀ j, σc₀ j = 1 ∨ σc₀ j = -1 := fun j ↦ hε.pm_one 0 j
  let σr₀ : Fin 10 → ℤ := fun i ↦ ε 0 0 * ε i 0
  have hσr₀ : ∀ i, σr₀ i = 1 ∨ σr₀ i = -1 := fun i ↦ pm _ (hε.pm_one 0 0) _ (hε.pm_one i 0)
  let ε₁ : Fin 10 → Fin 10 → ℤ :=
    fun i j ↦ σr₀ i * σc₀ j * (1 : ℤ) * ε i j
  have hε₁_cons : Matrix.yiuIntercalateMatrix.IsConsistentlySigned ε₁ :=
    hε.signFlip Matrix.isIntercalate_yiuIntercalateMatrix σr₀ hσr₀ σc₀ hσc₀
      (fun _ ↦ 1) (fun _ ↦ Or.inl rfl)
  have hε₁_row0 : ∀ j, ε₁ 0 j = 1 := fun j ↦ by
    have h1 : ε 0 0 * ε 0 0 = 1 := sq1 _ (hε.pm_one 0 0)
    have h2 : ε 0 j * ε 0 j = 1 := sq1 _ (hε.pm_one 0 j)
    calc
      ε₁ 0 j = (ε 0 0 * ε 0 0) * (ε 0 j * ε 0 j) := by dsimp [ε₁, σr₀, σc₀]; ring
      _ = 1 := by rw [h1, h2]; ring
  have hε₁_col0 : ∀ i, ε₁ i 0 = 1 := fun i ↦ by
    have h1 : ε 0 0 * ε 0 0 = 1 := sq1 _ (hε.pm_one 0 0)
    have h2 : ε i 0 * ε i 0 = 1 := sq1 _ (hε.pm_one i 0)
    calc
      ε₁ i 0 = (ε 0 0 * ε 0 0) * (ε i 0 * ε i 0) := by dsimp [ε₁, σr₀, σc₀]; ring
      _ = 1 := by rw [h1, h2]; ring
  let s3 : ℤ := ε₁ 1 2 * Matrix.yiuIntercalateSign 1 2
  let s5 : ℤ := ε₁ 1 4 * Matrix.yiuIntercalateSign 1 4
  let s7 : ℤ := ε₁ 1 6 * Matrix.yiuIntercalateSign 1 6
  let s9 : ℤ := ε₁ 1 8 * Matrix.yiuIntercalateSign 1 8
  let s6 : ℤ := ε₁ 2 4 * Matrix.yiuIntercalateSign 2 4
  have hs3 : s3 = 1 ∨ s3 = -1 := pm _ (hε₁_cons.pm_one 1 2) _ (hyS_pm 1 2)
  have hs5 : s5 = 1 ∨ s5 = -1 := pm _ (hε₁_cons.pm_one 1 4) _ (hyS_pm 1 4)
  have hs7 : s7 = 1 ∨ s7 = -1 := pm _ (hε₁_cons.pm_one 1 6) _ (hyS_pm 1 6)
  have hs9 : s9 = 1 ∨ s9 = -1 := pm _ (hε₁_cons.pm_one 1 8) _ (hyS_pm 1 8)
  have hs6 : s6 = 1 ∨ s6 = -1 := pm _ (hε₁_cons.pm_one 2 4) _ (hyS_pm 2 4)
  let rF : Fin 10 → ℤ := fun i ↦ match i.val with
    | 3 => s3 | 5 => s5 | 6 => s6 | 7 => s6 * s7 | 9 => s9 | _ => 1
  have hrF : ∀ i, rF i = 1 ∨ rF i = -1 := fun i ↦ by
    fin_cases i <;> simp [rF, hs3, hs5, hs6, hs9, pm _ hs6 _ hs7]
  let kF : Fin 16 → ℤ := fun k ↦ match k.val with
    | 3 => s3 | 5 => s5 | 6 => s6 | 7 => s6 * s7 | 9 => s9
    | 10 => ε₁ 2 8 * Matrix.yiuIntercalateSign 2 8
    | 11 => s9 * (ε₁ 2 9 * Matrix.yiuIntercalateSign 2 9)
    | 12 => ε₁ 4 8 * Matrix.yiuIntercalateSign 4 8
    | 13 => s9 * (ε₁ 4 9 * Matrix.yiuIntercalateSign 4 9)
    | 14 => s6 * (ε₁ 6 8 * Matrix.yiuIntercalateSign 6 8)
    | 15 => s6 * s9 * (ε₁ 6 9 * Matrix.yiuIntercalateSign 6 9)
    | _ => 1
  have hkF : ∀ k, kF k = 1 ∨ kF k = -1 := fun k ↦ by
    fin_cases k
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact hs3
    · exact Or.inl rfl
    · exact hs5
    · exact hs6
    · exact pm _ hs6 _ hs7
    · exact Or.inl rfl
    · exact hs9
    · exact pm _ (hε₁_cons.pm_one 2 8) _ (hyS_pm 2 8)
    · exact pm _ hs9 _ (pm _ (hε₁_cons.pm_one 2 9) _ (hyS_pm 2 9))
    · exact pm _ (hε₁_cons.pm_one 4 8) _ (hyS_pm 4 8)
    · exact pm _ hs9 _ (pm _ (hε₁_cons.pm_one 4 9) _ (hyS_pm 4 9))
    · exact pm _ hs6 _ (pm _ (hε₁_cons.pm_one 6 8) _ (hyS_pm 6 8))
    · exact pm _ (pm _ hs6 _ hs9) _ (pm _ (hε₁_cons.pm_one 6 9) _ (hyS_pm 6 9))
  let ε₂ : Fin 10 → Fin 10 → ℤ :=
    fun i j ↦ rF i * rF j * kF (Matrix.yiuIntercalateMatrix i j) * ε₁ i j
  have hε₂_cons : Matrix.yiuIntercalateMatrix.IsConsistentlySigned ε₂ :=
    hε₁_cons.signFlip Matrix.isIntercalate_yiuIntercalateMatrix rF hrF rF hrF kF hkF
  have hbase : ∀ i j, yiuBaseMask i j = true → ε₂ i j = Matrix.yiuIntercalateSign i j := by
    have sq_pow : ∀ x : ℤ, (x = 1 ∨ x = -1) → x ^ 2 = 1 := by
      rintro x (rfl | rfl) <;> rfl
    have hsqe : ∀ a b, ε₁ a b ^ 2 = 1 := fun a b ↦ sq_pow _ (hε₁_cons.pm_one a b)
    have hs6_sq : s6 ^ 2 = 1 := sq_pow _ hs6
    have hs9_sq : s9 ^ 2 = 1 := sq_pow _ hs9
    have hrk : ∀ a : Fin 10, kF ⟨a.val, by omega⟩ = rF a := fun a ↦ by
      fin_cases a <;> rfl
    have hrow0 : ∀ j, ε₂ 0 j = Matrix.yiuIntercalateSign 0 j := fun j ↦ by
      have hyM : Matrix.yiuIntercalateMatrix 0 j = ⟨j.val, by omega⟩ := by
        fin_cases j <;> rfl
      have hyS : Matrix.yiuIntercalateSign 0 j = 1 := by
        fin_cases j <;> rfl
      dsimp only [ε₂]
      rw [hyM, hrk, hyS, hε₁_row0]
      have hr0 : rF 0 = 1 := rfl
      rw [hr0, one_mul, mul_one]
      exact sq1 _ (hrF j)
    have hcol0 : ∀ i, ε₂ i 0 = Matrix.yiuIntercalateSign i 0 := fun i ↦ by
      have hyM : Matrix.yiuIntercalateMatrix i 0 = ⟨i.val, by omega⟩ := by
        fin_cases i <;> rfl
      have hyS : Matrix.yiuIntercalateSign i 0 = 1 := by
        fin_cases i <;> rfl
      dsimp only [ε₂]
      rw [hyM, hrk, hyS, hε₁_col0]
      have hr0 : rF 0 = 1 := rfl
      rw [hr0, mul_one, mul_one]
      exact sq1 _ (hrF i)
    have hkF_yiu : ∀ i j : Fin 10,
        kF (Matrix.yiuIntercalateMatrix i j) =
          match (i.val ^^^ j.val) with
          | 3 => s3 | 5 => s5 | 6 => s6 | 7 => s6 * s7 | 9 => s9
          | 10 => ε₁ 2 8 * Matrix.yiuIntercalateSign 2 8
          | 11 => s9 * (ε₁ 2 9 * Matrix.yiuIntercalateSign 2 9)
          | 12 => ε₁ 4 8 * Matrix.yiuIntercalateSign 4 8
          | 13 => s9 * (ε₁ 4 9 * Matrix.yiuIntercalateSign 4 9)
          | 14 => s6 * (ε₁ 6 8 * Matrix.yiuIntercalateSign 6 8)
          | 15 => s6 * s9 * (ε₁ 6 9 * Matrix.yiuIntercalateSign 6 9)
          | _ => 1 := fun i j ↦ by
      dsimp only [kF]
      rw [Matrix.yiuIntercalateMatrix_val]
    intro i j hij
    simp only [yiuBaseMask, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hij
    rcases hij with (((((hi0 | hj0) | ⟨hi1, hj⟩) | ⟨hi2, hj⟩) | ⟨hi4, hj⟩) | ⟨hi6, hj⟩)
    · subst hi0; exact hrow0 j
    · subst hj0; exact hcol0 i
    · subst hi1
      rcases hj with ((rfl | rfl) | rfl) | rfl
      · dsimp only [ε₂]; rw [hkF_yiu]; dsimp only [rF, s3]
        calc
          1 * 1 * (ε₁ 1 2 * Matrix.yiuIntercalateSign 1 2) * ε₁ 1 2 =
              ε₁ 1 2 ^ 2 * Matrix.yiuIntercalateSign 1 2 := by ring
          _ = Matrix.yiuIntercalateSign 1 2 := by rw [hsqe, one_mul]
      · dsimp only [ε₂]; rw [hkF_yiu]; dsimp only [rF, s5]
        calc
          1 * 1 * (ε₁ 1 4 * Matrix.yiuIntercalateSign 1 4) * ε₁ 1 4 =
              ε₁ 1 4 ^ 2 * Matrix.yiuIntercalateSign 1 4 := by ring
          _ = Matrix.yiuIntercalateSign 1 4 := by rw [hsqe, one_mul]
      · dsimp only [ε₂]; rw [hkF_yiu]; dsimp only [rF, s7]
        calc
          1 * s6 * (s6 * (ε₁ 1 6 * Matrix.yiuIntercalateSign 1 6)) * ε₁ 1 6 =
              s6 ^ 2 * ε₁ 1 6 ^ 2 * Matrix.yiuIntercalateSign 1 6 := by ring
          _ = Matrix.yiuIntercalateSign 1 6 := by rw [hs6_sq, hsqe, one_mul, one_mul]
      · dsimp only [ε₂]; rw [hkF_yiu]; dsimp only [rF, s9]
        calc
          1 * 1 * (ε₁ 1 8 * Matrix.yiuIntercalateSign 1 8) * ε₁ 1 8 =
              ε₁ 1 8 ^ 2 * Matrix.yiuIntercalateSign 1 8 := by ring
          _ = Matrix.yiuIntercalateSign 1 8 := by rw [hsqe, one_mul]
    · subst hi2
      rcases hj with (rfl | rfl) | rfl
      · dsimp only [ε₂]; rw [hkF_yiu]; dsimp only [rF, s6]
        calc
          1 * 1 * (ε₁ 2 4 * Matrix.yiuIntercalateSign 2 4) * ε₁ 2 4 =
              ε₁ 2 4 ^ 2 * Matrix.yiuIntercalateSign 2 4 := by ring
          _ = Matrix.yiuIntercalateSign 2 4 := by rw [hsqe, one_mul]
      · dsimp only [ε₂]; rw [hkF_yiu]; dsimp only [rF]
        calc
          1 * 1 * (ε₁ 2 8 * Matrix.yiuIntercalateSign 2 8) * ε₁ 2 8 =
              ε₁ 2 8 ^ 2 * Matrix.yiuIntercalateSign 2 8 := by ring
          _ = Matrix.yiuIntercalateSign 2 8 := by rw [hsqe, one_mul]
      · dsimp only [ε₂]; rw [hkF_yiu]; dsimp only [rF]
        calc
          1 * s9 * (s9 * (ε₁ 2 9 * Matrix.yiuIntercalateSign 2 9)) * ε₁ 2 9 =
              s9 ^ 2 * ε₁ 2 9 ^ 2 * Matrix.yiuIntercalateSign 2 9 := by ring
          _ = Matrix.yiuIntercalateSign 2 9 := by rw [hs9_sq, hsqe, one_mul, one_mul]
    · subst hi4
      rcases hj with rfl | rfl
      · dsimp only [ε₂]; rw [hkF_yiu]; dsimp only [rF]
        calc
          1 * 1 * (ε₁ 4 8 * Matrix.yiuIntercalateSign 4 8) * ε₁ 4 8 =
              ε₁ 4 8 ^ 2 * Matrix.yiuIntercalateSign 4 8 := by ring
          _ = Matrix.yiuIntercalateSign 4 8 := by rw [hsqe, one_mul]
      · dsimp only [ε₂]; rw [hkF_yiu]; dsimp only [rF]
        calc
          1 * s9 * (s9 * (ε₁ 4 9 * Matrix.yiuIntercalateSign 4 9)) * ε₁ 4 9 =
              s9 ^ 2 * ε₁ 4 9 ^ 2 * Matrix.yiuIntercalateSign 4 9 := by ring
          _ = Matrix.yiuIntercalateSign 4 9 := by rw [hs9_sq, hsqe, one_mul, one_mul]
    · subst hi6
      rcases hj with rfl | rfl
      · dsimp only [ε₂]; rw [hkF_yiu]; dsimp only [rF]
        calc
          s6 * 1 * (s6 * (ε₁ 6 8 * Matrix.yiuIntercalateSign 6 8)) * ε₁ 6 8 =
              s6 ^ 2 * ε₁ 6 8 ^ 2 * Matrix.yiuIntercalateSign 6 8 := by ring
          _ = Matrix.yiuIntercalateSign 6 8 := by rw [hs6_sq, hsqe, one_mul, one_mul]
      · dsimp only [ε₂]; rw [hkF_yiu]; dsimp only [rF]
        calc
          s6 * s9 * (s6 * s9 * (ε₁ 6 9 * Matrix.yiuIntercalateSign 6 9)) * ε₁ 6 9 =
              s6 ^ 2 * s9 ^ 2 * ε₁ 6 9 ^ 2 * Matrix.yiuIntercalateSign 6 9 := by ring
          _ = Matrix.yiuIntercalateSign 6 9 := by
            rw [hs6_sq, hs9_sq, hsqe, one_mul, one_mul, one_mul]
  have hε₂_eq : ∀ i j, ε₂ i j = Matrix.yiuIntercalateSign i j :=
    eq_of_checkPropStepsAux hε₂_cons yiuPropSteps yiuBaseMask hbase checkPropStepsAux_true
  refine ⟨fun i ↦ σr₀ i * rF i, fun j ↦ σc₀ j * rF j, kF,
    fun i ↦ pm _ (hσr₀ i) _ (hrF i), fun j ↦ pm _ (hσc₀ j) _ (hrF j), hkF, fun i j ↦ ?_⟩
  have hstep := hε₂_eq i j
  dsimp only [ε₂, ε₁] at hstep
  calc
    kF (Matrix.yiuIntercalateMatrix i j) * ε i j
        = (σr₀ i * σr₀ i) * (σc₀ j * σc₀ j) * (rF i * rF i) * (rF j * rF j) *
            (kF (Matrix.yiuIntercalateMatrix i j) * ε i j) := by
          rw [sq1 _ (hσr₀ i), sq1 _ (hσc₀ j), sq1 _ (hrF i), sq1 _ (hrF j)]; ring
    _ = (σr₀ i * rF i) * (σc₀ j * rF j) *
          (rF i * rF j * kF (Matrix.yiuIntercalateMatrix i j) *
            (σr₀ i * σc₀ j * 1 * ε i j)) := by ring
    _ = (σr₀ i * rF i) * (σc₀ j * rF j) * Matrix.yiuIntercalateSign i j := by rw [hstep]

/-- Any `[10, 10, 16]_ℤ` composition formula coming from `(Matrix.yiuIntercalateMatrix, ε)` is
orthogonally equivalent (`FormulaEquiv`) to `yiuBilin`. -/
theorem formulaEquiv_yiuBilin_of_isConsistentlySigned {ε : Fin 10 → Fin 10 → ℤ}
    (hε : Matrix.yiuIntercalateMatrix.IsConsistentlySigned ε) :
    FormulaEquiv
      (realOfIntBilin (intBilinOfFinMatrix Matrix.yiuIntercalateMatrix ε)) yiuBilin := by
  obtain ⟨σr, σc, σk, hσr, hσc, hσk, hfeq⟩ := yiuSign_unique hε
  exact formulaEquiv_intBilinOfFinMatrix Matrix.yiuIntercalateMatrix Matrix.yiuIntercalateMatrix
    ε Matrix.yiuIntercalateSign (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
    σr hσr σc hσc σk hσk (fun _ _ ↦ rfl) hfeq

end SigningUniqueness

end Papers.arxiv_2606_10391
