module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tsubasa Kamiyama, "Small-Scale Magnitude
   Below One for Cyclic Two-Chunk Finite Metric Spaces", arXiv:2606.00707,
   https://arxiv.org/abs/2606.00707. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_00707.SmallScaleConsequences

/-!
# The Explicit Twelve-Point Counterexample to the One-Point Property

This module formalizes the motivating twelve-point example from Section 1
(`\label{eq:intro-matrix}`–`\label{eq:intro-limit}`) and Section 6 of
Tsubasa Kamiyama, *Small-Scale Magnitude Below One for Cyclic Two-Chunk Finite Metric Spaces*
(`arXiv:2606.00707v1`):

1. **Explicit `12 × 12` distance matrix**: `introMatrix`, `introMatrix_eq_twoChunkMatrix`, and
   `isDistanceMatrix_twelvePoint`, proving that the concrete `12 × 12` matrix with parameters
   `(n, k; α, β, γ, δ) = (6, 2; 7/3, 29/15, 3, 7/6)` coincides with `D_{6,2}(7/3, 29/15, 3, 7/6)`
   and satisfies all metric axioms.
2. **Balanced condition, quadratic discriminant, and small-scale limit `44/59 < 1`**:
   `isBalanced_twelvePoint`, `twoChunkOmega_twelvePoint`,
   `hasSmallScaleMagnitudeLimit_twelvePoint`, `smallScaleMagnitudeLimit_twelvePoint_eq`,
   `smallScaleMagnitudeLimit_twelvePoint_lt_one`, and
   `not_hasSmallScaleMagnitudeLimit_twelvePoint_one`.

## Main declarations

* `Papers.arxiv_2606_00707.introMatrix`,
  `Papers.arxiv_2606_00707.introMatrix_eq_twoChunkMatrix`: explicit `12 × 12` distance matrix
  and identification with `twoChunkMatrix 6 2 (7 / 3) (29 / 15) 3 (7 / 6)`.
* `Papers.arxiv_2606_00707.isDistanceMatrix_twelvePoint`,
  `Papers.arxiv_2606_00707.twelvePointSpace`: distance-matrix certificate and twelve-point
  finite metric space `X_{6,2}(7/3, 29/15, 3, 7/6)`.
* `Papers.arxiv_2606_00707.isBalanced_twelvePoint`,
  `Papers.arxiv_2606_00707.twoChunkOmega_twelvePoint`: verification that
  `2 (2 · 3 + 4 · 7/6) = 64/3 = 5 (7/3 + 29/15)` and `Ω_{6,2} = -236/15`.
* `Papers.arxiv_2606_00707.hasSmallScaleMagnitudeLimit_twelvePoint`,
  `Papers.arxiv_2606_00707.smallScaleMagnitudeLimit_twelvePoint_eq`,
  `Papers.arxiv_2606_00707.smallScaleMagnitudeLimit_twelvePoint_lt_one`,
  `Papers.arxiv_2606_00707.not_hasSmallScaleMagnitudeLimit_twelvePoint_one`: proof that
  `\lim_{t \to 0^+} \mathrm{Mag}(tX) = 44/59 < 1` and failure of the one-point property.

## Source correspondence

* Source preprint: `small_scale_magnitude_v1.tex`
  (`arXiv:2606.00707v1`).
* `\label{eq:intro-matrix}`, `\label{eq:intro-parameters}`: `introMatrix`,
  `introMatrix_eq_twoChunkMatrix`.
* `\label{eq:intro-limit}`, `\label{ex:twelve-point}`: `isDistanceMatrix_twelvePoint`,
  `twelvePointSpace`, `isBalanced_twelvePoint`, `twoChunkOmega_twelvePoint`,
  `hasSmallScaleMagnitudeLimit_twelvePoint`, `smallScaleMagnitudeLimit_twelvePoint_eq`,
  `smallScaleMagnitudeLimit_twelvePoint_lt_one`,
  `not_hasSmallScaleMagnitudeLimit_twelvePoint_one`.
-/

@[expose] public section

open PaperLib

namespace Papers.arxiv_2606_00707

/-- The explicit `12 × 12` distance matrix `D` displayed in Section 1. -/
noncomputable def introMatrix : Matrix (Fin 12) (Fin 12) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 0
    else if i.val < 6 ∧ j.val < 6 then 7 / 3
    else if 6 ≤ i.val ∧ 6 ≤ j.val then 29 / 15
    else if i.val < 6 then
      if (j.val - 6 + 6 - i.val) % 6 < 2 then 3 else 7 / 6
    else
      if (i.val - 6 + 6 - j.val) % 6 < 2 then 3 else 7 / 6

/-- Identification of `introMatrix` with `D_{6,2}(7/3, 29/15, 3, 7/6)` via `finSumFinEquiv`. -/
theorem introMatrix_eq_twoChunkMatrix (x y : Fin 6 ⊕ Fin 6) :
    introMatrix (finSumFinEquiv x) (finSumFinEquiv y) =
      twoChunkMatrix 6 2 (7 / 3) (29 / 15) 3 (7 / 6) x y := by
  rcases x with i | i <;> rcases y with j | j
  · simp only [introMatrix, Matrix.of_apply, finSumFinEquiv_apply_left, Fin.ext_iff,
      Fin.val_castAdd, i.isLt, j.isLt, and_self, ↓reduceIte, twoChunkMatrix_inl_inl]
  · have hne : (Fin.castAdd 6 i : Fin 12) ≠ Fin.natAdd 6 j := by
      intro h
      have hval := congrArg Fin.val h
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
      omega
    simp only [introMatrix, Matrix.of_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      hne, ↓reduceIte, Fin.val_castAdd, i.isLt, Fin.val_natAdd,
      not_lt.mpr (Nat.le_add_right 6 j.val), and_false, not_le.mpr i.isLt, false_and,
      Nat.add_sub_cancel_left, twoChunkMatrix_inl_inr, cyclicOffset_def]
    congr 1
  · have hne : (Fin.natAdd 6 i : Fin 12) ≠ Fin.castAdd 6 j := by
      intro h
      have hval := congrArg Fin.val h
      simp only [Fin.val_natAdd, Fin.val_castAdd] at hval
      omega
    simp only [introMatrix, Matrix.of_apply, finSumFinEquiv_apply_right, finSumFinEquiv_apply_left,
      hne, ↓reduceIte, Fin.val_natAdd, not_lt.mpr (Nat.le_add_right 6 i.val), Fin.val_castAdd,
      j.isLt, false_and, and_false, not_le.mpr j.isLt, Nat.add_sub_cancel_left,
      twoChunkMatrix_inr_inl, cyclicOffset_def]
    congr 1
  · simp only [introMatrix, Matrix.of_apply, finSumFinEquiv_apply_right, Fin.ext_iff,
      Fin.val_natAdd, Nat.add_left_cancel_iff, not_lt.mpr (Nat.le_add_right 6 i.val), false_and,
      Nat.le_add_right 6 i.val, Nat.le_add_right 6 j.val, and_self, ↓reduceIte,
      twoChunkMatrix_inr_inr]

/-- **Example 6.1** (`\label{ex:twelve-point}`, triangle inequalities):
`D_{6,2}(7/3, 29/15, 3, 7/6)` is a distance matrix. -/
theorem isDistanceMatrix_twelvePoint :
    IsDistanceMatrix (twoChunkMatrix 6 2 (7 / 3) (29 / 15) 3 (7 / 6)) := by
  rw [isDistanceMatrix_twoChunkMatrix_iff (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  refine ⟨fun _ ↦ ?_, ?_, ?_, ?_⟩ <;> norm_num

/-- The concrete twelve-point finite metric space `X_{6,2}(7/3, 29/15, 3, 7/6)` of
Section 1 and Example 6.1. -/
abbrev twelvePointSpace : Type :=
  TwoChunkSpace 6 2 (7 / 3) (29 / 15) 3 (7 / 6) isDistanceMatrix_twelvePoint

/-- The concrete twelve-point space has cardinality `12`. -/
theorem card_twelvePointSpace : Fintype.card twelvePointSpace = 12 := by
  simpa using card_twoChunkSpace (hD := isDistanceMatrix_twelvePoint)

/-- **Example 6.1**:
`X_{6,2}(7/3, 29/15, 3, 7/6)` satisfies the balanced condition
`2 (2 · 3 + 4 · 7/6) = 64/3 = 5 (7/3 + 29/15)`. -/
theorem isBalanced_twelvePoint :
    IsBalanced 6 2 (7 / 3) (29 / 15) 3 (7 / 6) := by
  rw [isBalanced_def]
  norm_num

/-- **Example 6.1**:
The quadratic discriminant of `X_{6,2}(7/3, 29/15, 3, 7/6)` is `Ω_{6,2} = -236/15`. -/
theorem twoChunkOmega_twelvePoint :
    twoChunkOmega 6 2 (7 / 3) (29 / 15) 3 (7 / 6) = -236 / 15 := by
  rw [twoChunkOmega_def]
  norm_num

/-- **Section 1 & Example 6.1**:
The twelve-point metric space `X_{6,2}(7/3, 29/15, 3, 7/6)` has small-scale magnitude limit
`44 / 59 < 1`. -/
theorem hasSmallScaleMagnitudeLimit_twelvePoint :
    MagnitudeHomology.HasSmallScaleMagnitudeLimit twelvePointSpace (44 / 59) := by
  have hΩ_ne : twoChunkOmega 6 2 (7 / 3) (29 / 15) 3 (7 / 6) ≠ 0 := by
    rw [twoChunkOmega_twelvePoint]; norm_num
  have hlim := hasSmallScaleMagnitudeLimit_twoChunkSpace_of_omega_ne_zero (by decide)
    isDistanceMatrix_twelvePoint isBalanced_twelvePoint hΩ_ne
  have hval : 1 + ((6 : ℕ) - 1 : ℝ) ^ 2 * ((7 : ℝ) / 3 - 29 / 15) ^ 2 /
      twoChunkOmega 6 2 (7 / 3) (29 / 15) 3 (7 / 6) = 44 / 59 := by
    rw [twoChunkOmega_twelvePoint]
    norm_num
  rwa [hval] at hlim

/-- Guarded `smallScaleMagnitudeLimit` evaluation for `twelvePointSpace`. -/
theorem smallScaleMagnitudeLimit_twelvePoint_eq :
    MagnitudeHomology.smallScaleMagnitudeLimit twelvePointSpace = 44 / 59 :=
  hasSmallScaleMagnitudeLimit_twelvePoint.smallScaleMagnitudeLimit_eq

/-- Strict inequality `\lim_{t \to 0^+} \mathrm{Mag}(tX) = 44 / 59 < 1` for `twelvePointSpace`. -/
theorem smallScaleMagnitudeLimit_twelvePoint_lt_one :
    MagnitudeHomology.smallScaleMagnitudeLimit twelvePointSpace < 1 := by
  rw [smallScaleMagnitudeLimit_twelvePoint_eq]
  norm_num

/-- Failure of the one-point property (`\label{eq:one-point-property}`,
`\lim_{t \to 0^+} \mathrm{Mag}(tX) = 1`) for `twelvePointSpace`. -/
theorem not_hasSmallScaleMagnitudeLimit_twelvePoint_one :
    ¬ MagnitudeHomology.HasSmallScaleMagnitudeLimit twelvePointSpace 1 := by
  intro h1
  have heq : (44 : ℝ) / 59 = 1 := hasSmallScaleMagnitudeLimit_twelvePoint.unique h1
  norm_num at heq

end Papers.arxiv_2606_00707
