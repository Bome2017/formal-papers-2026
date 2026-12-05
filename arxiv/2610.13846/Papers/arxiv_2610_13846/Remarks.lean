module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Drnovšek, Damjana Kokol Bukovšek,
   Nik Stopar, "On diagonal sections of Markov products of copulas", arXiv:2610.13846,
   https://arxiv.org/abs/2610.13846. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13846.LowerBoundMain
public import Papers.arxiv_2610_13846.UpperBoundMain

import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.FinCases

/-!
# Matrix Counterexamples and Two-Point Non-Extendability Remarks

This module formalizes the remaining remarks from Sections 2, 4, and 7 of `arXiv:2610.13846`
(*On diagonal sections of Markov products of copulas* by Roman Drnovšek, Damjana Kokol Bukovšek,
and Nik Stopar):

1. Section 2 (`Diagonal_sections_of_Markov_products.tex:191-192`) and Section 4 Figure
   `\ref{fig:results}` Remark (`454`): the `5 × 5` Horn matrix `hornMatrix` is doubly
   nonnegative (`IsDoublyNonnegative`) but not completely positive
   (`¬ IsCompletelyPositiveMatrix`), yielding a `5`-piece checkerboard copula `A` whose matrices
   `S_A, M_A, G_A` are positive semidefinite while `M_A, G_A` are not completely positive, and
   proving that implication `(P3)` implies the negation of `(P4)`.
2. Section 7 Concluding Remarks (`Diagonal_sections_of_Markov_products.tex:1215-1217`):
   * An explicit `4 × 4` symmetric matrix `fourByFourSubPSD` whose every `3 × 3` principal
     submatrix is positive semidefinite while the full `4 × 4` matrix is not positive
     semidefinite.
   * An explicit jointly realizable two-point diagonal specification `C(1/4, 1/4) = 5/32`,
     `C(3/4, 3/4) = 21/32` demonstrating that for every `C = Ψ(C₁)` meeting both constraints,
     `C(1/2, 1/2) > 25 / 96 = max(φ_{1/4}(1/2), φ_{3/4}(1/2))`, so the two-point lower bound
     strictly exceeds the maximum of the two single-point lower bounds.

## Main declarations

* `Papers.arxiv_2610_13846.hornMatrix`,
  `Papers.arxiv_2610_13846.hornMatrix_isDoublyNonnegative`,
  `Papers.arxiv_2610_13846.hornMatrix_not_isCompletelyPositiveMatrix`,
  `Papers.arxiv_2610_13846.exists_five_by_five_doublyNonneg_not_completelyPositive`:
  `5 × 5` doubly nonnegative non-completely-positive matrix (`L192`, `L454`).
* `Papers.arxiv_2610_13846.exists_checkerboard_matrices_posSemidef_not_completelyPositive`,
  `Papers.arxiv_2610_13846.not_fig1_p3_and_p4`: Figure `\ref{fig:results}` remark (`L454`).
* `Papers.arxiv_2610_13846.fourByFourSubPSD`,
  `Papers.arxiv_2610_13846.fourByFourSubPSD_submatrix_posSemidef`,
  `Papers.arxiv_2610_13846.fourByFourSubPSD_not_posSemidef`,
  `Papers.arxiv_2610_13846.exists_four_by_four_submatrices_posSemidef_not_posSemidef`:
  `4 × 4` submatrix-PSD counterexample (`L1217`).
* `Papers.arxiv_2610_13846.exists_psi_twoPoint_witness`,
  `Papers.arxiv_2610_13846.two_point_lowerDiagBound_strict_gap`: two-point lower-bound strict
  gap (`L1215-1216`).

## Source correspondence

* Section 2 & Figure `\ref{fig:results}` `(P3) ⇒ ¬(P4)` remark
  (`Diagonal_sections_of_Markov_products.tex:191-192`, `454`): `hornMatrix`,
  `hornMatrix_isDoublyNonnegative`, `hornMatrix_not_isCompletelyPositiveMatrix`,
  `exists_checkerboard_matrices_posSemidef_not_completelyPositive`, `not_fig1_p3_and_p4`.
* Section 7 Concluding remarks (`Diagonal_sections_of_Markov_products.tex:1215-1217`):
  `fourByFourSubPSD`, `fourByFourSubPSD_submatrix_posSemidef`, `fourByFourSubPSD_not_posSemidef`,
  `exists_four_by_four_submatrices_posSemidef_not_posSemidef`, `exists_psi_twoPoint_witness`,
  `two_point_lowerDiagBound_strict_gap`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function ProbabilityTheory Set Topology
open scoped Matrix

namespace Papers.arxiv_2610_13846

/-! ### 1. Five-by-Five Doubly Nonnegative Non-CP Matrix & `(P3) ⇒ ¬(P4)` (`L192`, `L454`) -/

section HornAndFig1Remark

private lemma posSemidef_transpose_mul_mul_same {m n : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.PosSemidef) (B : Matrix (Fin m) (Fin n) ℝ) : (Bᵀ * A * B).PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.conjTranspose_mul_mul_same B

/-- The `5 × 5` Horn matrix witnessing that doubly nonnegative `5 × 5` matrices need not be
completely positive (`\cite{BeShMo03}`, `Diagonal_sections_of_Markov_products.tex:192,454`). -/
def hornMatrix : Matrix (Fin 5) (Fin 5) ℝ :=
  !![(1 : ℝ), 1, 0, 0, 1;
     1, 2, 1, 0, 0;
     0, 1, 2, 1, 0;
     0, 0, 1, 2, 1;
     1, 0, 0, 1, 3]

/-- `hornMatrix` is doubly nonnegative (symmetric, positive semidefinite, and entrywise
nonnegative). -/
theorem hornMatrix_isDoublyNonnegative : hornMatrix.IsDoublyNonnegative := by
  have hsymm : hornMatrix.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [hornMatrix]
  have hpsd : hornMatrix.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr hsymm) fun x ↦ ?_
    simp only [star_trivial]
    have hquad : x ⬝ᵥ (hornMatrix *ᵥ x) =
        (x 0 + x 1 + x 4) ^ 2 + (x 1 + x 2 - x 4) ^ 2 +
          (x 2 + x 3 + x 4) ^ 2 + x 3 ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_five, hornMatrix]
      ring
    rw [hquad]
    positivity
  have hnn (i j : Fin 5) : 0 ≤ hornMatrix i j := by
    fin_cases i <;> fin_cases j <;> norm_num [hornMatrix]
  exact ⟨hsymm, hpsd, hnn⟩

private def hornCopositiveForm (z : Fin 5 → ℝ) : ℝ :=
  z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 + z 4 ^ 2 -
    2 * (z 0 * z 1 + z 1 * z 2 + z 2 * z 3 + z 3 * z 4 + z 4 * z 0)

/-- `hornMatrix` is not completely positive. -/
theorem hornMatrix_not_isCompletelyPositiveMatrix :
    ¬ hornMatrix.IsCompletelyPositiveMatrix := by
  rw [Matrix.isCompletelyPositiveMatrix_iff]
  rintro ⟨m, V, hV_nn, hV_eq⟩
  have hentry (i j : Fin 5) : (∑ k : Fin m, V i k * V j k) = hornMatrix i j := by
    have h := congrFun₂ hV_eq i j
    rw [Matrix.mul_apply] at h
    simpa only [Matrix.transpose_apply] using h.symm
  have hzero_pair {i j : Fin 5} (hij : hornMatrix i j = 0) (k : Fin m) :
      V i k * V j k = 0 := by
    have hsum : ∑ r : Fin m, V i r * V j r = 0 := by rw [hentry i j, hij]
    exact (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦
      mul_nonneg (hV_nn i r) (hV_nn j r)).mp hsum k (Finset.mem_univ k)
  have h02 (k : Fin m) : V 0 k * V 2 k = 0 := hzero_pair (by norm_num [hornMatrix]) k
  have h03 (k : Fin m) : V 0 k * V 3 k = 0 := hzero_pair (by norm_num [hornMatrix]) k
  have h13 (k : Fin m) : V 1 k * V 3 k = 0 := hzero_pair (by norm_num [hornMatrix]) k
  have h14 (k : Fin m) : V 1 k * V 4 k = 0 := hzero_pair (by norm_num [hornMatrix]) k
  have h24 (k : Fin m) : V 2 k * V 4 k = 0 := hzero_pair (by norm_num [hornMatrix]) k
  have hcop_nn (k : Fin m) : 0 ≤ hornCopositiveForm (fun i ↦ V i k) := by
    by_cases h04 : V 0 k = 0 ∨ V 4 k = 0
    · have h04' : V 0 k * V 4 k = 0 := mul_eq_zero.mpr h04
      have hid : hornCopositiveForm (fun i ↦ V i k) =
          (V 0 k - V 1 k + V 2 k - V 3 k + V 4 k) ^ 2 := by
        dsimp only [hornCopositiveForm]
        linear_combination -2 * h02 k + 2 * h03 k - 2 * h13 k + 2 * h14 k - 2 * h24 k - 4 * h04'
      rw [hid]
      exact sq_nonneg _
    · push Not at h04
      have hv1 : V 1 k = 0 := (mul_eq_zero.mp (h14 k)).resolve_right h04.2
      have hv2 : V 2 k = 0 := (mul_eq_zero.mp (h02 k)).resolve_left h04.1
      have hv3 : V 3 k = 0 := (mul_eq_zero.mp (h03 k)).resolve_left h04.1
      have hid : hornCopositiveForm (fun i ↦ V i k) = (V 0 k - V 4 k) ^ 2 := by
        dsimp only [hornCopositiveForm]
        rw [hv1, hv2, hv3]
        ring
      rw [hid]
      exact sq_nonneg _
  have hcop_sum : ∑ k : Fin m, hornCopositiveForm (fun i ↦ V i k) = 0 := by
    simp_rw [hornCopositiveForm, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
      sq, hentry]
    norm_num [hornMatrix]
  have hcop_zero (k : Fin m) : hornCopositiveForm (fun i ↦ V i k) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ hcop_nn r).mp hcop_sum k (Finset.mem_univ k)
  have hrel (k : Fin m) : V 0 k * V 0 k = V 0 k * V 1 k + V 0 k * V 4 k := by
    by_cases hv0 : V 0 k = 0
    · simp [hv0]
    · by_cases hv4 : V 4 k = 0
      · have hv2 : V 2 k = 0 := (mul_eq_zero.mp (h02 k)).resolve_left hv0
        have hv3 : V 3 k = 0 := (mul_eq_zero.mp (h03 k)).resolve_left hv0
        have hsq : (V 0 k - V 1 k) ^ 2 = 0 := by
          have hc := hcop_zero k
          dsimp only [hornCopositiveForm] at hc
          rw [hv2, hv3, hv4] at hc
          linarith
        have hv01 : V 0 k = V 1 k := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
        rw [hv01, hv4, mul_zero, add_zero]
      · have hv1 : V 1 k = 0 := (mul_eq_zero.mp (h14 k)).resolve_right hv4
        have hv2 : V 2 k = 0 := (mul_eq_zero.mp (h02 k)).resolve_left hv0
        have hv3 : V 3 k = 0 := (mul_eq_zero.mp (h03 k)).resolve_left hv0
        have hsq : (V 0 k - V 4 k) ^ 2 = 0 := by
          have hc := hcop_zero k
          dsimp only [hornCopositiveForm] at hc
          rw [hv1, hv2, hv3] at hc
          linarith
        have hv04 : V 0 k = V 4 k := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
        rw [hv1, mul_zero, zero_add, hv04]
  have hsum_rel :
      (∑ k : Fin m, V 0 k * V 0 k) =
        (∑ k : Fin m, V 0 k * V 1 k) + ∑ k : Fin m, V 0 k * V 4 k := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ hrel k
  rw [hentry 0 0, hentry 0 1, hentry 0 4] at hsum_rel
  norm_num [hornMatrix] at hsum_rel

/-- Existence of a `5 × 5` entrywise nonnegative positive semidefinite matrix that is not
completely positive (`Diagonal_sections_of_Markov_products.tex:192,454`). -/
theorem exists_five_by_five_doublyNonneg_not_completelyPositive :
    ∃ M : Matrix (Fin 5) (Fin 5) ℝ,
      M.IsDoublyNonnegative ∧ ¬ M.IsCompletelyPositiveMatrix :=
  ⟨hornMatrix, hornMatrix_isDoublyNonnegative, hornMatrix_not_isCompletelyPositiveMatrix⟩

/-- Explicit `5`-piece checkerboard copula `A` on a symmetric mesh `Q × Q` whose matrices
`S_A`, `M_A`, and `G_A` are all positive semidefinite, while `M_A` and `G_A` are not completely
positive. -/
theorem exists_checkerboard_matrices_posSemidef_not_completelyPositive :
    ∃ (Q : StrictUnitPartition 5) (A : Copula),
      IsCheckerboardOn A Q Q ∧
        (valMatrix A Q Q).PosSemidef ∧
        (massMatrix A Q Q).PosSemidef ∧
        (densityMatrix A Q Q).PosSemidef ∧
        ¬ (massMatrix A Q Q).IsCompletelyPositiveMatrix ∧
        ¬ (densityMatrix A Q Q).IsCompletelyPositiveMatrix := by
  let v : Fin 5 → ℝ := ![3 / 20, 1 / 5, 1 / 5, 1 / 5, 1 / 4]
  have hv_pos (i : Fin 5) : 0 < v i := by fin_cases i <;> norm_num [v]
  have hv_sum : ∑ i : Fin 5, v i = 1 := by simp [Fin.sum_univ_five, v]; norm_num
  let Q : StrictUnitPartition 5 := StrictUnitPartition.ofPieceLens v hv_pos hv_sum
  have hQ_len (i : Fin 5) : Q.pieceLen i = v i :=
    StrictUnitPartition.pieceLen_ofPieceLens v hv_pos hv_sum i
  let M : Matrix (Fin 5) (Fin 5) ℝ := (1 / 20 : ℝ) • hornMatrix
  have hM_dnn : M.IsDoublyNonnegative :=
    hornMatrix_isDoublyNonnegative.smul (by norm_num)
  have hM_row : M *ᵥ onesVec 5 = pieceVec Q := by
    ext i
    rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_five, onesVec_apply, pieceVec_apply, hQ_len i]
    fin_cases i <;> norm_num [M, hornMatrix, v]
  have hM_col : Mᵀ *ᵥ onesVec 5 = pieceVec Q := by
    rw [hM_dnn.isSymm.eq, hM_row]
  obtain ⟨A, hA, hMA⟩ := (isMassMatrix_iff Q Q M).mpr ⟨hM_dnn.nonneg, hM_row, hM_col⟩
  have hM_psd : (massMatrix A Q Q).PosSemidef := by
    rw [hMA]; exact hM_dnn.posSemidef
  have hS_psd : (valMatrix A Q Q).PosSemidef := by
    rw [valMatrix_eq_JInvMat_transpose_mul_massMatrix_mul_JInvMat A Q Q]
    exact posSemidef_transpose_mul_mul_same hM_psd (JInvMat 5)
  have hG_psd : (densityMatrix A Q Q).PosSemidef := by
    have hG : densityMatrix A Q Q =
        (diagInvPieceMat Q)ᵀ * massMatrix A Q Q * diagInvPieceMat Q := by
      rw [densityMatrix_eq_diagInvPieceMat_mul_massMatrix hA, diagInvPieceMat_transpose]
    rw [hG]
    exact posSemidef_transpose_mul_mul_same hM_psd (diagInvPieceMat Q)
  have hM_not_cp : ¬ (massMatrix A Q Q).IsCompletelyPositiveMatrix := by
    intro hcp
    have hhorn : hornMatrix.IsCompletelyPositiveMatrix := by
      have heq : hornMatrix = (20 : ℝ) • massMatrix A Q Q := by
        rw [hMA]; ext i j; simp [M]
      rw [heq]
      exact hcp.smul (by norm_num)
    exact hornMatrix_not_isCompletelyPositiveMatrix hhorn
  have hG_not_cp : ¬ (densityMatrix A Q Q).IsCompletelyPositiveMatrix := by
    intro hcp
    obtain ⟨r, V, hV_nn, hV_eq⟩ := Matrix.isCompletelyPositiveMatrix_iff.mp hcp
    have hM_cp : (massMatrix A Q Q).IsCompletelyPositiveMatrix := by
      rw [massMatrix_eq_diagPieceMat_mul_densityMatrix_mul_diagPieceMat hA, hV_eq,
        Matrix.isCompletelyPositiveMatrix_iff]
      refine ⟨r, diagPieceMat Q * V, fun i s ↦ ?_, ?_⟩
      · rw [diagPieceMat_def, Matrix.diagonal_mul]
        exact mul_nonneg (Q.pieceLen_pos i).le (hV_nn i s)
      · rw [Matrix.transpose_mul, diagPieceMat_transpose]
        simp only [Matrix.mul_assoc]
    exact hM_not_cp hM_cp
  exact ⟨Q, A, hA, hS_psd, hM_psd, hG_psd, hM_not_cp, hG_not_cp⟩

/-- **Figure `\ref{fig:results}` Remark (`L454`)**: if implication `(P3)` holds for all
checkerboard copulas, then implication `(P4)` is false. -/
theorem not_fig1_p3_and_p4 :
    (∀ {n : ℕ} {Q : StrictUnitPartition n} {A C : Copula},
        IsCheckerboardOn A Q Q → A = C.psi →
          (massMatrix A Q Q).IsCompletelyPositiveMatrix ∧
            (densityMatrix A Q Q).IsCompletelyPositiveMatrix) →
      ¬ ∀ {n : ℕ} {Q : StrictUnitPartition n} {A : Copula},
          IsCheckerboardOn A Q Q →
            (valMatrix A Q Q).PosSemidef →
            (massMatrix A Q Q).PosSemidef →
            (densityMatrix A Q Q).PosSemidef →
            ∃ C : Copula, A = C.psi := by
  intro hp3 hp4
  obtain ⟨Q, A, hA, hS, hM, hG, hM_not_cp, _⟩ :=
    exists_checkerboard_matrices_posSemidef_not_completelyPositive
  obtain ⟨C, hAC⟩ := hp4 hA hS hM hG
  exact hM_not_cp (hp3 hA hAC).1

end HornAndFig1Remark

/-! ### 2. Section 7 Concluding Remarks (`L1215-1217`) -/

section ConcludingRemarks

/-- A `4 × 4` symmetric matrix whose every `3 × 3` principal submatrix is positive semidefinite
while the full `4 × 4` matrix is not positive semidefinite (`L1217`). -/
def fourByFourSubPSD : Matrix (Fin 4) (Fin 4) ℝ :=
  !![(1 : ℝ), 0, 0, 1;
     0, 1, 0, 1;
     0, 0, 1, 1;
     1, 1, 1, 2]

/-- Every `3 × 3` principal submatrix of `fourByFourSubPSD` (deleting row/column `k`) is
positive semidefinite. -/
theorem fourByFourSubPSD_submatrix_posSemidef (k : Fin 4) :
    (fourByFourSubPSD.submatrix k.succAbove k.succAbove).PosSemidef := by
  have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
  have ha0 : (0 : Fin 4).succAbove = ![1, 2, 3] := by funext i; fin_cases i <;> decide
  have ha1 : (1 : Fin 4).succAbove = ![0, 2, 3] := by funext i; fin_cases i <;> decide
  have ha2 : (2 : Fin 4).succAbove = ![0, 1, 3] := by funext i; fin_cases i <;> decide
  have ha3 : (3 : Fin 4).succAbove = ![0, 1, 2] := by funext i; fin_cases i <;> decide
  have hsymm : (fourByFourSubPSD.submatrix k.succAbove k.succAbove).IsSymm := by
    ext i j
    rcases hk with rfl | rfl | rfl | rfl
    · simp only [Matrix.transpose_apply, Matrix.submatrix_apply, ha0]
      fin_cases i <;> fin_cases j <;> norm_num [fourByFourSubPSD]
    · simp only [Matrix.transpose_apply, Matrix.submatrix_apply, ha1]
      fin_cases i <;> fin_cases j <;> norm_num [fourByFourSubPSD]
    · simp only [Matrix.transpose_apply, Matrix.submatrix_apply, ha2]
      fin_cases i <;> fin_cases j <;> norm_num [fourByFourSubPSD]
    · simp only [Matrix.transpose_apply, Matrix.submatrix_apply, ha3]
      fin_cases i <;> fin_cases j <;> norm_num [fourByFourSubPSD]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr hsymm) fun x ↦ ?_
  simp only [star_trivial]
  rcases hk with rfl | rfl | rfl | rfl
  · have hquad :
        x ⬝ᵥ ((fourByFourSubPSD.submatrix (0 : Fin 4).succAbove (0 : Fin 4).succAbove) *ᵥ x) =
          (x 0 + x 2) ^ 2 + (x 1 + x 2) ^ 2 := by
      rw [ha0]
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, fourByFourSubPSD]
      ring
    rw [hquad]; positivity
  · have hquad :
        x ⬝ᵥ ((fourByFourSubPSD.submatrix (1 : Fin 4).succAbove (1 : Fin 4).succAbove) *ᵥ x) =
          (x 0 + x 2) ^ 2 + (x 1 + x 2) ^ 2 := by
      rw [ha1]
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, fourByFourSubPSD]
      ring
    rw [hquad]; positivity
  · have hquad :
        x ⬝ᵥ ((fourByFourSubPSD.submatrix (2 : Fin 4).succAbove (2 : Fin 4).succAbove) *ᵥ x) =
          (x 0 + x 2) ^ 2 + (x 1 + x 2) ^ 2 := by
      rw [ha2]
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, fourByFourSubPSD]
      ring
    rw [hquad]; positivity
  · have hquad :
        x ⬝ᵥ ((fourByFourSubPSD.submatrix (3 : Fin 4).succAbove (3 : Fin 4).succAbove) *ᵥ x) =
          x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
      rw [ha3]
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, fourByFourSubPSD]
      ring
    rw [hquad]; positivity

/-- `fourByFourSubPSD` itself is not positive semidefinite. -/
theorem fourByFourSubPSD_not_posSemidef : ¬ fourByFourSubPSD.PosSemidef := by
  intro hpsd
  let x : Fin 4 → ℝ := ![1, 1, 1, -2]
  have hnn := hpsd.dotProduct_mulVec_nonneg x
  simp only [star_trivial] at hnn
  have hval : x ⬝ᵥ (fourByFourSubPSD *ᵥ x) = -1 := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four, fourByFourSubPSD, x]
    norm_num
  linarith

/-- **Section 7 Remark (`L1217`)**: there exists a `4 × 4` symmetric matrix whose two (indeed
all four) `3 × 3` principal submatrices are positive semidefinite while the full `4 × 4` matrix is
not positive semidefinite. -/
theorem exists_four_by_four_submatrices_posSemidef_not_posSemidef :
    ∃ M : Matrix (Fin 4) (Fin 4) ℝ,
      M.IsSymm ∧
        (∀ k : Fin 4, (M.submatrix k.succAbove k.succAbove).PosSemidef) ∧
        ¬ M.PosSemidef := by
  refine ⟨fourByFourSubPSD, ?_, fourByFourSubPSD_submatrix_posSemidef,
    fourByFourSubPSD_not_posSemidef⟩
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [fourByFourSubPSD]

/-- Joint realizability of the two-point diagonal specification `C(1/4, 1/4) = 5/32`,
`C(3/4, 3/4) = 21/32` by a checkerboard copula `A = Ψ(A₁)` (respecting all bounds on single-point
diagonal values). -/
theorem exists_psi_twoPoint_witness :
    let a : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
    let b : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
    ∃ C C₁ : Copula, C = C₁.psi ∧ C a a = 5 / 32 ∧ C b b = 21 / 32 := by
  intro a b
  let Q : StrictUnitPartition 3 :=
    StrictUnitPartition.three a b (by norm_num [a]) (by norm_num [a, b]) (by norm_num [b])
  have hpts1 : Q.pts 1 = a := by simp [Q]
  have hpts2 : Q.pts 2 = b := by simp [Q]
  have hlen0 : Q.pieceLen 0 = 1 / 4 := by
    rw [UnitPartition.pieceLen_apply]
    change (Q.pts 1 : ℝ) - Q.pts 0 = 1 / 4
    rw [hpts1, Q.pts_zero_eq, Icc.coe_zero, sub_zero]
  have hlen1 : Q.pieceLen 1 = 1 / 2 := by
    rw [UnitPartition.pieceLen_apply]
    change (Q.pts 2 : ℝ) - Q.pts 1 = 1 / 2
    rw [hpts1, hpts2]; norm_num [a, b]
  have hlen2 : Q.pieceLen 2 = 1 / 4 := by
    rw [UnitPartition.pieceLen_apply]
    change (Q.pts (Fin.last 3) : ℝ) - Q.pts 2 = 1 / 4
    rw [Q.pts_last_eq, hpts2, Icc.coe_one]; norm_num [b]
  let G : Matrix (Fin 3) (Fin 3) ℝ :=
    !![(5 / 2 : ℝ), 3 / 4, 0; 3 / 4, 5 / 4, 3 / 4; 0, 3 / 4, 5 / 2]
  have hG_nn (i j : Fin 3) : 0 ≤ G i j := by
    fin_cases i <;> fin_cases j <;> norm_num [G]
  have hG_row : G *ᵥ pieceVec Q = onesVec 3 := by
    ext i
    rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three, onesVec_apply]
    simp only [pieceVec_apply, hlen0, hlen1, hlen2]
    fin_cases i <;> norm_num [G]
  have hG_symm : G.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [G]
  have hG_col : Gᵀ *ᵥ pieceVec Q = onesVec 3 := by
    rw [hG_symm.eq, hG_row]
  obtain ⟨A, hA, hGA⟩ := (isDensityMatrix_iff Q Q G).mpr ⟨hG_nn, hG_row, hG_col⟩
  have hG_psd : G.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr hG_symm) fun x ↦ ?_
    simp only [star_trivial]
    have hquad : x ⬝ᵥ (G *ᵥ x) =
        3 / 2 * (x 0 + 1 / 2 * x 1) ^ 2 + 3 / 2 * (x 2 + 1 / 2 * x 1) ^ 2 +
          x 0 ^ 2 + 1 / 2 * x 1 ^ 2 + x 2 ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, G]
      ring
    rw [hquad]; positivity
  have hG_cp : (densityMatrix A Q Q).IsCompletelyPositiveMatrix := by
    rw [hGA]
    exact Matrix.isCompletelyPositiveMatrix_of_isDoublyNonnegative_fin_three
      ⟨hG_symm, hG_psd, hG_nn⟩
  obtain ⟨m, P, A₁, _, hA_psi⟩ :=
    exists_checkerboard_psi_of_isCompletelyPositiveMatrix hA hG_cp
  have hM := massMatrix_eq_diagPieceMat_mul_densityMatrix_mul_diagPieceMat hA
  have hM_entry (i j : Fin 3) : massMatrix A Q Q i j = Q.pieceLen i * G i j * Q.pieceLen j := by
    have h := congrFun₂ hM i j
    rw [hGA, diagPieceMat_def, Matrix.mul_diagonal, Matrix.diagonal_mul] at h
    exact h
  have hS : valMatrix A Q Q = (JInvMat 3)ᵀ * massMatrix A Q Q * JInvMat 3 :=
    valMatrix_eq_JInvMat_transpose_mul_massMatrix_mul_JInvMat A Q Q
  have hAa : A a a = 5 / 32 := by
    have h00 := congrFun₂ hS 0 0
    rw [valMatrix_apply, JInvMat_transpose_mul_mul_JInvMat_apply] at h00
    change A (Q.pts 1) (Q.pts 1) = _ at h00
    have hfilt0 : (Finset.univ.filter fun k : Fin 3 ↦ k ≤ 0) = {0} := by
      ext k; fin_cases k <;> simp
    rw [hpts1, hfilt0, Finset.sum_singleton, Finset.sum_singleton, hM_entry 0 0, hlen0] at h00
    norm_num [G] at h00
    exact h00
  have hAb : A b b = 21 / 32 := by
    have h11 := congrFun₂ hS 1 1
    rw [valMatrix_apply, JInvMat_transpose_mul_mul_JInvMat_apply] at h11
    change A (Q.pts 2) (Q.pts 2) = _ at h11
    have hfilt1 : (Finset.univ.filter fun k : Fin 3 ↦ k ≤ 1) = {0, 1} := by
      ext k; fin_cases k <;> simp
    have h01 : (0 : Fin 3) ≠ 1 := by decide
    rw [hpts2, hfilt1, Finset.sum_pair h01] at h11
    simp_rw [Finset.sum_pair h01, hM_entry, hlen0, hlen1] at h11
    norm_num [G] at h11
    exact h11
  exact ⟨A, A₁, hA_psi, hAa, hAb⟩

private lemma quad_nonneg_force_zero {a b : ℝ} (hb : 0 ≤ b)
    (hquad : ∀ t : ℝ, 0 ≤ 2 * t * a + t ^ 2 * b) : a = 0 := by
  by_contra ha
  have h := hquad (-a / (b + 1))
  have hb1 : 0 < b + 1 := by linarith
  have hneg : 2 * (-a / (b + 1)) * a + (-a / (b + 1)) ^ 2 * b =
      -(a ^ 2 * (b + 2)) / (b + 1) ^ 2 := by
    field_simp [hb1.ne']; ring
  rw [hneg] at h
  have hnum : 0 < a ^ 2 * (b + 2) := mul_pos (sq_pos_of_ne_zero ha) (by linarith)
  have hlt : -(a ^ 2 * (b + 2)) / (b + 1) ^ 2 < 0 :=
    div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum) (sq_pos_of_pos hb1)
  linarith

/-- **Section 7 Remark (`L1215-1216`)**: for `a = 1 / 4`, `d_a = 5 / 32`, `b = 3 / 4`,
`d_b = 21 / 32`, and `u = 1 / 2`, both single-point lower bounds `φ_a(1/2)` and `φ_b(1/2)` equal
`25 / 96`, the two-point specification is jointly realizable in `range Ψ`, and every copula
`C = Ψ(C₁)` satisfying `C(a, a) = d_a` and `C(b, b) = d_b` strictly exceeds `25 / 96` at `1 / 2`.
-/
theorem two_point_lowerDiagBound_strict_gap :
    let a : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
    let b : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
    let u : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    max (lowerDiagBound (a : ℝ) (5 / 32) u) (lowerDiagBound (b : ℝ) (21 / 32) u) = 25 / 96 ∧
      (∃ C C₁ : Copula, C = C₁.psi ∧ C a a = 5 / 32 ∧ C b b = 21 / 32) ∧
      (∀ C C₁ : Copula, C = C₁.psi → C a a = 5 / 32 → C b b = 21 / 32 →
        max (lowerDiagBound (a : ℝ) (5 / 32) u) (lowerDiagBound (b : ℝ) (21 / 32) u) <
          C u u) := by
  intro a b u
  have hphi_a : lowerDiagBound (a : ℝ) (5 / 32) u = 25 / 96 := by
    rw [lowerDiagBound_of_mem_right (by norm_num [a, u]) (by norm_num [a, u])]
    norm_num [a, u]
  have hphi_b : lowerDiagBound (b : ℝ) (21 / 32) u = 25 / 96 := by
    rw [lowerDiagBound_of_mem_left (by norm_num [b, u]) (by norm_num [b, u])]
    norm_num [b, u]
  have hmax : max (lowerDiagBound (a : ℝ) (5 / 32) u) (lowerDiagBound (b : ℝ) (21 / 32) u) =
      25 / 96 := by
    rw [hphi_a, hphi_b, max_self]
  refine ⟨hmax, exists_psi_twoPoint_witness, fun C C₁ hC hCa hCb ↦ ?_⟩
  rw [hmax]
  have hge : 25 / 96 ≤ C u u := by
    have hlow := diagSection_ge_lowerDiagBound (a := a) hC (by norm_num [a]) (by norm_num [a])
      (by rw [hCa]; norm_num [a]) u
    rwa [hCa, hphi_a] at hlow
  refine lt_of_le_of_ne hge fun heq ↦ ?_
  have hCuu : C u u = 25 / 96 := heq.symm
  let vLen : Fin 4 → ℝ := ![1 / 4, 1 / 4, 1 / 4, 1 / 4]
  have hv_pos (i : Fin 4) : 0 < vLen i := by fin_cases i <;> norm_num [vLen]
  have hv_sum : ∑ i : Fin 4, vLen i = 1 := by simp [Fin.sum_univ_four, vLen]; norm_num
  let Q : StrictUnitPartition 4 := StrictUnitPartition.ofPieceLens vLen hv_pos hv_sum
  have hQ1 : Q.pts 1 = a := by
    ext; rw [StrictUnitPartition.coe_pts_ofPieceLens]
    have hfilt : Finset.univ.filter (fun i : Fin 4 ↦ i.1 < (1 : Fin 5).1) = {0} := by
      ext i; fin_cases i <;> simp
    rw [hfilt, Finset.sum_singleton]; norm_num [vLen, a]
  have hQ2 : Q.pts 2 = u := by
    ext; rw [StrictUnitPartition.coe_pts_ofPieceLens]
    have hfilt : Finset.univ.filter (fun i : Fin 4 ↦ i.1 < (2 : Fin 5).1) = {0, 1} := by
      ext i; fin_cases i <;> simp
    rw [hfilt, Finset.sum_pair (by decide)]; norm_num [vLen, u]
  have hQ3 : Q.pts 3 = b := by
    ext; rw [StrictUnitPartition.coe_pts_ofPieceLens]
    have hfilt : Finset.univ.filter (fun i : Fin 4 ↦ i.1 < (3 : Fin 5).1) = {0, 1, 2} := by
      ext i; fin_cases i <;> simp
    rw [hfilt, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    norm_num [vLen, b]
  have hQ4 : Q.pts 4 = 1 := Q.pts_last_eq
  have hQ0s : Q.pts (0 : Fin 4).succ = a := hQ1
  have hQ1s : Q.pts (1 : Fin 4).succ = u := hQ2
  have hQ2s : Q.pts (2 : Fin 4).succ = b := hQ3
  have hQ3s : Q.pts (3 : Fin 4).succ = 1 := hQ4
  let S : Matrix (Fin 4) (Fin 4) ℝ := valMatrix C Q Q
  have hS_psd : S.PosSemidef := valMatrix_posSemidef_of_eq_psi Q hC
  have hC_symm : ∀ x y : unitInterval, C x y = C y x :=
    fun x y ↦ (Copula.isSymmetric_iff.mp (hC ▸ C₁.isSymmetric_psi)) x y
  let w : Fin 4 → ℝ := ![4, -12, 0, 5]
  have hw0 : w 0 = 4 := rfl
  have hw1 : w 1 = -12 := rfl
  have hw2 : w 2 = 0 := rfl
  have hw3 : w 3 = 5 := rfl
  have hw_quad : w ⬝ᵥ (S *ᵥ w) = 15 - 96 * C a u := by
    have hsym := hC_symm u a
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, S, valMatrix_apply]
    rw [hw0, hw1, hw2, hw3, hQ0s, hQ1s, hQ3s, C.one_right, C.one_left, C.one_one, hCa, hCuu, hsym]
    norm_num [a, u]
    ring
  have hCau_nn : 0 ≤ w ⬝ᵥ (S *ᵥ w) := by
    simpa only [star_trivial] using hS_psd.dotProduct_mulVec_nonneg w
  have hCau_le : C a u ≤ 5 / 32 := by linarith
  have hCau_ge : 5 / 32 ≤ C a u := by
    simpa only [hCa] using C.mono_right a (by norm_num [a, u] : a ≤ u)
  have hCau : C a u = 5 / 32 := le_antisymm hCau_le hCau_ge
  have hw_zero : w ⬝ᵥ (S *ᵥ w) = 0 := by rw [hw_quad, hCau]; norm_num
  let e₂ : Fin 4 → ℝ := ![0, 0, 1, 0]
  have he0 : e₂ 0 = 0 := rfl
  have he1 : e₂ 1 = 0 := rfl
  have he2 : e₂ 2 = 1 := rfl
  have he3 : e₂ 3 = 0 := rfl
  have he₂_Sw : e₂ ⬝ᵥ (S *ᵥ w) = (S *ᵥ w) 2 := by
    simp only [dotProduct, Fin.sum_univ_four, he0, he1, he2, he3]
    ring
  have he₂_Se₂ : e₂ ⬝ᵥ (S *ᵥ e₂) = S 2 2 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, he0, he1, he2, he3]
    ring
  have hSw_quad (t : ℝ) : 0 ≤ 2 * t * (S *ᵥ w) 2 + t ^ 2 * S 2 2 := by
    have hnn : 0 ≤ (w + t • e₂) ⬝ᵥ (S *ᵥ (w + t • e₂)) := by
      simpa only [star_trivial] using hS_psd.dotProduct_mulVec_nonneg (w + t • e₂)
    have hsym_e₂w : e₂ ⬝ᵥ (S *ᵥ w) = w ⬝ᵥ (S *ᵥ e₂) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hS_psd.1.isSymm.eq, dotProduct_comm]
    have hw_Se₂ : w ⬝ᵥ (S *ᵥ e₂) = (S *ᵥ w) 2 := hsym_e₂w.symm.trans he₂_Sw
    have hexp : (w + t • e₂) ⬝ᵥ (S *ᵥ (w + t • e₂)) =
        w ⬝ᵥ (S *ᵥ w) + 2 * t * (S *ᵥ w) 2 + t ^ 2 * S 2 2 := by
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
        dotProduct_smul, smul_dotProduct, hw_Se₂, he₂_Sw, he₂_Se₂]
      ring
    linarith [hexp]
  have hS22_nn : 0 ≤ S 2 2 := by
    have hnn := hS_psd.dotProduct_mulVec_nonneg e₂
    simp only [star_trivial] at hnn
    rwa [he₂_Se₂] at hnn
  have hSw2 : (S *ᵥ w) 2 = 0 := quad_nonneg_force_zero hS22_nn hSw_quad
  have hSw2_eq : 4 * C b a - 12 * C b u + 15 / 4 = 0 := by
    rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_four] at hSw2
    simp only [S, valMatrix_apply] at hSw2
    rw [hw0, hw1, hw2, hw3, hQ0s, hQ1s, hQ2s, hQ3s, C.one_right] at hSw2
    norm_num [b] at hSw2
    linarith
  have hC_surv_psi : C.survival = C₁.survival.psi := by rw [hC, psi_survival]
  have hS_surv_psd : (valMatrix C.survival Q Q).PosSemidef :=
    valMatrix_posSemidef_of_eq_psi Q hC_surv_psi
  have ha_symm : unitInterval.symm a = b := by ext; rw [unitInterval.coe_symm_eq]; norm_num [a, b]
  have hu_symm : unitInterval.symm u = u := by ext; rw [unitInterval.coe_symm_eq]; norm_num [u]
  have hC_surv_aa : C.survival a a = 5 / 32 := by
    rw [Copula.survival_apply, ha_symm, hCb]; norm_num [a]
  have hC_surv_uu : C.survival u u = 25 / 96 := by
    rw [Copula.survival_apply, hu_symm, hCuu]; norm_num [u]
  have hCsurv_symm : ∀ x y : unitInterval, C.survival x y = C.survival y x :=
    fun x y ↦ (Copula.isSymmetric_iff.mp (hC_surv_psi ▸ C₁.survival.isSymmetric_psi)) x y
  have hsurv_quad : w ⬝ᵥ (valMatrix C.survival Q Q *ᵥ w) = 15 - 96 * C.survival a u := by
    have hsym := hCsurv_symm u a
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, valMatrix_apply]
    rw [hw0, hw1, hw2, hw3, hQ0s, hQ1s, hQ3s, C.survival.one_right, C.survival.one_left,
      C.survival.one_one, hC_surv_aa, hC_surv_uu, hsym]
    norm_num [a, u]; ring
  have hsurv_nn : 0 ≤ w ⬝ᵥ (valMatrix C.survival Q Q *ᵥ w) := by
    simpa only [star_trivial] using hS_surv_psd.dotProduct_mulVec_nonneg w
  have hCbu : C b u = 13 / 32 := by
    have h1 : C.survival a u ≤ 5 / 32 := by linarith
    have h2 : 5 / 32 ≤ C.survival a u := by
      simpa only [hC_surv_aa] using C.survival.mono_right a (by norm_num [a, u] : a ≤ u)
    have h3 : C.survival a u = 5 / 32 := le_antisymm h1 h2
    rw [Copula.survival_apply, ha_symm, hu_symm] at h3
    norm_num [a, u] at h3
    linarith
  have hCba : C b a = 9 / 32 := by linarith
  have hCba_le : C b a ≤ 1 / 4 := by
    simpa [a] using C.le_right b a
  linarith

end ConcludingRemarks

end Papers.arxiv_2610_13846
