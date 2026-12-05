module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Erben, "Toeplitz Determinants and
   Admissible Correlation Intervals", arXiv:2606.24603, https://arxiv.org/abs/2606.24603.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Determinant.Condensation
public import PaperLib.NumericalAnalysis.LinearAlgebra.DiagonalSparsity.Diagonals
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Tactic.LinearCombination

/-!
# Symmetric Toeplitz Correlation Matrices and the Desnanot–Jacobi Identity

This module constructs the finite symmetric Toeplitz correlation matrix
`A_N = (r_{|i-j|})_{0 ≤ i, j < N}` associated with a sequence `r : ℕ → R`, develops its
principal and off-diagonal minor calculus, and proves the Desnanot–Jacobi specialization
`D_{n+1} D_{n-1} = D_n^2 - E_n^2` together with the exact affine-linear dependence of the
off-diagonal minor determinant `E_n` on `r_n`.

## Main declarations

* `Papers.arxiv_2606_24603.corrMatrix`, `Papers.arxiv_2606_24603.corrDet`,
  `Papers.arxiv_2606_24603.offDiagCornerMinor`, `Papers.arxiv_2606_24603.offDiagDet`
* `Papers.arxiv_2606_24603.isToeplitz_corrMatrix`, `Papers.arxiv_2606_24603.corrMatrix_isSymm`,
  `Papers.arxiv_2606_24603.corrMatrix_isHermitian`,
  `Papers.arxiv_2606_24603.interiorCore_corrMatrix`
* `Papers.arxiv_2606_24603.corrDet_mul_corrDet_pred_eq`
* `Papers.arxiv_2606_24603.offDiagDet_update_eq`, `Papers.arxiv_2606_24603.offDiagDet_eq_add_mul`

## Source correspondence

* Sections 1 and 2 (`SH_research_note.tex`, `arXiv:2606.24603`):
  - Correlation matrix `A_N = (r_{|i-j|})` and `D_N = det(A_N)`:
    `Papers.arxiv_2606_24603.corrMatrix`, `Papers.arxiv_2606_24603.corrDet`
  - Equation `\label{eq:DJ}` (`D_{n+1} D_{n-1} = D_n^2 - E_n^2`):
    `Papers.arxiv_2606_24603.corrDet_mul_corrDet_pred_eq`
  - Linear dependence `E_n = a + b r_n` and `b = ± D_{n-1}`:
    `Papers.arxiv_2606_24603.offDiagDet_update_eq`, `Papers.arxiv_2606_24603.offDiagDet_eq_add_mul`,
    `Papers.arxiv_2606_24603.abs_coeff_offDiagDet`
-/

@[expose] public section

open Matrix

namespace Papers.arxiv_2606_24603

/-! ### 1. Symmetric Toeplitz correlation matrices and minors -/

section Basic

variable {R : Type*}

/-- The `N × N` symmetric Toeplitz correlation matrix `A_N = (r_{|i-j|})_{0 ≤ i, j < N}`
constructed from a sequence `r : ℕ → R`. -/
def corrMatrix (r : ℕ → R) (N : ℕ) : Matrix (Fin N) (Fin N) R :=
  Matrix.toeplitz N fun k ↦ r k.natAbs

/-- Definitional equation for `Papers.arxiv_2606_24603.corrMatrix`. -/
theorem corrMatrix_def (r : ℕ → R) (N : ℕ) :
    corrMatrix r N = Matrix.toeplitz N fun k ↦ r k.natAbs := rfl

/-- Entrywise evaluation of `Papers.arxiv_2606_24603.corrMatrix`. -/
@[simp, grind =]
theorem corrMatrix_apply (r : ℕ → R) (N : ℕ) (i j : Fin N) :
    corrMatrix r N i j = r ((j : ℤ) - (i : ℤ)).natAbs := rfl

/-- Symmetric entrywise evaluation of `Papers.arxiv_2606_24603.corrMatrix` using
`(i : ℤ) - (j : ℤ)`. -/
theorem corrMatrix_apply_sub (r : ℕ → R) (N : ℕ) (i j : Fin N) :
    corrMatrix r N i j = r ((i : ℤ) - (j : ℤ)).natAbs := by
  rw [corrMatrix_apply, ← Int.natAbs_neg, neg_sub]

/-- Entrywise evaluation of `Papers.arxiv_2606_24603.corrMatrix` when `i ≤ j`. -/
theorem corrMatrix_apply_of_le (r : ℕ → R) {N : ℕ} {i j : Fin N} (hij : i ≤ j) :
    corrMatrix r N i j = r ((j : ℕ) - (i : ℕ)) := by
  rw [corrMatrix_apply]
  congr 1
  have hij' : (i : ℕ) ≤ (j : ℕ) := hij
  omega

/-- Entrywise evaluation of `Papers.arxiv_2606_24603.corrMatrix` when `j ≤ i`. -/
theorem corrMatrix_apply_of_ge (r : ℕ → R) {N : ℕ} {i j : Fin N} (hji : j ≤ i) :
    corrMatrix r N i j = r ((i : ℕ) - (j : ℕ)) := by
  rw [corrMatrix_apply_sub]
  congr 1
  have hji' : (j : ℕ) ≤ (i : ℕ) := hji
  omega

/-- Every correlation matrix `corrMatrix r N` is a Toeplitz matrix. -/
theorem isToeplitz_corrMatrix (r : ℕ → R) (N : ℕ) : (corrMatrix r N).IsToeplitz :=
  Matrix.isToeplitz_toeplitz N fun k ↦ r k.natAbs

/-- Correlation matrices are invariant under transposition. -/
@[simp]
theorem corrMatrix_transpose (r : ℕ → R) (N : ℕ) : (corrMatrix r N)ᵀ = corrMatrix r N := by
  ext i j
  rw [transpose_apply, corrMatrix_apply_sub, corrMatrix_apply]

/-- Correlation matrices are symmetric. -/
theorem corrMatrix_isSymm (r : ℕ → R) (N : ℕ) : (corrMatrix r N).IsSymm :=
  corrMatrix_transpose r N

/-- Real correlation matrices are Hermitian. -/
theorem corrMatrix_isHermitian (r : ℕ → ℝ) (N : ℕ) : (corrMatrix r N).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, corrMatrix_transpose]

/-- Deleting the last row and column of `A_{n+1}` leaves `A_n`. -/
@[simp]
theorem corrMatrix_submatrix_castSucc (r : ℕ → R) (n : ℕ) :
    (corrMatrix r (n + 1)).submatrix Fin.castSucc Fin.castSucc = corrMatrix r n := by
  ext i j
  simp

/-- Deleting the first row and column of `A_{n+1}` leaves `A_n` by Toeplitz shift invariance. -/
@[simp]
theorem corrMatrix_submatrix_succ (r : ℕ → R) (n : ℕ) :
    (corrMatrix r (n + 1)).submatrix Fin.succ Fin.succ = corrMatrix r n := by
  ext i j
  simp [Fin.val_succ]

/-- Every leading principal `k × k` submatrix of `A_n` (`k ≤ n`) equals `A_k`. -/
theorem corrMatrix_submatrix_castLE (r : ℕ → R) {k n : ℕ} (hk : k ≤ n) :
    (corrMatrix r n).submatrix (Fin.castLE hk) (Fin.castLE hk) = corrMatrix r k := by
  ext i j
  simp

/-- The interior core of `A_{n+2}` (obtained by deleting rows and columns `0` and `n + 1`)
is `A_n`. -/
@[simp]
theorem interiorCore_corrMatrix (r : ℕ → R) (n : ℕ) :
    Matrix.interiorCore (corrMatrix r (n + 2)) = corrMatrix r n := by
  ext i j
  simp [Matrix.interiorCore_apply, Fin.val_castSucc, Fin.val_succ]

/-- Updating `r n` leaves `A_k` unchanged whenever `k ≤ n`. -/
theorem corrMatrix_update_of_le (r : ℕ → R) {k n : ℕ} (hk : k ≤ n) (x : R) :
    corrMatrix (Function.update r n x) k = corrMatrix r k := by
  ext i j
  have hne : ((j : ℤ) - (i : ℤ)).natAbs ≠ n := by omega
  simp [Function.update_of_ne hne]

/-- Block decomposition of `A_{n+1}` under `finSumFinEquiv : Fin n ⊕ Fin 1 ≃ Fin (n + 1)`. -/
theorem corrMatrix_submatrix_finSumFinEquiv (r : ℕ → R) (n : ℕ) :
    (corrMatrix r (n + 1)).submatrix finSumFinEquiv finSumFinEquiv =
      fromBlocks (corrMatrix r n) (of fun i _ ↦ r (n - (i : ℕ)))
        (of fun _ j ↦ r (n - (j : ℕ))) (of fun _ _ ↦ r 0) := by
  ext (i | i) (j | j)
  · simp [finSumFinEquiv_apply_left]
  · rw [Subsingleton.elim j 0]
    simp only [submatrix_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      Fin.val_castAdd, Fin.val_natAdd, fromBlocks_apply₁₂, of_apply, corrMatrix_apply]
    congr 1
    omega
  · rw [Subsingleton.elim i 0]
    simp only [submatrix_apply, finSumFinEquiv_apply_right, finSumFinEquiv_apply_left,
      Fin.val_natAdd, Fin.val_castAdd, fromBlocks_apply₂₁, of_apply, corrMatrix_apply_sub]
    congr 1
    omega
  · rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp [finSumFinEquiv_apply_right]

/-- The `n × n` off-diagonal corner minor matrix `M_n` obtained from `A_{n+1}` by deleting the
first row (`0`) and the last column (`Fin.last n`). -/
def offDiagCornerMinor (r : ℕ → R) (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  (corrMatrix r (n + 1)).submatrix Fin.succ Fin.castSucc

/-- Definitional equation for `Papers.arxiv_2606_24603.offDiagCornerMinor`. -/
theorem offDiagCornerMinor_def (r : ℕ → R) (n : ℕ) :
    offDiagCornerMinor r n = (corrMatrix r (n + 1)).submatrix Fin.succ Fin.castSucc := rfl

/-- Entrywise evaluation of `Papers.arxiv_2606_24603.offDiagCornerMinor`. -/
@[simp, grind =]
theorem offDiagCornerMinor_apply (r : ℕ → R) (n : ℕ) (i j : Fin n) :
    offDiagCornerMinor r n i j = r ((j : ℤ) - ((i : ℤ) + 1)).natAbs := by
  simp [offDiagCornerMinor, Fin.val_succ, Fin.val_castSucc]

/-- Deleting row `0` and column `n` of `A_{n+1}` via `Fin.succAbove` equals
`offDiagCornerMinor`. -/
theorem offDiagCornerMinor_eq_succAbove (r : ℕ → R) (n : ℕ) :
    (corrMatrix r (n + 1)).submatrix (0 : Fin (n + 1)).succAbove (Fin.last n).succAbove =
      offDiagCornerMinor r n := by
  ext i j
  simp [Fin.succAbove_zero, Fin.succAbove_last, Fin.val_castSucc, Fin.val_succ]

/-- Deleting row `n` and column `0` of `A_{n+1}` via `Fin.succAbove` equals
`(offDiagCornerMinor r n)ᵀ`. -/
theorem offDiagCornerMinor_transpose_eq_succAbove (r : ℕ → R) (n : ℕ) :
    (corrMatrix r (n + 1)).submatrix (Fin.last n).succAbove (0 : Fin (n + 1)).succAbove =
      (offDiagCornerMinor r n)ᵀ := by
  ext i j
  simp only [submatrix_apply, transpose_apply, offDiagCornerMinor_apply, Fin.succAbove_last,
    Fin.succAbove_zero, Fin.val_castSucc, Fin.val_succ, corrMatrix_apply]
  congr 1
  omega

private theorem offDiagCornerMinor_submatrix_last_succ (r : ℕ → R) (m : ℕ) (x : R) :
    ((offDiagCornerMinor (Function.update r (m + 1) x) (m + 1)).submatrix
      (Fin.last m).succAbove Fin.succ) = corrMatrix r m := by
  ext p q
  simp only [submatrix_apply, Fin.succAbove_last, offDiagCornerMinor_apply, Fin.val_castSucc,
    Fin.val_succ, Nat.cast_add, Nat.cast_one, corrMatrix_apply]
  have hne : (((q : ℤ) + 1) - ((p : ℤ) + 1)).natAbs ≠ m + 1 := by omega
  rw [Function.update_of_ne hne]
  congr 1
  omega

private theorem offDiagCornerMinor_submatrix_castSucc_succ (r : ℕ → R) (m : ℕ) (x y : R)
    (j : Fin m) :
    ((offDiagCornerMinor (Function.update r (m + 1) x) (m + 1)).submatrix
      j.castSucc.succAbove Fin.succ) =
      ((offDiagCornerMinor (Function.update r (m + 1) y) (m + 1)).submatrix
        j.castSucc.succAbove Fin.succ) := by
  ext p q
  simp only [submatrix_apply, offDiagCornerMinor_apply, Fin.val_succ, Nat.cast_add, Nat.cast_one]
  have hp : (j.castSucc.succAbove p : ℕ) ≤ m :=
    Nat.lt_succ_iff.mp (j.castSucc.succAbove p).isLt
  have hq : (q : ℕ) < m := q.isLt
  have hne : (((q : ℤ) + 1) - ((j.castSucc.succAbove p : ℤ) + 1)).natAbs ≠ m + 1 := by omega
  rw [Function.update_of_ne hne, Function.update_of_ne hne]

end Basic

/-! ### 2. Determinants, Desnanot–Jacobi identity, and linearity in `r_n` -/

section Determinants

variable {R : Type*} [CommRing R]

/-- The determinant `D_N = det(A_N)` of the `N × N` correlation matrix `corrMatrix r N`. -/
def corrDet (r : ℕ → R) (N : ℕ) : R :=
  (corrMatrix r N).det

/-- Definitional equation for `Papers.arxiv_2606_24603.corrDet`. -/
theorem corrDet_def (r : ℕ → R) (N : ℕ) : corrDet r N = (corrMatrix r N).det := rfl

@[simp]
theorem corrDet_zero (r : ℕ → R) : corrDet r 0 = 1 := by
  rw [corrDet_def, det_isEmpty]

@[simp]
theorem corrDet_one (r : ℕ → R) : corrDet r 1 = r 0 := by
  rw [corrDet_def, det_fin_one]
  simp

theorem corrDet_two (r : ℕ → R) : corrDet r 2 = r 0 ^ 2 - r 1 ^ 2 := by
  rw [corrDet_def, det_fin_two]
  simp only [corrMatrix_apply]
  norm_num
  ring

/-- Updating `r n` leaves `D_k` unchanged whenever `k ≤ n`. -/
theorem corrDet_update_of_le (r : ℕ → R) {k n : ℕ} (hk : k ≤ n) (x : R) :
    corrDet (Function.update r n x) k = corrDet r k := by
  rw [corrDet_def, corrDet_def, corrMatrix_update_of_le r hk x]

/-- The determinant `E_n` of the off-diagonal corner minor `offDiagCornerMinor r n`. -/
def offDiagDet (r : ℕ → R) (n : ℕ) : R :=
  (offDiagCornerMinor r n).det

/-- Definitional equation for `Papers.arxiv_2606_24603.offDiagDet`. -/
theorem offDiagDet_def (r : ℕ → R) (n : ℕ) :
    offDiagDet r n = (offDiagCornerMinor r n).det := rfl

@[simp]
theorem offDiagDet_zero (r : ℕ → R) : offDiagDet r 0 = 1 := by
  rw [offDiagDet_def, det_isEmpty]

@[simp]
theorem offDiagDet_one (r : ℕ → R) : offDiagDet r 1 = r 1 := by
  rw [offDiagDet_def, det_fin_one]
  simp

/-- Updating `r n` twice preserves the intercept `offDiagDet (Function.update r n 0) n`. -/
theorem offDiagDet_update_zero_update (r : ℕ → R) (n : ℕ) (y : R) :
    offDiagDet (Function.update (Function.update r n y) n 0) n =
      offDiagDet (Function.update r n 0) n := by
  rw [offDiagDet_def, offDiagDet_def, Function.update_idem]

/-- **Desnanot–Jacobi identity for Toeplitz correlation determinants.** For every `n ≥ 1`,
`D_{n+1} * D_{n-1} = D_n^2 - E_n^2`. -/
theorem corrDet_mul_corrDet_pred_eq (r : ℕ → R) {n : ℕ} (hn : 1 ≤ n) :
    corrDet r (n + 1) * corrDet r (n - 1) = corrDet r n ^ 2 - offDiagDet r n ^ 2 := by
  cases n with
  | zero => omega
  | succ m =>
    have hdj := Matrix.det_interiorCore_mul_det (corrMatrix r (m + 2))
    rw [interiorCore_corrMatrix] at hdj
    have hll :
        ((corrMatrix r (m + 2)).submatrix (Fin.last (m + 1)).succAbove
          (Fin.last (m + 1)).succAbove).det = corrDet r (m + 1) := by
      rw [Fin.succAbove_last, corrMatrix_submatrix_castSucc, corrDet_def]
    have h00 :
        ((corrMatrix r (m + 2)).submatrix (0 : Fin (m + 2)).succAbove
          (0 : Fin (m + 2)).succAbove).det = corrDet r (m + 1) := by
      rw [Fin.succAbove_zero, corrMatrix_submatrix_succ, corrDet_def]
    have hl0 :
        ((corrMatrix r (m + 2)).submatrix (Fin.last (m + 1)).succAbove
          (0 : Fin (m + 2)).succAbove).det = offDiagDet r (m + 1) := by
      rw [offDiagCornerMinor_transpose_eq_succAbove, det_transpose, offDiagDet_def]
    have h0l :
        ((corrMatrix r (m + 2)).submatrix (0 : Fin (m + 2)).succAbove
          (Fin.last (m + 1)).succAbove).det = offDiagDet r (m + 1) := by
      rw [offDiagCornerMinor_eq_succAbove, offDiagDet_def]
    rw [hll, h00, hl0, h0l, ← corrDet_def r m, ← corrDet_def r (m + 2)] at hdj
    have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
    rw [hsub]
    linear_combination hdj

/-- **Affine-linear dependence of `E_n` on `r_n`.** Replacing `r n` by `x` gives
`E_n(x) = a + b * x`, where `a = E_n(0)` is independent of `r n` and
`b = (-1) ^ (n - 1) * D_{n-1}`. -/
theorem offDiagDet_update_eq (r : ℕ → R) {n : ℕ} (hn : 1 ≤ n) (x : R) :
    offDiagDet (Function.update r n x) n =
      offDiagDet (Function.update r n 0) n + ((-1 : R) ^ (n - 1) * corrDet r (n - 1)) * x := by
  cases n with
  | zero => omega
  | succ m =>
    rw [offDiagDet_def, offDiagDet_def, Nat.succ_sub_one,
      det_succ_column_zero (offDiagCornerMinor (Function.update r (m + 1) x) (m + 1)),
      det_succ_column_zero (offDiagCornerMinor (Function.update r (m + 1) 0) (m + 1)),
      Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hsum :
        (∑ j : Fin m, (-1 : R) ^ (j.castSucc : ℕ) *
          offDiagCornerMinor (Function.update r (m + 1) x) (m + 1) j.castSucc 0 *
          ((offDiagCornerMinor (Function.update r (m + 1) x) (m + 1)).submatrix
            j.castSucc.succAbove Fin.succ).det) =
          (∑ j : Fin m, (-1 : R) ^ (j.castSucc : ℕ) *
            offDiagCornerMinor (Function.update r (m + 1) 0) (m + 1) j.castSucc 0 *
            ((offDiagCornerMinor (Function.update r (m + 1) 0) (m + 1)).submatrix
              j.castSucc.succAbove Fin.succ).det) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h0j :
          offDiagCornerMinor (Function.update r (m + 1) x) (m + 1) j.castSucc 0 =
            offDiagCornerMinor (Function.update r (m + 1) 0) (m + 1) j.castSucc 0 := by
        simp only [offDiagCornerMinor_apply, Fin.val_zero, Nat.cast_zero, Fin.val_castSucc]
        have hne : ((0 : ℤ) - ((j : ℤ) + 1)).natAbs ≠ m + 1 := by omega
        rw [Function.update_of_ne hne, Function.update_of_ne hne]
      rw [h0j, offDiagCornerMinor_submatrix_castSucc_succ r m x 0 j]
    have hlastx :
        offDiagCornerMinor (Function.update r (m + 1) x) (m + 1) (Fin.last m) 0 = x := by
      simp only [offDiagCornerMinor_apply, Fin.val_zero, Nat.cast_zero, Fin.val_last]
      have heq : ((0 : ℤ) - ((m : ℤ) + 1)).natAbs = m + 1 := by omega
      rw [heq, Function.update_self]
    have hlast0 :
        offDiagCornerMinor (Function.update r (m + 1) 0) (m + 1) (Fin.last m) 0 = 0 := by
      simp only [offDiagCornerMinor_apply, Fin.val_zero, Nat.cast_zero, Fin.val_last]
      have heq : ((0 : ℤ) - ((m : ℤ) + 1)).natAbs = m + 1 := by omega
      rw [heq, Function.update_self]
    rw [hsum, hlastx, hlast0, offDiagCornerMinor_submatrix_last_succ, Fin.val_last,
      mul_zero, zero_mul, add_zero, corrDet_def]
    ring

/-- Expansion of `E_n` directly at `r n`:
`E_n = E_n(0) + ((-1) ^ (n - 1) * D_{n-1}) * r n`. -/
theorem offDiagDet_eq_add_mul (r : ℕ → R) {n : ℕ} (hn : 1 ≤ n) :
    offDiagDet r n =
      offDiagDet (Function.update r n 0) n + ((-1 : R) ^ (n - 1) * corrDet r (n - 1)) * r n := by
  have h := offDiagDet_update_eq r hn (r n)
  simpa [Function.update_eq_self] using h

/-- For `n ≥ 1`, the slope `b = (-1) ^ (n - 1) * D_{n-1}` of `E_n` satisfies
`b ^ 2 = D_{n-1} ^ 2`. -/
theorem coeff_offDiagDet_sq (r : ℕ → R) (n : ℕ) :
    ((-1 : R) ^ (n - 1) * corrDet r (n - 1)) ^ 2 = corrDet r (n - 1) ^ 2 := by
  rw [mul_pow, ← pow_mul, mul_comm (n - 1) 2, pow_mul, neg_one_sq, one_pow, one_mul]

end Determinants

/-! ### 3. Real positivity and submatrix monotonicity -/

section Positivity

/-- If `A_n` is positive semidefinite and `k ≤ n`, then `A_k` is positive semidefinite. -/
theorem corrMatrix_posSemidef_of_le {r : ℕ → ℝ} {k n : ℕ} (hk : k ≤ n)
    (hAn : (corrMatrix r n).PosSemidef) : (corrMatrix r k).PosSemidef := by
  rw [← corrMatrix_submatrix_castLE r hk]
  exact hAn.submatrix _

/-- If `A_n` is positive definite and `k ≤ n`, then `A_k` is positive definite. -/
theorem corrMatrix_posDef_of_le {r : ℕ → ℝ} {k n : ℕ} (hk : k ≤ n)
    (hAn : (corrMatrix r n).PosDef) : (corrMatrix r k).PosDef := by
  rw [← corrMatrix_submatrix_castLE r hk]
  exact hAn.submatrix (Fin.castLE_injective hk)

/-- If `A_n` is positive definite, then `0 < D_n`. -/
theorem corrDet_pos_of_posDef {r : ℕ → ℝ} {n : ℕ} (hAn : (corrMatrix r n).PosDef) :
    0 < corrDet r n := by
  rw [corrDet_def]
  exact hAn.det_pos

/-- If `A_n` is positive semidefinite, then `0 ≤ D_n`. -/
theorem corrDet_nonneg_of_posSemidef {r : ℕ → ℝ} {n : ℕ} (hAn : (corrMatrix r n).PosSemidef) :
    0 ≤ corrDet r n := by
  rw [corrDet_def]
  exact hAn.det_nonneg

/-- For real sequences with `0 ≤ D_{n-1}`, the slope `b = (-1) ^ (n - 1) * D_{n-1}` satisfies
`|b| = D_{n-1}`. -/
theorem abs_coeff_offDiagDet {r : ℕ → ℝ} {n : ℕ} (hD : 0 ≤ corrDet r (n - 1)) :
    |(-1 : ℝ) ^ (n - 1) * corrDet r (n - 1)| = corrDet r (n - 1) := by
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hD]

end Positivity

end Papers.arxiv_2606_24603
