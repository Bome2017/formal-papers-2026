module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bassam Mourad, Issam Kaddoura, Hassan Issa,
   "Negative index, matchings, and nonnegative eigenvalues of tridiagonal stochastic matrices",
   arXiv:2606.21122, https://arxiv.org/abs/2606.21122. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_21122/README.md.
-/

public import Papers.arxiv_2606_21122.SupportGraphs

import Mathlib.Tactic.FinCases

/-!
# Tridiagonal Stochastic Matrices and Frobenius Normal Form Examples

This module formalizes the two concrete tridiagonal stochastic Frobenius-reduction examples in
Subsection 3.3 of Bassam Mourad, Issam Kaddoura, and Hassan Issa, *Negative index, matchings, and
nonnegative eigenvalues of tridiagonal stochastic matrices* (`arXiv:2606.21122`):

1. **`5 × 5` tridiagonal stochastic matrix** (`exTridiagonalFive`): has undirected off-diagonal
   support graph `SimpleGraph.pathGraph 5`, directed strongly connected components `{2}`, `{0, 1}`,
   `{3, 4}` in topological condensation order, and conjugates via the Frobenius permutation
   `exFivePerm` (ordering `2, 0, 1, 3, 4`) to the block upper-triangular matrix
   `exFiveReducedMatrix = exFiveExpectedReducedMatrix`.
2. **`10 × 10` tridiagonal stochastic matrix** (`exTridiagonalTen`): has undirected off-diagonal
   support graph `SimpleGraph.pathGraph 10`, directed strongly connected components `{3}`,
   `{0, 1, 2}`, `{4}`, `{5, 6}`, `{7, 8, 9}` in topological condensation order, and conjugates via
   the Frobenius permutation `exTenPerm` (ordering `3, 0, 1, 2, 4, 5, 6, 7, 8, 9`) to the block
   upper-triangular matrix `exTenReducedMatrix = exTenExpectedReducedMatrix`.

## Main declarations

- `Papers.arxiv_2606_21122.exTridiagonalFive`,
  `Papers.arxiv_2606_21122.exTridiagonalFive_mem_rowStochastic`,
  `Papers.arxiv_2606_21122.exTridiagonalFive_isTridiagonal`,
  `Papers.arxiv_2606_21122.exTridiagonalFive_offDiag_pos_iff`,
  `Papers.arxiv_2606_21122.offDiagSupportGraph_exTridiagonalFive`,
  `Papers.arxiv_2606_21122.exFiveCompIndex`,
  `Papers.arxiv_2606_21122.exTridiagonalFive_compIndex_mono`,
  `Papers.arxiv_2606_21122.exFivePerm`,
  `Papers.arxiv_2606_21122.exFivePermMatrix`,
  `Papers.arxiv_2606_21122.exFiveExpectedReducedMatrix`,
  `Papers.arxiv_2606_21122.exFiveReducedMatrix`,
  `Papers.arxiv_2606_21122.exFiveReducedMatrix_eq`,
  `Papers.arxiv_2606_21122.exFiveReducedMatrix_mem_rowStochastic`,
  `Papers.arxiv_2606_21122.exFiveReducedMatrix_blockUpperTriangular`.
- `Papers.arxiv_2606_21122.exTridiagonalTen`,
  `Papers.arxiv_2606_21122.exTridiagonalTen_mem_rowStochastic`,
  `Papers.arxiv_2606_21122.exTridiagonalTen_isTridiagonal`,
  `Papers.arxiv_2606_21122.exTridiagonalTen_offDiag_pos_iff`,
  `Papers.arxiv_2606_21122.offDiagSupportGraph_exTridiagonalTen`,
  `Papers.arxiv_2606_21122.exTenCompIndex`,
  `Papers.arxiv_2606_21122.exTridiagonalTen_compIndex_mono`,
  `Papers.arxiv_2606_21122.exTenPerm`,
  `Papers.arxiv_2606_21122.exTenPermMatrix`,
  `Papers.arxiv_2606_21122.exTenExpectedReducedMatrix`,
  `Papers.arxiv_2606_21122.exTenReducedMatrix`,
  `Papers.arxiv_2606_21122.exTenReducedMatrix_eq`,
  `Papers.arxiv_2606_21122.exTenReducedMatrix_mem_rowStochastic`,
  `Papers.arxiv_2606_21122.exTenReducedMatrix_blockUpperTriangular`.

## Source correspondence

Corresponds to Subsection 3.3 (`Examples`, lines 950--1294) of `arXiv:2606.21122`
(`MKI5.tex`):
- Lines 950--1099, Example 3.6:
  `exTridiagonalFive`, `exTridiagonalFive_mem_rowStochastic`, `exTridiagonalFive_isTridiagonal`,
  `exTridiagonalFive_offDiag_pos_iff`, `offDiagSupportGraph_exTridiagonalFive`,
  `exFiveCompIndex`, `exTridiagonalFive_compIndex_mono`, `exFivePerm`, `exFivePermMatrix`,
  `exFiveExpectedReducedMatrix`, `exFiveReducedMatrix`, `exFiveReducedMatrix_eq`,
  `exFiveReducedMatrix_mem_rowStochastic`, `exFiveReducedMatrix_blockUpperTriangular`.
- Lines 1102--1294, Example 3.7:
  `exTridiagonalTen`, `exTridiagonalTen_mem_rowStochastic`, `exTridiagonalTen_isTridiagonal`,
  `exTridiagonalTen_offDiag_pos_iff`, `offDiagSupportGraph_exTridiagonalTen`,
  `exTenCompIndex`, `exTridiagonalTen_compIndex_mono`, `exTenPerm`, `exTenPermMatrix`,
  `exTenExpectedReducedMatrix`, `exTenReducedMatrix`, `exTenReducedMatrix_eq`,
  `exTenReducedMatrix_mem_rowStochastic`, `exTenReducedMatrix_blockUpperTriangular`.

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2606_21122

private lemma permMatrix_transpose_mul_mul_permMatrix {n R : Type*} [Fintype n] [DecidableEq n]
    [Semiring R] (σ : Equiv.Perm n) (M : Matrix n n R) :
    (σ.permMatrix R)ᵀ * M * σ.permMatrix R = M.submatrix σ.symm σ.symm := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Equiv.Perm.permMatrix,
    PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq,
    ite_mul, zero_mul, one_mul, mul_ite, mul_zero, mul_one, Matrix.submatrix_apply]
  rw [Finset.sum_eq_single (σ.symm j)]
  · simp only [Equiv.apply_symm_apply, ↓reduceIte]
    rw [Finset.sum_eq_single (σ.symm i)]
    · simp only [Equiv.apply_symm_apply, ↓reduceIte]
    · intro k _ hk
      have hne : σ k ≠ i := fun h ↦ hk (σ.injective (h.trans (σ.apply_symm_apply i).symm))
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro l _ hl
    have hne : σ l ≠ j := fun h ↦ hl (σ.injective (h.trans (σ.apply_symm_apply j).symm))
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### 1. Five-by-Five Tridiagonal Stochastic Frobenius Reduction -/

section FiveByFiveExample

/-- Concrete `5 × 5` tridiagonal row-stochastic matrix with three strongly connected
components `{2}`, `{0, 1}`, and `{3, 4}`. -/
@[expose] noncomputable def exTridiagonalFive : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j ↦
    match i.val with
    | 0 => if j.val = 0 ∨ j.val = 1 then 1 / 2 else 0
    | 1 => if j.val = 0 ∨ j.val = 1 then 1 / 2 else 0
    | 2 => if j.val = 2 then 1 / 5 else if j.val = 1 ∨ j.val = 3 then 2 / 5 else 0
    | 3 => if j.val = 3 ∨ j.val = 4 then 1 / 2 else 0
    | 4 => if j.val = 3 ∨ j.val = 4 then 1 / 2 else 0
    | _ => 0

theorem exTridiagonalFive_def :
    exTridiagonalFive = Matrix.of fun i j : Fin 5 ↦
      match i.val with
      | 0 => if j.val = 0 ∨ j.val = 1 then 1 / 2 else 0
      | 1 => if j.val = 0 ∨ j.val = 1 then 1 / 2 else 0
      | 2 => if j.val = 2 then 1 / 5 else if j.val = 1 ∨ j.val = 3 then 2 / 5 else 0
      | 3 => if j.val = 3 ∨ j.val = 4 then 1 / 2 else 0
      | 4 => if j.val = 3 ∨ j.val = 4 then 1 / 2 else 0
      | _ => 0 := rfl

/-- `exTridiagonalFive` is row-stochastic. -/
theorem exTridiagonalFive_mem_rowStochastic :
    exTridiagonalFive ∈ Matrix.rowStochastic ℝ (Fin 5) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp only [Matrix.of_apply, exTridiagonalFive] <;> norm_num
  · fin_cases i <;> simp [Fin.sum_univ_succ, exTridiagonalFive] <;> norm_num

/-- `exTridiagonalFive` is tridiagonal. -/
theorem exTridiagonalFive_isTridiagonal : exTridiagonalFive.IsTridiagonal := by
  rw [Matrix.isTridiagonal_iff]
  intro i j hfar
  fin_cases i <;> fin_cases j <;> first | exact absurd hfar (by decide) | rfl

/-- The non-loop directed edges `i → j` (`0 < P i j` with `i ≠ j`) of `exTridiagonalFive`. -/
theorem exTridiagonalFive_offDiag_pos_iff (i j : Fin 5) (hij : i ≠ j) :
    0 < exTridiagonalFive i j ↔
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 1) ∨
        (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | norm_num [exTridiagonalFive]

/-- The undirected off-diagonal support graph of `exTridiagonalFive` is
`SimpleGraph.pathGraph 5`. -/
theorem offDiagSupportGraph_exTridiagonalFive :
    offDiagSupportGraph exTridiagonalFive = SimpleGraph.pathGraph 5 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [offDiagSupportGraph_adj, SimpleGraph.pathGraph_adj, exTridiagonalFive, ne_eq] <;>
    norm_num

/-- Topological condensation component index for `exTridiagonalFive`:
`E₁ = {2}`, `E₂ = {0, 1}`, `E₃ = {3, 4}`. -/
@[expose] def exFiveCompIndex (i : Fin 5) : Fin 3 :=
  match i.val with
  | 2 => 0
  | 0 | 1 => 1
  | _ => 2

theorem exFiveCompIndex_def :
    exFiveCompIndex = fun i : Fin 5 ↦
      match i.val with
      | 2 => 0
      | 0 | 1 => 1
      | _ => 2 := rfl

/-- Every positive transition of `exTridiagonalFive` goes to a component of index at least as
large in the Frobenius condensation order. -/
theorem exTridiagonalFive_compIndex_mono {i j : Fin 5} (hij : 0 < exTridiagonalFive i j) :
    exFiveCompIndex i ≤ exFiveCompIndex j := by
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.of_apply, exTridiagonalFive, exFiveCompIndex] at hij ⊢ <;>
    norm_num at hij <;>
    decide

/-- Frobenius permutation on `Fin 5` placing the vertices in order `(2, 0, 1, 3, 4)`
(corresponding to 1-indexed `3, 1, 2, 4, 5`). -/
@[expose] def exFivePerm : Equiv.Perm (Fin 5) where
  toFun
    | 0 => 1
    | 1 => 2
    | 2 => 0
    | 3 => 3
    | 4 => 4
  invFun
    | 0 => 2
    | 1 => 0
    | 2 => 1
    | 3 => 3
    | 4 => 4
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- The `5 × 5` Frobenius permutation matrix `Q = exFivePerm.permMatrix ℝ`. -/
@[expose] noncomputable def exFivePermMatrix : Matrix (Fin 5) (Fin 5) ℝ :=
  exFivePerm.permMatrix ℝ

theorem exFivePermMatrix_def : exFivePermMatrix = exFivePerm.permMatrix ℝ := rfl

/-- The expected block upper-triangular `5 × 5` matrix `Qᵀ P Q` with diagonal blocks of sizes
`1, 2, 2`. -/
@[expose] noncomputable def exFiveExpectedReducedMatrix : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j ↦
    match i.val with
    | 0 => if j.val = 0 then 1 / 5 else if j.val = 2 ∨ j.val = 3 then 2 / 5 else 0
    | 1 => if j.val = 1 ∨ j.val = 2 then 1 / 2 else 0
    | 2 => if j.val = 1 ∨ j.val = 2 then 1 / 2 else 0
    | 3 => if j.val = 3 ∨ j.val = 4 then 1 / 2 else 0
    | 4 => if j.val = 3 ∨ j.val = 4 then 1 / 2 else 0
    | _ => 0

theorem exFiveExpectedReducedMatrix_def :
    exFiveExpectedReducedMatrix = Matrix.of fun i j : Fin 5 ↦
      match i.val with
      | 0 => if j.val = 0 then 1 / 5 else if j.val = 2 ∨ j.val = 3 then 2 / 5 else 0
      | 1 => if j.val = 1 ∨ j.val = 2 then 1 / 2 else 0
      | 2 => if j.val = 1 ∨ j.val = 2 then 1 / 2 else 0
      | 3 => if j.val = 3 ∨ j.val = 4 then 1 / 2 else 0
      | 4 => if j.val = 3 ∨ j.val = 4 then 1 / 2 else 0
      | _ => 0 := rfl

/-- The Frobenius-reduced matrix `Qᵀ * exTridiagonalFive * Q`. -/
@[expose] noncomputable def exFiveReducedMatrix : Matrix (Fin 5) (Fin 5) ℝ :=
  exFivePermMatrixᵀ * exTridiagonalFive * exFivePermMatrix

theorem exFiveReducedMatrix_def :
    exFiveReducedMatrix = exFivePermMatrixᵀ * exTridiagonalFive * exFivePermMatrix := rfl

/-- Exact entrywise identity `exFivePermMatrixᵀ * exTridiagonalFive * exFivePermMatrix =
exFiveExpectedReducedMatrix`. -/
theorem exFiveReducedMatrix_eq : exFiveReducedMatrix = exFiveExpectedReducedMatrix := by
  ext i j
  rw [exFiveReducedMatrix, exFivePermMatrix, permMatrix_transpose_mul_mul_permMatrix,
    Matrix.submatrix_apply]
  fin_cases i <;> fin_cases j <;> rfl

/-- `exFiveReducedMatrix` remains row-stochastic. -/
theorem exFiveReducedMatrix_mem_rowStochastic :
    exFiveReducedMatrix ∈ Matrix.rowStochastic ℝ (Fin 5) := by
  rw [exFiveReducedMatrix, exFivePermMatrix, permMatrix_transpose_mul_mul_permMatrix]
  exact Matrix.reindex_mem_rowStochastic exTridiagonalFive_mem_rowStochastic

/-- All sub-block entries strictly below the diagonal blocks `{0}`, `{1, 2}`, and `{3, 4}` in
`exFiveReducedMatrix` vanish. -/
theorem exFiveReducedMatrix_blockUpperTriangular {i j : Fin 5}
    (hsub : (1 ≤ (i : ℕ) ∧ (j : ℕ) = 0) ∨ (3 ≤ (i : ℕ) ∧ (j : ℕ) ≤ 2)) :
    exFiveReducedMatrix i j = 0 := by
  rw [exFiveReducedMatrix_eq]
  fin_cases i <;> fin_cases j <;> first | exact absurd hsub (by decide) | rfl

end FiveByFiveExample

/-! ### 2. Ten-by-Ten Tridiagonal Stochastic Frobenius Reduction -/

section TenByTenExample

/-- Concrete `10 × 10` tridiagonal row-stochastic matrix with five strongly connected
components `{3}`, `{0, 1, 2}`, `{4}`, `{5, 6}`, and `{7, 8, 9}`. -/
@[expose] noncomputable def exTridiagonalTen : Matrix (Fin 10) (Fin 10) ℝ :=
  Matrix.of fun i j ↦
    match i.val with
    | 0 => if j.val = 0 ∨ j.val = 1 then 1 / 2 else 0
    | 1 => if j.val = 1 then 1 / 2 else if j.val = 0 ∨ j.val = 2 then 1 / 4 else 0
    | 2 => if j.val = 1 ∨ j.val = 2 then 1 / 2 else 0
    | 3 => if j.val = 3 then 1 / 2 else if j.val = 2 ∨ j.val = 4 then 1 / 4 else 0
    | 4 => if j.val = 4 ∨ j.val = 5 then 1 / 2 else 0
    | 5 => if j.val = 5 ∨ j.val = 6 then 1 / 2 else 0
    | 6 => if j.val = 6 then 1 / 2 else if j.val = 5 ∨ j.val = 7 then 1 / 4 else 0
    | 7 => if j.val = 7 ∨ j.val = 8 then 1 / 2 else 0
    | 8 => if j.val = 8 then 1 / 2 else if j.val = 7 ∨ j.val = 9 then 1 / 4 else 0
    | 9 => if j.val = 8 ∨ j.val = 9 then 1 / 2 else 0
    | _ => 0

theorem exTridiagonalTen_def :
    exTridiagonalTen = Matrix.of fun i j : Fin 10 ↦
      match i.val with
      | 0 => if j.val = 0 ∨ j.val = 1 then 1 / 2 else 0
      | 1 => if j.val = 1 then 1 / 2 else if j.val = 0 ∨ j.val = 2 then 1 / 4 else 0
      | 2 => if j.val = 1 ∨ j.val = 2 then 1 / 2 else 0
      | 3 => if j.val = 3 then 1 / 2 else if j.val = 2 ∨ j.val = 4 then 1 / 4 else 0
      | 4 => if j.val = 4 ∨ j.val = 5 then 1 / 2 else 0
      | 5 => if j.val = 5 ∨ j.val = 6 then 1 / 2 else 0
      | 6 => if j.val = 6 then 1 / 2 else if j.val = 5 ∨ j.val = 7 then 1 / 4 else 0
      | 7 => if j.val = 7 ∨ j.val = 8 then 1 / 2 else 0
      | 8 => if j.val = 8 then 1 / 2 else if j.val = 7 ∨ j.val = 9 then 1 / 4 else 0
      | 9 => if j.val = 8 ∨ j.val = 9 then 1 / 2 else 0
      | _ => 0 := rfl

/-- `exTridiagonalTen` is row-stochastic. -/
theorem exTridiagonalTen_mem_rowStochastic :
    exTridiagonalTen ∈ Matrix.rowStochastic ℝ (Fin 10) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp only [Matrix.of_apply, exTridiagonalTen] <;> norm_num
  · fin_cases i <;> simp [Fin.sum_univ_succ, exTridiagonalTen] <;> norm_num

/-- `exTridiagonalTen` is tridiagonal. -/
theorem exTridiagonalTen_isTridiagonal : exTridiagonalTen.IsTridiagonal := by
  rw [Matrix.isTridiagonal_iff]
  intro i j hfar
  fin_cases i <;> fin_cases j <;> first | exact absurd hfar (by decide) | rfl

/-- The non-loop directed edges `i → j` (`0 < P i j` with `i ≠ j`) of `exTridiagonalTen`. -/
theorem exTridiagonalTen_offDiag_pos_iff (i j : Fin 10) (hij : i ≠ j) :
    0 < exTridiagonalTen i j ↔
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
        (i = 3 ∧ j = 2) ∨ (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 6) ∨
        (i = 6 ∧ j = 5) ∨ (i = 6 ∧ j = 7) ∨ (i = 7 ∧ j = 8) ∨ (i = 8 ∧ j = 7) ∨
        (i = 8 ∧ j = 9) ∨ (i = 9 ∧ j = 8) := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | norm_num [exTridiagonalTen]

/-- The undirected off-diagonal support graph of `exTridiagonalTen` is
`SimpleGraph.pathGraph 10`. -/
theorem offDiagSupportGraph_exTridiagonalTen :
    offDiagSupportGraph exTridiagonalTen = SimpleGraph.pathGraph 10 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [offDiagSupportGraph_adj, SimpleGraph.pathGraph_adj, exTridiagonalTen, ne_eq] <;>
    norm_num

/-- Topological condensation component index for `exTridiagonalTen`:
`E₁ = {3}`, `E₂ = {0, 1, 2}`, `E₃ = {4}`, `E₄ = {5, 6}`, `E₅ = {7, 8, 9}`. -/
@[expose] def exTenCompIndex (i : Fin 10) : Fin 5 :=
  match i.val with
  | 3 => 0
  | 0 | 1 | 2 => 1
  | 4 => 2
  | 5 | 6 => 3
  | _ => 4

theorem exTenCompIndex_def :
    exTenCompIndex = fun i : Fin 10 ↦
      match i.val with
      | 3 => 0
      | 0 | 1 | 2 => 1
      | 4 => 2
      | 5 | 6 => 3
      | _ => 4 := rfl

/-- Every positive transition of `exTridiagonalTen` goes to a component of index at least as
large in the Frobenius condensation order. -/
theorem exTridiagonalTen_compIndex_mono {i j : Fin 10} (hij : 0 < exTridiagonalTen i j) :
    exTenCompIndex i ≤ exTenCompIndex j := by
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.of_apply, exTridiagonalTen, exTenCompIndex] at hij ⊢ <;>
    norm_num at hij <;>
    decide

/-- Frobenius permutation on `Fin 10` placing the vertices in order `(3, 0, 1, 2, 4, 5, 6, 7, 8, 9)`
(corresponding to 1-indexed `4, 1, 2, 3, 5, 6, 7, 8, 9, 10`). -/
@[expose] def exTenPerm : Equiv.Perm (Fin 10) where
  toFun
    | 0 => 1
    | 1 => 2
    | 2 => 3
    | 3 => 0
    | 4 => 4
    | 5 => 5
    | 6 => 6
    | 7 => 7
    | 8 => 8
    | 9 => 9
  invFun
    | 0 => 3
    | 1 => 0
    | 2 => 1
    | 3 => 2
    | 4 => 4
    | 5 => 5
    | 6 => 6
    | 7 => 7
    | 8 => 8
    | 9 => 9
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- The `10 × 10` Frobenius permutation matrix `Q = exTenPerm.permMatrix ℝ`. -/
@[expose] noncomputable def exTenPermMatrix : Matrix (Fin 10) (Fin 10) ℝ :=
  exTenPerm.permMatrix ℝ

theorem exTenPermMatrix_def : exTenPermMatrix = exTenPerm.permMatrix ℝ := rfl

/-- The expected block upper-triangular `10 × 10` matrix `Qᵀ P Q` with diagonal blocks of sizes
`1, 3, 1, 2, 3`. -/
@[expose] noncomputable def exTenExpectedReducedMatrix : Matrix (Fin 10) (Fin 10) ℝ :=
  Matrix.of fun i j ↦
    match i.val with
    | 0 => if j.val = 0 then 1 / 2 else if j.val = 3 ∨ j.val = 4 then 1 / 4 else 0
    | 1 => if j.val = 1 ∨ j.val = 2 then 1 / 2 else 0
    | 2 => if j.val = 2 then 1 / 2 else if j.val = 1 ∨ j.val = 3 then 1 / 4 else 0
    | 3 => if j.val = 2 ∨ j.val = 3 then 1 / 2 else 0
    | 4 => if j.val = 4 ∨ j.val = 5 then 1 / 2 else 0
    | 5 => if j.val = 5 ∨ j.val = 6 then 1 / 2 else 0
    | 6 => if j.val = 6 then 1 / 2 else if j.val = 5 ∨ j.val = 7 then 1 / 4 else 0
    | 7 => if j.val = 7 ∨ j.val = 8 then 1 / 2 else 0
    | 8 => if j.val = 8 then 1 / 2 else if j.val = 7 ∨ j.val = 9 then 1 / 4 else 0
    | 9 => if j.val = 8 ∨ j.val = 9 then 1 / 2 else 0
    | _ => 0

theorem exTenExpectedReducedMatrix_def :
    exTenExpectedReducedMatrix = Matrix.of fun i j : Fin 10 ↦
      match i.val with
      | 0 => if j.val = 0 then 1 / 2 else if j.val = 3 ∨ j.val = 4 then 1 / 4 else 0
      | 1 => if j.val = 1 ∨ j.val = 2 then 1 / 2 else 0
      | 2 => if j.val = 2 then 1 / 2 else if j.val = 1 ∨ j.val = 3 then 1 / 4 else 0
      | 3 => if j.val = 2 ∨ j.val = 3 then 1 / 2 else 0
      | 4 => if j.val = 4 ∨ j.val = 5 then 1 / 2 else 0
      | 5 => if j.val = 5 ∨ j.val = 6 then 1 / 2 else 0
      | 6 => if j.val = 6 then 1 / 2 else if j.val = 5 ∨ j.val = 7 then 1 / 4 else 0
      | 7 => if j.val = 7 ∨ j.val = 8 then 1 / 2 else 0
      | 8 => if j.val = 8 then 1 / 2 else if j.val = 7 ∨ j.val = 9 then 1 / 4 else 0
      | 9 => if j.val = 8 ∨ j.val = 9 then 1 / 2 else 0
      | _ => 0 := rfl

/-- The Frobenius-reduced matrix `Qᵀ * exTridiagonalTen * Q`. -/
@[expose] noncomputable def exTenReducedMatrix : Matrix (Fin 10) (Fin 10) ℝ :=
  exTenPermMatrixᵀ * exTridiagonalTen * exTenPermMatrix

theorem exTenReducedMatrix_def :
    exTenReducedMatrix = exTenPermMatrixᵀ * exTridiagonalTen * exTenPermMatrix := rfl

/-- Exact entrywise identity `exTenPermMatrixᵀ * exTridiagonalTen * exTenPermMatrix =
exTenExpectedReducedMatrix`. -/
theorem exTenReducedMatrix_eq : exTenReducedMatrix = exTenExpectedReducedMatrix := by
  ext i j
  rw [exTenReducedMatrix, exTenPermMatrix, permMatrix_transpose_mul_mul_permMatrix,
    Matrix.submatrix_apply]
  fin_cases i <;> fin_cases j <;> rfl

/-- `exTenReducedMatrix` remains row-stochastic. -/
theorem exTenReducedMatrix_mem_rowStochastic :
    exTenReducedMatrix ∈ Matrix.rowStochastic ℝ (Fin 10) := by
  rw [exTenReducedMatrix, exTenPermMatrix, permMatrix_transpose_mul_mul_permMatrix]
  exact Matrix.reindex_mem_rowStochastic exTridiagonalTen_mem_rowStochastic

/-- All sub-block entries strictly below the five diagonal blocks `{0}`, `{1, 2, 3}`, `{4}`,
`{5, 6}`, and `{7, 8, 9}` in `exTenReducedMatrix` vanish. -/
theorem exTenReducedMatrix_blockUpperTriangular {i j : Fin 10}
    (hsub : (1 ≤ (i : ℕ) ∧ (j : ℕ) = 0) ∨ (4 ≤ (i : ℕ) ∧ (j : ℕ) ≤ 3) ∨
      (5 ≤ (i : ℕ) ∧ (j : ℕ) ≤ 4) ∨ (7 ≤ (i : ℕ) ∧ (j : ℕ) ≤ 6)) :
    exTenReducedMatrix i j = 0 := by
  rw [exTenReducedMatrix_eq]
  fin_cases i <;> fin_cases j <;> first | exact absurd hsub (by decide) | rfl

end TenByTenExample

end Papers.arxiv_2606_21122
