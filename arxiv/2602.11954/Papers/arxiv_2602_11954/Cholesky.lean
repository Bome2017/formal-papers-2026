module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guilhem Repetto, Nojan Sheybani, Gabrielle
   De Micheli, Farinaz Koushanfar, "PAC to the Future: Zero-Knowledge Proofs of PAC Private
   Systems", arXiv:2602.11954, https://arxiv.org/abs/2602.11954. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.LinearAlgebra.Matrix.Cholesky.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Matrix.Cholesky.Equiv

/-!
# Cholesky Decomposition (Appendix A)

Formalization of the Cholesky decomposition lemma from Appendix A (`main.tex:1381-1384`) of
*PAC to the Future: Zero-Knowledge Proofs of PAC Private Systems* (`arXiv:2602.11954`), together
with invertibility and the diagonal specialization used in Algorithm 3 (`main.tex:652-688`).

## Main definitions

- `Papers.arxiv_2602_11954.posDefMatrixOfPosDef`: packages a `Matrix.PosDef` real matrix into
  `TauCeti.PosDefMatrix`.
- `Papers.arxiv_2602_11954.choleskyFactor`: the unique lower-triangular positive-diagonal
  Cholesky factor of a real positive-definite matrix, defined via `TauCeti.cholesky`.

## Main results

- `Papers.arxiv_2602_11954.cholesky_decomposition`: Appendix A Lemma (Choleski decomposition)
  (`main.tex:1381-1384`).
- `Papers.arxiv_2602_11954.choleskyFactor_isUnit`: invertibility of the Cholesky factor.
- `Papers.arxiv_2602_11954.choleskyFactor_diagonal`: explicit closed form for diagonal
  positive-definite covariance matrices.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2602_11954

/-- Package a real positive-definite matrix `S` into `TauCeti.PosDefMatrix n`. -/
noncomputable def posDefMatrixOfPosDef {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) : TauCeti.PosDefMatrix n :=
  ⟨⟨S, Matrix.isHermitian_iff_isSelfAdjoint.mp hS.isHermitian⟩, hS⟩

/-- The unique lower-triangular real matrix with positive diagonal entries whose product with
its transpose equals `S`, defined via `TauCeti.cholesky`. -/
noncomputable def choleskyFactor {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) : Matrix (Fin n) (Fin n) ℝ :=
  (TauCeti.cholesky (posDefMatrixOfPosDef hS)).1

/-- The Cholesky factor is lower triangular. -/
theorem choleskyFactor_isLowerTriangular {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) : (choleskyFactor hS).IsLowerTriangular :=
  (TauCeti.cholesky (posDefMatrixOfPosDef hS)).2.1

/-- Every diagonal entry of the Cholesky factor is strictly positive. -/
theorem choleskyFactor_diag_pos {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) (i : Fin n) : 0 < choleskyFactor hS i i :=
  (TauCeti.cholesky (posDefMatrixOfPosDef hS)).2.2 i

/-- The Cholesky factor satisfies `A * Aᵀ = S`. -/
@[simp]
theorem choleskyFactor_mul_transpose {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) : choleskyFactor hS * (choleskyFactor hS)ᵀ = S :=
  TauCeti.cholesky_mul_transpose (posDefMatrixOfPosDef hS)

/-- Any lower-triangular matrix with positive diagonal satisfying `A * Aᵀ = S` equals
`choleskyFactor hS`. -/
theorem eq_choleskyFactor_of_mul_transpose_eq {n : ℕ} {S A : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) (hTri : A.IsLowerTriangular) (hDiag : ∀ i, 0 < A i i)
    (hMul : A * Aᵀ = S) : A = choleskyFactor hS := by
  have hEq : (⟨A, hTri, hDiag⟩ : TauCeti.PosDiagLowerTriangular n) =
      TauCeti.cholesky (posDefMatrixOfPosDef hS) :=
    TauCeti.eq_cholesky_of_mul_transpose_self_eq (posDefMatrixOfPosDef hS) ⟨A, hTri, hDiag⟩ hMul
  exact congrArg Subtype.val hEq

/-- **Appendix A, Lemma (Choleski decomposition)** (`main.tex:1381-1384`):
If `S` is a real symmetric positive-definite matrix, then there exists a unique real matrix `A`
that is lower triangular with strictly positive diagonal entries such that `A * Aᵀ = S`. -/
theorem cholesky_decomposition {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) :
    ∃! A : Matrix (Fin n) (Fin n) ℝ,
      A.IsLowerTriangular ∧ (∀ i, 0 < A i i) ∧ A * Aᵀ = S := by
  refine ⟨choleskyFactor hS,
    ⟨choleskyFactor_isLowerTriangular hS, choleskyFactor_diag_pos hS,
      choleskyFactor_mul_transpose hS⟩, ?_⟩
  rintro A ⟨hTri, hDiag, hMul⟩
  exact eq_choleskyFactor_of_mul_transpose_eq hS hTri hDiag hMul

/-- The determinant of the Cholesky factor is strictly positive. -/
theorem choleskyFactor_det_pos {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) : 0 < (choleskyFactor hS).det := by
  rw [Matrix.det_of_isLowerTriangular _ (choleskyFactor_isLowerTriangular hS)]
  exact Finset.prod_pos fun i _ ↦ choleskyFactor_diag_pos hS i

/-- The Cholesky factor of a positive-definite matrix is invertible (`IsUnit`). -/
theorem choleskyFactor_isUnit {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) : IsUnit (choleskyFactor hS) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  exact isUnit_iff_ne_zero.mpr (choleskyFactor_det_pos hS).ne'

/-- Left inverse identity for the Cholesky factor. -/
@[simp]
theorem choleskyFactor_inv_mul {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) : (choleskyFactor hS)⁻¹ * choleskyFactor hS = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (choleskyFactor_det_pos hS).ne')

/-- Right inverse identity for the Cholesky factor. -/
@[simp]
theorem choleskyFactor_mul_inv {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) : choleskyFactor hS * (choleskyFactor hS)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (choleskyFactor_det_pos hS).ne')

/-- Any matrix `A` satisfying `A * Aᵀ = S` for positive-definite `S` is invertible. -/
theorem isUnit_of_mul_transpose_eq_posDef {n : ℕ} {S A : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) (hA : A * Aᵀ = S) : IsUnit A := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  have h := congrArg Matrix.det hA
  rw [Matrix.det_mul, Matrix.det_transpose, hdet, zero_mul] at h
  exact hS.det_pos.ne' h.symm

/-- For a diagonal positive-definite matrix `S = diagonal d` with `0 < d i`, its unique
Cholesky factor is `diagonal (fun i ↦ √(d i))`. -/
theorem choleskyFactor_diagonal {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, 0 < d i)
    (hS : (Matrix.diagonal d).PosDef) :
    choleskyFactor hS = Matrix.diagonal (fun i ↦ Real.sqrt (d i)) := by
  symm
  refine eq_choleskyFactor_of_mul_transpose_eq hS (Matrix.blockTriangular_diagonal _) ?_ ?_
  · intro i
    simpa [Matrix.diagonal_apply_eq] using Real.sqrt_pos.mpr (hd i)
  · ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_apply_eq]
      exact Real.mul_self_sqrt (hd i).le
    · simp [Matrix.diagonal_transpose, hij]

/-- The identity matrix is its own Cholesky factor. -/
@[simp]
theorem choleskyFactor_one {n : ℕ} :
    choleskyFactor (Matrix.PosDef.one (n := Fin n) (R := ℝ)) = 1 := by
  symm
  exact eq_choleskyFactor_of_mul_transpose_eq Matrix.PosDef.one
    (Matrix.blockTriangular_diagonal _) (fun i ↦ by simp) (by simp)

end Papers.arxiv_2602_11954
