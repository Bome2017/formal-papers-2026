module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leandro G. Gomes, "Simultaneous
   diagonalization via congruence: Nondegenerate families of symmetric matrices",
   arXiv:2610.37355 (v1), https://arxiv.org/abs/2610.37355v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_37355.MatrixForm

import Mathlib.Data.Fin.VecNotation

/-!
# Concrete Non-Vacuity and Sharpness Witnesses

This module instantiates the main definitions and theorems of Leandro G. Gomes, *Simultaneous
diagonalization via congruence: Nondegenerate families of symmetric matrices*
(`arXiv:2610.37355v1`), on concrete non-degenerate `2 × 2` real symmetric matrices
(`Matrix (Fin 2) (Fin 2) ℝ`):

1. **Indefinite simultaneously diagonalizable family** (`witness_indefFamily`):
   `A₁ = diag(1, -1)` and `A₂ = [[5, 4], [4, 5]]` are non-commuting symmetric matrices whose
   invertible linear combination `A₀ = A₁` is indefinite (neither positive nor negative definite),
   yet `A₁` and `A₂` are simultaneously diagonalizable via congruence (`Q = [[2, 1], [-1, -2]]`).
2. **Sharpness of `(SD2)` even for positive definite `A₀`**
   (`witness_not_simulCongruentDiag_definite`):
   for `A₀ = I₂`, `A₁ = diag(1, -1)`, `A₂ = [[0, 1], [1, 0]]`, `(SD1)` holds automatically because
   `A₀` is positive definite, while `b₁₂ = A₁ A₂ ≠ A₂ A₁ = b₂₁`, so `(SD2)` fails and the family
   is not simultaneously diagonalizable via congruence.
3. **Sharpness of `(SD1)` when `A₀` is indefinite**
   (`witness_not_simulCongruentDiag_indef_SD1_fails`):
   for `A₁ = diag(1, -1)` and `A₂ = [[0, 1], [1, 0]]` with `A₀ = A₁`, condition `(SD2)` holds for
   every pair `(i, j)`, yet `G₂ = A₁⁻¹ A₂` satisfies `G₂² = -I₂` and is not diagonalizable over `ℝ`,
   so `(SD1)` fails and the family is not simultaneously diagonalizable via congruence.

## Main declarations

* `Papers.arxiv_2610_37355.witness_indefFamily`: concrete `2 × 2` indefinite pair of symmetric
  matrices.
* `Papers.arxiv_2610_37355.witness_indefFamily_isSimulCongruentDiag`: proof that
  `witness_indefFamily` is simultaneously congruent to diagonal matrices.
* `Papers.arxiv_2610_37355.witness_not_simulCongruentDiag_definite`: counterexample showing
  `(SD2)` cannot be dropped when `A₀` is positive definite.
* `Papers.arxiv_2610_37355.witness_not_simulCongruentDiag_indef_SD1_fails`: counterexample
  showing `(SD1)` cannot be dropped when `A₀` is indefinite.

## Source correspondence

* `Diagonalization.tex` (`arXiv:2610.37355v1`):
  non-vacuity and sharpness witnesses for Theorem 1 (`\ref{Th:SimultaneousDiagonalizationMatrix}`),
  Corollary 1 (`\ref{Cor:SimultaneousDiagonalizationMatrixDefinite}`), Proposition 2
  (`\ref{Prop:SimetriaB}`), and Theorem 2 (`\ref{Thm:SimultaneousDiagonalization}`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_37355

open LinearMap (BilinForm)
open Matrix

/-- Explicit `2 × 2` real matrix constructor `[[a, b], [c, d]]`. -/
def mat2 (a b c d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => a
    | 0, 1 => b
    | 1, 0 => c
    | _, _ => d

private lemma mat2_mul (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ) :
    mat2 a₁ b₁ c₁ d₁ * mat2 a₂ b₂ c₂ d₂ =
      mat2 (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
        (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat2, Matrix.mul_apply, Fin.sum_univ_two]

private lemma mat2_transpose (a b c d : ℝ) :
    (mat2 a b c d)ᵀ = mat2 a c b d := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private lemma mat2_isSymm_of_eq {a b c d : ℝ} (hbc : b = c) :
    (mat2 a b c d).IsSymm := by
  rw [Matrix.IsSymm, mat2_transpose, hbc]

private lemma mat2_isUnit (a b c d : ℝ) (hdet : a * d - b * c ≠ 0) :
    IsUnit (mat2 a b c d) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  simpa [mat2, Matrix.det_fin_two] using hdet

private lemma mat2_one : (1 : Matrix (Fin 2) (Fin 2) ℝ) = mat2 1 0 0 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat2]

private lemma mat2_inv (a b c d : ℝ) (hdet : a * d - b * c ≠ 0) :
    (mat2 a b c d)⁻¹ =
      mat2 (d / (a * d - b * c)) (-b / (a * d - b * c))
        (-c / (a * d - b * c)) (a / (a * d - b * c)) := by
  apply Matrix.inv_eq_right_inv
  rw [mat2_mul, mat2_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [mat2, Matrix.of_apply]
  · calc
      a * (d / (a * d - b * c)) + b * (-c / (a * d - b * c))
          = (a * d - b * c) / (a * d - b * c) := by ring
      _ = 1 := div_self hdet
  · ring
  · ring
  · calc
      c * (-b / (a * d - b * c)) + d * (a / (a * d - b * c))
          = (a * d - b * c) / (a * d - b * c) := by ring
      _ = 1 := div_self hdet

private lemma mat2_isDiag_of_zero {a b c d : ℝ} (hb : b = 0) (hc : c = 0) :
    (mat2 a b c d).IsDiag := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [mat2]

/-! ### Witness 1: Non-commuting indefinite simultaneously diagonalizable pair -/

/-- First `2 × 2` indefinite symmetric matrix `diag(1, -1)`. -/
def witness_indefA₁ : Matrix (Fin 2) (Fin 2) ℝ := mat2 1 0 0 (-1)

/-- Second `2 × 2` symmetric matrix `[[5, 4], [4, 5]]`. -/
def witness_indefA₂ : Matrix (Fin 2) (Fin 2) ℝ := mat2 5 4 4 5

/-- Family `![witness_indefA₁, witness_indefA₂]`. -/
def witness_indefFamily : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
  ![witness_indefA₁, witness_indefA₂]

/-- Both matrices in `witness_indefFamily` are symmetric. -/
theorem witness_indefFamily_isSymm : ∀ i : Fin 2, (witness_indefFamily i).IsSymm := by
  intro i
  fin_cases i
  · exact mat2_isSymm_of_eq rfl
  · exact mat2_isSymm_of_eq rfl

/-- `witness_indefA₁` and `witness_indefA₂` do not commute under matrix multiplication. -/
theorem witness_indefFamily_noncomm :
    witness_indefA₁ * witness_indefA₂ ≠ witness_indefA₂ * witness_indefA₁ := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp only [witness_indefA₁, witness_indefA₂, mat2_mul] at h01
  simp only [mat2, Matrix.of_apply] at h01
  norm_num at h01

/-- `witness_indefA₁` is indefinite: neither `witness_indefA₁` nor `-witness_indefA₁` is positive
definite. -/
theorem witness_indefA₁_not_definite :
    ¬ witness_indefA₁.PosDef ∧ ¬ (-witness_indefA₁).PosDef := by
  refine ⟨fun hpos ↦ ?_, fun hneg ↦ ?_⟩
  · have hv : (Finsupp.single (1 : Fin 2) (1 : ℝ)) ≠ 0 := by simp
    have h := hpos.2 hv
    simp only [witness_indefA₁, mat2, Finsupp.sum_single_index, mul_one, mul_zero,
      star_trivial] at h
    norm_num at h
  · have hv : (Finsupp.single (0 : Fin 2) (1 : ℝ)) ≠ 0 := by simp
    have h := hneg.2 hv
    simp only [witness_indefA₁, mat2, Finsupp.sum_single_index, Matrix.neg_apply, mul_one,
      mul_zero, star_trivial] at h
    norm_num at h

/-- `witness_indefFamily` is simultaneously diagonalizable via congruence by the invertible
matrix `Q = [[2, 1], [-1, -2]]`. -/
theorem witness_indefFamily_isSimulCongruentDiag :
    IsSimulCongruentDiag witness_indefFamily := by
  refine ⟨mat2 2 1 (-1) (-2), mat2_isUnit 2 1 (-1) (-2) (by norm_num), fun i ↦ ?_⟩
  fin_cases i
  · change ((mat2 2 1 (-1) (-2))ᵀ * witness_indefA₁ * mat2 2 1 (-1) (-2)).IsDiag
    simp only [witness_indefA₁, mat2_transpose, mat2_mul]
    exact mat2_isDiag_of_zero (by norm_num) (by norm_num)
  · change ((mat2 2 1 (-1) (-2))ᵀ * witness_indefA₂ * mat2 2 1 (-1) (-2)).IsDiag
    simp only [witness_indefA₂, mat2_transpose, mat2_mul]
    exact mat2_isDiag_of_zero (by norm_num) (by norm_num)

/-- The induced bilinear forms of `witness_indefFamily` are simultaneously diagonalizable,
providing a joint non-degenerate indefinite witness for simultaneous diagonalizability of symmetric
bilinear forms. -/
theorem witness_indefFamily_isSimulDiagonalizableForm :
    IsSimulDiagonalizableForm (fun i ↦ Matrix.toBilin' (witness_indefFamily i)) :=
  (isSimulCongruentDiag_iff_form witness_indefFamily).mp witness_indefFamily_isSimulCongruentDiag

/-! ### Witness 2 & 3: Sharpness of `(SD2)` and `(SD1)` -/

/-- Anti-commuting `2 × 2` symmetric reflection matrix `[[0, 1], [1, 0]]`. -/
def witness_antiCommA₂ : Matrix (Fin 2) (Fin 2) ℝ := mat2 0 1 1 0

/-- Relative to `A₀ = I₂`, the associated bilinear matrix `b₁₂ = A₁ I₂⁻¹ A₂` is skew-symmetric and
not symmetric, showing that `b_{t₀}(s, t)` need not be symmetric in general. -/
theorem witness_not_isSymm_assocBilin_identity :
    ¬ (matrixAssocBilin
        (1 : Matrix (Fin 2) (Fin 2) ℝ) witness_indefA₁ witness_antiCommA₂).IsSymm := by
  intro hsym
  have h01 := congrFun (congrFun hsym.eq 0) 1
  simp only [matrixAssocBilin_def, inv_one, Matrix.mul_one, witness_indefA₁, witness_antiCommA₂,
    mat2_mul, Matrix.transpose_apply] at h01
  simp only [mat2, Matrix.of_apply] at h01
  norm_num at h01

/-- Even when `A₀ = I₂` is positive definite so `(SD1)` holds automatically, failure of `(SD2)`
prevents simultaneous diagonalization via congruence. -/
theorem witness_not_simulCongruentDiag_definite :
    ¬ IsSimulCongruentDiag ![1, witness_indefA₁, witness_antiCommA₂] := by
  have hsym : ∀ i : Fin 3, (![1, witness_indefA₁, witness_antiCommA₂] i).IsSymm := by
    intro i
    fin_cases i
    · exact Matrix.isSymm_one
    · exact mat2_isSymm_of_eq rfl
    · exact mat2_isSymm_of_eq rfl
  let c : Fin 3 → ℝ := ![1, 0, 0]
  have hsum : (∑ i : Fin 3, c i • ![1, witness_indefA₁, witness_antiCommA₂] i) = 1 := by
    simp [c, Fin.sum_univ_three]
  have hpos1 : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
    refine ⟨Matrix.isSymm_one, fun x hx ↦ ?_⟩
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra hall
      push Not at hall
      refine hx (Finsupp.ext fun i ↦ ?_)
      fin_cases i
      · exact hall.1
      · exact hall.2
    have hquad :
        (x.sum fun i xi ↦ x.sum fun j xj ↦
          (xi * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j) * xj) = x 0 * x 0 + x 1 * x 1 := by
      simp [Finsupp.sum_fintype, Fin.sum_univ_two]
    simp only [star_trivial]
    rw [hquad]
    rcases hne with h0 | h1
    · nlinarith [mul_self_pos.mpr h0, sq_nonneg (x 1)]
    · nlinarith [sq_nonneg (x 0), mul_self_pos.mpr h1]
  have hdef : (∑ i : Fin 3, c i • ![1, witness_indefA₁, witness_antiCommA₂] i).PosDef ∨
      (-(∑ i : Fin 3, c i • ![1, witness_indefA₁, witness_antiCommA₂] i)).PosDef := by
    left
    rw [hsum]
    exact hpos1
  rw [simulCongruentDiag_fin_iff_of_isDefinite _ hsym c hdef]
  intro hSD2
  have h12 := hSD2 1 2
  rw [hsum] at h12
  change matrixAssocBilin (1 : Matrix (Fin 2) (Fin 2) ℝ) witness_indefA₁ witness_antiCommA₂ =
    matrixAssocBilin (1 : Matrix (Fin 2) (Fin 2) ℝ) witness_antiCommA₂ witness_indefA₁ at h12
  have hsym1 : witness_indefA₁.IsSymm := mat2_isSymm_of_eq rfl
  have hsym2 : witness_antiCommA₂.IsSymm := mat2_isSymm_of_eq rfl
  rw [← isSymm_matrixAssocBilin_iff_comm Matrix.isSymm_one hsym1 hsym2] at h12
  exact witness_not_isSymm_assocBilin_identity h12

/-- Relative to the indefinite invertible combination `A₀ = witness_indefA₁`, condition `(SD2)`
holds for every pair in `![witness_indefA₁, witness_antiCommA₂]`. -/
theorem witness_antiComm_SD2_holds :
    ∀ i j : Fin 2,
      matrixAssocBilin witness_indefA₁
        (![witness_indefA₁, witness_antiCommA₂] i)
        (![witness_indefA₁, witness_antiCommA₂] j) =
      matrixAssocBilin witness_indefA₁
        (![witness_indefA₁, witness_antiCommA₂] j)
        (![witness_indefA₁, witness_antiCommA₂] i) := by
  have hinv : witness_indefA₁⁻¹ = witness_indefA₁ := by
    rw [witness_indefA₁, mat2_inv 1 0 0 (-1) (by norm_num)]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mat2]
  intro i j
  simp only [matrixAssocBilin_def, hinv]
  fin_cases i <;> fin_cases j <;>
    simp [witness_indefA₁, witness_antiCommA₂, mat2_mul]

/-- Yet `G₂ = witness_indefA₁⁻¹ * witness_antiCommA₂` satisfies `G₂² = -I₂` and is not
diagonalizable over `ℝ` (`(SD1)` fails). -/
theorem witness_antiComm_SD1_fails :
    ¬ IsDiagonalizableMatrix (matrixAssocOp witness_indefA₁ witness_antiCommA₂) := by
  have hinv : witness_indefA₁⁻¹ = witness_indefA₁ := by
    rw [witness_indefA₁, mat2_inv 1 0 0 (-1) (by norm_num)]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mat2]
  have hG : matrixAssocOp witness_indefA₁ witness_antiCommA₂ = mat2 0 1 (-1) 0 := by
    rw [matrixAssocOp_def, hinv, witness_indefA₁, witness_antiCommA₂, mat2_mul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mat2]
  rw [hG]
  rintro ⟨P, d, hP, hdiag⟩
  have hG2 : mat2 0 1 (-1) 0 * mat2 0 1 (-1) 0 = (-1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [mat2_mul, mat2_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mat2]
  have hsq : Matrix.diagonal d * Matrix.diagonal d =
      (-1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    calc
      Matrix.diagonal d * Matrix.diagonal d
          = (P⁻¹ * mat2 0 1 (-1) 0 * P) * (P⁻¹ * mat2 0 1 (-1) 0 * P) := by rw [hdiag]
      _ = P⁻¹ * (mat2 0 1 (-1) 0 * (P * P⁻¹) * mat2 0 1 (-1) 0) * P := by
          simp only [Matrix.mul_assoc]
      _ = P⁻¹ * (mat2 0 1 (-1) 0 * mat2 0 1 (-1) 0) * P := by
          rw [Matrix.mul_nonsing_inv P ((Matrix.isUnit_iff_isUnit_det P).mp hP), Matrix.mul_one]
      _ = P⁻¹ * ((-1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * P := by rw [hG2]
      _ = (-1 : ℝ) • (P⁻¹ * P) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      _ = (-1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
          rw [Matrix.nonsing_inv_mul P ((Matrix.isUnit_iff_isUnit_det P).mp hP)]
  have h00 := congrFun (congrFun hsq 0) 0
  simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, Matrix.smul_apply,
    Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
  nlinarith [sq_nonneg (d 0)]

/-- Consequently, `![witness_indefA₁, witness_antiCommA₂]` is not simultaneously diagonalizable via
congruence, showing that symmetry of `bᵢⱼ` alone without diagonalizability of `Gᵢ` is insufficient
when `A₀` is indefinite. -/
theorem witness_not_simulCongruentDiag_indef_SD1_fails :
    ¬ IsSimulCongruentDiag ![witness_indefA₁, witness_antiCommA₂] := by
  have hsym : ∀ i : Fin 2, (![witness_indefA₁, witness_antiCommA₂] i).IsSymm := by
    intro i
    fin_cases i
    · exact mat2_isSymm_of_eq rfl
    · exact mat2_isSymm_of_eq rfl
  let c : Fin 2 → ℝ := ![1, 0]
  have hsum : (∑ i : Fin 2, c i • ![witness_indefA₁, witness_antiCommA₂] i) =
      witness_indefA₁ := by
    simp [c, Fin.sum_univ_two]
  have hunit : IsUnit (∑ i : Fin 2, c i • ![witness_indefA₁, witness_antiCommA₂] i) := by
    rw [hsum]
    exact mat2_isUnit 1 0 0 (-1) (by norm_num)
  rw [simulCongruentDiag_fin_iff _ hsym c hunit]
  rintro ⟨hSD1, _⟩
  have h1 := hSD1 1
  rw [hsum] at h1
  exact witness_antiComm_SD1_fails h1

end Papers.arxiv_2610_37355
