module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao You Chen, Ali Reza Moghaddamfar,
   Kambiz Moghaddamfar, "Factorizations of Matrices With Recursive Entries and Related Topics",
   arXiv:2602.07175 (v1), https://arxiv.org/abs/2602.07175. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Papers.arxiv_2602_07175.GroupActions

import Papers.arxiv_2602_07175.Factorization
import Papers.arxiv_2602_07175.Toeplitz

/-!
# Determinant Evaluations for Weighted Recurrence Matrices

This module formalizes Section 4 of Xiao You Chen, Ali Reza Moghaddamfar, and Kambiz Moghaddamfar,
*Factorizations of Matrices With Recursive Entries and Related Topics* (`arXiv:2602.07175v1`):
the reduction of $\det P_{\alpha, \beta}^{[x, y, z]}(n)$ to $(y + x z)^{\binom{n}{2}}$ times an
unweighted Toeplitz determinant when $y + x z \neq 0$, the diagonality criteria for the associated
Toeplitz matrix at fixed finite order, infinite order, and across all principal orders together with
an explicit finite-order counterexample over `ℂ`, the unconditional determinant formula for scaled
geometric boundary sequences and its three special cases, the determinant evaluations for
independent geometric and even-order opposite arithmetic boundary sequences, and a joint
non-degenerate complex benchmark witness.

## Main declarations

- **Toeplitz-reduced determinant identity**:
  - `Papers.arxiv_2602_07175.det_weightedRecMatrix_eq_pow_mul_det_toeplitz`: for $y + x z \neq 0$
    and $\alpha_0 = \beta_0$,
    $\det P_{\alpha, \beta}^{[x, y, z]}(n) = (y + x z)^{\binom{n}{2}}
    \det P_{\widetilde{\alpha}, \widetilde{\beta}}^{[0, 1, 0]}(n)$.
  - `Papers.arxiv_2602_07175.det_weightedRecMatrix_eq_pow_mul_det_toeplitz_sharpness`: concrete
    $2 \times 2$ complex witness showing that for $y + x z = 0$, no $2 \times 2$ matrix $T$
    satisfies $\det P_{\lambda_2, \lambda_2}^{[1, -1, 1]}(2) = (y + x z)^{\binom{2}{2}} \det T$.
- **Diagonality of the associated Toeplitz matrix and finite-vs-infinite scope**:
  - `Papers.arxiv_2602_07175.isDiag_weightedRecMatrix_tilde_iff`: sharp finite-order criterion
    characterizing diagonality of $P_{\widetilde{\alpha}, \widetilde{\beta}}^{[0, 1, 0]}(n)$ by
    agreement with $c z^i$ and $c x^j$ on indices strictly below $n$.
  - `Papers.arxiv_2602_07175.isDiag_weightedRecInfinite_tilde_iff`: sharp infinite-matrix
    criterion characterizing diagonality of $P_{\widetilde{\alpha}, \widetilde{\beta}}^{[0, 1, 0]}$
    by full-sequence geometricity $\alpha_i = c z^i$ and $\beta_j = c x^j$ for all $i, j \ge 0$.
  - `Papers.arxiv_2602_07175.forall_isDiag_weightedRecMatrix_tilde_iff`: equivalence between
    diagonality of all principal $n \times n$ Toeplitz submatrices and full-sequence geometricity.
  - `truncOnesThree`, `truncOnesThree_def`, `truncOnesThree_apply`, and
    `weightedRecMatrix_tilde_fin_three_isDiag_not_geom`: standing-assumption-compliant $n = 3$
    witness over `ℂ` whose $3 \times 3$ associated Toeplitz matrix is diagonal while the boundary
    sequence is not geometric on `ℕ`.
- **Scaled geometric boundary determinant and specializations**:
  - `det_weightedRecMatrix_const_mul_geom` and `det_weightedRecMatrix_geom_mul`: unconditional
    evaluation $\det P_{(c z^i), (c x^j)}^{[x, y, z]}(n) = c^n (y + x z)^{\binom{n}{2}}$.
  - `det_weightedRecMatrix_pascal`, `isLowerTriangular_unipotent_seven`, `diag_unipotent_seven`,
    `det_weightedRecMatrix_unipotent_seven`, `det_weightedRecMatrix_one_y_one_ones`, and
    `det_weightedRecMatrix_one_one_one_ne_add_one_pow`: specializations to the classical Pascal
    matrix, the unipotent lower-triangular $7$-matrix, and constant-one boundary sequences with
    weights $[1, y, 1]$.
- **Independent geometric and even-order arithmetic boundary determinants**:
  - `det_weightedRecMatrix_one_y_one_geomSeq` and `det_weightedRecMatrix_one_y_one_geom`:
    evaluation $\det P_{\lambda_a, \lambda_b}^{[1, y, 1]}(n) =
    (1 + y)^{\binom{n - 1}{2}} (y + a + b - a b)^{n - 1}$ for $1 \le n$ and $y \neq -1$.
  - `det_weightedRecMatrix_one_y_one_natCast_even` and
    `det_weightedRecMatrix_one_y_one_arith_even`: even-order evaluation
    $\det P_{(i), (-i)}^{[1, y, 1]}(2n) = (1 + y)^{2 n (n - 1)}$ for $1 \le n$ and $y \neq -1$.
- **Joint non-degenerate complex witness**:
  - `Papers.arxiv_2602_07175.complex_nondegenerate_witness`: explicit $4 \times 4$ complex
    witness simultaneously instantiating non-real parameters, non-geometric boundary sequences,
    group memberships in $\mathsf{F}$, $\mathsf{F}^t$, and $\mathrm{WRM}(4)$, the unifying
    factorization, and a nonzero determinant.

## Source correspondence

- Section 4 (`Factorizations_of_Matrices.tex`, lines 384–393):
  `det_weightedRecMatrix_eq_pow_mul_det_toeplitz`,
  `det_weightedRecMatrix_eq_pow_mul_det_toeplitz_sharpness`.
- Section 4 (`Factorizations_of_Matrices.tex`, lines 395–409):
  `isDiag_weightedRecMatrix_tilde_iff`, `isDiag_weightedRecInfinite_tilde_iff`,
  `forall_isDiag_weightedRecMatrix_tilde_iff`, `truncOnesThree`,
  `weightedRecMatrix_tilde_fin_three_isDiag_not_geom`.
- Section 4 (`Factorizations_of_Matrices.tex`, lines 411–423):
  `det_weightedRecMatrix_geom_mul`, `det_weightedRecMatrix_const_mul_geom`,
  `det_weightedRecMatrix_pascal`, `isLowerTriangular_unipotent_seven`, `diag_unipotent_seven`,
  `det_weightedRecMatrix_unipotent_seven`, `det_weightedRecMatrix_one_y_one_ones`,
  `det_weightedRecMatrix_one_one_one_ne_add_one_pow`.
- Section 4 (`Factorizations_of_Matrices.tex`, lines 426–441):
  `det_weightedRecMatrix_one_y_one_geom`, `det_weightedRecMatrix_one_y_one_geomSeq`.
- Section 4 (`Factorizations_of_Matrices.tex`, lines 443–459):
  `det_weightedRecMatrix_one_y_one_arith_even`, `det_weightedRecMatrix_one_y_one_natCast_even`.
- Sections 2–4 intended-domain synthesis over `ℂ`:
  `complex_nondegenerate_witness`.

## Formalization Notes

- **Finite-order vs infinite-matrix scope in `\label{pro3}` (lines 395–409, `arXiv:2602.07175v1`)**:
  Under the standing condition $y + x z \neq 0$ carried from `\label{C1}` and `\label{eq11}` (needed
  to divide by $(y + x z)^i$ in `\label{eq10}`), diagonality of a fixed $n \times n$ principal
  Toeplitz submatrix $P_{\widetilde{\alpha}, \widetilde{\beta}}^{[0, 1, 0]}(n)$ constrains only the
  entries $\widetilde{\alpha}_i$ and $\widetilde{\beta}_j$ with $1 \le i, j < n$, which is
  equivalent to $\alpha_i = c z^i$ and $\beta_j = c x^j$ for $0 \le i, j < n$
  (`isDiag_weightedRecMatrix_tilde_iff`) rather than for all $i, j \ge 0$
  (`weightedRecMatrix_tilde_fin_three_isDiag_not_geom`). Full-sequence geometricity on `ℕ`
  characterizes diagonality of the infinite Toeplitz matrix
  (`isDiag_weightedRecInfinite_tilde_iff`), or equivalently of all principal submatrices
  (`forall_isDiag_weightedRecMatrix_tilde_iff`). Also, on line 399 of the proof, $i, j > 1$ is
  a minor slip for $i, j \ge 1$.
- **Third bullet after `\label{cor2}` (line 422, `arXiv:2602.07175v1`)**: For $c = x = z = 1$ with
  $y$ arbitrary, the left-hand side has a typographical superscript
  $\det P_{\alpha, \beta}^{[1, 1, 1]}$ in place of
  $\det P_{\alpha, \beta}^{[1, y, 1]} = (y + 1)^{\binom{n}{2}}$
  (`det_weightedRecMatrix_one_y_one_ones`, `det_weightedRecMatrix_one_one_one_ne_add_one_pow`).
-/

public section

namespace Papers.arxiv_2602_07175

open Matrix

/-! ### 1. Toeplitz-reduced determinant identity -/

section ToeplitzReducedDet

variable {K : Type*} [Field K]

/-- When `y + x * z ≠ 0` and `α 0 = β 0`, the determinant of the $n \times n$ weighted recurrence
matrix $P_{\alpha, \beta}^{[x, y, z]}(n)$ equals $(y + x z)^{\binom{n}{2}}$ times the determinant of
the associated unweighted Toeplitz matrix
$P_{\widetilde{\alpha}, \widetilde{\beta}}^{[0, 1, 0]}(n)$. -/
theorem det_weightedRecMatrix_eq_pow_mul_det_toeplitz (n : ℕ) {x y z : K} (hy : y + x * z ≠ 0)
    {α β : ℕ → K} (hαβ : α 0 = β 0) :
    (weightedRecMatrix n x y z α β).det =
      (y + x * z) ^ n.choose 2 *
        (weightedRecMatrix n 0 1 0 (tildeAlpha z α) (tildeBeta x y z β)).det := by
  rw [weightedRecMatrix_simple_toeplitz_factorization n hy hαβ, det_mul, det_mul, det_transpose,
    det_weightedRecMatrix_seven_geom, det_weightedRecMatrix_seven_geom, one_pow, one_mul, mul_comm]

end ToeplitzReducedDet

/-- Sharpness of `y + x * z ≠ 0` in `det_weightedRecMatrix_eq_pow_mul_det_toeplitz`: at
`n = 2`, `x = 1`, `y = -1`, `z = 1`, and `α = β = geomSeq 2` over `ℂ`, we have
$\det P_{\lambda_2, \lambda_2}^{[1, -1, 1]}(2) = -1$, so no $2 \times 2$ matrix `T` satisfies
$\det P_{\lambda_2, \lambda_2}^{[1, -1, 1]}(2) = ((-1) + 1 \cdot 1)^{\binom{2}{2}} \det T$. -/
theorem det_weightedRecMatrix_eq_pow_mul_det_toeplitz_sharpness :
    (weightedRecMatrix 2 (1 : ℂ) (-1) 1 (geomSeq 2) (geomSeq 2)).det = -1 ∧
      ∀ T : Matrix (Fin 2) (Fin 2) ℂ,
        (weightedRecMatrix 2 (1 : ℂ) (-1) 1 (geomSeq 2) (geomSeq 2)).det ≠
          ((-1 : ℂ) + 1 * 1) ^ (2 : ℕ).choose 2 * T.det := by
  have hdet : (weightedRecMatrix 2 (1 : ℂ) (-1) 1 (geomSeq 2) (geomSeq 2)).det = -1 := by
    rw [det_fin_two]
    simp only [weightedRecMatrix_apply, Fin.val_zero, Fin.val_one,
      weightedRecInfinite_zero_col, weightedRecInfinite_zero_row_succ,
      weightedRecInfinite_succ_succ, geomSeq_apply]
    norm_num
  refine ⟨hdet, fun T ↦ ?_⟩
  rw [hdet]
  norm_num

/-! ### 2. Diagonality of the associated Toeplitz matrix and finite-vs-infinite scope -/

section TildeToeplitzDiag

variable {K : Type*} [Field K]

/-- Finite-order diagonality criterion: when `y + x * z ≠ 0` and `α 0 = β 0`, the $n \times n$
associated unweighted Toeplitz matrix $P_{\widetilde{\alpha}, \widetilde{\beta}}^{[0, 1, 0]}(n)$ is
diagonal if and only if `α` and `β` agree on indices strictly below `n` with scaled geometric
sequences `i ↦ c * z ^ i` and `j ↦ c * x ^ j` for a common scalar `c : K`. -/
theorem isDiag_weightedRecMatrix_tilde_iff (n : ℕ) {x y z : K} (hy : y + x * z ≠ 0)
    {α β : ℕ → K} (hαβ : α 0 = β 0) :
    (weightedRecMatrix n 0 1 0 (tildeAlpha z α) (tildeBeta x y z β)).IsDiag ↔
      ∃ c : K, (∀ i < n, α i = c * z ^ i) ∧ (∀ j < n, β j = c * x ^ j) := by
  rw [isDiag_weightedRecMatrix_toeplitz_iff, tildeAlpha_eq_zero_iff_geom_lt,
    tildeBeta_eq_zero_iff_geom_lt n hy]
  constructor
  · rintro ⟨hα, hβ⟩
    exact ⟨α 0, hα, fun j hj ↦ by rw [hαβ]; exact hβ j hj⟩
  · rintro ⟨c, hα, hβ⟩
    refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩
    · have hc : α 0 = c := by simpa using hα 0 (Nat.zero_lt_of_lt hi)
      rw [hc]
      exact hα i hi
    · have hc : β 0 = c := by simpa using hβ 0 (Nat.zero_lt_of_lt hj)
      rw [hc]
      exact hβ j hj

/-- Infinite-matrix diagonality criterion: when `y + x * z ≠ 0` and `α 0 = β 0`, the infinite
associated unweighted Toeplitz matrix $P_{\widetilde{\alpha}, \widetilde{\beta}}^{[0, 1, 0]}$ is
diagonal if and only if `α` and `β` are scaled geometric sequences `i ↦ c * z ^ i` and
`j ↦ c * x ^ j` on all of `ℕ` for a common scalar `c : K`. -/
theorem isDiag_weightedRecInfinite_tilde_iff {x y z : K} (hy : y + x * z ≠ 0)
    {α β : ℕ → K} (hαβ : α 0 = β 0) :
    (weightedRecInfinite 0 1 0 (tildeAlpha z α) (tildeBeta x y z β)).IsDiag ↔
      ∃ c : K, (∀ i : ℕ, α i = c * z ^ i) ∧ (∀ j : ℕ, β j = c * x ^ j) := by
  rw [isDiag_weightedRecInfinite_toeplitz_iff, tildeAlpha_eq_zero_iff_geom,
    tildeBeta_eq_zero_iff_geom hy]
  constructor
  · rintro ⟨hα, hβ⟩
    exact ⟨α 0, hα, fun j ↦ by rw [hαβ]; exact hβ j⟩
  · rintro ⟨c, hα, hβ⟩
    have hcα : α 0 = c := by simpa using hα 0
    have hcβ : β 0 = c := by simpa using hβ 0
    exact ⟨fun i ↦ by rw [hcα]; exact hα i, fun j ↦ by rw [hcβ]; exact hβ j⟩

/-- All-orders principal-submatrix diagonality criterion: when `y + x * z ≠ 0` and `α 0 = β 0`, the
principal $n \times n$ Toeplitz submatrix
$P_{\widetilde{\alpha}, \widetilde{\beta}}^{[0, 1, 0]}(n)$ is diagonal for every `n : ℕ` if and
only if `α` and `β` are scaled geometric sequences `i ↦ c * z ^ i` and `j ↦ c * x ^ j` on all of
`ℕ` for a common scalar `c : K`. -/
theorem forall_isDiag_weightedRecMatrix_tilde_iff {x y z : K} (hy : y + x * z ≠ 0)
    {α β : ℕ → K} (hαβ : α 0 = β 0) :
    (∀ n : ℕ, (weightedRecMatrix n 0 1 0 (tildeAlpha z α) (tildeBeta x y z β)).IsDiag) ↔
      ∃ c : K, (∀ i : ℕ, α i = c * z ^ i) ∧ (∀ j : ℕ, β j = c * x ^ j) := by
  rw [← isDiag_weightedRecInfinite_tilde_iff hy hαβ]
  constructor
  · intro h i j hij
    let m := max i j + 1
    have hi : i < m := Nat.lt_succ_of_le (le_max_left i j)
    have hj : j < m := Nat.lt_succ_of_le (le_max_right i j)
    have hne : (⟨i, hi⟩ : Fin m) ≠ ⟨j, hj⟩ := Fin.ne_of_val_ne hij
    simpa using h m hne
  · intro h n i j hij
    simpa using h (Fin.val_ne_of_ne hij)

end TildeToeplitzDiag

section TruncOnesCounterexample

/-- Sequence over `ℂ` equal to `1` on `{0, 1, 2}` and `0` at all indices `i ≥ 3`. -/
def truncOnesThree : ℕ → ℂ := fun i ↦ if i < 3 then 1 else 0

/-- Definitional expansion of `truncOnesThree`. -/
theorem truncOnesThree_def : truncOnesThree = fun i ↦ if i < 3 then 1 else 0 := by rfl

@[simp, grind =]
theorem truncOnesThree_apply (i : ℕ) : truncOnesThree i = if i < 3 then 1 else 0 := by rfl

/-- At finite order `n = 3` with `x = y = z = 1` over `ℂ`, `truncOnesThree` satisfies
`α 0 = β 0`, `y + x * z ≠ 0`, membership in `wrmSet ℂ 3`, and diagonality of the `3 × 3`
associated Toeplitz matrix $P_{\widetilde{\alpha}, \widetilde{\beta}}^{[0, 1, 0]}(3)$, while not
being a full-sequence geometric progression on `ℕ`. -/
theorem weightedRecMatrix_tilde_fin_three_isDiag_not_geom :
    truncOnesThree 0 = truncOnesThree 0 ∧
      ((1 : ℂ) + 1 * 1 ≠ 0) ∧
      weightedRecMatrix 3 1 1 1 truncOnesThree truncOnesThree ∈ wrmSet ℂ 3 ∧
      (weightedRecMatrix 3 0 1 0 (tildeAlpha 1 truncOnesThree)
        (tildeBeta 1 1 1 truncOnesThree)).IsDiag ∧
      ¬ ∃ c : ℂ, (∀ i : ℕ, truncOnesThree i = c * (1 : ℂ) ^ i) ∧
        (∀ j : ℕ, truncOnesThree j = c * (1 : ℂ) ^ j) := by
  have hy : (1 : ℂ) + 1 * 1 ≠ 0 := by norm_num
  refine ⟨rfl, hy, weightedRecMatrix_mem_wrmSet 1 1 1 rfl, ?_, ?_⟩
  · exact (isDiag_weightedRecMatrix_tilde_iff 3 hy rfl).mpr
      ⟨1, fun i hi ↦ by simp [hi], fun j hj ↦ by simp [hj]⟩
  · rintro ⟨c, hα, -⟩
    have hc1 : (1 : ℂ) = c := by simpa using hα 0
    have hc0 : (0 : ℂ) = c := by simpa using hα 3
    exact one_ne_zero (hc1.trans hc0.symm)

end TruncOnesCounterexample

/-! ### 3. Scaled geometric boundary determinant and specializations -/

section ScaledGeomDet

variable {K : Type*} [Field K]

/-- Unconditional determinant formula $\det P_{(c z^i), (c x^j)}^{[x, y, z]}(n) =
c^n (y + x z)^{\binom{n}{2}}$ for scaled geometric boundary sequences over a field `K`. -/
theorem det_weightedRecMatrix_const_mul_geom (n : ℕ) (x y z c : K) :
    (weightedRecMatrix n x y z (fun i ↦ c * z ^ i) (fun j ↦ c * x ^ j)).det =
      c ^ n * (y + x * z) ^ n.choose 2 := by
  by_cases hy : y + x * z = 0
  · exact det_weightedRecMatrix_geom_of_add_mul_eq_zero n hy c
  · have hαβ : (fun i : ℕ ↦ c * z ^ i) 0 = (fun j : ℕ ↦ c * x ^ j) 0 := by simp
    rw [det_weightedRecMatrix_eq_pow_mul_det_toeplitz n hy hαβ,
      det_weightedRecMatrix_toeplitz_of_zero_tail n c (by simp)
        (fun i hi _ ↦ by rw [tildeAlpha_mul_pow]; simp [Nat.ne_of_gt hi])
        (fun j hj _ ↦ by rw [tildeBeta_mul_pow hy]; simp [Nat.ne_of_gt hj]),
      mul_comm]

/-- Unconditional determinant formula $\det P_{\alpha, \beta}^{[x, y, z]}(n) =
c^n (y + x z)^{\binom{n}{2}}$ whenever `α i = c * z ^ i` and `β j = c * x ^ j` for all indices. -/
theorem det_weightedRecMatrix_geom_mul (n : ℕ) (x y z c : K) {α β : ℕ → K}
    (hα : ∀ i, α i = c * z ^ i) (hβ : ∀ j, β j = c * x ^ j) :
    (weightedRecMatrix n x y z α β).det = c ^ n * (y + x * z) ^ n.choose 2 := by
  rw [weightedRecMatrix_congr (fun i _ ↦ hα i) (fun j _ ↦ hβ j)]
  exact det_weightedRecMatrix_const_mul_geom n x y z c

/-- The $n \times n$ classical Pascal matrix $P_{\lambda_1, \lambda_1}^{[1, 0, 1]}(n)$ has
determinant `1`. -/
theorem det_weightedRecMatrix_pascal (n : ℕ) :
    (weightedRecMatrix n (1 : K) 0 1 (geomSeq 1) (geomSeq 1)).det = 1 := by
  simpa using det_weightedRecMatrix_geom_mul n (1 : K) 0 1 1
    (α := geomSeq 1) (β := geomSeq 1) (by simp) (by simp)

/-- The $n \times n$ unipotent lower-triangular matrix $P_{\lambda_1, \lambda_0}^{[0, 1, 1]}(n)$
is lower triangular. -/
theorem isLowerTriangular_unipotent_seven (n : ℕ) :
    (weightedRecMatrix n (0 : K) 1 1 (geomSeq 1) (geomSeq 0)).IsLowerTriangular := by
  simpa only [geomSeq_zero] using weightedRecMatrix_seven_geom_isLowerTriangular n (1 : K) 1

/-- Every diagonal entry of $P_{\lambda_1, \lambda_0}^{[0, 1, 1]}(n)$ equals `1`. -/
theorem diag_unipotent_seven (n : ℕ) (i : Fin n) :
    weightedRecMatrix n (0 : K) 1 1 (geomSeq 1) (geomSeq 0) i i = 1 := by
  simpa only [geomSeq_zero, one_pow] using weightedRecMatrix_seven_geom_diag n (1 : K) 1 i

/-- The $n \times n$ unipotent lower-triangular matrix $P_{\lambda_1, \lambda_0}^{[0, 1, 1]}(n)$ has
determinant `1`. -/
theorem det_weightedRecMatrix_unipotent_seven (n : ℕ) :
    (weightedRecMatrix n (0 : K) 1 1 (geomSeq 1) (geomSeq 0)).det = 1 := by
  simpa using det_weightedRecMatrix_geom_mul n (0 : K) 1 1 1
    (α := geomSeq 1) (β := geomSeq 0) (by simp) (by simp)

/-- For constant-one boundary sequences, the $n \times n$ weighted recurrence matrix
$P_{\lambda_1, \lambda_1}^{[1, y, 1]}(n)$ has determinant $(y + 1)^{\binom{n}{2}}$. -/
theorem det_weightedRecMatrix_one_y_one_ones (n : ℕ) (y : K) :
    (weightedRecMatrix n 1 y 1 (geomSeq 1) (geomSeq 1)).det = (y + 1) ^ n.choose 2 := by
  simpa using det_weightedRecMatrix_geom_mul n (1 : K) y 1 1
    (α := geomSeq 1) (β := geomSeq 1) (by simp) (by simp)

end ScaledGeomDet

/-- At `n = 2` and `y = 2` over `ℂ` with `c = x = z = 1` (`α = β = geomSeq 1`), the literal
superscript $[1, 1, 1]$ gives $\det P_{\lambda_1, \lambda_1}^{[1, 1, 1]}(2) = 2$, whereas
$(y + 1)^{\binom{2}{2}} = 3 = \det P_{\lambda_1, \lambda_1}^{[1, 2, 1]}(2)$. -/
theorem det_weightedRecMatrix_one_one_one_ne_add_one_pow :
    (weightedRecMatrix 2 (1 : ℂ) 1 1 (geomSeq 1) (geomSeq 1)).det = 2 ∧
      (weightedRecMatrix 2 (1 : ℂ) 2 1 (geomSeq 1) (geomSeq 1)).det =
        ((2 : ℂ) + 1) ^ (2 : ℕ).choose 2 ∧
      (weightedRecMatrix 2 (1 : ℂ) 1 1 (geomSeq 1) (geomSeq 1)).det ≠
        ((2 : ℂ) + 1) ^ (2 : ℕ).choose 2 := by
  have h1 : (weightedRecMatrix 2 (1 : ℂ) 1 1 (geomSeq 1) (geomSeq 1)).det = 2 := by
    rw [det_weightedRecMatrix_one_y_one_ones]
    norm_num
  have h2 :
      (weightedRecMatrix 2 (1 : ℂ) 2 1 (geomSeq 1) (geomSeq 1)).det =
        ((2 : ℂ) + 1) ^ (2 : ℕ).choose 2 :=
    det_weightedRecMatrix_one_y_one_ones 2 (2 : ℂ)
  refine ⟨h1, h2, ?_⟩
  rw [h1]
  norm_num

/-! ### 4. Independent geometric boundary determinant -/

section IndepGeomDet

variable {K : Type*} [Field K]

/-- For `1 ≤ n` and `y ≠ -1`, the $n \times n$ weighted recurrence matrix
$P_{\lambda_a, \lambda_b}^{[1, y, 1]}(n)$ with independent geometric boundary sequences `geomSeq a`
and `geomSeq b` has determinant $(1 + y)^{\binom{n - 1}{2}} (y + a + b - a b)^{n - 1}$. -/
theorem det_weightedRecMatrix_one_y_one_geomSeq {n : ℕ} (hn : 1 ≤ n) {a b y : K} (hy : y ≠ -1) :
    (weightedRecMatrix n 1 y 1 (geomSeq a) (geomSeq b)).det =
      (1 + y) ^ (n - 1).choose 2 * (y + a + b - a * b) ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h1y : 1 + y ≠ 0 := fun h ↦ hy (eq_neg_of_add_eq_zero_right h)
  have hy1 : y + (1 : K) * 1 = 1 + y := by ring
  have hy0 : y + (1 : K) * 1 ≠ 0 := by rwa [hy1]
  have hα : tildeAlpha 1 (geomSeq a) = geomSeq (a - 1) := by
    ext i
    rw [geomSeq_def, geomSeq_apply, tildeAlpha_one_pow]
  have hβ : tildeBeta 1 y 1 (geomSeq b) = geomSeq ((b - 1) / (1 + y)) := by
    ext i
    rw [geomSeq_def, geomSeq_apply, tildeBeta_one_pow hy]
  have hchoose : (m + 1).choose 2 = m.choose 2 + m := by
    rw [Nat.choose_succ_succ m 1, Nat.choose_one_right, add_comm]
  have hfrac : 1 - (a - 1) * ((b - 1) / (1 + y)) = (y + a + b - a * b) / (1 + y) := by
    rw [eq_div_iff h1y]
    calc
      (1 - (a - 1) * ((b - 1) / (1 + y))) * (1 + y)
        = (1 + y) - (a - 1) * ((b - 1) / (1 + y) * (1 + y)) := by ring
      _ = (1 + y) - (a - 1) * (b - 1) := by rw [div_mul_cancel₀ _ h1y]
      _ = y + a + b - a * b := by ring
  rw [det_weightedRecMatrix_eq_pow_mul_det_toeplitz (m + 1) hy0 (by simp), hy1, hα, hβ,
    det_weightedRecMatrix_succ_toeplitz_geom, hfrac, div_pow, hchoose, pow_add,
    Nat.add_sub_cancel, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero m h1y)]

/-- For `1 ≤ n` and `y ≠ -1`, the $n \times n$ weighted recurrence matrix
$P_{\alpha, \beta}^{[1, y, 1]}(n)$ with geometric boundary sequences `α i = a ^ i` and
`β i = b ^ i` has determinant $(1 + y)^{\binom{n - 1}{2}} (y + a + b - a b)^{n - 1}$. -/
theorem det_weightedRecMatrix_one_y_one_geom {n : ℕ} (hn : 1 ≤ n) {a b y : K} (hy : y ≠ -1)
    {α β : ℕ → K} (hα : ∀ i, α i = a ^ i) (hβ : ∀ i, β i = b ^ i) :
    (weightedRecMatrix n 1 y 1 α β).det =
      (1 + y) ^ (n - 1).choose 2 * (y + a + b - a * b) ^ (n - 1) := by
  rw [weightedRecMatrix_congr (α' := geomSeq a) (β' := geomSeq b)
    (fun i _ ↦ by rw [geomSeq_apply]; exact hα i)
    (fun j _ ↦ by rw [geomSeq_apply]; exact hβ j)]
  exact det_weightedRecMatrix_one_y_one_geomSeq hn hy

end IndepGeomDet

/-! ### 5. Opposite arithmetic boundary determinant at even order -/

section ArithEvenDet

variable {K : Type*} [Field K]

/-- For `1 ≤ n` and `y ≠ -1`, the even-order $2n \times 2n$ weighted recurrence matrix
$P_{(i), (-i)}^{[1, y, 1]}(2n)$ with opposite arithmetic boundary sequences has determinant
$(1 + y)^{2 n (n - 1)}$. -/
theorem det_weightedRecMatrix_one_y_one_natCast_even {n : ℕ} (hn : 1 ≤ n) {y : K} (hy : y ≠ -1) :
    (weightedRecMatrix (2 * n) 1 y 1 (fun i ↦ (i : K)) (fun i ↦ -(i : K))).det =
      (1 + y) ^ (2 * n * (n - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h1y : 1 + y ≠ 0 := fun h ↦ hy (eq_neg_of_add_eq_zero_right h)
  have hy1 : y + (1 : K) * 1 = 1 + y := by ring
  have hy0 : y + (1 : K) * 1 ≠ 0 := by rwa [hy1]
  have hchoose : (2 * (m + 1)).choose 2 = 2 * (m + 1) * m + (m + 1) := by
    have hmul : 2 * (m + 1) * (2 * (m + 1) - 1) = (2 * (m + 1) * m + (m + 1)) * 2 := by
      have hsub : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      rw [hsub]
      ring
    rw [Nat.choose_two_right, hmul, Nat.mul_div_cancel _ (by decide : 0 < 2)]
  rw [det_weightedRecMatrix_eq_pow_mul_det_toeplitz (2 * (m + 1)) hy0 (by simp), hy1,
    det_weightedRecMatrix_toeplitz_kronecker_even (m + 1) hy tildeAlpha_one_natCast
      (tildeBeta_one_neg_natCast hy),
    hchoose, Nat.add_sub_cancel, pow_add, mul_assoc, mul_one_div_cancel (pow_ne_zero (m + 1) h1y),
    mul_one]

/-- For `1 ≤ n` and `y ≠ -1`, the even-order $2n \times 2n$ weighted recurrence matrix
$P_{\alpha, \beta}^{[1, y, 1]}(2n)$ with boundary sequences `α i = (i : K)` and `β i = -(i : K)`
has determinant $(1 + y)^{2 n (n - 1)}$. -/
theorem det_weightedRecMatrix_one_y_one_arith_even {n : ℕ} (hn : 1 ≤ n) {y : K} (hy : y ≠ -1)
    {α β : ℕ → K} (hα : ∀ i, α i = (i : K)) (hβ : ∀ i, β i = -(i : K)) :
    (weightedRecMatrix (2 * n) 1 y 1 α β).det = (1 + y) ^ (2 * n * (n - 1)) := by
  rw [weightedRecMatrix_congr (fun i _ ↦ hα i) (fun j _ ↦ hβ j)]
  exact det_weightedRecMatrix_one_y_one_natCast_even hn hy

end ArithEvenDet

/-! ### 6. Joint non-degenerate complex benchmark witness -/

section ComplexWitness

private lemma complex_witness_matrix_eq :
    weightedRecMatrix 4 (3 + Complex.I) (1 + 2 * Complex.I) (2 - 3 * Complex.I)
        (fun i : ℕ ↦ ((i : ℂ) + 2) ^ 2) (fun j : ℕ ↦ 4 + Complex.I * (j : ℂ)) =
      Matrix.of
        ![![4, 4 + Complex.I, 4 + 2 * Complex.I, 4 + 3 * Complex.I],
          ![9, 42 + 7 * Complex.I, 135 + 64 * Complex.I, 358 + 331 * Complex.I],
          ![16, 162 - 78 * Complex.I, 1054 - 258 * Complex.I, 5136 + 202 * Complex.I],
          ![25, 181 - 585 * Complex.I, 2780 - 5006 * Complex.I, 25794 - 25392 * Complex.I]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    · simp only [weightedRecMatrix_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue,
        Fin.reduceFinMk, weightedRecInfinite_zero_col, weightedRecInfinite_zero_row_succ,
        weightedRecInfinite_succ_succ, of_apply, cons_val_zero, cons_val_one, cons_val_two,
        cons_val_three, head_cons, tail_cons, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
      rw [Complex.ext_iff]
      norm_num

/-- Explicit $4 \times 4$ (`n = 2 * 2`) non-degenerate complex witness with non-real parameters
`r = 1 + I`, `s = 2 - I`, `v = 2 + I`, `w = -I`, `x = 3 + I`, `y = 1 + 2 * I`, `z = 2 - 3 * I` and
non-geometric sequences `α i = ((i : ℂ) + 2) ^ 2`, `β j = 4 + I * j`, simultaneously verifying all
nonvanishing and compatibility hypotheses, memberships in `sevenGroupSet ℂ 4`,
`sevenTransposeGroupSet ℂ 4`, and `wrmSet ℂ 4`, the unifying factorization, and a
nonvanishing determinant. -/
theorem complex_nondegenerate_witness :
    let r : ℂ := 1 + Complex.I
    let s : ℂ := 2 - Complex.I
    let v : ℂ := 2 + Complex.I
    let w : ℂ := -Complex.I
    let x : ℂ := 3 + Complex.I
    let y : ℂ := 1 + 2 * Complex.I
    let z : ℂ := 2 - 3 * Complex.I
    let α : ℕ → ℂ := fun i ↦ ((i : ℂ) + 2) ^ 2
    let β : ℕ → ℂ := fun j ↦ 4 + Complex.I * (j : ℂ)
    r * v ≠ 0 ∧
      x * z ≠ 0 ∧
      y + x * z ≠ 0 ∧
      y ≠ -1 ∧
      α 0 = β 0 ∧
      weightedRecMatrix 4 0 r s (geomSeq s) unitSeq ∈ sevenGroupSet ℂ 4 ∧
      (weightedRecMatrix 4 0 v w (geomSeq w) unitSeq)ᵀ ∈ sevenTransposeGroupSet ℂ 4 ∧
      weightedRecMatrix 4 x y z α β ∈ wrmSet ℂ 4 ∧
      weightedRecMatrix 4 x y z α β =
        weightedRecMatrix 4 0 r s (geomSeq s) unitSeq *
          weightedRecMatrix 4 ((x - w) / v) ((y + x * s + z * w - s * w) / (r * v)) ((z - s) / r)
            (transformedSeq r s α) (transformedSeq v w β) *
          (weightedRecMatrix 4 0 v w (geomSeq w) unitSeq)ᵀ ∧
      (weightedRecMatrix 4 x y z α β).det = 118617000 - 170469750 * Complex.I ∧
      (weightedRecMatrix 4 x y z α β).det ≠ 0 := by
  dsimp only
  have hr : (1 + Complex.I : ℂ) ≠ 0 := by
    intro h
    have hre := congr_arg Complex.re h
    norm_num at hre
  have hv : (2 + Complex.I : ℂ) ≠ 0 := by
    intro h
    have hre := congr_arg Complex.re h
    norm_num at hre
  have hrv : (1 + Complex.I : ℂ) * (2 + Complex.I) ≠ 0 := mul_ne_zero hr hv
  have hxz : (3 + Complex.I : ℂ) * (2 - 3 * Complex.I) ≠ 0 := by
    intro h
    have hre := congr_arg Complex.re h
    norm_num at hre
  have hyxz : (1 + 2 * Complex.I : ℂ) + (3 + Complex.I) * (2 - 3 * Complex.I) ≠ 0 := by
    intro h
    have hre := congr_arg Complex.re h
    norm_num at hre
  have hy : (1 + 2 * Complex.I : ℂ) ≠ -1 := by
    intro h
    have hre := congr_arg Complex.re h
    norm_num at hre
  have hαβ : ((0 : ℕ) + (2 : ℂ)) ^ 2 = 4 + Complex.I * (0 : ℕ) := by norm_num
  have hdet :
      (weightedRecMatrix 4 (3 + Complex.I) (1 + 2 * Complex.I) (2 - 3 * Complex.I)
        (fun i : ℕ ↦ ((i : ℂ) + 2) ^ 2) (fun j : ℕ ↦ 4 + Complex.I * (j : ℂ))).det =
        118617000 - 170469750 * Complex.I := by
    have hs2 : Fin.succ (2 : Fin 3) = (3 : Fin 4) := rfl
    have h10 : Fin.succAbove (1 : Fin 4) 0 = 0 := rfl
    have h11 : Fin.succAbove (1 : Fin 4) 1 = 2 := rfl
    have h12 : Fin.succAbove (1 : Fin 4) 2 = 3 := rfl
    have h20 : Fin.succAbove (2 : Fin 4) 0 = 0 := rfl
    have h21 : Fin.succAbove (2 : Fin 4) 1 = 1 := rfl
    have h22 : Fin.succAbove (2 : Fin 4) 2 = 3 := rfl
    have h30 : Fin.succAbove (3 : Fin 4) 0 = 0 := rfl
    have h31 : Fin.succAbove (3 : Fin 4) 1 = 1 := rfl
    have h32 : Fin.succAbove (3 : Fin 4) 2 = 2 := rfl
    rw [complex_witness_matrix_eq, det_succ_row_zero, Fin.sum_univ_four]
    simp only [det_fin_three, submatrix_apply, Fin.isValue, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, hs2, Fin.succAbove_zero, h10, h11, h12, h20, h21, h22, h30, h31, h32,
      Fin.val_zero, Fin.val_one, Fin.val_two, of_apply, cons_val_zero, cons_val_one, cons_val_two,
      cons_val_three, head_cons, tail_cons]
    rw [Complex.ext_iff]
    norm_num
  have hdet_ne : (118617000 - 170469750 * Complex.I : ℂ) ≠ 0 := by
    intro h
    have hre := congr_arg Complex.re h
    norm_num at hre
  exact ⟨hrv, hxz, hyxz, hy, hαβ,
    weightedRecMatrix_seven_geom_mem_sevenGroupSet hr (2 - Complex.I),
    weightedRecMatrix_seven_geom_transpose_mem_sevenTransposeGroupSet hv (-Complex.I),
    weightedRecMatrix_mem_wrmSet _ _ _ hαβ,
    weightedRecMatrix_unifying_factorization 4 hrv hαβ,
    hdet, hdet.symm ▸ hdet_ne⟩

end ComplexWitness

end Papers.arxiv_2602_07175

end
