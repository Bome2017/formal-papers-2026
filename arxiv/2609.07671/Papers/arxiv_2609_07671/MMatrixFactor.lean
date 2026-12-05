module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Grimmer, Sunghyeon Jo, Chanwoo
   Park, "On Minimax Optimality and Uniqueness of Fixed-Step First-Order Methods for Smooth
   Convex Optimization", arXiv:2609.07671, https://arxiv.org/abs/2609.07671. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_07671.Defs

import Mathlib.Tactic.Positivity
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Singular $M$-Matrix Triangular Factorizations

Triangular inverse nonnegativity and upper-triangular times unit-lower-triangular factorizations
for square real matrices with nonpositive off-diagonal entries and nonnegative row and column sums
(the singular boundary of $M$-matrices) from `arXiv:2609.07671`:

1. **Triangular inverse nonnegativity**: finite Neumann-series inverse nonnegativity for unit
   lower triangular matrices with nonpositive strict-lower entries and for upper triangular
   matrices with positive diagonal and nonpositive strict-upper entries.
2. **Singular $M$-matrix triangular factorization**: existence of `A = T * C` with `T` upper
   triangular (nonnegative diagonal, nonpositive strict-upper entries, nonnegative column sums)
   and `C` unit lower triangular (nonpositive strict-lower entries, nonnegative inverse),
   uniqueness and strict diagonal positivity when `A` is nonsingular, and normalized
   factorizations under `A * 1 = e_0` or `1ᵀ * A = e_0ᵀ`.

## Main declarations

* `Papers.arxiv_2609_07671.inv_nonneg_of_isUnitLowerTriangular_nonpos`,
  `Papers.arxiv_2609_07671.isUnit_det_of_isUpperTriangular_pos_diag`,
  `Papers.arxiv_2609_07671.isUpperTriangular_inv_of_pos_diag`,
  `Papers.arxiv_2609_07671.inv_apply_diag_of_isUpperTriangular_pos_diag`,
  `Papers.arxiv_2609_07671.inv_nonneg_of_isUpperTriangular_pos_diag_nonpos`: entrywise
  nonnegativity and structural properties of inverses of triangular matrices.
* `Papers.arxiv_2609_07671.exists_upper_unitLower_factorization`,
  `Papers.arxiv_2609_07671.upper_unitLower_factorization_unique_of_isUnit`,
  `Papers.arxiv_2609_07671.exists_upper_unitLower_factorization_of_isUnit`,
  `Papers.arxiv_2609_07671.exists_upper_unitLower_factorization_of_rowSum_eq_e0`,
  `Papers.arxiv_2609_07671.exists_upper_unitLower_factorization_of_colSum_eq_e0`:
  upper-triangular times unit-lower-triangular factorizations, nonsingular uniqueness and
  positivity, and row/column sum normalizations under standard Lean axioms.

## Source correspondence

Formalizes triangular factorization results from `arXiv:2609.07671`
(`arXiv:2609.07671`):
* `contents/preliminaries.tex` and
  `appendix/matrix_factorizations.tex`:
  `inv_nonneg_of_isUnitLowerTriangular_nonpos`, `inv_nonneg_of_isUpperTriangular_pos_diag_nonpos`,
  `exists_upper_unitLower_factorization`, `upper_unitLower_factorization_unique_of_isUnit`,
  `exists_upper_unitLower_factorization_of_isUnit`,
  `exists_upper_unitLower_factorization_of_rowSum_eq_e0`,
  `exists_upper_unitLower_factorization_of_colSum_eq_e0`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_07671

open Matrix

/-! ### 1. Triangular inverse nonnegativity -/

section TriangularInverse

private theorem matrix_pow_nonneg {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : ∀ i j, 0 ≤ M i j) (k : ℕ) : ∀ i j, 0 ≤ (M ^ k) i j := by
  induction k with
  | zero =>
    intro i j
    by_cases h : i = j
    · subst h; simp
    · simp [one_apply_ne h]
  | succ k ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (ih i l) (hM l j)

private theorem one_sub_mul_geom_sum {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    (1 - M) * (∑ r ∈ Finset.range k, M ^ r) = 1 - M ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, ← pow_succ']
    abel

/-- The inverse of a unit-lower-triangular matrix with nonpositive entries strictly below the
diagonal is entrywise nonnegative. -/
theorem inv_nonneg_of_isUnitLowerTriangular_nonpos {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.IsUnitLowerTriangular)
    (hneg : ∀ i j, j < i → C i j ≤ 0) :
    ∀ i j, 0 ≤ C⁻¹ i j := by
  let N : Matrix (Fin n) (Fin n) ℝ := 1 - C
  have hN_apply : ∀ i j, N i j = (1 : Matrix (Fin n) (Fin n) ℝ) i j - C i j := fun _ _ ↦ rfl
  have hN_nonneg : ∀ i j, 0 ≤ N i j := by
    intro i j
    rw [hN_apply]
    rcases lt_trichotomy i j with hij | rfl | hji
    · rw [one_apply_ne hij.ne, hC.apply_of_lt hij, sub_zero]
    · rw [one_apply_eq, hC.apply_diag i, sub_self]
    · rw [one_apply_ne hji.ne', zero_sub, neg_nonneg]
      exact hneg i j hji
  have hNt_upper : Nᵀ.IsUpperTriangular := by
    intro i j hji
    have hji' : j < i := hji
    rw [transpose_apply, hN_apply, one_apply_ne hji'.ne, hC.apply_of_lt hji', sub_zero]
  have hNt_diag : ∀ i, Nᵀ i i = 0 := by
    intro i
    rw [transpose_apply, hN_apply, one_apply_eq, hC.apply_diag i, sub_self]
  have hNt_pow : Nᵀ ^ n = 0 := by
    simpa only [Fintype.card_fin] using
      pow_card_eq_zero_of_isUpperTriangular_of_diag_eq_zero hNt_upper hNt_diag
  have hN_pow : N ^ n = 0 := by
    have hT : (N ^ n)ᵀ = 0 := by rw [transpose_pow, hNt_pow]
    simpa only [transpose_transpose, transpose_zero] using congrArg transpose hT
  let S : Matrix (Fin n) (Fin n) ℝ := ∑ r ∈ Finset.range n, N ^ r
  have hCS : C * S = 1 := by
    have hCeq : C = 1 - N := by simp [N]
    rw [hCeq, one_sub_mul_geom_sum N n, hN_pow, sub_zero]
  have hS_eq : S = C⁻¹ := by
    calc
      S = 1 * S := (Matrix.one_mul S).symm
      _ = (C⁻¹ * C) * S := by rw [hC.inv_mul]
      _ = C⁻¹ * (C * S) := Matrix.mul_assoc C⁻¹ C S
      _ = C⁻¹ := by rw [hCS, Matrix.mul_one]
  intro i j
  rw [← hS_eq]
  simp only [S, Matrix.sum_apply]
  exact Finset.sum_nonneg fun r _ ↦ matrix_pow_nonneg hN_nonneg r i j

/-- An upper-triangular matrix with positive diagonal entries has unit determinant. -/
theorem isUnit_det_of_isUpperTriangular_pos_diag {n : ℕ}
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : T.IsUpperTriangular)
    (hpos : ∀ i, 0 < T i i) : IsUnit T.det := by
  rw [det_of_isUpperTriangular hT, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hpos i).ne'

/-- The inverse of an upper-triangular matrix with positive diagonal is upper triangular. -/
theorem isUpperTriangular_inv_of_pos_diag {n : ℕ}
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : T.IsUpperTriangular)
    (hpos : ∀ i, 0 < T i i) : T⁻¹.IsUpperTriangular := by
  let _ : Invertible T :=
    T.invertibleOfIsUnitDet (isUnit_det_of_isUpperTriangular_pos_diag hT hpos)
  exact blockTriangular_inv_of_blockTriangular hT

/-- On the diagonal, the inverse of an upper-triangular matrix with positive diagonal inverts
entrywise. -/
theorem inv_apply_diag_of_isUpperTriangular_pos_diag {n : ℕ}
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : T.IsUpperTriangular)
    (hpos : ∀ i, 0 < T i i) (i : Fin n) : T⁻¹ i i = (T i i)⁻¹ := by
  let _ : Invertible T :=
    T.invertibleOfIsUnitDet (isUnit_det_of_isUpperTriangular_pos_diag hT hpos)
  exact eq_inv_of_mul_eq_one_left (inv_apply_diag_mul_of_isUpperTriangular hT i)

/-- The inverse of an upper-triangular matrix with positive diagonal and nonpositive entries
strictly above the diagonal is entrywise nonnegative. -/
theorem inv_nonneg_of_isUpperTriangular_pos_diag_nonpos {n : ℕ}
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : T.IsUpperTriangular)
    (hpos : ∀ i, 0 < T i i) (hneg : ∀ i j, i < j → T i j ≤ 0) :
    ∀ i j, 0 ≤ T⁻¹ i j := by
  let d : Fin n → ℝ := fun i ↦ T i i
  let D : Matrix (Fin n) (Fin n) ℝ := diagonal d
  let Dinv : Matrix (Fin n) (Fin n) ℝ := diagonal (fun i ↦ (d i)⁻¹)
  let U : Matrix (Fin n) (Fin n) ℝ := Dinv * T
  have hDDinv : D * Dinv = 1 := by
    rw [diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst h; simp [d, (hpos i).ne']
    · simp [h]
  have hTU : T = D * U := by
    calc
      T = 1 * T := (Matrix.one_mul T).symm
      _ = (D * Dinv) * T := by rw [hDDinv]
      _ = D * U := Matrix.mul_assoc D Dinv T
  have hUt_unit : Uᵀ.IsUnitLowerTriangular := by
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · have hji : i < j := hij
      simp only [U, Dinv, transpose_apply, diagonal_mul]
      rw [hT hji, mul_zero]
    · simp only [U, Dinv, d, transpose_apply, diagonal_mul]
      exact inv_mul_cancel₀ (hpos i).ne'
  have hUt_nonpos : ∀ i j, j < i → Uᵀ i j ≤ 0 := by
    intro i j hji
    simp only [U, Dinv, d, transpose_apply, diagonal_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (hpos j).le) (hneg j i hji)
  have hUtinv_nonneg : ∀ i j, 0 ≤ (Uᵀ)⁻¹ i j :=
    inv_nonneg_of_isUnitLowerTriangular_nonpos hUt_unit hUt_nonpos
  have hTdet : IsUnit T.det := isUnit_det_of_isUpperTriangular_pos_diag hT hpos
  have hU_mul : U * ((Uᵀ)⁻¹)ᵀ = 1 := by
    simpa only [transpose_mul, transpose_transpose, transpose_one] using
      congrArg transpose hUt_unit.inv_mul
  have hT_mul : T * (((Uᵀ)⁻¹)ᵀ * Dinv) = 1 := by
    calc
      T * (((Uᵀ)⁻¹)ᵀ * Dinv) = (D * U) * (((Uᵀ)⁻¹)ᵀ * Dinv) := by rw [← hTU]
      _ = D * (U * ((Uᵀ)⁻¹)ᵀ) * Dinv := by simp only [Matrix.mul_assoc]
      _ = D * Dinv := by rw [hU_mul, Matrix.mul_one]
      _ = 1 := hDDinv
  have hTinv_eq : T⁻¹ = ((Uᵀ)⁻¹)ᵀ * Dinv := by
    calc
      T⁻¹ = T⁻¹ * 1 := (Matrix.mul_one T⁻¹).symm
      _ = T⁻¹ * (T * (((Uᵀ)⁻¹)ᵀ * Dinv)) := by rw [hT_mul]
      _ = (T⁻¹ * T) * (((Uᵀ)⁻¹)ᵀ * Dinv) := (Matrix.mul_assoc _ _ _).symm
      _ = ((Uᵀ)⁻¹)ᵀ * Dinv := by rw [nonsing_inv_mul T hTdet, Matrix.one_mul]
  intro i j
  rw [hTinv_eq]
  simp only [Dinv, d, mul_diagonal, transpose_apply]
  exact mul_nonneg (hUtinv_nonneg j i) (inv_nonneg.mpr (hpos j).le)

end TriangularInverse

/-! ### 2. Triangular factorization of singular $M$-matrices -/

section MFactorization

/-- Block-bordered upper-triangular matrix `[[T₀, u], [0, a]]`. -/
private def borderUpper {n : ℕ} (T₀ : Matrix (Fin n) (Fin n) ℝ)
    (u : Fin n → ℝ) (a : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  fun i j ↦
    Fin.lastCases
      (Fin.lastCases a (fun _ ↦ 0) j)
      (fun i' ↦ Fin.lastCases (u i') (fun j' ↦ T₀ i' j') j)
      i

/-- Block-bordered unit-lower-triangular matrix `[[C₀, 0], [wᵀ, 1]]`. -/
private def borderUnitLower {n : ℕ} (C₀ : Matrix (Fin n) (Fin n) ℝ)
    (w : Fin n → ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  fun i j ↦
    Fin.lastCases
      (Fin.lastCases 1 (fun j' ↦ w j') j)
      (fun i' ↦ Fin.lastCases 0 (fun j' ↦ C₀ i' j') j)
      i

@[simp]
private theorem borderUpper_castSucc_castSucc {n : ℕ} (T₀ : Matrix (Fin n) (Fin n) ℝ)
    (u : Fin n → ℝ) (a : ℝ) (i j : Fin n) :
    borderUpper T₀ u a i.castSucc j.castSucc = T₀ i j := by simp [borderUpper]

@[simp]
private theorem borderUpper_castSucc_last {n : ℕ} (T₀ : Matrix (Fin n) (Fin n) ℝ)
    (u : Fin n → ℝ) (a : ℝ) (i : Fin n) :
    borderUpper T₀ u a i.castSucc (Fin.last n) = u i := by simp [borderUpper]

@[simp]
private theorem borderUpper_last_castSucc {n : ℕ} (T₀ : Matrix (Fin n) (Fin n) ℝ)
    (u : Fin n → ℝ) (a : ℝ) (j : Fin n) :
    borderUpper T₀ u a (Fin.last n) j.castSucc = 0 := by simp [borderUpper]

@[simp]
private theorem borderUpper_last_last {n : ℕ} (T₀ : Matrix (Fin n) (Fin n) ℝ)
    (u : Fin n → ℝ) (a : ℝ) :
    borderUpper T₀ u a (Fin.last n) (Fin.last n) = a := by simp [borderUpper]

@[simp]
private theorem borderUnitLower_castSucc_castSucc {n : ℕ} (C₀ : Matrix (Fin n) (Fin n) ℝ)
    (w : Fin n → ℝ) (i j : Fin n) :
    borderUnitLower C₀ w i.castSucc j.castSucc = C₀ i j := by simp [borderUnitLower]

@[simp]
private theorem borderUnitLower_castSucc_last {n : ℕ} (C₀ : Matrix (Fin n) (Fin n) ℝ)
    (w : Fin n → ℝ) (i : Fin n) :
    borderUnitLower C₀ w i.castSucc (Fin.last n) = 0 := by simp [borderUnitLower]

@[simp]
private theorem borderUnitLower_last_castSucc {n : ℕ} (C₀ : Matrix (Fin n) (Fin n) ℝ)
    (w : Fin n → ℝ) (j : Fin n) :
    borderUnitLower C₀ w (Fin.last n) j.castSucc = w j := by simp [borderUnitLower]

@[simp]
private theorem borderUnitLower_last_last {n : ℕ} (C₀ : Matrix (Fin n) (Fin n) ℝ)
    (w : Fin n → ℝ) :
    borderUnitLower C₀ w (Fin.last n) (Fin.last n) = 1 := by simp [borderUnitLower]

private theorem borderUpper_isUpperTriangular {n : ℕ} {T₀ : Matrix (Fin n) (Fin n) ℝ}
    (hT₀ : T₀.IsUpperTriangular) (u : Fin n → ℝ) (a : ℝ) :
    (borderUpper T₀ u a).IsUpperTriangular := by
  intro i j
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i
  · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · intro hji; exact absurd hji (lt_irrefl _)
    · intro _; exact borderUpper_last_castSucc T₀ u a j'
  · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · intro hji; exact absurd hji (not_lt.mpr (Fin.le_last _))
    · intro hji
      rw [borderUpper_castSucc_castSucc]
      exact hT₀ (Fin.castSucc_lt_castSucc_iff.mp hji)

private theorem borderUpper_diag_nonneg {n : ℕ} {T₀ : Matrix (Fin n) (Fin n) ℝ}
    (hdiag : ∀ i, 0 ≤ T₀ i i) (u : Fin n → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    ∀ i, 0 ≤ borderUpper T₀ u a i i := by
  intro i
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i
  · simpa only [borderUpper_last_last] using ha
  · simpa only [borderUpper_castSucc_castSucc] using hdiag i'

private theorem borderUpper_strict_nonpos {n : ℕ} {T₀ : Matrix (Fin n) (Fin n) ℝ}
    (hneg : ∀ i j, i < j → T₀ i j ≤ 0) {u : Fin n → ℝ} (hu : ∀ i, u i ≤ 0) (a : ℝ) :
    ∀ i j, i < j → borderUpper T₀ u a i j ≤ 0 := by
  intro i j
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i
  · intro hij; exact absurd hij (not_lt.mpr (Fin.le_last _))
  · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · intro _; simpa only [borderUpper_castSucc_last] using hu i'
    · intro hij
      rw [borderUpper_castSucc_castSucc]
      exact hneg i' j' (Fin.castSucc_lt_castSucc_iff.mp hij)

private theorem borderUnitLower_isUnitLowerTriangular {n : ℕ} {C₀ : Matrix (Fin n) (Fin n) ℝ}
    (hC₀ : C₀.IsUnitLowerTriangular) (w : Fin n → ℝ) :
    (borderUnitLower C₀ w).IsUnitLowerTriangular := by
  refine ⟨?_, ?_⟩
  · intro i j
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i
    · intro hij; exact absurd hij (not_lt.mpr (Fin.le_last _))
    · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · intro _; exact borderUnitLower_castSucc_last C₀ w i'
      · intro hij
        rw [borderUnitLower_castSucc_castSucc]
        exact hC₀.1 (Fin.castSucc_lt_castSucc_iff.mp hij)
  · intro i
    refine Fin.lastCases (borderUnitLower_last_last C₀ w) (fun i' ↦ ?_) i
    rw [borderUnitLower_castSucc_castSucc]
    exact hC₀.2 i'

private theorem borderUnitLower_strict_nonpos {n : ℕ} {C₀ : Matrix (Fin n) (Fin n) ℝ}
    (hneg : ∀ i j, j < i → C₀ i j ≤ 0) {w : Fin n → ℝ} (hw : ∀ j, w j ≤ 0) :
    ∀ i j, j < i → borderUnitLower C₀ w i j ≤ 0 := by
  intro i j
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i
  · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · intro hji; exact absurd hji (lt_irrefl _)
    · intro _; simpa only [borderUnitLower_last_castSucc] using hw j'
  · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · intro hji; exact absurd hji (not_lt.mpr (Fin.le_last _))
    · intro hji
      rw [borderUnitLower_castSucc_castSucc]
      exact hneg i' j' (Fin.castSucc_lt_castSucc_iff.mp hji)

private theorem colSum_nonneg_of_mul_unitLower {n : ℕ} {A T C : Matrix (Fin n) (Fin n) ℝ}
    (hSum : IsRowColSumNonneg A) (hEq : A = T * C) (hC : C.IsUnitLowerTriangular)
    (hCinv : ∀ i j, 0 ≤ C⁻¹ i j) :
    ∀ j, 0 ≤ ∑ i, T i j := by
  have hCol := (isRowColSumNonneg_iff.mp hSum).2
  have hT : T = A * C⁻¹ := by
    calc
      T = T * 1 := (Matrix.mul_one T).symm
      _ = T * (C * C⁻¹) := by rw [hC.mul_inv]
      _ = A * C⁻¹ := by rw [← Matrix.mul_assoc, ← hEq]
  intro j
  rw [hT]
  simp only [Matrix.mul_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  rw [← Finset.sum_mul]
  exact mul_nonneg (hCol k) (hCinv k j)

/-- Schur complement of the bottom-right positive pivot `a = A (last n) (last n)` preserves
nonpositive off-diagonal entries and nonnegative row and column sums. -/
private theorem schur_hasNonposOffDiag_and_isRowColSumNonneg {n : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hOff : HasNonposOffDiag A) (hSum : IsRowColSumNonneg A)
    (ha : 0 < A (Fin.last n) (Fin.last n)) :
    let a := A (Fin.last n) (Fin.last n)
    let B : Matrix (Fin n) (Fin n) ℝ :=
      fun i j ↦
        A i.castSucc j.castSucc - a⁻¹ * A i.castSucc (Fin.last n) * A (Fin.last n) j.castSucc
    HasNonposOffDiag B ∧ IsRowColSumNonneg B := by
  have hOffA := hasNonposOffDiag_iff.mp hOff
  obtain ⟨hRowA, hColA⟩ := isRowColSumNonneg_iff.mp hSum
  set a := A (Fin.last n) (Fin.last n)
  set B : Matrix (Fin n) (Fin n) ℝ :=
    fun i j ↦
      A i.castSucc j.castSucc - a⁻¹ * A i.castSucc (Fin.last n) * A (Fin.last n) j.castSucc
  have hu : ∀ i : Fin n, A i.castSucc (Fin.last n) ≤ 0 :=
    fun i ↦ hOffA i.castSucc (Fin.last n) (Fin.castSucc_lt_last i).ne
  have hv : ∀ j : Fin n, A (Fin.last n) j.castSucc ≤ 0 :=
    fun j ↦ hOffA (Fin.last n) j.castSucc (Fin.castSucc_lt_last j).ne'
  have hBOff : HasNonposOffDiag B := by
    rw [hasNonposOffDiag_iff]
    intro i j hij
    have h0 : A i.castSucc j.castSucc ≤ 0 :=
      hOffA i.castSucc j.castSucc (fun h ↦ hij (Fin.castSucc_injective n h))
    have h1 : 0 ≤ a⁻¹ * A i.castSucc (Fin.last n) * A (Fin.last n) j.castSucc := by
      rw [mul_assoc]
      exact mul_nonneg (inv_nonneg.mpr ha.le) (mul_nonneg_of_nonpos_of_nonpos (hu i) (hv j))
    change A i.castSucc j.castSucc -
      a⁻¹ * A i.castSucc (Fin.last n) * A (Fin.last n) j.castSucc ≤ 0
    linarith
  have hBrow : ∀ i : Fin n, 0 ≤ ∑ j : Fin n, B i j := by
    intro i
    have hρi : 0 ≤ (∑ j : Fin n, A i.castSucc j.castSucc) + A i.castSucc (Fin.last n) := by
      simpa only [Fin.sum_univ_castSucc] using hRowA i.castSucc
    have hρn : 0 ≤ (∑ j : Fin n, A (Fin.last n) j.castSucc) + a := by
      simpa only [Fin.sum_univ_castSucc] using hRowA (Fin.last n)
    have hsumB : ∑ j : Fin n, B i j =
        (∑ j : Fin n, A i.castSucc j.castSucc) -
          a⁻¹ * A i.castSucc (Fin.last n) * (∑ j : Fin n, A (Fin.last n) j.castSucc) := by
      simp only [B, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hid :
        (∑ j : Fin n, A i.castSucc j.castSucc) -
          a⁻¹ * A i.castSucc (Fin.last n) * (∑ j : Fin n, A (Fin.last n) j.castSucc) =
        ((∑ j : Fin n, A i.castSucc j.castSucc) + A i.castSucc (Fin.last n)) -
          a⁻¹ * A i.castSucc (Fin.last n) * ((∑ j : Fin n, A (Fin.last n) j.castSucc) + a) := by
      field_simp [ha.ne']; ring
    rw [hsumB, hid]
    have hterm : a⁻¹ * A i.castSucc (Fin.last n) *
        ((∑ j : Fin n, A (Fin.last n) j.castSucc) + a) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ha.le) (hu i)) hρn
    linarith
  have hBcol : ∀ j : Fin n, 0 ≤ ∑ i : Fin n, B i j := by
    intro j
    have hκj : 0 ≤ (∑ i : Fin n, A i.castSucc j.castSucc) + A (Fin.last n) j.castSucc := by
      simpa only [Fin.sum_univ_castSucc] using hColA j.castSucc
    have hκn : 0 ≤ (∑ i : Fin n, A i.castSucc (Fin.last n)) + a := by
      simpa only [Fin.sum_univ_castSucc] using hColA (Fin.last n)
    have hsumB : ∑ i : Fin n, B i j =
        (∑ i : Fin n, A i.castSucc j.castSucc) -
          a⁻¹ * (∑ i : Fin n, A i.castSucc (Fin.last n)) * A (Fin.last n) j.castSucc := by
      simp only [B, Finset.sum_sub_distrib]
      congr 1; rw [Finset.mul_sum, Finset.sum_mul]
    have hid :
        (∑ i : Fin n, A i.castSucc j.castSucc) -
          a⁻¹ * (∑ i : Fin n, A i.castSucc (Fin.last n)) * A (Fin.last n) j.castSucc =
        ((∑ i : Fin n, A i.castSucc j.castSucc) + A (Fin.last n) j.castSucc) -
          a⁻¹ * ((∑ i : Fin n, A i.castSucc (Fin.last n)) + a) * A (Fin.last n) j.castSucc := by
      field_simp [ha.ne']; ring
    rw [hsumB, hid]
    have hterm : a⁻¹ * ((∑ i : Fin n, A i.castSucc (Fin.last n)) + a) *
        A (Fin.last n) j.castSucc ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (inv_nonneg.mpr ha.le) hκn) (hv j)
    linarith
  exact ⟨hBOff, isRowColSumNonneg_iff.mpr ⟨hBrow, hBcol⟩⟩

private theorem last_row_col_zero_of_diag_zero {n : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hOff : HasNonposOffDiag A) (hSum : IsRowColSumNonneg A)
    (ha : A (Fin.last n) (Fin.last n) = 0) :
    (∀ i : Fin n, A i.castSucc (Fin.last n) = 0) ∧
    (∀ j : Fin n, A (Fin.last n) j.castSucc = 0) := by
  have hOffA := hasNonposOffDiag_iff.mp hOff
  obtain ⟨hRowA, hColA⟩ := isRowColSumNonneg_iff.mp hSum
  have hu : ∀ i : Fin n, A i.castSucc (Fin.last n) ≤ 0 :=
    fun i ↦ hOffA i.castSucc (Fin.last n) (Fin.castSucc_lt_last i).ne
  have hv : ∀ j : Fin n, A (Fin.last n) j.castSucc ≤ 0 :=
    fun j ↦ hOffA (Fin.last n) j.castSucc (Fin.castSucc_lt_last j).ne'
  have hcol : ∑ i : Fin n, A i.castSucc (Fin.last n) = 0 := by
    have h1 : 0 ≤ (∑ i : Fin n, A i.castSucc (Fin.last n)) + A (Fin.last n) (Fin.last n) := by
      simpa only [Fin.sum_univ_castSucc] using hColA (Fin.last n)
    rw [ha, add_zero] at h1
    exact le_antisymm (Finset.sum_nonpos fun i _ ↦ hu i) h1
  have hrow : ∑ j : Fin n, A (Fin.last n) j.castSucc = 0 := by
    have h1 : 0 ≤ (∑ j : Fin n, A (Fin.last n) j.castSucc) + A (Fin.last n) (Fin.last n) := by
      simpa only [Fin.sum_univ_castSucc] using hRowA (Fin.last n)
    rw [ha, add_zero] at h1
    exact le_antisymm (Finset.sum_nonpos fun j _ ↦ hv j) h1
  exact ⟨fun i ↦
      (Finset.sum_eq_zero_iff_of_nonpos (fun k _ ↦ hu k)).mp hcol i (Finset.mem_univ i),
    fun j ↦
      (Finset.sum_eq_zero_iff_of_nonpos (fun k _ ↦ hv k)).mp hrow j (Finset.mem_univ j)⟩

private theorem borderUpper_mul_borderUnitLower {n : ℕ}
    (T₀ C₀ : Matrix (Fin n) (Fin n) ℝ) (u w : Fin n → ℝ) (a : ℝ) :
    ∀ i j : Fin (n + 1),
      (borderUpper T₀ u a * borderUnitLower C₀ w) i j =
        Fin.lastCases
          (Fin.lastCases a (fun j' ↦ a * w j') j)
          (fun i' ↦ Fin.lastCases (u i') (fun j' ↦ (T₀ * C₀) i' j' + u i' * w j') j)
          i := by
  intro i j
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;>
    refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;>
    simp [Matrix.mul_apply]

private theorem border_mul_eq_of_diag_zero {n : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {T₀ C₀ : Matrix (Fin n) (Fin n) ℝ}
    (ha0 : A (Fin.last n) (Fin.last n) = 0)
    (hu0 : ∀ i : Fin n, A i.castSucc (Fin.last n) = 0)
    (hv0 : ∀ j : Fin n, A (Fin.last n) j.castSucc = 0)
    (hEq₀ : A.submatrix Fin.castSucc Fin.castSucc = T₀ * C₀) (w : Fin n → ℝ) :
    A = borderUpper T₀ 0 0 * borderUnitLower C₀ w := by
  ext i j; rw [borderUpper_mul_borderUnitLower]
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i
  · refine Fin.lastCases (by simp [ha0]) (fun j' ↦ by simp [hv0 j']) j
  · refine Fin.lastCases (by simp [hu0 i']) (fun j' ↦ ?_) j
    simpa using congrFun (congrFun hEq₀ i') j'

private theorem border_mul_eq_of_diag_pos {n : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {T₀ C₀ : Matrix (Fin n) (Fin n) ℝ}
    (ha_pos : 0 < A (Fin.last n) (Fin.last n))
    (hEq₀ : (fun i j : Fin n ↦ A i.castSucc j.castSucc -
      (A (Fin.last n) (Fin.last n))⁻¹ * A i.castSucc (Fin.last n) *
        A (Fin.last n) j.castSucc) = T₀ * C₀) :
    A = borderUpper T₀ (fun i ↦ A i.castSucc (Fin.last n)) (A (Fin.last n) (Fin.last n)) *
      borderUnitLower C₀
        (fun j ↦ (A (Fin.last n) (Fin.last n))⁻¹ * A (Fin.last n) j.castSucc) := by
  ext i j; rw [borderUpper_mul_borderUnitLower]
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i
  · refine Fin.lastCases (by simp) (fun j' ↦ ?_) j
    simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
    rw [← mul_assoc, mul_inv_cancel₀ ha_pos.ne', one_mul]
  · refine Fin.lastCases (by simp) (fun j' ↦ ?_) j
    simp only [Fin.lastCases_castSucc, ← congrFun (congrFun hEq₀ i') j']
    ring

/-- Every matrix with nonpositive off-diagonal entries and nonnegative row and column sums admits
a factorization `A = T * C` with `T` upper triangular (nonnegative diagonal, nonpositive strictly
above the diagonal, nonnegative column sums) and `C` unit lower triangular (nonpositive strictly
below the diagonal, entrywise nonnegative inverse). -/
theorem exists_upper_unitLower_factorization {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hOff : HasNonposOffDiag A) (hSum : IsRowColSumNonneg A) :
    ∃ T C : Matrix (Fin n) (Fin n) ℝ,
      A = T * C ∧
      T.IsUpperTriangular ∧ (∀ i, 0 ≤ T i i) ∧ (∀ i j, i < j → T i j ≤ 0) ∧
      C.IsUnitLowerTriangular ∧ (∀ i j, j < i → C i j ≤ 0) ∧
      (∀ i j, 0 ≤ C⁻¹ i j) ∧ (∀ j, 0 ≤ ∑ i, T i j) := by
  induction n with
  | zero =>
    exact ⟨0, 1, Matrix.ext fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
      fun i ↦ Fin.elim0 i, isUnitLowerTriangular_one, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
      fun j ↦ Fin.elim0 j⟩
  | succ n ih =>
    have hOffA := hasNonposOffDiag_iff.mp hOff
    set a := A (Fin.last n) (Fin.last n)
    have ha_nonneg : 0 ≤ a := diag_nonneg_of_hasNonposOffDiag hOff hSum (Fin.last n)
    by_cases ha0 : a = 0
    · obtain ⟨hu0, hv0⟩ := last_row_col_zero_of_diag_zero hOff hSum ha0
      obtain ⟨T₀, C₀, hEq₀, hT₀u, hT₀d, hT₀n, hC₀u, hC₀n, _, _⟩ :=
        ih (hasNonposOffDiag_submatrix_principal hOff (Fin.castSucc_injective n))
          (isRowColSumNonneg_submatrix_principal hOff hSum (Fin.castSucc_injective n))
      let T := borderUpper T₀ 0 0
      let C := borderUnitLower C₀ 0
      have hEq : A = T * C := border_mul_eq_of_diag_zero ha0 hu0 hv0 hEq₀ 0
      have hCu : C.IsUnitLowerTriangular := borderUnitLower_isUnitLowerTriangular hC₀u 0
      have hCn : ∀ i j, j < i → C i j ≤ 0 := borderUnitLower_strict_nonpos hC₀n (fun _ ↦ le_rfl)
      have hCinv : ∀ i j, 0 ≤ C⁻¹ i j := inv_nonneg_of_isUnitLowerTriangular_nonpos hCu hCn
      exact ⟨T, C, hEq, borderUpper_isUpperTriangular hT₀u 0 0, borderUpper_diag_nonneg hT₀d 0
        le_rfl, borderUpper_strict_nonpos hT₀n (fun _ ↦ le_rfl) 0, hCu, hCn, hCinv,
        colSum_nonneg_of_mul_unitLower hSum hEq hCu hCinv⟩
    · have ha_pos : 0 < a := lt_of_le_of_ne ha_nonneg (Ne.symm ha0)
      let u : Fin n → ℝ := fun i ↦ A i.castSucc (Fin.last n)
      let v : Fin n → ℝ := fun j ↦ A (Fin.last n) j.castSucc
      obtain ⟨hBOff, hBSum⟩ := schur_hasNonposOffDiag_and_isRowColSumNonneg hOff hSum ha_pos
      obtain ⟨T₀, C₀, hEq₀, hT₀u, hT₀d, hT₀n, hC₀u, hC₀n, _, _⟩ := ih hBOff hBSum
      let w : Fin n → ℝ := fun j ↦ a⁻¹ * v j
      let T := borderUpper T₀ u a
      let C := borderUnitLower C₀ w
      have hu_neg : ∀ i, u i ≤ 0 :=
        fun i ↦ hOffA i.castSucc (Fin.last n) (Fin.castSucc_lt_last i).ne
      have hv_neg : ∀ j, v j ≤ 0 :=
        fun j ↦ hOffA (Fin.last n) j.castSucc (Fin.castSucc_lt_last j).ne'
      have hw_neg : ∀ j, w j ≤ 0 :=
        fun j ↦ mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ha_pos.le) (hv_neg j)
      have hEq : A = T * C := border_mul_eq_of_diag_pos ha_pos hEq₀
      have hCu : C.IsUnitLowerTriangular := borderUnitLower_isUnitLowerTriangular hC₀u w
      have hCn : ∀ i j, j < i → C i j ≤ 0 := borderUnitLower_strict_nonpos hC₀n hw_neg
      have hCinv : ∀ i j, 0 ≤ C⁻¹ i j := inv_nonneg_of_isUnitLowerTriangular_nonpos hCu hCn
      exact ⟨T, C, hEq, borderUpper_isUpperTriangular hT₀u u a,
        borderUpper_diag_nonneg hT₀d u ha_pos.le, borderUpper_strict_nonpos hT₀n hu_neg a,
        hCu, hCn, hCinv, colSum_nonneg_of_mul_unitLower hSum hEq hCu hCinv⟩

/-- For any nonsingular square matrix, an upper-triangular times unit-lower-triangular
factorization is unique. -/
theorem upper_unitLower_factorization_unique_of_isUnit {n : ℕ}
    {A T₁ C₁ T₂ C₂ : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUnit A.det)
    (h₁ : A = T₁ * C₁) (hT₁ : T₁.IsUpperTriangular) (hC₁ : C₁.IsUnitLowerTriangular)
    (h₂ : A = T₂ * C₂) (hT₂ : T₂.IsUpperTriangular) (hC₂ : C₂.IsUnitLowerTriangular) :
    T₁ = T₂ ∧ C₁ = C₂ := by
  have hT₂det : IsUnit T₂.det := by
    have hd : A.det = T₂.det := by rw [h₂, det_mul, hC₂.det_eq_one, mul_one]
    rwa [← hd]
  let _ : Invertible T₂ := T₂.invertibleOfIsUnitDet hT₂det
  have hT₂inv_u : T₂⁻¹.IsUpperTriangular := blockTriangular_inv_of_blockTriangular hT₂
  have hM_eq : T₂⁻¹ * T₁ = C₂ * C₁⁻¹ := by
    calc
      T₂⁻¹ * T₁ = T₂⁻¹ * (T₁ * 1) := by rw [Matrix.mul_one]
      _ = T₂⁻¹ * (T₁ * (C₁ * C₁⁻¹)) := by rw [hC₁.mul_inv]
      _ = T₂⁻¹ * ((T₁ * C₁) * C₁⁻¹) := by rw [Matrix.mul_assoc]
      _ = T₂⁻¹ * ((T₂ * C₂) * C₁⁻¹) := by rw [← h₁, h₂]
      _ = (T₂⁻¹ * T₂) * (C₂ * C₁⁻¹) := by simp only [Matrix.mul_assoc]
      _ = C₂ * C₁⁻¹ := by rw [nonsing_inv_mul T₂ hT₂det, Matrix.one_mul]
  have hM_upper : (C₂ * C₁⁻¹).IsUpperTriangular := hM_eq ▸ hT₂inv_u.mul hT₁
  have hM_unitLower : (C₂ * C₁⁻¹).IsUnitLowerTriangular := hC₂.mul hC₁.inv
  have hM_one : C₂ * C₁⁻¹ = 1 := by
    ext i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · rw [hM_unitLower.apply_of_lt hij, one_apply_ne hij.ne]
    · rw [hM_unitLower.apply_diag i, one_apply_eq]
    · rw [hM_upper hji, one_apply_ne hji.ne']
  have hC_eq : C₁ = C₂ := by
    calc
      C₁ = 1 * C₁ := (Matrix.one_mul C₁).symm
      _ = (C₂ * C₁⁻¹) * C₁ := by rw [hM_one]
      _ = C₂ * (C₁⁻¹ * C₁) := Matrix.mul_assoc C₂ C₁⁻¹ C₁
      _ = C₂ := by rw [hC₁.inv_mul, Matrix.mul_one]
  have hT_eq : T₁ = T₂ := by
    calc
      T₁ = 1 * T₁ := (Matrix.one_mul T₁).symm
      _ = (T₂ * T₂⁻¹) * T₁ := by rw [mul_nonsing_inv T₂ hT₂det]
      _ = T₂ * (T₂⁻¹ * T₁) := Matrix.mul_assoc T₂ T₂⁻¹ T₁
      _ = T₂ := by rw [hM_eq, hM_one, Matrix.mul_one]
  exact ⟨hT_eq, hC_eq⟩

/-- When `A` is nonsingular with nonpositive off-diagonal entries and nonnegative row and column
sums, the upper-triangular factor `T` has strictly positive diagonal and both `T⁻¹` and `C⁻¹`
are entrywise nonnegative. -/
theorem exists_upper_unitLower_factorization_of_isUnit {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ}
    (hOff : HasNonposOffDiag A) (hSum : IsRowColSumNonneg A) (hA : IsUnit A.det) :
    ∃ T C : Matrix (Fin n) (Fin n) ℝ,
      A = T * C ∧
      T.IsUpperTriangular ∧ (∀ i, 0 < T i i) ∧ (∀ i j, i < j → T i j ≤ 0) ∧
      C.IsUnitLowerTriangular ∧ (∀ i j, j < i → C i j ≤ 0) ∧
      (∀ i j, 0 ≤ T⁻¹ i j) ∧ (∀ i j, 0 ≤ C⁻¹ i j) ∧ (∀ j, 0 ≤ ∑ i, T i j) := by
  obtain ⟨T, C, hEq, hTu, hTd, hTn, hCu, hCn, hCinv, hTsum⟩ :=
    exists_upper_unitLower_factorization hOff hSum
  have hTdet_ne : T.det ≠ 0 := by
    have hd : A.det = T.det := by rw [hEq, det_mul, hCu.det_eq_one, mul_one]
    exact hd ▸ hA.ne_zero
  have hTpos : ∀ i, 0 < T i i := by
    rw [det_of_isUpperTriangular hTu] at hTdet_ne
    intro i
    exact lt_of_le_of_ne (hTd i) (Ne.symm (Finset.prod_ne_zero_iff.mp hTdet_ne i
      (Finset.mem_univ i)))
  exact ⟨T, C, hEq, hTu, hTpos, hTn, hCu, hCn,
    inv_nonneg_of_isUpperTriangular_pos_diag_nonpos hTu hTpos hTn, hCinv, hTsum⟩

private def IsRowE0Factorization {N : ℕ} (A T C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) : Prop :=
  A = T * C ∧
  T.IsUpperTriangular ∧ (∀ i, 0 ≤ T i i) ∧ (∀ i j, i < j → T i j ≤ 0) ∧
  C.IsUnitLowerTriangular ∧ (∀ i j, j < i → C i j ≤ 0) ∧
  (∀ i j, 0 ≤ C⁻¹ i j) ∧ (∀ j, 0 ≤ ∑ i, T i j) ∧
  C.mulVec (onesVec (Fin (N + 1))) = stdBasis 0 ∧ T 0 0 = 1

private theorem stdBasis_zero_castSucc {N : ℕ} (i : Fin (N + 1)) :
    stdBasis (0 : Fin (N + 1 + 1)) i.castSucc = stdBasis (0 : Fin (N + 1)) i := by
  by_cases h0 : i = 0
  · subst h0; simp
  · have h0' : i.castSucc ≠ 0 := fun h ↦ h0 (Fin.castSucc_injective (N + 1) h)
    simp [h0, h0']

private theorem rowSum_eq_e0_step_zero {N : ℕ}
    {A : Matrix (Fin (N + 1 + 1)) (Fin (N + 1 + 1)) ℝ}
    (hOff : HasNonposOffDiag A) (hSum : IsRowColSumNonneg A)
    (hRow : A.mulVec (onesVec (Fin (N + 1 + 1))) = stdBasis 0)
    (ha0 : A (Fin.last (N + 1)) (Fin.last (N + 1)) = 0)
    (ih : ∀ {B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ},
      HasNonposOffDiag B → IsRowColSumNonneg B →
      B.mulVec (onesVec (Fin (N + 1))) = stdBasis 0 → ∃ T₀ C₀, IsRowE0Factorization B T₀ C₀) :
    ∃ T C, IsRowE0Factorization A T C := by
  have hlast_ne : (Fin.last (N + 1) : Fin (N + 1 + 1)) ≠ 0 := by
    intro h; have hv := congrArg Fin.val h; simp at hv
  obtain ⟨hu0, hv0⟩ := last_row_col_zero_of_diag_zero hOff hSum ha0
  let A₀ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := A.submatrix Fin.castSucc Fin.castSucc
  have hA₀Row : A₀.mulVec (onesVec (Fin (N + 1))) = stdBasis 0 := by
    ext i; rw [mulVec_onesVec]
    have hi := congrFun hRow i.castSucc
    rwa [mulVec_onesVec, Fin.sum_univ_castSucc, hu0 i, add_zero, stdBasis_zero_castSucc] at hi
  obtain ⟨T₀, C₀, hEq₀, hT₀u, hT₀d, hT₀n, hC₀u, hC₀n, _, _, hC₀Row, hT₀00⟩ :=
    ih (hasNonposOffDiag_submatrix_principal hOff (Fin.castSucc_injective (N + 1)))
      (isRowColSumNonneg_submatrix_principal hOff hSum (Fin.castSucc_injective (N + 1))) hA₀Row
  let w : Fin (N + 1) → ℝ := fun j ↦ -stdBasis (0 : Fin (N + 1)) j
  have hw_neg : ∀ j, w j ≤ 0 := fun j ↦ by by_cases h0 : j = 0 <;> simp [w, h0]
  let T := borderUpper T₀ 0 0
  let C := borderUnitLower C₀ w
  have hEq : A = T * C := border_mul_eq_of_diag_zero ha0 hu0 hv0 hEq₀ w
  have hCu : C.IsUnitLowerTriangular := borderUnitLower_isUnitLowerTriangular hC₀u w
  have hCn : ∀ i j, j < i → C i j ≤ 0 := borderUnitLower_strict_nonpos hC₀n hw_neg
  have hCinv : ∀ i j, 0 ≤ C⁻¹ i j := inv_nonneg_of_isUnitLowerTriangular_nonpos hCu hCn
  have hCRow : C.mulVec (onesVec (Fin (N + 1 + 1))) = stdBasis 0 := by
    ext i; rw [mulVec_onesVec, Fin.sum_univ_castSucc]
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i
    · simp only [C, borderUnitLower_last_castSucc, borderUnitLower_last_last,
        stdBasis_apply_ne hlast_ne, w, Finset.sum_neg_distrib]
      have hsum1 : ∑ j : Fin (N + 1), stdBasis (0 : Fin (N + 1)) j = 1 := by
        rw [Finset.sum_eq_single (0 : Fin (N + 1))]
        · simp
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ _) h
      linarith
    · simp only [C, borderUnitLower_castSucc_castSucc, borderUnitLower_castSucc_last, add_zero]
      have hi := congrFun hC₀Row i'
      rw [mulVec_onesVec] at hi
      rw [hi, stdBasis_zero_castSucc]
  have hT00 : T 0 0 = 1 := by
    change borderUpper T₀ 0 0 (0 : Fin (N + 1)).castSucc (0 : Fin (N + 1)).castSucc = 1
    rwa [borderUpper_castSucc_castSucc]
  exact ⟨T, C, hEq, borderUpper_isUpperTriangular hT₀u 0 0, borderUpper_diag_nonneg hT₀d 0 le_rfl,
    borderUpper_strict_nonpos hT₀n (fun _ ↦ le_rfl) 0, hCu, hCn, hCinv,
    colSum_nonneg_of_mul_unitLower hSum hEq hCu hCinv, hCRow, hT00⟩

private theorem rowSum_eq_e0_step_pos {N : ℕ}
    {A : Matrix (Fin (N + 1 + 1)) (Fin (N + 1 + 1)) ℝ}
    (hOff : HasNonposOffDiag A) (hSum : IsRowColSumNonneg A)
    (hRow : A.mulVec (onesVec (Fin (N + 1 + 1))) = stdBasis 0)
    (ha_pos : 0 < A (Fin.last (N + 1)) (Fin.last (N + 1)))
    (ih : ∀ {B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ},
      HasNonposOffDiag B → IsRowColSumNonneg B →
      B.mulVec (onesVec (Fin (N + 1))) = stdBasis 0 → ∃ T₀ C₀, IsRowE0Factorization B T₀ C₀) :
    ∃ T C, IsRowE0Factorization A T C := by
  have hOffA := hasNonposOffDiag_iff.mp hOff
  set a := A (Fin.last (N + 1)) (Fin.last (N + 1))
  have hlast_ne : (Fin.last (N + 1) : Fin (N + 1 + 1)) ≠ 0 := by
    intro h; have hv := congrArg Fin.val h; simp at hv
  have hlast_row : (∑ j : Fin (N + 1), A (Fin.last (N + 1)) j.castSucc) + a = 0 := by
    have h := congrFun hRow (Fin.last (N + 1))
    rwa [mulVec_onesVec, Fin.sum_univ_castSucc, stdBasis_apply_ne hlast_ne] at h
  let u : Fin (N + 1) → ℝ := fun i ↦ A i.castSucc (Fin.last (N + 1))
  let v : Fin (N + 1) → ℝ := fun j ↦ A (Fin.last (N + 1)) j.castSucc
  let B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
    fun i j ↦ A i.castSucc j.castSucc - a⁻¹ * u i * v j
  obtain ⟨hBOff, hBSum⟩ := schur_hasNonposOffDiag_and_isRowColSumNonneg hOff hSum ha_pos
  have hv_sum : ∑ j : Fin (N + 1), v j = -a := by linarith
  have hBRow : B.mulVec (onesVec (Fin (N + 1))) = stdBasis 0 := by
    ext i; rw [mulVec_onesVec]
    have hsumB : ∑ j : Fin (N + 1), B i j =
        (∑ j : Fin (N + 1), A i.castSucc j.castSucc) - a⁻¹ * u i * (∑ j : Fin (N + 1), v j) := by
      simp only [B, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hterm : (∑ j : Fin (N + 1), A i.castSucc j.castSucc) - a⁻¹ * u i * (-a) =
        (∑ j : Fin (N + 1), A i.castSucc j.castSucc) + u i := by field_simp [ha_pos.ne']; ring
    rw [hsumB, hv_sum, hterm]
    have hi := congrFun hRow i.castSucc
    rwa [mulVec_onesVec, Fin.sum_univ_castSucc, stdBasis_zero_castSucc] at hi
  obtain ⟨T₀, C₀, hEq₀, hT₀u, hT₀d, hT₀n, hC₀u, hC₀n, _, _, hC₀Row, hT₀00⟩ :=
    ih hBOff hBSum hBRow
  let w : Fin (N + 1) → ℝ := fun j ↦ a⁻¹ * v j
  let T := borderUpper T₀ u a
  let C := borderUnitLower C₀ w
  have hu_neg : ∀ i, u i ≤ 0 :=
    fun i ↦ hOffA i.castSucc (Fin.last (N + 1)) (Fin.castSucc_lt_last i).ne
  have hv_neg : ∀ j, v j ≤ 0 :=
    fun j ↦ hOffA (Fin.last (N + 1)) j.castSucc (Fin.castSucc_lt_last j).ne'
  have hw_neg : ∀ j, w j ≤ 0 :=
    fun j ↦ mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ha_pos.le) (hv_neg j)
  have hEq : A = T * C := border_mul_eq_of_diag_pos ha_pos hEq₀
  have hCu : C.IsUnitLowerTriangular := borderUnitLower_isUnitLowerTriangular hC₀u w
  have hCn : ∀ i j, j < i → C i j ≤ 0 := borderUnitLower_strict_nonpos hC₀n hw_neg
  have hCinv : ∀ i j, 0 ≤ C⁻¹ i j := inv_nonneg_of_isUnitLowerTriangular_nonpos hCu hCn
  have hCRow : C.mulVec (onesVec (Fin (N + 1 + 1))) = stdBasis 0 := by
    ext i; rw [mulVec_onesVec, Fin.sum_univ_castSucc]
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i
    · simp only [C, borderUnitLower_last_castSucc, borderUnitLower_last_last,
        stdBasis_apply_ne hlast_ne, w, ← Finset.mul_sum, hv_sum]
      field_simp [ha_pos.ne']; ring
    · simp only [C, borderUnitLower_castSucc_castSucc, borderUnitLower_castSucc_last, add_zero]
      have hi := congrFun hC₀Row i'
      rw [mulVec_onesVec] at hi
      rw [hi, stdBasis_zero_castSucc]
  have hT00 : T 0 0 = 1 := by
    change borderUpper T₀ u a (0 : Fin (N + 1)).castSucc (0 : Fin (N + 1)).castSucc = 1
    rwa [borderUpper_castSucc_castSucc]
  exact ⟨T, C, hEq, borderUpper_isUpperTriangular hT₀u u a,
    borderUpper_diag_nonneg hT₀d u ha_pos.le, borderUpper_strict_nonpos hT₀n hu_neg a,
    hCu, hCn, hCinv, colSum_nonneg_of_mul_unitLower hSum hEq hCu hCinv, hCRow, hT00⟩

/-- When `A * 1 = e_0`, the factorization `A = T * C` can be chosen so that `C * 1 = e_0` and
`T 0 0 = 1`. -/
theorem exists_upper_unitLower_factorization_of_rowSum_eq_e0 {N : ℕ}
    {A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hOff : HasNonposOffDiag A) (hSum : IsRowColSumNonneg A)
    (hRow : A.mulVec (onesVec (Fin (N + 1))) = stdBasis 0) :
    ∃ T C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ,
      A = T * C ∧
      T.IsUpperTriangular ∧ (∀ i, 0 ≤ T i i) ∧ (∀ i j, i < j → T i j ≤ 0) ∧
      C.IsUnitLowerTriangular ∧ (∀ i j, j < i → C i j ≤ 0) ∧
      (∀ i j, 0 ≤ C⁻¹ i j) ∧ (∀ j, 0 ≤ ∑ i, T i j) ∧
      C.mulVec (onesVec (Fin (N + 1))) = stdBasis 0 ∧ T 0 0 = 1 := by
  change ∃ T C, IsRowE0Factorization A T C
  induction N with
  | zero =>
    have h00 : A 0 0 = 1 := by
      have h := congrFun hRow 0
      rwa [mulVec_onesVec, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
        stdBasis_apply_same] at h
    refine ⟨1, 1, ?_, blockTriangular_one, fun _ ↦ by simp, fun _ _ hij ↦ by omega,
      isUnitLowerTriangular_one, fun _ _ hji ↦ by omega, ?_, ?_, ?_, by simp⟩
    · ext i j; fin_cases i; fin_cases j; simp [h00]
    · intro i j; fin_cases i; fin_cases j; simp
    · intro j; fin_cases j
      rw [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]; exact zero_le_one
    · ext i; fin_cases i; simp [mulVec_onesVec]
  | succ N ih =>
    have ha_nonneg : 0 ≤ A (Fin.last (N + 1)) (Fin.last (N + 1)) :=
      diag_nonneg_of_hasNonposOffDiag hOff hSum (Fin.last (N + 1))
    by_cases ha0 : A (Fin.last (N + 1)) (Fin.last (N + 1)) = 0
    · exact rowSum_eq_e0_step_zero hOff hSum hRow ha0 ih
    · exact rowSum_eq_e0_step_pos hOff hSum hRow (lt_of_le_of_ne ha_nonneg (Ne.symm ha0)) ih

/-- When `1ᵀ * A = e_0ᵀ`, the factorization `A = T * C` satisfies `1ᵀ * T = e_0ᵀ` and
`T 0 0 = 1`. -/
theorem exists_upper_unitLower_factorization_of_colSum_eq_e0 {N : ℕ}
    {A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hOff : HasNonposOffDiag A) (hSum : IsRowColSumNonneg A)
    (hCol : Aᵀ.mulVec (onesVec (Fin (N + 1))) = stdBasis 0) :
    ∃ T C : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ,
      A = T * C ∧
      T.IsUpperTriangular ∧ (∀ i, 0 ≤ T i i) ∧ (∀ i j, i < j → T i j ≤ 0) ∧
      C.IsUnitLowerTriangular ∧ (∀ i j, j < i → C i j ≤ 0) ∧
      (∀ i j, 0 ≤ C⁻¹ i j) ∧ (∀ j, 0 ≤ ∑ i, T i j) ∧
      Tᵀ.mulVec (onesVec (Fin (N + 1))) = stdBasis 0 ∧ T 0 0 = 1 := by
  obtain ⟨T, C, hEq, hTu, hTd, hTn, hCu, hCn, hCinv, hTsum⟩ :=
    exists_upper_unitLower_factorization hOff hSum
  have hT_eq : T = A * C⁻¹ := by
    calc
      T = T * 1 := (Matrix.mul_one T).symm
      _ = T * (C * C⁻¹) := by rw [hCu.mul_inv]
      _ = A * C⁻¹ := by rw [← Matrix.mul_assoc, ← hEq]
  have hCinv_unit : C⁻¹.IsUnitLowerTriangular := hCu.inv
  have hTCol : Tᵀ.mulVec (onesVec (Fin (N + 1))) = stdBasis 0 := by
    ext j
    have hTt : Tᵀ = (C⁻¹)ᵀ * Aᵀ := by rw [hT_eq, transpose_mul]
    rw [hTt, ← mulVec_mulVec, hCol]
    simp only [mulVec, dotProduct_stdBasis_right, transpose_apply]
    by_cases h0 : j = 0
    · subst h0; rw [hCinv_unit.apply_diag 0, stdBasis_apply_same]
    · rw [hCinv_unit.apply_of_lt (Fin.pos_of_ne_zero h0), stdBasis_apply_ne h0]
  have hT00 : T 0 0 = 1 := by
    have h0 := congrFun hTCol 0
    rw [transpose_mulVec_onesVec, stdBasis_apply_same] at h0
    rw [Finset.sum_eq_single (0 : Fin (N + 1))] at h0
    · exact h0
    · intro i _ hi; exact hTu (Fin.pos_of_ne_zero hi)
    · intro h; exact absurd (Finset.mem_univ _) h
  exact ⟨T, C, hEq, hTu, hTd, hTn, hCu, hCn, hCinv, hTsum, hTCol, hT00⟩

end MFactorization

end Papers.arxiv_2609_07671
