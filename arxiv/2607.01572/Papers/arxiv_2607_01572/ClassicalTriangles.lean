module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianxi Mao, Lijie Wang, "The Narayana
   transformation", arXiv:2607.01572, https://arxiv.org/abs/2607.01572v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_01572.TriangularRecurrence

/-!
# Classical Combinatorial Triangles, Iterated Products, and Left-Multiplication Sharpness

Formalizes the classical triangle specializations, Lah matrix factorization, finite right-product
and power corollaries, and left-multiplication counterexample from the second half of Section 3 of
Jianxi Mao and Lijie Wang, *The Narayana transformation* (`arXiv:2607.01572`).

## Main declarations

- `pascalMatrix`, `stirlingSecondMatrix`, `stirlingFirstMatrix`, `lahMatrix`,
  `pascalMatrix_eq_recTriMatrix`, `stirlingSecondMatrix_eq_recTriMatrix`,
  `stirlingFirstMatrix_eq_recTriMatrix`.
- `triMul_stirlingFirstMatrix_stirlingSecondMatrix`, `isNonposRealRooted_rowGenPoly_lahMatrix`.
- `IsClassicalTriangle`, `isClassicalTriangle_def`, `isClassicalTriangle_iff`.
- `isNonposRealRooted_rowGenPoly_foldl_triMul`, `splitsNonpos_rowGenPoly_foldl_triMul`,
  `isNonposRealRooted_rowGenPoly_triPow_classical`, `splitsNonpos_rowGenPoly_triPow_classical`.
- `counterexampleCoeff`, `counterexampleMatrixM`, `not_splits_left_mul_pascalMatrix_counterexample`.

## Source correspondence

- `MW-Narayana.tex` (`arXiv:2607.01572`, Section 3):
  - `L650-657`: `pascalMatrix_eq_recTriMatrix`, `stirlingSecondMatrix_eq_recTriMatrix`,
    `stirlingFirstMatrix_eq_recTriMatrix`, `triMul_stirlingFirstMatrix_stirlingSecondMatrix`,
    `isNonposRealRooted_rowGenPoly_lahMatrix`.
  - Corollary 3.5 (`L659-664`): `IsClassicalTriangle`,
    `isNonposRealRooted_rowGenPoly_foldl_triMul`, `splitsNonpos_rowGenPoly_foldl_triMul`.
  - Corollary 3.6 (`\ref{ke}`): `isNonposRealRooted_rowGenPoly_triPow_classical`,
    `splitsNonpos_rowGenPoly_triPow_classical`.
  - Remark 3.7 (`L679-687`): `counterexampleMatrixM`,
    `not_splits_left_mul_pascalMatrix_counterexample`.

## Formalization Notes

None.
-/

public section

open Finset Polynomial

namespace Papers.arxiv_2607_01572

/-! ### Classical triangles, Lah factorization, powers, and left-multiplication remark -/

section ClassicalTriangles

/-- Pascal's lower-triangular matrix `[C(n, k)]_{n,k ≥ 0}`. -/
def pascalMatrix : Matrix ℕ ℕ ℝ := Matrix.of (fun n k ↦ (n.choose k : ℝ))

lemma pascalMatrix_def : pascalMatrix = Matrix.of (fun n k ↦ (n.choose k : ℝ)) := by rfl

@[simp] lemma pascalMatrix_apply (n k : ℕ) : pascalMatrix n k = (n.choose k : ℝ) := by rfl

/-- `pascalMatrix` is lower triangular. -/
lemma isLowerTriangular_pascalMatrix : pascalMatrix.IsLowerTriangular := fun _ _ hnk ↦ by
  rw [pascalMatrix_apply, Nat.choose_eq_zero_of_lt (OrderDual.toDual_lt_toDual.mp hnk),
    Nat.cast_zero]

/-- Stirling triangle of the second kind `[S_2(n, k)]_{n,k ≥ 0}`. -/
def stirlingSecondMatrix : Matrix ℕ ℕ ℝ := Matrix.of (fun n k ↦ (Nat.stirlingSecond n k : ℝ))

lemma stirlingSecondMatrix_def :
    stirlingSecondMatrix = Matrix.of (fun n k ↦ (Nat.stirlingSecond n k : ℝ)) := by rfl

@[simp] lemma stirlingSecondMatrix_apply (n k : ℕ) :
    stirlingSecondMatrix n k = (Nat.stirlingSecond n k : ℝ) := by rfl

/-- `stirlingSecondMatrix` is lower triangular. -/
lemma isLowerTriangular_stirlingSecondMatrix : stirlingSecondMatrix.IsLowerTriangular :=
  fun _ _ hnk ↦ by
    rw [stirlingSecondMatrix_apply,
      Nat.stirlingSecond_eq_zero_of_lt (OrderDual.toDual_lt_toDual.mp hnk), Nat.cast_zero]

/-- Unsigned Stirling triangle of the first kind `[S_1(n, k)]_{n,k ≥ 0}`. -/
def stirlingFirstMatrix : Matrix ℕ ℕ ℝ := Matrix.of (fun n k ↦ (Nat.stirlingFirst n k : ℝ))

lemma stirlingFirstMatrix_def :
    stirlingFirstMatrix = Matrix.of (fun n k ↦ (Nat.stirlingFirst n k : ℝ)) := by rfl

@[simp] lemma stirlingFirstMatrix_apply (n k : ℕ) :
    stirlingFirstMatrix n k = (Nat.stirlingFirst n k : ℝ) := by rfl

/-- `stirlingFirstMatrix` is lower triangular. -/
lemma isLowerTriangular_stirlingFirstMatrix : stirlingFirstMatrix.IsLowerTriangular :=
  fun _ _ hnk ↦ by
    rw [stirlingFirstMatrix_apply,
      Nat.stirlingFirst_eq_zero_of_lt (OrderDual.toDual_lt_toDual.mp hnk), Nat.cast_zero]

/-- Unsigned Lah triangle `[L(n, k)]_{n,k ≥ 0}`. -/
def lahMatrix : Matrix ℕ ℕ ℝ := Matrix.of (fun n k ↦ (Nat.lahNumber n k : ℝ))

lemma lahMatrix_def : lahMatrix = Matrix.of (fun n k ↦ (Nat.lahNumber n k : ℝ)) := by rfl

@[simp] lemma lahMatrix_apply (n k : ℕ) : lahMatrix n k = (Nat.lahNumber n k : ℝ) := by rfl

/-- `lahMatrix` is lower triangular. -/
lemma isLowerTriangular_lahMatrix : lahMatrix.IsLowerTriangular := fun _ _ hnk ↦ by
  rw [lahMatrix_apply, Nat.lahNumber_eq_zero_of_lt (OrderDual.toDual_lt_toDual.mp hnk),
    Nat.cast_zero]

private lemma pascalMatrix_rec (n k : ℕ) (hn : 1 ≤ n) :
    pascalMatrix n k = (if k = 0 then 0 else 1 * pascalMatrix (n - 1) (k - 1)) +
      (0 * (k : ℝ) + 0 * ((n - 1 : ℕ) : ℝ) + 1) * pascalMatrix (n - 1) k := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  cases k with
  | zero => simp [pascalMatrix_apply]
  | succ k =>
    simp only [pascalMatrix_apply, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel, one_mul, zero_mul, add_zero, zero_add]
    rw [Nat.choose_succ_succ, Nat.cast_add]

private lemma stirlingSecondMatrix_rec (n k : ℕ) (hn : 1 ≤ n) :
    stirlingSecondMatrix n k =
      (if k = 0 then 0 else 1 * stirlingSecondMatrix (n - 1) (k - 1)) +
        (1 * (k : ℝ) + 0 * ((n - 1 : ℕ) : ℝ) + 0) * stirlingSecondMatrix (n - 1) k := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  cases k with
  | zero =>
    rw [stirlingSecondMatrix_apply, Nat.stirlingSecond_succ_zero, Nat.cast_zero]
    simp [stirlingSecondMatrix_apply]
  | succ k =>
    rw [stirlingSecondMatrix_apply, Nat.stirlingSecond_succ_succ, Nat.cast_add, Nat.cast_mul,
      Nat.cast_add_one]
    simp only [stirlingSecondMatrix_apply, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel, one_mul, zero_mul, add_zero]
    ring

private lemma stirlingFirstMatrix_rec (n k : ℕ) (hn : 1 ≤ n) :
    stirlingFirstMatrix n k =
      (if k = 0 then 0 else 1 * stirlingFirstMatrix (n - 1) (k - 1)) +
        (0 * (k : ℝ) + 1 * ((n - 1 : ℕ) : ℝ) + 0) * stirlingFirstMatrix (n - 1) k := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  cases k with
  | zero =>
    rw [stirlingFirstMatrix_apply, Nat.stirlingFirst_succ_zero, Nat.cast_zero]
    simp only [Nat.add_sub_cancel, ↓reduceIte, zero_mul, add_zero, zero_add,
      stirlingFirstMatrix_apply]
    cases n <;> simp
  | succ k =>
    rw [stirlingFirstMatrix_apply, Nat.stirlingFirst_succ_succ, Nat.cast_add, Nat.cast_mul]
    simp only [stirlingFirstMatrix_apply, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel, one_mul, zero_mul, zero_add, add_zero]
    ring

/-- Specialization `(a, b, c, d) = (1, 0, 0, 1)` yields Pascal's triangle. -/
theorem pascalMatrix_eq_recTriMatrix : pascalMatrix = recTriMatrix 1 0 0 1 :=
  recTriMatrix_eq_of_recurrence isLowerTriangular_pascalMatrix
    (by simp [pascalMatrix_apply]) 1 0 0 1 fun m k _ ↦ by
      simpa using pascalMatrix_rec (m + 1) k (Nat.succ_pos m)

/-- Specialization `(a, b, c, d) = (1, 1, 0, 0)` yields the Stirling triangle of the second kind.
-/
theorem stirlingSecondMatrix_eq_recTriMatrix :
    stirlingSecondMatrix = recTriMatrix 1 1 0 0 :=
  recTriMatrix_eq_of_recurrence isLowerTriangular_stirlingSecondMatrix
    (by rw [stirlingSecondMatrix_apply, Nat.stirlingSecond_zero, Nat.cast_one]) 1 1 0 0
    fun m k _ ↦ by simpa using stirlingSecondMatrix_rec (m + 1) k (Nat.succ_pos m)

/-- Specialization `(a, b, c, d) = (1, 0, 1, 0)` yields the unsigned Stirling triangle of the first
kind. -/
theorem stirlingFirstMatrix_eq_recTriMatrix :
    stirlingFirstMatrix = recTriMatrix 1 0 1 0 :=
  recTriMatrix_eq_of_recurrence isLowerTriangular_stirlingFirstMatrix
    (by rw [stirlingFirstMatrix_apply, Nat.stirlingFirst_zero, Nat.cast_one]) 1 0 1 0
    fun m k _ ↦ by simpa using stirlingFirstMatrix_rec (m + 1) k (Nat.succ_pos m)

/-- Factorization `S₁ * S₂ = L` expressing the unsigned Lah matrix as the product of the unsigned
Stirling matrix of the first kind and the Stirling matrix of the second kind. -/
theorem triMul_stirlingFirstMatrix_stirlingSecondMatrix :
    Matrix.triMul stirlingFirstMatrix stirlingSecondMatrix = lahMatrix := by
  ext n k
  rw [Matrix.triMul_apply, lahMatrix_apply, Nat.lahNumber_eq_sum_stirlingFirst_mul_stirlingSecond,
    Nat.cast_sum]
  simp_rw [stirlingFirstMatrix_apply, stirlingSecondMatrix_apply, Nat.cast_mul]
  refine Finset.sum_subset (fun i hi ↦ mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hi).2))
    fun i hi hnot ↦ ?_
  rw [mem_range] at hi; rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hnot
  rcases hnot with hik | hni
  · rw [Nat.stirlingSecond_eq_zero_of_lt hik, Nat.cast_zero, mul_zero]
  · omega

private lemma isLowerTriangular_one_real : (1 : Matrix ℕ ℕ ℝ).IsLowerTriangular :=
  Matrix.triPow_zero (1 : Matrix ℕ ℕ ℝ) ▸ Matrix.isLowerTriangular_triPow (1 : Matrix ℕ ℕ ℝ) 0

private lemma isNonposRealRooted_rowGenPoly_one (n : ℕ) :
    (Matrix.rowGenPoly (1 : Matrix ℕ ℕ ℝ) n).IsNonposRealRooted := by
  rw [Matrix.rowGenPoly_one]
  induction n with
  | zero =>
    exact pow_zero (X : ℝ[X]) ▸ map_one (C : ℝ →+* ℝ[X]) ▸ isNonposRealRooted_C_of_pos one_pos
  | succ n ih => rw [pow_succ']; exact isNonposRealRooted_X_mul ih

/-- Predicate characterizing the five classical triangles: Pascal's triangle, the Stirling
triangle of the second kind, the unsigned Stirling triangle of the first kind, and the Narayana
triangles of types $A$ and $B$. -/
def IsClassicalTriangle (B : Matrix ℕ ℕ ℝ) : Prop :=
  B = pascalMatrix ∨ B = stirlingSecondMatrix ∨ B = stirlingFirstMatrix ∨
    B = narayanaAMatrix ∨ B = narayanaBMatrix

lemma isClassicalTriangle_def (B : Matrix ℕ ℕ ℝ) :
    IsClassicalTriangle B =
      (B = pascalMatrix ∨ B = stirlingSecondMatrix ∨ B = stirlingFirstMatrix ∨
        B = narayanaAMatrix ∨ B = narayanaBMatrix) := by rfl

@[simp] lemma isClassicalTriangle_iff (B : Matrix ℕ ℕ ℝ) :
    IsClassicalTriangle B ↔
      B = pascalMatrix ∨ B = stirlingSecondMatrix ∨ B = stirlingFirstMatrix ∨
        B = narayanaAMatrix ∨ B = narayanaBMatrix := Iff.rfl

/-- Every classical triangle is lower triangular. -/
lemma IsClassicalTriangle.isLowerTriangular {B : Matrix ℕ ℕ ℝ} (hB : IsClassicalTriangle B) :
    B.IsLowerTriangular := by
  rcases hB with rfl | rfl | rfl | rfl | rfl
  · exact isLowerTriangular_pascalMatrix
  · exact isLowerTriangular_stirlingSecondMatrix
  · exact isLowerTriangular_stirlingFirstMatrix
  · exact isLowerTriangular_narayanaAMatrix
  · exact isLowerTriangular_narayanaBMatrix

private lemma IsClassicalTriangle.spec {B : Matrix ℕ ℕ ℝ} (hB : IsClassicalTriangle B) :
    (∃ m : ℕ, B = narayanaGenMatrix m) ∨
      (∃ a b c d : ℝ, 0 < a ∧ b * c = 0 ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧ B 0 0 = 1 ∧
        ∀ n k, 1 ≤ n → k ≤ n → B n k = (if k = 0 then 0 else a * B (n - 1) (k - 1)) +
          (b * (k : ℝ) + c * ((n - 1 : ℕ) : ℝ) + d) * B (n - 1) k) := by
  rcases hB with rfl | rfl | rfl | rfl | rfl
  · exact Or.inr ⟨1, 0, 0, 1, one_pos, by ring, le_rfl, le_rfl, zero_le_one,
      by simp [pascalMatrix_apply], fun n k hn _ ↦ pascalMatrix_rec n k hn⟩
  · exact Or.inr ⟨1, 1, 0, 0, one_pos, by ring, zero_le_one, le_rfl, le_rfl,
      by rw [stirlingSecondMatrix_apply, Nat.stirlingSecond_zero, Nat.cast_one],
      fun n k hn _ ↦ stirlingSecondMatrix_rec n k hn⟩
  · exact Or.inr ⟨1, 0, 1, 0, one_pos, by ring, le_rfl, zero_le_one, le_rfl,
      by rw [stirlingFirstMatrix_apply, Nat.stirlingFirst_zero, Nat.cast_one],
      fun n k hn _ ↦ stirlingFirstMatrix_rec n k hn⟩
  · exact Or.inl ⟨1, narayanaAMatrix_eq⟩
  · exact Or.inl ⟨0, narayanaBMatrix_eq⟩

private lemma IsClassicalTriangle.basisTransform_step {B : Matrix ℕ ℕ ℝ}
    (hB : IsClassicalTriangle B) :
    (∀ k, (Matrix.rowGenPoly B k).natDegree = k ∧ 0 < (Matrix.rowGenPoly B k).leadingCoeff) ∧
      ∀ ⦃p : ℝ[X]⦄, p.SplitsNonpos → (basisTransform (Matrix.rowGenPoly B) p).SplitsNonpos := by
  rcases hB.spec with ⟨m, rfl⟩ | ⟨a, b, c, d, ha, hbc, hb, hc, hd, hB00, hB_rec⟩
  · rw [show Matrix.rowGenPoly (narayanaGenMatrix m) = fun k ↦ narayanaGenPoly k m from
        _root_.funext (rowGenPoly_narayanaGenMatrix_eq m)]
    exact ⟨fun k ↦ ⟨natDegree_narayanaGenPoly k m,
        (monic_narayanaGenPoly k m).leadingCoeff.symm ▸ one_pos⟩,
      fun p hp ↦ by rw [← narayanaTransform_apply]; exact splitsNonpos_narayanaTransform m hp⟩
  · have hrow : Matrix.rowGenPoly B = recTriPoly a b c d :=
      _root_.funext (rowGenPoly_eq_recTriPoly_of_recurrence hB.isLowerTriangular hB00 a b c d
        hB_rec)
    rw [hrow]
    have hdeg_lc : ∀ k, (recTriPoly a b c d k).natDegree = k ∧
        0 < (recTriPoly a b c d k).leadingCoeff := fun k ↦ by
      have hdiag : ∀ m, (recTriPoly a b c d m).coeff m = a ^ m ∧
          ∀ j > m, (recTriPoly a b c d m).coeff j = 0 := fun m ↦ by
        induction m with
        | zero =>
          refine ⟨by simp, fun j hj ↦ ?_⟩
          rw [recTriPoly_zero, coeff_one, ite_eq_right (by omega)]
        | succ m ih =>
          have hgt : ∀ j > m + 1, (recTriPoly a b c d (m + 1)).coeff j = 0 := fun j hj ↦ by
            rw [recTriPoly_succ]
            have h1 : ((C a * X + C (c * (m : ℝ) + d)) * recTriPoly a b c d m).coeff j = 0 := by
              obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_lt hj
              rw [add_mul, coeff_add, mul_assoc, coeff_C_mul, coeff_X_mul, coeff_C_mul,
                ih.2 (m + 1 + l) (by omega), ih.2 (m + 1 + l + 1) (by omega)]
              ring
            have h2 : (C b * X * (recTriPoly a b c d m).derivative).coeff j = 0 := by
              obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_lt hj
              rw [mul_assoc, coeff_C_mul, coeff_X_mul, coeff_derivative,
                ih.2 (m + 1 + l + 1) (by omega)]
              ring
            rw [coeff_add, h1, h2, add_zero]
          refine ⟨?_, hgt⟩
          rw [recTriPoly_succ, add_mul, coeff_add, coeff_add, mul_assoc, coeff_C_mul, coeff_X_mul,
            coeff_C_mul, mul_assoc, coeff_C_mul, coeff_X_mul, coeff_derivative, ih.1,
            ih.2 (m + 1) (Nat.lt_succ_self m), pow_succ']
          ring
      have hdeg : (recTriPoly a b c d k).natDegree = k :=
        le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr (hdiag k).2)
          (le_natDegree_of_ne_zero ((hdiag k).1 ▸ (pow_pos ha k).ne'))
      exact ⟨hdeg, by rw [leadingCoeff, hdeg, (hdiag k).1]; exact pow_pos ha k⟩
    exact ⟨hdeg_lc, fun _ hp ↦ splitsNonpos_basisTransform_recTriPoly ha hbc hb hc hd hp⟩

/-- Multiplying on the right by a classical triangle preserves nonpositive real-rootedness of row
generating polynomials for any matrix `M`. -/
lemma IsClassicalTriangle.rowGenPoly_triMul_isNonposRealRooted {M B : Matrix ℕ ℕ ℝ}
    (hM_rr : ∀ n, (Matrix.rowGenPoly M n).IsNonposRealRooted)
    (hB : IsClassicalTriangle B) (n : ℕ) :
    (Matrix.rowGenPoly (Matrix.triMul M B) n).IsNonposRealRooted :=
  isNonposRealRooted_rowGenPoly_triMul_of_basisTransform hM_rr hB.basisTransform_step.1
    hB.basisTransform_step.2 n

/-- If the row generating polynomials of a matrix `M` are nonpositive real-rooted, then so are the
row generating polynomials of any finite right product `M * B₁ * B₂ * ⋯ * B_s` of classical
triangles. -/
theorem isNonposRealRooted_rowGenPoly_foldl_triMul {M : Matrix ℕ ℕ ℝ}
    (hM_rr : ∀ n, (Matrix.rowGenPoly M n).IsNonposRealRooted)
    (Bs : List (Matrix ℕ ℕ ℝ)) (hBs : ∀ B ∈ Bs, IsClassicalTriangle B) (n : ℕ) :
    (Matrix.rowGenPoly (Bs.foldl Matrix.triMul M) n).IsNonposRealRooted := by
  induction Bs generalizing M with
  | nil => exact hM_rr n
  | cons B Bs ih =>
    rw [List.foldl_cons]
    exact ih (fun k ↦ (hBs B List.mem_cons_self).rowGenPoly_triMul_isNonposRealRooted hM_rr k)
      (fun C hC ↦ hBs C (List.mem_cons_of_mem _ hC))

/-- `SplitsNonpos` version of the finite right-product preservation corollary: if the row
generating polynomials of `M` split with nonpositive roots, then so do those of
`M * B₁ * B₂ * ⋯ * B_s` for any classical triangles `B_i`. -/
theorem splitsNonpos_rowGenPoly_foldl_triMul {M : Matrix ℕ ℕ ℝ}
    (hM_rr : ∀ n, (Matrix.rowGenPoly M n).SplitsNonpos)
    (Bs : List (Matrix ℕ ℕ ℝ)) (hBs : ∀ B ∈ Bs, IsClassicalTriangle B) (n : ℕ) :
    (Matrix.rowGenPoly (Bs.foldl Matrix.triMul M) n).SplitsNonpos := by
  induction Bs generalizing M with
  | nil => exact hM_rr n
  | cons B Bs ih =>
    rw [List.foldl_cons]
    refine ih (fun k ↦ ?_) (fun C hC ↦ hBs C (List.mem_cons_of_mem _ hC))
    rw [rowGenPoly_triMul_eq_basisTransform]
    exact (hBs B List.mem_cons_self).basisTransform_step.2 (hM_rr k)

/-- For every `r : ℕ`, all row generating polynomials of `B^r` are nonpositive real-rooted when
`B` is any of the five classical triangles. -/
theorem isNonposRealRooted_rowGenPoly_triPow_classical {B : Matrix ℕ ℕ ℝ}
    (hB : IsClassicalTriangle B) (r n : ℕ) :
    (Matrix.rowGenPoly (Matrix.triPow B r) n).IsNonposRealRooted := by
  rw [← Matrix.one_triMul (Matrix.isLowerTriangular_triPow B r)]
  exact isNonposRealRooted_rowGenPoly_triMul_pow isLowerTriangular_one_real
    isNonposRealRooted_rowGenPoly_one hB.isLowerTriangular hB.spec r n

/-- `SplitsNonpos` companion for powers `B^r` of any classical triangle `B`. -/
theorem splitsNonpos_rowGenPoly_triPow_classical {B : Matrix ℕ ℕ ℝ}
    (hB : IsClassicalTriangle B) (r n : ℕ) :
    (Matrix.rowGenPoly (Matrix.triPow B r) n).SplitsNonpos :=
  (isNonposRealRooted_rowGenPoly_triPow_classical hB r n).splitsNonpos

/-- All row generating polynomials of the unsigned Lah triangle `lahMatrix` are nonpositive
real-rooted. -/
theorem isNonposRealRooted_rowGenPoly_lahMatrix (n : ℕ) :
    (Matrix.rowGenPoly lahMatrix n).IsNonposRealRooted := by
  rw [← triMul_stirlingFirstMatrix_stirlingSecondMatrix]
  have hS2 : IsClassicalTriangle stirlingSecondMatrix := by simp
  have hS1 : IsClassicalTriangle stirlingFirstMatrix := by simp
  exact hS2.rowGenPoly_triMul_isNonposRealRooted (fun k ↦ by
    simpa [Matrix.triPow_succ, Matrix.triPow_zero,
      Matrix.one_triMul isLowerTriangular_stirlingFirstMatrix] using
      isNonposRealRooted_rowGenPoly_triPow_classical hS1 1 k) n

/-- Entry `(n, k)` of the left-multiplication counterexample matrix `M`. -/
def counterexampleCoeff (n k : ℕ) : ℝ :=
  match n with
  | 0 => if k = 0 then 1 else 0
  | 1 => if k = 0 then 2 else if k = 1 then 1 else 0
  | 2 => if k = 0 then 2 else if k = 1 then 3 else if k = 2 then 1 else 0
  | n + 3 => ((n + 3).choose k : ℝ)

lemma counterexampleCoeff_def (n k : ℕ) :
    counterexampleCoeff n k =
      match n with
      | 0 => if k = 0 then 1 else 0
      | 1 => if k = 0 then 2 else if k = 1 then 1 else 0
      | 2 => if k = 0 then 2 else if k = 1 then 3 else if k = 2 then 1 else 0
      | n + 3 => ((n + 3).choose k : ℝ) := by rfl

/-- Lower-triangular counterexample matrix `M` with rows `1`, `2 + X`, `2 + 3 X + X^2`, and
`(X + 1)^n` for `n ≥ 3`. -/
def counterexampleMatrixM : Matrix ℕ ℕ ℝ := Matrix.of counterexampleCoeff

lemma counterexampleMatrixM_def : counterexampleMatrixM = Matrix.of counterexampleCoeff := by rfl

@[simp] lemma counterexampleMatrixM_apply (n k : ℕ) :
    counterexampleMatrixM n k = counterexampleCoeff n k := by rfl

/-- Left multiplication by Pascal's triangle need not preserve nonpositive real-rootedness of row
generating polynomials: all rows of `counterexampleMatrixM` are nonpositive real-rooted, yet row 2
of `triMul pascalMatrix counterexampleMatrixM` equals `X^2 + 5 X + 7`, which does not split over
`ℝ`. -/
theorem not_splits_left_mul_pascalMatrix_counterexample :
    counterexampleMatrixM.IsLowerTriangular ∧
      (∀ n, (Matrix.rowGenPoly counterexampleMatrixM n).IsNonposRealRooted) ∧
      Matrix.rowGenPoly (Matrix.triMul pascalMatrix counterexampleMatrixM) 2 =
        X ^ 2 + C 5 * X + C 7 ∧
      ¬ (Matrix.rowGenPoly (Matrix.triMul pascalMatrix counterexampleMatrixM) 2).Splits := by
  have hM_tri : counterexampleMatrixM.IsLowerTriangular := fun n k hnk ↦ by
    have hlt : n < k := OrderDual.toDual_lt_toDual.mp hnk
    rcases n with _ | _ | _ | n <;> rw [counterexampleMatrixM_apply, counterexampleCoeff_def]
    · simp [show k ≠ 0 by omega]
    · simp [show k ≠ 0 by omega, show k ≠ 1 by omega]
    · simp [show k ≠ 0 by omega, show k ≠ 1 by omega, show k ≠ 2 by omega]
    · simp [Nat.choose_eq_zero_of_lt hlt]
  have hM0 : Matrix.rowGenPoly counterexampleMatrixM 0 = 1 := by
    rw [Matrix.rowGenPoly_def, Finset.sum_range_one, counterexampleMatrixM_apply,
      counterexampleCoeff_def]; simp
  have hM1 : Matrix.rowGenPoly counterexampleMatrixM 1 = X + C 2 := by
    rw [Matrix.rowGenPoly_def, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [counterexampleMatrixM_apply, counterexampleCoeff_def, ↓reduceIte, Nat.one_ne_zero,
      map_one, map_ofNat]; ring
  have hM2 : Matrix.rowGenPoly counterexampleMatrixM 2 = X ^ 2 + C 3 * X + C 2 := by
    rw [Matrix.rowGenPoly_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [counterexampleMatrixM_apply, counterexampleCoeff_def, ↓reduceIte, Nat.one_ne_zero,
      Nat.reduceEqDiff, map_one, map_ofNat]; ring
  have hM_rr : ∀ n, (Matrix.rowGenPoly counterexampleMatrixM n).IsNonposRealRooted := fun n ↦ by
    rcases n with _ | _ | _ | n
    · rw [hM0]; exact map_one (C : ℝ →+* ℝ[X]) ▸ isNonposRealRooted_C_of_pos one_pos
    · rw [hM1]; exact isNonposRealRooted_X_add_C_of_nonneg (by norm_num)
    · rw [hM2, show X ^ 2 + C (3 : ℝ) * X + C (2 : ℝ) = (X + C 1) * (X + C 2) by
        simp only [map_one, map_ofNat]; ring]
      exact isNonposRealRooted_mul (isNonposRealRooted_X_add_C_of_nonneg zero_le_one)
        (isNonposRealRooted_X_add_C_of_nonneg (by norm_num))
    · have hpow : Matrix.rowGenPoly counterexampleMatrixM (n + 3) = (X + 1) ^ (n + 3) := by
        rw [Matrix.rowGenPoly_def, add_pow]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [counterexampleMatrixM_apply, counterexampleCoeff_def, one_pow, mul_one,
            C_eq_natCast, mul_comm]
      rw [hpow]
      induction (n + 3) with
      | zero => exact pow_zero (X + 1 : ℝ[X]) ▸
          map_one (C : ℝ →+* ℝ[X]) ▸ isNonposRealRooted_C_of_pos one_pos
      | succ m ih => rw [pow_succ']; exact isNonposRealRooted_mul isNonposRealRooted_X_add_one ih
  have hprod : Matrix.rowGenPoly (Matrix.triMul pascalMatrix counterexampleMatrixM) 2 =
      X ^ 2 + C 5 * X + C 7 := by
    rw [rowGenPoly_triMul_eq_sum, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, hM0, hM1, hM2]
    norm_num [pascalMatrix_apply]; simp only [map_ofNat]; ring
  have hns : ¬ (X ^ 2 + C 5 * X + C 7 : ℝ[X]).Splits := fun hs ↦ by
    have hne : (X ^ 2 + C 5 * X + C 7 : ℝ[X]) ≠ 0 := fun h0 ↦ by
      have := congrArg (eval 0) h0; simp at this
    have hdeg : (X ^ 2 + C 5 * X + C 7 : ℝ[X]).natDegree = 2 := by
      have h1 : (X ^ 2 + C 5 * X : ℝ[X]).natDegree = 2 :=
        (natDegree_add_eq_left_of_natDegree_lt ((natDegree_C_mul_le 5 X).trans_lt (by simp))).trans
          (natDegree_X_pow 2)
      rw [natDegree_add_eq_left_of_natDegree_lt] <;> simp [h1]
    have hempty : (X ^ 2 + C 5 * X + C 7 : ℝ[X]).roots = 0 :=
      Multiset.eq_zero_iff_forall_notMem.mpr fun r hr ↦ by
        have hev := (mem_roots hne).mp hr
        simp only [IsRoot.def, eval_add, eval_pow, eval_X, eval_mul, eval_C] at hev
        nlinarith [sq_nonneg (r + 5 / 2)]
    have hcard := hs.natDegree_eq_card_roots
    rw [hdeg, hempty, Multiset.card_zero] at hcard; omega
  exact ⟨hM_tri, hM_rr, hprod, by rwa [hprod]⟩

end ClassicalTriangles

end Papers.arxiv_2607_01572
