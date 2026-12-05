module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronan Egan, Ilias S. Kotsireas, Stephen
   London, Pádraig Ó Catháin, "Recent progress in the construction of Hadamard matrices",
   arXiv:2610.27175 (v1), https://arxiv.org/abs/2610.27175. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix

import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard

/-!
# Hadamard Determinant Bound, Complex and Butson Hadamard Matrices, and Sylvester Construction

Foundational definitions and theorems on sign matrices, Hadamard matrices, complex and Butson
Hadamard matrices, Hadamard's determinant bound, Hadamard equivalence, and the Sylvester
Kronecker construction from `surveyV1_Oct2026.tex`
(`arXiv:2610.27175v1`), proved under standard Lean axioms.

## Main declarations

- `IsSignMatrix`, `IsZeroOneSignMatrix`: `±1` and `{0, ±1}` integer matrices with `_def`,
  `_iff`, and `@[simp]` lemmas.
- `isHadamard_int_iff`, `isHadamard_real_iff`, `isHadamard_map_int_real_iff`: one-sided
  row-orthogonality characterizations of `Matrix.IsHadamard` over `ℤ` and `ℝ`.
- `IsComplexHadamard`, `isComplexHadamard_iff_isHadamard`, `IsButsonHadamard`,
  `IsButsonHadamard.isComplexHadamard`, `IsButsonHadamard.isHadamard`,
  `isButsonHadamard_two_map_int_iff`, `isButsonHadamard_two_iff_isHadamard_int`,
  `butsonFourWitness`, `isButsonHadamard_butsonFourWitness`: complex and Butson Hadamard
  matrices `BH(n, k)` (guarding `1 ≤ k` for unitarity), the `BH(n, 2)` bridge to integer
  Hadamard matrices, and a non-real `BH(2, 4)` witness.
- `hadamard_det_bound`, `hadamard_det_eq_iff`, `hadamard_det_eq_iff_isHadamard`,
  `hadamard_det_bound_complex`, `hadamard_det_eq_iff_complex`,
  `hadamard_det_eq_iff_isComplexHadamard`: Hadamard's determinant inequality and equality
  characterization via Gram--Schmidt orthogonalization.
- `AreHadamardEquiv`, `AreHadamardEquiv.refl`, `AreHadamardEquiv.symm`,
  `AreHadamardEquiv.trans`, `AreHadamardEquiv.isHadamard_iff`,
  `exists_normalized_hadamardEquiv`, `hadamard_order_dvd_four_or_le_two`: Hadamard equivalence,
  first-row/column normalization, and order divisibility.
- `isHadamard_kronecker_fin`, `sylvesterBase`, `sylvesterMatrix`, `isHadamard_sylvesterMatrix`,
  `isHadamard_sylvesterMatrix_two`, `abs_det_sylvesterMatrix_two`,
  `abs_det_one_lt_hadamard_bound`: Sylvester's `2 ^ k` construction and order-`4` witnesses.

## Source correspondence

Corresponds to `surveyV1_Oct2026.tex` (`arXiv:2610.27175v1`):
- Section 1 (lines 75--78) and Section 5 (lines 978--985): `IsComplexHadamard`,
  `isComplexHadamard_iff_isHadamard`, `hadamard_det_bound_complex`, `hadamard_det_eq_iff_complex`,
  `hadamard_det_eq_iff_isComplexHadamard`.
- Section 2 (`\label{thm:hadamard-bound}`, lines 125--134): `hadamard_det_bound`,
  `hadamard_det_eq_iff`, `hadamard_det_eq_iff_isHadamard`.
- Section 2 (lines 137--144): `IsSignMatrix`, `IsZeroOneSignMatrix`, `isHadamard_int_iff`,
  `IsButsonHadamard`, `IsButsonHadamard.isHadamard`, `isButsonHadamard_two_iff_isHadamard_int`.
- Section 2 (lines 146--150): `AreHadamardEquiv`, `AreHadamardEquiv.isHadamard_iff`,
  `exists_normalized_hadamardEquiv`, `hadamard_order_dvd_four_or_le_two`.
- Section 2 (lines 152--155): `isHadamard_kronecker_fin`, `sylvesterBase`, `sylvesterMatrix`,
  `isHadamard_sylvesterMatrix`, `isHadamard_sylvesterMatrix_two`,
  `abs_det_sylvesterMatrix_two`, `abs_det_one_lt_hadamard_bound`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_27175

open scoped Matrix Kronecker InnerProductSpace

/-! ### 1. Sign Matrices -/

section SignMatrices

variable {m n m' n' : Type*}

/-- An integer matrix is a sign matrix if every entry is `1` or `-1`. -/
def IsSignMatrix (M : Matrix m n ℤ) : Prop := ∀ i j, M i j = 1 ∨ M i j = -1

/-- Definitional equality for `IsSignMatrix`. -/
theorem isSignMatrix_def (M : Matrix m n ℤ) :
    IsSignMatrix M = ∀ i j, M i j = 1 ∨ M i j = -1 := rfl

/-- Characterization of `IsSignMatrix` in terms of entry values. -/
theorem isSignMatrix_iff (M : Matrix m n ℤ) :
    IsSignMatrix M ↔ ∀ i j, M i j = 1 ∨ M i j = -1 := Iff.rfl

/-- Negating a matrix preserves `IsSignMatrix`. -/
@[simp] theorem isSignMatrix_neg (M : Matrix m n ℤ) : IsSignMatrix (-M) ↔ IsSignMatrix M := by
  simp only [isSignMatrix_iff, Matrix.neg_apply, neg_eq_iff_eq_neg, neg_neg]
  exact ⟨fun h i j ↦ (h i j).symm, fun h i j ↦ (h i j).symm⟩

/-- Transposing a matrix preserves `IsSignMatrix`. -/
@[simp] theorem isSignMatrix_transpose (M : Matrix m n ℤ) : IsSignMatrix Mᵀ ↔ IsSignMatrix M :=
  ⟨fun h i j ↦ h j i, fun h i j ↦ h j i⟩

/-- Reindexing rows and columns by equivalences preserves `IsSignMatrix`. -/
@[simp] theorem isSignMatrix_submatrix_equiv (M : Matrix m n ℤ) (e₁ : m' ≃ m) (e₂ : n' ≃ n) :
    IsSignMatrix (M.submatrix e₁ e₂) ↔ IsSignMatrix M :=
  ⟨fun h i j ↦ by simpa [Matrix.submatrix_apply] using h (e₁.symm i) (e₂.symm j),
    fun h i j ↦ h (e₁ i) (e₂ j)⟩

/-- Every entry of a sign matrix squares to `1`. -/
theorem IsSignMatrix.sq_eq_one {M : Matrix m n ℤ} (hM : IsSignMatrix M) (i : m) (j : n) :
    M i j ^ 2 = 1 := by rcases hM i j with h | h <;> simp [h]

/-- Every entry of a sign matrix has absolute value `1`. -/
theorem IsSignMatrix.abs_eq_one {M : Matrix m n ℤ} (hM : IsSignMatrix M) (i : m) (j : n) :
    |M i j| = 1 := by rcases hM i j with h | h <;> simp [h]

/-- An integer matrix is a ternary sign matrix if every entry lies in `{0, 1, -1}`. -/
def IsZeroOneSignMatrix (M : Matrix m n ℤ) : Prop :=
  ∀ i j, M i j = 0 ∨ M i j = 1 ∨ M i j = -1

/-- Definitional equality for `IsZeroOneSignMatrix`. -/
theorem isZeroOneSignMatrix_def (M : Matrix m n ℤ) :
    IsZeroOneSignMatrix M = ∀ i j, M i j = 0 ∨ M i j = 1 ∨ M i j = -1 := rfl

/-- Characterization of `IsZeroOneSignMatrix` in terms of entry values. -/
theorem isZeroOneSignMatrix_iff (M : Matrix m n ℤ) :
    IsZeroOneSignMatrix M ↔ ∀ i j, M i j = 0 ∨ M i j = 1 ∨ M i j = -1 := Iff.rfl

/-- Negating a matrix preserves `IsZeroOneSignMatrix`. -/
@[simp] theorem isZeroOneSignMatrix_neg (M : Matrix m n ℤ) :
    IsZeroOneSignMatrix (-M) ↔ IsZeroOneSignMatrix M := by
  simp only [isZeroOneSignMatrix_iff, Matrix.neg_apply, neg_eq_iff_eq_neg, neg_zero, neg_neg]
  exact ⟨fun h i j ↦ by rcases h i j with h0 | h0 | h0 <;> simp [h0],
    fun h i j ↦ by rcases h i j with h0 | h0 | h0 <;> simp [h0]⟩

/-- Transposing a matrix preserves `IsZeroOneSignMatrix`. -/
@[simp] theorem isZeroOneSignMatrix_transpose (M : Matrix m n ℤ) :
    IsZeroOneSignMatrix Mᵀ ↔ IsZeroOneSignMatrix M :=
  ⟨fun h i j ↦ h j i, fun h i j ↦ h j i⟩

/-- Reindexing rows and columns by equivalences preserves `IsZeroOneSignMatrix`. -/
@[simp] theorem isZeroOneSignMatrix_submatrix_equiv (M : Matrix m n ℤ) (e₁ : m' ≃ m)
    (e₂ : n' ≃ n) : IsZeroOneSignMatrix (M.submatrix e₁ e₂) ↔ IsZeroOneSignMatrix M :=
  ⟨fun h i j ↦ by simpa [Matrix.submatrix_apply] using h (e₁.symm i) (e₂.symm j),
    fun h i j ↦ h (e₁ i) (e₂ j)⟩

/-- The zero matrix is a ternary sign matrix. -/
@[simp] theorem isZeroOneSignMatrix_zero : IsZeroOneSignMatrix (0 : Matrix m n ℤ) :=
  fun _ _ ↦ Or.inl rfl

/-- The identity matrix is a ternary sign matrix. -/
@[simp] theorem isZeroOneSignMatrix_one [DecidableEq n] : IsZeroOneSignMatrix (1 : Matrix n n ℤ) :=
  fun i j ↦ by by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

/-- Every sign matrix is a ternary sign matrix. -/
theorem IsSignMatrix.isZeroOneSignMatrix {M : Matrix m n ℤ} (hM : IsSignMatrix M) :
    IsZeroOneSignMatrix M := fun i j ↦ Or.inr (hM i j)

end SignMatrices

/-! ### 2. Integer, Real, Complex, and Butson Hadamard Matrices -/

section HadamardPredicates

private theorem isHadamard_iff_of_trivialStar {R n : Type*}
    [CommRing R] [StarRing R] [TrivialStar R] [IsDomain R] [CharZero R]
    [Fintype n] [DecidableEq n] (H : Matrix n n R) :
    H.IsHadamard ↔ (∀ i j, H i j = 1 ∨ H i j = -1) ∧
      H * Hᵀ = (Fintype.card n : R) • (1 : Matrix n n R) := by
  constructor
  · intro hH
    refine ⟨fun i j ↦ Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hH.apply_mem i j), ?_⟩
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hH.mul_conjTranspose
  · rintro ⟨hpm, hmul⟩
    have hmem : ∀ i j, H i j ∈ unitary R :=
      fun i j ↦ Unitary.mem_iff_eq_one_or_eq_neg_one.mpr (hpm i j)
    have hmul' : H * Hᴴ = (Fintype.card n : R) • (1 : Matrix n n R) := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hmul
    rcases Nat.eq_zero_or_pos (Fintype.card n) with hc | hc
    · exact ⟨hmem, hmul', by ext i; exact (Fintype.card_eq_zero_iff.mp hc).elim i⟩
    · exact Matrix.IsHadamard.of_mul_conjTranspose hmem hmul'
        (IsRegular.of_ne_zero (by exact_mod_cast hc.ne'))

private lemma map_intCast_mul_conjTranspose_iff {R n : Type*}
    [CommRing R] [StarRing R] [CharZero R] [Fintype n] [DecidableEq n]
    (hstar : ∀ m : ℤ, star (m : R) = m) (H : Matrix n n ℤ) :
    (H.map (Int.cast : ℤ → R)) * (H.map (Int.cast : ℤ → R))ᴴ =
        (Fintype.card n : R) • (1 : Matrix n n R) ↔
      H * Hᵀ = (Fintype.card n : ℤ) • (1 : Matrix n n ℤ) := by
  have hmap : (H.map (Int.cast : ℤ → R)) * (H.map (Int.cast : ℤ → R))ᴴ =
      (H * Hᵀ).map (Int.cast : ℤ → R) := by
    ext i j; simp [Matrix.mul_apply, hstar]
  have hrhs : (Fintype.card n : R) • (1 : Matrix n n R) =
      ((Fintype.card n : ℤ) • (1 : Matrix n n ℤ)).map (Int.cast : ℤ → R) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp
  rw [hmap, hrhs]
  exact ⟨fun h ↦ by ext i j; exact Int.cast_injective (congrFun (congrFun h i) j),
    fun h ↦ by rw [h]⟩

/-- An integer square matrix is Hadamard iff it is a sign matrix with `H * Hᵀ = n • 1`. -/
theorem isHadamard_int_iff {n : Type*} [Fintype n] [DecidableEq n] (H : Matrix n n ℤ) :
    H.IsHadamard ↔ IsSignMatrix H ∧ H * Hᵀ = (Fintype.card n : ℤ) • (1 : Matrix n n ℤ) :=
  isHadamard_iff_of_trivialStar H

/-- A real square matrix is Hadamard iff all entries lie in `{1, -1}` and `H * Hᵀ = n • 1`. -/
theorem isHadamard_real_iff {n : Type*} [Fintype n] [DecidableEq n] (H : Matrix n n ℝ) :
    H.IsHadamard ↔
      (∀ i j, H i j = 1 ∨ H i j = -1) ∧ H * Hᵀ = (Fintype.card n : ℝ) • (1 : Matrix n n ℝ) :=
  isHadamard_iff_of_trivialStar H

/-- Casting an integer matrix to `ℝ` preserves and reflects `Matrix.IsHadamard`. -/
theorem isHadamard_map_int_real_iff {n : Type*} [Fintype n] [DecidableEq n] (H : Matrix n n ℤ) :
    (H.map (Int.cast : ℤ → ℝ)).IsHadamard ↔ H.IsHadamard := by
  rw [isHadamard_real_iff, isHadamard_int_iff, isSignMatrix_iff]
  have hcast : ∀ i j, ((H i j : ℝ) = 1 ∨ (H i j : ℝ) = -1) ↔ (H i j = 1 ∨ H i j = -1) :=
    fun i j ↦ by norm_cast
  have hmul := map_intCast_mul_conjTranspose_iff (R := ℝ) (fun m ↦ by simp) H
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.map_apply] using
    and_congr (forall₂_congr hcast) hmul

private lemma mem_unitary_complex_iff (z : ℂ) : z ∈ unitary ℂ ↔ ‖z‖ = 1 := by
  rw [Unitary.mem_iff, mul_comm z (star z), and_self, RCLike.star_def, RCLike.conj_mul]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hsq : ‖z‖ ^ 2 = 1 :=
    Complex.ofReal_inj.mp (by rw [Complex.ofReal_pow, Complex.ofReal_one]; exact h)
  nlinarith [norm_nonneg z]

/-- A complex matrix `H` of order `n` is a complex Hadamard matrix if all entries have modulus `1`
and `H * Hᴴ = n • 1`. -/
def IsComplexHadamard {n : Type*} [Fintype n] [DecidableEq n] (H : Matrix n n ℂ) : Prop :=
  (∀ i j, ‖H i j‖ = 1) ∧ H * Hᴴ = (Fintype.card n : ℂ) • (1 : Matrix n n ℂ)

/-- Definitional equality for `IsComplexHadamard`. -/
theorem isComplexHadamard_def {n : Type*} [Fintype n] [DecidableEq n] (H : Matrix n n ℂ) :
    IsComplexHadamard H =
      ((∀ i j, ‖H i j‖ = 1) ∧ H * Hᴴ = (Fintype.card n : ℂ) • (1 : Matrix n n ℂ)) := rfl

/-- Unfolding characterization of `IsComplexHadamard`. -/
theorem isComplexHadamard_iff {n : Type*} [Fintype n] [DecidableEq n] (H : Matrix n n ℂ) :
    IsComplexHadamard H ↔
      (∀ i j, ‖H i j‖ = 1) ∧ H * Hᴴ = (Fintype.card n : ℂ) • (1 : Matrix n n ℂ) := Iff.rfl

/-- A complex square matrix is a complex Hadamard matrix iff it satisfies `Matrix.IsHadamard`. -/
theorem isComplexHadamard_iff_isHadamard {n : Type*} [Fintype n] [DecidableEq n]
    (H : Matrix n n ℂ) : IsComplexHadamard H ↔ H.IsHadamard := by
  constructor
  · rintro ⟨hnorm, hmul⟩
    have hmem : ∀ i j, H i j ∈ unitary ℂ :=
      fun i j ↦ (mem_unitary_complex_iff (H i j)).mpr (hnorm i j)
    rcases Nat.eq_zero_or_pos (Fintype.card n) with hc | hc
    · exact ⟨hmem, hmul, by ext i; exact (Fintype.card_eq_zero_iff.mp hc).elim i⟩
    · exact Matrix.IsHadamard.of_mul_conjTranspose hmem hmul
        (IsRegular.of_ne_zero (by exact_mod_cast hc.ne'))
  · intro hH
    exact ⟨fun i j ↦ (mem_unitary_complex_iff (H i j)).mp (hH.apply_mem i j),
      hH.mul_conjTranspose⟩

/-- The conjugate transpose of a matrix is complex Hadamard iff the matrix is. -/
@[simp] theorem isComplexHadamard_conjTranspose_iff {n : Type*} [Fintype n] [DecidableEq n]
    (H : Matrix n n ℂ) : IsComplexHadamard Hᴴ ↔ IsComplexHadamard H := by
  simp only [isComplexHadamard_iff_isHadamard, Matrix.isHadamard_conjTranspose_iff]

/-- The transpose of a matrix is complex Hadamard iff the matrix is. -/
@[simp] theorem isComplexHadamard_transpose_iff {n : Type*} [Fintype n] [DecidableEq n]
    (H : Matrix n n ℂ) : IsComplexHadamard Hᵀ ↔ IsComplexHadamard H := by
  simp only [isComplexHadamard_iff_isHadamard, Matrix.isHadamard_transpose_iff]

/-- Negating a matrix preserves `IsComplexHadamard`. -/
@[simp] theorem isComplexHadamard_neg_iff {n : Type*} [Fintype n] [DecidableEq n]
    (H : Matrix n n ℂ) : IsComplexHadamard (-H) ↔ IsComplexHadamard H := by
  simp only [isComplexHadamard_iff_isHadamard, Matrix.IsHadamard.neg_iff]

/-- Permuting rows and columns by equivalences preserves `IsComplexHadamard`. -/
@[simp] theorem isComplexHadamard_submatrix_equiv_iff {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (H : Matrix n n ℂ) (e₁ e₂ : m ≃ n) :
    IsComplexHadamard (H.submatrix e₁ e₂) ↔ IsComplexHadamard H := by
  simp only [isComplexHadamard_iff_isHadamard, Matrix.isHadamard_submatrix_equiv_iff]

/-- A complex matrix `H` of order `n` is a Butson Hadamard matrix `BH(n, k)` if every entry is
a `k`-th root of unity (`H i j ^ k = 1`) and `H * Hᴴ = n • 1`. -/
def IsButsonHadamard {n : Type*} [Fintype n] [DecidableEq n] (k : ℕ)
    (H : Matrix n n ℂ) : Prop :=
  (∀ i j, H i j ^ k = 1) ∧ H * Hᴴ = (Fintype.card n : ℂ) • (1 : Matrix n n ℂ)

/-- Definitional equality for `IsButsonHadamard`. -/
theorem isButsonHadamard_def {n : Type*} [Fintype n] [DecidableEq n] (k : ℕ)
    (H : Matrix n n ℂ) :
    IsButsonHadamard k H =
      ((∀ i j, H i j ^ k = 1) ∧ H * Hᴴ = (Fintype.card n : ℂ) • (1 : Matrix n n ℂ)) := rfl

/-- Unfolding characterization of `IsButsonHadamard`. -/
theorem isButsonHadamard_iff {n : Type*} [Fintype n] [DecidableEq n] (k : ℕ)
    (H : Matrix n n ℂ) :
    IsButsonHadamard k H ↔
      (∀ i j, H i j ^ k = 1) ∧ H * Hᴴ = (Fintype.card n : ℂ) • (1 : Matrix n n ℂ) := Iff.rfl

/-- Permuting rows and columns by equivalences preserves `IsButsonHadamard`. -/
@[simp] theorem isButsonHadamard_submatrix_equiv_iff {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (k : ℕ) (H : Matrix n n ℂ) (e₁ e₂ : m ≃ n) :
    IsButsonHadamard k (H.submatrix e₁ e₂) ↔ IsButsonHadamard k H := by
  have hcard : Fintype.card m = Fintype.card n := Fintype.card_congr e₁
  constructor
  · rintro ⟨hk, hmul⟩
    refine ⟨fun i j ↦ by simpa using hk (e₁.symm i) (e₂.symm j), ?_⟩
    ext i j
    have h := congrFun (congrFun hmul (e₁.symm i)) (e₁.symm j)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
      Equiv.apply_symm_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, hcard,
      e₁.symm.apply_eq_iff_eq, RCLike.star_def] at h ⊢
    rwa [← Equiv.sum_comp e₂ (fun y ↦ H i y * (starRingEnd ℂ) (H j y))]
  · rintro ⟨hk, hmul⟩
    refine ⟨fun i j ↦ hk (e₁ i) (e₂ j), ?_⟩
    ext i j
    have h := congrFun (congrFun hmul (e₁ i)) (e₁ j)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, hcard, e₁.apply_eq_iff_eq,
      RCLike.star_def] at h ⊢
    rwa [Equiv.sum_comp e₂ (fun y ↦ H (e₁ i) y * (starRingEnd ℂ) (H (e₁ j) y))]

/-- For `1 ≤ k`, every `BH(n, k)` Butson Hadamard matrix is a complex Hadamard matrix. -/
theorem IsButsonHadamard.isComplexHadamard {n : Type*} [Fintype n] [DecidableEq n]
    {k : ℕ} (hk : 1 ≤ k) {H : Matrix n n ℂ} (hH : IsButsonHadamard k H) :
    IsComplexHadamard H := by
  refine ⟨fun i j ↦ ?_, hH.2⟩
  have hpow : ‖H i j‖ ^ k = 1 := by rw [← norm_pow (H i j) k, hH.1 i j, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (Nat.one_le_iff_ne_zero.mp hk)).mp hpow

/-- For `1 ≤ k`, every `BH(n, k)` Butson Hadamard matrix satisfies `Matrix.IsHadamard`. -/
theorem IsButsonHadamard.isHadamard {n : Type*} [Fintype n] [DecidableEq n]
    {k : ℕ} (hk : 1 ≤ k) {H : Matrix n n ℂ} (hH : IsButsonHadamard k H) : H.IsHadamard :=
  (isComplexHadamard_iff_isHadamard H).mp (hH.isComplexHadamard hk)

/-- An integer matrix casts to a `BH(n, 2)` Butson Hadamard matrix over `ℂ` iff it is an
integer Hadamard matrix. -/
theorem isButsonHadamard_two_map_int_iff {n : Type*} [Fintype n] [DecidableEq n]
    (H : Matrix n n ℤ) : IsButsonHadamard 2 (H.map (Int.cast : ℤ → ℂ)) ↔ H.IsHadamard := by
  rw [isButsonHadamard_iff, isHadamard_int_iff, isSignMatrix_iff]
  have hentry : (∀ i j, ((H i j : ℂ) ^ 2 = 1)) ↔ ∀ i j, H i j = 1 ∨ H i j = -1 := by
    refine forall₂_congr fun i j ↦ ?_
    have hsq : ((H i j : ℂ) ^ 2 = 1) ↔ H i j ^ 2 = 1 := by norm_cast
    rw [hsq, sq_eq_one_iff]
  have hmul := map_intCast_mul_conjTranspose_iff (R := ℂ) (fun m ↦ by simp) H
  simpa only [Matrix.map_apply] using and_congr hentry hmul

/-- A complex matrix is a `BH(n, 2)` Butson Hadamard matrix iff it is the cast of an integer
Hadamard matrix. -/
theorem isButsonHadamard_two_iff_isHadamard_int {n : Type*} [Fintype n] [DecidableEq n]
    (H : Matrix n n ℂ) :
    IsButsonHadamard 2 H ↔
      ∃ H₀ : Matrix n n ℤ, H₀.IsHadamard ∧ H = H₀.map (Int.cast : ℤ → ℂ) := by
  classical
  constructor
  · intro hH
    let H₀ : Matrix n n ℤ := Matrix.of fun i j ↦ if H i j = 1 then 1 else -1
    have hcast : H = H₀.map (Int.cast : ℤ → ℂ) := by
      ext i j
      rcases sq_eq_one_iff.mp (hH.1 i j) with h1 | hm1
      · simp [H₀, h1]
      · have hne : (-1 : ℂ) ≠ 1 := by norm_num
        simp [H₀, hm1, hne]
    refine ⟨H₀, ?_, hcast⟩
    rw [← isButsonHadamard_two_map_int_iff, ← hcast]; exact hH
  · rintro ⟨H₀, hH₀, rfl⟩; exact (isButsonHadamard_two_map_int_iff H₀).mpr hH₀

/-- A non-real `BH(2, 4)` Butson Hadamard matrix `[[1, 1], [i, -i]]`. -/
def butsonFourWitness : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i.1 = 0 then 1 else if j.1 = 0 then Complex.I else -Complex.I

/-- `butsonFourWitness` is a `BH(2, 4)` Butson Hadamard matrix. -/
theorem isButsonHadamard_butsonFourWitness : IsButsonHadamard 4 butsonFourWitness := by
  have hi4 : Complex.I ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Complex.I_sq]; norm_num
  have hmi4 : (-Complex.I) ^ 4 = 1 := by
    rw [neg_pow, show (-1 : ℂ) ^ 4 = 1 by norm_num, one_mul, hi4]
  refine ⟨fun i j ↦ ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [butsonFourWitness, hi4, hmi4]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [butsonFourWitness, Matrix.mul_apply, Fin.sum_univ_two,
        Complex.conj_I, Complex.I_mul_I]; norm_num

end HadamardPredicates

/-! ### 3. Hadamard's Determinant Bound and Equality Characterization -/

section HadamardBound

private lemma sqrt_nat_pow_eq_rpow (n : ℕ) : Real.sqrt n ^ n = (n : ℝ) ^ ((n : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
  congr 1; ring

private lemma basisFun_det_rows {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (M : Matrix (Fin n) (Fin n) 𝕜) :
    (EuclideanSpace.basisFun (Fin n) 𝕜).toBasis.det (fun i ↦ WithLp.toLp 2 (M i)) = M.det := by
  have hmat :
      (EuclideanSpace.basisFun (Fin n) 𝕜).toBasis.toMatrix (fun i ↦ WithLp.toLp 2 (M i)) = Mᵀ := by
    ext j i; simp [Module.Basis.toMatrix_apply, EuclideanSpace.basisFun_repr]
  rw [Module.Basis.det_apply, hmat, Matrix.det_transpose]

private lemma row_norm_le_sqrt {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (M : Matrix (Fin n) (Fin n) 𝕜)
    (hM : ∀ i j, ‖M i j‖ ≤ 1) (i : Fin n) :
    ‖(WithLp.toLp 2 (M i) : EuclideanSpace 𝕜 (Fin n))‖ ≤ Real.sqrt n := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  calc
    ∑ j : Fin n, ‖M i j‖ ^ 2 ≤ ∑ _j : Fin n, (1 : ℝ) :=
      Finset.sum_le_sum fun j _ ↦ by simpa using pow_le_pow_left₀ (norm_nonneg _) (hM i j) 2
    _ = n := by simp

private lemma prod_eq_prod_of_le_of_pos {ι : Type*} [Fintype ι] {f g : ι → ℝ}
    (hf0 : ∀ i, 0 ≤ f i) (hfg : ∀ i, f i ≤ g i) (hg0 : ∀ i, 0 < g i)
    (hprod : ∏ i, f i = ∏ i, g i) : ∀ i, f i = g i := by
  classical
  intro i
  by_contra hne
  have hprod_lt : ∏ j, f j < ∏ j, g j := by
    rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ i)]
    exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (lt_of_le_of_ne (hfg i) hne)
      (Finset.prod_le_prod₀ (fun j _ ↦ hf0 j) fun j _ ↦ hfg j)
      (hf0 i) (Finset.prod_pos fun j _ ↦ hg0 j)
  exact hprod_lt.ne hprod

private theorem norm_det_le_rclike {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) 𝕜) (hM : ∀ i j, ‖M i j‖ ≤ 1) :
    ‖M.det‖ ≤ (n : ℝ) ^ ((n : ℝ) / 2) := by
  let b := EuclideanSpace.basisFun (Fin n) 𝕜
  let r : Fin n → EuclideanSpace 𝕜 (Fin n) := fun i ↦ WithLp.toLp 2 (M i)
  calc
    ‖M.det‖ = ‖b.toBasis.det r‖ := by rw [basisFun_det_rows]
    _ ≤ ∏ i, ‖r i‖ := b.norm_det_le_prod_norm r
    _ ≤ ∏ _i : Fin n, Real.sqrt n :=
        Finset.prod_le_prod₀ (fun i _ ↦ norm_nonneg _) fun i _ ↦ row_norm_le_sqrt M hM i
    _ = (n : ℝ) ^ ((n : ℝ) / 2) := by simpa using sqrt_nat_pow_eq_rpow n

private theorem norm_det_eq_iff_rclike {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) 𝕜) (hM : ∀ i j, ‖M i j‖ ≤ 1) :
    ‖M.det‖ = (n : ℝ) ^ ((n : ℝ) / 2) ↔
      (∀ i j, ‖M i j‖ = 1) ∧ M * Mᴴ = (n : 𝕜) • (1 : Matrix (Fin n) (Fin n) 𝕜) := by
  constructor
  · intro hdet_eq
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨fun i ↦ Fin.elim0 i, by ext i; exact Fin.elim0 i⟩
    · let E := EuclideanSpace 𝕜 (Fin n)
      let b : OrthonormalBasis (Fin n) 𝕜 E := EuclideanSpace.basisFun (Fin n) 𝕜
      let r : Fin n → E := fun i ↦ WithLp.toLp 2 (M i)
      have hdim : Module.finrank 𝕜 E = Fintype.card (Fin n) := by simp [E]
      let e := InnerProductSpace.gramSchmidtOrthonormalBasis hdim r
      have hdet_prod : ‖M.det‖ = ∏ i, ‖⟪e i, r i⟫_𝕜‖ := by
        have hsmul : b.toBasis.det r = b.toBasis.det e * e.toBasis.det r := by
          simpa using
            congrFun (congrArg DFunLike.coe (b.toBasis.det.eq_smul_basis_det e.toBasis)) r
        rw [← basisFun_det_rows M, hsmul, norm_mul, b.det_to_matrix_orthonormalBasis e, one_mul,
          InnerProductSpace.gramSchmidtOrthonormalBasis_det, norm_prod]
      have hinner_le : ∀ i, ‖⟪e i, r i⟫_𝕜‖ ≤ ‖r i‖ := fun i ↦ by
        simpa [e.norm_eq_one i] using norm_inner_le_norm (𝕜 := 𝕜) (e i) (r i)
      have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
      have hprod_chain : ∏ i : Fin n, ‖⟪e i, r i⟫_𝕜‖ = ∏ _i : Fin n, Real.sqrt n := by
        rw [← hdet_prod, hdet_eq, ← sqrt_nat_pow_eq_rpow n, Finset.prod_const, Finset.card_fin]
      have hinner_eq_sqrt : ∀ i, ‖⟪e i, r i⟫_𝕜‖ = Real.sqrt n :=
        prod_eq_prod_of_le_of_pos (fun i ↦ norm_nonneg _)
          (fun i ↦ (hinner_le i).trans (row_norm_le_sqrt M hM i)) (fun _ ↦ hsqrt_pos) hprod_chain
      have hrow_eq_sqrt : ∀ i, ‖r i‖ = Real.sqrt n := fun i ↦
        le_antisymm (row_norm_le_sqrt M hM i) (hinner_eq_sqrt i ▸ hinner_le i)
      have hentry_one : ∀ i j, ‖M i j‖ = 1 := fun i ↦ by
        have hsum_sq : ∑ j : Fin n, ‖M i j‖ ^ 2 = ∑ _j : Fin n, (1 : ℝ) := by
          have hsq := congrArg (· ^ 2) (hrow_eq_sqrt i)
          rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
            Real.sq_sqrt (Nat.cast_nonneg n)] at hsq
          simpa [r] using hsq
        have hsq_eq := (Finset.sum_eq_sum_iff_of_le fun j _ ↦ by
          simpa using pow_le_pow_left₀ (norm_nonneg _) (hM i j) 2).mp hsum_sq
        intro j
        nlinarith [norm_nonneg (M i j), hsq_eq j (Finset.mem_univ j)]
      have hcollinear : ∀ i, ∃ c : 𝕜, r i = c • e i := fun i ↦ by
        have he0 : e i ≠ 0 := fun h0 ↦ by have := e.norm_eq_one i; simp [h0] at this
        have hr0 : r i ≠ 0 := fun h0 ↦ by
          have := hrow_eq_sqrt i; rw [h0, norm_zero] at this; exact hsqrt_pos.ne this
        have hcs : ‖⟪e i, r i⟫_𝕜‖ = ‖e i‖ * ‖r i‖ := by
          rw [e.norm_eq_one i, one_mul, hinner_eq_sqrt i, hrow_eq_sqrt i]
        rcases (norm_inner_eq_norm_iff he0 hr0).mp hcs with ⟨c, _, hc⟩
        exact ⟨c, hc⟩
      refine ⟨hentry_one, ?_⟩
      ext i k
      rw [← inner_matrix_row_row (𝕜 := 𝕜) M M k i]
      by_cases hik : i = k
      · subst hik
        rw [inner_self_eq_norm_sq_to_K, hrow_eq_sqrt i, ← RCLike.ofReal_pow,
          Real.sq_sqrt (Nat.cast_nonneg n)]
        simp
      · rcases hcollinear i with ⟨ci, hci⟩
        rcases hcollinear k with ⟨ck, hck⟩
        change ⟪r k, r i⟫_𝕜 = ((n : 𝕜) • (1 : Matrix (Fin n) (Fin n) 𝕜)) i k
        rw [hck, hci, inner_smul_left, inner_smul_right, e.orthonormal.2 (Ne.symm hik)]
        simp [hik]
  · rintro ⟨_, hmul⟩
    have hsq_norm : ((‖M.det‖ : 𝕜) ^ 2) = (n : 𝕜) ^ n := by
      have hconj : M.det * star M.det = (‖M.det‖ : 𝕜) ^ 2 := by
        rw [RCLike.star_def, mul_comm, RCLike.conj_mul]
      have hdet_mul : (M * Mᴴ).det = M.det * star M.det := by
        rw [Matrix.det_mul, Matrix.det_conjTranspose]
      rw [← hconj, ← hdet_mul, hmul, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
    have hsq_real : ‖M.det‖ ^ 2 = (n : ℝ) ^ n :=
      RCLike.ofReal_injective (K := 𝕜) (by simpa using hsq_norm)
    have hrpow_sq : ((n : ℝ) ^ ((n : ℝ) / 2)) ^ 2 = (n : ℝ) ^ n := by
      rw [← sqrt_nat_pow_eq_rpow n, ← pow_mul, mul_comm n 2, pow_mul,
        Real.sq_sqrt (Nat.cast_nonneg n)]
    exact (sq_eq_sq₀ (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg n) _)).mp
      (hsq_real.trans hrpow_sq.symm)

/-- **Hadamard's determinant bound** (real case): if `M` is an `n × n` real matrix with
`|M i j| ≤ 1` for all `i, j`, then `|M.det| ≤ n ^ (n / 2)`. -/
theorem hadamard_det_bound {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : ∀ i j, |M i j| ≤ 1) : |M.det| ≤ (n : ℝ) ^ ((n : ℝ) / 2) :=
  norm_det_le_rclike M hM

/-- **Hadamard's determinant equality characterization** (real case): under `|M i j| ≤ 1`,
`|M.det| = n ^ (n / 2)` iff `M i j ∈ {1, -1}` for all `i, j` and `M * Mᵀ = n • 1`. -/
theorem hadamard_det_eq_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : ∀ i j, |M i j| ≤ 1) :
    |M.det| = (n : ℝ) ^ ((n : ℝ) / 2) ↔
      (∀ i j, M i j = 1 ∨ M i j = -1) ∧ M * Mᵀ = (n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  simpa only [Real.norm_eq_abs, abs_eq (zero_le_one' ℝ),
    Matrix.conjTranspose_eq_transpose_of_trivial] using norm_det_eq_iff_rclike M hM

/-- Under `|M i j| ≤ 1`, a real square matrix attains Hadamard's determinant bound iff it is a
Hadamard matrix. -/
theorem hadamard_det_eq_iff_isHadamard {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : ∀ i j, |M i j| ≤ 1) :
    |M.det| = (n : ℝ) ^ ((n : ℝ) / 2) ↔ M.IsHadamard := by
  rw [hadamard_det_eq_iff M hM, isHadamard_real_iff M, Fintype.card_fin]

/-- **Hadamard's determinant bound** (complex case): if `M` is an `n × n` complex matrix with
`‖M i j‖ ≤ 1` for all `i, j`, then `‖M.det‖ ≤ n ^ (n / 2)`. -/
theorem hadamard_det_bound_complex {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (hM : ∀ i j, ‖M i j‖ ≤ 1) : ‖M.det‖ ≤ (n : ℝ) ^ ((n : ℝ) / 2) :=
  norm_det_le_rclike M hM

/-- **Hadamard's determinant equality characterization** (complex case): under `‖M i j‖ ≤ 1`,
`‖M.det‖ = n ^ (n / 2)` iff `‖M i j‖ = 1` for all `i, j` and `M * Mᴴ = n • 1`. -/
theorem hadamard_det_eq_iff_complex {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (hM : ∀ i j, ‖M i j‖ ≤ 1) :
    ‖M.det‖ = (n : ℝ) ^ ((n : ℝ) / 2) ↔
      (∀ i j, ‖M i j‖ = 1) ∧ M * Mᴴ = (n : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) :=
  norm_det_eq_iff_rclike M hM

/-- Under `‖M i j‖ ≤ 1`, a complex square matrix attains Hadamard's determinant bound iff it is
a complex Hadamard matrix. -/
theorem hadamard_det_eq_iff_isComplexHadamard {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (hM : ∀ i j, ‖M i j‖ ≤ 1) :
    ‖M.det‖ = (n : ℝ) ^ ((n : ℝ) / 2) ↔ IsComplexHadamard M := by
  rw [hadamard_det_eq_iff_complex M hM, isComplexHadamard_iff, Fintype.card_fin]

end HadamardBound

/-! ### 4. Hadamard Equivalence, Normalization, Divisibility, and Sylvester Construction -/

section HadamardEquiv

/-- Two integer matrices are Hadamard equivalent if one is obtained from the other by permuting
and negating rows and columns. -/
def AreHadamardEquiv {m n : Type*} (H₁ H₂ : Matrix m n ℤ) : Prop :=
  ∃ (σ : m ≃ m) (τ : n ≃ n) (r : m → ℤ) (c : n → ℤ),
    (∀ i, r i = 1 ∨ r i = -1) ∧ (∀ j, c j = 1 ∨ c j = -1) ∧
      ∀ i j, H₂ i j = r i * c j * H₁ (σ i) (τ j)

/-- Definitional equality for `AreHadamardEquiv`. -/
theorem areHadamardEquiv_def {m n : Type*} (H₁ H₂ : Matrix m n ℤ) :
    AreHadamardEquiv H₁ H₂ =
      (∃ (σ : m ≃ m) (τ : n ≃ n) (r : m → ℤ) (c : n → ℤ),
        (∀ i, r i = 1 ∨ r i = -1) ∧ (∀ j, c j = 1 ∨ c j = -1) ∧
          ∀ i j, H₂ i j = r i * c j * H₁ (σ i) (τ j)) := rfl

/-- Unfolding characterization of `AreHadamardEquiv`. -/
theorem areHadamardEquiv_iff {m n : Type*} (H₁ H₂ : Matrix m n ℤ) :
    AreHadamardEquiv H₁ H₂ ↔
      ∃ (σ : m ≃ m) (τ : n ≃ n) (r : m → ℤ) (c : n → ℤ),
        (∀ i, r i = 1 ∨ r i = -1) ∧ (∀ j, c j = 1 ∨ c j = -1) ∧
          ∀ i j, H₂ i j = r i * c j * H₁ (σ i) (τ j) := Iff.rfl

private lemma sign_mul_sign {a b : ℤ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    a * b = 1 ∨ a * b = -1 := by rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp

private lemma sign_mul_self {a : ℤ} (ha : a = 1 ∨ a = -1) : a * a = 1 := by
  rcases ha with rfl | rfl <;> rfl

/-- Hadamard equivalence is reflexive. -/
@[refl, simp] theorem AreHadamardEquiv.refl {m n : Type*} (H : Matrix m n ℤ) :
    AreHadamardEquiv H H :=
  ⟨Equiv.refl m, Equiv.refl n, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ Or.inl rfl, fun _ ↦ Or.inl rfl,
    fun i j ↦ by simp⟩

/-- Hadamard equivalence is symmetric. -/
@[symm] theorem AreHadamardEquiv.symm {m n : Type*} {H₁ H₂ : Matrix m n ℤ}
    (h : AreHadamardEquiv H₁ H₂) : AreHadamardEquiv H₂ H₁ := by
  rcases h with ⟨σ, τ, r, c, hr, hc, hEq⟩
  refine ⟨σ.symm, τ.symm, fun i ↦ r (σ.symm i), fun j ↦ c (τ.symm j),
    fun i ↦ hr (σ.symm i), fun j ↦ hc (τ.symm j), fun i j ↦ ?_⟩
  have hij := hEq (σ.symm i) (τ.symm j)
  simp only [Equiv.apply_symm_apply] at hij
  calc
    H₁ i j = (r (σ.symm i) * r (σ.symm i)) * (c (τ.symm j) * c (τ.symm j)) * H₁ i j := by
        rw [sign_mul_self (hr (σ.symm i)), sign_mul_self (hc (τ.symm j)), one_mul, one_mul]
    _ = r (σ.symm i) * c (τ.symm j) * H₂ (σ.symm i) (τ.symm j) := by rw [hij]; ring

/-- Hadamard equivalence is transitive. -/
@[trans] theorem AreHadamardEquiv.trans {m n : Type*} {H₁ H₂ H₃ : Matrix m n ℤ}
    (h₁₂ : AreHadamardEquiv H₁ H₂) (h₂₃ : AreHadamardEquiv H₂ H₃) :
    AreHadamardEquiv H₁ H₃ := by
  rcases h₁₂ with ⟨σ₁, τ₁, r₁, c₁, hr₁, hc₁, hEq₁⟩
  rcases h₂₃ with ⟨σ₂, τ₂, r₂, c₂, hr₂, hc₂, hEq₂⟩
  refine ⟨σ₂.trans σ₁, τ₂.trans τ₁, fun i ↦ r₂ i * r₁ (σ₂ i), fun j ↦ c₂ j * c₁ (τ₂ j),
    fun i ↦ sign_mul_sign (hr₂ i) (hr₁ (σ₂ i)),
    fun j ↦ sign_mul_sign (hc₂ j) (hc₁ (τ₂ j)), fun i j ↦ ?_⟩
  rw [hEq₂ i j, hEq₁ (σ₂ i) (τ₂ j)]; simp only [Equiv.trans_apply]; ring

private theorem areHadamardEquiv_isHadamard_mp {n : Type*} [Fintype n] [DecidableEq n]
    {H₁ H₂ : Matrix n n ℤ} (h : AreHadamardEquiv H₁ H₂) (h₁ : H₁.IsHadamard) :
    H₂.IsHadamard := by
  have hs₁ : IsSignMatrix H₁ := (isHadamard_int_iff H₁).mp h₁ |>.1
  have hmul₁ : H₁ * H₁ᵀ = (Fintype.card n : ℤ) • (1 : Matrix n n ℤ) :=
    (isHadamard_int_iff H₁).mp h₁ |>.2
  rcases h with ⟨σ, τ, r, c, hr, hc, hEq⟩
  refine (isHadamard_int_iff H₂).mpr ⟨fun i j ↦ ?_, ?_⟩
  · rw [hEq i j]; exact sign_mul_sign (sign_mul_sign (hr i) (hc j)) (hs₁ (σ i) (τ j))
  · ext i k
    have hsum :
        (H₂ * H₂ᵀ) i k = r i * r k * ∑ j : n, H₁ (σ i) (τ j) * H₁ (σ k) (τ j) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, hEq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      calc
        (r i * c j * H₁ (σ i) (τ j)) * (r k * c j * H₁ (σ k) (τ j)) =
            r i * r k * (c j * c j) * (H₁ (σ i) (τ j) * H₁ (σ k) (τ j)) := by ring
        _ = r i * r k * (H₁ (σ i) (τ j) * H₁ (σ k) (τ j)) := by
            rw [sign_mul_self (hc j), mul_one]
    rw [hsum, Equiv.sum_comp τ fun j' ↦ H₁ (σ i) j' * H₁ (σ k) j']
    have hentry := congrFun (congrFun hmul₁ (σ i)) (σ k)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero] at hentry ⊢
    rw [hentry]
    by_cases hik : i = k
    · subst hik; simp [sign_mul_self (hr i)]
    · simp [hik]

/-- Hadamard equivalence preserves the Hadamard matrix property. -/
theorem AreHadamardEquiv.isHadamard_iff {n : Type*} [Fintype n] [DecidableEq n]
    {H₁ H₂ : Matrix n n ℤ} (h : AreHadamardEquiv H₁ H₂) : H₁.IsHadamard ↔ H₂.IsHadamard :=
  ⟨areHadamardEquiv_isHadamard_mp h, areHadamardEquiv_isHadamard_mp h.symm⟩

/-- Every Hadamard matrix of order `n ≥ 1` is Hadamard-equivalent to a normalized Hadamard matrix
whose first row and first column consist entirely of `1`s. -/
theorem exists_normalized_hadamardEquiv {n : ℕ} (hn : 1 ≤ n)
    (H : Matrix (Fin n) (Fin n) ℤ) (hH : H.IsHadamard) :
    ∃ H' : Matrix (Fin n) (Fin n) ℤ,
      AreHadamardEquiv H H' ∧ (∀ j, H' ⟨0, hn⟩ j = 1) ∧ (∀ i, H' i ⟨0, hn⟩ = 1) := by
  have hsign : IsSignMatrix H := (isHadamard_int_iff H).mp hH |>.1
  let z : Fin n := ⟨0, hn⟩
  let r : Fin n → ℤ := fun i ↦ H z z * H i z
  let c : Fin n → ℤ := fun j ↦ H z j
  let H' : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j ↦ r i * c j * H i j
  refine ⟨H', ⟨Equiv.refl _, Equiv.refl _, r, c,
      fun i ↦ sign_mul_sign (hsign z z) (hsign i z), fun j ↦ hsign z j,
      fun i j ↦ rfl⟩, fun j ↦ ?_, fun i ↦ ?_⟩
  · simp only [H', Matrix.of_apply, r, c]
    calc H z z * H z z * H z j * H z j = (H z z * H z z) * (H z j * H z j) := by ring
      _ = 1 := by rw [sign_mul_self (hsign z z), sign_mul_self (hsign z j), mul_one]
  · simp only [H', Matrix.of_apply, r, c]
    calc H z z * H i z * H z z * H i z = (H z z * H z z) * (H i z * H i z) := by ring
      _ = 1 := by rw [sign_mul_self (hsign z z), sign_mul_self (hsign i z), mul_one]

/-- Every integer Hadamard matrix of order `n` satisfies `n = 0`, `n = 1`, `n = 2`, or `4 ∣ n`. -/
theorem hadamard_order_dvd_four_or_le_two {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (hH : H.IsHadamard) : n = 0 ∨ n = 1 ∨ n = 2 ∨ 4 ∣ n := by
  by_cases h2 : 2 < n
  · right; right; right
    simpa only [Fintype.card_fin] using hH.four_dvd_card (by simpa only [Fintype.card_fin] using h2)
  · omega

end HadamardEquiv

/-! ### 5. Kronecker and Sylvester Constructions -/

section Sylvester

/-- The reindexed Kronecker product of two integer Hadamard matrices of orders `a` and `b` is
an integer Hadamard matrix of order `a * b`. -/
theorem isHadamard_kronecker_fin {a b : ℕ} {A : Matrix (Fin a) (Fin a) ℤ}
    {B : Matrix (Fin b) (Fin b) ℤ} (hA : A.IsHadamard) (hB : B.IsHadamard) :
    (Matrix.reindex finProdFinEquiv finProdFinEquiv (A ⊗ₖ B)).IsHadamard :=
  (hA.kronecker hB).reindex finProdFinEquiv finProdFinEquiv

/-- The `2 × 2` Sylvester generator matrix `[[1, 1], [1, -1]]`. -/
def sylvesterBase : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ if i.1 = 1 ∧ j.1 = 1 then -1 else 1

/-- Definitional equality for `sylvesterBase`. -/
theorem sylvesterBase_def :
    sylvesterBase = Matrix.of fun i j ↦ if i.1 = 1 ∧ j.1 = 1 then -1 else 1 := rfl

/-- Entry evaluation for `sylvesterBase`. -/
@[simp] theorem sylvesterBase_apply (i j : Fin 2) :
    sylvesterBase i j = if i.1 = 1 ∧ j.1 = 1 then -1 else 1 := rfl

/-- Every entry of `sylvesterBase` is `1` or `-1`. -/
theorem isSignMatrix_sylvesterBase : IsSignMatrix sylvesterBase := by
  intro i j; fin_cases i <;> fin_cases j <;> simp

/-- `sylvesterBase` is an integer Hadamard matrix of order `2`. -/
theorem isHadamard_sylvesterBase : sylvesterBase.IsHadamard := by
  rw [isHadamard_int_iff]
  refine ⟨isSignMatrix_sylvesterBase, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, sylvesterBase_apply]

/-- The Sylvester Hadamard matrix of order `2 ^ k` over `ℤ`, defined inductively by
`sylvesterMatrix 0 = [[1]]` and `sylvesterMatrix (k + 1) = sylvesterMatrix k ⊗ sylvesterBase`
reindexed along `finProdFinEquiv`. -/
def sylvesterMatrix : (k : ℕ) → Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℤ
  | 0 => Matrix.of fun _ _ ↦ 1
  | k + 1 => Matrix.reindex finProdFinEquiv finProdFinEquiv (sylvesterMatrix k ⊗ₖ sylvesterBase)

/-- Base case of `sylvesterMatrix`: the `1 × 1` all-ones matrix. -/
@[simp] theorem sylvesterMatrix_zero :
    sylvesterMatrix 0 = Matrix.of fun (_ _ : Fin 1) ↦ (1 : ℤ) := rfl

/-- Inductive step of `sylvesterMatrix`. -/
theorem sylvesterMatrix_succ (k : ℕ) :
    sylvesterMatrix (k + 1) =
      Matrix.reindex finProdFinEquiv finProdFinEquiv (sylvesterMatrix k ⊗ₖ sylvesterBase) := rfl

/-- Entry evaluation for `sylvesterMatrix 0`. -/
@[simp] theorem sylvesterMatrix_zero_apply (i j : Fin 1) : sylvesterMatrix 0 i j = 1 := rfl

/-- Entry evaluation for `sylvesterMatrix (k + 1)`. -/
theorem sylvesterMatrix_succ_apply (k : ℕ) (i j : Fin (2 ^ (k + 1))) :
    sylvesterMatrix (k + 1) i j =
      sylvesterMatrix k (finProdFinEquiv.symm (i : Fin (2 ^ k * 2))).1
        (finProdFinEquiv.symm (j : Fin (2 ^ k * 2))).1 *
      sylvesterBase (finProdFinEquiv.symm (i : Fin (2 ^ k * 2))).2
        (finProdFinEquiv.symm (j : Fin (2 ^ k * 2))).2 := rfl

/-- Every Sylvester matrix `sylvesterMatrix k` is an integer Hadamard matrix of order `2 ^ k`. -/
theorem isHadamard_sylvesterMatrix (k : ℕ) : (sylvesterMatrix k).IsHadamard := by
  induction k with
  | zero =>
    rw [isHadamard_int_iff]
    refine ⟨fun _ _ ↦ Or.inl rfl, ?_⟩
    ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
  | succ k ih =>
    rw [sylvesterMatrix_succ]
    exact isHadamard_kronecker_fin ih isHadamard_sylvesterBase

/-- Every integer Hadamard matrix of order `n` attains Hadamard's determinant bound over `ℝ`. -/
theorem abs_det_hadamard_int {n : ℕ} {H : Matrix (Fin n) (Fin n) ℤ} (hH : H.IsHadamard) :
    |(H.map (Int.cast : ℤ → ℝ)).det| = (n : ℝ) ^ ((n : ℝ) / 2) := by
  have hsign : IsSignMatrix H := (isHadamard_int_iff H).mp hH |>.1
  have hle : ∀ i j, |(H.map (Int.cast : ℤ → ℝ)) i j| ≤ 1 := fun i j ↦ by
    simpa [Matrix.map_apply] using
      (show ((|H i j| : ℤ) : ℝ) ≤ 1 by exact_mod_cast (hsign.abs_eq_one i j).le)
  exact (hadamard_det_eq_iff_isHadamard _ hle).mpr ((isHadamard_map_int_real_iff H).mpr hH)

/-- Concrete witness at order `4`: `sylvesterMatrix 2` is an integer Hadamard matrix. -/
theorem isHadamard_sylvesterMatrix_two : (sylvesterMatrix 2).IsHadamard :=
  isHadamard_sylvesterMatrix 2

/-- Equality attainment witness at order `4`: `sylvesterMatrix 2` attains Hadamard's determinant
bound `4 ^ (4 / 2) = 16`. -/
theorem abs_det_sylvesterMatrix_two :
    |((sylvesterMatrix 2).map (Int.cast : ℤ → ℝ)).det| = (4 : ℝ) ^ ((4 : ℝ) / 2) := by
  simpa using abs_det_hadamard_int isHadamard_sylvesterMatrix_two

/-- Strict inequality witness at order `4`: the identity matrix `1` has entries bounded by `1` in
absolute value and strictly smaller determinant magnitude than Hadamard's bound `4 ^ (4 / 2)`. -/
theorem abs_det_one_lt_hadamard_bound :
    |(1 : Matrix (Fin 4) (Fin 4) ℝ).det| < (4 : ℝ) ^ ((4 : ℝ) / 2) := by
  have hrhs : (4 : ℝ) ^ ((4 : ℝ) / 2) = 16 := by
    rw [show (4 : ℝ) / 2 = (2 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
  rw [Matrix.det_one, abs_one, hrhs]; norm_num

end Sylvester

end Papers.arxiv_2610_27175
