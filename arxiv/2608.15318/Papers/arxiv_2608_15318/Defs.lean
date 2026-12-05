module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanjit Singh Mehat, "A proper Euler magic
   matrix of order 6", arXiv:2608.15318 (v1), https://arxiv.org/abs/2608.15318. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Multiset.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Euler Magic Matrices: Definitions and Structural Properties

Formalizes the core definitions and general structural results from Sanjit Singh Mehat,
*A proper Euler magic matrix of order 6* (`arXiv:2608.15318v1`):

## Main declarations

- `IsEulerMagic`: an integer `n × n` matrix (`n ≥ 1`) with `M * Mᵀ = γ • 1` (`γ ≠ 0`) whose main
  diagonal and anti-diagonal of squares both sum to `γ`.
- `IsProper`: injectivity of the squared entries of an integer matrix.
- `IsEulerMagic.row_sq_sum`, `IsEulerMagic.col_sq_sum`, `IsEulerMagic.entrySq_isMagicSquare`:
  every proper Euler magic matrix induces a magic square of `n²` pairwise distinct squares.
- `det_sq_of_mul_transpose`, `IsEulerMagic.det_sq`: `(det M) ^ 2 = γ ^ n`.
- `IsGoodPerm`, `isEulerMagic_submatrix_iff`, `isEulerMagic_submatrix_of_goodPerm`,
  `exists_conj_revPerm_iff_fixedPointFree_involution`: row/column permutation decomposition of
  the Euler magic system and characterization via fixed-point-free involutions for even `n`.

## Source correspondence

- `order6_euler_magic.tex`: Definition (`def:emm`), Remark (determinant and primitivity),
  Section (`sec:method`), and Section (relation to magic squares of squares).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_15318

open Matrix

/-- An integer `n × n` matrix `M` (`n ≥ 1`) is an *Euler magic matrix* with constant `γ ≠ 0` if
`M * Mᵀ = γ • 1` and the squared entries along both main diagonals sum to `γ`. -/
structure IsEulerMagic {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (γ : ℤ) : Prop where
  /-- The order `n` is at least `1`. -/
  order_pos : 0 < n
  /-- The magic constant `γ` is nonzero. -/
  constant_ne_zero : γ ≠ 0
  /-- Row orthogonality and constant row norm: `M * Mᵀ = γ • 1`. -/
  mul_transpose : M * Mᵀ = γ • (1 : Matrix (Fin n) (Fin n) ℤ)
  /-- The squared entries along the main diagonal sum to `γ`. -/
  diag_sq_sum : ∑ i : Fin n, (M i i) ^ 2 = γ
  /-- The squared entries along the anti-diagonal sum to `γ`. -/
  antiDiag_sq_sum : ∑ i : Fin n, (M i (Fin.rev i)) ^ 2 = γ

/-- An integer `n × n` matrix is *proper* if the squares of its `n²` entries are pairwise
distinct. -/
def IsProper {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  Function.Injective (fun p : Fin n × Fin n ↦ (M p.1 p.2) ^ 2)

/-- Definitional unfolding of `IsProper`. -/
theorem isProper_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    IsProper M ↔ Function.Injective (fun p : Fin n × Fin n ↦ (M p.1 p.2) ^ 2) := by
  unfold IsProper
  rfl

/-- Over `ℤ`, an integer matrix is proper if and only if the absolute values of its entries are
pairwise distinct. -/
theorem isProper_iff_injective_natAbs {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    IsProper M ↔ Function.Injective (fun p : Fin n × Fin n ↦ (M p.1 p.2).natAbs) := by
  rw [isProper_def]
  constructor
  · intro h p q hpq
    apply h
    have hsq : ((M p.1 p.2).natAbs : ℤ) ^ 2 = ((M q.1 q.2).natAbs : ℤ) ^ 2 := by
      exact_mod_cast congrArg (· ^ 2) hpq
    simpa [Int.natAbs_sq] using hsq
  · intro h p q hpq
    apply h
    have hsqZ : ((M p.1 p.2).natAbs : ℤ) ^ 2 = ((M q.1 q.2).natAbs : ℤ) ^ 2 := by
      simpa [Int.natAbs_sq] using hpq
    have hsqN : (M p.1 p.2).natAbs ^ 2 = (M q.1 q.2).natAbs ^ 2 := by
      exact_mod_cast hsqZ
    exact Nat.pow_left_injective two_ne_zero hsqN

/-- The entrywise square of an integer matrix. -/
def entrySq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j ↦ (M i j) ^ 2

/-- Definitional equation for `entrySq`. -/
theorem entrySq_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    entrySq M = fun i j ↦ (M i j) ^ 2 := by
  unfold entrySq
  rfl

@[simp]
theorem entrySq_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) :
    entrySq M i j = (M i j) ^ 2 := by
  unfold entrySq
  rfl

/-- A square integer matrix `S` is a *magic square* with magic sum `γ` if every row sum, every
column sum, the main diagonal sum, and the anti-diagonal sum all equal `γ`. -/
structure IsMagicSquare {n : ℕ} (S : Matrix (Fin n) (Fin n) ℤ) (γ : ℤ) : Prop where
  /-- Every row sums to `γ`. -/
  row_sum : ∀ i : Fin n, ∑ j : Fin n, S i j = γ
  /-- Every column sums to `γ`. -/
  col_sum : ∀ j : Fin n, ∑ i : Fin n, S i j = γ
  /-- The main diagonal sums to `γ`. -/
  diag_sum : ∑ i : Fin n, S i i = γ
  /-- The anti-diagonal sums to `γ`. -/
  antiDiag_sum : ∑ i : Fin n, S i (Fin.rev i) = γ

/-- An integer matrix is *primitive* if the greatest common divisor of all its entries is `1`. -/
def IsPrimitive {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  (Finset.univ.gcd fun p : Fin n × Fin n ↦ (M p.1 p.2).natAbs) = 1

/-- Definitional unfolding of `IsPrimitive`. -/
theorem isPrimitive_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    IsPrimitive M ↔ (Finset.univ.gcd fun p : Fin n × Fin n ↦ (M p.1 p.2).natAbs) = 1 := by
  unfold IsPrimitive
  rfl

/-- If every natural number dividing all entries of `M` divides `1`, then `M` is primitive. -/
theorem isPrimitive_of_dvd_all {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (h : ∀ d : ℕ, (∀ i j : Fin n, (d : ℤ) ∣ M i j) → d ∣ 1) : IsPrimitive M := by
  rw [isPrimitive_def]
  apply Nat.dvd_one.mp
  apply h
  intro i j
  have hdvd : (Finset.univ.gcd fun p : Fin n × Fin n ↦ (M p.1 p.2).natAbs) ∣
      (M i j).natAbs :=
    Finset.gcd_dvd (Finset.mem_univ (i, j))
  exact Int.ofNat_dvd_left.mpr hdvd

/-- The multiset of entrywise absolute values of an integer matrix. -/
def absMultiset {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) : Multiset ℕ :=
  Finset.univ.val.map fun p : Fin n × Fin n ↦ (M p.1 p.2).natAbs

/-- Definitional equation for `absMultiset`. -/
theorem absMultiset_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    absMultiset M = Finset.univ.val.map fun p : Fin n × Fin n ↦ (M p.1 p.2).natAbs := by
  unfold absMultiset
  rfl

/-- Permuting rows and columns of `M` preserves the multiset of entrywise absolute values. -/
theorem absMultiset_submatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (σ τ : Equiv.Perm (Fin n)) :
    absMultiset (M.submatrix σ τ) = absMultiset M := by
  rw [absMultiset_def, absMultiset_def]
  let e : (Fin n × Fin n) ≃ (Fin n × Fin n) := Equiv.prodCongr σ τ
  have hmap : Finset.univ.val.map e = Finset.univ.val := by
    simp
  calc
    Finset.univ.val.map (fun p : Fin n × Fin n ↦ (M (σ p.1) (τ p.2)).natAbs)
        = (Finset.univ.val.map e).map (fun p : Fin n × Fin n ↦ (M p.1 p.2).natAbs) := by
            rw [Multiset.map_map]; rfl
    _ = Finset.univ.val.map (fun p : Fin n × Fin n ↦ (M p.1 p.2).natAbs) := by
          rw [hmap]

/-- Signing entries and permuting rows and columns of `M` preserves the multiset of entrywise
absolute values. -/
theorem absMultiset_signed_submatrix {n : ℕ} (M M' : Matrix (Fin n) (Fin n) ℤ)
    (σ τ : Equiv.Perm (Fin n)) (ε : Fin n → Fin n → ℤ)
    (hε : ∀ i j, ε i j = 1 ∨ ε i j = -1)
    (hM' : ∀ i j, M' i j = ε i j * M (σ i) (τ j)) :
    absMultiset M' = absMultiset M := by
  have heq : absMultiset M' = absMultiset (M.submatrix σ τ) := by
    rw [absMultiset_def, absMultiset_def]
    congr 1
    ext ⟨i, j⟩
    rw [hM', submatrix_apply, Int.natAbs_mul]
    rcases hε i j with h1 | h2
    · simp [h1]
    · simp [h2]
  rw [heq, absMultiset_submatrix]

/-- Every Euler magic matrix has strictly positive constant `γ`. -/
theorem IsEulerMagic.constant_pos {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} {γ : ℤ}
    (hM : IsEulerMagic M γ) : 0 < γ := by
  have hnonneg : 0 ≤ ∑ i : Fin n, (M i i) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg (M i i)
  rw [hM.diag_sq_sum] at hnonneg
  exact lt_of_le_of_ne hnonneg (Ne.symm hM.constant_ne_zero)

/-- Every row of an Euler magic matrix has squared norm `γ`. -/
theorem IsEulerMagic.row_sq_sum {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} {γ : ℤ}
    (hM : IsEulerMagic M γ) (i : Fin n) :
    ∑ j : Fin n, (M i j) ^ 2 = γ := by
  have h := congrFun (congrFun hM.mul_transpose i) i
  simpa [Matrix.mul_apply, sq] using h

/-- Distinct rows of an Euler magic matrix are orthogonal. -/
theorem IsEulerMagic.row_orthogonal {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} {γ : ℤ}
    (hM : IsEulerMagic M γ) {i k : Fin n} (hik : i ≠ k) :
    ∑ j : Fin n, M i j * M k j = 0 := by
  have h := congrFun (congrFun hM.mul_transpose i) k
  simpa [Matrix.mul_apply, Matrix.one_apply, hik] using h

/-- Over `ℤ`, `M * Mᵀ = γ • 1` with `γ ≠ 0` implies two-sided orthogonality `Mᵀ * M = γ • 1`. -/
theorem transpose_mul_eq_smul_one_of_mul_transpose {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    {γ : ℤ} (hγ : γ ≠ 0) (hM : M * Mᵀ = γ • (1 : Matrix (Fin n) (Fin n) ℤ)) :
    Mᵀ * M = γ • (1 : Matrix (Fin n) (Fin n) ℤ) := by
  let MQ : Matrix (Fin n) (Fin n) ℚ := M.map Int.cast
  let γQ : ℚ := (γ : ℚ)
  have hγQ : γQ ≠ 0 := Int.cast_ne_zero.mpr hγ
  have hMQ : MQ * MQᵀ = γQ • (1 : Matrix (Fin n) (Fin n) ℚ) := by
    ext i j
    have hij := congrArg (Int.cast (R := ℚ)) (congrFun (congrFun hM i) j)
    simpa [MQ, γQ, Matrix.mul_apply, Matrix.one_apply] using hij
  have hright : MQ * (γQ⁻¹ • MQᵀ) = 1 := by
    rw [Matrix.mul_smul, hMQ, smul_smul, inv_mul_cancel₀ hγQ, one_smul]
  have hleft : (γQ⁻¹ • MQᵀ) * MQ = 1 :=
    mul_eq_one_comm.mp hright
  have hMQ' : MQᵀ * MQ = γQ • (1 : Matrix (Fin n) (Fin n) ℚ) := by
    have h1 := congrArg (γQ • ·) hleft
    rw [Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hγQ, one_smul] at h1
    exact h1
  ext i j
  apply Int.cast_injective (α := ℚ)
  have hij := congrFun (congrFun hMQ' i) j
  simpa [MQ, γQ, Matrix.mul_apply, Matrix.one_apply] using hij

/-- Every Euler magic matrix satisfies `Mᵀ * M = γ • 1`. -/
theorem IsEulerMagic.transpose_mul {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} {γ : ℤ}
    (hM : IsEulerMagic M γ) :
    Mᵀ * M = γ • (1 : Matrix (Fin n) (Fin n) ℤ) :=
  transpose_mul_eq_smul_one_of_mul_transpose M hM.constant_ne_zero hM.mul_transpose

/-- Every column of an Euler magic matrix has squared norm `γ`. -/
theorem IsEulerMagic.col_sq_sum {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} {γ : ℤ}
    (hM : IsEulerMagic M γ) (j : Fin n) :
    ∑ i : Fin n, (M i j) ^ 2 = γ := by
  have h := congrFun (congrFun hM.transpose_mul j) j
  simpa [Matrix.mul_apply, sq] using h

/-- Distinct columns of an Euler magic matrix are orthogonal. -/
theorem IsEulerMagic.col_orthogonal {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} {γ : ℤ}
    (hM : IsEulerMagic M γ) {j l : Fin n} (hjl : j ≠ l) :
    ∑ i : Fin n, M i j * M i l = 0 := by
  have h := congrFun (congrFun hM.transpose_mul j) l
  simpa [Matrix.mul_apply, Matrix.one_apply, hjl] using h

/-- The entrywise square of an Euler magic matrix is a magic square with magic sum `γ`. -/
theorem IsEulerMagic.entrySq_isMagicSquare {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} {γ : ℤ}
    (hM : IsEulerMagic M γ) :
    IsMagicSquare (entrySq M) γ where
  row_sum := hM.row_sq_sum
  col_sum := hM.col_sq_sum
  diag_sum := hM.diag_sq_sum
  antiDiag_sum := hM.antiDiag_sq_sum

/-- If `M` is proper, the `n²` entries of its entrywise square are pairwise distinct. -/
theorem IsProper.entrySq_injective {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} (hP : IsProper M) :
    Function.Injective (fun p : Fin n × Fin n ↦ entrySq M p.1 p.2) := by
  intro p q hpq
  apply hP
  simpa [entrySq_apply] using hpq

/-- Any `n × n` matrix satisfying `M * Mᵀ = γ • 1` obeys `(det M) ^ 2 = γ ^ n`. -/
theorem det_sq_of_mul_transpose {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (γ : ℤ)
    (hM : M * Mᵀ = γ • (1 : Matrix (Fin n) (Fin n) ℤ)) :
    M.det ^ 2 = γ ^ n := by
  have hdet := congrArg Matrix.det hM
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, Matrix.det_one,
    Fintype.card_fin] at hdet
  simpa [sq] using hdet

/-- Every Euler magic matrix of order `n` with constant `γ` satisfies `(det M) ^ 2 = γ ^ n`. -/
theorem IsEulerMagic.det_sq {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} {γ : ℤ}
    (hM : IsEulerMagic M γ) :
    M.det ^ 2 = γ ^ n :=
  det_sq_of_mul_transpose M γ hM.mul_transpose

/-- A permutation `ρ` of `Fin n` is *good* for `M` (with respect to `γ`) if the entries
`M r (ρ r)` have squared sum equal to `γ`. -/
def IsGoodPerm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (γ : ℤ)
    (ρ : Equiv.Perm (Fin n)) : Prop :=
  ∑ r : Fin n, (M r (ρ r)) ^ 2 = γ

/-- Definitional unfolding of `IsGoodPerm`. -/
theorem isGoodPerm_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (γ : ℤ)
    (ρ : Equiv.Perm (Fin n)) :
    IsGoodPerm M γ ρ ↔ ∑ r : Fin n, (M r (ρ r)) ^ 2 = γ := by
  unfold IsGoodPerm
  rfl

/-- Independent row and column permutations preserve `M * Mᵀ` up to simultaneous relabelling. -/
theorem submatrix_mul_transpose {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (σ τ : Equiv.Perm (Fin n)) :
    (M.submatrix σ τ) * (M.submatrix σ τ)ᵀ = (M * Mᵀ).submatrix σ σ := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp τ fun k ↦ M (σ i) k * M (σ j) k

/-- `M * Mᵀ = γ • 1` is invariant under independent row and column permutations. -/
theorem submatrix_mul_transpose_eq_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (γ : ℤ)
    (σ τ : Equiv.Perm (Fin n)) :
    (M.submatrix σ τ) * (M.submatrix σ τ)ᵀ = γ • (1 : Matrix (Fin n) (Fin n) ℤ) ↔
      M * Mᵀ = γ • (1 : Matrix (Fin n) (Fin n) ℤ) := by
  rw [submatrix_mul_transpose]
  constructor
  · intro h
    ext i j
    have hij := congrFun (congrFun h (σ.symm i)) (σ.symm j)
    simpa [Matrix.submatrix_apply, Matrix.one_apply, σ.symm.injective.eq_iff] using hij
  · intro h
    rw [h]
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero, σ.injective.eq_iff]

/-- The main diagonal squared sum of `M.submatrix σ τ` equals the squared sum along `τ * σ⁻¹`. -/
theorem submatrix_diag_sq_sum {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (σ τ : Equiv.Perm (Fin n)) :
    ∑ i : Fin n, (M.submatrix σ τ i i) ^ 2 = ∑ r : Fin n, (M r ((τ * σ⁻¹) r)) ^ 2 := by
  simpa [Matrix.submatrix_apply, Equiv.Perm.mul_apply] using
    (Equiv.sum_comp σ.symm fun i : Fin n ↦ (M (σ i) (τ i)) ^ 2).symm

/-- The anti-diagonal squared sum of `M.submatrix σ τ` equals the squared sum along
`τ * Fin.revPerm * σ⁻¹`. -/
theorem submatrix_antiDiag_sq_sum {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (σ τ : Equiv.Perm (Fin n)) :
    ∑ i : Fin n, (M.submatrix σ τ i (Fin.rev i)) ^ 2 =
      ∑ r : Fin n, (M r ((τ * (Fin.revPerm : Equiv.Perm (Fin n)) * σ⁻¹) r)) ^ 2 := by
  simpa [Matrix.submatrix_apply, Equiv.Perm.mul_apply, Fin.revPerm_apply] using
    (Equiv.sum_comp σ.symm fun i : Fin n ↦ (M (σ i) (τ (Fin.rev i))) ^ 2).symm

/-- Given `M * Mᵀ = γ • 1` (`n ≥ 1`, `γ ≠ 0`), the row/column permutation `M.submatrix σ τ` is
Euler magic with constant `γ` if and only if both `τ * σ⁻¹` and `τ * Fin.revPerm * σ⁻¹` are good
permutations for `M`. -/
theorem isEulerMagic_submatrix_iff {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} {γ : ℤ}
    (hn : 0 < n) (hγ : γ ≠ 0) (hM : M * Mᵀ = γ • (1 : Matrix (Fin n) (Fin n) ℤ))
    (σ τ : Equiv.Perm (Fin n)) :
    IsEulerMagic (M.submatrix σ τ) γ ↔
      IsGoodPerm M γ (τ * σ⁻¹) ∧
        IsGoodPerm M γ (τ * (Fin.revPerm : Equiv.Perm (Fin n)) * σ⁻¹) := by
  constructor
  · intro h
    exact ⟨by rw [isGoodPerm_def, ← submatrix_diag_sq_sum]; exact h.diag_sq_sum,
      by rw [isGoodPerm_def, ← submatrix_antiDiag_sq_sum]; exact h.antiDiag_sq_sum⟩
  · rintro ⟨h1, h2⟩
    exact
      { order_pos := hn
        constant_ne_zero := hγ
        mul_transpose := (submatrix_mul_transpose_eq_iff M γ σ τ).mpr hM
        diag_sq_sum := by rw [submatrix_diag_sq_sum]; exact h1
        antiDiag_sq_sum := by rw [submatrix_antiDiag_sq_sum]; exact h2 }

/-- Properness is invariant under independent row and column permutations. -/
theorem isProper_submatrix_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (σ τ : Equiv.Perm (Fin n)) :
    IsProper (M.submatrix σ τ) ↔ IsProper M := by
  rw [isProper_def, isProper_def]
  let e : (Fin n × Fin n) ≃ (Fin n × Fin n) := Equiv.prodCongr σ τ
  constructor
  · intro h p q hpq
    have h' := h (a₁ := e.symm p) (a₂ := e.symm q)
      (by simpa [e, Matrix.submatrix_apply] using hpq)
    exact e.symm.injective h'
  · intro h p q hpq
    exact e.injective (h (a₁ := e p) (a₂ := e q) hpq)

/-- Simultaneous conjugation (`τ = σ`) leaves the main diagonal squared sum unchanged. -/
theorem submatrix_conj_diag_sq_sum {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (σ : Equiv.Perm (Fin n)) :
    ∑ i : Fin n, (M.submatrix σ σ i i) ^ 2 = ∑ i : Fin n, (M i i) ^ 2 := by
  rw [submatrix_diag_sq_sum, mul_inv_cancel]
  simp

/-- Conversely, given two good permutations `ρ₁, ρ₂` with `ρ₁⁻¹ * ρ₂ = σ * Fin.revPerm * σ⁻¹`,
choosing `τ = ρ₁ * σ` yields an Euler magic rearrangement `M.submatrix σ τ`. -/
theorem isEulerMagic_submatrix_of_goodPerm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} {γ : ℤ}
    (hn : 0 < n) (hγ : γ ≠ 0) (hM : M * Mᵀ = γ • (1 : Matrix (Fin n) (Fin n) ℤ))
    {ρ₁ ρ₂ σ : Equiv.Perm (Fin n)} (h1 : IsGoodPerm M γ ρ₁) (h2 : IsGoodPerm M γ ρ₂)
    (hconj : ρ₁⁻¹ * ρ₂ = σ * (Fin.revPerm : Equiv.Perm (Fin n)) * σ⁻¹) :
    IsEulerMagic (M.submatrix (σ : Fin n → Fin n) ((ρ₁ * σ : Equiv.Perm (Fin n)) : Fin n → Fin n))
      γ := by
  rw [isEulerMagic_submatrix_iff hn hγ hM σ (ρ₁ * σ)]
  refine ⟨?_, ?_⟩
  · simpa [mul_assoc] using h1
  · have hperm : ρ₁ * σ * (Fin.revPerm : Equiv.Perm (Fin n)) * σ⁻¹ = ρ₂ := by
      calc
        ρ₁ * σ * (Fin.revPerm : Equiv.Perm (Fin n)) * σ⁻¹ =
            ρ₁ * (σ * (Fin.revPerm : Equiv.Perm (Fin n)) * σ⁻¹) := by group
        _ = ρ₁ * (ρ₁⁻¹ * ρ₂) := by rw [hconj]
        _ = ρ₂ := by group
    simpa [hperm] using h2

private lemma revPerm_mul_revPerm (n : ℕ) :
    (Fin.revPerm : Equiv.Perm (Fin n)) * Fin.revPerm = 1 := by
  ext x
  simp

private lemma revPerm_ne_self_of_even {n : ℕ} (hn : Even n) (x : Fin n) :
    Fin.revPerm x ≠ x := by
  intro h
  have hval : n - (x.val + 1) = x.val := by
    simpa [Fin.revPerm_apply] using congrArg Fin.val h
  have hx : x.val < n := x.isLt
  obtain ⟨k, rfl⟩ := hn
  omega

private lemma cycleType_eq_replicate_two_of_involution {n : ℕ} {π : Equiv.Perm (Fin n)}
    (hinv : π * π = 1) (hfree : ∀ x : Fin n, π x ≠ x) :
    π.cycleType = Multiset.replicate (n / 2) 2 := by
  by_cases hn0 : n = 0
  · subst hn0
    have hπ : π = 1 := Subsingleton.elim _ _
    simp [hπ]
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn0
    have hne1 : π ≠ 1 := by
      intro h1
      exact hfree ⟨0, hpos⟩ (by simp [h1])
    have hsq : π ^ 2 = 1 := by simpa [sq] using hinv
    have hord : orderOf π = 2 :=
      orderOf_eq_prime hsq hne1
    obtain ⟨m, hm⟩ := Equiv.Perm.cycleType_prime_order (hord ▸ Nat.prime_two)
    rw [hord] at hm
    have hsupp : π.support = Finset.univ := by
      ext x
      simp [Equiv.Perm.mem_support, hfree x]
    have hsum : π.cycleType.sum = n := by
      rw [Equiv.Perm.sum_cycleType, hsupp, Finset.card_univ, Fintype.card_fin]
    rw [hm, Multiset.sum_replicate, smul_eq_mul] at hsum
    have hm_eq : m + 1 = n / 2 := by omega
    rw [hm, hm_eq]

/-- For even `n`, a permutation `π` of `Fin n` is conjugate to `Fin.revPerm` if and only if `π`
is a fixed-point-free involution. -/
theorem exists_conj_revPerm_iff_fixedPointFree_involution {n : ℕ} (hn : Even n)
    (π : Equiv.Perm (Fin n)) :
    (∃ σ : Equiv.Perm (Fin n), π = σ * (Fin.revPerm : Equiv.Perm (Fin n)) * σ⁻¹) ↔
      π * π = 1 ∧ ∀ x : Fin n, π x ≠ x := by
  constructor
  · rintro ⟨σ, rfl⟩
    refine ⟨?_, ?_⟩
    · calc
        σ * (Fin.revPerm : Equiv.Perm (Fin n)) * σ⁻¹ *
            (σ * (Fin.revPerm : Equiv.Perm (Fin n)) * σ⁻¹) =
            σ * ((Fin.revPerm : Equiv.Perm (Fin n)) * Fin.revPerm) * σ⁻¹ := by group
        _ = 1 := by rw [revPerm_mul_revPerm]; group
    · intro x hx
      have hfix : (Fin.revPerm : Equiv.Perm (Fin n)) (σ⁻¹ x) = σ⁻¹ x := by
        apply σ.injective
        simpa [Equiv.Perm.mul_apply] using hx
      exact revPerm_ne_self_of_even hn (σ⁻¹ x) hfix
  · rintro ⟨hinv, hfree⟩
    have hc1 : π.cycleType = Multiset.replicate (n / 2) 2 :=
      cycleType_eq_replicate_two_of_involution hinv hfree
    have hc2 : (Fin.revPerm : Equiv.Perm (Fin n)).cycleType = Multiset.replicate (n / 2) 2 :=
      cycleType_eq_replicate_two_of_involution (revPerm_mul_revPerm n)
        (revPerm_ne_self_of_even hn)
    obtain ⟨σ, hσ⟩ := isConj_iff.mp (Equiv.Perm.isConj_of_cycleType_eq (hc2.trans hc1.symm))
    exact ⟨σ, hσ.symm⟩

end Papers.arxiv_2608_15318
