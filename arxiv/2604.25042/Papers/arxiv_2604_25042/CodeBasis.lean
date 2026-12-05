module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Weinberg, Narayanan Rengaswamy,
   "Stabilizers for Compiling Logical Circuits under Hardware Constraints", arXiv:2604.25042
   (v1), https://arxiv.org/abs/2604.25042. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.Unitary
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.Matrix.Exponential.Block
import TauCeti.Geometry.Lie.Exponential.Matrix.SpecialUnitary
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic

/-!
# Direct-Sum Block Matrices, Code-Basis Isometries, and Canonical Permutation `K`

This module formalizes under standard Lean axioms the direct-sum and tensor-product computational
indexing, code-basis isometries `K : ℂ^{2^n} → ℂ^{2^n}`, and the explicit canonical permutation
matrix `K` from Section 3.1 and Equations `(49a)`–`(49d)` of Jack Weinberg and Narayanan
Rengaswamy, *Stabilizers for Compiling Logical Circuits under Hardware Constraints*
(`arXiv:2604.25042v1`).

## Main declarations

* `Papers.arxiv_2604_25042.directSumEquiv`, `Papers.arxiv_2604_25042.directSumMatrix`,
  `Papers.arxiv_2604_25042.tensorEquiv`, `Papers.arxiv_2604_25042.ketDirectSumZero`,
  `Papers.arxiv_2604_25042.ketAncillaZero`: direct-sum and big-endian tensor-product
  computational indexing, block-diagonal complex matrices (with algebraic, trace, `su`, and matrix
  exponential APIs), and logical state embeddings.
* `Papers.arxiv_2604_25042.IsCodeBasisIsometry`,
  `Papers.arxiv_2604_25042.isCodeBasisIsometry_maps_orthogonal`,
  `Papers.arxiv_2604_25042.isCodeBasisIsometry_map_orthogonal`: unitary code-basis isometries
  and preservation of orthogonal complements.
* `Papers.arxiv_2604_25042.canonicalKEquiv`, `Papers.arxiv_2604_25042.canonicalKPerm`,
  `Papers.arxiv_2604_25042.canonicalK`,
  `Papers.arxiv_2604_25042.canonicalK_isCodeBasisIsometry`,
  `Papers.arxiv_2604_25042.canonicalK_mulVec_inr_single`: explicit canonical permutation matrix
  `K` implementing Equations `(49a)`–`(49d)` and its action on complement computational basis
  states `|2^k + m⟩ ↦ |i_m⟩ ⊗ |j_m⟩`.

## Source correspondence

`main.tex` (`arXiv:2604.25042v1`), Section 3.1 and Section 4:
* Definition 3.1 and Remark 3.2: `IsCodeBasisIsometry`,
  `isCodeBasisIsometry_maps_orthogonal`, `isCodeBasisIsometry_map_orthogonal`.
* Equations `(49a)`–`(49d)`: `canonicalKEquiv`, `canonicalKPerm`, `canonicalK`,
  `canonicalK_isCodeBasisIsometry`, `canonicalK_mulVec_inl_single`,
  `canonicalK_mulVec_inr_single`.
-/

public section

namespace Papers.arxiv_2604_25042

open scoped Matrix InnerProductSpace

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Private arithmetic, reindexing, and unitary helpers -/

private lemma two_pow_sub_eq_mul {n k : ℕ} (hk : k ≤ n) :
    2 ^ n - 2 ^ k = 2 ^ k * (2 ^ (n - k) - 1) := by
  have hpow : 2 ^ n = 2 ^ k * 2 ^ (n - k) := by rw [← pow_add, Nat.add_sub_of_le hk]
  rw [hpow, Nat.mul_sub_left_distrib, mul_one]

private lemma one_le_two_pow_sub_one {n k : ℕ} (hk : k < n) : 1 ≤ 2 ^ (n - k) - 1 := by
  have h2 : 2 ^ 1 ≤ 2 ^ (n - k) := Nat.pow_le_pow_right (by omega) (by omega); omega

private lemma div_lt_two_pow_of_lt {n k : ℕ} (hk : k ≤ n) (m : Fin (2 ^ n - 2 ^ k)) :
    (m : ℕ) / (2 ^ (n - k) - 1) < 2 ^ k := by
  by_cases hkn : k = n
  · subst hkn; have hm := m.isLt; simp at hm
  · have hq : 0 < 2 ^ (n - k) - 1 := one_le_two_pow_sub_one (lt_of_le_of_ne hk hkn)
    rw [Nat.div_lt_iff_lt_mul hq, ← two_pow_sub_eq_mul hk]; exact m.isLt

private lemma mod_add_one_lt_two_pow_sub {n k : ℕ} (hk : k ≤ n) (m : Fin (2 ^ n - 2 ^ k)) :
    (m : ℕ) % (2 ^ (n - k) - 1) + 1 < 2 ^ (n - k) := by
  by_cases hkn : k = n
  · subst hkn; have hm := m.isLt; simp at hm
  · have hq : 0 < 2 ^ (n - k) - 1 := one_le_two_pow_sub_one (lt_of_le_of_ne hk hkn)
    have hmod : (m : ℕ) % (2 ^ (n - k) - 1) < 2 ^ (n - k) - 1 := Nat.mod_lt _ hq
    omega

private lemma prod_mul_add_lt_two_pow_sub {n k : ℕ} (hk : k ≤ n)
    (p : Fin (2 ^ k) × Fin (2 ^ (n - k))) (hj : ¬(p.2 : ℕ) = 0) :
    (p.1 : ℕ) * (2 ^ (n - k) - 1) + ((p.2 : ℕ) - 1) < 2 ^ n - 2 ^ k := by
  by_cases hkn : k = n
  · subst hkn; have hp2 : (p.2 : ℕ) < 1 := by simpa using p.2.isLt
    exact absurd (by omega) hj
  · have hp1 : (p.1 : ℕ) + 1 ≤ 2 ^ k := p.1.isLt
    have hp2 : (p.2 : ℕ) - 1 < 2 ^ (n - k) - 1 := by have := p.2.isLt; omega
    rw [two_pow_sub_eq_mul hk]
    calc (p.1 : ℕ) * (2 ^ (n - k) - 1) + ((p.2 : ℕ) - 1)
        < (p.1 : ℕ) * (2 ^ (n - k) - 1) + (2 ^ (n - k) - 1) := by omega
      _ = ((p.1 : ℕ) + 1) * (2 ^ (n - k) - 1) := by ring
      _ ≤ 2 ^ k * (2 ^ (n - k) - 1) := Nat.mul_le_mul_right _ hp1

private lemma reindex_pow {m p : Type*} [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
    (e : m ≃ p) (M : Matrix m m ℂ) : ∀ d : ℕ, (M.reindex e e) ^ d = (M ^ d).reindex e e
  | 0 => by simp [Matrix.reindex_apply]
  | d + 1 => by
      rw [pow_succ, pow_succ, reindex_pow e M d, Matrix.reindex_apply, Matrix.reindex_apply,
        Matrix.reindex_apply, Matrix.submatrix_mul_equiv]

private lemma reindex_exp {m p : Type*} [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
    (e : m ≃ p) (M : Matrix m m ℂ) :
    NormedSpace.exp (M.reindex e e) = (NormedSpace.exp M).reindex e e := by
  ext i j; simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Matrix.exp_apply_eq_of_forall_pow_apply_eq (M.reindex e e) M i j (e.symm i) (e.symm j)
    fun d ↦ by rw [reindex_pow]; simp only [Matrix.reindex_apply, Matrix.submatrix_apply]

private lemma trace_reindex {m p : Type*} [Fintype m] [Fintype p] (e : m ≃ p) (M : Matrix m m ℂ) :
    Matrix.trace (M.reindex e e) = Matrix.trace M := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e.symm (fun x ↦ M x x)

private lemma unitary_mul_conjTranspose {m : Type*} [Fintype m] [DecidableEq m]
    {U : Matrix m m ℂ} (hU : U ∈ Matrix.unitaryGroup m ℂ) : U * Uᴴ = 1 := by
  simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU

private lemma unitary_conjTranspose_mul {m : Type*} [Fintype m] [DecidableEq m]
    {U : Matrix m m ℂ} (hU : U ∈ Matrix.unitaryGroup m ℂ) : Uᴴ * U = 1 := by
  simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU

private lemma unitary_mul_conjTranspose_mulVec_cancel {m : Type*} [Fintype m] [DecidableEq m]
    {U : Matrix m m ℂ} (hU : U ∈ Matrix.unitaryGroup m ℂ) (v : m → ℂ) : U *ᵥ (Uᴴ *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, unitary_mul_conjTranspose hU, Matrix.one_mulVec]

/-! ### Section 1: Direct-Sum Block Matrices and Tensor-Product Indexing -/

/-- Canonical index equivalence splitting `Fin (2 ^ n)` into the `2 ^ k` logical-block indices
and the `2 ^ n - 2 ^ k` complement indices when `k ≤ n`. -/
def directSumEquiv (n k : ℕ) (hk : k ≤ n) : Fin (2 ^ k) ⊕ Fin (2 ^ n - 2 ^ k) ≃ Fin (2 ^ n) :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le (Nat.pow_le_pow_right (by omega) hk)))

/-- Definitional formula for `directSumEquiv`. -/
theorem directSumEquiv_def (n k : ℕ) (hk : k ≤ n) :
    directSumEquiv n k hk =
      finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le (Nat.pow_le_pow_right (by omega) hk))) := by
  rfl

/-- Evaluation of `directSumEquiv n k hk` on the left summand. -/
@[simp, grind =] theorem directSumEquiv_inl (n k : ℕ) (hk : k ≤ n) (i : Fin (2 ^ k)) :
    (directSumEquiv n k hk (Sum.inl i) : ℕ) = i := by simp [directSumEquiv_def]

/-- Evaluation of `directSumEquiv n k hk` on the right summand. -/
@[simp, grind =] theorem directSumEquiv_inr (n k : ℕ) (hk : k ≤ n) (j : Fin (2 ^ n - 2 ^ k)) :
    (directSumEquiv n k hk (Sum.inr j) : ℕ) = 2 ^ k + j := by simp [directSumEquiv_def]

/-- Inverse of `directSumEquiv n k hk` on indices strictly below `2 ^ k`. -/
theorem directSumEquiv_symm_of_lt {n k : ℕ} (hk : k ≤ n) (r : Fin (2 ^ n)) (hr : (r : ℕ) < 2 ^ k) :
    (directSumEquiv n k hk).symm r = Sum.inl ⟨r, hr⟩ := by rw [Equiv.symm_apply_eq]; ext; simp

/-- Inverse of `directSumEquiv n k hk` on indices at least `2 ^ k`. -/
theorem directSumEquiv_symm_of_le {n k : ℕ} (hk : k ≤ n) (r : Fin (2 ^ n))
    (hr : 2 ^ k ≤ (r : ℕ)) :
    (directSumEquiv n k hk).symm r = Sum.inr ⟨r - 2 ^ k, by omega⟩ := by
  rw [Equiv.symm_apply_eq]; ext; simp; omega

/-- Direct sum `A ⊕ D` of a `2 ^ k × 2 ^ k` matrix `A` and a `(2 ^ n - 2 ^ k) × (2 ^ n - 2 ^ k)`
matrix `D` as a `2 ^ n × 2 ^ n` complex matrix via `directSumEquiv n k hk`. -/
def directSumMatrix {n k : ℕ} (hk : k ≤ n)
    (A : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ)
    (D : Matrix (Fin (2 ^ n - 2 ^ k)) (Fin (2 ^ n - 2 ^ k)) ℂ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  (Matrix.fromBlocks A 0 0 D).reindex (directSumEquiv n k hk) (directSumEquiv n k hk)

/-- Block-wise extensionality principle for `2 ^ n × 2 ^ n` matrices along `directSumEquiv`. -/
theorem directSumMatrix_ext (n k : ℕ) (hk : k ≤ n)
    {M N : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (h11 : ∀ i j, M (directSumEquiv n k hk (Sum.inl i)) (directSumEquiv n k hk (Sum.inl j)) =
      N (directSumEquiv n k hk (Sum.inl i)) (directSumEquiv n k hk (Sum.inl j)))
    (h12 : ∀ i j, M (directSumEquiv n k hk (Sum.inl i)) (directSumEquiv n k hk (Sum.inr j)) =
      N (directSumEquiv n k hk (Sum.inl i)) (directSumEquiv n k hk (Sum.inr j)))
    (h21 : ∀ i j, M (directSumEquiv n k hk (Sum.inr i)) (directSumEquiv n k hk (Sum.inl j)) =
      N (directSumEquiv n k hk (Sum.inr i)) (directSumEquiv n k hk (Sum.inl j)))
    (h22 : ∀ i j, M (directSumEquiv n k hk (Sum.inr i)) (directSumEquiv n k hk (Sum.inr j)) =
      N (directSumEquiv n k hk (Sum.inr i)) (directSumEquiv n k hk (Sum.inr j))) :
    M = N := by
  ext p q
  obtain ⟨sp, rfl⟩ := (directSumEquiv n k hk).surjective p
  obtain ⟨sq, rfl⟩ := (directSumEquiv n k hk).surjective q
  rcases sp with i | i <;> rcases sq with j | j
  · exact h11 i j
  · exact h12 i j
  · exact h21 i j
  · exact h22 i j

section DirectSumAlg

variable {n k : ℕ} (hk : k ≤ n)
local notation "MatK" => Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ
local notation "MatC" => Matrix (Fin (2 ^ n - 2 ^ k)) (Fin (2 ^ n - 2 ^ k)) ℂ

/-- Definitional formula for `directSumMatrix`. -/
theorem directSumMatrix_def (A : MatK) (D : MatC) :
    directSumMatrix hk A D =
      (Matrix.fromBlocks A 0 0 D).reindex (directSumEquiv n k hk) (directSumEquiv n k hk) := by
  rfl

/-- Upper-left block evaluation of `directSumMatrix`. -/
@[simp, grind =] theorem directSumMatrix_apply_inl_inl (A : MatK) (D : MatC) (i j : Fin (2 ^ k)) :
    directSumMatrix hk A D (directSumEquiv n k hk (Sum.inl i))
      (directSumEquiv n k hk (Sum.inl j)) = A i j := by simp [directSumMatrix_def]

/-- Upper-right block evaluation of `directSumMatrix`. -/
@[simp, grind =] theorem directSumMatrix_apply_inl_inr (A : MatK) (D : MatC)
    (i : Fin (2 ^ k)) (j : Fin (2 ^ n - 2 ^ k)) :
    directSumMatrix hk A D (directSumEquiv n k hk (Sum.inl i))
      (directSumEquiv n k hk (Sum.inr j)) = 0 := by simp [directSumMatrix_def]

/-- Lower-left block evaluation of `directSumMatrix`. -/
@[simp, grind =] theorem directSumMatrix_apply_inr_inl (A : MatK) (D : MatC)
    (i : Fin (2 ^ n - 2 ^ k)) (j : Fin (2 ^ k)) :
    directSumMatrix hk A D (directSumEquiv n k hk (Sum.inr i))
      (directSumEquiv n k hk (Sum.inl j)) = 0 := by simp [directSumMatrix_def]

/-- Lower-right block evaluation of `directSumMatrix`. -/
@[simp, grind =] theorem directSumMatrix_apply_inr_inr (A : MatK) (D : MatC)
    (i j : Fin (2 ^ n - 2 ^ k)) :
    directSumMatrix hk A D (directSumEquiv n k hk (Sum.inr i))
      (directSumEquiv n k hk (Sum.inr j)) = D i j := by simp [directSumMatrix_def]

/-- Direct sum of zero blocks is the zero matrix. -/
@[simp] theorem directSumMatrix_zero : directSumMatrix hk (0 : MatK) (0 : MatC) = 0 := by
  apply directSumMatrix_ext n k hk <;> intro i j <;> simp

/-- Direct sum of identity blocks is the identity matrix. -/
@[simp] theorem directSumMatrix_one : directSumMatrix hk (1 : MatK) (1 : MatC) = 1 := by
  rw [directSumMatrix_def, Matrix.fromBlocks_one, Matrix.reindex_apply, Matrix.submatrix_one_equiv]

/-- Addition distributes over `directSumMatrix`. -/
@[simp] theorem directSumMatrix_add (A₁ A₂ : MatK) (D₁ D₂ : MatC) :
    directSumMatrix hk A₁ D₁ + directSumMatrix hk A₂ D₂ =
      directSumMatrix hk (A₁ + A₂) (D₁ + D₂) := by
  apply directSumMatrix_ext n k hk <;> intro i j <;> simp

/-- Subtraction distributes over `directSumMatrix`. -/
@[simp] theorem directSumMatrix_sub (A₁ A₂ : MatK) (D₁ D₂ : MatC) :
    directSumMatrix hk A₁ D₁ - directSumMatrix hk A₂ D₂ =
      directSumMatrix hk (A₁ - A₂) (D₁ - D₂) := by
  apply directSumMatrix_ext n k hk <;> intro i j <;> simp

/-- Negation distributes over `directSumMatrix`. -/
@[simp] theorem directSumMatrix_neg (A : MatK) (D : MatC) :
    -directSumMatrix hk A D = directSumMatrix hk (-A) (-D) := by
  apply directSumMatrix_ext n k hk <;> intro i j <;> simp

/-- Complex scalar multiplication distributes over `directSumMatrix`. -/
@[simp] theorem directSumMatrix_smul (c : ℂ) (A : MatK) (D : MatC) :
    c • directSumMatrix hk A D = directSumMatrix hk (c • A) (c • D) := by
  apply directSumMatrix_ext n k hk <;> intro i j <;> simp

/-- Real scalar multiplication distributes over `directSumMatrix`. -/
@[simp] theorem directSumMatrix_real_smul (r : ℝ) (A : MatK) (D : MatC) :
    r • directSumMatrix hk A D = directSumMatrix hk (r • A) (r • D) := by
  apply directSumMatrix_ext n k hk <;> intro i j <;> simp [Complex.real_smul]

/-- Matrix multiplication distributes over `directSumMatrix`. -/
@[simp] theorem directSumMatrix_mul (A₁ A₂ : MatK) (D₁ D₂ : MatC) :
    directSumMatrix hk A₁ D₁ * directSumMatrix hk A₂ D₂ =
      directSumMatrix hk (A₁ * A₂) (D₁ * D₂) := by
  simp [directSumMatrix_def, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
    Matrix.fromBlocks_multiply]

/-- Conjugate transpose distributes over `directSumMatrix`. -/
@[simp] theorem directSumMatrix_conjTranspose (A : MatK) (D : MatC) :
    (directSumMatrix hk A D)ᴴ = directSumMatrix hk Aᴴ Dᴴ := by
  simp [directSumMatrix_def, Matrix.fromBlocks_conjTranspose]

/-- The trace of `directSumMatrix hk A D` is `Matrix.trace A + Matrix.trace D`. -/
@[simp] theorem directSumMatrix_trace (A : MatK) (D : MatC) :
    Matrix.trace (directSumMatrix hk A D) = Matrix.trace A + Matrix.trace D := by
  rw [directSumMatrix_def, trace_reindex]; simp [Matrix.trace, Fintype.sum_sum_type]

/-- The matrix exponential of `directSumMatrix hk A D` is `directSumMatrix hk (exp A) (exp D)`. -/
@[simp] theorem directSumMatrix_exp (A : MatK) (D : MatC) :
    NormedSpace.exp (directSumMatrix hk A D) =
      directSumMatrix hk (NormedSpace.exp A) (NormedSpace.exp D) := by
  rw [directSumMatrix_def, reindex_exp, Matrix.exp_fromBlocks_diagonal, directSumMatrix_def]

/-- Complementary block-diagonal matrices `A ⊕ 0` and `0 ⊕ D` have zero product and zero
commutator bracket. -/
theorem directSumMatrix_mul_comm_zero (A : MatK) (D : MatC) :
    directSumMatrix hk A 0 * directSumMatrix hk 0 D = 0 ∧
      ⁅directSumMatrix hk A 0, directSumMatrix hk 0 D⁆ = 0 := by
  have h1 : directSumMatrix hk A 0 * directSumMatrix hk 0 D = 0 := by
    rw [directSumMatrix_mul, Matrix.mul_zero, Matrix.zero_mul, directSumMatrix_zero]
  have h2 : directSumMatrix hk 0 D * directSumMatrix hk A 0 = 0 := by
    rw [directSumMatrix_mul, Matrix.zero_mul, Matrix.mul_zero, directSumMatrix_zero]
  refine ⟨h1, ?_⟩
  change directSumMatrix hk A 0 * directSumMatrix hk 0 D -
    directSumMatrix hk 0 D * directSumMatrix hk A 0 = 0
  rw [h1, h2, sub_self]

/-- Equality of two block-diagonal matrices is equivalent to equality of their blocks. -/
theorem directSumMatrix_eq_iff (A₁ A₂ : MatK) (D₁ D₂ : MatC) :
    directSumMatrix hk A₁ D₁ = directSumMatrix hk A₂ D₂ ↔ A₁ = A₂ ∧ D₁ = D₂ := by
  refine ⟨fun h ↦ ⟨Matrix.ext fun i j ↦ ?_, Matrix.ext fun i j ↦ ?_⟩, fun ⟨hA, hD⟩ ↦ by rw [hA, hD]⟩
  · simpa using congrFun (congrFun h (directSumEquiv n k hk (Sum.inl i)))
      (directSumEquiv n k hk (Sum.inl j))
  · simpa using congrFun (congrFun h (directSumEquiv n k hk (Sum.inr i)))
      (directSumEquiv n k hk (Sum.inr j))

/-- `directSumMatrix` is injective in the pair `(A, D)`. -/
theorem directSumMatrix_injective :
    Function.Injective (fun p : MatK × MatC ↦ directSumMatrix hk p.1 p.2) := by
  rintro ⟨A₁, D₁⟩ ⟨A₂, D₂⟩ h
  obtain ⟨hA, hD⟩ := (directSumMatrix_eq_iff hk A₁ A₂ D₁ D₂).mp h; exact Prod.ext hA hD

/-- Block-diagonal direct sum preserves membership in `su`. -/
theorem directSumMatrix_mem_su {A : MatK} {D : MatC}
    (hA : A ∈ LieAlgebra.Unitary.su (Fin (2 ^ k)))
    (hD : D ∈ LieAlgebra.Unitary.su (Fin (2 ^ n - 2 ^ k))) :
    directSumMatrix hk A D ∈ LieAlgebra.Unitary.su (Fin (2 ^ n)) := by
  rw [LieAlgebra.Unitary.mem_su] at hA hD ⊢
  exact ⟨by rw [directSumMatrix_conjTranspose, hA.1, hD.1, directSumMatrix_neg],
    by rw [directSumMatrix_trace, hA.2, hD.2, add_zero]⟩

/-- Embedding `A ↦ A ⊕ 0` maps `su(2 ^ k)` into `su(2 ^ n)`. -/
theorem directSumMatrix_left_mem_su {A : MatK} (hA : A ∈ LieAlgebra.Unitary.su (Fin (2 ^ k))) :
    directSumMatrix hk A 0 ∈ LieAlgebra.Unitary.su (Fin (2 ^ n)) :=
  directSumMatrix_mem_su hk hA (LieAlgebra.Unitary.su _).zero_mem

/-- Embedding `D ↦ 0 ⊕ D` maps `su(2 ^ n - 2 ^ k)` into `su(2 ^ n)`. -/
theorem directSumMatrix_right_mem_su {D : MatC}
    (hD : D ∈ LieAlgebra.Unitary.su (Fin (2 ^ n - 2 ^ k))) :
    directSumMatrix hk 0 D ∈ LieAlgebra.Unitary.su (Fin (2 ^ n)) :=
  directSumMatrix_mem_su hk (LieAlgebra.Unitary.su _).zero_mem hD

/-- Membership of `directSumMatrix hk A D` in `su(2 ^ n)` is equivalent to skew-Hermitianness of
both blocks together with `trace A + trace D = 0`. -/
theorem directSumMatrix_mem_su_iff (A : MatK) (D : MatC) :
    directSumMatrix hk A D ∈ LieAlgebra.Unitary.su (Fin (2 ^ n)) ↔
      Aᴴ = -A ∧ Dᴴ = -D ∧ Matrix.trace A + Matrix.trace D = 0 := by
  rw [LieAlgebra.Unitary.mem_su, directSumMatrix_conjTranspose, directSumMatrix_neg,
    directSumMatrix_trace, directSumMatrix_eq_iff, and_assoc]

end DirectSumAlg

/-- Big-endian computational-basis tensor-product indexing
`Fin (2 ^ k) × Fin (2 ^ (n - k)) ≃ Fin (2 ^ n)` sending `(i, j)` to `i * 2 ^ (n - k) + j`. -/
def tensorEquiv (n k : ℕ) (hk : k ≤ n) : Fin (2 ^ k) × Fin (2 ^ (n - k)) ≃ Fin (2 ^ n) :=
  finProdFinEquiv.trans (finCongr (by rw [← pow_add, Nat.add_sub_of_le hk]))

/-- Definitional formula for `tensorEquiv`. -/
theorem tensorEquiv_def (n k : ℕ) (hk : k ≤ n) :
    tensorEquiv n k hk =
      finProdFinEquiv.trans (finCongr (by rw [← pow_add, Nat.add_sub_of_le hk])) := by rfl

/-- Natural-number index of `tensorEquiv n k hk (i, j)`. -/
@[simp, grind =] theorem tensorEquiv_val (n k : ℕ) (hk : k ≤ n)
    (i : Fin (2 ^ k)) (j : Fin (2 ^ (n - k))) :
    (tensorEquiv n k hk (i, j) : ℕ) = (i : ℕ) * 2 ^ (n - k) + (j : ℕ) := by
  simp [tensorEquiv_def, finProdFinEquiv, Nat.mul_comm, Nat.add_comm]

/-- Direct-sum state embedding `|ψ⟩ ⊕ 0_{2^n - 2^k}` in `Fin (2 ^ n) → ℂ`. -/
def ketDirectSumZero {n k : ℕ} (hk : k ≤ n) (ψ : Fin (2 ^ k) → ℂ) : Fin (2 ^ n) → ℂ :=
  Sum.elim ψ 0 ∘ (directSumEquiv n k hk).symm

section KetDirectSum

variable {n k : ℕ} (hk : k ≤ n)

/-- Definitional formula for `ketDirectSumZero`. -/
theorem ketDirectSumZero_def (ψ : Fin (2 ^ k) → ℂ) :
    ketDirectSumZero hk ψ = Sum.elim ψ 0 ∘ (directSumEquiv n k hk).symm := by rfl

/-- Evaluation of `ketDirectSumZero` on the logical block. -/
@[simp, grind =] theorem ketDirectSumZero_inl (ψ : Fin (2 ^ k) → ℂ) (i : Fin (2 ^ k)) :
    ketDirectSumZero hk ψ (directSumEquiv n k hk (Sum.inl i)) = ψ i := by
  simp [ketDirectSumZero_def]

/-- Evaluation of `ketDirectSumZero` on the complement block. -/
@[simp, grind =] theorem ketDirectSumZero_inr (ψ : Fin (2 ^ k) → ℂ) (j : Fin (2 ^ n - 2 ^ k)) :
    ketDirectSumZero hk ψ (directSumEquiv n k hk (Sum.inr j)) = 0 := by
  simp [ketDirectSumZero_def]

/-- `ketDirectSumZero` maps `0` to `0`. -/
@[simp] theorem ketDirectSumZero_zero : ketDirectSumZero hk (0 : Fin (2 ^ k) → ℂ) = 0 := by
  ext r; obtain ⟨s | s, rfl⟩ := (directSumEquiv n k hk).surjective r <;> simp

/-- `ketDirectSumZero` preserves vector addition. -/
@[simp] theorem ketDirectSumZero_add (ψ φ : Fin (2 ^ k) → ℂ) :
    ketDirectSumZero hk (ψ + φ) = ketDirectSumZero hk ψ + ketDirectSumZero hk φ := by
  ext r; obtain ⟨s | s, rfl⟩ := (directSumEquiv n k hk).surjective r <;> simp

/-- `ketDirectSumZero` preserves complex scalar multiplication. -/
@[simp] theorem ketDirectSumZero_smul (c : ℂ) (ψ : Fin (2 ^ k) → ℂ) :
    ketDirectSumZero hk (c • ψ) = c • ketDirectSumZero hk ψ := by
  ext r; obtain ⟨s | s, rfl⟩ := (directSumEquiv n k hk).surjective r <;> simp

/-- `ketDirectSumZero` is injective. -/
theorem ketDirectSumZero_injective : Function.Injective (ketDirectSumZero hk) := by
  intro ψ φ h; ext i; simpa using congrFun h (directSumEquiv n k hk (Sum.inl i))

/-- Left multiplication of `ketDirectSumZero hk ψ` by `directSumMatrix hk A D` acts as `A *ᵥ ψ`
on the logical block regardless of `D`. -/
@[simp] theorem directSumMatrix_mulVec_ketDirectSumZero
    (A : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ)
    (D : Matrix (Fin (2 ^ n - 2 ^ k)) (Fin (2 ^ n - 2 ^ k)) ℂ) (ψ : Fin (2 ^ k) → ℂ) :
    directSumMatrix hk A D *ᵥ ketDirectSumZero hk ψ = ketDirectSumZero hk (A *ᵥ ψ) := by
  ext r; obtain ⟨s, rfl⟩ := (directSumEquiv n k hk).surjective r
  rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp (directSumEquiv n k hk)]
  cases s with
  | inl i => rw [ketDirectSumZero_inl, Fintype.sum_sum_type]; simp [Matrix.mulVec, dotProduct]
  | inr j => rw [ketDirectSumZero_inr, Fintype.sum_sum_type]; simp

end KetDirectSum

/-- Tensor-product ancilla-zero state embedding `|ψ⟩ ⊗ |0⟩_{2^(n-k)}` in `Fin (2 ^ n) → ℂ`. -/
def ketAncillaZero {n k : ℕ} (hk : k ≤ n) (ψ : Fin (2 ^ k) → ℂ) : Fin (2 ^ n) → ℂ :=
  fun r ↦ let p := (tensorEquiv n k hk).symm r; if p.2 = 0 then ψ p.1 else 0

section KetAncilla

variable {n k : ℕ} (hk : k ≤ n)

/-- Definitional formula for `ketAncillaZero`. -/
theorem ketAncillaZero_def (ψ : Fin (2 ^ k) → ℂ) (r : Fin (2 ^ n)) :
    ketAncillaZero hk ψ r =
      let p := (tensorEquiv n k hk).symm r; if p.2 = 0 then ψ p.1 else 0 := by rfl

/-- Evaluation of `ketAncillaZero` at tensor-product index `(i, j)`. -/
@[simp, grind =] theorem ketAncillaZero_tensorEquiv (ψ : Fin (2 ^ k) → ℂ)
    (i : Fin (2 ^ k)) (j : Fin (2 ^ (n - k))) :
    ketAncillaZero hk ψ (tensorEquiv n k hk (i, j)) = if j = 0 then ψ i else 0 := by
  simp [ketAncillaZero_def]

/-- Evaluation of `ketAncillaZero` at ancilla index `0`. -/
theorem ketAncillaZero_tensorEquiv_zero (ψ : Fin (2 ^ k) → ℂ) (i : Fin (2 ^ k)) :
    ketAncillaZero hk ψ (tensorEquiv n k hk (i, 0)) = ψ i := by simp

/-- `ketAncillaZero` maps `0` to `0`. -/
@[simp] theorem ketAncillaZero_zero : ketAncillaZero hk (0 : Fin (2 ^ k) → ℂ) = 0 := by
  ext r; simp [ketAncillaZero_def]

/-- `ketAncillaZero` preserves vector addition. -/
@[simp] theorem ketAncillaZero_add (ψ φ : Fin (2 ^ k) → ℂ) :
    ketAncillaZero hk (ψ + φ) = ketAncillaZero hk ψ + ketAncillaZero hk φ := by
  ext r; simp only [ketAncillaZero_def, Pi.add_apply]; split_ifs <;> simp

/-- `ketAncillaZero` preserves complex scalar multiplication. -/
@[simp] theorem ketAncillaZero_smul (c : ℂ) (ψ : Fin (2 ^ k) → ℂ) :
    ketAncillaZero hk (c • ψ) = c • ketAncillaZero hk ψ := by
  ext r; simp only [ketAncillaZero_def, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp

/-- `ketAncillaZero` is injective. -/
theorem ketAncillaZero_injective : Function.Injective (ketAncillaZero hk) := by
  intro ψ φ h; ext i; simpa using congrFun h (tensorEquiv n k hk (i, 0))

end KetAncilla

/-! ### Section 2: Code-Basis Isometries and Canonical Permutation `K` -/

private def directSumLinearMap {n k : ℕ} (hk : k ≤ n) :
    (Fin (2 ^ k) → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (Fin (2 ^ n)) where
  toFun ψ := WithLp.toLp 2 (ketDirectSumZero hk ψ)
  map_add' ψ φ := by ext r; simp
  map_smul' c ψ := by ext r; simp

private def ancillaLinearMap {n k : ℕ} (hk : k ≤ n) :
    (Fin (2 ^ k) → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (Fin (2 ^ n)) where
  toFun ψ := WithLp.toLp 2 (ketAncillaZero hk ψ)
  map_add' ψ φ := by ext r; simp
  map_smul' c ψ := by ext r; simp

section CodeBasis

variable {n k : ℕ} (hk : k ≤ n)

/-- Subspace of `EuclideanSpace ℂ (Fin (2 ^ n))` spanned by direct-sum states `|ψ⟩ ⊕ 0`. -/
def directSumCodeSubspace : Submodule ℂ (EuclideanSpace ℂ (Fin (2 ^ n))) :=
  LinearMap.range (directSumLinearMap hk)

/-- Subspace of `EuclideanSpace ℂ (Fin (2 ^ n))` spanned by ancilla-zero states `|ψ⟩ ⊗ |0⟩`. -/
def ancillaCodeSubspace : Submodule ℂ (EuclideanSpace ℂ (Fin (2 ^ n))) :=
  LinearMap.range (ancillaLinearMap hk)

/-- Membership in `directSumCodeSubspace hk` characterizes vectors of the form `|ψ⟩ ⊕ 0`. -/
theorem mem_directSumCodeSubspace_iff (v : EuclideanSpace ℂ (Fin (2 ^ n))) :
    v ∈ directSumCodeSubspace hk ↔
      ∃ ψ : Fin (2 ^ k) → ℂ, WithLp.toLp 2 (ketDirectSumZero hk ψ) = v := Iff.rfl

/-- Membership in `ancillaCodeSubspace hk` characterizes vectors of the form `|ψ⟩ ⊗ |0⟩`. -/
theorem mem_ancillaCodeSubspace_iff (v : EuclideanSpace ℂ (Fin (2 ^ n))) :
    v ∈ ancillaCodeSubspace hk ↔
      ∃ ψ : Fin (2 ^ k) → ℂ, WithLp.toLp 2 (ketAncillaZero hk ψ) = v := Iff.rfl

/-- A unitary matrix `K ∈ U(2 ^ n)` is a code-basis isometry if it sends `|ψ⟩ ⊕ 0` to `|ψ⟩ ⊗ |0⟩`
for every logical state `ψ : Fin (2 ^ k) → ℂ`. -/
def IsCodeBasisIsometry (K : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) : Prop :=
  K ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ ∧
    ∀ ψ : Fin (2 ^ k) → ℂ, K *ᵥ ketDirectSumZero hk ψ = ketAncillaZero hk ψ

/-- Definitional unfolding of `IsCodeBasisIsometry`. -/
theorem isCodeBasisIsometry_def (K : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    IsCodeBasisIsometry hk K ↔
      K ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ ∧
        ∀ ψ : Fin (2 ^ k) → ℂ, K *ᵥ ketDirectSumZero hk ψ = ketAncillaZero hk ψ := by rfl

/-- Characterization of `IsCodeBasisIsometry`. -/
@[simp, grind =]
theorem isCodeBasisIsometry_iff (K : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    IsCodeBasisIsometry hk K ↔
      K ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ ∧
        ∀ ψ : Fin (2 ^ k) → ℂ, K *ᵥ ketDirectSumZero hk ψ = ketAncillaZero hk ψ :=
  Iff.rfl

end CodeBasis

section CodeBasisProps

variable {n k : ℕ} {hk : k ≤ n} {K : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}

/-- Unitarity extracted from `IsCodeBasisIsometry`. -/
theorem IsCodeBasisIsometry.mem_unitaryGroup (hK : IsCodeBasisIsometry hk K) :
    K ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ := hK.1

/-- Logical state embedding action extracted from `IsCodeBasisIsometry`. -/
theorem IsCodeBasisIsometry.mulVec_ketDirectSumZero (hK : IsCodeBasisIsometry hk K)
    (ψ : Fin (2 ^ k) → ℂ) : K *ᵥ ketDirectSumZero hk ψ = ketAncillaZero hk ψ :=
  hK.2 ψ

private lemma unitary_inner_mulVec {m : Type*} [Fintype m] [DecidableEq m]
    {U : Matrix m m ℂ} (hU : U ∈ Matrix.unitaryGroup m ℂ) (x y : m → ℂ) :
    ⟪WithLp.toLp 2 (U *ᵥ x), WithLp.toLp 2 (U *ᵥ y)⟫_ℂ =
      ⟪WithLp.toLp 2 x, WithLp.toLp 2 y⟫_ℂ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct]
  have hstar : star (U *ᵥ x) = star x ᵥ* Uᴴ := by
    ext i; simp [Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply, mul_comm]
  rw [hstar, dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    unitary_conjTranspose_mul hU, Matrix.vecMul_one, dotProduct_comm]

/-- Every code-basis isometry `K` maps the orthogonal complement of `{|ψ⟩ ⊕ 0}` onto the
orthogonal complement of `{|ψ⟩ ⊗ |0⟩}`. -/
theorem isCodeBasisIsometry_maps_orthogonal (hK : IsCodeBasisIsometry hk K)
    (v : EuclideanSpace ℂ (Fin (2 ^ n))) :
    v ∈ (directSumCodeSubspace hk)ᗮ ↔
      WithLp.toLp 2 (K *ᵥ v.ofLp) ∈ (ancillaCodeSubspace hk)ᗮ := by
  simp only [Submodule.mem_orthogonal, mem_directSumCodeSubspace_iff, mem_ancillaCodeSubspace_iff]
  constructor
  · rintro hv _ ⟨ψ, rfl⟩
    rw [← hK.mulVec_ketDirectSumZero ψ, ← WithLp.toLp_ofLp 2 v,
      unitary_inner_mulVec hK.mem_unitaryGroup, WithLp.toLp_ofLp 2 v]
    exact hv (WithLp.toLp 2 (ketDirectSumZero hk ψ)) ⟨ψ, rfl⟩
  · rintro hKv _ ⟨ψ, rfl⟩
    have h := hKv (WithLp.toLp 2 (ketAncillaZero hk ψ)) ⟨ψ, rfl⟩
    rw [← hK.mulVec_ketDirectSumZero ψ, ← WithLp.toLp_ofLp 2 v,
      unitary_inner_mulVec hK.mem_unitaryGroup, WithLp.toLp_ofLp 2 v] at h
    exact h

/-- Image of the orthogonal complement `(directSumCodeSubspace hk)ᗮ` under `K.toEuclideanLin`
equals `(ancillaCodeSubspace hk)ᗮ`. -/
theorem isCodeBasisIsometry_map_orthogonal (hK : IsCodeBasisIsometry hk K) :
    Submodule.map K.toEuclideanLin (directSumCodeSubspace hk)ᗮ = (ancillaCodeSubspace hk)ᗮ := by
  ext w; rw [Submodule.mem_map]
  constructor
  · rintro ⟨v, hv, rfl⟩; exact (isCodeBasisIsometry_maps_orthogonal hK v).mp hv
  · intro hw
    let v : EuclideanSpace ℂ (Fin (2 ^ n)) := WithLp.toLp 2 (Kᴴ *ᵥ w.ofLp)
    have hKv : WithLp.toLp 2 (K *ᵥ v.ofLp) = w := by
      ext r; simp [v, unitary_mul_conjTranspose_mulVec_cancel hK.mem_unitaryGroup]
    exact ⟨v, (isCodeBasisIsometry_maps_orthogonal hK v).mpr (by rwa [hKv]), hKv⟩

end CodeBasisProps

/-- Equivalence between direct-sum indices `Fin (2 ^ k) ⊕ Fin (2 ^ n - 2 ^ k)` and tensor-product
indices `Fin (2 ^ k) × Fin (2 ^ (n - k))` implementing Equations `(49a)`–`(49d)`. -/
def canonicalKEquiv (n k : ℕ) (hk : k ≤ n) :
    Fin (2 ^ k) ⊕ Fin (2 ^ n - 2 ^ k) ≃ Fin (2 ^ k) × Fin (2 ^ (n - k)) where
  toFun
    | Sum.inl i => (i, 0)
    | Sum.inr m =>
        (⟨(m : ℕ) / (2 ^ (n - k) - 1), div_lt_two_pow_of_lt hk m⟩,
         ⟨(m : ℕ) % (2 ^ (n - k) - 1) + 1, mod_add_one_lt_two_pow_sub hk m⟩)
  invFun p :=
    if hj : (p.2 : ℕ) = 0 then Sum.inl p.1
    else Sum.inr ⟨(p.1 : ℕ) * (2 ^ (n - k) - 1) + ((p.2 : ℕ) - 1),
      prod_mul_add_lt_two_pow_sub hk p hj⟩
  left_inv
    | Sum.inl i => by simp
    | Sum.inr m => by
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
        congr 1; ext; dsimp only; rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
  right_inv := fun ⟨i, j⟩ ↦ by
    rcases hj : (j : ℕ) with _ | j'
    · have hj0 : j = 0 := Fin.ext hj; subst hj0; simp
    · have hne : j' + 1 ≠ 0 := Nat.succ_ne_zero j'
      have hkn : k ≠ n := by
        rintro rfl; have hjlt : (j : ℕ) < 1 := (by simpa using j.isLt); omega
      have hq : 0 < 2 ^ (n - k) - 1 := one_le_two_pow_sub_one (lt_of_le_of_ne hk hkn)
      have hj_lt : j' < 2 ^ (n - k) - 1 := by have := j.isLt; omega
      dsimp only; split_ifs with h_eq
      · omega
      · dsimp only; ext
        · dsimp only; rw [hj, Nat.add_sub_cancel, Nat.mul_comm, Nat.mul_add_div hq,
            Nat.div_eq_of_lt hj_lt, add_zero]
        · dsimp only; rw [hj, Nat.add_sub_cancel, Nat.mul_comm, Nat.mul_add_mod,
            Nat.mod_eq_of_lt hj_lt]

/-- First coordinate `i_m = ⌊m / (2^(n-k) - 1)⌋` of `canonicalKEquiv n k hk (Sum.inr m)` matching
Equation `(49c)`. -/
@[simp, grind =]
theorem canonicalKEquiv_inr_fst (n k : ℕ) (hk : k ≤ n) (m : Fin (2 ^ n - 2 ^ k)) :
    ((canonicalKEquiv n k hk (Sum.inr m)).1 : ℕ) = (m : ℕ) / (2 ^ (n - k) - 1) := by
  rfl

/-- Second coordinate `j_m = (m mod (2^(n-k) - 1)) + 1` of `canonicalKEquiv n k hk (Sum.inr m)`
matching Equation `(49d)`. -/
@[simp, grind =]
theorem canonicalKEquiv_inr_snd (n k : ℕ) (hk : k ≤ n) (m : Fin (2 ^ n - 2 ^ k)) :
    ((canonicalKEquiv n k hk (Sum.inr m)).2 : ℕ) = (m : ℕ) % (2 ^ (n - k) - 1) + 1 := by
  rfl

/-- Canonical permutation on `Fin (2 ^ n)` sending `|r⟩ ↦ |r⟩ ⊗ |0⟩` for `r < 2 ^ k` and
`|2 ^ k + m⟩ ↦ |i_m⟩ ⊗ |j_m⟩` for `0 ≤ m < 2 ^ n - 2 ^ k`. -/
def canonicalKPerm (n k : ℕ) (hk : k ≤ n) : Equiv.Perm (Fin (2 ^ n)) :=
  (directSumEquiv n k hk).symm.trans ((canonicalKEquiv n k hk).trans (tensorEquiv n k hk))

/-- Definitional formula for `canonicalKPerm`. -/
theorem canonicalKPerm_def (n k : ℕ) (hk : k ≤ n) :
    canonicalKPerm n k hk =
      (directSumEquiv n k hk).symm.trans ((canonicalKEquiv n k hk).trans (tensorEquiv n k hk)) := by
  rfl

/-- Evaluation of `canonicalKPerm` on the logical block `Sum.inl i`. -/
@[simp, grind =] theorem canonicalKPerm_apply_inl (n k : ℕ) (hk : k ≤ n) (i : Fin (2 ^ k)) :
    canonicalKPerm n k hk (directSumEquiv n k hk (Sum.inl i)) = tensorEquiv n k hk (i, 0) := by
  simp [canonicalKPerm_def, canonicalKEquiv]

/-- Evaluation of `canonicalKPerm` on the complement block `Sum.inr m`. -/
@[simp, grind =] theorem canonicalKPerm_apply_inr (n k : ℕ) (hk : k ≤ n)
    (m : Fin (2 ^ n - 2 ^ k)) :
    canonicalKPerm n k hk (directSumEquiv n k hk (Sum.inr m)) =
      tensorEquiv n k hk ((canonicalKEquiv n k hk (Sum.inr m)).1,
        (canonicalKEquiv n k hk (Sum.inr m)).2) := by
  simp [canonicalKPerm_def]

/-- Evaluation of `canonicalKPerm` on indices `r < 2 ^ k`. -/
theorem canonicalKPerm_apply_lt (n k : ℕ) (hk : k ≤ n) (r : Fin (2 ^ n)) (hr : (r : ℕ) < 2 ^ k) :
    canonicalKPerm n k hk r = tensorEquiv n k hk (⟨r, hr⟩, 0) := by
  rw [canonicalKPerm_def, Equiv.trans_apply, directSumEquiv_symm_of_lt hk r hr,
    Equiv.trans_apply]; rfl

/-- When `k = n`, `canonicalKPerm` is the identity permutation. -/
@[simp] theorem canonicalKPerm_self (n : ℕ) : canonicalKPerm n n le_rfl = 1 := by
  ext r; rw [canonicalKPerm_apply_lt n n le_rfl r r.isLt]; simp

/-- The canonical code-basis permutation matrix `K` defined by Equations `(49a)`–`(49d)`.
Its `(i, j)` entry is `1` when `i = canonicalKPerm n k hk j` and `0` otherwise. -/
def canonicalK (n k : ℕ) (hk : k ≤ n) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  (canonicalKPerm n k hk)⁻¹.permMatrix ℂ

/-- Definitional formula for `canonicalK`. -/
theorem canonicalK_def (n k : ℕ) (hk : k ≤ n) :
    canonicalK n k hk = (canonicalKPerm n k hk)⁻¹.permMatrix ℂ := by rfl

/-- Entrywise evaluation of `canonicalK`. -/
@[simp, grind =] theorem canonicalK_apply (n k : ℕ) (hk : k ≤ n) (i j : Fin (2 ^ n)) :
    canonicalK n k hk i j = if i = canonicalKPerm n k hk j then 1 else 0 := by
  simp [canonicalK_def, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.symm_apply_eq]

/-- Matrix-vector action of `canonicalK` on `v : Fin (2 ^ n) → ℂ`. -/
@[simp] theorem canonicalK_mulVec (n k : ℕ) (hk : k ≤ n) (v : Fin (2 ^ n) → ℂ) :
    canonicalK n k hk *ᵥ v = v ∘ (canonicalKPerm n k hk).symm := by
  rw [canonicalK_def, Matrix.permMatrix_mulVec]; rfl

/-- Action of `canonicalK` on a logical computational basis state `|r⟩ ↦ |r⟩ ⊗ |0⟩`. -/
theorem canonicalK_mulVec_inl_single (n k : ℕ) (hk : k ≤ n) (i : Fin (2 ^ k)) :
    canonicalK n k hk *ᵥ Pi.single (directSumEquiv n k hk (Sum.inl i)) 1 =
      Pi.single (tensorEquiv n k hk (i, 0)) 1 := by
  ext r
  rw [canonicalK_mulVec, Function.comp_apply, Pi.single_apply, Pi.single_apply]
  by_cases h : r = tensorEquiv n k hk (i, 0)
  · subst h
    have hs : (canonicalKPerm n k hk).symm (tensorEquiv n k hk (i, 0)) =
        directSumEquiv n k hk (Sum.inl i) := by
      rw [Equiv.symm_apply_eq, canonicalKPerm_apply_inl]
    simp [hs]
  · have hs : (canonicalKPerm n k hk).symm r ≠ directSumEquiv n k hk (Sum.inl i) := by
      intro heq
      apply h
      rw [Equiv.symm_apply_eq, canonicalKPerm_apply_inl] at heq
      exact heq
    simp [h, hs]

/-- Action of `canonicalK` on a complement computational basis state `|2^k + m⟩ ↦ |i_m⟩ ⊗ |j_m⟩`
matching Equations `(49b)`–`(49d)`. -/
theorem canonicalK_mulVec_inr_single (n k : ℕ) (hk : k ≤ n) (m : Fin (2 ^ n - 2 ^ k)) :
    canonicalK n k hk *ᵥ Pi.single (directSumEquiv n k hk (Sum.inr m)) 1 =
      Pi.single (tensorEquiv n k hk (canonicalKEquiv n k hk (Sum.inr m))) 1 := by
  ext r
  rw [canonicalK_mulVec, Function.comp_apply, Pi.single_apply, Pi.single_apply]
  by_cases h : r = tensorEquiv n k hk (canonicalKEquiv n k hk (Sum.inr m))
  · subst h
    have hs : (canonicalKPerm n k hk).symm
        (tensorEquiv n k hk (canonicalKEquiv n k hk (Sum.inr m))) =
        directSumEquiv n k hk (Sum.inr m) := by
      rw [Equiv.symm_apply_eq, canonicalKPerm_apply_inr]
    simp [hs]
  · have hs : (canonicalKPerm n k hk).symm r ≠ directSumEquiv n k hk (Sum.inr m) := by
      intro heq
      apply h
      rw [Equiv.symm_apply_eq, canonicalKPerm_apply_inr] at heq
      exact heq
    simp [h, hs]

/-- When `k = n`, `canonicalK` is the identity matrix. -/
@[simp] theorem canonicalK_self (n : ℕ) : canonicalK n n le_rfl = 1 := by simp [canonicalK_def]

/-- `canonicalK` is unitary. -/
theorem canonicalK_mem_unitaryGroup (n k : ℕ) (hk : k ≤ n) :
    canonicalK n k hk ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ :=
  Matrix.permMatrix_mem_unitary _

/-- `canonicalK` is orthogonal. -/
theorem canonicalK_mem_orthogonalGroup (n k : ℕ) (hk : k ≤ n) :
    canonicalK n k hk ∈ Matrix.orthogonalGroup (Fin (2 ^ n)) ℂ :=
  Matrix.permMatrix_mem_orthogonalGroup ℂ _

/-- `canonicalK` is a code-basis isometry in the sense of `IsCodeBasisIsometry`. -/
theorem canonicalK_isCodeBasisIsometry (n k : ℕ) (hk : k ≤ n) :
    IsCodeBasisIsometry hk (canonicalK n k hk) := by
  refine ⟨canonicalK_mem_unitaryGroup n k hk, fun ψ ↦ ?_⟩
  ext r; obtain ⟨⟨i, j⟩, rfl⟩ := (tensorEquiv n k hk).surjective r
  rw [canonicalK_mulVec, Function.comp_apply, ketAncillaZero_tensorEquiv]
  by_cases hj : j = 0
  · subst hj; rw [show (canonicalKPerm n k hk).symm (tensorEquiv n k hk (i, 0)) =
      directSumEquiv n k hk (Sum.inl i) by rw [Equiv.symm_apply_eq, canonicalKPerm_apply_inl],
      ketDirectSumZero_inl]; simp
  · obtain ⟨s, hs⟩ := (canonicalKEquiv n k hk).surjective (i, j)
    cases s with
    | inl i' => exact (hj (Prod.mk.inj hs).2.symm).elim
    | inr m =>
        rw [show (canonicalKPerm n k hk).symm (tensorEquiv n k hk (i, j)) =
          directSumEquiv n k hk (Sum.inr m) by
            rw [Equiv.symm_apply_eq, canonicalKPerm_def, Equiv.trans_apply,
              Equiv.symm_apply_apply, Equiv.trans_apply, hs], ketDirectSumZero_inr]; simp [hj]

end Papers.arxiv_2604_25042
