module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Lazzarino, Katherine J. Pearce,
   Nathaniel Pritchard, "Efficient error estimators for Generalized Nyström", arXiv:2601.11493,
   https://arxiv.org/abs/2601.11493. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import PaperLib.NumericalAnalysis.LinearAlgebra.NumericalRank
public import PaperLib.NumericalAnalysis.LinearAlgebra.TruncatedSVD
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import PaperLib.Analysis.Matrix.CompactSVD
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.LinearAlgebra.Matrix.Submatrix

/-!
# Preliminaries for Leave-One-Out Error Estimators for Generalized Nyström

This module formalizes Section 2 (Notation, Preliminaries, and Existing Leave-One-Out Nyström
Error Estimators) of Lazzarino, Pearce, and Pritchard,
*Efficient error estimators for Generalized Nyström* (`arXiv:2601.11493v1`), inside
`namespace Papers.arxiv_2601_11493`:

1. **Submatrix deletion and coordinate masks**: `dropCol`, `dropRow`, `dropRowCol`, `colMask`,
   conjugate-transpose and product compatibility (`dropCol_mul_left`, `mul_dropRow_right`,
   `dropRowCol_conjTranspose_mul_mul`), and orthogonal-complement mask identities
   (`conjTranspose_colMask_mul_colMask`, `colMask_mul_conjTranspose_colMask`,
   `mul_colMask_eq_dropCol`, `conjTranspose_colMask_mul_eq_dropRow`,
   `conjTranspose_colMask_mul_mul_colMask`, `mulVec_colMask_apply`,
   `conjTranspose_colMask_mulVec_apply`).
2. **Entrywise Schur complements and matrix decompositions**: `entrySchurComplement`
   (`X_{-i,-j} - X_{-i,j} [X_{i,j}]⁺ X_{i,-j}`), thin rectangular QR factorization
   (`exists_qr_decomposition`), square unitary SVD (`exists_square_svd`), and rectangular ordered
   thin real SVD (`exists_rectangular_svd`).
3. **Symmetric Nyström approximation and Leave-One-Out (LOO) error estimators**:
   `nystromSketch`, `isHermitian_nystromSketch`, `nystromLeaveCol`,
   `sub_nystromSketch_fromBlocks`, `pos_re_diag_inv_of_posDef`, `nystromLeaveCol_eq_sub_rankOne`,
   `sub_nystromLeaveCol_mulVec`, `nystromNaiveLOO`, `nystromReplicateLOO`, and the QR-based
   replicate identity `nystromNaiveLOO_eq_replicateLOO`.
4. **Constructive disproof witnesses for Section 2.4 source discrepancies**:
   `exists_nystrom_raw_replicate_ne` and `exists_nystrom_unrooted_naiveLOO_ne`.

## Main declarations

- `Papers.arxiv_2601_11493.dropCol`, `Papers.arxiv_2601_11493.dropRow`,
  `Papers.arxiv_2601_11493.dropRowCol`, `Papers.arxiv_2601_11493.colMask`.
- `Papers.arxiv_2601_11493.entrySchurComplement`,
  `Papers.arxiv_2601_11493.exists_qr_decomposition`,
  `Papers.arxiv_2601_11493.exists_square_svd`,
  `Papers.arxiv_2601_11493.exists_rectangular_svd`.
- `Papers.arxiv_2601_11493.nystromSketch`, `Papers.arxiv_2601_11493.nystromLeaveCol`,
  `Papers.arxiv_2601_11493.sub_nystromSketch_fromBlocks`,
  `Papers.arxiv_2601_11493.pos_re_diag_inv_of_posDef`,
  `Papers.arxiv_2601_11493.nystromLeaveCol_eq_sub_rankOne`,
  `Papers.arxiv_2601_11493.sub_nystromLeaveCol_mulVec`,
  `Papers.arxiv_2601_11493.nystromNaiveLOO`,
  `Papers.arxiv_2601_11493.nystromReplicateLOO`,
  `Papers.arxiv_2601_11493.nystromNaiveLOO_eq_replicateLOO`.
- `Papers.arxiv_2601_11493.exists_nystrom_raw_replicate_ne`,
  `Papers.arxiv_2601_11493.exists_nystrom_unrooted_naiveLOO_ne`.

## Source correspondence

Corresponds to `main_r.tex` (`arXiv:2601.11493v1`), Section 2:
- Section 2.1 `\label{sec:notation}` (Notation and preliminaries):
  - Column, row, and entry submatrix deletions: `dropCol`, `dropCol_def`, `dropCol_apply`,
    `dropRow`, `dropRow_def`, `dropRow_apply`, `dropRowCol`, `dropRowCol_def`, `dropRowCol_apply`,
    `conjTranspose_dropCol`, `conjTranspose_dropRow`, `conjTranspose_dropRowCol`,
    `dropRowCol_eq_dropRow_dropCol`, `dropRowCol_eq_dropCol_dropRow`, `dropCol_mul_left`,
    `mul_dropRow_right`, `dropRowCol_conjTranspose_mul_mul`.
  - Coordinate deletion masks: `colMask`, `colMask_def`, `colMask_apply`,
    `conjTranspose_colMask_mul_colMask`, `colMask_mul_conjTranspose_colMask`,
    `mul_colMask_eq_dropCol`, `conjTranspose_colMask_mul_eq_dropRow`,
    `conjTranspose_colMask_mul_mul_colMask`, `mulVec_colMask_apply`,
    `conjTranspose_colMask_mulVec_apply`.
  - Entrywise Schur complement: `entrySchurComplement`, `entrySchurComplement_def`,
    `entrySchurComplement_apply`.
- Section 2.2 `\label{sec:matdecomps}` (Matrix decompositions):
  - Thin QR, square unitary SVD, and rectangular ordered thin SVD:
    `exists_qr_decomposition`, `exists_square_svd`, `exists_rectangular_svd`.
- Section 2.4 `\label{sec:N-GN-approx}` (Nyström and generalized Nyström approximation):
  - Eq. (2.1) `\label{eq:Nystrom}`: `nystromSketch`, `nystromSketch_def`,
    `isHermitian_nystromSketch`.
  - Eq. (2.2) `\label{eq:Nystrom_error}`: `sub_nystromSketch_fromBlocks`.
- Section 2.5 `\label{sec:LOO-existing}` (Leave-one-out error estimation):
  - Replicate Nyström approximation: `nystromLeaveCol`, `nystromLeaveCol_def`,
    `pos_re_diag_inv_of_posDef`.
  - Eq. (2.5) `\label{eq:LOOreps}` (repaired form): `nystromLeaveCol_eq_sub_rankOne`,
    `sub_nystromLeaveCol_mulVec`.
  - Eqs. (2.4) `\label{eq:naiveLOO}` and (2.6) `\label{eq:replicateLOO}`: `nystromNaiveLOO`,
    `nystromNaiveLOO_def`, `nystromNaiveLOO_nonneg`, `nystromReplicateLOO`,
    `nystromReplicateLOO_def`, `nystromReplicateLOO_nonneg`, `nystromNaiveLOO_eq_replicateLOO`.

## Formalization Notes

Two statement discrepancies in Section 2.5 `\label{sec:LOO-existing}` (`arXiv:2601.11493v1`) are
documented and disproved constructively under standard Lean axioms:
1. In Eq. (2.5) `\label{eq:LOOreps}`, the source writes
   `\widetilde{A}_{-j} = A - \frac{t_j t_j^*}{[H^{-1}]_{j,j}}` with the full matrix `A` rather than
   `\widetilde{A} - \frac{t_j t_j^*}{[H^{-1}]_{j,j}}`. On `Fin 2` with `A = diag(1, 2)` and
   `Ω = [1, 0]ᵀ`, `nystromLeaveCol A Ω 0 = 0` whereas `A - ([H⁻¹]₀₀)⁻¹ • (t₀ t₀ᴴ) = diag(0, 2) ≠ 0`
   (`exists_nystrom_raw_replicate_ne`); the repaired identity replaces `A` by `nystromSketch A Ω`
   (`nystromLeaveCol_eq_sub_rankOne`).
2. In Eq. (2.4) `\label{eq:naiveLOO}`, the source defines
   `\textup{LOO} := \frac{1}{\sqrt{s}} \sum_{j=1}^s \|(A - \widetilde{A}_{-j})\omega_j\|_2^2`
   without the outer square root on the sum, which differs from the Frobenius-norm replicate
   formula `\textup{LOO}_{\textup{rep}}` of Eq. (2.6) `\label{eq:replicateLOO}` whenever the sum of
   squared column residuals is not `0` or `1` (for instance on `Fin 1` with `A = diag(2)` and
   `Ω = I₁`, where the unrooted expression equals `4` while `nystromReplicateLOO` equals `2`,
   witnessed by `exists_nystrom_unrooted_naiveLOO_ne`). Including the outer square root restores
   exact equality (`nystromNaiveLOO_eq_replicateLOO`).
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace Papers.arxiv_2601_11493

/-! ### 1. Submatrix deletion and coordinate masks -/

section SubmatrixDeletion

/-- Deletes column `j` from `X : Matrix m (Fin s) α`. -/
def dropCol {m : Type*} {s : ℕ} {α : Type*} (X : Matrix m (Fin s) α) (j : Fin s) :
    Matrix m {k : Fin s // k ≠ j} α :=
  X.submatrix id (Function.Embedding.subtype (· ≠ j))

/-- Definitional expansion of `dropCol`. -/
theorem dropCol_def {m : Type*} {s : ℕ} {α : Type*} (X : Matrix m (Fin s) α) (j : Fin s) :
    dropCol X j = X.submatrix id (Function.Embedding.subtype (· ≠ j)) := rfl

/-- Entrywise evaluation of `dropCol`. -/
@[simp, grind =] theorem dropCol_apply {m : Type*} {s : ℕ} {α : Type*}
    (X : Matrix m (Fin s) α) (j : Fin s) (a : m) (b : {k : Fin s // k ≠ j}) :
    dropCol X j a b = X a b.1 := rfl

/-- Deletes row `i` from `X : Matrix (Fin s) n α`. -/
def dropRow {s : ℕ} {n : Type*} {α : Type*} (X : Matrix (Fin s) n α) (i : Fin s) :
    Matrix {k : Fin s // k ≠ i} n α :=
  X.submatrix (Function.Embedding.subtype (· ≠ i)) id

/-- Definitional expansion of `dropRow`. -/
theorem dropRow_def {s : ℕ} {n : Type*} {α : Type*} (X : Matrix (Fin s) n α) (i : Fin s) :
    dropRow X i = X.submatrix (Function.Embedding.subtype (· ≠ i)) id := rfl

/-- Entrywise evaluation of `dropRow`. -/
@[simp, grind =] theorem dropRow_apply {s : ℕ} {n : Type*} {α : Type*}
    (X : Matrix (Fin s) n α) (i : Fin s) (a : {k : Fin s // k ≠ i}) (b : n) :
    dropRow X i a b = X a.1 b := rfl

/-- Deletes row `i` and column `j` from `X : Matrix (Fin r) (Fin s) α`. -/
def dropRowCol {r s : ℕ} {α : Type*} (X : Matrix (Fin r) (Fin s) α) (i : Fin r) (j : Fin s) :
    Matrix {k : Fin r // k ≠ i} {k : Fin s // k ≠ j} α :=
  X.submatrix (Function.Embedding.subtype (· ≠ i)) (Function.Embedding.subtype (· ≠ j))

/-- Definitional expansion of `dropRowCol`. -/
theorem dropRowCol_def {r s : ℕ} {α : Type*} (X : Matrix (Fin r) (Fin s) α) (i : Fin r)
    (j : Fin s) :
    dropRowCol X i j =
      X.submatrix (Function.Embedding.subtype (· ≠ i)) (Function.Embedding.subtype (· ≠ j)) :=
  rfl

/-- Entrywise evaluation of `dropRowCol`. -/
@[simp, grind =] theorem dropRowCol_apply {r s : ℕ} {α : Type*}
    (X : Matrix (Fin r) (Fin s) α) (i : Fin r) (j : Fin s)
    (a : {k : Fin r // k ≠ i}) (b : {k : Fin s // k ≠ j}) :
    dropRowCol X i j a b = X a.1 b.1 := rfl

/-- Conjugate transposition intertwines `dropCol` and `dropRow`. -/
theorem conjTranspose_dropCol {m : Type*} {s : ℕ} {α : Type*} [Star α]
    (X : Matrix m (Fin s) α) (j : Fin s) :
    (dropCol X j)ᴴ = dropRow Xᴴ j := rfl

/-- Conjugate transposition intertwines `dropRow` and `dropCol`. -/
theorem conjTranspose_dropRow {s : ℕ} {n : Type*} {α : Type*} [Star α]
    (X : Matrix (Fin s) n α) (i : Fin s) :
    (dropRow X i)ᴴ = dropCol Xᴴ i := rfl

/-- Conjugate transposition swaps the deleted indices of `dropRowCol`. -/
theorem conjTranspose_dropRowCol {r s : ℕ} {α : Type*} [Star α]
    (X : Matrix (Fin r) (Fin s) α) (i : Fin r) (j : Fin s) :
    (dropRowCol X i j)ᴴ = dropRowCol Xᴴ j i := rfl

/-- Deleting row `i` and column `j` equals deleting column `j` first and then row `i`. -/
theorem dropRowCol_eq_dropRow_dropCol {r s : ℕ} {α : Type*}
    (X : Matrix (Fin r) (Fin s) α) (i : Fin r) (j : Fin s) :
    dropRowCol X i j = dropRow (dropCol X j) i := rfl

/-- Deleting row `i` and column `j` equals deleting row `i` first and then column `j`. -/
theorem dropRowCol_eq_dropCol_dropRow {r s : ℕ} {α : Type*}
    (X : Matrix (Fin r) (Fin s) α) (i : Fin r) (j : Fin s) :
    dropRowCol X i j = dropCol (dropRow X i) j := rfl

/-- Deleting column `j` from `A * B` drops column `j` from `B`. -/
theorem dropCol_mul_left {l m : Type*} {s : ℕ} {α : Type*} [Fintype m]
    [NonUnitalNonAssocSemiring α] (A : Matrix l m α) (B : Matrix m (Fin s) α) (j : Fin s) :
    dropCol (A * B) j = A * dropCol B j := by
  ext a b; simp [Matrix.mul_apply]

/-- Deleting row `i` from `A * B` drops row `i` from `A`. -/
theorem mul_dropRow_right {s : ℕ} {m n : Type*} {α : Type*} [Fintype m]
    [NonUnitalNonAssocSemiring α] (A : Matrix (Fin s) m α) (B : Matrix m n α) (i : Fin s) :
    dropRow (A * B) i = dropRow A i * B := by
  ext a b; simp [Matrix.mul_apply]

/-- Deleting row `i` and column `j` of `Φᴴ * A * Ω` drops column `i` of `Φ` and column `j`
of `Ω`. -/
theorem dropRowCol_conjTranspose_mul_mul {m n : Type*} {r s : ℕ} {α : Type*}
    [Fintype m] [Fintype n] [Semiring α] [StarRing α]
    (Φ : Matrix m (Fin r) α) (A : Matrix m n α) (Ω : Matrix n (Fin s) α)
    (i : Fin r) (j : Fin s) :
    dropRowCol (Φᴴ * A * Ω) i j = (dropCol Φ i)ᴴ * A * dropCol Ω j := by
  rw [dropRowCol_eq_dropRow_dropCol, dropCol_mul_left, Matrix.mul_assoc, mul_dropRow_right,
    ← conjTranspose_dropCol, ← Matrix.mul_assoc]

end SubmatrixDeletion

section ColMask

/-- Coordinate mask deleting column `j` from `Fin s`. -/
def colMask {s : ℕ} (𝕜 : Type*) [Semiring 𝕜] [DecidableEq (Fin s)] (j : Fin s) :
    Matrix (Fin s) {k : Fin s // k ≠ j} 𝕜 :=
  (1 : Matrix (Fin s) (Fin s) 𝕜).submatrix id (Function.Embedding.subtype (· ≠ j))

/-- Definitional expansion of `colMask`. -/
theorem colMask_def {s : ℕ} (𝕜 : Type*) [Semiring 𝕜] [DecidableEq (Fin s)] (j : Fin s) :
    colMask 𝕜 j =
      (1 : Matrix (Fin s) (Fin s) 𝕜).submatrix id (Function.Embedding.subtype (· ≠ j)) := rfl

/-- Entrywise evaluation of `colMask`. -/
@[simp, grind =] theorem colMask_apply {s : ℕ} (𝕜 : Type*) [Semiring 𝕜]
    [DecidableEq (Fin s)] (j i : Fin s) (k : {x : Fin s // x ≠ j}) :
    colMask 𝕜 j i k = if i = k.1 then 1 else 0 := rfl

/-- The columns of `colMask 𝕜 j` are orthonormal: `(colMask 𝕜 j)ᴴ * colMask 𝕜 j = 1`. -/
theorem conjTranspose_colMask_mul_colMask {s : ℕ} (𝕜 : Type*) [Semiring 𝕜] [StarRing 𝕜]
    [DecidableEq (Fin s)] (j : Fin s) :
    (colMask 𝕜 j)ᴴ * colMask 𝕜 j = 1 := by
  ext a b
  rw [Matrix.mul_apply, Finset.sum_eq_single a.1]
  · by_cases hab : a = b
    · subst hab; simp
    · have hne : a.1 ≠ b.1 := fun h ↦ hab (Subtype.ext h)
      simp [hab, hne]
  · intro x _ hx
    simp [hx]
  · intro h; exact absurd (Finset.mem_univ a.1) h

/-- Outer product of `colMask 𝕜 j`: `colMask 𝕜 j * (colMask 𝕜 j)ᴴ = 1 - Matrix.single j j 1`. -/
theorem colMask_mul_conjTranspose_colMask {s : ℕ} (𝕜 : Type*) [Ring 𝕜] [StarRing 𝕜]
    [DecidableEq (Fin s)] (j : Fin s) :
    colMask 𝕜 j * (colMask 𝕜 j)ᴴ = 1 - Matrix.single j j 1 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.single_apply]
  simp_rw [Matrix.conjTranspose_apply]
  by_cases ha : a = j
  · subst ha
    have hzero : ∑ x : {k : Fin s // k ≠ a}, colMask 𝕜 a a x * star (colMask 𝕜 a b x) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by simp [Ne.symm x.2]
    rw [hzero]
    split_ifs with hab hjj <;> simp_all
  · rw [Finset.sum_eq_single ⟨a, ha⟩]
    · by_cases hab : a = b
      · subst hab; simp [Ne.symm ha]
      · by_cases haj : j = a
        · exact absurd haj.symm ha
        · simp [hab, Ne.symm hab, haj]
    · intro x _ hx
      have hax : a ≠ x.1 := fun h ↦ hx (Subtype.ext h.symm)
      simp [hax]
    · intro h; exact absurd (Finset.mem_univ (⟨a, ha⟩ : {k : Fin s // k ≠ j})) h

/-- Right-multiplying by `colMask 𝕜 j` deletes column `j`. -/
theorem mul_colMask_eq_dropCol {m : Type*} {s : ℕ} (𝕜 : Type*) [Semiring 𝕜]
    [DecidableEq (Fin s)] (X : Matrix m (Fin s) 𝕜) (j : Fin s) :
    X * colMask 𝕜 j = dropCol X j := by
  ext a b
  rw [Matrix.mul_apply, dropCol_apply, Finset.sum_eq_single b.1]
  · simp
  · intro x _ hx; simp [hx]
  · intro h; exact absurd (Finset.mem_univ b.1) h

/-- Left-multiplying by `(colMask 𝕜 i)ᴴ` deletes row `i`. -/
theorem conjTranspose_colMask_mul_eq_dropRow {s : ℕ} {n : Type*} (𝕜 : Type*) [Semiring 𝕜]
    [StarRing 𝕜] [DecidableEq (Fin s)] (Y : Matrix (Fin s) n 𝕜) (i : Fin s) :
    (colMask 𝕜 i)ᴴ * Y = dropRow Y i := by
  ext a b
  rw [Matrix.mul_apply, dropRow_apply, Finset.sum_eq_single a.1]
  · simp
  · intro x _ hx; simp [hx]
  · intro h; exact absurd (Finset.mem_univ a.1) h

/-- Two-sided multiplication by `(colMask 𝕜 i)ᴴ` and `colMask 𝕜 j` yields `dropRowCol H i j`. -/
theorem conjTranspose_colMask_mul_mul_colMask {r s : ℕ} (𝕜 : Type*) [Semiring 𝕜] [StarRing 𝕜]
    [DecidableEq (Fin r)] [DecidableEq (Fin s)] (H : Matrix (Fin r) (Fin s) 𝕜)
    (i : Fin r) (j : Fin s) :
    (colMask 𝕜 i)ᴴ * H * colMask 𝕜 j = dropRowCol H i j := by
  rw [conjTranspose_colMask_mul_eq_dropRow, mul_colMask_eq_dropCol, dropRowCol_eq_dropCol_dropRow]

/-- Entrywise action of `colMask 𝕜 j` on a vector `v : {k : Fin s // k ≠ j} → 𝕜`. -/
theorem mulVec_colMask_apply {s : ℕ} (𝕜 : Type*) [Semiring 𝕜] [DecidableEq (Fin s)]
    (j : Fin s) (v : {k : Fin s // k ≠ j} → 𝕜) (i : Fin s) :
    (colMask 𝕜 j *ᵥ v) i = if hi : i ≠ j then v ⟨i, hi⟩ else 0 := by
  rw [Matrix.mulVec, dotProduct]
  split_ifs with hi
  · rw [Finset.sum_eq_single ⟨i, hi⟩]
    · simp
    · intro x _ hx
      have hix : i ≠ x.1 := fun h ↦ hx (Subtype.ext h.symm)
      simp [hix]
    · intro h; exact absurd (Finset.mem_univ (⟨i, hi⟩ : {k : Fin s // k ≠ j})) h
  · push Not at hi
    subst hi
    exact Finset.sum_eq_zero fun x _ ↦ by simp [Ne.symm x.2]

/-- Entrywise action of `(colMask 𝕜 j)ᴴ` on a vector `w : Fin s → 𝕜`. -/
theorem conjTranspose_colMask_mulVec_apply {s : ℕ} (𝕜 : Type*) [Semiring 𝕜] [StarRing 𝕜]
    [DecidableEq (Fin s)] (j : Fin s) (w : Fin s → 𝕜) (k : {x : Fin s // x ≠ j}) :
    ((colMask 𝕜 j)ᴴ *ᵥ w) k = w k.1 := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single k.1]
  · simp
  · intro x _ hx; simp [hx]
  · intro h; exact absurd (Finset.mem_univ k.1) h

end ColMask

/-! ### 2. Entrywise Schur complements and matrix decompositions -/

section SchurAndDecompositions

private lemma pinv_of_unit_matrix {𝕜 : Type*} [Field 𝕜] [PartialOrder 𝕜] [StarRing 𝕜]
    [StarOrderedRing 𝕜] (c : 𝕜) :
    (Matrix.of fun _ _ : Unit ↦ c).pinv = Matrix.of fun _ _ : Unit ↦ c⁻¹ := by
  by_cases hc : c = 0
  · subst hc
    have h0 : (Matrix.of fun _ _ : Unit ↦ (0 : 𝕜)) = 0 := by ext a b; rfl
    rw [h0, Matrix.pinv_zero, inv_zero]
    rfl
  · rw [Matrix.pinv_eq_iff_isMoorePenroseInverse, Matrix.isMoorePenroseInverse_iff]
    have hMG : (Matrix.of fun _ _ : Unit ↦ c) * (Matrix.of fun _ _ : Unit ↦ c⁻¹) = 1 := by
      ext a b; simp [Matrix.mul_apply, mul_inv_cancel₀ hc]
    have hGM : (Matrix.of fun _ _ : Unit ↦ c⁻¹) * (Matrix.of fun _ _ : Unit ↦ c) = 1 := by
      ext a b; simp [Matrix.mul_apply, inv_mul_cancel₀ hc]
    refine ⟨?_, ?_, hMG ▸ Matrix.isHermitian_one, hGM ▸ Matrix.isHermitian_one⟩
    · rw [hMG, Matrix.one_mul]
    · rw [hGM, Matrix.one_mul]

/-- The entrywise Schur complement of `X : Matrix (Fin r) (Fin s) 𝕜` with respect to entry
`(i, j)`, defined as `dropRowCol X i j - X_{-i,j} * [X_{i,j}]⁺ * X_{i,-j}`. -/
noncomputable def entrySchurComplement {r s : ℕ} {𝕜 : Type*}
    [Field 𝕜] [PartialOrder 𝕜] [StarRing 𝕜] [StarOrderedRing 𝕜]
    (X : Matrix (Fin r) (Fin s) 𝕜) (i : Fin r) (j : Fin s) :
    Matrix {k : Fin r // k ≠ i} {k : Fin s // k ≠ j} 𝕜 :=
  dropRowCol X i j -
    (Matrix.of fun (a : {k : Fin r // k ≠ i}) (_ : Unit) ↦ X a.1 j) *
      (Matrix.of fun _ _ : Unit ↦ X i j).pinv *
      (Matrix.of fun (_ : Unit) (b : {k : Fin s // k ≠ j}) ↦ X i b.1)

/-- Definitional expansion of `entrySchurComplement`. -/
theorem entrySchurComplement_def {r s : ℕ} {𝕜 : Type*}
    [Field 𝕜] [PartialOrder 𝕜] [StarRing 𝕜] [StarOrderedRing 𝕜]
    (X : Matrix (Fin r) (Fin s) 𝕜) (i : Fin r) (j : Fin s) :
    entrySchurComplement X i j =
      dropRowCol X i j -
        (Matrix.of fun (a : {k : Fin r // k ≠ i}) (_ : Unit) ↦ X a.1 j) *
          (Matrix.of fun _ _ : Unit ↦ X i j).pinv *
          (Matrix.of fun (_ : Unit) (b : {k : Fin s // k ≠ j}) ↦ X i b.1) := rfl

/-- Entrywise formula for `entrySchurComplement`. -/
@[simp, grind =] theorem entrySchurComplement_apply {r s : ℕ} {𝕜 : Type*}
    [Field 𝕜] [PartialOrder 𝕜] [StarRing 𝕜] [StarOrderedRing 𝕜]
    (X : Matrix (Fin r) (Fin s) 𝕜) (i : Fin r) (j : Fin s)
    (a : {k : Fin r // k ≠ i}) (b : {k : Fin s // k ≠ j}) :
    entrySchurComplement X i j a b = X a.1 b.1 - X a.1 j * (X i j)⁻¹ * X i b.1 := by
  rw [entrySchurComplement_def, pinv_of_unit_matrix]
  simp [Matrix.mul_apply]

/-- Thin QR factorization for an `m × n` matrix over `ℝ` or `ℂ`: there exist `Q` with unitary
columns and upper trapezoidal `R` of inner dimension `d = min (Fintype.card m) n` such that
`X = Q * R`. -/
theorem exists_qr_decomposition {m 𝕜 : Type*} {n : ℕ} [RCLike 𝕜] [Fintype m]
    (X : Matrix m (Fin n) 𝕜) :
    let d := min (Fintype.card m) (Fintype.card (Fin n))
    ∃ (Q : Matrix m (Fin d) 𝕜) (R : Matrix (Fin d) (Fin n) 𝕜),
      Q.IsUnitaryCols ∧ R.IsUpperTrapezoidal ∧ X = Q * R := by
  intro d
  let m' := Fintype.card m
  have hdm : d ≤ m' := min_le_left m' (Fintype.card (Fin n))
  let eₘ : m ≃ Fin m' := Fintype.equivFin m
  let X' : Matrix (Fin m') (Fin n) 𝕜 := X.submatrix eₘ.symm id
  obtain ⟨Q₀, hQ₀, R₀, hR₀_trap, -, hX'⟩ := Matrix.exists_qr_factorization X'
  let Q : Matrix m (Fin d) 𝕜 := Q₀.submatrix eₘ (Fin.castLE hdm)
  let R : Matrix (Fin d) (Fin n) 𝕜 := R₀.submatrix (Fin.castLE hdm) id
  refine ⟨Q, R, ?_, ?_, ?_⟩
  · rw [Matrix.isUnitaryCols_iff]
    ext i j
    have hQQ : (Q₀ᴴ * Q₀) (Fin.castLE hdm i) (Fin.castLE hdm j) =
        (1 : Matrix (Fin m') (Fin m') 𝕜) (Fin.castLE hdm i) (Fin.castLE hdm j) := by
      rw [← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp hQ₀]
    rw [Matrix.mul_apply, Matrix.one_apply] at hQQ
    simp only [Fin.castLE_inj] at hQQ
    rw [Matrix.mul_apply, Matrix.one_apply, ← hQQ]
    refine Fintype.sum_equiv eₘ
      (fun x ↦ (Qᴴ) i x * Q x j)
      (fun y ↦ (Q₀ᴴ) (Fin.castLE hdm i) y * Q₀ y (Fin.castLE hdm j))
      fun x ↦ rfl
  · rw [Matrix.isUpperTrapezoidal_iff]
    intro i j hji
    exact (Matrix.isUpperTrapezoidal_iff.mp hR₀_trap) (Fin.castLE hdm i) j (by simpa using hji)
  · ext i j
    have hij := congr_fun₂ hX' (eₘ i) j
    simp only [X', Matrix.submatrix_apply, Equiv.symm_apply_apply, id_eq] at hij
    rw [hij, Matrix.mul_apply, Matrix.mul_apply]
    have hsub : Finset.univ.image (Fin.castLE hdm) ⊆ (Finset.univ : Finset (Fin m')) :=
      Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image fun a _ b _ hab ↦ Fin.castLE_injective hdm hab]
      rfl
    · intro k _ hk
      have hdk : d ≤ (k : ℕ) := by
        by_contra hlt
        exact hk (Finset.mem_image.mpr ⟨⟨k, Nat.lt_of_not_le hlt⟩, Finset.mem_univ _, rfl⟩)
      have hnk : n ≤ (k : ℕ) := by
        have hklt : (k : ℕ) < m' := k.isLt
        have hdmin : d = min m' n := by dsimp [d, m']; simp
        omega
      rw [(Matrix.isUpperTrapezoidal_iff.mp hR₀_trap) k j (lt_of_lt_of_le j.isLt hnk), mul_zero]

/-- Full unitary singular value decomposition for a square `n × n` matrix over `ℝ` or `ℂ`. -/
theorem exists_square_svd {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (X : Matrix (Fin n) (Fin n) 𝕜) :
    ∃ U V : Matrix.unitaryGroup (Fin n) 𝕜,
      X = (U : Matrix (Fin n) (Fin n) 𝕜) *
        Matrix.diagonal (fun i : Fin n ↦ ((Matrix.toEuclideanLin X).singularValues i : 𝕜)) *
        (V : Matrix (Fin n) (Fin n) 𝕜)ᴴ := by
  obtain ⟨U, V, hX⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary X
  refine ⟨U, star V, ?_⟩
  simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
    using hX

/-- Ordered thin real singular value decomposition for an `m × n` real matrix `X`: there exist
orthonormal-column factors `U`, `V` and antitone nonnegative singular values `σ` of length
`d = min (Fintype.card m) (Fintype.card n)` such that `X = U * Matrix.diagonal σ * Vᴴ`. -/
theorem exists_rectangular_svd {m n : Type*} [Fintype m] [Fintype n] (X : Matrix m n ℝ) :
    let d := min (Fintype.card m) (Fintype.card n)
    ∃ (U : Matrix m (Fin d) ℝ) (σ : Fin d → ℝ) (V : Matrix n (Fin d) ℝ),
      Uᴴ * U = 1 ∧ Vᴴ * V = 1 ∧ Antitone σ ∧ (∀ i, 0 ≤ σ i) ∧
        X = U * Matrix.diagonal σ * Vᴴ := by
  intro d
  let eₘ : m ≃ Fin (Fintype.card m) := Fintype.equivFin m
  let eₙ : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  let X' : Matrix (Fin (Fintype.card m)) (Fin (Fintype.card n)) ℝ :=
    X.submatrix eₘ.symm eₙ.symm
  obtain ⟨D, hD⟩ := Matrix.exists_orderedThinSVD X'
  rcases (D.isOrderedThinSVD_iff X').mp hD with ⟨hcomp, hanti⟩
  rcases (D.isCompactSVD_iff X').mp hcomp with ⟨hU', hV', hnonneg, hX'⟩
  let U : Matrix m (Fin d) ℝ := D.U.submatrix eₘ id
  let V : Matrix n (Fin d) ℝ := D.V.submatrix eₙ id
  refine ⟨U, D.s, V, ?_, ?_, hanti, hnonneg, ?_⟩
  · ext a b
    rw [Matrix.mul_apply, ← congr_fun₂ hU' a b, Matrix.mul_apply]
    refine Fintype.sum_equiv eₘ (fun i ↦ (Uᴴ) a i * U i b)
      (fun k ↦ (D.Uᵀ) a k * D.U k b) fun i ↦ rfl
  · ext a b
    rw [Matrix.mul_apply, ← congr_fun₂ hV' a b, Matrix.mul_apply]
    refine Fintype.sum_equiv eₙ (fun j ↦ (Vᴴ) a j * V j b)
      (fun k ↦ (D.Vᵀ) a k * D.V k b) fun j ↦ rfl
  · ext i j
    have hij := congr_fun₂ hX' (eₘ i) (eₙ j)
    simp only [X', Matrix.submatrix_apply, Equiv.symm_apply_apply] at hij
    rw [hij, Matrix.CompactSVD.eval_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, star_trivial]
    rfl

end SchurAndDecompositions

/-! ### 3. Symmetric Nyström approximation and Leave-One-Out (LOO) error estimators -/

section NystromAndLOO

open scoped Matrix.Norms.Frobenius

/-- The symmetric Nyström approximation `(A * S) * (Sᴴ * (A * S))⁺ * (A * S)ᴴ` of `A` with
sketch `S`. -/
noncomputable def nystromSketch {n s : Type*} {𝕜 : Type*}
    [Field 𝕜] [PartialOrder 𝕜] [StarRing 𝕜] [StarOrderedRing 𝕜] [Fintype n] [Fintype s]
    (A : Matrix n n 𝕜) (S : Matrix n s 𝕜) : Matrix n n 𝕜 :=
  Matrix.sketchNystromApprox S (A * S)

/-- Definitional expansion of `nystromSketch`. -/
theorem nystromSketch_def {n s : Type*} {𝕜 : Type*}
    [Field 𝕜] [PartialOrder 𝕜] [StarRing 𝕜] [StarOrderedRing 𝕜] [Fintype n] [Fintype s]
    (A : Matrix n n 𝕜) (S : Matrix n s 𝕜) :
    nystromSketch A S = Matrix.sketchNystromApprox S (A * S) := rfl

/-- The Nyström approximation of a Hermitian matrix is Hermitian. -/
theorem isHermitian_nystromSketch {n s : Type*} {𝕜 : Type*}
    [Field 𝕜] [PartialOrder 𝕜] [StarRing 𝕜] [StarOrderedRing 𝕜] [Fintype n] [Fintype s]
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) (S : Matrix n s 𝕜) :
    (nystromSketch A S).IsHermitian := by
  rw [nystromSketch_def]
  refine Matrix.isHermitian_sketchNystromApprox ?_
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hA.eq, Matrix.mul_assoc]

/-- The leave-one-column-out Nyström replicate `nystromSketch A (dropCol Ω j)`. -/
noncomputable def nystromLeaveCol {n : Type*} {s : ℕ} {𝕜 : Type*}
    [Field 𝕜] [PartialOrder 𝕜] [StarRing 𝕜] [StarOrderedRing 𝕜] [Fintype n]
    (A : Matrix n n 𝕜) (Ω : Matrix n (Fin s) 𝕜) (j : Fin s) : Matrix n n 𝕜 :=
  nystromSketch A (dropCol Ω j)

/-- Definitional expansion of `nystromLeaveCol`. -/
theorem nystromLeaveCol_def {n : Type*} {s : ℕ} {𝕜 : Type*}
    [Field 𝕜] [PartialOrder 𝕜] [StarRing 𝕜] [StarOrderedRing 𝕜] [Fintype n]
    (A : Matrix n n 𝕜) (Ω : Matrix n (Fin s) 𝕜) (j : Fin s) :
    nystromLeaveCol A Ω j = nystromSketch A (dropCol Ω j) := rfl

/-- For a Hermitian block matrix `X = Matrix.fromBlocks X₁₁ X₁₂ X₁₂ᴴ X₂₂` with `IsUnit X₁₁` and
coordinate sketch `S = Matrix.fromRows 1 0`, the Nyström error `X - nystromSketch X S` equals
`Matrix.fromBlocks 0 0 0 (X₂₂ - X₁₂ᴴ * X₁₁⁻¹ * X₁₂)`. -/
theorem sub_nystromSketch_fromBlocks {p q 𝕜 : Type*}
    [Field 𝕜] [PartialOrder 𝕜] [StarRing 𝕜] [StarOrderedRing 𝕜]
    [Fintype p] [Fintype q] [DecidableEq p]
    (X₁₁ : Matrix p p 𝕜) (X₁₂ : Matrix p q 𝕜) (X₂₂ : Matrix q q 𝕜)
    (hHerm : (Matrix.fromBlocks X₁₁ X₁₂ X₁₂ᴴ X₂₂).IsHermitian) (hUnit : IsUnit X₁₁) :
    let X : Matrix (p ⊕ q) (p ⊕ q) 𝕜 := Matrix.fromBlocks X₁₁ X₁₂ X₁₂ᴴ X₂₂
    let S : Matrix (p ⊕ q) p 𝕜 := Matrix.fromRows 1 0
    X - nystromSketch X S = Matrix.fromBlocks 0 0 0 (X₂₂ - X₁₂ᴴ * X₁₁⁻¹ * X₁₂) := by
  intro X S
  have hX₁₁ : X₁₁ᴴ = X₁₁ := (Matrix.isHermitian_fromBlocks_iff.mp hHerm).1.eq
  have hdet : IsUnit X₁₁.det := (Matrix.isUnit_iff_isUnit_det X₁₁).mp hUnit
  have hXS : X * S = Matrix.fromRows X₁₁ X₁₂ᴴ := by
    simp [X, S, Matrix.fromBlocks_mul_fromRows]
  have hSXS : Sᴴ * (X * S) = X₁₁ := by
    rw [hXS]
    simp [S, Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose, Matrix.fromCols_mul_fromRows]
  have hXSH : (X * S)ᴴ = Matrix.fromCols X₁₁ X₁₂ := by
    rw [hXS, Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose, hX₁₁,
      Matrix.conjTranspose_conjTranspose]
  rw [nystromSketch_def, Matrix.sketchNystromApprox_def, hSXS, Matrix.IsUnit.pinv_eq_inv hUnit,
    hXSH, hXS, Matrix.fromRows_mul, Matrix.fromRows_mul_fromCols,
    Matrix.mul_nonsing_inv X₁₁ hdet, Matrix.one_mul, Matrix.mul_assoc X₁₂ᴴ,
    Matrix.nonsing_inv_mul X₁₁ hdet, Matrix.mul_one]
  ext (i | i) (j | j) <;> simp [X]

/-- When `A : Matrix n n 𝕜` is positive definite and `Ω : Matrix n (Fin s) 𝕜` has injective
column-vector action, `Ωᴴ * A * Ω` is positive definite and invertible, and every diagonal entry of
`(Ωᴴ * A * Ω)⁻¹` has strictly positive real part and is nonzero. -/
theorem pos_re_diag_inv_of_posDef {n 𝕜 : Type*} {s : ℕ} [RCLike 𝕜] [Fintype n]
    {A : Matrix n n 𝕜} (hA : A.PosDef) {Ω : Matrix n (Fin s) 𝕜}
    (hΩ : Function.Injective Ω.mulVec) :
    (Ωᴴ * A * Ω).PosDef ∧ IsUnit (Ωᴴ * A * Ω) ∧
      ∀ j : Fin s, 0 < RCLike.re (((Ωᴴ * A * Ω)⁻¹) j j) ∧ ((Ωᴴ * A * Ω)⁻¹) j j ≠ 0 := by
  have hHerm : (Ωᴴ * A * Ω).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hA.1.eq, Matrix.mul_assoc]
  have hH : (Ωᴴ * A * Ω).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
    have hΩx : Ω *ᵥ x ≠ 0 := fun h0 ↦ hx (hΩ (h0.trans Ω.mulVec_zero.symm))
    have hquad : star x ⬝ᵥ (Ωᴴ * A * Ω) *ᵥ x = star (Ω *ᵥ x) ⬝ᵥ A *ᵥ (Ω *ᵥ x) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_conjTranspose, star_star]
    rw [hquad]
    exact hA.dotProduct_mulVec_pos hΩx
  refine ⟨hH, hH.isUnit, fun j ↦ ?_⟩
  have hdiag : (0 : 𝕜) < ((Ωᴴ * A * Ω)⁻¹) j j := hH.inv.diag_pos
  exact ⟨(RCLike.pos_iff.mp hdiag).1, hdiag.ne'⟩

private lemma isHermitian_inv_of_isHermitian {s : ℕ} {𝕜 : Type*} [Field 𝕜] [StarRing 𝕜]
    {H : Matrix (Fin s) (Fin s) 𝕜} (hHerm : H.IsHermitian) : (H⁻¹).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_nonsing_inv, hHerm.eq]

/-- **Rank-one downdate formula for leave-one-column-out Nyström replicates.** If `A.IsHermitian`,
`IsUnit (Ωᴴ * A * Ω)`, and `((Ωᴴ * A * Ω)⁻¹) j j ≠ 0`, then for `H := Ωᴴ * A * Ω` and
`t j i := (A * Ω * H⁻¹) i j`,
`nystromLeaveCol A Ω j = nystromSketch A Ω - ((H⁻¹) j j)⁻¹ • vecMulVec (t j) (star (t j))`. -/
theorem nystromLeaveCol_eq_sub_rankOne {n 𝕜 : Type*} {s : ℕ}
    [Field 𝕜] [PartialOrder 𝕜] [StarRing 𝕜] [StarOrderedRing 𝕜] [Fintype n]
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) {Ω : Matrix n (Fin s) 𝕜}
    (hH : IsUnit (Ωᴴ * A * Ω)) {j : Fin s} (hj : ((Ωᴴ * A * Ω)⁻¹) j j ≠ 0) :
    let H := Ωᴴ * A * Ω
    let t : Fin s → n → 𝕜 := fun j i ↦ (A * Ω * H⁻¹) i j
    nystromLeaveCol A Ω j =
      nystromSketch A Ω - ((H⁻¹) j j)⁻¹ • Matrix.vecMulVec (t j) (star (t j)) := by
  intro H t
  let M : Matrix (Fin s) {k : Fin s // k ≠ j} 𝕜 := colMask 𝕜 j
  let H_j : Matrix {k : Fin s // k ≠ j} {k : Fin s // k ≠ j} 𝕜 :=
    (dropCol Ω j)ᴴ * (A * dropCol Ω j)
  let P : Matrix (Fin s) (Fin s) 𝕜 :=
    H⁻¹ - ((H⁻¹) j j)⁻¹ • Matrix.vecMulVec (fun a ↦ (H⁻¹) a j) (fun b ↦ (H⁻¹) j b)
  let G : Matrix {k : Fin s // k ≠ j} {k : Fin s // k ≠ j} 𝕜 := Mᴴ * P * M
  have hdet : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hH
  have hHH_inv : H * H⁻¹ = 1 := Matrix.mul_nonsing_inv H hdet
  have hP_row : ∀ b : Fin s, P j b = 0 := fun b ↦ by
    simp only [P, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    rw [inv_mul_cancel_left₀ hj, sub_self]
  have hP_col : ∀ a : Fin s, P a j = 0 := fun a ↦ by
    simp only [P, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    rw [mul_comm ((H⁻¹) a j) ((H⁻¹) j j), inv_mul_cancel_left₀ hj, sub_self]
  have hP_single : P * Matrix.single j j (1 : 𝕜) = 0 := by
    ext a b
    rw [Matrix.mul_apply, Matrix.zero_apply]
    by_cases hb : b = j
    · subst hb
      rw [Finset.sum_eq_single b]
      · simp [hP_col a]
      · intro x _ hx
        simp only [Matrix.single_apply, hx.symm, false_and, ↓reduceIte, mul_zero]
      · intro h; exact absurd (Finset.mem_univ b) h
    · exact Finset.sum_eq_zero fun x _ ↦ by
        simp only [Matrix.single_apply, Ne.symm hb, and_false, ↓reduceIte, mul_zero]
  have hsingle_P : Matrix.single j j (1 : 𝕜) * P = 0 := by
    ext a b
    rw [Matrix.mul_apply, Matrix.zero_apply]
    by_cases ha : a = j
    · subst ha
      rw [Finset.sum_eq_single a]
      · simp [hP_row b]
      · intro x _ hx
        simp only [Matrix.single_apply, hx.symm, and_false, ↓reduceIte, zero_mul]
      · intro h; exact absurd (Finset.mem_univ a) h
    · exact Finset.sum_eq_zero fun x _ ↦ by
        simp only [Matrix.single_apply, Ne.symm ha, false_and, ↓reduceIte, zero_mul]
  have hMG : M * G * Mᴴ = P := by
    calc M * (Mᴴ * P * M) * Mᴴ
        = (M * Mᴴ) * P * (M * Mᴴ) := by simp only [Matrix.mul_assoc]
      _ = (1 - Matrix.single j j 1) * P * (1 - Matrix.single j j 1) := by
            rw [colMask_mul_conjTranspose_colMask]
      _ = (P - Matrix.single j j 1 * P) * (1 - Matrix.single j j 1) := by
            rw [Matrix.sub_mul, Matrix.one_mul]
      _ = P - P * Matrix.single j j 1 := by
            rw [hsingle_P, sub_zero, Matrix.mul_sub, Matrix.mul_one]
      _ = P := by rw [hP_single, sub_zero]
  have hHj_eq : H_j = Mᴴ * H * M := by
    dsimp only [H_j]
    rw [← mul_colMask_eq_dropCol 𝕜 Ω j, Matrix.conjTranspose_mul]
    simp only [M, H, Matrix.mul_assoc]
  have hMHP : Mᴴ * (H * P) = Mᴴ := by
    ext a' b
    simp only [P, Matrix.mul_sub, Matrix.mul_smul, hHH_inv, Matrix.mul_one, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul]
    have hterm : (Mᴴ * (H * Matrix.vecMulVec (fun a ↦ (H⁻¹) a j) (fun b ↦ (H⁻¹) j b))) a' b =
        0 := by
      rw [← Matrix.mul_assoc, Matrix.mul_apply]
      simp_rw [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      have hsum : (∑ x : Fin s, (star (M z a') * H z x) * ((H⁻¹) x j * (H⁻¹) j b)) =
          star (M z a') * ((H * H⁻¹) z j) * (H⁻¹) j b := by
        rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ ↦ by ring
      rw [hsum, hHH_inv, Matrix.one_apply]
      by_cases hzj : z = j
      · subst hzj; simp [M, Ne.symm a'.2]
      · simp [hzj]
    rw [hterm, mul_zero, sub_zero]
  have hH1P : H * (1 - Matrix.single j j 1) * P = H * P := by
    calc H * (1 - Matrix.single j j 1) * P
        = H * ((1 - Matrix.single j j 1) * P) := Matrix.mul_assoc _ _ _
      _ = H * (P - Matrix.single j j 1 * P) := by rw [Matrix.sub_mul, Matrix.one_mul]
      _ = H * P := by rw [hsingle_P, sub_zero]
  have hHG : H_j * G = 1 := by
    calc H_j * G
        = Mᴴ * (H * (M * Mᴴ) * P) * M := by simp only [hHj_eq, G, Matrix.mul_assoc]
      _ = Mᴴ * (H * (1 - Matrix.single j j 1) * P) * M := by
            rw [colMask_mul_conjTranspose_colMask]
      _ = Mᴴ * (H * P) * M := by rw [hH1P]
      _ = Mᴴ * M := by rw [hMHP]
      _ = 1 := conjTranspose_colMask_mul_colMask 𝕜 j
  have hdet_prod : H_j.det * G.det = 1 := by rw [← Matrix.det_mul, hHG, Matrix.det_one]
  have hHj_det : IsUnit H_j.det := IsUnit.of_mul_eq_one G.det (mul_comm H_j.det G.det ▸ hdet_prod)
  have hHj_unit : IsUnit H_j := (Matrix.isUnit_iff_isUnit_det H_j).mpr hHj_det
  have hHj_pinv : H_j.pinv = G := by
    rw [Matrix.IsUnit.pinv_eq_inv hHj_unit, Matrix.inv_eq_right_inv hHG]
  have hH_herm : H.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hA.eq, ← Matrix.mul_assoc]
  have hHinv_herm : (H⁻¹).IsHermitian := isHermitian_inv_of_isHermitian hH_herm
  have hvec : (A * Ω) * Matrix.vecMulVec (fun a ↦ (H⁻¹) a j) (fun b ↦ (H⁻¹) j b) * (A * Ω)ᴴ =
      Matrix.vecMulVec (t j) (star (t j)) := by
    ext i i'
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.conjTranspose_apply, t,
      Pi.star_apply]
    have hconj : ∀ b : Fin s, (H⁻¹) j b = star ((H⁻¹) b j) := fun b ↦
      (congr_fun₂ hHinv_herm.eq j b).symm
    calc ∑ b : Fin s,
          (∑ a : Fin s, (A * Ω) i a * ((H⁻¹) a j * (H⁻¹) j b)) * star ((A * Ω) i' b)
        = ∑ b : Fin s, (∑ a : Fin s, (A * Ω) i a * (H⁻¹) a j) *
            (star ((H⁻¹) b j) * star ((A * Ω) i' b)) := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [hconj b]
          simp_rw [← mul_assoc]
          rw [← Finset.sum_mul]
      _ = (∑ a : Fin s, (A * Ω) i a * (H⁻¹) a j) *
            star (∑ b : Fin s, (A * Ω) i' b * (H⁻¹) b j) := by
          simp_rw [← star_mul]
          rw [← Finset.mul_sum, ← star_sum]
  calc nystromLeaveCol A Ω j
      = (A * (Ω * M)) * H_j.pinv * (A * (Ω * M))ᴴ := by
          simp only [nystromLeaveCol_def, nystromSketch_def, Matrix.sketchNystromApprox_def,
            H_j, M, mul_colMask_eq_dropCol]
    _ = (A * Ω) * (M * G * Mᴴ) * (A * Ω)ᴴ := by
          rw [hHj_pinv, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
            Matrix.conjTranspose_mul]
          simp only [Matrix.mul_assoc]
    _ = (A * Ω) * P * (A * Ω)ᴴ := by rw [hMG]
    _ = (A * Ω) * H⁻¹ * (A * Ω)ᴴ - ((H⁻¹) j j)⁻¹ •
          ((A * Ω) * Matrix.vecMulVec (fun a ↦ (H⁻¹) a j) (fun b ↦ (H⁻¹) j b) * (A * Ω)ᴴ) := by
          simp only [P, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    _ = nystromSketch A Ω - ((H⁻¹) j j)⁻¹ • Matrix.vecMulVec (t j) (star (t j)) := by
          rw [nystromSketch_def, Matrix.sketchNystromApprox_def, ← Matrix.mul_assoc Ωᴴ A Ω,
            Matrix.IsUnit.pinv_eq_inv hH, hvec]

/-- Column-residual action of a leave-one-column-out Nyström replicate on the omitted column
`ω_j = fun i ↦ Ω i j`: `(A - nystromLeaveCol A Ω j) *ᵥ ω_j = ((H⁻¹) j j)⁻¹ • t j`. -/
theorem sub_nystromLeaveCol_mulVec {n 𝕜 : Type*} {s : ℕ}
    [Field 𝕜] [PartialOrder 𝕜] [StarRing 𝕜] [StarOrderedRing 𝕜] [Fintype n]
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) {Ω : Matrix n (Fin s) 𝕜}
    (hH : IsUnit (Ωᴴ * A * Ω)) {j : Fin s} (hj : ((Ωᴴ * A * Ω)⁻¹) j j ≠ 0) :
    let H := Ωᴴ * A * Ω
    let t : Fin s → n → 𝕜 := fun j i ↦ (A * Ω * H⁻¹) i j
    (A - nystromLeaveCol A Ω j) *ᵥ (fun i ↦ Ω i j) = ((H⁻¹) j j)⁻¹ • t j := by
  intro H t
  let ω : n → 𝕜 := fun i ↦ Ω i j
  have hω_eq : ω = Ω *ᵥ Pi.single j 1 := by
    ext i; simp [ω]
  have hdet : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hH
  have hH_herm : H.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hA.eq, ← Matrix.mul_assoc]
  have hHinv_herm : (H⁻¹).IsHermitian := isHermitian_inv_of_isHermitian hH_herm
  have hny_ω : nystromSketch A Ω *ᵥ ω = A *ᵥ ω := by
    rw [nystromSketch_def, Matrix.sketchNystromApprox_def, ← Matrix.mul_assoc Ωᴴ A Ω,
      Matrix.IsUnit.pinv_eq_inv hH, hω_eq, Matrix.conjTranspose_mul, hA.eq]
    calc ((A * Ω) * H⁻¹ * (Ωᴴ * A)) *ᵥ (Ω *ᵥ Pi.single j 1)
        = ((A * Ω) * (H⁻¹ * H)) *ᵥ Pi.single j 1 := by
            simp only [Matrix.mulVec_mulVec, H, Matrix.mul_assoc]
      _ = A *ᵥ (Ω *ᵥ Pi.single j 1) := by
            rw [Matrix.nonsing_inv_mul H hdet, Matrix.mul_one, Matrix.mulVec_mulVec]
  have hvec_ω : Matrix.vecMulVec (t j) (star (t j)) *ᵥ ω = t j := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply, t, ω]
    have hdot : (∑ x : n, star ((A * Ω * H⁻¹) x j) * Ω x j) = 1 := by
      have hconj : ∀ x : n, star ((A * Ω * H⁻¹) x j) = (H⁻¹ * Ωᴴ * A) j x := fun x ↦ by
        have hM : (A * Ω * H⁻¹)ᴴ = H⁻¹ * Ωᴴ * A := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hHinv_herm.eq, hA.eq,
            ← Matrix.mul_assoc]
        simpa [Matrix.conjTranspose_apply] using congr_fun₂ hM j x
      calc ∑ x : n, star ((A * Ω * H⁻¹) x j) * Ω x j
          = ∑ x : n, (H⁻¹ * Ωᴴ * A) j x * Ω x j :=
              Finset.sum_congr rfl fun x _ ↦ by rw [hconj x]
        _ = (H⁻¹ * H) j j := by
              rw [← Matrix.mul_apply]; simp [H, Matrix.mul_assoc]
        _ = 1 := by rw [Matrix.nonsing_inv_mul H hdet, Matrix.one_apply_eq]
    calc ∑ x : n, (A * Ω * H⁻¹) i j * star ((A * Ω * H⁻¹) x j) * Ω x j
        = (A * Ω * H⁻¹) i j * ∑ x : n, star ((A * Ω * H⁻¹) x j) * Ω x j := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ by ring
      _ = (A * Ω * H⁻¹) i j := by rw [hdot, mul_one]
  rw [Matrix.sub_mulVec, nystromLeaveCol_eq_sub_rankOne hA hH hj, Matrix.sub_mulVec,
    Matrix.smul_mulVec, hny_ω, hvec_ω, sub_sub_cancel]

/-- The naive leave-one-out Nyström error estimator
`√(s⁻¹ * ∑ j : Fin s, ‖(A - nystromLeaveCol A Ω j) *ᵥ ω_j‖₂ ^ 2)`. -/
noncomputable def nystromNaiveLOO {n : Type*} {s : ℕ} {𝕜 : Type*} [RCLike 𝕜] [Fintype n]
    (A : Matrix n n 𝕜) (Ω : Matrix n (Fin s) 𝕜) : ℝ :=
  Real.sqrt ((s : ℝ)⁻¹ *
    ∑ j : Fin s, ‖WithLp.toLp 2 ((A - nystromLeaveCol A Ω j) *ᵥ (fun i ↦ Ω i j))‖ ^ 2)

/-- Definitional expansion of `nystromNaiveLOO`. -/
theorem nystromNaiveLOO_def {n : Type*} {s : ℕ} {𝕜 : Type*} [RCLike 𝕜] [Fintype n]
    (A : Matrix n n 𝕜) (Ω : Matrix n (Fin s) 𝕜) :
    nystromNaiveLOO A Ω =
      Real.sqrt ((s : ℝ)⁻¹ *
        ∑ j : Fin s, ‖WithLp.toLp 2 ((A - nystromLeaveCol A Ω j) *ᵥ (fun i ↦ Ω i j))‖ ^ 2) :=
  rfl

/-- `nystromNaiveLOO` is always nonnegative. -/
theorem nystromNaiveLOO_nonneg {n : Type*} {s : ℕ} {𝕜 : Type*} [RCLike 𝕜] [Fintype n]
    (A : Matrix n n 𝕜) (Ω : Matrix n (Fin s) 𝕜) :
    0 ≤ nystromNaiveLOO A Ω :=
  Real.sqrt_nonneg _

/-- The fast replicate leave-one-out Nyström error estimator
`√(s⁻¹) * ‖R * H⁻¹ * Matrix.diagonal (fun j : Fin s ↦ ((H⁻¹) j j)⁻¹)‖_F`. -/
noncomputable def nystromReplicateLOO {k : Type*} {s : ℕ} {𝕜 : Type*} [RCLike 𝕜] [Fintype k]
    (R : Matrix k (Fin s) 𝕜) (H : Matrix (Fin s) (Fin s) 𝕜) : ℝ :=
  Real.sqrt ((s : ℝ)⁻¹) *
    ‖R * H⁻¹ * Matrix.diagonal (fun j : Fin s ↦ ((H⁻¹) j j)⁻¹)‖

/-- Definitional expansion of `nystromReplicateLOO`. -/
theorem nystromReplicateLOO_def {k : Type*} {s : ℕ} {𝕜 : Type*} [RCLike 𝕜] [Fintype k]
    (R : Matrix k (Fin s) 𝕜) (H : Matrix (Fin s) (Fin s) 𝕜) :
    nystromReplicateLOO R H =
      Real.sqrt ((s : ℝ)⁻¹) *
        ‖R * H⁻¹ * Matrix.diagonal (fun j : Fin s ↦ ((H⁻¹) j j)⁻¹)‖ := rfl

/-- `nystromReplicateLOO` is always nonnegative. -/
theorem nystromReplicateLOO_nonneg {k : Type*} {s : ℕ} {𝕜 : Type*} [RCLike 𝕜] [Fintype k]
    (R : Matrix k (Fin s) 𝕜) (H : Matrix (Fin s) (Fin s) 𝕜) :
    0 ≤ nystromReplicateLOO R H :=
  mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)

/-- **Equivalence between naive and replicate LOO Nyström estimators.** Under `A.IsHermitian`,
`IsUnit (Ωᴴ * A * Ω)`, `∀ j, ((Ωᴴ * A * Ω)⁻¹) j j ≠ 0`, and `A * Ω = Q * R` with
`Q.IsUnitaryCols`, `nystromNaiveLOO A Ω = nystromReplicateLOO R (Ωᴴ * A * Ω)`. -/
theorem nystromNaiveLOO_eq_replicateLOO {n k 𝕜 : Type*} {s : ℕ}
    [RCLike 𝕜] [Fintype n] [Fintype k] [DecidableEq k]
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) {Ω : Matrix n (Fin s) 𝕜}
    (hH : IsUnit (Ωᴴ * A * Ω)) (hdiag : ∀ j : Fin s, ((Ωᴴ * A * Ω)⁻¹) j j ≠ 0)
    {Q : Matrix n k 𝕜} {R : Matrix k (Fin s) 𝕜}
    (hQR : A * Ω = Q * R) (hQ : Q.IsUnitaryCols) :
    nystromNaiveLOO A Ω = nystromReplicateLOO R (Ωᴴ * A * Ω) := by
  let H := Ωᴴ * A * Ω
  let M : Matrix k (Fin s) 𝕜 := R * H⁻¹ * Matrix.diagonal (fun j : Fin s ↦ ((H⁻¹) j j)⁻¹)
  have hcol : ∀ j : Fin s,
      (A - nystromLeaveCol A Ω j) *ᵥ (fun i ↦ Ω i j) = Q *ᵥ (fun a ↦ M a j) := by
    intro j
    rw [sub_nystromLeaveCol_mulVec hA hH (hdiag j)]
    change ((H⁻¹) j j)⁻¹ • (fun i ↦ (A * Ω * H⁻¹) i j) = Q *ᵥ (fun a ↦ M a j)
    ext i
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hQR, Matrix.mul_assoc Q R H⁻¹, Matrix.mul_apply, Finset.mul_sum, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [M, Matrix.mul_apply, Matrix.diagonal_apply]
    simp [mul_comm, mul_left_comm]
  have hcol_norm : ∀ j : Fin s,
      ‖WithLp.toLp 2 ((A - nystromLeaveCol A Ω j) *ᵥ (fun i ↦ Ω i j))‖ ^ 2 =
        ∑ a : k, ‖M a j‖ ^ 2 := by
    intro j
    rw [hcol j]
    have hiso : ‖WithLp.toLp 2 (Q *ᵥ (fun a ↦ M a j))‖ ^ 2 =
        ‖WithLp.toLp 2 (fun a ↦ M a j)‖ ^ 2 := by
      have hsqN : ∀ v : n → 𝕜,
          ((‖WithLp.toLp 2 v‖ ^ 2 : ℝ) : 𝕜) = star v ⬝ᵥ v := fun v ↦ by
        rw [EuclideanSpace.norm_sq_eq]
        push_cast
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← RCLike.conj_mul]
        rfl
      have hsqK : ∀ v : k → 𝕜,
          ((‖WithLp.toLp 2 v‖ ^ 2 : ℝ) : 𝕜) = star v ⬝ᵥ v := fun v ↦ by
        rw [EuclideanSpace.norm_sq_eq]
        push_cast
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← RCLike.conj_mul]
        rfl
      have hvm : star (Q *ᵥ fun a ↦ M a j) ᵥ* Q = star (Qᴴ *ᵥ (Q *ᵥ fun a ↦ M a j)) := by
        conv_lhs => rw [← Matrix.conjTranspose_conjTranspose Q, Matrix.vecMul_conjTranspose,
          Matrix.conjTranspose_conjTranspose, star_star]
      have hK : ((‖WithLp.toLp 2 (Q *ᵥ (fun a ↦ M a j))‖ ^ 2 : ℝ) : 𝕜) =
          ((‖WithLp.toLp 2 (fun a ↦ M a j)‖ ^ 2 : ℝ) : 𝕜) := by
        rw [hsqN _, hsqK _, Matrix.dotProduct_mulVec, hvm, Matrix.mulVec_mulVec,
          Matrix.isUnitaryCols_iff.mp hQ, Matrix.one_mulVec]
      exact RCLike.ofReal_injective hK
    rw [hiso, EuclideanSpace.norm_sq_eq]
  have hsum_frob : (∑ j : Fin s,
      ‖WithLp.toLp 2 ((A - nystromLeaveCol A Ω j) *ᵥ (fun i ↦ Ω i j))‖ ^ 2) = ‖M‖ ^ 2 := by
    simp_rw [hcol_norm]
    rw [Finset.sum_comm, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
    simp only [Real.rpow_two]
  rw [nystromNaiveLOO_def, nystromReplicateLOO_def, hsum_frob,
    Real.sqrt_mul (inv_nonneg.mpr (Nat.cast_nonneg s)), Real.sqrt_sq (norm_nonneg M)]

end NystromAndLOO

/-! ### 4. Constructive disproof witnesses for Section 2.5 source discrepancies -/

section ErrataWitnesses

open scoped Matrix.Norms.Frobenius

/-- **Constructive counterexample to the unshifted replicate formula.** On `Fin 2` with
`A = Matrix.diagonal ![1, 2]` and `Ω = [1, 0]ᵀ`, `A` is positive definite, `Ω.mulVec` is
injective, and `H = Ωᴴ * A * Ω = 1` is a unit, yet `nystromLeaveCol A Ω 0 = 0` differs from
`A - ((H⁻¹) 0 0)⁻¹ • Matrix.vecMulVec (t 0) (star (t 0)) = Matrix.diagonal ![0, 2]`. -/
theorem exists_nystrom_raw_replicate_ne :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (Ω : Matrix (Fin 2) (Fin 1) ℝ),
      A.PosDef ∧ Function.Injective Ω.mulVec ∧ IsUnit (Ωᴴ * A * Ω) ∧
        nystromLeaveCol A Ω 0 ≠
          A - (((Ωᴴ * A * Ω)⁻¹) 0 0)⁻¹ •
            Matrix.vecMulVec (fun i ↦ (A * Ω * (Ωᴴ * A * Ω)⁻¹) i 0)
              (star (fun i ↦ (A * Ω * (Ωᴴ * A * Ω)⁻¹) i 0)) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
  let Ω : Matrix (Fin 2) (Fin 1) ℝ :=
    Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ if i = 0 then (1 : ℝ) else 0
  have hA : A.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hΩ : Function.Injective Ω.mulVec := fun x y hxy ↦ by
    ext j
    fin_cases j
    simpa [Ω, Matrix.mulVec, dotProduct] using congr_fun hxy 0
  have hH_eq : Ωᴴ * A * Ω = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [Ω, A, Matrix.mul_apply]
  have hH : IsUnit (Ωᴴ * A * Ω) := hH_eq ▸ isUnit_one
  have hdrop : dropCol Ω 0 = 0 := by
    ext i j
    exact absurd (Fin.fin_one_eq_zero j.1) j.2
  have hleave : nystromLeaveCol A Ω 0 = 0 := by
    rw [nystromLeaveCol_def, nystromSketch_def, hdrop, Matrix.mul_zero,
      Matrix.sketchNystromApprox_zero_left]
  refine ⟨A, Ω, hA, hΩ, hH, fun heq ↦ ?_⟩
  rw [hleave, hH_eq, inv_one] at heq
  have h11 := congr_fun₂ heq 1 1
  simp [A, Ω, Matrix.mul_apply, Matrix.vecMulVec_apply] at h11

/-- **Constructive counterexample to the unrooted naive LOO formula.** On `Fin 1` with
`A = Matrix.diagonal ![2]` and `Ω = (1 : Matrix (Fin 1) (Fin 1) ℝ)`, `A` is positive definite,
`H = Ωᴴ * A * Ω = 2 • 1` is a unit, and `A * Ω = 1 * (2 • 1)` with `1.IsUnitaryCols`. While
`nystromNaiveLOO A Ω = nystromReplicateLOO (2 • 1) H = 2`, omitting the outer square root yields
`Real.sqrt ((1 : ℝ)⁻¹) * ∑ j : Fin 1, ‖(A - nystromLeaveCol A Ω j) *ᵥ ω_j‖₂ ^ 2 = 4 ≠ 2`. -/
theorem exists_nystrom_unrooted_naiveLOO_ne :
    ∃ (A : Matrix (Fin 1) (Fin 1) ℝ) (Ω : Matrix (Fin 1) (Fin 1) ℝ),
      A.PosDef ∧ IsUnit (Ωᴴ * A * Ω) ∧
        A * Ω = (1 : Matrix (Fin 1) (Fin 1) ℝ) * ((2 : ℝ) • 1) ∧
        (1 : Matrix (Fin 1) (Fin 1) ℝ).IsUnitaryCols ∧
        nystromNaiveLOO A Ω =
          nystromReplicateLOO ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (Ωᴴ * A * Ω) ∧
        Real.sqrt ((1 : ℝ)⁻¹) *
          ∑ j : Fin 1,
            ‖WithLp.toLp 2 ((A - nystromLeaveCol A Ω j) *ᵥ (fun i ↦ Ω i j))‖ ^ 2 ≠
          nystromReplicateLOO ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (Ωᴴ * A * Ω) := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal ![2]
  let Ω : Matrix (Fin 1) (Fin 1) ℝ := 1
  let R : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1
  have hA : A.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i; norm_num
  have hH_eq : Ωᴴ * A * Ω = R := by
    ext i j
    fin_cases i
    fin_cases j
    simp [Ω, A, R]
  have hH : IsUnit (Ωᴴ * A * Ω) := by
    rw [hH_eq]
    exact IsUnit.of_mul_eq_one ((2⁻¹ : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (by
      ext i j; fin_cases i; fin_cases j; simp [R])
  have hH_inv : (Ωᴴ * A * Ω)⁻¹ = (2⁻¹ : ℝ) • 1 := by
    rw [hH_eq]
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i; fin_cases j; simp [R]
  have hQR : A * Ω = (1 : Matrix (Fin 1) (Fin 1) ℝ) * R := by
    ext i j; fin_cases i; fin_cases j; simp [Ω, A, R]
  have hQ : (1 : Matrix (Fin 1) (Fin 1) ℝ).IsUnitaryCols := Matrix.isUnitaryCols_one
  have hdiag : ∀ j : Fin 1, ((Ωᴴ * A * Ω)⁻¹) j j ≠ 0 := fun j ↦ by
    fin_cases j; rw [hH_inv]; simp
  have hnaive := nystromNaiveLOO_eq_replicateLOO hA.1 hH hdiag hQR hQ
  have hdrop : dropCol Ω 0 = 0 := by
    ext i j; exact absurd (Fin.fin_one_eq_zero j.1) j.2
  have hleave : nystromLeaveCol A Ω 0 = 0 := by
    rw [nystromLeaveCol_def, nystromSketch_def, hdrop, Matrix.mul_zero,
      Matrix.sketchNystromApprox_zero_left]
  have hsum_val : Real.sqrt ((1 : ℝ)⁻¹) *
      ∑ j : Fin 1,
        ‖WithLp.toLp 2 ((A - nystromLeaveCol A Ω j) *ᵥ (fun i ↦ Ω i j))‖ ^ 2 = 4 := by
    rw [Fin.sum_univ_one, hleave, sub_zero, EuclideanSpace.norm_sq_eq]
    simp [A, Ω, Matrix.mulVec, dotProduct]
    norm_num
  have hrep_val : nystromReplicateLOO R (Ωᴴ * A * Ω) = 2 := by
    rw [nystromReplicateLOO_def, hH_inv]
    have hmat : R * ((2⁻¹ : ℝ) • 1) *
        Matrix.diagonal (fun j : Fin 1 ↦ (((2⁻¹ : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) j j)⁻¹) =
        R := by
      ext i j; fin_cases i; fin_cases j; simp [R]
    rw [hmat]
    have hnorm : ‖R‖ = 2 := by
      rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
      simp [R]
    rw [hnorm]
    norm_num
  refine ⟨A, Ω, hA, hH, hQR, hQ, hnaive, ?_⟩
  rw [hsum_val, hrep_val]
  norm_num

end ErrataWitnesses

end Papers.arxiv_2601_11493
