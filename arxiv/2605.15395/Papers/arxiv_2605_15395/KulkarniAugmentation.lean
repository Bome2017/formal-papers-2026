module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar Peralta, "Equivalence and Separation
   for Multivariate Matrix-Exponential and Phase-Type Distribution Classes", arXiv:2605.15395v1,
   https://arxiv.org/abs/2605.15395v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_15395.RationalRealization

import PaperLib.LinearAlgebra.Matrix.BlockDeterminant
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Block Diagonalization, Hurwitz Augmentation, and Kronecker Reward Representation

This module formalizes the state-space block diagonalization, invertible Hurwitz augmentation, and
Kronecker reward matrix construction in Section 3 of Oscar Peralta, *Equivalence and Separation for
Multivariate Matrix-Exponential and Phase-Type Distribution Classes* (`arXiv:2605.15395`), under
standard Lean axioms:

1. **Block diagonalization and Sylvester determinant identity**:
   `diagBlockS`, `repeatRowBlockU`, `stackIdentityE`, and `padRowAlpha0` on `Fin (n * N)`, moving
   the transform variables `s` onto a diagonal block matrix while preserving determinant,
   invertibility, and resolvent evaluation (`det_one_sub_repeatRowBlockU_mul_diagBlockS`,
   `padRowAlpha0_dotProduct_inv_one_sub_repeatRowBlockU_mul_diagBlockS`).
2. **Invertible Hurwitz augmentation and Kronecker reward representation**:
   `augmentB`, `augmentT`, `augmentDelta`, `augmentAlpha`, and `kroneckerRewardK` on `Fin (2 * q)`,
   proving mutual invertibility, characteristic polynomial `(X + 1) ^ (2 * q)`, Hurwitz stability,
   Kulkarni resolvent preservation, entrywise nonnegativity of `kroneckerRewardK`, and
   `Matrix.diagonal (kroneckerRewardK n N *ᵥ s) = augmentDelta (diagBlockS N s)`.

## Main declarations

* `Papers.«arxiv-2605.15395».diagBlockS`, `Papers.«arxiv-2605.15395».repeatRowBlockU`,
  `Papers.«arxiv-2605.15395».stackIdentityE`, `Papers.«arxiv-2605.15395».padRowAlpha0`,
  `Papers.«arxiv-2605.15395».det_one_sub_repeatRowBlockU_mul_diagBlockS`,
  `Papers.«arxiv-2605.15395».padRowAlpha0_dotProduct_inv_one_sub_repeatRowBlockU_mul_diagBlockS`.
* `Papers.«arxiv-2605.15395».augmentB`, `Papers.«arxiv-2605.15395».augmentT`,
  `Papers.«arxiv-2605.15395».augmentDelta`, `Papers.«arxiv-2605.15395».augmentAlpha`,
  `Papers.«arxiv-2605.15395».charpoly_augmentT`,
  `Papers.«arxiv-2605.15395».isHurwitzStable_augmentT`,
  `Papers.«arxiv-2605.15395».det_neg_augmentT_add_augmentDelta`,
  `Papers.«arxiv-2605.15395».augmentAlpha_dotProduct_inv_neg_augmentT_add_augmentDelta`,
  `Papers.«arxiv-2605.15395».kroneckerRewardK`,
  `Papers.«arxiv-2605.15395».isEntrywiseNonneg_kroneckerRewardK`,
  `Papers.«arxiv-2605.15395».diagonal_kroneckerRewardK_mulVec`.

## Source correspondence

* `MVME_MVPH_Final.tex`, Section 3 (`\label{sec-mvme}`):
  - `\label{lem-diag}`, `\label{eq-intertwining}`, `\label{eq-key}` (lines 236–307): `diagBlockS`,
    `repeatRowBlockU`, `stackIdentityE`, `padRowAlpha0`,
    `one_sub_repeatRowBlockU_mul_diagBlockS_mul_stackIdentityE`,
    `det_one_sub_repeatRowBlockU_mul_diagBlockS`,
    `padRowAlpha0_dotProduct_inv_one_sub_repeatRowBlockU_mul_diagBlockS`.
  - `\label{lem-invert}` (lines 311–392): `augmentB`, `augmentT`, `augmentDelta`, `augmentAlpha`,
    `augmentB_mul_augmentT`, `augmentT_mul_augmentB`, `charpoly_augmentT`,
    `isHurwitzStable_augmentT`, `det_neg_augmentT_add_augmentDelta`,
    `augmentAlpha_dotProduct_inv_neg_augmentT_add_augmentDelta`.
  - Kronecker reward representation inside the proof of `\label{thm-mvme}` (lines 425–451):
    `kroneckerRewardK`, `isEntrywiseNonneg_kroneckerRewardK`,
    `diagonal_kroneckerRewardK_mulVec`.
-/

public section

open Polynomial
open scoped Matrix

namespace Papers.arxiv_2605_15395

/-! ### 5. Block Diagonalization and Sylvester Determinant Identity -/

/-- The `(n * N) × (n * N)` block-diagonal transform matrix
`diag(s_0 I_N, …, s_{n-1} I_N)` indexed on `Fin (n * N)` via `finProdFinEquiv`. -/
def diagBlockS {n : ℕ} (N : ℕ) (s : Fin n → ℝ) : Matrix (Fin (n * N)) (Fin (n * N)) ℝ :=
  Matrix.diagonal fun r ↦ s (finProdFinEquiv.symm r).1

/-- Definitional expansion of `diagBlockS`. -/
theorem diagBlockS_def {n : ℕ} (N : ℕ) (s : Fin n → ℝ) :
    diagBlockS N s = Matrix.diagonal fun r ↦ s (finProdFinEquiv.symm r).1 := by
  unfold diagBlockS; rfl

/-- Entrywise evaluation of `diagBlockS`. -/
@[simp, grind =]
theorem diagBlockS_apply {n : ℕ} (N : ℕ) (s : Fin n → ℝ) (r c : Fin (n * N)) :
    diagBlockS N s r c = if r = c then s (finProdFinEquiv.symm r).1 else 0 := by
  simp [diagBlockS, Matrix.diagonal]

/-- The `(n * N) × (n * N)` block matrix `U` whose every block row equals `[A_0, A_1, …, A_{n-1}]`
under `finProdFinEquiv : Fin n × Fin N ≃ Fin (n * N)`. -/
def repeatRowBlockU {n N : ℕ} (A : Fin n → Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin (n * N)) (Fin (n * N)) ℝ :=
  Matrix.of fun r c ↦
    A (finProdFinEquiv.symm c).1 (finProdFinEquiv.symm r).2 (finProdFinEquiv.symm c).2

/-- Definitional expansion of `repeatRowBlockU`. -/
theorem repeatRowBlockU_def {n N : ℕ} (A : Fin n → Matrix (Fin N) (Fin N) ℝ) :
    repeatRowBlockU A = Matrix.of fun r c ↦
      A (finProdFinEquiv.symm c).1 (finProdFinEquiv.symm r).2 (finProdFinEquiv.symm c).2 := by
  unfold repeatRowBlockU; rfl

/-- Entrywise evaluation of `repeatRowBlockU`. -/
@[simp, grind =]
theorem repeatRowBlockU_apply {n N : ℕ} (A : Fin n → Matrix (Fin N) (Fin N) ℝ)
    (r c : Fin (n * N)) :
    repeatRowBlockU A r c =
      A (finProdFinEquiv.symm c).1 (finProdFinEquiv.symm r).2 (finProdFinEquiv.symm c).2 := by
  unfold repeatRowBlockU; rfl

/-- The `(n * N) × N` vertical stack of `n` copies of the `N × N` identity matrix
`E = (I_N, …, I_N)ᵀ`. -/
def stackIdentityE (n N : ℕ) : Matrix (Fin (n * N)) (Fin N) ℝ :=
  Matrix.of fun r i ↦ if (finProdFinEquiv.symm r).2 = i then 1 else 0

/-- Definitional expansion of `stackIdentityE`. -/
theorem stackIdentityE_def (n N : ℕ) :
    stackIdentityE n N =
      Matrix.of fun r i ↦ if (finProdFinEquiv.symm r).2 = i then 1 else 0 := by
  unfold stackIdentityE; rfl

/-- Entrywise evaluation of `stackIdentityE`. -/
@[simp, grind =]
theorem stackIdentityE_apply (n N : ℕ) (r : Fin (n * N)) (i : Fin N) :
    stackIdentityE n N r i = if (finProdFinEquiv.symm r).2 = i then 1 else 0 := by
  unfold stackIdentityE; rfl

/-- Right-multiplying `stackIdentityE n N` by the all-ones vector `1` yields `1`. -/
@[simp]
theorem stackIdentityE_mulVec_one (n N : ℕ) :
    stackIdentityE n N *ᵥ (1 : Fin N → ℝ) = 1 := by
  ext r
  simp [Matrix.mulVec, dotProduct]

/-- The zero-padded initial row vector `α₀ = (η, 0, …, 0) ∈ ℝ^{n * N}` supported on block `0`. -/
def padRowAlpha0 (n : ℕ) [NeZero n] {N : ℕ} (η : Fin N → ℝ) : Fin (n * N) → ℝ :=
  fun r ↦ if (finProdFinEquiv.symm r).1 = 0 then η (finProdFinEquiv.symm r).2 else 0

/-- Definitional expansion of `padRowAlpha0`. -/
theorem padRowAlpha0_def (n : ℕ) [NeZero n] {N : ℕ} (η : Fin N → ℝ) :
    padRowAlpha0 n η =
      fun r ↦ if (finProdFinEquiv.symm r).1 = 0 then η (finProdFinEquiv.symm r).2 else 0 := by
  unfold padRowAlpha0; rfl

/-- Entrywise evaluation of `padRowAlpha0`. -/
@[simp, grind =]
theorem padRowAlpha0_apply (n : ℕ) [NeZero n] {N : ℕ} (η : Fin N → ℝ) (r : Fin (n * N)) :
    padRowAlpha0 n η r =
      if (finProdFinEquiv.symm r).1 = 0 then η (finProdFinEquiv.symm r).2 else 0 := by
  unfold padRowAlpha0; rfl

/-- Left-multiplying `stackIdentityE n N` by `padRowAlpha0 n η` recovers `η`. -/
@[simp]
theorem padRowAlpha0_vecMul_stackIdentityE (n : ℕ) [NeZero n] {N : ℕ} (η : Fin N → ℝ) :
    padRowAlpha0 n η ᵥ* stackIdentityE n N = η := by
  ext i
  rw [Matrix.vecMul, dotProduct, ← finProdFinEquiv.sum_comp]
  simp only [padRowAlpha0_apply, stackIdentityE_apply, Equiv.symm_apply_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj0
    simp [hj0]
  · intro h0
    exact absurd (Finset.mem_univ (0 : Fin n)) h0

private def horizontalBlockD {n N : ℕ} (A : Fin n → Matrix (Fin N) (Fin N) ℝ)
    (s : Fin n → ℝ) : Matrix (Fin N) (Fin (n * N)) ℝ :=
  Matrix.of fun i c ↦ s (finProdFinEquiv.symm c).1 *
    A (finProdFinEquiv.symm c).1 i (finProdFinEquiv.symm c).2

private lemma inv_mulVec_eq_of_mulVec_eq {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    {M : Matrix ι ι R} (hM : IsUnit M) {w v : ι → R} (hw : M *ᵥ w = v) :
    M⁻¹ *ᵥ v = w := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  rw [← hw, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hdet, Matrix.one_mulVec]

private lemma mulVec_inv_mulVec {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    {M : Matrix ι ι R} (hM : IsUnit M) (v : ι → R) :
    M *ᵥ (M⁻¹ *ᵥ v) = v := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet, Matrix.one_mulVec]

private lemma stackIdentityE_mul_horizontalBlockD {n N : ℕ}
    (A : Fin n → Matrix (Fin N) (Fin N) ℝ) (s : Fin n → ℝ) :
    stackIdentityE n N * horizontalBlockD A s = repeatRowBlockU A * diagBlockS N s := by
  ext r c
  rw [Matrix.mul_apply, diagBlockS, Matrix.mul_diagonal,
    Finset.sum_eq_single (finProdFinEquiv.symm r).2]
  · simp [horizontalBlockD, mul_comm]
  · intro i _ hi
    rw [stackIdentityE_apply, ite_eq_right (fun h ↦ absurd h (Ne.symm hi)), zero_mul]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

private lemma horizontalBlockD_mul_stackIdentityE {n N : ℕ}
    (A : Fin n → Matrix (Fin N) (Fin N) ℝ) (s : Fin n → ℝ) :
    horizontalBlockD A s * stackIdentityE n N = ∑ j, s j • A j := by
  ext i k
  rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single k]
  · simp only [horizontalBlockD, Matrix.of_apply, stackIdentityE_apply, Equiv.symm_apply_apply,
      ↓reduceIte, mul_one, Matrix.smul_apply, smul_eq_mul]
  · intro r _ hrk
    simp [hrk]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

/-- **Intertwining identity for block diagonalization.**
`(1 - U S(s)) E = E (1 - ∑ j, s j • A j)`. -/
theorem one_sub_repeatRowBlockU_mul_diagBlockS_mul_stackIdentityE {n N : ℕ}
    (A : Fin n → Matrix (Fin N) (Fin N) ℝ) (s : Fin n → ℝ) :
    (1 - repeatRowBlockU A * diagBlockS N s) * stackIdentityE n N =
      stackIdentityE n N * realizationPencil A s := by
  rw [Matrix.sub_mul, Matrix.one_mul, ← stackIdentityE_mul_horizontalBlockD, Matrix.mul_assoc,
    horizontalBlockD_mul_stackIdentityE, realizationPencil_def, Matrix.mul_sub, Matrix.mul_one]

/-- **Sylvester determinant identity for block diagonalization.**
`(1 - repeatRowBlockU A * diagBlockS N s).det = (realizationPencil A s).det` for all `s`. -/
theorem det_one_sub_repeatRowBlockU_mul_diagBlockS {n N : ℕ}
    (A : Fin n → Matrix (Fin N) (Fin N) ℝ) (s : Fin n → ℝ) :
    (1 - repeatRowBlockU A * diagBlockS N s).det = (realizationPencil A s).det := by
  rw [← stackIdentityE_mul_horizontalBlockD, Matrix.det_one_sub_mul_comm,
    horizontalBlockD_mul_stackIdentityE, realizationPencil_def]

/-- Equivalence of invertibility between `1 - repeatRowBlockU A * diagBlockS N s` and
`realizationPencil A s`. -/
theorem isUnit_one_sub_repeatRowBlockU_mul_diagBlockS_iff {n N : ℕ}
    (A : Fin n → Matrix (Fin N) (Fin N) ℝ) (s : Fin n → ℝ) :
    IsUnit (1 - repeatRowBlockU A * diagBlockS N s) ↔ IsUnit (realizationPencil A s) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det,
    det_one_sub_repeatRowBlockU_mul_diagBlockS]

/-- **Block-diagonalized resolvent evaluation.**
For `1 ≤ n` (`[NeZero n]`) and every `s` where `realizationPencil A s` is invertible,
`padRowAlpha0 n η ⬝ᵥ ((1 - repeatRowBlockU A * diagBlockS N s)⁻¹ *ᵥ 1)` equals
`realizationEval η A 1 s`. -/
theorem padRowAlpha0_dotProduct_inv_one_sub_repeatRowBlockU_mul_diagBlockS
    (n : ℕ) [NeZero n] {N : ℕ} (η : Fin N → ℝ) (A : Fin n → Matrix (Fin N) (Fin N) ℝ)
    {s : Fin n → ℝ} (hU : IsUnit (realizationPencil A s)) :
    padRowAlpha0 n η ⬝ᵥ ((1 - repeatRowBlockU A * diagBlockS N s)⁻¹ *ᵥ 1) =
      realizationEval η A 1 s := by
  have hUQ : IsUnit (1 - repeatRowBlockU A * diagBlockS N s) :=
    (isUnit_one_sub_repeatRowBlockU_mul_diagBlockS_iff A s).mpr hU
  let w : Fin (n * N) → ℝ := stackIdentityE n N *ᵥ ((realizationPencil A s)⁻¹ *ᵥ 1)
  have hmw : (1 - repeatRowBlockU A * diagBlockS N s) *ᵥ w = 1 := by
    rw [show w = stackIdentityE n N *ᵥ ((realizationPencil A s)⁻¹ *ᵥ 1) from rfl,
      Matrix.mulVec_mulVec, one_sub_repeatRowBlockU_mul_diagBlockS_mul_stackIdentityE,
      ← Matrix.mulVec_mulVec, mulVec_inv_mulVec hU, stackIdentityE_mulVec_one]
  rw [inv_mulVec_eq_of_mulVec_eq hUQ hmw, Matrix.dotProduct_mulVec,
    padRowAlpha0_vecMul_stackIdentityE, realizationEval_def]

/-! ### 6. Invertible Hurwitz Augmentation and Kronecker Reward Representation -/

/-- Canonical equivalence `Fin q ⊕ Fin q ≃ Fin (2 * q)` used for `2 × 2` block augmentations. -/
abbrev sumSameEquiv (q : ℕ) : Fin q ⊕ Fin q ≃ Fin (2 * q) :=
  (finSumFinEquiv (m := q) (n := q)).trans (finCongr (two_mul q).symm)

private def augmentBRaw {q : ℕ} (U : Matrix (Fin q) (Fin q) ℝ) :
    Matrix (Fin q ⊕ Fin q) (Fin q ⊕ Fin q) ℝ :=
  Matrix.fromBlocks U (-1) ((U + 1) ^ 2) (-U - 2 • 1)

private def augmentTRaw {q : ℕ} (U : Matrix (Fin q) (Fin q) ℝ) :
    Matrix (Fin q ⊕ Fin q) (Fin q ⊕ Fin q) ℝ :=
  Matrix.fromBlocks (-U - 2 • 1) 1 (-(U + 1) ^ 2) U

/-- The `(2 * q) × (2 * q)` invertible block matrix
`B = [[U, -I_q], [(U + I_q)^2, -U - 2 I_q]]` reindexed onto `Fin (2 * q)`. -/
def augmentB {q : ℕ} (U : Matrix (Fin q) (Fin q) ℝ) : Matrix (Fin (2 * q)) (Fin (2 * q)) ℝ :=
  Matrix.reindex (sumSameEquiv q) (sumSameEquiv q) (augmentBRaw U)

/-- Definitional expansion of `augmentB`. -/
theorem augmentB_def {q : ℕ} (U : Matrix (Fin q) (Fin q) ℝ) :
    augmentB U = Matrix.reindex (sumSameEquiv q) (sumSameEquiv q)
      (Matrix.fromBlocks U (-1) ((U + 1) ^ 2) (-U - 2 • 1)) := by
  unfold augmentB augmentBRaw; rfl

/-- The `(2 * q) × (2 * q)` Hurwitz-stable transition matrix
`T = B⁻¹ = [[-U - 2 I_q, I_q], [-(U + I_q)^2, U]]` reindexed onto `Fin (2 * q)`. -/
def augmentT {q : ℕ} (U : Matrix (Fin q) (Fin q) ℝ) : Matrix (Fin (2 * q)) (Fin (2 * q)) ℝ :=
  Matrix.reindex (sumSameEquiv q) (sumSameEquiv q) (augmentTRaw U)

/-- Definitional expansion of `augmentT`. -/
theorem augmentT_def {q : ℕ} (U : Matrix (Fin q) (Fin q) ℝ) :
    augmentT U = Matrix.reindex (sumSameEquiv q) (sumSameEquiv q)
      (Matrix.fromBlocks (-U - 2 • 1) 1 (-(U + 1) ^ 2) U) := by
  unfold augmentT augmentTRaw; rfl

/-- The `(2 * q) × (2 * q)` top-left block embedding `[[S, 0], [0, 0]]` on `Fin (2 * q)`. -/
def augmentDelta {q : ℕ} (S : Matrix (Fin q) (Fin q) ℝ) :
    Matrix (Fin (2 * q)) (Fin (2 * q)) ℝ :=
  Matrix.reindex (sumSameEquiv q) (sumSameEquiv q) (Matrix.fromBlocks S 0 0 0)

/-- Definitional expansion of `augmentDelta`. -/
theorem augmentDelta_def {q : ℕ} (S : Matrix (Fin q) (Fin q) ℝ) :
    augmentDelta S =
      Matrix.reindex (sumSameEquiv q) (sumSameEquiv q) (Matrix.fromBlocks S 0 0 0) := by
  unfold augmentDelta; rfl

/-- Zero-padded initial row vector `α̂ = (α₀, 0)` on `Fin (2 * q)`. -/
def augmentAlpha {q : ℕ} (α₀ : Fin q → ℝ) : Fin (2 * q) → ℝ :=
  Sum.elim α₀ 0 ∘ (sumSameEquiv q).symm

/-- Definitional expansion of `augmentAlpha`. -/
theorem augmentAlpha_def {q : ℕ} (α₀ : Fin q → ℝ) :
    augmentAlpha α₀ = Sum.elim α₀ 0 ∘ (sumSameEquiv q).symm := by
  unfold augmentAlpha; rfl

/-- Entrywise evaluation of `augmentAlpha`. -/
@[simp, grind =]
theorem augmentAlpha_apply {q : ℕ} (α₀ : Fin q → ℝ) (i : Fin (2 * q)) :
    augmentAlpha α₀ i = Sum.elim α₀ 0 ((sumSameEquiv q).symm i) := by
  unfold augmentAlpha; rfl

private lemma augmentBRaw_mul_augmentTRaw {q : ℕ} (U : Matrix (Fin q) (Fin q) ℝ) :
    augmentBRaw U * augmentTRaw U = 1 := by
  rw [augmentBRaw, augmentTRaw, Matrix.fromBlocks_multiply]
  have h11 : U * (-U - 2 • (1 : Matrix (Fin q) (Fin q) ℝ)) + (-1) * (-(U + 1) ^ 2) = 1 := by
    noncomm_ring
  have h12 : U * (1 : Matrix (Fin q) (Fin q) ℝ) + (-1) * U = 0 := by noncomm_ring
  have h21 : (U + 1) ^ 2 * (-U - 2 • (1 : Matrix (Fin q) (Fin q) ℝ)) +
      (-U - 2 • 1) * (-(U + 1) ^ 2) = 0 := by noncomm_ring
  have h22 : (U + 1) ^ 2 * (1 : Matrix (Fin q) (Fin q) ℝ) + (-U - 2 • 1) * U = 1 := by
    noncomm_ring
  rw [h11, h12, h21, h22, Matrix.fromBlocks_one]

private lemma augmentTRaw_mul_augmentBRaw {q : ℕ} (U : Matrix (Fin q) (Fin q) ℝ) :
    augmentTRaw U * augmentBRaw U = 1 := by
  rw [augmentTRaw, augmentBRaw, Matrix.fromBlocks_multiply]
  have h11 : (-U - 2 • (1 : Matrix (Fin q) (Fin q) ℝ)) * U + 1 * (U + 1) ^ 2 = 1 := by
    noncomm_ring
  have h12 : (-U - 2 • (1 : Matrix (Fin q) (Fin q) ℝ)) * (-1) + 1 * (-U - 2 • 1) = 0 := by
    noncomm_ring
  have h21 : (-(U + 1) ^ 2) * U + U * (U + 1) ^ 2 = 0 := by noncomm_ring
  have h22 : (-(U + 1) ^ 2) * (-1 : Matrix (Fin q) (Fin q) ℝ) + U * (-U - 2 • 1) = 1 := by
    noncomm_ring
  rw [h11, h12, h21, h22, Matrix.fromBlocks_one]

/-- `augmentB U` is the right inverse of `augmentT U`: `augmentB U * augmentT U = 1`. -/
@[simp]
theorem augmentB_mul_augmentT {q : ℕ} (U : Matrix (Fin q) (Fin q) ℝ) :
    augmentB U * augmentT U = 1 := by
  simp only [augmentB, augmentT, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
    augmentBRaw_mul_augmentTRaw, Matrix.submatrix_one_equiv]

/-- `augmentT U` is the left inverse of `augmentB U`: `augmentT U * augmentB U = 1`. -/
@[simp]
theorem augmentT_mul_augmentB {q : ℕ} (U : Matrix (Fin q) (Fin q) ℝ) :
    augmentT U * augmentB U = 1 := by
  simp only [augmentB, augmentT, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
    augmentTRaw_mul_augmentBRaw, Matrix.submatrix_one_equiv]

/-- `augmentB U` is invertible for every `q × q` matrix `U`. -/
theorem isUnit_augmentB {q : ℕ} (U : Matrix (Fin q) (Fin q) ℝ) : IsUnit (augmentB U) :=
  ⟨⟨augmentB U, augmentT U, augmentB_mul_augmentT U, augmentT_mul_augmentB U⟩, rfl⟩

/-- `augmentT U` is invertible for every `q × q` matrix `U`. -/
theorem isUnit_augmentT {q : ℕ} (U : Matrix (Fin q) (Fin q) ℝ) : IsUnit (augmentT U) :=
  ⟨⟨augmentT U, augmentB U, augmentT_mul_augmentB U, augmentB_mul_augmentT U⟩, rfl⟩

/-- **Characteristic polynomial of `augmentT U`.**
Every block of `augmentT U` is a polynomial in `U`, and its characteristic polynomial equals
`(X + 1) ^ (2 * q)`. -/
theorem charpoly_augmentT {q : ℕ} (U : Matrix (Fin q) (Fin q) ℝ) :
    (augmentT U).charpoly = (Polynomial.X + 1) ^ (2 * q) := by
  rw [augmentT, Matrix.charpoly_reindex, Matrix.charpoly, augmentTRaw, Matrix.charmatrix_fromBlocks]
  have hmap1 : (-(1 : Matrix (Fin q) (Fin q) ℝ).map C) = -1 := by
    ext i k
    by_cases hik : i = k <;> simp [hik]
  have hcomm : Commute ((-U - 2 • 1).charmatrix) (-(1 : Matrix (Fin q) (Fin q) ℝ).map C) := by
    rw [hmap1]
    exact (Commute.one_right _).neg_right
  rw [Matrix.det_fromBlocks_of_commute_top hcomm]
  have hblock :
      U.charmatrix * (-U - 2 • 1).charmatrix -
        (-((-(U + 1) ^ 2).map C)) * (-(1 : Matrix (Fin q) (Fin q) ℝ).map C) =
        Matrix.scalar (Fin q) ((Polynomial.X + 1 : ℝ[X]) ^ 2) := by
    let Xm : Matrix (Fin q) (Fin q) ℝ[X] := Matrix.scalar (Fin q) Polynomial.X
    let Um : Matrix (Fin q) (Fin q) ℝ[X] := U.map C
    have hcU : U.charmatrix = Xm - Um := rfl
    have hc1 : (-U - 2 • 1).charmatrix = Xm + Um + 2 • 1 := by
      ext i k
      by_cases hik : i = k
      · subst hik
        simp [Xm, Um, Matrix.charmatrix_apply_eq, two_smul]
        ring
      · simp [Xm, Um, hik, two_smul]
    have hmapSq : (-((-(U + 1) ^ 2).map C)) = (Um + 1) ^ 2 := by
      have hring : ((-(U + 1) ^ 2).map C) = -(RingHom.mapMatrix C ((U + 1) ^ 2)) := by
        rw [← RingHom.mapMatrix_apply, map_neg]
      rw [hring, neg_neg, map_pow, map_add, map_one, RingHom.mapMatrix_apply]
    have hRHS : Matrix.scalar (Fin q) ((Polynomial.X + 1 : ℝ[X]) ^ 2) = (Xm + 1) ^ 2 := by
      rw [← map_one (Matrix.scalar (Fin q)), ← map_add, ← map_pow]
    have hXUm : Xm * Um = Um * Xm := Matrix.scalar_comm Polynomial.X commute_X Um
    rw [hcU, hc1, hmap1, hmapSq, hRHS]
    calc
      (Xm - Um) * (Xm + Um + 2 • 1) - (Um + 1) ^ 2 * (-1)
          = Xm * Xm + Xm * Um - Um * Xm - Um * Um + 2 • Xm - 2 • Um +
              (Um * Um + 2 • Um + 1) := by noncomm_ring
      _ = Xm * Xm + 2 • Xm + 1 := by rw [hXUm]; noncomm_ring
      _ = (Xm + 1) ^ 2 := by noncomm_ring
  rw [hblock, Matrix.scalar_apply, Matrix.det_diagonal, Finset.prod_const, Finset.card_fin,
    ← pow_mul, two_mul]

/-- **Hurwitz stability of `augmentT U`.**
Every complex eigenvalue of `augmentT U` equals `-1`, so `augmentT U` is Hurwitz stable. -/
theorem isHurwitzStable_augmentT {q : ℕ} (U : Matrix (Fin q) (Fin q) ℝ) :
    (augmentT U).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff, charpoly_augmentT]
  intro z hz
  simp only [map_pow, map_add, aeval_X, map_one, pow_eq_zero_iff', ne_eq] at hz
  rw [eq_neg_of_add_eq_zero_left hz.1]
  norm_num

/-- Evaluating the characteristic polynomial at `0` shows `(-augmentT U).det = 1`. -/
@[simp]
theorem det_neg_augmentT {q : ℕ} (U : Matrix (Fin q) (Fin q) ℝ) :
    (-augmentT U).det = 1 := by
  have heval := Matrix.eval_charpoly (augmentT U) 0
  rw [charpoly_augmentT] at heval
  simpa using heval.symm

private lemma one_sub_augmentBRaw_mul_fromBlocks_delta {q : ℕ}
    (U S : Matrix (Fin q) (Fin q) ℝ) :
    1 - augmentBRaw U * Matrix.fromBlocks S 0 0 0 =
      Matrix.fromBlocks (1 - U * S) 0 (-((U + 1) ^ 2 * S)) 1 := by
  rw [augmentBRaw, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  ext (i | i) (k | k) <;> simp [Matrix.one_apply]

private lemma one_sub_augmentB_mul_augmentDelta {q : ℕ} (U S : Matrix (Fin q) (Fin q) ℝ) :
    1 - augmentB U * augmentDelta S =
      Matrix.reindex (sumSameEquiv q) (sumSameEquiv q)
        (1 - augmentBRaw U * Matrix.fromBlocks S 0 0 0) := by
  let φ := Matrix.reindexRingEquiv ℝ (sumSameEquiv q)
  change 1 - φ (augmentBRaw U) * φ (Matrix.fromBlocks S 0 0 0) =
    φ (1 - augmentBRaw U * Matrix.fromBlocks S 0 0 0)
  rw [map_sub, map_one, map_mul]

/-- **Determinant factorization for `-augmentT U + augmentDelta S`.**
For any `q × q` matrices `U` and `S`,
`(-augmentT U + augmentDelta S).det = (-augmentT U).det * (1 - U * S).det = (1 - U * S).det`. -/
theorem det_neg_augmentT_add_augmentDelta {q : ℕ} (U S : Matrix (Fin q) (Fin q) ℝ) :
    (-augmentT U + augmentDelta S).det = (-augmentT U).det * (1 - U * S).det := by
  have hfac :
      (-augmentB U) * (-augmentT U + augmentDelta S) = 1 - augmentB U * augmentDelta S := by
    rw [Matrix.mul_add, neg_mul_neg, augmentB_mul_augmentT, Matrix.neg_mul, sub_eq_add_neg]
  have hdet_fac := congrArg Matrix.det hfac
  have hdet_negB : (-augmentB U).det = 1 := by
    have hm := congrArg Matrix.det (show (-augmentB U) * (-augmentT U) = 1 by
      rw [neg_mul_neg, augmentB_mul_augmentT])
    rwa [Matrix.det_mul, det_neg_augmentT, mul_one, Matrix.det_one] at hm
  have hRHS : (1 - augmentB U * augmentDelta S).det = (1 - U * S).det := by
    rw [one_sub_augmentB_mul_augmentDelta, Matrix.det_reindex_self,
      one_sub_augmentBRaw_mul_fromBlocks_delta, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one,
      mul_one]
  rw [Matrix.det_mul, hdet_negB, one_mul, hRHS] at hdet_fac
  rw [hdet_fac, det_neg_augmentT, one_mul]

/-- Equivalence of invertibility between `-augmentT U + augmentDelta S` and `1 - U * S`. -/
theorem isUnit_neg_augmentT_add_augmentDelta_iff {q : ℕ} (U S : Matrix (Fin q) (Fin q) ℝ) :
    IsUnit (-augmentT U + augmentDelta S) ↔ IsUnit (1 - U * S) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det,
    det_neg_augmentT_add_augmentDelta, det_neg_augmentT, one_mul]

/-- **Hurwitz-augmented Kulkarni resolvent identity.**
Whenever `1 - U * S` is invertible, `-augmentT U + augmentDelta S` is invertible and
`augmentAlpha α₀ ⬝ᵥ ((-augmentT U + augmentDelta S)⁻¹ *ᵥ (-(augmentT U *ᵥ 1)))` equals
`α₀ ⬝ᵥ ((1 - U * S)⁻¹ *ᵥ 1)`. -/
theorem augmentAlpha_dotProduct_inv_neg_augmentT_add_augmentDelta {q : ℕ}
    (α₀ : Fin q → ℝ) (U S : Matrix (Fin q) (Fin q) ℝ) (hUS : IsUnit (1 - U * S)) :
    augmentAlpha α₀ ⬝ᵥ ((-augmentT U + augmentDelta S)⁻¹ *ᵥ (-(augmentT U *ᵥ 1))) =
      α₀ ⬝ᵥ ((1 - U * S)⁻¹ *ᵥ 1) := by
  have hUaug : IsUnit (-augmentT U + augmentDelta S) :=
    (isUnit_neg_augmentT_add_augmentDelta_iff U S).mpr hUS
  let e := sumSameEquiv q
  let w₁ : Fin q → ℝ := (1 - U * S)⁻¹ *ᵥ 1
  let w₂ : Fin q → ℝ := 1 + ((U + 1) ^ 2 * S) *ᵥ w₁
  let w : Fin (2 * q) → ℝ := Sum.elim w₁ w₂ ∘ e.symm
  have hB_eq :
      (-augmentB U) * (-augmentT U + augmentDelta S) =
        (1 - augmentBRaw U * Matrix.fromBlocks S 0 0 0).submatrix e.symm e.symm := by
    rw [Matrix.mul_add, neg_mul_neg, augmentB_mul_augmentT, Matrix.neg_mul, ← sub_eq_add_neg,
      one_sub_augmentB_mul_augmentDelta, Matrix.reindex_apply]
  have hsub_w :
      (1 - augmentBRaw U * Matrix.fromBlocks S 0 0 0).submatrix e.symm e.symm *ᵥ w = 1 := by
    rw [Matrix.submatrix_mulVec_equiv]
    have hw_comp : w ∘ e.symm.symm = Sum.elim w₁ w₂ := by
      ext x
      simp [w]
    have hsum_eq :
        (1 - augmentBRaw U * Matrix.fromBlocks S 0 0 0) *ᵥ Sum.elim w₁ w₂ = 1 := by
      rw [one_sub_augmentBRaw_mul_fromBlocks_delta, Matrix.fromBlocks_mulVec]
      have htop : (1 - U * S) *ᵥ w₁ = 1 := mulVec_inv_mulVec hUS 1
      ext (i | i)
      · simp [htop]
      · simp [w₂, Matrix.neg_mulVec]
    rw [hw_comp, hsum_eq]
    rfl
  have hmw : (-augmentT U + augmentDelta S) *ᵥ w = -(augmentT U *ᵥ 1) := by
    calc
      (-augmentT U + augmentDelta S) *ᵥ w
          = ((-augmentT U) * ((-augmentB U) * (-augmentT U + augmentDelta S))) *ᵥ w := by
              rw [← Matrix.mul_assoc, neg_mul_neg, augmentT_mul_augmentB, Matrix.one_mul]
      _ = (-augmentT U) *ᵥ
            ((1 - augmentBRaw U * Matrix.fromBlocks S 0 0 0).submatrix e.symm e.symm *ᵥ w) := by
              rw [hB_eq, Matrix.mulVec_mulVec]
      _ = -(augmentT U *ᵥ 1) := by rw [hsub_w, Matrix.neg_mulVec]
  rw [inv_mulVec_eq_of_mulVec_eq hUaug hmw]
  change (Sum.elim α₀ 0 ∘ e.symm) ⬝ᵥ (Sum.elim w₁ w₂ ∘ e.symm) = α₀ ⬝ᵥ w₁
  rw [comp_equiv_dotProduct_comp_equiv, sumElim_dotProduct_sumElim, zero_dotProduct, add_zero]

/-- The `(2 * (n * N)) × n` Kronecker reward matrix `K = [[I_n ⊗ 1_N], [0]]`, with entry `1` on
the top half `Fin (n * N)` whenever the block index matches column `j` and `0` elsewhere. -/
def kroneckerRewardK (n N : ℕ) : Matrix (Fin (2 * (n * N))) (Fin n) ℝ :=
  Matrix.of fun row j ↦
    match (sumSameEquiv (n * N)).symm row with
    | Sum.inl r => if (finProdFinEquiv.symm r).1 = j then 1 else 0
    | Sum.inr _ => 0

/-- Definitional expansion of `kroneckerRewardK`. -/
theorem kroneckerRewardK_def (n N : ℕ) :
    kroneckerRewardK n N =
      Matrix.of fun row j ↦
        match (sumSameEquiv (n * N)).symm row with
        | Sum.inl r => if (finProdFinEquiv.symm r).1 = j then 1 else 0
        | Sum.inr _ => 0 := by
  unfold kroneckerRewardK; rfl

/-- Entrywise evaluation of `kroneckerRewardK`. -/
@[simp, grind =]
theorem kroneckerRewardK_apply (n N : ℕ) (row : Fin (2 * (n * N))) (j : Fin n) :
    kroneckerRewardK n N row j =
      match (sumSameEquiv (n * N)).symm row with
      | Sum.inl r => if (finProdFinEquiv.symm r).1 = j then 1 else 0
      | Sum.inr _ => 0 := by
  unfold kroneckerRewardK; rfl

/-- **Entrywise nonnegativity of `kroneckerRewardK`.**
Every entry of `kroneckerRewardK n N` belongs to `{0, 1}` and is therefore nonnegative. -/
theorem isEntrywiseNonneg_kroneckerRewardK (n N : ℕ) :
    (kroneckerRewardK n N).IsEntrywiseNonneg := by
  intro row j
  rw [kroneckerRewardK_apply]
  rcases (sumSameEquiv (n * N)).symm row with r | _
  · dsimp only
    split_ifs <;> norm_num
  · exact le_rfl

/-- Evaluating `kroneckerRewardK n N *ᵥ s` produces `s_j` on block `j` in the top `n * N`
coordinates and `0` in the bottom `n * N` coordinates. -/
@[simp]
theorem kroneckerRewardK_mulVec_apply (n N : ℕ) (s : Fin n → ℝ) (row : Fin (2 * (n * N))) :
    (kroneckerRewardK n N *ᵥ s) row =
      match (sumSameEquiv (n * N)).symm row with
      | Sum.inl r => s (finProdFinEquiv.symm r).1
      | Sum.inr _ => 0 := by
  rw [Matrix.mulVec, dotProduct]
  rcases hrow : (sumSameEquiv (n * N)).symm row with r | _
  · rw [Finset.sum_eq_single (finProdFinEquiv.symm r).1]
    · rw [kroneckerRewardK_apply, hrow]
      simp
    · intro j _ hj
      rw [kroneckerRewardK_apply, hrow]
      dsimp only
      rw [ite_eq_right (fun h ↦ absurd h hj.symm), zero_mul]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · simp_rw [kroneckerRewardK_apply, hrow]
    simp

/-- **Kronecker reward diagonal identity.**
For all `s : Fin n → ℝ`, `Matrix.diagonal (kroneckerRewardK n N *ᵥ s)` coincides identically with
`augmentDelta (diagBlockS N s)`. -/
@[simp]
theorem diagonal_kroneckerRewardK_mulVec (n N : ℕ) (s : Fin n → ℝ) :
    Matrix.diagonal (kroneckerRewardK n N *ᵥ s) = augmentDelta (diagBlockS N s) := by
  ext row col
  by_cases hrc : row = col
  · subst hrc
    rw [Matrix.diagonal_apply_eq, kroneckerRewardK_mulVec_apply, augmentDelta_def,
      Matrix.reindex_apply, Matrix.submatrix_apply]
    cases (sumSameEquiv (n * N)).symm row <;> simp [diagBlockS]
  · have hsymm : (sumSameEquiv (n * N)).symm row ≠ (sumSameEquiv (n * N)).symm col :=
      fun h ↦ hrc ((sumSameEquiv (n * N)).symm.injective h)
    rw [Matrix.diagonal_apply_ne _ hrc, augmentDelta_def, Matrix.reindex_apply,
      Matrix.submatrix_apply]
    rcases h1 : (sumSameEquiv (n * N)).symm row with r₁ | r₁ <;>
      rcases h2 : (sumSameEquiv (n * N)).symm col with r₂ | r₂
    · rw [h1, h2] at hsymm
      have hr : r₁ ≠ r₂ := fun h ↦ hsymm (congrArg Sum.inl h)
      simp [diagBlockS, hr]
    · simp
    · simp
    · simp

end Papers.arxiv_2605_15395
