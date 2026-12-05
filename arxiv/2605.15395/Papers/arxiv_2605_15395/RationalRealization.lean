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

public import PaperLib.Analysis.ODE.Observability
public import PaperLib.LinearAlgebra.Matrix.Metzler
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

import PaperLib.LinearAlgebra.Matrix.BlockDeterminant
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# Multivariate Rational State-Space Realization and Closing-Column Normalization

This module formalizes the constructive linear-systems realization and closing-column normalization
in Section 3 of Oscar Peralta, *Equivalence and Separation for Multivariate Matrix-Exponential and
Phase-Type Distribution Classes* (`arXiv:2605.15395`), under standard Lean axioms:

1. **Affine matrix pencils and state-space transfer evaluations**:
   `realizationPencil` (`1 - ∑ j, s j • A j`), `realizationEval`
   (`η ⬝ᵥ ((realizationPencil A s)⁻¹ *ᵥ b)`), and `fornasiniMarchesiniEval`.
2. **Constructive real multivariate rational realization**:
   unimodular polynomial realization (`exists_polynomial_realization`), linear-variable
   decomposition of multivariate polynomials vanishing at `0`, Schur-complement reciprocal
   realization (`exists_inv_polynomial_realization`), Fornasini–Marchesini realization
   (`exists_fornasini_marchesini_realization`), the `(ρ + 1)`-state augmentation to constant-input
   form (`fornasini_marchesini_to_constant_input`), and the full constant-input rational
   realization (`exists_realization_of_eval_zero_ne_zero`).
3. **Complex-to-real block realification**:
   doubling the state dimension from `N` to `2 * N` via `2 × 2` real-imaginary block matrices to
   extract the real part of a complex state-space realization
   (`exists_real_realization_of_complex`).
4. **Closing-column normalization to `1`**:
   similarity transformation sending any nonzero closing vector `b` to `1` while preserving the
   pencil determinant and transfer evaluation (`exists_realization_closing_one`).

## Main declarations

* `Papers.«arxiv-2605.15395».realizationPencil`, `Papers.«arxiv-2605.15395».realizationEval`,
  `Papers.«arxiv-2605.15395».fornasiniMarchesiniEval`.
* `Papers.«arxiv-2605.15395».exists_polynomial_realization`,
  `Papers.«arxiv-2605.15395».fornasini_marchesini_to_constant_input`,
  `Papers.«arxiv-2605.15395».exists_fornasini_marchesini_realization`,
  `Papers.«arxiv-2605.15395».exists_realization_of_eval_zero_ne_zero`.
* `Papers.«arxiv-2605.15395».exists_real_realization_of_complex`,
  `Papers.«arxiv-2605.15395».exists_realization_closing_one`.

## Source correspondence

* `MVME_MVPH_Final.tex`, Section 3 (`\label{sec-mvme}`):
  - `\label{thm-alpay}` and `\label{eq-alpay}` (lines 163–198): `realizationPencil`,
    `realizationEval`, `fornasiniMarchesiniEval`, `fornasini_marchesini_to_constant_input`,
    `exists_fornasini_marchesini_realization`, `exists_realization_of_eval_zero_ne_zero`.
  - `\label{rem-real-realization}` (lines 200–202): `exists_real_realization_of_complex`.
  - `\label{lem-input-one}` (lines 206–232): `exists_realization_closing_one`.
-/

public section

open Polynomial
open scoped Matrix

namespace Papers.arxiv_2605_15395

/-! ### 1. Linear Pencil and State-Space Transfer Evaluation -/

/-- The affine matrix pencil `1 - ∑ j, s j • A j` on `ℝ^N` associated to a family of `n` real
`N × N` matrices `A` and transform vector `s : Fin n → ℝ`. -/
def realizationPencil {n N : ℕ} (A : Fin n → Matrix (Fin N) (Fin N) ℝ)
    (s : Fin n → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  1 - ∑ j, s j • A j

/-- Definitional expansion of `realizationPencil`. -/
theorem realizationPencil_def {n N : ℕ} (A : Fin n → Matrix (Fin N) (Fin N) ℝ)
    (s : Fin n → ℝ) :
    realizationPencil A s = 1 - ∑ j, s j • A j := by
  rfl

/-- Entrywise evaluation of `realizationPencil`. -/
@[simp, grind =]
theorem realizationPencil_apply {n N : ℕ} (A : Fin n → Matrix (Fin N) (Fin N) ℝ)
    (s : Fin n → ℝ) (i k : Fin N) :
    realizationPencil A s i k = (1 : Matrix (Fin N) (Fin N) ℝ) i k - ∑ j, s j * A j i k := by
  simp [realizationPencil, Matrix.sum_apply]

/-- At the origin `s = 0`, the realization pencil equals the identity matrix. -/
@[simp, grind =]
theorem realizationPencil_zero {n N : ℕ} (A : Fin n → Matrix (Fin N) (Fin N) ℝ) :
    realizationPencil A 0 = 1 := by
  simp [realizationPencil]

/-- At the origin `s = 0`, `(realizationPencil A 0).det = 1`. -/
theorem det_realizationPencil_zero {n N : ℕ} (A : Fin n → Matrix (Fin N) (Fin N) ℝ) :
    (realizationPencil A 0).det = 1 := by
  simp

/-- At the origin `s = 0`, `realizationPencil A 0` is invertible. -/
theorem isUnit_realizationPencil_zero {n N : ℕ} (A : Fin n → Matrix (Fin N) (Fin N) ℝ) :
    IsUnit (realizationPencil A 0) := by
  simp

/-- Over `ℝ`, `realizationPencil A s` is invertible if and only if its determinant is nonzero. -/
theorem isUnit_realizationPencil_iff_det_ne_zero {n N : ℕ}
    (A : Fin n → Matrix (Fin N) (Fin N) ℝ) (s : Fin n → ℝ) :
    IsUnit (realizationPencil A s) ↔ (realizationPencil A s).det ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

/-- The constant-input state-space transfer evaluation `η ⬝ᵥ ((1 - ∑ j, s j • A j)⁻¹ *ᵥ b)` at
`s : Fin n → ℝ`. -/
noncomputable def realizationEval {n N : ℕ} (η : Fin N → ℝ)
    (A : Fin n → Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ) (s : Fin n → ℝ) : ℝ :=
  η ⬝ᵥ ((realizationPencil A s)⁻¹ *ᵥ b)

/-- Definitional expansion of `realizationEval`. -/
theorem realizationEval_def {n N : ℕ} (η : Fin N → ℝ)
    (A : Fin n → Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ) (s : Fin n → ℝ) :
    realizationEval η A b s = η ⬝ᵥ ((realizationPencil A s)⁻¹ *ᵥ b) := by
  rfl

/-- At the origin `s = 0`, `realizationEval η A b 0` reduces to the inner product `η ⬝ᵥ b`. -/
@[simp, grind =]
theorem realizationEval_zero {n N : ℕ} (η : Fin N → ℝ)
    (A : Fin n → Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ) :
    realizationEval η A b 0 = η ⬝ᵥ b := by
  simp [realizationEval]

/-- The Fornasini–Marchesini transfer evaluation
`d + c ⬝ᵥ ((1 - ∑ j, s j • R j)⁻¹ *ᵥ (∑ j, s j • bVec j))` at `s : Fin n → ℝ`. -/
noncomputable def fornasiniMarchesiniEval {n ρ : ℕ} (d : ℝ) (c : Fin ρ → ℝ)
    (R : Fin n → Matrix (Fin ρ) (Fin ρ) ℝ) (bVec : Fin n → Fin ρ → ℝ) (s : Fin n → ℝ) : ℝ :=
  d + c ⬝ᵥ ((realizationPencil R s)⁻¹ *ᵥ ∑ j, s j • bVec j)

/-- Definitional expansion of `fornasiniMarchesiniEval`. -/
theorem fornasiniMarchesiniEval_def {n ρ : ℕ} (d : ℝ) (c : Fin ρ → ℝ)
    (R : Fin n → Matrix (Fin ρ) (Fin ρ) ℝ) (bVec : Fin n → Fin ρ → ℝ) (s : Fin n → ℝ) :
    fornasiniMarchesiniEval d c R bVec s =
      d + c ⬝ᵥ ((realizationPencil R s)⁻¹ *ᵥ ∑ j, s j • bVec j) := by
  rfl

/-- At the origin `s = 0`, `fornasiniMarchesiniEval d c R bVec 0 = d`. -/
@[simp, grind =]
theorem fornasiniMarchesiniEval_zero {n ρ : ℕ} (d : ℝ) (c : Fin ρ → ℝ)
    (R : Fin n → Matrix (Fin ρ) (Fin ρ) ℝ) (bVec : Fin n → Fin ρ → ℝ) :
    fornasiniMarchesiniEval d c R bVec 0 = d := by
  simp [fornasiniMarchesiniEval]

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

private lemma realizationPencil_submatrix_equiv {ι : Type*} [DecidableEq ι]
    {n N : ℕ} (e : ι ≃ Fin N) (B : Fin n → Matrix ι ι ℝ) (s : Fin n → ℝ) :
    realizationPencil (fun j ↦ (B j).submatrix e.symm e.symm) s =
      (1 - ∑ j, s j • B j).submatrix e.symm e.symm := by
  ext i k
  simp [realizationPencil, Matrix.sum_apply, Matrix.one_apply]

private lemma det_realizationPencil_submatrix_equiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n N : ℕ} (e : ι ≃ Fin N) (B : Fin n → Matrix ι ι ℝ) (s : Fin n → ℝ) :
    (realizationPencil (fun j ↦ (B j).submatrix e.symm e.symm) s).det =
      (1 - ∑ j, s j • B j).det := by
  rw [realizationPencil_submatrix_equiv, Matrix.det_submatrix_equiv_self]

private lemma isUnit_realizationPencil_submatrix_equiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n N : ℕ} (e : ι ≃ Fin N) (B : Fin n → Matrix ι ι ℝ) (s : Fin n → ℝ) :
    IsUnit (realizationPencil (fun j ↦ (B j).submatrix e.symm e.symm) s) ↔
      IsUnit (1 - ∑ j, s j • B j) := by
  rw [realizationPencil_submatrix_equiv, Matrix.isUnit_submatrix_equiv]

private lemma realizationEval_submatrix_equiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n N : ℕ} (e : ι ≃ Fin N) (η : ι → ℝ) (B : Fin n → Matrix ι ι ℝ) (b : ι → ℝ)
    (s : Fin n → ℝ) :
    realizationEval (η ∘ e.symm) (fun j ↦ (B j).submatrix e.symm e.symm) (b ∘ e.symm) s =
      η ⬝ᵥ ((1 - ∑ j, s j • B j)⁻¹ *ᵥ b) := by
  rw [realizationEval_def, realizationPencil_submatrix_equiv, Matrix.inv_submatrix_equiv,
    Matrix.submatrix_mulVec_equiv]
  have hcomp : (b ∘ e.symm) ∘ e.symm.symm = b := by
    ext x
    simp
  rw [hcomp, comp_equiv_dotProduct_comp_equiv]

/-! ### 2. Constructive Real Multivariate State-Space Realization -/

private lemma vecMulVec_mulVec {m n R : Type*} [Fintype n] [CommRing R]
    (u : m → R) (v w : n → R) :
    Matrix.vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma exists_add_unimodular_realization {n N₁ N₂ : ℕ}
    (η₁ : Fin N₁ → ℝ) (A₁ : Fin n → Matrix (Fin N₁) (Fin N₁) ℝ) (b₁ : Fin N₁ → ℝ)
    (η₂ : Fin N₂ → ℝ) (A₂ : Fin n → Matrix (Fin N₂) (Fin N₂) ℝ) (b₂ : Fin N₂ → ℝ)
    (h₁ : ∀ s, (realizationPencil A₁ s).det = 1)
    (h₂ : ∀ s, (realizationPencil A₂ s).det = 1) :
    ∃ (η : Fin (N₁ + N₂) → ℝ) (A : Fin n → Matrix (Fin (N₁ + N₂)) (Fin (N₁ + N₂)) ℝ)
      (b : Fin (N₁ + N₂) → ℝ),
      ∀ s : Fin n → ℝ,
        (realizationPencil A s).det = 1 ∧
          realizationEval η A b s = realizationEval η₁ A₁ b₁ s + realizationEval η₂ A₂ b₂ s := by
  let e := finSumFinEquiv (m := N₁) (n := N₂)
  let B : Fin n → Matrix (Fin N₁ ⊕ Fin N₂) (Fin N₁ ⊕ Fin N₂) ℝ :=
    fun j ↦ Matrix.fromBlocks (A₁ j) 0 0 (A₂ j)
  refine ⟨Sum.elim η₁ η₂ ∘ e.symm, fun j ↦ (B j).submatrix e.symm e.symm,
    Sum.elim b₁ b₂ ∘ e.symm, fun s ↦ ?_⟩
  have hpen : 1 - ∑ j, s j • B j =
      Matrix.fromBlocks (realizationPencil A₁ s) 0 0 (realizationPencil A₂ s) := by
    ext (i | i) (k | k) <;> simp [B, realizationPencil, Matrix.sum_apply, Matrix.one_apply]
  have hdet : (1 - ∑ j, s j • B j).det = 1 := by
    rw [hpen, Matrix.det_fromBlocks_zero₂₁, h₁ s, h₂ s, mul_one]
  refine ⟨(det_realizationPencil_submatrix_equiv e B s).trans hdet, ?_⟩
  rw [realizationEval_submatrix_equiv]
  have hU₁ : IsUnit (realizationPencil A₁ s) :=
    (isUnit_realizationPencil_iff_det_ne_zero A₁ s).mpr (by rw [h₁ s]; exact one_ne_zero)
  have hU₂ : IsUnit (realizationPencil A₂ s) :=
    (isUnit_realizationPencil_iff_det_ne_zero A₂ s).mpr (by rw [h₂ s]; exact one_ne_zero)
  have hU : IsUnit (1 - ∑ j, s j • B j) := by
    rw [Matrix.isUnit_iff_isUnit_det, hdet]
    exact isUnit_one
  let w : Fin N₁ ⊕ Fin N₂ → ℝ :=
    Sum.elim ((realizationPencil A₁ s)⁻¹ *ᵥ b₁) ((realizationPencil A₂ s)⁻¹ *ᵥ b₂)
  have hmw : (1 - ∑ j, s j • B j) *ᵥ w = Sum.elim b₁ b₂ := by
    rw [hpen, Matrix.fromBlocks_mulVec]
    simp [w, mulVec_inv_mulVec hU₁, mulVec_inv_mulVec hU₂]
  rw [inv_mulVec_eq_of_mulVec_eq hU hmw]
  simp [w, realizationEval]

private lemma exists_cascade_realization {n N₁ N₂ : ℕ}
    (η₁ : Fin N₁ → ℝ) (A₁ : Fin n → Matrix (Fin N₁) (Fin N₁) ℝ) (b₁ : Fin N₁ → ℝ)
    (η₂ : Fin N₂ → ℝ) (A₂ : Fin n → Matrix (Fin N₂) (Fin N₂) ℝ) (b₂ : Fin N₂ → ℝ) :
    ∃ (η : Fin (N₁ + N₂) → ℝ) (A : Fin n → Matrix (Fin (N₁ + N₂)) (Fin (N₁ + N₂)) ℝ)
      (b : Fin (N₁ + N₂) → ℝ),
      (b₂ ≠ 0 → b ≠ 0) ∧
      ∀ s : Fin n → ℝ,
        (realizationPencil A s).det =
          (realizationPencil A₁ s).det * (realizationPencil A₂ s).det ∧
        (IsUnit (realizationPencil A₁ s) → IsUnit (realizationPencil A₂ s) →
          realizationEval η A b s =
            realizationEval η₁ A₁ b₁ s * realizationEval η₂ A₂ b₂ s) := by
  let e := finSumFinEquiv (m := N₁) (n := N₂)
  let B : Fin n → Matrix (Fin N₁ ⊕ Fin N₂) (Fin N₁ ⊕ Fin N₂) ℝ :=
    fun j ↦ Matrix.fromBlocks (A₁ j) (Matrix.vecMulVec b₁ (η₂ ᵥ* A₂ j)) 0 (A₂ j)
  let η₀ : Fin N₁ ⊕ Fin N₂ → ℝ := Sum.elim η₁ 0
  let b₀ : Fin N₁ ⊕ Fin N₂ → ℝ := Sum.elim ((η₂ ⬝ᵥ b₂) • b₁) b₂
  refine ⟨η₀ ∘ e.symm, fun j ↦ (B j).submatrix e.symm e.symm, b₀ ∘ e.symm, ?_, fun s ↦ ?_⟩
  · intro hb₂ hb
    apply hb₂
    ext i
    have hbi := congrFun hb (e (Sum.inr i))
    simpa [b₀] using hbi
  · let C₂ : Matrix (Fin N₂) (Fin N₂) ℝ := ∑ j, s j • A₂ j
    have hvec_C₂ : η₂ ᵥ* C₂ = ∑ j, s j • (η₂ ᵥ* A₂ j) := by
      simp [C₂, Matrix.vecMul_sum, Matrix.vecMul_smul]
    have hpen : 1 - ∑ j, s j • B j =
        Matrix.fromBlocks (realizationPencil A₁ s)
          (-Matrix.vecMulVec b₁ (η₂ ᵥ* C₂)) 0 (realizationPencil A₂ s) := by
      ext (i | i) (k | k)
      · simp [B, realizationPencil, Matrix.sum_apply, Matrix.one_apply]
      · simp [B, hvec_C₂, Matrix.sum_apply, Matrix.vecMulVec_apply, Finset.mul_sum, mul_left_comm]
      · simp [B, Matrix.sum_apply]
      · simp [B, realizationPencil, Matrix.sum_apply, Matrix.one_apply]
    have hdet : (1 - ∑ j, s j • B j).det =
        (realizationPencil A₁ s).det * (realizationPencil A₂ s).det := by
      rw [hpen, Matrix.det_fromBlocks_zero₂₁]
    refine ⟨(det_realizationPencil_submatrix_equiv e B s).trans hdet, fun hU₁ hU₂ ↦ ?_⟩
    rw [realizationEval_submatrix_equiv]
    have hU : IsUnit (1 - ∑ j, s j • B j) := by
      rw [hpen, Matrix.isUnit_fromBlocks_zero₂₁]
      exact ⟨hU₁, hU₂⟩
    let w₂ : Fin N₂ → ℝ := (realizationPencil A₂ s)⁻¹ *ᵥ b₂
    let w₁ : Fin N₁ → ℝ := (η₂ ⬝ᵥ w₂) • ((realizationPencil A₁ s)⁻¹ *ᵥ b₁)
    have hC₂_w₂ : C₂ *ᵥ w₂ = w₂ - b₂ := by
      have hsub : C₂ = 1 - realizationPencil A₂ s := by
        simp [C₂, realizationPencil]
      rw [hsub, Matrix.sub_mulVec, Matrix.one_mulVec, mulVec_inv_mulVec hU₂]
    have hdot : (η₂ ᵥ* C₂) ⬝ᵥ w₂ = η₂ ⬝ᵥ w₂ - η₂ ⬝ᵥ b₂ := by
      rw [← Matrix.dotProduct_mulVec, hC₂_w₂, dotProduct_sub]
    have hmw : (1 - ∑ j, s j • B j) *ᵥ Sum.elim w₁ w₂ = b₀ := by
      rw [hpen, Matrix.fromBlocks_mulVec]
      have htop :
          realizationPencil A₁ s *ᵥ w₁ + (-Matrix.vecMulVec b₁ (η₂ ᵥ* C₂)) *ᵥ w₂ =
            (η₂ ⬝ᵥ b₂) • b₁ := by
        rw [Matrix.mulVec_smul, mulVec_inv_mulVec hU₁, Matrix.neg_mulVec, vecMulVec_mulVec, hdot]
        ext i
        simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
        ring
      have hbot : realizationPencil A₂ s *ᵥ w₂ = b₂ := mulVec_inv_mulVec hU₂ b₂
      simp [b₀, htop, hbot]
    rw [inv_mulVec_eq_of_mulVec_eq hU hmw]
    simp [η₀, w₁, w₂, realizationEval, dotProduct_smul, mul_comm]

/-- **Constructive unimodular state-space realization for multivariate polynomials.**
Every real multivariate polynomial `P : MvPolynomial (Fin n) ℝ` admits a finite-dimensional
constant-input realization `(N, η, A, b)` with `1 ≤ N` whose matrix pencil `1 - ∑ j, s j • A j`
has determinant identically equal to `1` and whose transfer function equals `MvPolynomial.eval s P`
for all `s : Fin n → ℝ`. -/
theorem exists_polynomial_realization {n : ℕ} (P : MvPolynomial (Fin n) ℝ) :
    ∃ (N : ℕ) (_ : 1 ≤ N) (η : Fin N → ℝ) (A : Fin n → Matrix (Fin N) (Fin N) ℝ)
      (b : Fin N → ℝ),
      ∀ s : Fin n → ℝ,
        (realizationPencil A s).det = 1 ∧
          realizationEval η A b s = MvPolynomial.eval s P := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    refine ⟨1, le_rfl, ![c], fun _ ↦ 0, ![1], fun s ↦ ?_⟩
    have hpen : realizationPencil (fun _ : Fin n ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ)) s = 1 := by
      simp [realizationPencil]
    refine ⟨by simp [hpen], ?_⟩
    simp [realizationEval, hpen, dotProduct]
  | add P₁ P₂ ih₁ ih₂ =>
    obtain ⟨N₁, hN₁, η₁, A₁, b₁, h₁⟩ := ih₁
    obtain ⟨N₂, _, η₂, A₂, b₂, h₂⟩ := ih₂
    obtain ⟨η, A, b, hsum⟩ := exists_add_unimodular_realization η₁ A₁ b₁ η₂ A₂ b₂
      (fun s ↦ (h₁ s).1) (fun s ↦ (h₂ s).1)
    refine ⟨N₁ + N₂, Nat.le_add_right_of_le hN₁, η, A, b, fun s ↦ ?_⟩
    refine ⟨(hsum s).1, ?_⟩
    rw [(hsum s).2, (h₁ s).2, (h₂ s).2, map_add]
  | mul_X P₁ k ih =>
    obtain ⟨N₁, hN₁, η₁, A₁, b₁, h₁⟩ := ih
    let E₀₁ : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
    let Aₓ : Fin n → Matrix (Fin 2) (Fin 2) ℝ := fun j ↦ if j = k then E₀₁ else 0
    have hX : ∀ s : Fin n → ℝ,
        (realizationPencil Aₓ s).det = 1 ∧ realizationEval ![1, 0] Aₓ ![0, 1] s = s k := by
      intro s
      have hpen : realizationPencil Aₓ s = !![1, -s k; 0, 1] := by
        ext i r
        fin_cases i <;> fin_cases r <;> simp [realizationPencil, Aₓ, E₀₁]
      have hdet : (realizationPencil Aₓ s).det = 1 := by
        rw [hpen, Matrix.det_fin_two_of]
        ring
      have hU : IsUnit (realizationPencil Aₓ s) :=
        (isUnit_realizationPencil_iff_det_ne_zero Aₓ s).mpr (by rw [hdet]; exact one_ne_zero)
      have hmw : realizationPencil Aₓ s *ᵥ ![s k, 1] = ![0, 1] := by
        rw [hpen]
        ext i
        fin_cases i <;> simp [Matrix.mulVec, dotProduct]
      refine ⟨hdet, ?_⟩
      rw [realizationEval_def, inv_mulVec_eq_of_mulVec_eq hU hmw]
      simp [dotProduct]
    obtain ⟨η, A, b, _, hmul⟩ := exists_cascade_realization η₁ A₁ b₁ ![1, 0] Aₓ ![0, 1]
    refine ⟨N₁ + 2, by omega, η, A, b, fun s ↦ ?_⟩
    have hU₁ : IsUnit (realizationPencil A₁ s) :=
      (isUnit_realizationPencil_iff_det_ne_zero A₁ s).mpr (by rw [(h₁ s).1]; exact one_ne_zero)
    have hU₂ : IsUnit (realizationPencil Aₓ s) :=
      (isUnit_realizationPencil_iff_det_ne_zero Aₓ s).mpr (by rw [(hX s).1]; exact one_ne_zero)
    refine ⟨by rw [(hmul s).1, (h₁ s).1, (hX s).1, mul_one], ?_⟩
    rw [(hmul s).2 hU₁ hU₂, (h₁ s).2, (hX s).2, map_mul, MvPolynomial.eval_X]

private lemma exists_sum_X_mul_of_eval_zero_eq_zero {n : ℕ} (g : MvPolynomial (Fin n) ℝ)
    (hg : MvPolynomial.eval 0 g = 0) :
    ∃ gVec : Fin n → MvPolynomial (Fin n) ℝ, g = ∑ j : Fin n, MvPolynomial.X j * gVec j := by
  classical
  have hcoeff0 : g.coeff 0 = 0 := by
    have h0 : MvPolynomial.eval (0 : Fin n → ℝ) g = MvPolynomial.constantCoeff g := by
      simp
    rwa [h0, MvPolynomial.constantCoeff_eq] at hg
  have hexists : ∀ m ∈ g.support, ∃ k : Fin n, 0 < m k := by
    intro m hm
    have hm0 : m ≠ 0 := by
      intro h
      subst h
      exact (MvPolynomial.mem_support_iff.mp hm) hcoeff0
    by_contra! hle
    apply hm0
    ext k
    exact Nat.eq_zero_of_le_zero (hle k)
  let gVec : Fin n → MvPolynomial (Fin n) ℝ := fun j ↦
    ∑ m ∈ g.support,
      if hm : ∃ k : Fin n, 0 < m k then
        if Classical.choose hm = j then
          MvPolynomial.monomial (m - Finsupp.single j 1) (g.coeff m)
        else 0
      else 0
  refine ⟨gVec, ?_⟩
  calc
    g = ∑ m ∈ g.support, MvPolynomial.monomial m (g.coeff m) := g.as_sum
    _ = ∑ m ∈ g.support, ∑ j : Fin n,
          MvPolynomial.X j *
            (if hm : ∃ k : Fin n, 0 < m k then
              if Classical.choose hm = j then
                MvPolynomial.monomial (m - Finsupp.single j 1) (g.coeff m)
              else 0
            else 0) := by
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hpos := hexists m hm
        let j₀ := Classical.choose hpos
        have hj₀ : 0 < m j₀ := Classical.choose_spec hpos
        split_ifs
        have hsum_j :
            (∑ j : Fin n,
              MvPolynomial.X j *
                (if j₀ = j then
                  MvPolynomial.monomial (m - Finsupp.single j 1) (g.coeff m)
                else 0)) =
              MvPolynomial.X j₀ * MvPolynomial.monomial (m - Finsupp.single j₀ 1) (g.coeff m) := by
          rw [Finset.sum_eq_single j₀]
          · simp
          · intro j _ hj
            simp [Ne.symm hj]
          · intro hj₀_mem
            exact absurd (Finset.mem_univ j₀) hj₀_mem
        rw [hsum_j, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
        have hexp : Finsupp.single j₀ 1 + (m - Finsupp.single j₀ 1) = m := by
          ext k
          by_cases hk : k = j₀
          · subst hk
            simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
            omega
          · simp [Finsupp.single_eq_of_ne hk]
        rw [hexp]
    _ = ∑ j : Fin n, MvPolynomial.X j * gVec j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]

private lemma exists_fm_zero_realization_finset {n : ℕ} (S : Finset (Fin n))
    (gVec : Fin n → MvPolynomial (Fin n) ℝ) :
    ∃ (ρ : ℕ) (_ : 1 ≤ ρ) (c : Fin ρ → ℝ) (R : Fin n → Matrix (Fin ρ) (Fin ρ) ℝ)
      (bVec : Fin n → Fin ρ → ℝ),
      ∀ s : Fin n → ℝ,
        (realizationPencil R s).det = 1 ∧
          c ⬝ᵥ ((realizationPencil R s)⁻¹ *ᵥ ∑ j, s j • bVec j) =
            ∑ j ∈ S, s j * MvPolynomial.eval s (gVec j) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨1, le_rfl, 0, fun _ ↦ 0, fun _ ↦ 0, fun s ↦ ?_⟩
    simp [realizationPencil]
  | @insert j₀ S hj₀ ih =>
    obtain ⟨ρ₁, hρ₁, c₁, R₁, b₁, h₁⟩ := ih
    obtain ⟨ρ₂, _, η₂, A₂, d₂, h₂⟩ := exists_polynomial_realization (gVec j₀)
    let e := finSumFinEquiv (m := ρ₁) (n := ρ₂)
    let B : Fin n → Matrix (Fin ρ₁ ⊕ Fin ρ₂) (Fin ρ₁ ⊕ Fin ρ₂) ℝ :=
      fun j ↦ Matrix.fromBlocks (R₁ j) 0 0 (A₂ j)
    let bRaw : Fin n → Fin ρ₁ ⊕ Fin ρ₂ → ℝ :=
      fun j ↦ Sum.elim (b₁ j) (if j = j₀ then d₂ else 0)
    refine ⟨ρ₁ + ρ₂, Nat.le_add_right_of_le hρ₁, Sum.elim c₁ η₂ ∘ e.symm,
      fun j ↦ (B j).submatrix e.symm e.symm, fun j ↦ bRaw j ∘ e.symm, fun s ↦ ?_⟩
    have hpen : 1 - ∑ j, s j • B j =
        Matrix.fromBlocks (realizationPencil R₁ s) 0 0 (realizationPencil A₂ s) := by
      ext (i | i) (k | k) <;> simp [B, realizationPencil, Matrix.sum_apply, Matrix.one_apply]
    have hdet : (1 - ∑ j, s j • B j).det = 1 := by
      rw [hpen, Matrix.det_fromBlocks_zero₂₁, (h₁ s).1, (h₂ s).1, mul_one]
    refine ⟨(det_realizationPencil_submatrix_equiv e B s).trans hdet, ?_⟩
    have hsum_b : (∑ j, s j • (bRaw j ∘ e.symm)) = (∑ j, s j • bRaw j) ∘ e.symm := by
      ext r
      simp
    rw [hsum_b, ← realizationEval_def, realizationEval_submatrix_equiv]
    have hU₁ : IsUnit (realizationPencil R₁ s) :=
      (isUnit_realizationPencil_iff_det_ne_zero R₁ s).mpr (by rw [(h₁ s).1]; exact one_ne_zero)
    have hU₂ : IsUnit (realizationPencil A₂ s) :=
      (isUnit_realizationPencil_iff_det_ne_zero A₂ s).mpr (by rw [(h₂ s).1]; exact one_ne_zero)
    have hU : IsUnit (1 - ∑ j, s j • B j) := by
      rw [Matrix.isUnit_iff_isUnit_det, hdet]
      exact isUnit_one
    have hbRaw_sum : (∑ j, s j • bRaw j) = Sum.elim (∑ j, s j • b₁ j) (s j₀ • d₂) := by
      ext (i | i)
      · simp [bRaw]
      · simp [bRaw, apply_ite (fun v : Fin ρ₂ → ℝ ↦ v i)]
    let w : Fin ρ₁ ⊕ Fin ρ₂ → ℝ :=
      Sum.elim ((realizationPencil R₁ s)⁻¹ *ᵥ ∑ j, s j • b₁ j)
        (s j₀ • ((realizationPencil A₂ s)⁻¹ *ᵥ d₂))
    have hmw : (1 - ∑ j, s j • B j) *ᵥ w = ∑ j, s j • bRaw j := by
      rw [hpen, hbRaw_sum, Matrix.fromBlocks_mulVec]
      simp [w, Matrix.mulVec_smul, mulVec_inv_mulVec hU₁, mulVec_inv_mulVec hU₂]
    rw [inv_mulVec_eq_of_mulVec_eq hU hmw, sumElim_dotProduct_sumElim, dotProduct_smul,
      smul_eq_mul, (h₁ s).2, ← realizationEval_def, (h₂ s).2, Finset.sum_insert hj₀, add_comm]

private lemma exists_inv_polynomial_realization {n : ℕ} (Q : MvPolynomial (Fin n) ℝ)
    (hQ : MvPolynomial.eval 0 Q ≠ 0) :
    ∃ (N : ℕ) (_ : 1 ≤ N) (η : Fin N → ℝ) (A : Fin n → Matrix (Fin N) (Fin N) ℝ)
      (b : Fin N → ℝ),
      b ≠ 0 ∧
      ∀ s : Fin n → ℝ,
        (realizationPencil A s).det = MvPolynomial.eval s Q / MvPolynomial.eval 0 Q ∧
        (MvPolynomial.eval s Q ≠ 0 → realizationEval η A b s = (MvPolynomial.eval s Q)⁻¹) := by
  let q₀ : ℝ := MvPolynomial.eval 0 Q
  let g : MvPolynomial (Fin n) ℝ := 1 - MvPolynomial.C q₀⁻¹ * Q
  have hg0 : MvPolynomial.eval 0 g = 0 := by
    change MvPolynomial.eval 0 (1 - MvPolynomial.C q₀⁻¹ * Q) = 0
    rw [map_sub, map_one, map_mul, MvPolynomial.eval_C, inv_mul_cancel₀ hQ, sub_self]
  obtain ⟨gVec, hg_eq⟩ := exists_sum_X_mul_of_eval_zero_eq_zero g hg0
  obtain ⟨ρ, _, c, R, bVec, hR⟩ := exists_fm_zero_realization_finset Finset.univ gVec
  let e := finSumFinEquiv (m := 1) (n := ρ)
  let B : Fin n → Matrix (Fin 1 ⊕ Fin ρ) (Fin 1 ⊕ Fin ρ) ℝ := fun j ↦
    Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 ↦ c ⬝ᵥ bVec j)
      (Matrix.of fun _ r ↦ (c ᵥ* R j) r)
      (Matrix.of fun r _ ↦ bVec j r)
      (R j)
  let η₀ : Fin 1 ⊕ Fin ρ → ℝ := Sum.elim (fun _ ↦ q₀⁻¹) 0
  let b₀ : Fin 1 ⊕ Fin ρ → ℝ := Sum.elim 1 0
  refine ⟨1 + ρ, by omega, η₀ ∘ e.symm, fun j ↦ (B j).submatrix e.symm e.symm, b₀ ∘ e.symm,
    ?_, fun s ↦ ?_⟩
  · intro hb
    have h0 := congrFun hb (e (Sum.inl 0))
    simp [b₀] at h0
  · let b_s : Fin ρ → ℝ := ∑ j, s j • bVec j
    let C_R : Matrix (Fin ρ) (Fin ρ) ℝ := ∑ j, s j • R j
    let M_R : Matrix (Fin ρ) (Fin ρ) ℝ := realizationPencil R s
    have hUR : IsUnit M_R :=
      (isUnit_realizationPencil_iff_det_ne_zero R s).mpr (by rw [(hR s).1]; exact one_ne_zero)
    have hUR_det : IsUnit M_R.det := (Matrix.isUnit_iff_isUnit_det M_R).mp hUR
    have hCR_eq : C_R = 1 - M_R := by
      simp [C_R, M_R, realizationPencil]
    have hval_g : c ⬝ᵥ (M_R⁻¹ *ᵥ b_s) = MvPolynomial.eval s g := by
      rw [(hR s).2, hg_eq, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp
    have h1_sub_g : 1 - MvPolynomial.eval s g = MvPolynomial.eval s Q / q₀ := by
      simp [g, q₀, div_eq_inv_mul]
    have hdot_CR : (c ᵥ* C_R) ⬝ᵥ (M_R⁻¹ *ᵥ b_s) = c ⬝ᵥ (M_R⁻¹ *ᵥ b_s) - c ⬝ᵥ b_s := by
      rw [← Matrix.dotProduct_mulVec, hCR_eq, Matrix.sub_mulVec, Matrix.one_mulVec,
        mulVec_inv_mulVec hUR, dotProduct_sub]
    have hvec_CR : c ᵥ* C_R = ∑ j, s j • (c ᵥ* R j) := by
      simp [C_R, Matrix.vecMul_sum, Matrix.vecMul_smul]
    let M₁₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1 - c ⬝ᵥ b_s
    let M₁₂ : Matrix (Fin 1) (Fin ρ) ℝ := Matrix.of fun _ r ↦ -(c ᵥ* C_R) r
    let M₂₁ : Matrix (Fin ρ) (Fin 1) ℝ := Matrix.of fun r _ ↦ -b_s r
    have hpen : 1 - ∑ j, s j • B j = Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M_R := by
      ext (i | i) (k | k)
      · fin_cases i
        fin_cases k
        simp [B, M₁₁, b_s, Matrix.sum_apply, dotProduct_sum, dotProduct_smul]
      · fin_cases i
        simp [B, M₁₂, hvec_CR, Matrix.sum_apply]
      · fin_cases k
        simp [B, M₂₁, b_s, Matrix.sum_apply]
      · simp [B, M_R, realizationPencil, Matrix.sum_apply, Matrix.one_apply]
    have hschur_entry :
        (M₁₁ - M₁₂ * (M_R⁻¹ * M₂₁)) 0 0 = MvPolynomial.eval s Q / q₀ := by
      have hM21_inv : ∀ r : Fin ρ, (M_R⁻¹ * M₂₁) r 0 = -(M_R⁻¹ *ᵥ b_s) r := by
        intro r
        simp [M₂₁, Matrix.mul_apply, Matrix.mulVec, dotProduct]
      have hprod : (M₁₂ * (M_R⁻¹ * M₂₁)) 0 0 = (c ᵥ* C_R) ⬝ᵥ (M_R⁻¹ *ᵥ b_s) := by
        simp [M₁₂, Matrix.mul_apply, hM21_inv, dotProduct]
      simp only [Matrix.sub_apply, M₁₁, Matrix.of_apply, hprod, hdot_CR]
      linarith [hval_g, h1_sub_g]
    have hdet : (1 - ∑ j, s j • B j).det = MvPolynomial.eval s Q / q₀ := by
      have hfac :
          Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M_R * Matrix.fromBlocks 1 0 (-(M_R⁻¹ * M₂₁)) 1 =
            Matrix.fromBlocks (M₁₁ - M₁₂ * (M_R⁻¹ * M₂₁)) M₁₂ 0 M_R := by
        rw [Matrix.fromBlocks_multiply]
        simp [← Matrix.mul_assoc, Matrix.mul_nonsing_inv M_R hUR_det, sub_eq_add_neg]
      have hdet_fac := congrArg Matrix.det hfac
      simp only [Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₂₁,
        Matrix.det_one, mul_one, Matrix.det_fin_one] at hdet_fac
      have hMR_det : M_R.det = 1 := (hR s).1
      rw [hpen, hdet_fac, hMR_det, mul_one, hschur_entry]
    refine ⟨(det_realizationPencil_submatrix_equiv e B s).trans hdet, fun hQs ↦ ?_⟩
    rw [realizationEval_submatrix_equiv]
    let δ : ℝ := MvPolynomial.eval s Q / q₀
    have hδ : δ ≠ 0 := div_ne_zero hQs hQ
    have hU : IsUnit (1 - ∑ j, s j • B j) := by
      rw [Matrix.isUnit_iff_isUnit_det, hdet]
      exact isUnit_iff_ne_zero.mpr hδ
    let w₁ : Fin 1 → ℝ := fun _ ↦ δ⁻¹
    let w₂ : Fin ρ → ℝ := δ⁻¹ • (M_R⁻¹ *ᵥ b_s)
    have hmw : (1 - ∑ j, s j • B j) *ᵥ Sum.elim w₁ w₂ = b₀ := by
      rw [hpen, Matrix.fromBlocks_mulVec]
      have hbot : M₂₁ *ᵥ w₁ + M_R *ᵥ w₂ = 0 := by
        have hM21_w1 : M₂₁ *ᵥ w₁ = -(δ⁻¹ • b_s) := by
          ext r
          simp [M₂₁, w₁, Matrix.mulVec, dotProduct, mul_comm]
        rw [hM21_w1, Matrix.mulVec_smul, mulVec_inv_mulVec hUR, neg_add_cancel]
      have htop : M₁₁ *ᵥ w₁ + M₁₂ *ᵥ w₂ = 1 := by
        ext i
        fin_cases i
        have h1 : (M₁₁ *ᵥ w₁) 0 = (1 - c ⬝ᵥ b_s) * δ⁻¹ := by
          simp [M₁₁, w₁, Matrix.mulVec, dotProduct]
        have h2 : (M₁₂ *ᵥ w₂) 0 = -(δ⁻¹ * ((c ᵥ* C_R) ⬝ᵥ (M_R⁻¹ *ᵥ b_s))) := by
          let z : Fin ρ → ℝ := M_R⁻¹ *ᵥ b_s
          have hw₂ : w₂ = δ⁻¹ • z := rfl
          have hz0 : (M₁₂ *ᵥ z) 0 = -((c ᵥ* C_R) ⬝ᵥ z) := by
            simp [M₁₂, Matrix.mulVec, dotProduct]
          calc
            (M₁₂ *ᵥ w₂) 0 = (δ⁻¹ • (M₁₂ *ᵥ z)) 0 := by rw [hw₂, Matrix.mulVec_smul]
            _ = δ⁻¹ * (M₁₂ *ᵥ z) 0 := rfl
            _ = -(δ⁻¹ * ((c ᵥ* C_R) ⬝ᵥ z)) := by rw [hz0]; ring
        have hδ_eq : 1 - c ⬝ᵥ (M_R⁻¹ *ᵥ b_s) = δ := by
          rw [hval_g]
          exact h1_sub_g
        change (M₁₁ *ᵥ w₁) 0 + (M₁₂ *ᵥ w₂) 0 = 1
        rw [h1, h2, hdot_CR]
        have hcomb :
            (1 - c ⬝ᵥ b_s) * δ⁻¹ + -(δ⁻¹ * (c ⬝ᵥ (M_R⁻¹ *ᵥ b_s) - c ⬝ᵥ b_s)) =
              (1 - c ⬝ᵥ (M_R⁻¹ *ᵥ b_s)) * δ⁻¹ := by
          ring
        rw [hcomb, hδ_eq, mul_inv_cancel₀ hδ]
      simp [b₀, htop, hbot]
    rw [inv_mulVec_eq_of_mulVec_eq hU hmw]
    have hdot_eval : η₀ ⬝ᵥ Sum.elim w₁ w₂ = q₀⁻¹ * δ⁻¹ := by
      rw [sumElim_dotProduct_sumElim]
      simp [dotProduct, w₁]
    rw [hdot_eval]
    have hq₀ : q₀ ≠ 0 := hQ
    dsimp [δ]
    field_simp [hq₀, hQs]

/-- **State-augmentation from Fornasini–Marchesini form to constant-input form.**
Adding a single initial state (`N = ρ + 1`) converts any `ρ`-state Fornasini–Marchesini tuple
`(d, c, R, bVec)` into a `(ρ + 1)`-state constant-input tuple `(η, A, b)` with nonzero input
vector `b ≠ 0`, identical pencil determinant, equivalent pencil invertibility, and identical
transfer evaluation everywhere on the invertibility locus. -/
theorem fornasini_marchesini_to_constant_input {n ρ : ℕ} (d : ℝ) (c : Fin ρ → ℝ)
    (R : Fin n → Matrix (Fin ρ) (Fin ρ) ℝ) (bVec : Fin n → Fin ρ → ℝ) :
    ∃ (η : Fin (ρ + 1) → ℝ) (A : Fin n → Matrix (Fin (ρ + 1)) (Fin (ρ + 1)) ℝ)
      (b : Fin (ρ + 1) → ℝ),
      b ≠ 0 ∧
      ∀ s : Fin n → ℝ,
        (realizationPencil A s).det = (realizationPencil R s).det ∧
        (IsUnit (realizationPencil A s) ↔ IsUnit (realizationPencil R s)) ∧
        (IsUnit (realizationPencil R s) →
          realizationEval η A b s =
            d + c ⬝ᵥ ((realizationPencil R s)⁻¹ *ᵥ ∑ j, s j • bVec j)) := by
  let e : Fin 1 ⊕ Fin ρ ≃ Fin (ρ + 1) :=
    (finSumFinEquiv (m := 1) (n := ρ)).trans (finCongr (Nat.add_comm 1 ρ))
  let B : Fin n → Matrix (Fin 1 ⊕ Fin ρ) (Fin 1 ⊕ Fin ρ) ℝ :=
    fun j ↦ Matrix.fromBlocks 0 0 (Matrix.of fun r _ ↦ bVec j r) (R j)
  let η₀ : Fin 1 ⊕ Fin ρ → ℝ := Sum.elim (fun _ ↦ d) c
  let b₀ : Fin 1 ⊕ Fin ρ → ℝ := Sum.elim 1 0
  refine ⟨η₀ ∘ e.symm, fun j ↦ (B j).submatrix e.symm e.symm, b₀ ∘ e.symm, ?_, fun s ↦ ?_⟩
  · intro hb
    have h0 := congrFun hb (e (Sum.inl 0))
    simp [b₀] at h0
  · let b_s : Fin ρ → ℝ := ∑ j, s j • bVec j
    have hpen : 1 - ∑ j, s j • B j =
        Matrix.fromBlocks 1 0 (Matrix.of fun r _ ↦ -b_s r) (realizationPencil R s) := by
      ext (i | i) (k | k)
      · fin_cases i
        fin_cases k
        simp [B, Matrix.sum_apply]
      · simp [B, Matrix.sum_apply]
      · fin_cases k
        simp [B, b_s, Matrix.sum_apply]
      · simp [B, realizationPencil, Matrix.sum_apply, Matrix.one_apply]
    have hdet : (1 - ∑ j, s j • B j).det = (realizationPencil R s).det := by
      rw [hpen, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]
    have hisUnit : IsUnit (1 - ∑ j, s j • B j) ↔ IsUnit (realizationPencil R s) := by
      rw [hpen, Matrix.isUnit_fromBlocks_zero₁₂]
      simp
    refine ⟨(det_realizationPencil_submatrix_equiv e B s).trans hdet,
      (isUnit_realizationPencil_submatrix_equiv e B s).trans hisUnit, fun hUR ↦ ?_⟩
    rw [realizationEval_submatrix_equiv]
    have hU : IsUnit (1 - ∑ j, s j • B j) := hisUnit.mpr hUR
    let w : Fin 1 ⊕ Fin ρ → ℝ := Sum.elim 1 ((realizationPencil R s)⁻¹ *ᵥ b_s)
    have hmw : (1 - ∑ j, s j • B j) *ᵥ w = b₀ := by
      rw [hpen, Matrix.fromBlocks_mulVec]
      ext (i | r)
      · simp [w, b₀]
      · simp only [w, b₀, Sum.elim_inr, Function.comp_def, Pi.add_apply, Pi.zero_apply,
          mulVec_inv_mulVec hUR]
        simp [Matrix.mulVec, dotProduct]
    rw [inv_mulVec_eq_of_mulVec_eq hU hmw]
    simp [η₀, w, b_s, dotProduct]

/-- **Constructive Fornasini–Marchesini rational realization.**
For any real multivariate polynomials `P Q : MvPolynomial (Fin n) ℝ` with
`MvPolynomial.eval 0 Q ≠ 0`, there exist `ρ ≥ 1`, `d : ℝ`, `c : Fin ρ → ℝ`,
`R : Fin n → Matrix (Fin ρ) (Fin ρ) ℝ`, and `bVec : Fin n → Fin ρ → ℝ` such that the matrix pencil
`realizationPencil R s` has normalized determinant `MvPolynomial.eval s Q / MvPolynomial.eval 0 Q`
for all `s : Fin n → ℝ` and the Fornasini–Marchesini formula evaluates to
`MvPolynomial.eval s P / MvPolynomial.eval s Q` wherever `MvPolynomial.eval s Q ≠ 0`. -/
theorem exists_fornasini_marchesini_realization {n : ℕ} (P Q : MvPolynomial (Fin n) ℝ)
    (hQ : MvPolynomial.eval 0 Q ≠ 0) :
    ∃ (ρ : ℕ) (_ : 1 ≤ ρ) (d : ℝ) (c : Fin ρ → ℝ) (R : Fin n → Matrix (Fin ρ) (Fin ρ) ℝ)
      (bVec : Fin n → Fin ρ → ℝ),
      ∀ s : Fin n → ℝ,
        (realizationPencil R s).det = MvPolynomial.eval s Q / MvPolynomial.eval 0 Q ∧
        (IsUnit (realizationPencil R s) ↔ MvPolynomial.eval s Q ≠ 0) ∧
        (MvPolynomial.eval s Q ≠ 0 →
          d + c ⬝ᵥ ((realizationPencil R s)⁻¹ *ᵥ ∑ j, s j • bVec j) =
            MvPolynomial.eval s P / MvPolynomial.eval s Q) := by
  obtain ⟨N₁, hN₁, η₁, A₁, b₁, hP⟩ := exists_polynomial_realization P
  obtain ⟨N₂, _, η₂, A₂, b₂, _, hQinv⟩ := exists_inv_polynomial_realization Q hQ
  obtain ⟨c, R, b₀, _, hcas⟩ := exists_cascade_realization η₁ A₁ b₁ η₂ A₂ b₂
  refine ⟨N₁ + N₂, Nat.le_add_right_of_le hN₁, c ⬝ᵥ b₀, c, R, fun j ↦ R j *ᵥ b₀, fun s ↦ ?_⟩
  have hdet : (realizationPencil R s).det = MvPolynomial.eval s Q / MvPolynomial.eval 0 Q := by
    rw [(hcas s).1, (hP s).1, (hQinv s).1, one_mul]
  have hisUnit : IsUnit (realizationPencil R s) ↔ MvPolynomial.eval s Q ≠ 0 := by
    rw [isUnit_realizationPencil_iff_det_ne_zero, hdet, div_ne_zero_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hQ⟩⟩
  refine ⟨hdet, hisUnit, fun hQs ↦ ?_⟩
  have hU₁ : IsUnit (realizationPencil A₁ s) :=
    (isUnit_realizationPencil_iff_det_ne_zero A₁ s).mpr (by rw [(hP s).1]; exact one_ne_zero)
  have hU₂ : IsUnit (realizationPencil A₂ s) :=
    (isUnit_realizationPencil_iff_det_ne_zero A₂ s).mpr (by
      rw [(hQinv s).1]
      exact div_ne_zero hQs hQ)
  have hUR : IsUnit (realizationPencil R s) := hisUnit.mpr hQs
  have hsum_Rb : (∑ j, s j • (R j *ᵥ b₀)) = (1 - realizationPencil R s) *ᵥ b₀ := by
    have hlin : (1 - realizationPencil R s) = ∑ j, s j • R j := by
      simp [realizationPencil]
    rw [hlin, Matrix.sum_mulVec]
    simp [Matrix.smul_mulVec]
  have hinv_sub :
      (realizationPencil R s)⁻¹ *ᵥ ((1 - realizationPencil R s) *ᵥ b₀) =
        (realizationPencil R s)⁻¹ *ᵥ b₀ - b₀ := by
    have hmw :
        realizationPencil R s *ᵥ ((realizationPencil R s)⁻¹ *ᵥ b₀ - b₀) =
          (1 - realizationPencil R s) *ᵥ b₀ := by
      rw [Matrix.mulVec_sub, mulVec_inv_mulVec hUR, Matrix.sub_mulVec, Matrix.one_mulVec]
    exact inv_mulVec_eq_of_mulVec_eq hUR hmw
  rw [hsum_Rb, hinv_sub, dotProduct_sub, add_sub_cancel, ← realizationEval_def,
    (hcas s).2 hU₁ hU₂, (hP s).2, (hQinv s).2 hQs, div_eq_mul_inv]

/-- **Constructive real multivariate rational state-space realization.**
For any real multivariate polynomials `P Q : MvPolynomial (Fin n) ℝ` with
`MvPolynomial.eval 0 Q ≠ 0`, there exist a state dimension `N ≥ 1`, an initial row vector
`η : Fin N → ℝ`, matrices `A : Fin n → Matrix (Fin N) (Fin N) ℝ`, and a closing vector
`b : Fin N → ℝ` such that for all `s : Fin n → ℝ`:
1. `(realizationPencil A s).det = MvPolynomial.eval s Q / MvPolynomial.eval 0 Q`,
2. `IsUnit (realizationPencil A s) ↔ MvPolynomial.eval s Q ≠ 0`, and
3. `MvPolynomial.eval s Q ≠ 0 →`
   `realizationEval η A b s = MvPolynomial.eval s P / MvPolynomial.eval s Q`. -/
theorem exists_realization_of_eval_zero_ne_zero {n : ℕ} (P Q : MvPolynomial (Fin n) ℝ)
    (hQ : MvPolynomial.eval 0 Q ≠ 0) :
    ∃ (N : ℕ) (_ : 1 ≤ N) (η : Fin N → ℝ) (A : Fin n → Matrix (Fin N) (Fin N) ℝ)
      (b : Fin N → ℝ),
      ∀ s : Fin n → ℝ,
        (realizationPencil A s).det = MvPolynomial.eval s Q / MvPolynomial.eval 0 Q ∧
        (IsUnit (realizationPencil A s) ↔ MvPolynomial.eval s Q ≠ 0) ∧
        (MvPolynomial.eval s Q ≠ 0 →
          realizationEval η A b s = MvPolynomial.eval s P / MvPolynomial.eval s Q) := by
  obtain ⟨ρ, _, d, c, R, bVec, hFM⟩ := exists_fornasini_marchesini_realization P Q hQ
  obtain ⟨η, A, b, _, haug⟩ := fornasini_marchesini_to_constant_input d c R bVec
  refine ⟨ρ + 1, by omega, η, A, b, fun s ↦ ?_⟩
  refine ⟨(haug s).1.trans (hFM s).1, (haug s).2.1.trans (hFM s).2.1, fun hQs ↦ ?_⟩
  rw [(haug s).2.2 ((hFM s).2.1.mpr hQs), (hFM s).2.2 hQs]

/-! ### 3. Complex-to-Real Block Realification -/

private def realifyBlock {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  Matrix.fromBlocks (M.map Complex.re) (-M.map Complex.im) (M.map Complex.im) (M.map Complex.re)

private def realifyVec {N : ℕ} (v : Fin N → ℂ) : Fin N ⊕ Fin N → ℝ :=
  Sum.elim (fun i ↦ (v i).re) (fun i ↦ (v i).im)

private lemma realifyBlock_one {N : ℕ} :
    realifyBlock (1 : Matrix (Fin N) (Fin N) ℂ) = 1 := by
  ext (i | i) (k | k) <;> by_cases hik : i = k <;> simp [realifyBlock, hik, Matrix.one_apply]

private lemma realifyBlock_mul {N : ℕ} (M₁ M₂ : Matrix (Fin N) (Fin N) ℂ) :
    realifyBlock (M₁ * M₂) = realifyBlock M₁ * realifyBlock M₂ := by
  ext (i | i) (k | k) <;>
    simp only [realifyBlock, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.mul_apply, Matrix.map_apply,
      Matrix.neg_apply, Fintype.sum_sum_type, Complex.re_sum, Complex.im_sum, Complex.mul_re,
      Complex.mul_im, neg_mul, mul_neg, sub_eq_add_neg, Finset.sum_add_distrib,
      Finset.sum_neg_distrib] <;>
    abel

private lemma realifyBlock_mulVec {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (v : Fin N → ℂ) :
    realifyBlock M *ᵥ realifyVec v = realifyVec (M *ᵥ v) := by
  have hinl : realifyVec v ∘ Sum.inl = fun i ↦ (v i).re := rfl
  have hinr : realifyVec v ∘ Sum.inr = fun i ↦ (v i).im := rfl
  rw [realifyBlock, Matrix.fromBlocks_mulVec, hinl, hinr]
  ext (i | i)
  · simp only [realifyVec, Sum.elim_inl, Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
      Matrix.neg_apply, Complex.re_sum, Complex.mul_re, neg_mul, sub_eq_add_neg,
      Finset.sum_add_distrib, Finset.sum_neg_distrib]
  · simp only [realifyVec, Sum.elim_inr, Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
      Complex.im_sum, Complex.mul_im, Finset.sum_add_distrib]
    abel

/-- **Complex-to-real state-space realification.**
Given any `N`-dimensional complex affine pencil realization `(η, A, b)`, doubling the state space
to `Fin (2 * N)` via `2 × 2` real-imaginary block matrices yields a real realization
`(η_ℝ, A_ℝ, b_ℝ)` such that at every real point `s : Fin n → ℝ` where the complex pencil
`1 - ∑ j, (s j : ℂ) • A j` is invertible, the real pencil `realizationPencil A_ℝ s` is invertible
and evaluates to the real part `(η ⬝ᵥ ((1 - ∑ j, (s j : ℂ) • A j)⁻¹ *ᵥ b)).re`. -/
theorem exists_real_realization_of_complex {n N : ℕ}
    (η : Fin N → ℂ) (A : Fin n → Matrix (Fin N) (Fin N) ℂ) (b : Fin N → ℂ) :
    ∃ (η_ℝ : Fin (2 * N) → ℝ) (A_ℝ : Fin n → Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ)
      (b_ℝ : Fin (2 * N) → ℝ),
      ∀ s : Fin n → ℝ,
        IsUnit (1 - ∑ j, (s j : ℂ) • A j) →
          IsUnit (realizationPencil A_ℝ s) ∧
            realizationEval η_ℝ A_ℝ b_ℝ s =
              (η ⬝ᵥ ((1 - ∑ j, (s j : ℂ) • A j)⁻¹ *ᵥ b)).re := by
  let e : Fin N ⊕ Fin N ≃ Fin (2 * N) :=
    (finSumFinEquiv (m := N) (n := N)).trans (finCongr (two_mul N).symm)
  let B : Fin n → Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ := fun j ↦ realifyBlock (A j)
  let η₀ : Fin N ⊕ Fin N → ℝ := Sum.elim (fun i ↦ (η i).re) (fun i ↦ -(η i).im)
  let b₀ : Fin N ⊕ Fin N → ℝ := realifyVec b
  refine ⟨η₀ ∘ e.symm, fun j ↦ (B j).submatrix e.symm e.symm, b₀ ∘ e.symm, fun s hUℂ ↦ ?_⟩
  let Mℂ : Matrix (Fin N) (Fin N) ℂ := 1 - ∑ j, (s j : ℂ) • A j
  have hpen : 1 - ∑ j, s j • B j = realifyBlock Mℂ := by
    ext (i | i) (k | k) <;>
      by_cases hik : i = k <;>
      simp [B, Mℂ, realifyBlock, hik, Matrix.sum_apply, Complex.re_sum, Complex.im_sum]
  have hdetℂ : IsUnit Mℂ.det := (Matrix.isUnit_iff_isUnit_det Mℂ).mp hUℂ
  have hmul_inv : realifyBlock Mℂ * realifyBlock Mℂ⁻¹ = 1 := by
    rw [← realifyBlock_mul, Matrix.mul_nonsing_inv Mℂ hdetℂ, realifyBlock_one]
  have hinv_mul : realifyBlock Mℂ⁻¹ * realifyBlock Mℂ = 1 := by
    rw [← realifyBlock_mul, Matrix.nonsing_inv_mul Mℂ hdetℂ, realifyBlock_one]
  have hUℝ_raw : IsUnit (1 - ∑ j, s j • B j) := by
    rw [hpen]
    exact ⟨⟨realifyBlock Mℂ, realifyBlock Mℂ⁻¹, hmul_inv, hinv_mul⟩, rfl⟩
  refine ⟨(isUnit_realizationPencil_submatrix_equiv e B s).mpr hUℝ_raw, ?_⟩
  rw [realizationEval_submatrix_equiv]
  let wℂ : Fin N → ℂ := Mℂ⁻¹ *ᵥ b
  have hmw : (1 - ∑ j, s j • B j) *ᵥ realifyVec wℂ = b₀ := by
    rw [hpen, realifyBlock_mulVec]
    simp [wℂ, b₀, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Mℂ hdetℂ]
  rw [inv_mulVec_eq_of_mulVec_eq hUℝ_raw hmw]
  change Sum.elim (fun i ↦ (η i).re) (fun i ↦ -(η i).im) ⬝ᵥ
    Sum.elim (fun i ↦ (wℂ i).re) (fun i ↦ (wℂ i).im) = (η ⬝ᵥ wℂ).re
  rw [sumElim_dotProduct_sumElim]
  simp only [dotProduct, Complex.re_sum, Complex.mul_re, neg_mul, sub_eq_add_neg,
    Finset.sum_add_distrib, Finset.sum_neg_distrib]

/-! ### 4. Closing-Column Normalization to `1` -/

/-- Any realization with a nonzero evaluation at some invertible pencil point necessarily has a
nonzero closing vector `b ≠ 0`. -/
theorem ne_zero_of_exists_realizationEval_ne_zero {n N : ℕ}
    {η : Fin N → ℝ} {A : Fin n → Matrix (Fin N) (Fin N) ℝ} {b : Fin N → ℝ}
    (h : ∃ s : Fin n → ℝ, IsUnit (realizationPencil A s) ∧ realizationEval η A b s ≠ 0) :
    b ≠ 0 := by
  obtain ⟨_, _, hval⟩ := h
  rintro rfl
  simp [realizationEval] at hval

private lemma exists_invertible_matrix_mulVec_eq_one {N : ℕ} {b : Fin N → ℝ} (hb : b ≠ 0) :
    ∃ H Hinv : Matrix (Fin N) (Fin N) ℝ, H * Hinv = 1 ∧ Hinv * H = 1 ∧ H *ᵥ b = 1 := by
  classical
  have hex : ∃ p : Fin N, b p ≠ 0 := by
    by_contra! hall
    exact hb (funext hall)
  obtain ⟨p, hp⟩ := hex
  let c : Fin N → ℝ := fun i ↦ if i = p then (b p)⁻¹ else (1 - b i) * (b p)⁻¹
  let d : Fin N → ℝ := fun i ↦ if i = p then b p else b i - 1
  let H : Matrix (Fin N) (Fin N) ℝ := (1 : Matrix (Fin N) (Fin N) ℝ).updateCol p c
  let Hinv : Matrix (Fin N) (Fin N) ℝ := (1 : Matrix (Fin N) (Fin N) ℝ).updateCol p d
  have hmul_update (u v : Fin N → ℝ) (i : Fin N) :
      ((1 : Matrix (Fin N) (Fin N) ℝ).updateCol p u *ᵥ v) i =
        (if i = p then 0 else v i) + u i * v p := by
    rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ p),
      Matrix.updateCol_self, add_comm]
    congr 1
    by_cases hip : i = p
    · subst hip
      simp only [↓reduceIte]
      exact Finset.sum_eq_zero fun r hr ↦ by
        have hrp : r ≠ i := Finset.ne_of_mem_erase hr
        simp [Matrix.updateCol_ne hrp, Matrix.one_apply_ne hrp.symm]
    · simp only [hip, ↓reduceIte]
      rw [Finset.sum_eq_single i]
      · simp [Matrix.updateCol_ne hip]
      · intro r hr hri
        have hrp : r ≠ p := Finset.ne_of_mem_erase hr
        simp [Matrix.updateCol_ne hrp, Matrix.one_apply_ne hri.symm]
      · intro hi_mem
        exact absurd (Finset.mem_erase.mpr ⟨hip, Finset.mem_univ i⟩) hi_mem
  have hHd : H *ᵥ d = Pi.single p 1 := by
    ext i
    rw [hmul_update c d i]
    by_cases hip : i = p
    · subst hip
      simp [c, d, inv_mul_cancel₀ hp]
    · simp only [c, d, hip, ↓reduceIte, Pi.single_eq_of_ne hip]
      have hcalc : (b i - 1) + (1 - b i) * (b p)⁻¹ * b p =
          (b i - 1) + (1 - b i) * ((b p)⁻¹ * b p) := by ring
      rw [hcalc, inv_mul_cancel₀ hp]
      ring
  have hHinvc : Hinv *ᵥ c = Pi.single p 1 := by
    ext i
    rw [hmul_update d c i]
    by_cases hip : i = p
    · subst hip
      simp [c, d, mul_inv_cancel₀ hp]
    · simp only [c, d, hip, ↓reduceIte, Pi.single_eq_of_ne hip]
      ring
  have hHb : H *ᵥ b = 1 := by
    ext i
    rw [hmul_update c b i, Pi.one_apply]
    by_cases hip : i = p
    · subst hip
      simp [c, inv_mul_cancel₀ hp]
    · simp only [c, hip, ↓reduceIte]
      have hcalc : b i + (1 - b i) * (b p)⁻¹ * b p =
          b i + (1 - b i) * ((b p)⁻¹ * b p) := by ring
      rw [hcalc, inv_mul_cancel₀ hp]
      ring
  refine ⟨H, Hinv, ?_, ?_, hHb⟩
  · rw [show Hinv = (1 : Matrix (Fin N) (Fin N) ℝ).updateCol p d from rfl, Matrix.mul_updateCol,
      Matrix.mul_one, hHd]
    ext i k
    by_cases hkp : k = p
    · subst hkp
      by_cases hik : i = k <;> simp [H, hik, Matrix.one_apply]
    · simp [H, Matrix.updateCol_ne hkp]
  · rw [show H = (1 : Matrix (Fin N) (Fin N) ℝ).updateCol p c from rfl, Matrix.mul_updateCol,
      Matrix.mul_one, hHinvc]
    ext i k
    by_cases hkp : k = p
    · subst hkp
      by_cases hik : i = k <;> simp [Hinv, hik, Matrix.one_apply]
    · simp [Hinv, Matrix.updateCol_ne hkp]

/-- **Closing-column normalization to `1`.**
Given any state-space realization `(η, A, b)` on `Fin N` with nonzero closing column `b ≠ 0`,
similarity by an invertible `N × N` matrix sending `b` to `1` produces `η'` and `A'` of the same
state dimension `N` with identical pencil determinant everywhere and
`realizationEval η' A' 1 s = realizationEval η A b s` on the entire pencil-invertibility locus. -/
theorem exists_realization_closing_one {n N : ℕ}
    (η : Fin N → ℝ) (A : Fin n → Matrix (Fin N) (Fin N) ℝ) {b : Fin N → ℝ} (hb : b ≠ 0) :
    ∃ (η' : Fin N → ℝ) (A' : Fin n → Matrix (Fin N) (Fin N) ℝ),
      ∀ s : Fin n → ℝ,
        (realizationPencil A' s).det = (realizationPencil A s).det ∧
        (IsUnit (realizationPencil A' s) ↔ IsUnit (realizationPencil A s)) ∧
        (IsUnit (realizationPencil A s) →
          realizationEval η' A' 1 s = realizationEval η A b s) := by
  obtain ⟨H, Hinv, hHHinv, hHinvH, hHb⟩ := exists_invertible_matrix_mulVec_eq_one hb
  refine ⟨η ᵥ* Hinv, fun j ↦ H * A j * Hinv, fun s ↦ ?_⟩
  have hpen : realizationPencil (fun j ↦ H * A j * Hinv) s = H * realizationPencil A s * Hinv := by
    have hsum : (∑ j, s j • (H * A j * Hinv)) = H * (∑ j, s j • A j) * Hinv := by
      rw [Matrix.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.mul_smul, Matrix.smul_mul]
    rw [realizationPencil_def, realizationPencil_def, hsum, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_one, hHHinv]
  have hdet_prod : H.det * Hinv.det = 1 := by
    rw [← Matrix.det_mul, hHHinv, Matrix.det_one]
  have hdet : (realizationPencil (fun j ↦ H * A j * Hinv) s).det = (realizationPencil A s).det := by
    rw [hpen, Matrix.det_mul, Matrix.det_mul, mul_right_comm, hdet_prod, one_mul]
  have hisUnit :
      IsUnit (realizationPencil (fun j ↦ H * A j * Hinv) s) ↔ IsUnit (realizationPencil A s) := by
    rw [isUnit_realizationPencil_iff_det_ne_zero, isUnit_realizationPencil_iff_det_ne_zero, hdet]
  refine ⟨hdet, hisUnit, fun hUA ↦ ?_⟩
  have hUA' : IsUnit (realizationPencil (fun j ↦ H * A j * Hinv) s) := hisUnit.mpr hUA
  let w : Fin N → ℝ := H *ᵥ ((realizationPencil A s)⁻¹ *ᵥ b)
  have hmw : realizationPencil (fun j ↦ H * A j * Hinv) s *ᵥ w = 1 := by
    calc
      realizationPencil (fun j ↦ H * A j * Hinv) s *ᵥ w
          = (H * realizationPencil A s * Hinv) *ᵥ (H *ᵥ ((realizationPencil A s)⁻¹ *ᵥ b)) := by
              rw [hpen]
      _ = H *ᵥ ((realizationPencil A s * (Hinv * H)) *ᵥ ((realizationPencil A s)⁻¹ *ᵥ b)) := by
              simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = H *ᵥ (realizationPencil A s *ᵥ ((realizationPencil A s)⁻¹ *ᵥ b)) := by
              rw [hHinvH, Matrix.mul_one]
      _ = 1 := by rw [mulVec_inv_mulVec hUA, hHb]
  rw [realizationEval_def, inv_mulVec_eq_of_mulVec_eq hUA' hmw, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, hHinvH, Matrix.one_mulVec, realizationEval_def]

end Papers.arxiv_2605_15395
