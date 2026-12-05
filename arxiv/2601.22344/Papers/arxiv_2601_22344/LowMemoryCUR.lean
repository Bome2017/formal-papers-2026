module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marc Aurèle Gilles and Heather Wilber, "Low-Rank Approximation by Randomly Pivoted LU",
arXiv:2601.22344, https://arxiv.org/abs/2601.22344. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.CrossApproximation
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2601_22344.Defs

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Low-Memory CUR Implementation and Woodbury Preconditioning for RPLU

This module formalizes Section 2.3 (interpolative and projective CUR decompositions and
Frobenius-norm optimality), Section 4.1 (two-stage pivot sampling, selection-matrix residual
column evaluation, bordered block-inversion update, and squared row-norm downdate in Algorithm 2),
Section 4.2 & Appendix B (`Q`-less QR projective CUR core formula and column-norm downdate), and
Section 4.3 (Sherman–Morrison–Woodbury low-memory preconditioner inverse) of Gilles and Wilber,
*Low-Rank Approximation by Randomly Pivoted LU* (`arXiv:2601.22344v1`), proved unconditionally
under standard Lean axioms.

## Main declarations

- **Section 4.1 (Two-stage pivot sampling)**:
  `rowNormSq`, `frobNormSq_eq_sum_rowNormSq`, `frobNormSq_pos_of_ne_zero`, `twoStagePivotProb_eq`,
  `sum_rowNormSq_div_frobNormSq`, `sum_normSq_div_rowNormSq`.
- **Section 4.1 (Bordered inverse update, interpolative CUR & selection matrices)**:
  `borderedMatrix`, `blockInverseUpdate`, `borderedMatrix_mul_blockInverseUpdate`,
  `blockInverseUpdate_mul_borderedMatrix`, `inv_borderedMatrix_eq_blockInverseUpdate`,
  `curResidual`, `curResidual_pinv_eq_sub_pinvCurApprox`, `curResidual_inv_eq_sub_pinvCurApprox`,
  `curResidual_blockInverseUpdate`, `curResidual_inv_update`, `selectionMatrix`,
  `mul_selectionMatrix_eq_submatrix`, `selectionMatrix_transpose_mul_eq_submatrix`,
  `curResidual_mulVec_single_eq_selectionMatrix`,
  `selectionMatrix_printed_transpose_counterexample`.
- **Section 4.1 (Row-norm downdate & Algorithm 2)**:
  `rowNormSq_schurUpdate`, `alg2_cur_rowNormSq_update`, `alg2_unconjugated_counterexample`.
- **Section 4.3 (Sherman–Morrison–Woodbury preconditioner)**:
  `curPreconditioner`, `curPreconditionerInv`, `curPreconditioner_mul_inv`,
  `curPreconditionerInv_mul`, `inv_curPreconditioner_eq`.
- **Sections 2.3, 4.2 & Appendix B (Projective CUR & `Q`-less QR core)**:
  `projCurCore`, `frobNormSq_sub_projCur_add_sq`, `frobNormSq_sub_projCur_le`,
  `projCur_printed_formula_counterexample`, `projCurCore_qr_eq_complex`, `projCurCore_qr_eq_real`,
  `qless_qr_colNormSq_downdate`.

## Source correspondence

- Section 2.3 (`paper.tex`, lines 179–196, `arXiv:2601.22344v1`):
  `curResidual_pinv_eq_sub_pinvCurApprox`, `curResidual_inv_eq_sub_pinvCurApprox`, `projCurCore`,
  `frobNormSq_sub_projCur_add_sq`, `frobNormSq_sub_projCur_le`.
- Section 4.1 (lines 534–645): `\label{eq:block-inverse-update}`,
  `twoStagePivotProb_eq`, `curResidual_mulVec_single_eq_selectionMatrix`,
  `inv_borderedMatrix_eq_blockInverseUpdate`, `curResidual_inv_update`, `rowNormSq_schurUpdate`,
  `alg2_cur_rowNormSq_update`.
- Section 4.2 & Appendix B (`\label{eq:U_cpqr}`,
  lines 672–675, 1330–1377): `projCurCore_qr_eq_complex`, `projCurCore_qr_eq_real`,
  `qless_qr_colNormSq_downdate`.
- Section 4.3 (`\label{sec:preconditioning}`, lines 704–714): `curPreconditioner`,
  `curPreconditionerInv`, `inv_curPreconditioner_eq`.

## Formalization Notes

- Section 2.3 (`paper.tex:180`, `arXiv:2601.22344v1`): projective CUR is printed as
  `U = R† A C†*` instead of `U = C† A R†` (`projCur_printed_formula_counterexample`).
- Section 4.1 (`paper.tex:550`, `arXiv:2601.22344v1`): the selection-matrix expression prints
  `A S_J^T U S_I` with swapped transposes instead of `A S_J U S_I^T`
  (`selectionMatrix_printed_transpose_counterexample`).
- Section 4.1 (`\label{alg:rplu-cur}`, lines 643–644, `arXiv:2601.22344v1`): omitting complex
  conjugation on `l` in `g ← A l` fails over `ℂ` (`alg2_unconjugated_counterexample`);
  `g ← A *ᵥ star l` is exact (`alg2_cur_rowNormSq_update`).
-/

public section

noncomputable section

open Matrix
open scoped ComplexConjugate ComplexOrder

namespace Papers.arxiv_2601_22344

/-! ### Section 4.1: Two-Stage Pivot Sampling -/

section PivotSampling
variable {m n : Type*}

/-- Squared Euclidean norm of row `i` of a complex matrix `A`. -/
def rowNormSq [Fintype n] (A : Matrix m n ℂ) (i : m) : ℝ := ∑ j : n, Complex.normSq (A i j)

/-- Definitional formula for `rowNormSq`. -/
theorem rowNormSq_def [Fintype n] (A : Matrix m n ℂ) (i : m) :
    rowNormSq A i = ∑ j : n, Complex.normSq (A i j) := by rfl

/-- Squared row norm is nonnegative. -/
theorem rowNormSq_nonneg [Fintype n] (A : Matrix m n ℂ) (i : m) : 0 ≤ rowNormSq A i :=
  Finset.sum_nonneg fun j _ ↦ Complex.normSq_nonneg (A i j)

/-- Squared row norm vanishes iff every entry in the row is zero. -/
theorem rowNormSq_eq_zero_iff [Fintype n] (A : Matrix m n ℂ) (i : m) :
    rowNormSq A i = 0 ↔ ∀ j, A i j = 0 := by
  simp only [rowNormSq_def, Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ Complex.normSq_nonneg _,
    Finset.mem_univ, forall_true_left, Complex.normSq_eq_zero]

/-- Squared Frobenius norm equals the sum of squared row norms. -/
theorem frobNormSq_eq_sum_rowNormSq [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    frobNormSq A = ∑ i : m, rowNormSq A i := by
  simp [frobNormSq_def, rowNormSq_def]

/-- Squared Frobenius norm is strictly positive when `A ≠ 0`. -/
theorem frobNormSq_pos_of_ne_zero [Fintype m] [Fintype n] {A : Matrix m n ℂ} (hA : A ≠ 0) :
    0 < frobNormSq A :=
  lt_of_le_of_ne (frobNormSq_nonneg A) (Ne.symm ((frobNormSq_eq_zero_iff A).not.mpr hA))

/-- **Two-stage pivot sampling equivalence** (Section 4.1, lines 534–538). -/
theorem twoStagePivotProb_eq [Fintype m] [Fintype n] (A : Matrix m n ℂ) (i : m) (j : n) :
    (rowNormSq A i / frobNormSq A) * (Complex.normSq (A i j) / rowNormSq A i) =
      Complex.normSq (A i j) / frobNormSq A := by
  by_cases hrow : rowNormSq A i = 0
  · simp [hrow, (rowNormSq_eq_zero_iff A i).mp hrow j]
  · field_simp [hrow]

/-- Stage-1 row probabilities sum to `1` when `A ≠ 0`. -/
theorem sum_rowNormSq_div_frobNormSq [Fintype m] [Fintype n] {A : Matrix m n ℂ} (hA : A ≠ 0) :
    ∑ i : m, rowNormSq A i / frobNormSq A = 1 := by
  rw [← Finset.sum_div, ← frobNormSq_eq_sum_rowNormSq, div_self (frobNormSq_pos_of_ne_zero hA).ne']

/-- Stage-2 column probabilities in row `i` sum to `1` when `rowNormSq A i ≠ 0`. -/
theorem sum_normSq_div_rowNormSq [Fintype n] {A : Matrix m n ℂ} {i : m}
    (hrow : rowNormSq A i ≠ 0) : ∑ j : n, Complex.normSq (A i j) / rowNormSq A i = 1 := by
  rw [← Finset.sum_div, ← rowNormSq_def, div_self hrow]

end PivotSampling

/-! ### Section 4.1: CUR Core Matrix Block-Inversion Update and CUR-to-Schur Equivalence -/

section BlockInverseUpdate
variable {k m n : Type*}

/-- Bordered `(k ⊕ Unit) × (k ⊕ Unit)` matrix extending `W` by `w`, `z`, and `ω`. -/
def borderedMatrix (W : Matrix k k ℂ) (w z : k → ℂ) (ω : ℂ) : Matrix (k ⊕ Unit) (k ⊕ Unit) ℂ :=
  Matrix.fromBlocks W (Matrix.replicateCol Unit w) (Matrix.replicateRow Unit z)
    (Matrix.of fun _ _ ↦ ω)

/-- Definitional formula for `borderedMatrix`. -/
theorem borderedMatrix_def (W : Matrix k k ℂ) (w z : k → ℂ) (ω : ℂ) :
    borderedMatrix W w z ω = Matrix.fromBlocks W (Matrix.replicateCol Unit w)
      (Matrix.replicateRow Unit z) (Matrix.of fun _ _ ↦ ω) := by rfl

@[simp] theorem borderedMatrix_apply_inl_inl (W : Matrix k k ℂ) (w z : k → ℂ) (ω : ℂ) (i j : k) :
    borderedMatrix W w z ω (Sum.inl i) (Sum.inl j) = W i j := by rfl

@[simp] theorem borderedMatrix_apply_inl_inr (W : Matrix k k ℂ) (w z : k → ℂ) (ω : ℂ) (i : k)
    (j : Unit) : borderedMatrix W w z ω (Sum.inl i) (Sum.inr j) = w i := by rfl

@[simp] theorem borderedMatrix_apply_inr_inl (W : Matrix k k ℂ) (w z : k → ℂ) (ω : ℂ) (i : Unit)
    (j : k) : borderedMatrix W w z ω (Sum.inr i) (Sum.inl j) = z j := by rfl

@[simp] theorem borderedMatrix_apply_inr_inr (W : Matrix k k ℂ) (w z : k → ℂ) (ω : ℂ)
    (i j : Unit) : borderedMatrix W w z ω (Sum.inr i) (Sum.inr j) = ω := by rfl

/-- Extending index selections `I` and `J` by `(i₀, j₀)` borders `A[I, J]`. -/
theorem borderedMatrix_submatrix_extend (A : Matrix m n ℂ) (I : k → m) (J : k → n) (i₀ : m)
    (j₀ : n) :
    A.submatrix (Sum.elim I fun _ : Unit ↦ i₀) (Sum.elim J fun _ : Unit ↦ j₀) =
      borderedMatrix (A.submatrix I J) (fun a ↦ A (I a) j₀) (fun b ↦ A i₀ (J b)) (A i₀ j₀) := by
  ext (a | _) (b | _) <;> rfl

/-- Explicit block-inversion update (`\label{eq:block-inverse-update}`, lines 579–586). -/
def blockInverseUpdate [Fintype k] (U : Matrix k k ℂ) (w z : k → ℂ) (σ : ℂ) :
    Matrix (k ⊕ Unit) (k ⊕ Unit) ℂ :=
  Matrix.fromBlocks (U + σ⁻¹ • Matrix.vecMulVec (U *ᵥ w) (z ᵥ* U))
    (Matrix.replicateCol Unit (-(σ⁻¹ • (U *ᵥ w))))
    (Matrix.replicateRow Unit (-(σ⁻¹ • (z ᵥ* U)))) (Matrix.of fun _ _ ↦ σ⁻¹)

/-- Definitional formula for `blockInverseUpdate`. -/
theorem blockInverseUpdate_def [Fintype k] (U : Matrix k k ℂ) (w z : k → ℂ) (σ : ℂ) :
    blockInverseUpdate U w z σ =
      Matrix.fromBlocks (U + σ⁻¹ • Matrix.vecMulVec (U *ᵥ w) (z ᵥ* U))
        (Matrix.replicateCol Unit (-(σ⁻¹ • (U *ᵥ w))))
        (Matrix.replicateRow Unit (-(σ⁻¹ • (z ᵥ* U)))) (Matrix.of fun _ _ ↦ σ⁻¹) := by rfl

@[simp] theorem blockInverseUpdate_apply_inl_inl [Fintype k] (U : Matrix k k ℂ) (w z : k → ℂ)
    (σ : ℂ) (i j : k) : blockInverseUpdate U w z σ (Sum.inl i) (Sum.inl j) =
      U i j + σ⁻¹ * ((U *ᵥ w) i * (z ᵥ* U) j) := by rfl

@[simp] theorem blockInverseUpdate_apply_inl_inr [Fintype k] (U : Matrix k k ℂ) (w z : k → ℂ)
    (σ : ℂ) (i : k) (j : Unit) :
    blockInverseUpdate U w z σ (Sum.inl i) (Sum.inr j) = -(σ⁻¹ * (U *ᵥ w) i) := by rfl

@[simp] theorem blockInverseUpdate_apply_inr_inl [Fintype k] (U : Matrix k k ℂ) (w z : k → ℂ)
    (σ : ℂ) (i : Unit) (j : k) :
    blockInverseUpdate U w z σ (Sum.inr i) (Sum.inl j) = -(σ⁻¹ * (z ᵥ* U) j) := by rfl

@[simp] theorem blockInverseUpdate_apply_inr_inr [Fintype k] (U : Matrix k k ℂ) (w z : k → ℂ)
    (σ : ℂ) (i j : Unit) : blockInverseUpdate U w z σ (Sum.inr i) (Sum.inr j) = σ⁻¹ := by rfl

private lemma replicateCol_mul_of_const (u : k → ℂ) (a : ℂ) :
    Matrix.replicateCol Unit u * (Matrix.of fun _ _ : Unit ↦ a) =
      Matrix.replicateCol Unit (a • u) := by ext i _; simp [Matrix.mul_apply, mul_comm]

private lemma of_const_mul_replicateRow (a : ℂ) (v : k → ℂ) :
    (Matrix.of fun _ _ : Unit ↦ a) * Matrix.replicateRow Unit v =
      Matrix.replicateRow Unit (a • v) := by ext _ j; simp [Matrix.mul_apply]

private lemma of_const_mul_of_const (a b : ℂ) :
    (Matrix.of fun _ _ : Unit ↦ a) * (Matrix.of fun _ _ : Unit ↦ b) =
      (Matrix.of fun _ _ : Unit ↦ a * b) := by ext _ _; simp [Matrix.mul_apply]

/-- Right inverse verification for `\label{eq:block-inverse-update}`. -/
theorem borderedMatrix_mul_blockInverseUpdate [Fintype k] [DecidableEq k] {W U : Matrix k k ℂ}
    (w z : k → ℂ) (ω : ℂ) (hWU : W * U = 1) (hσ : ω - z ⬝ᵥ (U *ᵥ w) ≠ 0) :
    borderedMatrix W w z ω * blockInverseUpdate U w z (ω - z ⬝ᵥ (U *ᵥ w)) = 1 := by
  set σ := ω - z ⬝ᵥ (U *ᵥ w)
  have hWUw : W *ᵥ (U *ᵥ w) = w := by rw [Matrix.mulVec_mulVec, hWU, Matrix.one_mulVec]
  rw [borderedMatrix_def, blockInverseUpdate_def, Matrix.fromBlocks_multiply,
    ← Matrix.fromBlocks_one]; congr 1
  · rw [Matrix.mul_add, hWU, Matrix.mul_smul, Matrix.mul_vecMulVec, hWUw, ← neg_smul,
      Matrix.replicateRow_smul, Matrix.mul_smul, ← Matrix.vecMulVec_eq Unit, neg_smul,
      add_assoc, add_neg_cancel, add_zero]
  · rw [← neg_smul, Matrix.replicateCol_smul, Matrix.mul_smul, ← Matrix.replicateCol_mulVec, hWUw,
      replicateCol_mul_of_const, Matrix.replicateCol_smul, neg_smul, neg_add_cancel]
  · rw [Matrix.mul_add, ← Matrix.replicateRow_vecMul, Matrix.mul_smul,
      ← Matrix.replicateRow_vecMul, Matrix.vecMul_vecMulVec, ← neg_smul,
      of_const_mul_replicateRow, ← Matrix.replicateRow_smul]
    simp_rw [← Matrix.replicateRow_add]; rw [← Matrix.replicateRow_zero]; congr 1; ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [← mul_assoc, ← mul_assoc, show (z ᵥ* U) i + σ⁻¹ * (z ⬝ᵥ (U *ᵥ w)) * (z ᵥ* U) i +
      ω * -σ⁻¹ * (z ᵥ* U) i = (1 - σ⁻¹ * σ) * (z ᵥ* U) i by dsimp only [σ]; ring,
      inv_mul_cancel₀ hσ, sub_self, zero_mul]
  · rw [← neg_smul, Matrix.replicateCol_smul, Matrix.mul_smul, Matrix.replicateRow_mul_replicateCol,
      of_const_mul_of_const]; ext _ _
    simp [show -(σ⁻¹ * (z ⬝ᵥ (U *ᵥ w))) + ω * σ⁻¹ = σ⁻¹ * σ by dsimp only [σ]; ring,
      inv_mul_cancel₀ hσ]

/-- Left inverse verification for `\label{eq:block-inverse-update}`. -/
theorem blockInverseUpdate_mul_borderedMatrix [Fintype k] [DecidableEq k] {W U : Matrix k k ℂ}
    (w z : k → ℂ) (ω : ℂ) (hUW : U * W = 1) (hσ : ω - z ⬝ᵥ (U *ᵥ w) ≠ 0) :
    blockInverseUpdate U w z (ω - z ⬝ᵥ (U *ᵥ w)) * borderedMatrix W w z ω = 1 := by
  set σ := ω - z ⬝ᵥ (U *ᵥ w)
  have hzUW : (z ᵥ* U) ᵥ* W = z := by rw [Matrix.vecMul_vecMul, hUW, Matrix.vecMul_one]
  rw [borderedMatrix_def, blockInverseUpdate_def, Matrix.fromBlocks_multiply,
    ← Matrix.fromBlocks_one]; congr 1
  · rw [Matrix.add_mul, hUW, Matrix.smul_mul, Matrix.vecMulVec_mul, hzUW, ← neg_smul,
      Matrix.replicateCol_smul, Matrix.smul_mul, ← Matrix.vecMulVec_eq Unit, neg_smul,
      add_assoc, add_neg_cancel, add_zero]
  · rw [Matrix.add_mul, ← Matrix.replicateCol_mulVec, Matrix.smul_mul,
      ← Matrix.replicateCol_mulVec, Matrix.vecMulVec_mulVec, op_smul_eq_smul, ← neg_smul,
      replicateCol_mul_of_const, ← Matrix.replicateCol_smul]; simp_rw [← Matrix.replicateCol_add]
    rw [← Matrix.replicateCol_zero]; congr 1; rw [← Matrix.dotProduct_mulVec]; ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [← mul_assoc, ← mul_assoc, show (U *ᵥ w) i + σ⁻¹ * (z ⬝ᵥ (U *ᵥ w)) * (U *ᵥ w) i +
      ω * -σ⁻¹ * (U *ᵥ w) i = (1 - σ⁻¹ * σ) * (U *ᵥ w) i by dsimp only [σ]; ring,
      inv_mul_cancel₀ hσ, sub_self, zero_mul]
  · rw [← neg_smul, Matrix.replicateRow_smul, Matrix.smul_mul, ← Matrix.replicateRow_vecMul, hzUW,
      of_const_mul_replicateRow, Matrix.replicateRow_smul, neg_smul, neg_add_cancel]
  · rw [← neg_smul, Matrix.replicateRow_smul, Matrix.smul_mul, Matrix.replicateRow_mul_replicateCol,
      of_const_mul_of_const]; ext _ _
    simp [show -(σ⁻¹ * ((z ᵥ* U) ⬝ᵥ w)) + σ⁻¹ * ω = σ⁻¹ * σ by
      rw [← Matrix.dotProduct_mulVec]; dsimp only [σ]; ring, inv_mul_cancel₀ hσ]

/-- Matrix inverse identification for `\label{eq:block-inverse-update}`. -/
theorem inv_borderedMatrix_eq_blockInverseUpdate [Fintype k] [DecidableEq k] {W U : Matrix k k ℂ}
    (w z : k → ℂ) (ω : ℂ) (hWU : W * U = 1) (hσ : ω - z ⬝ᵥ (U *ᵥ w) ≠ 0) :
    (borderedMatrix W w z ω)⁻¹ = blockInverseUpdate U w z (ω - z ⬝ᵥ (U *ᵥ w)) :=
  Matrix.inv_eq_right_inv (borderedMatrix_mul_blockInverseUpdate w z ω hWU hσ)

/-- The CUR residual matrix `A - A[:, J] * U * A[I, :]`. -/
def curResidual [Fintype k] (A : Matrix m n ℂ) (I : k → m) (J : k → n) (U : Matrix k k ℂ) :
    Matrix m n ℂ := A - A.submatrix id J * U * A.submatrix I id

/-- Definitional formula for `curResidual`. -/
theorem curResidual_def [Fintype k] (A : Matrix m n ℂ) (I : k → m) (J : k → n)
    (U : Matrix k k ℂ) : curResidual A I J U = A - A.submatrix id J * U * A.submatrix I id := by rfl

@[simp] theorem curResidual_apply [Fintype k] (A : Matrix m n ℂ) (I : k → m) (J : k → n)
    (U : Matrix k k ℂ) (i : m) (j : n) :
    curResidual A I J U i j = A i j - (A.submatrix id J * U * A.submatrix I id) i j := by rfl

/-- **Interpolative CUR residual bridge** (Section 2.3, `paper.tex:180, 191`): taking the
Moore–Penrose pseudoinverse `(A.submatrix I J).pinv` as core matrix identifies `curResidual`
with the canonical cross-approximation residual `A - A.pinvCurApprox I J`. -/
theorem curResidual_pinv_eq_sub_pinvCurApprox [Fintype k] (A : Matrix m n ℂ)
    (I : k → m) (J : k → n) :
    curResidual A I J (A.submatrix I J).pinv = A - A.pinvCurApprox I J := by
  rw [curResidual_def, Matrix.pinvCurApprox_def]

/-- When the intersection submatrix `A.submatrix I J` is invertible (`IsUnit`), `curResidual`
with `(A.submatrix I J)⁻¹` equals `A - A.pinvCurApprox I J`. -/
theorem curResidual_inv_eq_sub_pinvCurApprox [Fintype k] [DecidableEq k] (A : Matrix m n ℂ)
    (I : k → m) (J : k → n) (hInv : IsUnit (A.submatrix I J)) :
    curResidual A I J (A.submatrix I J)⁻¹ = A - A.pinvCurApprox I J := by
  rw [← Matrix.IsUnit.pinv_eq_inv hInv, curResidual_pinv_eq_sub_pinvCurApprox]

/-- The `(i₀, j₀)` entry of `curResidual A I J U` equals `A i₀ j₀ - z ⬝ᵥ (U *ᵥ w)`. -/
theorem curResidual_pivot_eq [Fintype k] (A : Matrix m n ℂ) (I : k → m) (J : k → n)
    (U : Matrix k k ℂ) (i₀ : m) (j₀ : n) :
    curResidual A I J U i₀ j₀ = A i₀ j₀ - (fun b ↦ A i₀ (J b)) ⬝ᵥ (U *ᵥ fun a ↦ A (I a) j₀) := by
  simp only [curResidual_def, Matrix.sub_apply, Matrix.mul_apply, Matrix.submatrix_apply, id_eq,
    dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  exact congrArg (A i₀ j₀ - ·) (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    mul_assoc _ _ _)

/-- Pure algebraic **CUR-to-Schur residual equivalence** for `blockInverseUpdate`. -/
theorem curResidual_blockInverseUpdate [Fintype k] (A : Matrix m n ℂ) (I : k → m) (J : k → n)
    (U : Matrix k k ℂ) (i₀ : m) (j₀ : n) (σ : ℂ) :
    curResidual A (Sum.elim I fun _ : Unit ↦ i₀) (Sum.elim J fun _ : Unit ↦ j₀)
        (blockInverseUpdate U (fun a ↦ A (I a) j₀) (fun b ↦ A i₀ (J b)) σ) =
      curResidual A I J U - σ⁻¹ • Matrix.vecMulVec (fun i ↦ curResidual A I J U i j₀)
        (fun j ↦ curResidual A I J U i₀ j) := by
  let w : k → ℂ := fun a ↦ A (I a) j₀; let z : k → ℂ := fun b ↦ A i₀ (J b)
  let c₀ : m → ℂ := fun i ↦ A i j₀; let r₀ : n → ℂ := fun j ↦ A i₀ j
  let C : Matrix m k ℂ := A.submatrix id J; let R : Matrix k n ℂ := A.submatrix I id
  have hC' : A.submatrix id (Sum.elim J fun _ : Unit ↦ j₀) =
      Matrix.fromCols C (Matrix.replicateCol Unit c₀) := by ext _ (_ | _) <;> rfl
  have hR' : A.submatrix (Sum.elim I fun _ : Unit ↦ i₀) id =
      Matrix.fromRows R (Matrix.replicateRow Unit r₀) := by ext (_ | _) _ <;> rfl
  have hCw : C *ᵥ (U *ᵥ w) = fun i ↦ (C * U * R) i j₀ := by
    ext i; simp only [C, R, w, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.submatrix_apply,
      id_eq, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm
  have hzR : (z ᵥ* U) ᵥ* R = fun j ↦ (C * U * R) i₀ j := by
    ext j; simp [C, R, z, Matrix.vecMul, dotProduct, Matrix.mul_apply]
  have hCUR' : Matrix.fromCols C (Matrix.replicateCol Unit c₀) * blockInverseUpdate U w z σ *
        Matrix.fromRows R (Matrix.replicateRow Unit r₀) =
      C * U * R + σ⁻¹ • Matrix.vecMulVec (c₀ - C *ᵥ (U *ᵥ w)) (r₀ - (z ᵥ* U) ᵥ* R) := by
    rw [blockInverseUpdate_def]; simp_rw [← neg_smul, Matrix.replicateCol_smul,
      Matrix.replicateRow_smul]; rw [Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows]
    simp_rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.replicateCol_mulVec,
      replicateCol_mul_of_const]; simp_rw [← Matrix.vecMulVec_eq Unit]
    rw [Matrix.vecMulVec_mul, Matrix.smul_vecMulVec]
    simp only [Matrix.vecMulVec_sub, Matrix.sub_vecMulVec, smul_sub, neg_smul]; abel
  rw [curResidual_def, hC', hR', hCUR', show Matrix.vecMulVec (fun i ↦ curResidual A I J U i j₀)
    (fun j ↦ curResidual A I J U i₀ j) = Matrix.vecMulVec (c₀ - C *ᵥ (U *ᵥ w))
      (r₀ - (z ᵥ* U) ᵥ* R) by rw [hCw, hzR]; rfl, curResidual_def]; abel

/-- **CUR-to-Schur residual equivalence** using the true matrix inverse of `A[I', J']`. -/
theorem curResidual_inv_update [Fintype k] [DecidableEq k] (A : Matrix m n ℂ) (I : k → m)
    (J : k → n) (U : Matrix k k ℂ) (i₀ : m) (j₀ : n) (hWU : A.submatrix I J * U = 1)
    (hσ : curResidual A I J U i₀ j₀ ≠ 0) :
    curResidual A (Sum.elim I fun _ : Unit ↦ i₀) (Sum.elim J fun _ : Unit ↦ j₀)
        ((A.submatrix (Sum.elim I fun _ : Unit ↦ i₀) (Sum.elim J fun _ : Unit ↦ j₀))⁻¹) =
      curResidual A I J U - (curResidual A I J U i₀ j₀)⁻¹ • Matrix.vecMulVec
        (fun i ↦ curResidual A I J U i j₀) (fun j ↦ curResidual A I J U i₀ j) := by
  have hσ' : A i₀ j₀ - (fun b ↦ A i₀ (J b)) ⬝ᵥ (U *ᵥ fun a ↦ A (I a) j₀) ≠ 0 := by
    rwa [← curResidual_pivot_eq]
  rw [borderedMatrix_submatrix_extend, inv_borderedMatrix_eq_blockInverseUpdate _ _ _ hWU hσ',
    ← curResidual_pivot_eq]
  exact curResidual_blockInverseUpdate A I J U i₀ j₀ (curResidual A I J U i₀ j₀)

/-- Column-selection matrix `S_H = I_{:, H}` for index map `H : k → m` (`paper.tex:552`). -/
def selectionMatrix [DecidableEq m] (H : k → m) : Matrix m k ℂ :=
  (1 : Matrix m m ℂ).submatrix id H

/-- Definitional formula for `selectionMatrix`. -/
theorem selectionMatrix_def [DecidableEq m] (H : k → m) :
    selectionMatrix H = (1 : Matrix m m ℂ).submatrix id H := by rfl

@[simp] theorem selectionMatrix_apply [DecidableEq m] (H : k → m) (i : m) (a : k) :
    selectionMatrix H i a = if i = H a then 1 else 0 := by
  simp [selectionMatrix_def, Matrix.one_apply]

/-- Right-multiplying `A` by `selectionMatrix J` extracts `A[:, J]`. -/
theorem mul_selectionMatrix_eq_submatrix [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) (J : k → n) :
    A * selectionMatrix J = A.submatrix id J := by
  ext i a
  simp [Matrix.mul_apply]

/-- Left-multiplying `A` by `(selectionMatrix I)ᵀ` extracts `A[I, :]`. -/
theorem selectionMatrix_transpose_mul_eq_submatrix [Fintype m] [DecidableEq m]
    (A : Matrix m n ℂ) (I : k → m) :
    (selectionMatrix I)ᵀ * A = A.submatrix I id := by
  ext a j
  simp [Matrix.mul_apply]

/-- **Two-matvec CUR residual column identity** (Section 4.1, corrected `paper.tex:550`):
for every `i : n`, `(1 - A * selectionMatrix J * U * (selectionMatrix I)ᵀ) *ᵥ (A *ᵥ Pi.single i 1)`
equals `curResidual A I J U *ᵥ Pi.single i 1`. -/
theorem curResidual_mulVec_single_eq_selectionMatrix [Fintype m] [Fintype n] [Fintype k]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℂ) (I : k → m) (J : k → n)
    (U : Matrix k k ℂ) (i : n) :
    (1 - A * selectionMatrix J * U * (selectionMatrix I)ᵀ) *ᵥ (A *ᵥ Pi.single i 1) =
      curResidual A I J U *ᵥ Pi.single i 1 := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, curResidual_def, Matrix.sub_mulVec]
  congr 1
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc (A * selectionMatrix J * U),
    selectionMatrix_transpose_mul_eq_submatrix, mul_selectionMatrix_eq_submatrix]

/-- **Source erratum counterexample (`paper.tex:550`, Section 4.1)**: swapping the transposes on
the selection matrices (`A * (selectionMatrix J)ᵀ * U * selectionMatrix I`) fails on `Fin 3` with
`A = 1`, `I = id`, `J = ![1, 2, 0]`, `U = (A.submatrix I J)⁻¹`, giving a nonzero residual at
column `0` whereas `curResidual A I J U *ᵥ Pi.single 0 1 = 0`. -/
theorem selectionMatrix_printed_transpose_counterexample :
    let A : Matrix (Fin 3) (Fin 3) ℂ := 1
    let I : Fin 3 → Fin 3 := id
    let J : Fin 3 → Fin 3 := ![1, 2, 0]
    let U : Matrix (Fin 3) (Fin 3) ℂ := (A.submatrix I J)⁻¹
    curResidual A I J U *ᵥ Pi.single 0 1 = 0 ∧
      (1 - A * (selectionMatrix J)ᵀ * U * selectionMatrix I) *ᵥ (A *ᵥ Pi.single 0 1) ≠ 0 := by
  intro A I J U
  have hU : U = Matrix.of ![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, I, J, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]
  have hres0 : curResidual A I J U *ᵥ Pi.single 0 1 = 0 := by
    have hsub : A.submatrix id J * U * A.submatrix I id = A := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [A, I, J, hU, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]
    rw [curResidual_def, hsub, sub_self, Matrix.zero_mulVec]
  refine ⟨hres0, fun h ↦ ?_⟩
  have h1 := congrFun h 1
  have hval : ((1 - A * (selectionMatrix J)ᵀ * U * selectionMatrix I) *ᵥ
      (A *ᵥ Pi.single 0 1)) 1 = -1 := by
    simp [A, I, J, hU, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_three,
      Pi.single_apply, Matrix.one_apply]
  rw [hval] at h1
  norm_num at h1

end BlockInverseUpdate

/-! ### Section 4.1: Squared Row-Norm Downdate Identity and Algorithm 2 Check -/

section RowNormDowndate
variable {m n k : Type*}

/-- **Squared row-norm downdate identity** (Section 4.1, lines 594–610). -/
theorem rowNormSq_schurUpdate [Fintype n] (A : Matrix m n ℂ) {i₀ : m} {j₀ : n}
    (hA : A i₀ j₀ ≠ 0) (i : m) :
    let r : n → ℂ := fun j ↦ A i₀ j; let c : m → ℂ := fun i ↦ A i j₀
    let A' : Matrix m n ℂ := A - (A i₀ j₀)⁻¹ • Matrix.vecMulVec c r
    rowNormSq A' i = rowNormSq A i -
      2 * (((∑ j : n, A i j * star (r j)) * star (c i) / star (r j₀))).re +
      ((∑ j : n, Complex.normSq (r j)) / Complex.normSq (r j₀)) * Complex.normSq (c i) := by
  intro r c A'; have hr₀ : r j₀ ≠ 0 := hA
  have hterm : ∀ j : n, Complex.normSq (A' i j) = Complex.normSq (A i j) -
      2 * ((A i j * star (r j)) * star (c i) / star (r j₀)).re +
      Complex.normSq (r j) / Complex.normSq (r j₀) * Complex.normSq (c i) := fun j ↦ by
    have hA'ij : A' i j = (A i j * r j₀ - c i * r j) / r j₀ := by
      rw [eq_div_iff hr₀]; simp only [A', Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.vecMulVec_apply, sub_mul]; rw [show A i₀ j₀ = r j₀ from rfl]; field_simp [hr₀]
    rw [hA'ij, Complex.normSq_div, Complex.normSq_sub, Complex.normSq_mul, Complex.normSq_mul]
    have h1 : Complex.normSq (A i j) * Complex.normSq (r j₀) / Complex.normSq (r j₀) =
        Complex.normSq (A i j) := mul_div_cancel_right₀ _ (Complex.normSq_eq_zero.not.mpr hr₀)
    have hre : (A i j * r j₀ * star (c i * r j)).re / Complex.normSq (r j₀) =
        ((A i j * star (r j)) * star (c i) / star (r j₀)).re := by
      rw [← Complex.div_ofReal_re, show (A i j * r j₀ * star (c i * r j)) /
          (Complex.normSq (r j₀) : ℂ) = (A i j * star (r j)) * star (c i) / star (r j₀) by
        rw [show (Complex.normSq (r j₀) : ℂ) = r j₀ * star (r j₀) by
          rw [Complex.star_def, Complex.mul_conj], Complex.star_def, map_mul]
        field_simp [hr₀, Complex.star_def, star_ne_zero.mpr hr₀]]
    rw [sub_div, add_div, h1, mul_div_assoc 2, ← Complex.star_def, hre]; ring
  simp only [rowNormSq_def, hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_div, ← Complex.re_sum]

/-- **Corrected Algorithm 2 (`\label{alg:rplu-cur}`, line 644) CUR row-norm update**: setting
`g := A *ᵥ star l` yields `g - v = E *ᵥ star l` and matches `rowNormSq E' i`. -/
theorem alg2_cur_rowNormSq_update [Fintype k] [Fintype n] (A : Matrix m n ℂ) (I : k → m)
    (J : k → n) (U : Matrix k k ℂ) (i₀ : m) (j₀ : n) (hE : curResidual A I J U i₀ j₀ ≠ 0) :
    let E := curResidual A I J U; let r : n → ℂ := fun j ↦ E i₀ j
    let c : m → ℂ := fun i ↦ E i j₀; let l : n → ℂ := fun j ↦ r j / r j₀
    let g : m → ℂ := A *ᵥ star l; let v : m → ℂ := A.submatrix id J *ᵥ (U *ᵥ fun a ↦ g (I a))
    g - v = E *ᵥ star l ∧ ∀ i : m,
      rowNormSq (E - (E i₀ j₀)⁻¹ • Matrix.vecMulVec c r) i = rowNormSq E i -
        2 * ((g - v) i * star (c i)).re +
        (∑ j : n, Complex.normSq (l j)) * Complex.normSq (c i) := by
  intro E r c l g v
  have hgv : g - v = E *ᵥ star l := by
    ext i; have hvec : (fun a ↦ (A *ᵥ star l) (I a)) = A.submatrix I id *ᵥ star l := by
      ext a; simp [Matrix.mulVec, dotProduct]
    simp only [g, v, E, curResidual_def, Pi.sub_apply, Matrix.sub_mulVec, hvec,
      Matrix.mulVec_mulVec]
  refine ⟨hgv, fun i ↦ ?_⟩; rw [rowNormSq_schurUpdate E hE i, hgv]
  rw [show (E *ᵥ star l) i * star (c i) = (∑ j : n, E i j * star (r j)) * star (c i) / star (r j₀)
    by simp only [Matrix.mulVec, dotProduct, Pi.star_apply, l, star_div₀, ← Finset.sum_div,
      mul_div_assoc', div_mul_eq_mul_div],
    show ∑ j : n, Complex.normSq (l j) = (∑ j : n, Complex.normSq (r j)) / Complex.normSq (r j₀)
    by simp only [l, Complex.normSq_div, ← Finset.sum_div]]

/-- Explicit `1 × 2` complex counterexample `A = [[1, I]]` at pivot `(0, 0)` showing omitting
conjugation on `l` in Algorithm 2 (`\label{alg:rplu-cur}`, line 644) gives `4` instead of `0`. -/
theorem alg2_unconjugated_counterexample :
    let A : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of fun _ j ↦ if j = 0 then 1 else Complex.I
    let l : Fin 2 → ℂ := fun j ↦ A 0 j / A 0 0
    let A' := A - (A 0 0)⁻¹ • Matrix.vecMulVec (fun i ↦ A i 0) (fun j ↦ A 0 j)
    rowNormSq A' 0 = 0 ∧ rowNormSq A 0 - 2 * ((A *ᵥ l) 0 * star (A 0 0)).re +
      (∑ j : Fin 2, Complex.normSq (l j)) * Complex.normSq (A 0 0) = 4 := by
  intro A l A'; have hA00 : A 0 0 = 1 := by rfl
  have hA'_zero : A' = 0 := by
    ext i j; fin_cases i; fin_cases j <;> simp [A', A, Matrix.vecMulVec_apply]
  refine ⟨by simp [hA'_zero, rowNormSq_def], ?_⟩
  have hAl : (A *ᵥ l) 0 = 0 := by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, A, l]
  have hl : ∑ j : Fin 2, Complex.normSq (l j) = 2 := by
    simp [Fin.sum_univ_two, A, l, Complex.normSq_I]; norm_num
  have hrow : rowNormSq A 0 = 2 := by
    simp [rowNormSq_def, Fin.sum_univ_two, A, Complex.normSq_I]; norm_num
  rw [hrow, hAl, hl, hA00]; norm_num

end RowNormDowndate

/-! ### Section 4.3: Sherman–Morrison–Woodbury Low-Memory Preconditioner Inverse -/

section Preconditioner
variable {m k : Type*}

/-- Low-memory CUR preconditioner `P = B + C * U * R` (Section 4.3, lines 707–711). -/
def curPreconditioner [Fintype k] (B : Matrix m m ℂ) (C : Matrix m k ℂ) (U : Matrix k k ℂ)
    (R : Matrix k m ℂ) : Matrix m m ℂ := B + C * U * R

/-- Definitional formula for `curPreconditioner`. -/
theorem curPreconditioner_def [Fintype k] (B : Matrix m m ℂ) (C : Matrix m k ℂ)
    (U : Matrix k k ℂ) (R : Matrix k m ℂ) : curPreconditioner B C U R = B + C * U * R := by rfl

/-- Explicit Woodbury inverse `B⁻¹ - B⁻¹ * C * S⁻¹ * R * B⁻¹` for `P = B + C * U * R`. -/
def curPreconditionerInv [Fintype m] [Fintype k] (Binv : Matrix m m ℂ) (C : Matrix m k ℂ)
    (Sinv : Matrix k k ℂ) (R : Matrix k m ℂ) : Matrix m m ℂ := Binv - Binv * C * Sinv * R * Binv

/-- Definitional formula for `curPreconditionerInv`. -/
theorem curPreconditionerInv_def [Fintype m] [Fintype k] (Binv : Matrix m m ℂ)
    (C : Matrix m k ℂ) (Sinv : Matrix k k ℂ) (R : Matrix k m ℂ) :
    curPreconditionerInv Binv C Sinv R = Binv - Binv * C * Sinv * R * Binv := by rfl

/-- Right inverse verification for the Sherman–Morrison–Woodbury preconditioner inverse. -/
theorem curPreconditioner_mul_inv [Fintype m] [Fintype k] [DecidableEq m] [DecidableEq k]
    {B Binv : Matrix m m ℂ} (C : Matrix m k ℂ) {U Uinv Sinv : Matrix k k ℂ} (R : Matrix k m ℂ)
    (hB : B * Binv = 1) (hU : U * Uinv = 1) (hS : (Uinv + R * Binv * C) * Sinv = 1) :
    curPreconditioner B C U R * curPreconditionerInv Binv C Sinv R = 1 := by
  have hfac : C + C * U * R * Binv * C = C * U * (Uinv + R * Binv * C) := by
    rw [Matrix.mul_add, Matrix.mul_assoc C U Uinv, hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hterm : C * Sinv * R * Binv + C * U * R * Binv * C * Sinv * R * Binv = C * U * R * Binv := by
    rw [← Matrix.add_mul _ _ Binv, ← Matrix.add_mul _ _ R, ← Matrix.add_mul _ _ Sinv, hfac,
      Matrix.mul_assoc (C * U), hS, Matrix.mul_one]
  calc curPreconditioner B C U R * curPreconditionerInv Binv C Sinv R
      = B * Binv + C * U * R * Binv -
          (B * Binv * C * Sinv * R * Binv + C * U * R * Binv * C * Sinv * R * Binv) := by
        simp only [curPreconditioner_def, curPreconditionerInv_def, Matrix.add_mul, Matrix.mul_sub,
          Matrix.mul_assoc]
    _ = 1 + C * U * R * Binv - (C * Sinv * R * Binv + C * U * R * Binv * C * Sinv * R * Binv) := by
        rw [hB, Matrix.one_mul]
    _ = 1 := by rw [hterm, add_sub_cancel_right]

/-- Left inverse verification for the Sherman–Morrison–Woodbury preconditioner inverse. -/
theorem curPreconditionerInv_mul [Fintype m] [Fintype k] [DecidableEq m] [DecidableEq k]
    {B Binv : Matrix m m ℂ} (C : Matrix m k ℂ) {U Uinv Sinv : Matrix k k ℂ} (R : Matrix k m ℂ)
    (hB : Binv * B = 1) (hU : Uinv * U = 1) (hS : Sinv * (Uinv + R * Binv * C) = 1) :
    curPreconditionerInv Binv C Sinv R * curPreconditioner B C U R = 1 := by
  have hfac : R + R * Binv * C * U * R = (Uinv + R * Binv * C) * U * R := by
    rw [Matrix.add_mul, Matrix.add_mul, hU, Matrix.one_mul]
  have hterm : Binv * C * Sinv * R + Binv * C * Sinv * R * Binv * C * U * R =
      Binv * C * U * R := by
    calc _ = Binv * C * Sinv * (R + R * Binv * C * U * R) := by
          simp only [Matrix.mul_add, Matrix.mul_assoc]
      _ = Binv * C * (Sinv * (Uinv + R * Binv * C)) * U * R := by
          rw [hfac]; simp only [Matrix.mul_assoc]
      _ = Binv * C * U * R := by rw [hS, Matrix.mul_one]
  have hBcancel : Binv * C * Sinv * R * Binv * B = Binv * C * Sinv * R := by
    rw [Matrix.mul_assoc _ Binv B, hB, Matrix.mul_one]
  calc curPreconditionerInv Binv C Sinv R * curPreconditioner B C U R
      = Binv * B + Binv * C * U * R -
          (Binv * C * Sinv * R * Binv * B + Binv * C * Sinv * R * Binv * C * U * R) := by
        simp only [curPreconditioner_def, curPreconditionerInv_def, Matrix.sub_mul, Matrix.mul_add,
          Matrix.mul_assoc]; abel
    _ = 1 + Binv * C * U * R -
          (Binv * C * Sinv * R + Binv * C * Sinv * R * Binv * C * U * R) := by rw [hB, hBcancel]
    _ = 1 := by rw [hterm, add_sub_cancel_right]

/-- `Matrix.inv` Woodbury formula for `curPreconditioner B C U R`. -/
theorem inv_curPreconditioner_eq [Fintype m] [Fintype k] [DecidableEq m] [DecidableEq k]
    (B : Matrix m m ℂ) (C : Matrix m k ℂ) (U : Matrix k k ℂ) (R : Matrix k m ℂ)
    (hB : IsUnit B) (hU : IsUnit U) (hS : IsUnit (U⁻¹ + R * B⁻¹ * C)) :
    (curPreconditioner B C U R)⁻¹ = curPreconditionerInv B⁻¹ C (U⁻¹ + R * B⁻¹ * C)⁻¹ R := by
  rw [curPreconditioner_def, curPreconditionerInv_def]
  exact Matrix.add_mul_mul_inv_eq_sub B C U R hB hU hS

end Preconditioner

/-! ### Section 2.3 & 4.2: Projective CUR Optimality and Q-less QR Core Formula -/

section ProjectiveCURAndQR
variable {m n k : Type*}

/-- Projective CUR core matrix `U = C† * A * R†` (`paper.tex:180, 672`). -/
def projCurCore [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℂ) (C : Matrix m k ℂ) (R : Matrix k n ℂ) : Matrix k k ℂ :=
  C.pinv * A * R.pinv

/-- Definitional formula for `projCurCore`. -/
theorem projCurCore_def [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℂ) (C : Matrix m k ℂ) (R : Matrix k n ℂ) :
    projCurCore A C R = C.pinv * A * R.pinv := by rfl

/-- Pythagorean decomposition for projective CUR Frobenius error (`paper.tex:181`): for any `U`,
`frobNormSq (A - C * U * R) = frobNormSq (A - C * projCurCore A C R * R) +`
`frobNormSq (C * (projCurCore A C R - U) * R)`. -/
theorem frobNormSq_sub_projCur_add_sq [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℂ) (C : Matrix m k ℂ) (R : Matrix k n ℂ) (U : Matrix k k ℂ) :
    frobNormSq (A - C * U * R) =
      frobNormSq (A - C * projCurCore A C R * R) +
        frobNormSq (C * (projCurCore A C R - U) * R) := by
  classical
  let U₀ := projCurCore A C R
  let E := A - C * U₀ * R
  let D := C * (U₀ - U) * R
  have hsplit : A - C * U * R = E + D := by
    simp only [E, D, Matrix.mul_sub, Matrix.sub_mul]; abel
  have hCE : Cᴴ * E = Cᴴ * A * (1 - R.pinv * R) := by
    have hCC : Cᴴ * C * C.pinv = Cᴴ := Matrix.conjTranspose_mul_self_mul_pinv C
    calc Cᴴ * E = Cᴴ * A - Cᴴ * (C * (C.pinv * A * R.pinv) * R) := by
          simp only [E, U₀, projCurCore_def, Matrix.mul_sub]
      _ = Cᴴ * A - (Cᴴ * C * C.pinv) * A * (R.pinv * R) := by
          simp only [Matrix.mul_assoc]
      _ = Cᴴ * A - Cᴴ * A * (R.pinv * R) := by rw [hCC]
      _ = Cᴴ * A * (1 - R.pinv * R) := by rw [Matrix.mul_sub, Matrix.mul_one]
  have hEC : Eᴴ * C = (1 - R.pinv * R) * Aᴴ * C := by
    have hHerm : (1 - R.pinv * R : Matrix n n ℂ).IsHermitian :=
      Matrix.isHermitian_one.sub (Matrix.isHermitian_pinv_mul R)
    calc Eᴴ * C = (Cᴴ * E)ᴴ := by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      _ = (Cᴴ * A * (1 - R.pinv * R))ᴴ := by rw [hCE]
      _ = (1 - R.pinv * R)ᴴ * Aᴴ * C := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = (1 - R.pinv * R) * Aᴴ * C := by rw [hHerm.eq]
  have hED_tr : (Eᴴ * D).trace = 0 := by
    have hR0 : R * (1 - R.pinv * R) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, Matrix.mul_pinv_mul_self, sub_self]
    have hED : Eᴴ * D = (1 - R.pinv * R) * (Aᴴ * C * (U₀ - U)) * R := by
      rw [show D = C * (U₀ - U) * R from rfl, ← Matrix.mul_assoc Eᴴ,
        ← Matrix.mul_assoc Eᴴ, hEC]
      simp only [Matrix.mul_assoc]
    rw [hED, Matrix.trace_mul_cycle, hR0, Matrix.zero_mul, Matrix.trace_zero]
  have hDE_tr : (Dᴴ * E).trace = 0 := by
    have hconj : Dᴴ * E = (Eᴴ * D)ᴴ := by
      simp only [D, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc]
    rw [hconj, Matrix.trace_conjTranspose, hED_tr, star_zero]
  have hgram : (E + D)ᴴ * (E + D) = Eᴴ * E + Eᴴ * D + Dᴴ * E + Dᴴ * D := by
    rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]; abel
  rw [hsplit, frobNormSq_eq_re_trace_gram, frobNormSq_eq_re_trace_gram,
    frobNormSq_eq_re_trace_gram, hgram]
  simp only [Matrix.trace_add, Complex.add_re, hED_tr, hDE_tr, add_zero]
  rfl

/-- **Projective CUR Frobenius optimality** (Section 2.3, `paper.tex:181`): `U = C† * A * R†`
minimizes `frobNormSq (A - C * U * R)` over all `U : Matrix k k ℂ`. -/
theorem frobNormSq_sub_projCur_le [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℂ) (C : Matrix m k ℂ) (R : Matrix k n ℂ) (U : Matrix k k ℂ) :
    frobNormSq (A - C * projCurCore A C R * R) ≤ frobNormSq (A - C * U * R) := by
  rw [frobNormSq_sub_projCur_add_sq A C R U]
  exact le_add_of_nonneg_right (frobNormSq_nonneg (C * (projCurCore A C R - U) * R))

/-- **Source erratum counterexample (`paper.tex:180`, Section 2.3)**: the printed formula
`U = R† * A * C†*` differs from `C† * A * R†` and fails to minimize Frobenius norm error on the
`2 × 2` full-rank matrix `A = ![![1, 2], ![3, 4]]` with `I = ![0, 1]` and `J = ![1, 0]`. -/
theorem projCur_printed_formula_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 2], ![3, 4]]
    let C : Matrix (Fin 2) (Fin 2) ℂ := A.submatrix id ![1, 0]
    let R : Matrix (Fin 2) (Fin 2) ℂ := A.submatrix ![0, 1] id
    frobNormSq (A - C * projCurCore A C R * R) = 0 ∧
      0 < frobNormSq (A - C * (R.pinv * A * C.pinvᴴ) * R) := by
  intro A C R
  have hR_eq : R = A := by ext i j; fin_cases i <;> fin_cases j <;> simp [R, A]
  let Cinv : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(3 / 2 : ℂ), -(1 / 2)], ![-2, 1]]
  let Rinv : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(-2 : ℂ), 1], ![3 / 2, -(1 / 2)]]
  have hC_mul : C * Cinv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [C, A, Cinv, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hC_lmul : Cinv * C = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [C, A, Cinv, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hR_mul : R * Rinv = 1 := by
    rw [hR_eq]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, Rinv, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hR_lmul : Rinv * R = 1 := by
    rw [hR_eq]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, Rinv, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hC_pinv : C.pinv = C⁻¹ :=
    Matrix.IsUnit.pinv_eq_inv (isUnit_iff_exists.mpr ⟨Cinv, hC_mul, hC_lmul⟩)
  have hR_pinv : R.pinv = R⁻¹ :=
    Matrix.IsUnit.pinv_eq_inv (isUnit_iff_exists.mpr ⟨Rinv, hR_mul, hR_lmul⟩)
  have hC_inv : C⁻¹ = Cinv := Matrix.inv_eq_right_inv hC_mul
  have hR_inv : R⁻¹ = Rinv := Matrix.inv_eq_left_inv hR_lmul
  have hCC : C * C⁻¹ = 1 := by rw [hC_inv, hC_mul]
  have hRR : R⁻¹ * R = 1 := by rw [hR_inv, hR_lmul]
  have hexact : A - C * projCurCore A C R * R = 0 := by
    rw [projCurCore_def, hC_pinv, hR_pinv]
    have hcore : C * (C⁻¹ * A * R⁻¹) * R = A := by
      calc C * (C⁻¹ * A * R⁻¹) * R
          = (C * C⁻¹) * A * (R⁻¹ * R) := by simp only [Matrix.mul_assoc]
        _ = 1 * A * 1 := by rw [hCC, hRR]
        _ = A := by simp only [Matrix.one_mul, Matrix.mul_one]
    rw [hcore, sub_self]
  refine ⟨by simp [hexact], ?_⟩
  have hne : A - C * (R.pinv * A * C.pinvᴴ) * R ≠ 0 := by
    intro h0
    have h00 := congrFun (congrFun h0 0) 0
    have hRA_eq : R⁻¹ * A = 1 := by rw [← hR_eq, hRR]
    have hval : (C * (R.pinv * A * C.pinvᴴ) * R) 0 0 = -13 / 2 := by
      rw [hR_pinv, hC_pinv, hC_inv, hRA_eq, Matrix.one_mul, hR_eq]
      simp [C, A, Cinv, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat]
      norm_num
    rw [Matrix.sub_apply, hval] at h00
    simp [A] at h00
    norm_num at h00
  exact frobNormSq_pos_of_ne_zero hne

/-- **QR-based projective CUR core formula** (`\label{eq:U_cpqr}`,
`paper.tex:673–675`) over `ℂ`: if `C = Q₁ * R₁` and `Rᴴ = Q₂ * R₂` with orthonormal columns
(`Q₁ᴴ * Q₁ = 1`, `Q₂ᴴ * Q₂ = 1`) and invertible `R₁`, `R₂`, then
`projCurCore A C R = (R₁ᴴ * R₁)⁻¹ * Cᴴ * A * Rᴴ * (R₂ᴴ * R₂)⁻¹`. -/
theorem projCurCore_qr_eq_complex [Fintype m] [Fintype n] [Fintype k] [DecidableEq k]
    (A : Matrix m n ℂ) {C Q₁ : Matrix m k ℂ} {R : Matrix k n ℂ} {Q₂ : Matrix n k ℂ}
    {R₁ R₂ : Matrix k k ℂ} (hC : C = Q₁ * R₁) (hQ₁ : Q₁ᴴ * Q₁ = 1) (hR₁ : IsUnit R₁)
    (hR : Rᴴ = Q₂ * R₂) (hQ₂ : Q₂ᴴ * Q₂ = 1) (hR₂ : IsUnit R₂) :
    projCurCore A C R = (R₁ᴴ * R₁)⁻¹ * Cᴴ * A * Rᴴ * (R₂ᴴ * R₂)⁻¹ := by
  have hCC : Cᴴ * C = R₁ᴴ * R₁ := by
    rw [hC, Matrix.conjTranspose_mul, Matrix.mul_assoc R₁ᴴ, ← Matrix.mul_assoc Q₁ᴴ, hQ₁,
      Matrix.one_mul]
  have hRR : R * Rᴴ = R₂ᴴ * R₂ := by
    have hR' : R = R₂ᴴ * Q₂ᴴ := by
      simpa [Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose hR
    nth_rw 1 [hR']; rw [hR, Matrix.mul_assoc R₂ᴴ, ← Matrix.mul_assoc Q₂ᴴ, hQ₂, Matrix.one_mul]
  have hConjUnit : ∀ {M : Matrix k k ℂ}, IsUnit M → IsUnit Mᴴ := fun {M} hM ↦ by
    obtain ⟨B, h1, h2⟩ := isUnit_iff_exists.mp hM
    exact isUnit_iff_exists.mpr ⟨Bᴴ, by rw [← Matrix.conjTranspose_mul, h2,
      Matrix.conjTranspose_one], by rw [← Matrix.conjTranspose_mul, h1, Matrix.conjTranspose_one]⟩
  have huCC : IsUnit (Cᴴ * C) := hCC ▸ (hConjUnit hR₁).mul hR₁
  have huRR : IsUnit (R * Rᴴ) := hRR ▸ (hConjUnit hR₂).mul hR₂
  have hC_pinv : C.pinv = (R₁ᴴ * R₁)⁻¹ * Cᴴ := by
    rw [Matrix.pinv_eq_of_mulVec_injective
      ((Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective C).mp huCC), hCC]
  have hR_pinv : R.pinv = Rᴴ * (R₂ᴴ * R₂)⁻¹ := by
    rw [Matrix.pinv_eq_of_vecMul_injective
      ((Matrix.isUnit_self_mul_conjTranspose_iff_vecMul_injective R).mp huRR), hRR]
  rw [projCurCore_def, hC_pinv, hR_pinv]
  simp only [Matrix.mul_assoc]

/-- **Real QR-based projective CUR core formula** (`\label{eq:U_cpqr}`,
`paper.tex:673–675`): for real matrices `C = Q₁ * R₁` and `Rᵀ = Q₂ * R₂` with `Q₁ᵀ * Q₁ = 1`,
`Q₂ᵀ * Q₂ = 1`, and invertible `R₁`, `R₂`,
`C.pinv * A * R.pinv = (R₁ᵀ * R₁)⁻¹ * Cᵀ * A * Rᵀ * (R₂ᵀ * R₂)⁻¹`. -/
theorem projCurCore_qr_eq_real [Fintype m] [Fintype n] [Fintype k] [DecidableEq k]
    (A : Matrix m n ℝ) {C Q₁ : Matrix m k ℝ} {R : Matrix k n ℝ} {Q₂ : Matrix n k ℝ}
    {R₁ R₂ : Matrix k k ℝ} (hC : C = Q₁ * R₁) (hQ₁ : Q₁ᵀ * Q₁ = 1) (hR₁ : IsUnit R₁)
    (hR : Rᵀ = Q₂ * R₂) (hQ₂ : Q₂ᵀ * Q₂ = 1) (hR₂ : IsUnit R₂) :
    C.pinv * A * R.pinv = (R₁ᵀ * R₁)⁻¹ * Cᵀ * A * Rᵀ * (R₂ᵀ * R₂)⁻¹ := by
  classical
  have hCC : Cᵀ * C = R₁ᵀ * R₁ := by
    rw [hC, Matrix.transpose_mul, Matrix.mul_assoc R₁ᵀ, ← Matrix.mul_assoc Q₁ᵀ, hQ₁,
      Matrix.one_mul]
  have hRR : R * Rᵀ = R₂ᵀ * R₂ := by
    have hR' : R = R₂ᵀ * Q₂ᵀ := by
      simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hR
    nth_rw 1 [hR']; rw [hR, Matrix.mul_assoc R₂ᵀ, ← Matrix.mul_assoc Q₂ᵀ, hQ₂, Matrix.one_mul]
  have hTrUnit : ∀ {M : Matrix k k ℝ}, IsUnit M → IsUnit Mᵀ := fun {M} hM ↦ by
    obtain ⟨B, h1, h2⟩ := isUnit_iff_exists.mp hM
    exact isUnit_iff_exists.mpr ⟨Bᵀ, by rw [← Matrix.transpose_mul, h2, Matrix.transpose_one],
      by rw [← Matrix.transpose_mul, h1, Matrix.transpose_one]⟩
  have huCC : IsUnit (Cᴴ * C) := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hCC ▸ (hTrUnit hR₁).mul hR₁
  have huRR : IsUnit (R * Rᴴ) := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hRR ▸ (hTrUnit hR₂).mul hR₂
  have hC_pinv : C.pinv = (R₁ᵀ * R₁)⁻¹ * Cᵀ := by
    have hp := Matrix.pinv_eq_of_mulVec_injective
      ((Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective C).mp huCC)
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, hCC] using hp
  have hR_pinv : R.pinv = Rᵀ * (R₂ᵀ * R₂)⁻¹ := by
    have hp := Matrix.pinv_eq_of_vecMul_injective
      ((Matrix.isUnit_self_mul_conjTranspose_iff_vecMul_injective R).mp huRR)
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, hRR] using hp
  rw [hC_pinv, hR_pinv]
  simp only [Matrix.mul_assoc]

/-- **Q-less pivoted QR column-norm downdate identity** (`\label{alg:pivoted_qr}`, line 1360):
for any unit vector `u : m → ℝ` (`u ⬝ᵥ u = 1`) and column `j : n` of `A : Matrix m n ℝ`, projecting
out `u` subtracts `(u ⬝ᵥ A.col j) ^ 2` from the squared column norm. -/
theorem qless_qr_colNormSq_downdate [Fintype m] (A : Matrix m n ℝ) (u : m → ℝ)
    (hu : u ⬝ᵥ u = 1) (j : n) :
    let g := Aᵀ *ᵥ u
    ∑ i : m, (A i j - g j * u i) ^ 2 = (∑ i : m, A i j ^ 2) - g j ^ 2 := by
  intro g
  have hg : ∑ i : m, u i * A i j = g j := by
    simp [g, Matrix.mulVec, dotProduct, mul_comm]
  calc ∑ i : m, (A i j - g j * u i) ^ 2
      = ∑ i : m, (A i j ^ 2 - 2 * g j * (u i * A i j) + g j ^ 2 * (u i * u i)) := by
        refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ = (∑ i : m, A i j ^ 2) - 2 * g j * ∑ i : m, u i * A i j + g j ^ 2 * (u ⬝ᵥ u) := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, dotProduct]
    _ = (∑ i : m, A i j ^ 2) - g j ^ 2 := by rw [hg, hu]; ring

end ProjectiveCURAndQR

end Papers.arxiv_2601_22344

end
