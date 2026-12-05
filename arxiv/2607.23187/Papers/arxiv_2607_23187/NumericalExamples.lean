module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nian Shao, Yuji Nakatsukasa, "Accelerating
   preconditioned Jacobi methods via perturbation-inspired pivoting", arXiv:2607.23187,
   https://arxiv.org/abs/2607.23187. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HilbertCholesky
public import Papers.arxiv_2607_23187.PivotingStrategy

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Numerical Experiments: Clustered Eigenvalues and Hilbert Matrices

Formalization of Section 4 (Subsections 4.1 and 4.2) of Nian Shao and Yuji Nakatsukasa,
*Accelerating preconditioned Jacobi methods via perturbation-inspired pivoting*
(`arXiv:2607.23187`), inside `namespace Papers.arxiv_2607_23187`.

## Main declarations

- **Total relative eigenvalue error**: `Matrix.totalRelEigError`, `Matrix.totalRelEigError_def`,
  `Matrix.totalRelEigError_nonneg`, `Matrix.totalRelEigError_self`,
  `Matrix.totalRelEigError_le_of_eigenvalues₀_sub_le`,
  `Matrix.totalRelEigError_diag_le_of_sub_diag_le`.
- **Clustered eigenvalue family (Subsection 4.1)**: `Matrix.clusterLambda1`,
  `Matrix.clusterLambda1_strictAnti`, `Matrix.clusterLambda1_mem_Ioc`, `Matrix.clusterLambda2`,
  `Matrix.clusterLambda2_strictMono`, `Matrix.clusterLambda2_mem_Icc`, `Matrix.clusterBlockDiag`,
  `Matrix.clusterBlockDiag_eigen_gap`, `Matrix.clusterBlockDiag_eigen_gap_one`,
  `Matrix.clusterMatrix`, `Matrix.isSymm_clusterMatrix`, `Matrix.isHermitian_clusterMatrix`,
  `Matrix.eigenvalues₀_clusterMatrix_eq`, `Matrix.eigenvalues₀_clusterMatrix_eq_of_orthogonal`,
  `Matrix.transpose_mul_smul_one_add_smul_mul`,
  `Matrix.abs_apply_transpose_mul_smul_one_add_smul_mul_of_ne`,
  `Matrix.abs_apply_transpose_mul_smul_one_add_smul_mul_le_of_spectralNorm_le_one`,
  `Matrix.clusterContrastMatrix`, `Matrix.isSymm_clusterContrastMatrix`,
  `Matrix.clusterContrastMatrix_classical_vs_perturbation`.
- **Hilbert matrices and Cholesky singular values (Subsection 4.2)**:
  `Matrix.hilbertCholesky_100_props`, `Matrix.singularValue_sq_eq_eigenvalues₀_of_mul_transpose`,
  `Matrix.hilbertCholeskyFactor_singularValue_sq_eq_eigenvalues₀`,
  `Matrix.erratum_hilbert_diag_ratio_gt`, `Matrix.erratum_hilbert_diag_ratio_fin_two`,
  `Matrix.erratum_hilbert_diag_ratio_100`, `Matrix.hilbertMatrix_diag_div_diag_le`.
- **Modified SPD pivoting weight and relative accuracy**: `Matrix.relLiLiPivotWeight`,
  `Matrix.relLiLiPivotWeight_def`, `Matrix.relLiLiPivotWeight_nonneg`,
  `Matrix.relLiLiPivotWeight_comm`, `Matrix.relLiLiPivotWeight_diag`,
  `Matrix.relLiLiPivotWeight_eq_zero_iff`, `Matrix.relLiLiPivotWeight_of_eq_zero`,
  `Matrix.relLiLiPivot`, `Matrix.relLiLiPivot_mem`, `Matrix.relLiLiPivot_ne`,
  `Matrix.le_relLiLiPivotWeight_relLiLiPivot`, `Matrix.relLiLiPivotWeight_le_of_relLiLiPivot_le`,
  `Matrix.abs_sq_div_diag_mul_le_of_relLiLiPivotWeight_le`,
  `Matrix.IsHermitian.eigenvalues₀_le_of_posSemidef_sub`,
  `Matrix.posDef_eigenvalues₀_rel_sub_diag_le_of_relLiLiPivotWeight_le`,
  `Matrix.spdRelativeContrastMatrix`, `Matrix.posDef_spdRelativeContrastMatrix`,
  `Matrix.spdRelativeContrastMatrix_pivot_separation`.

## Source correspondence

- `main.tex`, Section 4 (lines 368–467):
  - Total relative eigenvalue error (lines 372–373): `Matrix.totalRelEigError` and bounds.
  - Subsection 4.1 (lines 375–435): `Matrix.clusterLambda1`, `Matrix.clusterLambda2`,
    `Matrix.clusterBlockDiag`, `Matrix.clusterMatrix`, `Matrix.eigenvalues₀_clusterMatrix_eq`,
    `Matrix.clusterBlockDiag_eigen_gap`, orthonormal cluster off-diagonal bounds, and
    `Matrix.clusterContrastMatrix`.
  - Subsection 4.2 (lines 438–466): `Matrix.hilbertCholesky_100_props`,
    `Matrix.hilbertCholeskyFactor_singularValue_sq_eq_eigenvalues₀`,
    `Matrix.relLiLiPivotWeight`, `Matrix.relLiLiPivot`,
    `Matrix.posDef_eigenvalues₀_rel_sub_diag_le_of_relLiLiPivotWeight_le`, and
    `Matrix.spdRelativeContrastMatrix`.

-/

@[expose] public section

open scoped InnerProductSpace

namespace Papers.arxiv_2607_23187

open Matrix

/-! ### 1. Total Relative Eigenvalue Error -/

section TotalRelEigError

/-- Total relative eigenvalue error `∑ k, |λ_k(A) - λ_k(A_hat)| / ‖A‖₂` for real symmetric
matrices `A, A_hat`. -/
noncomputable def totalRelEigError {n : ℕ} (A A_hat : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (hA_hat : A_hat.IsHermitian) : ℝ :=
  (∑ k : Fin (Fintype.card (Fin n)), |hA.eigenvalues₀ k - hA_hat.eigenvalues₀ k|) /
    A.spectralNorm

/-- Definitional expansion of `Matrix.totalRelEigError`. -/
theorem totalRelEigError_def {n : ℕ} (A A_hat : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (hA_hat : A_hat.IsHermitian) :
    totalRelEigError A A_hat hA hA_hat =
      (∑ k : Fin (Fintype.card (Fin n)), |hA.eigenvalues₀ k - hA_hat.eigenvalues₀ k|) /
        A.spectralNorm := rfl

/-- `Matrix.totalRelEigError` is always nonnegative. -/
theorem totalRelEigError_nonneg {n : ℕ} (A A_hat : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (hA_hat : A_hat.IsHermitian) :
    0 ≤ totalRelEigError A A_hat hA hA_hat :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (spectralNorm_nonneg A)

/-- `Matrix.totalRelEigError` vanishes when the exact and approximate matrices coincide. -/
@[simp, grind =]
theorem totalRelEigError_self {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) :
    totalRelEigError A A hA hA = 0 := by
  simp [totalRelEigError_def]

/-- Entrywise sorted-eigenvalue error bound `|λ_k(A) - λ_k(A_hat)| ≤ δ` yields
`totalRelEigError A A_hat ≤ n * δ / ‖A‖₂` whenever `0 < A.spectralNorm`. -/
theorem totalRelEigError_le_of_eigenvalues₀_sub_le {n : ℕ}
    {A A_hat : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (hA_hat : A_hat.IsHermitian)
    (hAnorm : 0 < A.spectralNorm) {δ : ℝ}
    (hδ : ∀ k : Fin (Fintype.card (Fin n)), |hA.eigenvalues₀ k - hA_hat.eigenvalues₀ k| ≤ δ) :
    totalRelEigError A A_hat hA hA_hat ≤ (n : ℝ) * δ / A.spectralNorm := by
  rw [totalRelEigError_def]
  refine div_le_div_of_nonneg_right ?_ hAnorm.le
  calc
    ∑ k : Fin (Fintype.card (Fin n)), |hA.eigenvalues₀ k - hA_hat.eigenvalues₀ k|
        ≤ ∑ _k : Fin (Fintype.card (Fin n)), δ := Finset.sum_le_sum fun k _ ↦ hδ k
    _ = (n : ℝ) * δ := by simp [Finset.sum_const, nsmul_eq_mul]

/-- Bound on `Matrix.totalRelEigError` against a nonincreasing diagonal approximation `diagonal d`
from individual eigenvalue-vs-diagonal bounds when `0 < A.spectralNorm`. -/
theorem totalRelEigError_diag_le_of_sub_diag_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hAnorm : 0 < A.spectralNorm) {d : Fin n → ℝ} (hd : Antitone d)
    {δ : ℝ} (hδ : ∀ k : Fin n,
      |hA.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm k) - d k| ≤ δ) :
    totalRelEigError A (diagonal d) hA (isHermitian_diagonal_ofReal d) ≤
      (n : ℝ) * δ / A.spectralNorm := by
  refine totalRelEigError_le_of_eigenvalues₀_sub_le hA _ hAnorm fun k ↦ ?_
  rw [IsHermitian.eigenvalues₀_diagonal_of_antitone hd k]
  simpa using hδ (Fin.cast (Fintype.card_fin n) k)

end TotalRelEigError

/-! ### 2. Subsection 4.1: Clustered Eigenvalue Matrices -/

section ClusteredEigenvalues

/-- Clustered eigenvalues `λ₁^(k) = 1 + exp(-α (k + 1))` (0-indexed for `k : Fin 500`). -/
noncomputable def clusterLambda1 (α : ℝ) (k : Fin 500) : ℝ :=
  1 + Real.exp (-α * ((k.1 : ℝ) + 1))

/-- Definitional expansion of `Matrix.clusterLambda1`. -/
theorem clusterLambda1_def (α : ℝ) (k : Fin 500) :
    clusterLambda1 α k = 1 + Real.exp (-α * ((k.1 : ℝ) + 1)) := rfl

/-- Evaluation formula for `Matrix.clusterLambda1`. -/
@[simp, grind =]
theorem clusterLambda1_apply (α : ℝ) (k : Fin 500) :
    clusterLambda1 α k = 1 + Real.exp (-α * ((k.1 : ℝ) + 1)) := rfl

/-- Separated eigenvalues `λ₂^(k) = 2 + k / 499` in `[2, 3]` (0-indexed for `k : Fin 500`). -/
noncomputable def clusterLambda2 (k : Fin 500) : ℝ :=
  2 + (k.1 : ℝ) / 499

/-- Definitional expansion of `Matrix.clusterLambda2`. -/
theorem clusterLambda2_def (k : Fin 500) :
    clusterLambda2 k = 2 + (k.1 : ℝ) / 499 := rfl

/-- Evaluation formula for `Matrix.clusterLambda2`. -/
@[simp, grind =]
theorem clusterLambda2_apply (k : Fin 500) :
    clusterLambda2 k = 2 + (k.1 : ℝ) / 499 := rfl

/-- For `0 < α`, `Matrix.clusterLambda1 α` is strictly decreasing on `Fin 500`. -/
theorem clusterLambda1_strictAnti {α : ℝ} (hα : 0 < α) : StrictAnti (clusterLambda1 α) := by
  intro i j hij
  rw [clusterLambda1_apply, clusterLambda1_apply]
  have hij' : (i.1 : ℝ) < j.1 := Nat.cast_lt.mpr (Fin.lt_def.mp hij)
  have hexp : -α * ((j.1 : ℝ) + 1) < -α * ((i.1 : ℝ) + 1) := by nlinarith
  linarith [Real.exp_lt_exp.mpr hexp]

/-- For `0 ≤ α`, every `clusterLambda1 α k` lies in `(1, 1 + exp (-α)]`. -/
theorem clusterLambda1_mem_Ioc {α : ℝ} (hα : 0 ≤ α) (k : Fin 500) :
    clusterLambda1 α k ∈ Set.Ioc 1 (1 + Real.exp (-α)) := by
  rw [Set.mem_Ioc, clusterLambda1_apply]
  refine ⟨by linarith [Real.exp_pos (-α * ((k.1 : ℝ) + 1))], ?_⟩
  have hk : (1 : ℝ) ≤ (k.1 : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ k.1 from Nat.cast_nonneg _]
  have hle : -α * ((k.1 : ℝ) + 1) ≤ -α := by nlinarith
  linarith [Real.exp_le_exp.mpr hle]

/-- `Matrix.clusterLambda2` is strictly increasing on `Fin 500`. -/
theorem clusterLambda2_strictMono : StrictMono clusterLambda2 := by
  intro i j hij
  rw [clusterLambda2_apply, clusterLambda2_apply]
  have hij' : (i.1 : ℝ) < j.1 := Nat.cast_lt.mpr (Fin.lt_def.mp hij)
  linarith

/-- Every `clusterLambda2 k` lies in `[2, 3]`. -/
theorem clusterLambda2_mem_Icc (k : Fin 500) : clusterLambda2 k ∈ Set.Icc 2 3 := by
  rw [Set.mem_Icc, clusterLambda2_apply]
  have hk0 : (0 : ℝ) ≤ k.1 := Nat.cast_nonneg _
  have hk499 : (k.1 : ℝ) ≤ 499 := by exact_mod_cast Nat.le_of_lt_succ k.isLt
  constructor <;> linarith

/-- Block-diagonal eigenvalue matrix `Λ = blkdiag { diag(λ₁), diag(λ₂) }` on
`Fin 500 ⊕ Fin 500`. -/
noncomputable def clusterBlockDiag (α : ℝ) :
    Matrix (Fin 500 ⊕ Fin 500) (Fin 500 ⊕ Fin 500) ℝ :=
  fromBlocks (diagonal (clusterLambda1 α)) 0 0 (diagonal clusterLambda2)

/-- Definitional expansion of `Matrix.clusterBlockDiag`. -/
theorem clusterBlockDiag_def (α : ℝ) :
    clusterBlockDiag α =
      fromBlocks (diagonal (clusterLambda1 α)) 0 0 (diagonal clusterLambda2) := rfl

@[simp, grind =]
theorem clusterBlockDiag_apply_inl_inl (α : ℝ) (i j : Fin 500) :
    clusterBlockDiag α (Sum.inl i) (Sum.inl j) = if i = j then clusterLambda1 α i else 0 := by
  simp [clusterBlockDiag_def, diagonal_apply]

@[simp, grind =]
theorem clusterBlockDiag_apply_inl_inr (α : ℝ) (i j : Fin 500) :
    clusterBlockDiag α (Sum.inl i) (Sum.inr j) = 0 := by
  simp [clusterBlockDiag_def]

@[simp, grind =]
theorem clusterBlockDiag_apply_inr_inl (α : ℝ) (i j : Fin 500) :
    clusterBlockDiag α (Sum.inr i) (Sum.inl j) = 0 := by
  simp [clusterBlockDiag_def]

@[simp, grind =]
theorem clusterBlockDiag_apply_inr_inr (α : ℝ) (i j : Fin 500) :
    clusterBlockDiag α (Sum.inr i) (Sum.inr j) = if i = j then clusterLambda2 i else 0 := by
  simp [clusterBlockDiag_def, diagonal_apply]

/-- `Matrix.clusterBlockDiag α` is symmetric. -/
theorem isSymm_clusterBlockDiag (α : ℝ) : (clusterBlockDiag α).IsSymm := by
  rw [clusterBlockDiag_def, IsSymm, fromBlocks_transpose, transpose_zero, diagonal_transpose,
    diagonal_transpose]

/-- `Matrix.clusterBlockDiag α` is Hermitian. -/
theorem isHermitian_clusterBlockDiag (α : ℝ) : (clusterBlockDiag α).IsHermitian :=
  isHermitian_iff_isSymm.mpr (isSymm_clusterBlockDiag α)

/-- Spectral gap between the cluster `Λ₁` and the separated block `Λ₂` for `0 < α`:
`0 < 1 - exp (-α) ≤ clusterLambda2 j - clusterLambda1 α i`. -/
theorem clusterBlockDiag_eigen_gap {α : ℝ} (hα : 0 < α) (i j : Fin 500) :
    0 < 1 - Real.exp (-α) ∧ 1 - Real.exp (-α) ≤ clusterLambda2 j - clusterLambda1 α i := by
  have h1 := clusterLambda1_mem_Ioc hα.le i
  have h2 := clusterLambda2_mem_Icc j
  have hexp : Real.exp (-α) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα)
  exact ⟨sub_pos.mpr hexp, by linarith [h1.2, h2.1]⟩

/-- Quantitative spectral gap at `α = 1`: `1 / 2 < 1 - exp (-1)` and
`1 / 2 < clusterLambda2 j - clusterLambda1 1 i`. -/
theorem clusterBlockDiag_eigen_gap_one (i j : Fin 500) :
    (1 / 2 : ℝ) < 1 - Real.exp (-1) ∧ (1 / 2 : ℝ) < clusterLambda2 j - clusterLambda1 1 i := by
  have he2 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hexp_lt : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
    exact inv_strictAnti₀ (by norm_num) he2
  have hgap := (clusterBlockDiag_eigen_gap zero_lt_one i j).2
  exact ⟨by linarith, by linarith⟩

/-- Conjugated clustered-eigenvalue test matrix `A = V * Λ * Vᵀ` of size `1000 × 1000`. -/
noncomputable def clusterMatrix (α : ℝ) (V : orthogonalGroup (Fin 1000) ℝ) :
    Matrix (Fin 1000) (Fin 1000) ℝ :=
  (V : Matrix (Fin 1000) (Fin 1000) ℝ) *
    (clusterBlockDiag α).reindex finSumFinEquiv finSumFinEquiv *
    (V : Matrix (Fin 1000) (Fin 1000) ℝ)ᵀ

/-- Definitional expansion of `Matrix.clusterMatrix`. -/
theorem clusterMatrix_def (α : ℝ) (V : orthogonalGroup (Fin 1000) ℝ) :
    clusterMatrix α V =
      (V : Matrix (Fin 1000) (Fin 1000) ℝ) *
        (clusterBlockDiag α).reindex finSumFinEquiv finSumFinEquiv *
        (V : Matrix (Fin 1000) (Fin 1000) ℝ)ᵀ := rfl

/-- `Matrix.clusterMatrix α V` is symmetric. -/
theorem isSymm_clusterMatrix (α : ℝ) (V : orthogonalGroup (Fin 1000) ℝ) :
    (clusterMatrix α V).IsSymm := by
  rw [clusterMatrix_def, IsSymm, transpose_mul, transpose_mul, transpose_transpose,
    Matrix.mul_assoc, ((isSymm_clusterBlockDiag α).reindex finSumFinEquiv).eq]

/-- `Matrix.clusterMatrix α V` is Hermitian. -/
theorem isHermitian_clusterMatrix (α : ℝ) (V : orthogonalGroup (Fin 1000) ℝ) :
    (clusterMatrix α V).IsHermitian :=
  isHermitian_iff_isSymm.mpr (isSymm_clusterMatrix α V)

/-- Sorted eigenvalues of `Matrix.clusterMatrix α V` coincide with those of
`Matrix.clusterBlockDiag α`, independent of the orthogonal matrix `V`. -/
theorem eigenvalues₀_clusterMatrix_eq (α : ℝ) (V : orthogonalGroup (Fin 1000) ℝ)
    (hM : (clusterMatrix α V).IsHermitian) (hD : (clusterBlockDiag α).IsHermitian)
    (k : Fin (Fintype.card (Fin 1000))) :
    hM.eigenvalues₀ k =
      hD.eigenvalues₀ (Fin.cast (Fintype.card_congr finSumFinEquiv).symm k) := by
  set B := (clusterBlockDiag α).reindex finSumFinEquiv finSumFinEquiv
  have hB : B.IsHermitian := hD.reindex finSumFinEquiv
  set U := (V : Matrix (Fin 1000) (Fin 1000) ℝ)ᵀ
  have hU : Uᴴ * U = 1 := by
    simpa [U, conjTranspose_eq_transpose_of_trivial] using
      (mem_orthogonalGroup_iff (Fin 1000) ℝ).mp V.2
  have hconj : clusterMatrix α V = Uᴴ * B * U := by
    simp [clusterMatrix_def, B, U, conjTranspose_eq_transpose_of_trivial]
  rw [IsHermitian.eigenvalues₀_congr hconj hM (isHermitian_conjTranspose_mul_mul U hB),
    hB.eigenvalues₀_conjTranspose_mul_mul_of_unitary hU k]
  exact hD.eigenvalues₀_reindex finSumFinEquiv k

/-- Any two orthogonal matrices produce identical sorted eigenvalues for `Matrix.clusterMatrix`. -/
theorem eigenvalues₀_clusterMatrix_eq_of_orthogonal (α : ℝ)
    (V₁ V₂ : orthogonalGroup (Fin 1000) ℝ) :
    (isHermitian_clusterMatrix α V₁).eigenvalues₀ =
      (isHermitian_clusterMatrix α V₂).eigenvalues₀ := by
  funext k
  rw [eigenvalues₀_clusterMatrix_eq α V₁ _ (isHermitian_clusterBlockDiag α) k,
    eigenvalues₀_clusterMatrix_eq α V₂ _ (isHermitian_clusterBlockDiag α) k]

/-- Algebraic expansion of a nearly scalar cluster under orthonormal compression `V₁`
(`V₁ᵀ * V₁ = 1`): `V₁ᵀ * (lam • 1 + ε • D) * V₁ = lam • 1 + ε • (V₁ᵀ * D * V₁)`. -/
theorem transpose_mul_smul_one_add_smul_mul {m r : ℕ} {V₁ : Matrix (Fin m) (Fin r) ℝ}
    (hV₁ : V₁ᵀ * V₁ = 1) (D : Matrix (Fin m) (Fin m) ℝ) (lam ε : ℝ) :
    V₁ᵀ * (lam • (1 : Matrix (Fin m) (Fin m) ℝ) + ε • D) * V₁ =
      lam • (1 : Matrix (Fin r) (Fin r) ℝ) + ε • (V₁ᵀ * D * V₁) := by
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hV₁,
    Matrix.mul_smul, Matrix.smul_mul]

section ClusterOffDiagNorm

open scoped Matrix.Norms.L2Operator

/-- Off-diagonal entry bound for a nearly scalar cluster compressed by `V₁` (`V₁ᵀ * V₁ = 1`):
`|(V₁ᵀ * (lam • 1 + ε • D) * V₁) i j| ≤ |ε| * D.spectralNorm` whenever `i ≠ j`. -/
theorem abs_apply_transpose_mul_smul_one_add_smul_mul_of_ne {m r : ℕ}
    {V₁ : Matrix (Fin m) (Fin r) ℝ} (hV₁ : V₁ᵀ * V₁ = 1) (D : Matrix (Fin m) (Fin m) ℝ)
    (lam ε : ℝ) {i j : Fin r} (hij : i ≠ j) :
    |(V₁ᵀ * (lam • (1 : Matrix (Fin m) (Fin m) ℝ) + ε • D) * V₁) i j| ≤
      |ε| * D.spectralNorm := by
  have hV₁_orth : V₁.IsOrthonormalCols := isOrthonormalCols_iff.mpr hV₁
  rw [transpose_mul_smul_one_add_smul_mul hV₁]
  simp only [Matrix.add_apply, Matrix.smul_apply, one_apply_ne hij, smul_eq_mul, mul_zero,
    zero_add, abs_mul]
  have hentry : |(V₁ᵀ * D * V₁) i j| ≤ (V₁ᵀ * D * V₁).spectralNorm := by
    rw [spectralNorm_eq_l2OpNorm]
    simpa only [Real.norm_eq_abs] using norm_apply_le_l2_opNorm (V₁ᵀ * D * V₁) i j
  exact mul_le_mul_of_nonneg_left
    (hentry.trans (spectralNorm_transpose_mul_mul_le hV₁_orth hV₁_orth D)) (abs_nonneg ε)

/-- When `D.spectralNorm ≤ 1` and `i ≠ j`, every off-diagonal entry of
`V₁ᵀ * (lam • 1 + ε • D) * V₁` has magnitude at most `|ε|`. -/
theorem abs_apply_transpose_mul_smul_one_add_smul_mul_le_of_spectralNorm_le_one {m r : ℕ}
    {V₁ : Matrix (Fin m) (Fin r) ℝ} (hV₁ : V₁ᵀ * V₁ = 1) (D : Matrix (Fin m) (Fin m) ℝ)
    (hD : D.spectralNorm ≤ 1) (lam ε : ℝ) {i j : Fin r} (hij : i ≠ j) :
    |(V₁ᵀ * (lam • (1 : Matrix (Fin m) (Fin m) ℝ) + ε • D) * V₁) i j| ≤ |ε| :=
  (abs_apply_transpose_mul_smul_one_add_smul_mul_of_ne hV₁ D lam ε hij).trans
    (mul_le_of_le_one_right (abs_nonneg ε) hD)

end ClusterOffDiagNorm

/-- Concrete `4 × 4` cluster-vs-separated preconditioned matrix contrast: top-left tight cluster
`[[1, 10^(-8)], [10^(-8), 1 + 10^(-10)]]`, bottom-right separated block
`[[2, 10^(-6)], [10^(-6), 3]]`, and inter-cluster `10^(-6)` coupling at `(0, 2)` and `(2, 0)`. -/
noncomputable def clusterContrastMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j : Fin 4 ↦
    match i.1, j.1 with
    | 0, 0 => 1
    | 0, 1 => (10 : ℝ) ^ (-8 : ℤ)
    | 1, 0 => (10 : ℝ) ^ (-8 : ℤ)
    | 1, 1 => 1 + (10 : ℝ) ^ (-10 : ℤ)
    | 0, 2 => (10 : ℝ) ^ (-6 : ℤ)
    | 2, 0 => (10 : ℝ) ^ (-6 : ℤ)
    | 2, 2 => 2
    | 2, 3 => (10 : ℝ) ^ (-6 : ℤ)
    | 3, 2 => (10 : ℝ) ^ (-6 : ℤ)
    | 3, 3 => 3
    | _, _ => 0

/-- Definitional expansion of `Matrix.clusterContrastMatrix`. -/
theorem clusterContrastMatrix_def :
    clusterContrastMatrix =
      Matrix.of fun i j : Fin 4 ↦
        match i.1, j.1 with
        | 0, 0 => 1
        | 0, 1 => (10 : ℝ) ^ (-8 : ℤ)
        | 1, 0 => (10 : ℝ) ^ (-8 : ℤ)
        | 1, 1 => 1 + (10 : ℝ) ^ (-10 : ℤ)
        | 0, 2 => (10 : ℝ) ^ (-6 : ℤ)
        | 2, 0 => (10 : ℝ) ^ (-6 : ℤ)
        | 2, 2 => 2
        | 2, 3 => (10 : ℝ) ^ (-6 : ℤ)
        | 3, 2 => (10 : ℝ) ^ (-6 : ℤ)
        | 3, 3 => 3
        | _, _ => 0 := rfl

/-- `Matrix.clusterContrastMatrix` is symmetric. -/
theorem isSymm_clusterContrastMatrix : clusterContrastMatrix.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private lemma finFour_pair_sat_of_lt (w : Fin 4 → Fin 4 → ℝ) (P : Fin 4 × Fin 4 → Prop)
    (a : Fin 4 × Fin 4) {p : Fin 4 × Fin 4} (hp_ne : p.1 ≠ p.2) (hmax : w a.1 a.2 ≤ w p.1 p.2)
    (hlt : ∀ r c : Fin 4, r ≠ c → ¬ P (r, c) → w r c < w a.1 a.2) :
    P p := by
  by_contra hpP
  exact absurd (hmax.trans_lt (hlt p.1 p.2 hp_ne hpP)) (lt_irrefl _)

private lemma liLiPivotWeight_lt_of_unit_gap {x a b : ℝ} (hgap : |a - b| = 1) (hx : 0 < x)
    {B : ℝ} (hB : x ^ 2 ≤ B) :
    2 * |x| ^ 2 / (|a - b| + Real.sqrt (|a - b| ^ 2 + 4 * |x| ^ 2)) < B := by
  rw [hgap, abs_of_pos hx]
  have hsqrt : 1 < Real.sqrt (1 ^ 2 + 4 * x ^ 2) :=
    Real.lt_sqrt_of_sq_lt (by nlinarith)
  have hden : 2 < 1 + Real.sqrt (1 ^ 2 + 4 * x ^ 2) := by linarith
  calc
    2 * x ^ 2 / (1 + Real.sqrt (1 ^ 2 + 4 * x ^ 2))
        < 2 * x ^ 2 / 2 := div_lt_div_of_pos_left (by positivity) (by norm_num) hden
    _ = x ^ 2 := by ring
    _ ≤ B := hB

/-- Pivot-selection contrast on `clusterContrastMatrix`: `classicalGreedyPivot` selects an entry
of magnitude `10^(-6)` (in `A₂₂` or `A₁₂`/`A₂₁`, avoiding `A₁₁`), whereas `liLiPivot` selects
`(0, 1)` or `(1, 0)` inside the tight cluster `A₁₁`. -/
theorem clusterContrastMatrix_classical_vs_perturbation :
    let A := clusterContrastMatrix
    let p := classicalGreedyPivot (by decide) A
    let q := liLiPivot (by decide) A
    |A p.1 p.2| = (10 : ℝ) ^ (-6 : ℤ) ∧
    (p = (0, 2) ∨ p = (2, 0) ∨ p = (2, 3) ∨ p = (3, 2)) ∧
    p ≠ (0, 1) ∧ p ≠ (1, 0) ∧
    (9 : ℝ) * (10 : ℝ) ^ (-9 : ℤ) < liLiPivotWeight A 0 1 ∧
    liLiPivotWeight A 0 2 < (10 : ℝ) ^ (-12 : ℤ) ∧
    liLiPivotWeight A 2 3 < (10 : ℝ) ^ (-12 : ℤ) ∧
    (q = (0, 1) ∨ q = (1, 0)) := by
  intro A p q
  have hA01 : |A 0 1| = (10 : ℝ) ^ (-8 : ℤ) := by
    rw [show A 0 1 = (10 : ℝ) ^ (-8 : ℤ) from rfl, abs_of_pos (by norm_num)]
  have hA02 : |A 0 2| = (10 : ℝ) ^ (-6 : ℤ) := by
    rw [show A 0 2 = (10 : ℝ) ^ (-6 : ℤ) from rfl, abs_of_pos (by norm_num)]
  have hp_cases : p = (0, 2) ∨ p = (2, 0) ∨ p = (2, 3) ∨ p = (3, 2) := by
    refine finFour_pair_sat_of_lt (fun r c ↦ |A r c|)
      (fun x ↦ x = (0, 2) ∨ x = (2, 0) ∨ x = (2, 3) ∨ x = (3, 2)) (0, 2)
      (classicalGreedyPivot_ne (by decide) A)
      (abs_le_classicalGreedyPivot (by decide) A (i := 0) (j := 2) (by decide))
      fun r c hrc hnot ↦ ?_
    rw [hA02]
    fin_cases r <;> fin_cases c
    all_goals
      try exact absurd rfl hrc
      try (exfalso; apply hnot; dsimp only; simp; done)
    all_goals
      change |clusterContrastMatrix _ _| < (10 : ℝ) ^ (-6 : ℤ)
      simp only [clusterContrastMatrix_def, of_apply]
      norm_num
  have hp_val : |A p.1 p.2| = (10 : ℝ) ^ (-6 : ℤ) := by
    rcases hp_cases with h | h | h | h <;> rw [h] <;> dsimp only <;>
      change |clusterContrastMatrix _ _| = (10 : ℝ) ^ (-6 : ℤ) <;>
      simp only [clusterContrastMatrix_def, of_apply] <;> norm_num
  have hp_ne01 : p ≠ (0, 1) := fun h ↦ by
    rw [h] at hp_val
    norm_num [A, clusterContrastMatrix_def] at hp_val
  have hp_ne10 : p ≠ (1, 0) := fun h ↦ by
    rw [h] at hp_val
    norm_num [A, clusterContrastMatrix_def] at hp_val
  have hW01_gt : (9 : ℝ) * (10 : ℝ) ^ (-9 : ℤ) < liLiPivotWeight A 0 1 := by
    have hdiff : |A 0 0 - A 1 1| = (10 : ℝ) ^ (-10 : ℤ) := by
      change |(1 : ℝ) - (1 + (10 : ℝ) ^ (-10 : ℤ))| = _
      norm_num
    have hsqrt : 19 * (10 : ℝ) ^ (-9 : ℤ) <
        Real.sqrt (((10 : ℝ) ^ (-10 : ℤ)) ^ 2 + 4 * ((10 : ℝ) ^ (-8 : ℤ)) ^ 2) :=
      Real.lt_sqrt_of_sq_lt (by norm_num)
    rw [liLiPivotWeight_eq_sqrt_sub_div, hdiff, hA01]
    calc
      (9 : ℝ) * (10 : ℝ) ^ (-9 : ℤ)
          < (19 * (10 : ℝ) ^ (-9 : ℤ) - (10 : ℝ) ^ (-10 : ℤ)) / 2 := by norm_num
      _ < (Real.sqrt (((10 : ℝ) ^ (-10 : ℤ)) ^ 2 + 4 * ((10 : ℝ) ^ (-8 : ℤ)) ^ 2) -
            (10 : ℝ) ^ (-10 : ℤ)) / 2 :=
          div_lt_div_of_pos_right (sub_lt_sub_right hsqrt _) (by norm_num)
  have hW02_lt : liLiPivotWeight A 0 2 < (10 : ℝ) ^ (-12 : ℤ) := by
    rw [liLiPivotWeight_def]
    exact liLiPivotWeight_lt_of_unit_gap (by change |(1 : ℝ) - 2| = 1; norm_num)
      (by change (0 : ℝ) < (10 : ℝ) ^ (-6 : ℤ); norm_num)
      (by change ((10 : ℝ) ^ (-6 : ℤ)) ^ 2 ≤ _; norm_num)
  have hW23_lt : liLiPivotWeight A 2 3 < (10 : ℝ) ^ (-12 : ℤ) := by
    rw [liLiPivotWeight_def]
    exact liLiPivotWeight_lt_of_unit_gap (by change |(2 : ℝ) - 3| = 1; norm_num)
      (by change (0 : ℝ) < (10 : ℝ) ^ (-6 : ℤ); norm_num)
      (by change ((10 : ℝ) ^ (-6 : ℤ)) ^ 2 ≤ _; norm_num)
  have hW20_lt : liLiPivotWeight A 2 0 < (10 : ℝ) ^ (-12 : ℤ) := by
    rwa [liLiPivotWeight_comm isSymm_clusterContrastMatrix 2 0]
  have hW32_lt : liLiPivotWeight A 3 2 < (10 : ℝ) ^ (-12 : ℤ) := by
    rwa [liLiPivotWeight_comm isSymm_clusterContrastMatrix 3 2]
  have hW01_pos : (10 : ℝ) ^ (-12 : ℤ) < liLiPivotWeight A 0 1 :=
    lt_trans (by norm_num) hW01_gt
  have hq_cases : q = (0, 1) ∨ q = (1, 0) := by
    refine finFour_pair_sat_of_lt (liLiPivotWeight A) (fun x ↦ x = (0, 1) ∨ x = (1, 0)) (0, 1)
      (liLiPivot_ne (by decide) A)
      (le_liLiPivotWeight_liLiPivot (by decide) A (i := 0) (j := 1) (by decide))
      fun r c hrc hnot ↦ ?_
    fin_cases r <;> fin_cases c
    all_goals
      try exact absurd rfl hrc
      try (exfalso; apply hnot; dsimp only; simp; done)
      try (rw [liLiPivotWeight_of_eq_zero rfl]; exact lt_trans (by norm_num) hW01_gt)
    · exact hW02_lt.trans hW01_pos
    · exact hW20_lt.trans hW01_pos
    · exact hW23_lt.trans hW01_pos
    · exact hW32_lt.trans hW01_pos
  exact ⟨hp_val, hp_cases, hp_ne01, hp_ne10, hW01_gt, hW02_lt, hW23_lt, hq_cases⟩

end ClusteredEigenvalues

/-! ### 3. Subsection 4.2: Hilbert Matrices, Erratum Witness, and Modified SPD Pivoting -/

section HilbertAndModifiedPivoting

/-- Properties of the `100 × 100` Hilbert matrix and its closed-form Cholesky factor:
`C₁₀₀ * C₁₀₀ᵀ = H₁₀₀`, `H₁₀₀` is positive definite, and `(H₁₀₀)_{0,0} / (H₁₀₀)_{99,99} = 199`. -/
theorem hilbertCholesky_100_props :
    hilbertCholeskyFactor 100 * (hilbertCholeskyFactor 100)ᵀ = hilbertMatrix ℝ 100 ∧
      (hilbertMatrix ℝ 100).PosDef ∧
      hilbertMatrix ℝ 100 ⟨0, by decide⟩ ⟨0, by decide⟩ /
          hilbertMatrix ℝ 100 ⟨99, by decide⟩ ⟨99, by decide⟩ = 199 := by
  refine ⟨hilbertCholeskyFactor_mul_transpose 100, posDef_hilbertMatrix 100, ?_⟩
  simpa using (hilbertMatrix_diag_ratio (n := 100) (by omega)).trans (by norm_num)

/-- General Cholesky singular-value identity: whenever `C * Cᵀ = H` and `hH : H.IsHermitian`,
the squared `k`-th singular value of `C` equals the `k`-th sorted eigenvalue of `H`. -/
theorem singularValue_sq_eq_eigenvalues₀_of_mul_transpose {n : ℕ}
    {C H : Matrix (Fin n) (Fin n) ℝ} (hCH : C * Cᵀ = H) (hH : H.IsHermitian) (k : Fin n) :
    C.singularValue k.1 ^ 2 = hH.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm k) := by
  have hgram : LinearMap.adjoint Cᵀ.toEuclideanLin ∘ₗ Cᵀ.toEuclideanLin = H.toEuclideanLin := by
    have hconj : (Cᵀ)ᴴ = C := by ext i j; simp [conjTranspose_apply]
    rw [← toEuclideanLin_conjTranspose_eq_adjoint, hconj, ← hCH]
    ext x i
    simp [toEuclideanLin, toLpLin_apply, Matrix.mulVec_mulVec]
  let e₀ := (isSymmetric_toEuclideanLin_iff.mpr hH).eigenvectorBasis
    (finrank_euclideanSpace (𝕜 := ℝ) (ι := Fin n))
  let e : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
    e₀.reindex (finCongr (Fintype.card_fin n))
  let μ : Fin n → ℝ := fun r ↦ hH.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm r)
  have hμ : Antitone μ := fun a b hab ↦
    hH.eigenvalues₀_antitone (by simpa only [Fin.le_def, Fin.val_cast] using hab)
  have he : ∀ r : Fin n,
      (LinearMap.adjoint Cᵀ.toEuclideanLin ∘ₗ Cᵀ.toEuclideanLin) (e r) = μ r • e r := by
    intro r
    rw [hgram]
    simp [e, μ, e₀, IsHermitian.eigenvalues₀]
  rw [← singularValue_transpose C k.1, singularValue_def]
  exact Cᵀ.toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis e hμ he k

/-- Exact singular-value-squared identity for the closed-form Hilbert Cholesky factor:
`σ_k(C_n)^2 = λ_k(H_n)` for every `n : ℕ` and `k : Fin n`. -/
theorem hilbertCholeskyFactor_singularValue_sq_eq_eigenvalues₀ (n : ℕ) (k : Fin n) :
    (hilbertCholeskyFactor n).singularValue k.1 ^ 2 =
      (isHermitian_iff_isSymm.mpr (isSymm_hilbertMatrix (K := ℝ) n)).eigenvalues₀
        (Fin.cast (Fintype.card_fin n).symm k) :=
  singularValue_sq_eq_eigenvalues₀_of_mul_transpose (hilbertCholeskyFactor_mul_transpose n) _ k

/-- **Source erratum witness** (`main.tex` line 440): for every `n ≥ 2`, the ratio of the largest
to smallest diagonal entry of the `n × n` Hilbert matrix strictly exceeds `n` (it is `2n - 1`). -/
theorem erratum_hilbert_diag_ratio_gt {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) <
      hilbertMatrix ℝ n ⟨0, by omega⟩ ⟨0, by omega⟩ /
        hilbertMatrix ℝ n ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ := by
  rw [hilbertMatrix_diag_ratio (by omega)]
  have hn2 : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn
  linarith

/-- Explicit `n = 2` erratum witness: `(H_2)_{0,0} / (H_2)_{1,1} = 3 > 2`. -/
theorem erratum_hilbert_diag_ratio_fin_two :
    hilbertMatrix ℝ 2 ⟨0, by decide⟩ ⟨0, by decide⟩ /
        hilbertMatrix ℝ 2 ⟨1, by decide⟩ ⟨1, by decide⟩ = 3 ∧
      (2 : ℝ) <
        hilbertMatrix ℝ 2 ⟨0, by decide⟩ ⟨0, by decide⟩ /
          hilbertMatrix ℝ 2 ⟨1, by decide⟩ ⟨1, by decide⟩ := by
  have h := hilbertMatrix_diag_ratio (n := 2) (by omega)
  have h3 : hilbertMatrix ℝ 2 ⟨0, by decide⟩ ⟨0, by decide⟩ /
      hilbertMatrix ℝ 2 ⟨1, by decide⟩ ⟨1, by decide⟩ = 3 := by
    simpa using h.trans (by norm_num)
  exact ⟨h3, by linarith⟩

/-- Explicit `n = 100` erratum witness: `(H_100)_{0,0} / (H_100)_{99,99} = 199 > 100`. -/
theorem erratum_hilbert_diag_ratio_100 :
    hilbertMatrix ℝ 100 ⟨0, by decide⟩ ⟨0, by decide⟩ /
        hilbertMatrix ℝ 100 ⟨99, by decide⟩ ⟨99, by decide⟩ = 199 ∧
      (100 : ℝ) <
        hilbertMatrix ℝ 100 ⟨0, by decide⟩ ⟨0, by decide⟩ /
          hilbertMatrix ℝ 100 ⟨99, by decide⟩ ⟨99, by decide⟩ := by
  have h := hilbertMatrix_diag_ratio (n := 100) (by omega)
  have h199 : hilbertMatrix ℝ 100 ⟨0, by decide⟩ ⟨0, by decide⟩ /
      hilbertMatrix ℝ 100 ⟨99, by decide⟩ ⟨99, by decide⟩ = 199 := by
    simpa using h.trans (by norm_num)
  exact ⟨h199, by linarith⟩

/-- **Repaired sharp diagonal-ratio bound** for `H_n`: every pair of diagonal entries of
`hilbertMatrix ℝ n` satisfies `(H_n)_{i,i} / (H_n)_{j,j} ≤ 2n - 1` (with equality at
`(i, j) = (0, n - 1)` by `Matrix.hilbertMatrix_diag_ratio`). -/
theorem hilbertMatrix_diag_div_diag_le {n : ℕ} (i j : Fin n) :
    hilbertMatrix ℝ n i i / hilbertMatrix ℝ n j j ≤ 2 * (n : ℝ) - 1 := by
  simp only [hilbertMatrix_apply]
  have hi_ge : (1 : ℝ) ≤ (i.1 : ℝ) + (i.1 : ℝ) + 1 := by
    linarith [show (0 : ℝ) ≤ i.1 from Nat.cast_nonneg _]
  have hj_le : (j.1 : ℝ) + (j.1 : ℝ) + 1 ≤ 2 * (n : ℝ) - 1 := by
    have hj : (j.1 : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
    linarith
  rw [div_eq_mul_inv, inv_inv, mul_comm, ← div_eq_mul_inv]
  calc
    ((j.1 : ℝ) + (j.1 : ℝ) + 1) / ((i.1 : ℝ) + (i.1 : ℝ) + 1)
        ≤ ((j.1 : ℝ) + (j.1 : ℝ) + 1) / 1 :=
          div_le_div_of_nonneg_left (by linarith [show (0 : ℝ) ≤ j.1 from Nat.cast_nonneg _])
            zero_lt_one hi_ge
    _ = (j.1 : ℝ) + (j.1 : ℝ) + 1 := div_one _
    _ ≤ 2 * (n : ℝ) - 1 := hj_le

/-! #### Modified SPD Pivoting Weight `L_hat_{ij}(A)` and Relative Accuracy -/

/-- Relative perturbation-inspired pivot weight
`\widehat{L}_{ij}(A) = (1 / a_{ii} + 1 / a_{jj}) * L_{ij}(A)` for symmetric positive definite
matrices. -/
noncomputable def relLiLiPivotWeight {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) : ℝ :=
  (1 / A i i + 1 / A j j) * liLiPivotWeight A i j

/-- Definitional expansion of `Matrix.relLiLiPivotWeight`. -/
theorem relLiLiPivotWeight_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    relLiLiPivotWeight A i j = (1 / A i i + 1 / A j j) * liLiPivotWeight A i j := rfl

/-- `Matrix.relLiLiPivotWeight` is nonnegative when `A` is positive semidefinite. -/
theorem relLiLiPivotWeight_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    (i j : Fin n) : 0 ≤ relLiLiPivotWeight A i j := by
  rw [relLiLiPivotWeight_def]
  exact mul_nonneg
    (add_nonneg (div_nonneg zero_le_one hA.diag_nonneg) (div_nonneg zero_le_one hA.diag_nonneg))
    (liLiPivotWeight_nonneg A i j)

/-- Symmetry of `Matrix.relLiLiPivotWeight` in its indices when `A` is symmetric. -/
theorem relLiLiPivotWeight_comm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (i j : Fin n) : relLiLiPivotWeight A i j = relLiLiPivotWeight A j i := by
  rw [relLiLiPivotWeight_def, relLiLiPivotWeight_def, add_comm (1 / A i i),
    liLiPivotWeight_comm hA i j]

/-- On the diagonal `i = j` with `0 < A i i`, `Matrix.relLiLiPivotWeight A i i = 2`. -/
@[simp, grind =]
theorem relLiLiPivotWeight_diag {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {i : Fin n}
    (hii : 0 < A i i) : relLiLiPivotWeight A i i = 2 := by
  rw [relLiLiPivotWeight_def, liLiPivotWeight_diag, abs_of_pos hii]
  field_simp [hii.ne']
  ring

/-- `Matrix.relLiLiPivotWeight A i j` vanishes whenever `A i j = 0`. -/
@[simp, grind =]
theorem relLiLiPivotWeight_of_eq_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {i j : Fin n}
    (h : A i j = 0) : relLiLiPivotWeight A i j = 0 := by
  simp [relLiLiPivotWeight_def, h]

/-- For a positive definite matrix `A`, `relLiLiPivotWeight A i j = 0 ↔ A i j = 0`. -/
@[simp, grind =]
theorem relLiLiPivotWeight_eq_zero_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (i j : Fin n) : relLiLiPivotWeight A i j = 0 ↔ A i j = 0 := by
  have hpos : 0 < 1 / A i i + 1 / A j j :=
    add_pos (div_pos zero_lt_one hA.diag_pos) (div_pos zero_lt_one hA.diag_pos)
  rw [relLiLiPivotWeight_def, mul_eq_zero, or_iff_right hpos.ne', liLiPivotWeight_eq_zero_iff]

/-- Relative perturbation-inspired pivot selector choosing an off-diagonal pair `(i, j)`
maximizing `relLiLiPivotWeight A i j`. -/
noncomputable def relLiLiPivot {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) :
    Fin n × Fin n :=
  (Finset.exists_max_image (offDiagPairs n) (fun p ↦ relLiLiPivotWeight A p.1 p.2)
    (offDiagPairs_nonempty hn)).choose

/-- The pivot chosen by `Matrix.relLiLiPivot` lies in `offDiagPairs n`. -/
theorem relLiLiPivot_mem {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) :
    relLiLiPivot hn A ∈ offDiagPairs n :=
  (Finset.exists_max_image (offDiagPairs n) (fun p ↦ relLiLiPivotWeight A p.1 p.2)
    (offDiagPairs_nonempty hn)).choose_spec.1

/-- The two indices of `Matrix.relLiLiPivot hn A` are distinct. -/
theorem relLiLiPivot_ne {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) :
    (relLiLiPivot hn A).1 ≠ (relLiLiPivot hn A).2 :=
  mem_offDiagPairs.mp (relLiLiPivot_mem hn A)

/-- Maximality of `Matrix.relLiLiPivot`: every off-diagonal pair has `relLiLiPivotWeight` at most
that of `relLiLiPivot hn A`. -/
theorem le_relLiLiPivotWeight_relLiLiPivot {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    {i j : Fin n} (hij : i ≠ j) :
    relLiLiPivotWeight A i j ≤
      relLiLiPivotWeight A (relLiLiPivot hn A).1 (relLiLiPivot hn A).2 :=
  (Finset.exists_max_image (offDiagPairs n) (fun p ↦ relLiLiPivotWeight A p.1 p.2)
    (offDiagPairs_nonempty hn)).choose_spec.2 (i, j) (mem_offDiagPairs.mpr hij)

/-- If the `relLiLiPivot` weight is at most `ε`, then `relLiLiPivotWeight A i j ≤ ε` for every
`i ≠ j`. -/
theorem relLiLiPivotWeight_le_of_relLiLiPivot_le {n : ℕ} {hn : 2 ≤ n}
    {A : Matrix (Fin n) (Fin n) ℝ} {ε : ℝ}
    (h : relLiLiPivotWeight A (relLiLiPivot hn A).1 (relLiLiPivot hn A).2 ≤ ε)
    {i j : Fin n} (hij : i ≠ j) : relLiLiPivotWeight A i j ≤ ε :=
  (le_relLiLiPivotWeight_relLiLiPivot hn A hij).trans h

/-- Normalized off-diagonal bound: for a positive definite matrix `A`, if
`relLiLiPivotWeight A i j ≤ ε`, then `(A i j) ^ 2 / (A i i * A j j) ≤ ε + ε ^ 2 / 4`. -/
theorem abs_sq_div_diag_mul_le_of_relLiLiPivotWeight_le {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) {i j : Fin n} {ε : ℝ}
    (h : relLiLiPivotWeight A i j ≤ ε) :
    (A i j) ^ 2 / (A i i * A j j) ≤ ε + ε ^ 2 / 4 := by
  have ha : 0 < A i i := hA.diag_pos
  have hb : 0 < A j j := hA.diag_pos
  have hab : 0 < A i i + A j j := add_pos ha hb
  have hab_prod : 0 < A i i * A j j := mul_pos ha hb
  have hε : 0 ≤ ε := (relLiLiPivotWeight_nonneg hA.posSemidef i j).trans h
  have hsum_eq : 1 / A i i + 1 / A j j = (A i i + A j j) / (A i i * A j j) := by
    field_simp [ha.ne', hb.ne']
    ring
  rw [relLiLiPivotWeight_def, hsum_eq, div_mul_eq_mul_div, div_le_iff₀ hab_prod] at h
  have hL : liLiPivotWeight A i j ≤ ε * (A i i * A j j) / (A i i + A j j) :=
    (le_div_iff₀ hab).mpr (by linarith)
  have hsq := abs_sq_le_of_liLiPivotWeight_le hL
  rw [sq_abs] at hsq
  have hdiv : (A i j) ^ 2 / (A i i * A j j) ≤
      ε * (|A i i - A j j| / (A i i + A j j)) +
        ε ^ 2 * (A i i * A j j / (A i i + A j j) ^ 2) := by
    have h2 : (A i j) ^ 2 / (A i i * A j j) ≤
        (ε * (A i i * A j j) / (A i i + A j j) * |A i i - A j j| +
          (ε * (A i i * A j j) / (A i i + A j j)) ^ 2) / (A i i * A j j) :=
      div_le_div_of_nonneg_right hsq hab_prod.le
    refine h2.trans_eq ?_
    field_simp [ha.ne', hb.ne', hab.ne']
  have hterm1 : |A i i - A j j| / (A i i + A j j) ≤ 1 := by
    rw [div_le_one hab]
    exact (abs_sub _ _).trans_eq (by rw [abs_of_pos ha, abs_of_pos hb])
  have hterm2 : A i i * A j j / (A i i + A j j) ^ 2 ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hab) (by norm_num)]
    nlinarith [sq_nonneg (A i i - A j j)]
  calc
    (A i j) ^ 2 / (A i i * A j j)
        ≤ ε * (|A i i - A j j| / (A i i + A j j)) +
            ε ^ 2 * (A i i * A j j / (A i i + A j j) ^ 2) := hdiv
    _ ≤ ε * 1 + ε ^ 2 * (1 / 4) := by gcongr
    _ = ε + ε ^ 2 / 4 := by ring

section LoewnerMonotonicity

open scoped ComplexOrder

/-- **Loewner order eigenvalue monotonicity**: if `A` and `B` are Hermitian and
`B - A` is positive semidefinite, then `hA.eigenvalues₀ k ≤ hB.eigenvalues₀ k` for every `k`. -/
theorem IsHermitian.eigenvalues₀_le_of_posSemidef_sub {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]
    [DecidableEq ι] {A B : Matrix ι ι 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hBA : (B - A).PosSemidef) (k : Fin (Fintype.card ι)) :
    hA.eigenvalues₀ k ≤ hB.eigenvalues₀ k := by
  have hk_pos : 0 < Fintype.card ι := lt_of_le_of_lt (Nat.zero_le _) k.isLt
  let j : Fin (Fintype.card ι) := ⟨Fintype.card ι - 1, Nat.sub_lt hk_pos zero_lt_one⟩
  have hidx : (k : ℕ) + Fintype.card ι ≤ (k : ℕ) + (j : ℕ) + 1 := by
    dsimp [j]
    omega
  have hadd := hA.le_eigenvalues₀_add hBA.isHermitian hidx
  have hcongr : (hA.add hBA.isHermitian).eigenvalues₀ k = hB.eigenvalues₀ k :=
    congrFun
      (Matrix.IsHermitian.eigenvalues₀_congr (add_sub_cancel A B) (hA.add hBA.isHermitian) hB) k
  rw [hcongr] at hadd
  linarith [hBA.eigenvalues₀_nonneg j]

end LoewnerMonotonicity

private lemma abs_dotProduct_mulVec_le_spectralNorm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (y : Fin n → ℝ) : |y ⬝ᵥ (M *ᵥ y)| ≤ M.spectralNorm * (y ⬝ᵥ y) := by
  let vy : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 y
  have hnorm_sq : y ⬝ᵥ y = ‖vy‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [vy, dotProduct, sq]
  have hray : y ⬝ᵥ (M *ᵥ y) = ⟪vy, M.toEuclideanLin vy⟫_ℝ := by
    simp only [vy, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, toLpLin_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hray, hnorm_sq]
  calc
    |⟪vy, M.toEuclideanLin vy⟫_ℝ|
        ≤ ‖vy‖ * ‖M.toEuclideanLin vy‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖vy‖ * (M.spectralNorm * ‖vy‖) :=
        mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le_spectralNorm _ _) (norm_nonneg _)
    _ = M.spectralNorm * ‖vy‖ ^ 2 := by ring

private lemma posSemidef_smul_one_sub_of_spectralNorm_le {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) {η : ℝ} (hη : (M - 1).spectralNorm ≤ η) :
    ((1 + η) • (1 : Matrix (Fin n) (Fin n) ℝ) - M).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨(isHermitian_one.smul (star_trivial (1 + η))).sub hM, fun y ↦ ?_⟩
  have hy_nn : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hcs := (abs_dotProduct_mulVec_le_spectralNorm (M - 1) y).trans
    (mul_le_mul_of_nonneg_right hη hy_nn)
  have hid : star y ⬝ᵥ (((1 + η) • (1 : Matrix (Fin n) (Fin n) ℝ) - M) *ᵥ y) =
      η * (y ⬝ᵥ y) - y ⬝ᵥ ((M - 1) *ᵥ y) := by
    simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul]
    ring
  rw [hid]
  linarith [(abs_le.mp hcs).2]

private lemma posSemidef_sub_smul_one_of_spectralNorm_le {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) {η : ℝ} (hη : (M - 1).spectralNorm ≤ η) :
    (M - (1 - η) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨hM.sub (isHermitian_one.smul (star_trivial (1 - η))), fun y ↦ ?_⟩
  have hy_nn : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hcs := (abs_dotProduct_mulVec_le_spectralNorm (M - 1) y).trans
    (mul_le_mul_of_nonneg_right hη hy_nn)
  have hid : star y ⬝ᵥ ((M - (1 - η) • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ y) =
      y ⬝ᵥ ((M - 1) *ᵥ y) + η * (y ⬝ᵥ y) := by
    simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul]
    ring
  rw [hid]
  linarith [(abs_le.mp hcs).1]

open scoped Matrix.Norms.Frobenius in
private lemma scaled_sub_one_spectralNorm_le {n : ℕ} (hn1 : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) {ε : ℝ}
    (hw : ∀ i j : Fin n, i ≠ j → relLiLiPivotWeight A i j ≤ ε) :
    let D_inv : Matrix (Fin n) (Fin n) ℝ := diagonal fun i ↦ (Real.sqrt (A i i))⁻¹
    (D_inv * A * D_inv - 1).spectralNorm ≤
      Real.sqrt ((n : ℝ) * ((n : ℝ) - 1) * (ε + ε ^ 2 / 4)) := by
  intro D_inv
  set S := D_inv * A * D_inv
  have hnorm_sq : ‖S - 1‖ ^ 2 ≤ (n : ℝ) * ((n : ℝ) - 1) * (ε + ε ^ 2 / 4) := by
    have hfrob : ‖S - 1‖ ^ 2 = ∑ i : Fin n, ∑ j : Fin n, ((S - 1) i j) ^ 2 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℝ), frobenius_real_inner_eq_sum_mul]
      simp only [RCLike.re_to_real, ← sq]
    have hdiag_zero : ∀ i : Fin n, (S - 1) i i = 0 := fun i ↦ by
      dsimp only [S, D_inv]
      rw [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.mul_assoc, Matrix.diagonal_mul,
        Matrix.mul_diagonal, mul_left_comm, ← mul_inv, Real.mul_self_sqrt hA.diag_pos.le,
        mul_inv_cancel₀ (hA.diag_pos (i := i)).ne', sub_self]
    have hoff_le : ∀ i j : Fin n, i ≠ j → ((S - 1) i j) ^ 2 ≤ ε + ε ^ 2 / 4 := fun i j hij ↦ by
      dsimp only [S, D_inv]
      rw [Matrix.sub_apply, Matrix.one_apply_ne hij, sub_zero, Matrix.mul_assoc,
        Matrix.diagonal_mul, Matrix.mul_diagonal]
      have hsq_eq : ((Real.sqrt (A i i))⁻¹ * (A i j * (Real.sqrt (A j j))⁻¹)) ^ 2 =
          (A i j) ^ 2 / (A i i * A j j) := by
        rw [mul_pow, mul_pow, inv_pow, inv_pow, Real.sq_sqrt hA.diag_pos.le,
          Real.sq_sqrt hA.diag_pos.le]
        ring
      rw [hsq_eq]
      exact abs_sq_div_diag_mul_le_of_relLiLiPivotWeight_le hA (hw i j hij)
    have hterm_le : ∀ i j : Fin n,
        ((S - 1) i j) ^ 2 ≤ if i ≠ j then ε + ε ^ 2 / 4 else 0 := fun i j ↦ by
      split_ifs with hij
      · exact hoff_le i j hij
      · obtain rfl := not_ne_iff.mp hij; rw [hdiag_zero i, zero_pow two_ne_zero]
    have hcard_cast : ((n * (n - 1) : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub hn1, Nat.cast_one]
    have hoff_sum : ∑ i : Fin n, ∑ j : Fin n,
        (if i ≠ j then (ε + ε ^ 2 / 4) else 0) =
        (n : ℝ) * ((n : ℝ) - 1) * (ε + ε ^ 2 / 4) := by
      have hsum_eq : (∑ _p ∈ offDiagPairs n, (ε + ε ^ 2 / 4)) =
          ∑ i : Fin n, ∑ j : Fin n, (if i ≠ j then (ε + ε ^ 2 / 4) else 0) := by
        rw [offDiagPairs_def, Finset.sum_filter, ← Fintype.sum_prod_type']
      rw [← hsum_eq, Finset.sum_const, card_offDiagPairs, nsmul_eq_mul, hcard_cast]
    rw [hfrob, ← hoff_sum]
    exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm_le i j
  exact (spectralNorm_le_frobenius_norm (S - 1)).trans (Real.le_sqrt_of_sq_le hnorm_sq)

/-- **Relative eigenvalue accuracy under modified SPD pivoting**: if `A` is positive definite with
decreasing diagonal `A 0 0 ≥ ... ≥ A (n-1) (n-1)` and `relLiLiPivotWeight A i j ≤ ε` for all
`i ≠ j` (forcing `0 ≤ ε` whenever `2 ≤ n`, and giving `0` when `n = 1`), then every sorted
eigenvalue `λ_k(A)` satisfies `|λ_k(A) - A k k| ≤ √(n * (n - 1) * (ε + ε ^ 2 / 4)) * A k k`. -/
theorem posDef_eigenvalues₀_rel_sub_diag_le_of_relLiLiPivotWeight_le {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (hdiag : Antitone (fun i : Fin n ↦ A i i))
    {ε : ℝ} (hw : ∀ i j : Fin n, i ≠ j → relLiLiPivotWeight A i j ≤ ε)
    (k : Fin n) :
    |(isHermitian_iff_isSymm.mpr hA.isHermitian.isSymm).eigenvalues₀
        (Fin.cast (Fintype.card_fin n).symm k) - A k k| ≤
      Real.sqrt ((n : ℝ) * ((n : ℝ) - 1) * (ε + ε ^ 2 / 4)) * A k k := by
  let η : ℝ := Real.sqrt ((n : ℝ) * ((n : ℝ) - 1) * (ε + ε ^ 2 / 4))
  let d : Fin n → ℝ := fun i ↦ Real.sqrt (A i i)
  let d_inv : Fin n → ℝ := fun i ↦ (Real.sqrt (A i i))⁻¹
  let D : Matrix (Fin n) (Fin n) ℝ := diagonal d
  let D_inv : Matrix (Fin n) (Fin n) ℝ := diagonal d_inv
  let S : Matrix (Fin n) (Fin n) ℝ := D_inv * A * D_inv
  have hd_pos : ∀ i : Fin n, 0 < d i := fun i ↦ Real.sqrt_pos.mpr hA.diag_pos
  have hD_mul_D : D * D = diagonal (fun i ↦ A i i) := by
    rw [diagonal_mul_diagonal]
    congr 1; funext i
    exact Real.mul_self_sqrt hA.diag_pos.le
  have hD_mul_Dinv : D * D_inv = 1 := by
    rw [diagonal_mul_diagonal]
    rw [show (fun i ↦ d i * d_inv i) = fun _ ↦ 1 from
      funext fun i ↦ mul_inv_cancel₀ (hd_pos i).ne', diagonal_one]
  have hDinv_mul_D : D_inv * D = 1 := by
    rw [diagonal_mul_diagonal]
    rw [show (fun i ↦ d_inv i * d i) = fun _ ↦ 1 from
      funext fun i ↦ inv_mul_cancel₀ (hd_pos i).ne', diagonal_one]
  have hD_conj_S : D * S * D = A := by
    calc
      D * S * D = (D * D_inv) * A * (D_inv * D) := by simp only [S, Matrix.mul_assoc]
      _ = A := by rw [hD_mul_Dinv, hDinv_mul_D, Matrix.one_mul, Matrix.mul_one]
  have hS_herm : S.IsHermitian := by
    have hAT : Aᵀ = A := by simpa [conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_mul,
      diagonal_transpose, hAT, ← Matrix.mul_assoc]
  have hk_pos : 1 ≤ n := by have := k.isLt; omega
  have hS_spec : (S - 1).spectralNorm ≤ η :=
    scaled_sub_one_spectralNorm_le hk_pos hA hw
  let hHerm : A.IsHermitian := isHermitian_iff_isSymm.mpr hA.isHermitian.isSymm
  let k' : Fin (Fintype.card (Fin n)) := Fin.cast (Fintype.card_fin n).symm k
  have hk_cast : Fin.cast (Fintype.card_fin n) k' = k := Fin.ext rfl
  have hupper : hHerm.eigenvalues₀ k' - A k k ≤ η * A k k := by
    have hup_loewner : ((1 + η) • diagonal (fun i ↦ A i i) - A).PosSemidef := by
      have hM := (posSemidef_smul_one_sub_of_spectralNorm_le hS_herm
        hS_spec).conjTranspose_mul_mul_same D
      have heq : Dᴴ * ((1 + η) • (1 : Matrix (Fin n) (Fin n) ℝ) - S) * D =
          (1 + η) • diagonal (fun i ↦ A i i) - A := by
        rw [conjTranspose_eq_transpose_of_trivial, diagonal_transpose, Matrix.mul_sub,
          Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hD_mul_D, hD_conj_S]
      rwa [heq] at hM
    let B : Matrix (Fin n) (Fin n) ℝ := diagonal fun i ↦ (1 + η) * A i i
    have hB_eq : B = (1 + η) • diagonal (fun i ↦ A i i) := by
      ext i j; simp [B, diagonal_apply, smul_eq_mul]
    have hB_anti : Antitone (fun i ↦ (1 + η) * A i i) := fun _ _ hab ↦
      mul_le_mul_of_nonneg_left (hdiag hab) (by linarith [Real.sqrt_nonneg ((n : ℝ) *
        ((n : ℝ) - 1) * (ε + ε ^ 2 / 4))])
    have hle := IsHermitian.eigenvalues₀_le_of_posSemidef_sub hHerm
      (isHermitian_diagonal_ofReal (fun i ↦ (1 + η) * A i i))
      (show (B - A).PosSemidef from hB_eq ▸ hup_loewner) k'
    rw [Matrix.IsHermitian.eigenvalues₀_diagonal_of_antitone hB_anti, hk_cast] at hle
    linarith
  have hlower : A k k - hHerm.eigenvalues₀ k' ≤ η * A k k := by
    by_cases hη1 : η ≤ 1
    · have hlow_loewner : (A - (1 - η) • diagonal (fun i ↦ A i i)).PosSemidef := by
        have hM := (posSemidef_sub_smul_one_of_spectralNorm_le hS_herm
          hS_spec).conjTranspose_mul_mul_same D
        have heq : Dᴴ * (S - (1 - η) • (1 : Matrix (Fin n) (Fin n) ℝ)) * D =
            A - (1 - η) • diagonal (fun i ↦ A i i) := by
          rw [conjTranspose_eq_transpose_of_trivial, diagonal_transpose, Matrix.mul_sub,
            Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hD_mul_D, hD_conj_S]
        rwa [heq] at hM
      let B : Matrix (Fin n) (Fin n) ℝ := diagonal fun i ↦ (1 - η) * A i i
      have hB_eq : B = (1 - η) • diagonal (fun i ↦ A i i) := by
        ext i j; simp [B, diagonal_apply, smul_eq_mul]
      have hB_anti : Antitone (fun i ↦ (1 - η) * A i i) := fun _ _ hab ↦
        mul_le_mul_of_nonneg_left (hdiag hab) (sub_nonneg.mpr hη1)
      have hle := IsHermitian.eigenvalues₀_le_of_posSemidef_sub
        (isHermitian_diagonal_ofReal (fun i ↦ (1 - η) * A i i))
        hHerm (show (A - B).PosSemidef from hB_eq ▸ hlow_loewner) k'
      rw [Matrix.IsHermitian.eigenvalues₀_diagonal_of_antitone hB_anti, hk_cast] at hle
      linarith
    · have hη_gt : 1 < η := lt_of_not_ge hη1
      have hk_pos : 0 < hHerm.eigenvalues₀ k' := by
        rw [← hHerm.eigenvalues_apply_equivOfCardEq k']
        exact hA.eigenvalues_pos _
      have hkA_pos : 0 < A k k := hA.diag_pos
      nlinarith
  exact abs_sub_le_iff.mpr ⟨hupper, hlower⟩

/-- Concrete `4 × 4` symmetric positive definite separation witness:
`blkdiag { [[1, 10^(-4)], [10^(-4), 2]], [[10^(-12), 10^(-13)], [10^(-13), 2 * 10^(-12)]] }`. -/
noncomputable def spdRelativeContrastMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j : Fin 4 ↦
    match i.1, j.1 with
    | 0, 0 => 1
    | 0, 1 => (10 : ℝ) ^ (-4 : ℤ)
    | 1, 0 => (10 : ℝ) ^ (-4 : ℤ)
    | 1, 1 => 2
    | 2, 2 => (10 : ℝ) ^ (-12 : ℤ)
    | 2, 3 => (10 : ℝ) ^ (-13 : ℤ)
    | 3, 2 => (10 : ℝ) ^ (-13 : ℤ)
    | 3, 3 => 2 * (10 : ℝ) ^ (-12 : ℤ)
    | _, _ => 0

/-- Definitional expansion of `Matrix.spdRelativeContrastMatrix`. -/
theorem spdRelativeContrastMatrix_def :
    spdRelativeContrastMatrix =
      Matrix.of fun i j : Fin 4 ↦
        match i.1, j.1 with
        | 0, 0 => 1
        | 0, 1 => (10 : ℝ) ^ (-4 : ℤ)
        | 1, 0 => (10 : ℝ) ^ (-4 : ℤ)
        | 1, 1 => 2
        | 2, 2 => (10 : ℝ) ^ (-12 : ℤ)
        | 2, 3 => (10 : ℝ) ^ (-13 : ℤ)
        | 3, 2 => (10 : ℝ) ^ (-13 : ℤ)
        | 3, 3 => 2 * (10 : ℝ) ^ (-12 : ℤ)
        | _, _ => 0 := rfl

/-- `Matrix.spdRelativeContrastMatrix` is symmetric. -/
theorem isSymm_spdRelativeContrastMatrix : spdRelativeContrastMatrix.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- `Matrix.spdRelativeContrastMatrix` is symmetric positive definite. -/
theorem posDef_spdRelativeContrastMatrix : spdRelativeContrastMatrix.PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_iff_isSymm.mpr isSymm_spdRelativeContrastMatrix, fun x hx ↦ ?_⟩
  have hval3 : (3 : Fin 4).1 = 3 := rfl
  have hform : star x ⬝ᵥ (spdRelativeContrastMatrix *ᵥ x) =
      (x 0 + (10 : ℝ) ^ (-4 : ℤ) * x 1) ^ 2 + (2 - (10 : ℝ) ^ (-8 : ℤ)) * x 1 ^ 2 +
        (10 : ℝ) ^ (-12 : ℤ) * (x 2 + (10 : ℝ) ^ (-1 : ℤ) * x 3) ^ 2 +
        (2 * (10 : ℝ) ^ (-12 : ℤ) - (10 : ℝ) ^ (-14 : ℤ)) * x 3 ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, star_trivial, Fin.sum_univ_four,
      spdRelativeContrastMatrix_def, of_apply, Fin.val_zero, Fin.val_one, Fin.val_two, hval3]
    norm_num
    ring
  have hnn1 : 0 ≤ (x 0 + (10 : ℝ) ^ (-4 : ℤ) * x 1) ^ 2 := sq_nonneg _
  have hnn2 : 0 ≤ (2 - (10 : ℝ) ^ (-8 : ℤ)) * x 1 ^ 2 :=
    mul_nonneg (by norm_num) (sq_nonneg _)
  have hnn3 : 0 ≤ (10 : ℝ) ^ (-12 : ℤ) * (x 2 + (10 : ℝ) ^ (-1 : ℤ) * x 3) ^ 2 :=
    mul_nonneg (by norm_num) (sq_nonneg _)
  have hnn4 : 0 ≤ (2 * (10 : ℝ) ^ (-12 : ℤ) - (10 : ℝ) ^ (-14 : ℤ)) * x 3 ^ 2 :=
    mul_nonneg (by norm_num) (sq_nonneg _)
  rw [hform]
  refine lt_of_le_of_ne (by linarith) fun h0 ↦ hx ?_
  have hx1 : x 1 = 0 := by
    have h2 : (2 - (10 : ℝ) ^ (-8 : ℤ)) * x 1 ^ 2 = 0 := by linarith
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h2).resolve_left (by norm_num))
  have hx0 : x 0 = 0 := by
    have h1 : (x 0 + (10 : ℝ) ^ (-4 : ℤ) * x 1) ^ 2 = 0 := by linarith
    have h1' := sq_eq_zero_iff.mp h1
    rwa [hx1, mul_zero, add_zero] at h1'
  have hx3 : x 3 = 0 := by
    have h4 : (2 * (10 : ℝ) ^ (-12 : ℤ) - (10 : ℝ) ^ (-14 : ℤ)) * x 3 ^ 2 = 0 := by linarith
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h4).resolve_left (by norm_num))
  have hx2 : x 2 = 0 := by
    have h3 : (10 : ℝ) ^ (-12 : ℤ) * (x 2 + (10 : ℝ) ^ (-1 : ℤ) * x 3) ^ 2 = 0 := by linarith
    have h3' := sq_eq_zero_iff.mp ((mul_eq_zero.mp h3).resolve_left (by norm_num))
    rwa [hx3, mul_zero, add_zero] at h3'
  ext i
  fin_cases i <;> simp [hx0, hx1, hx2, hx3]

/-- Separation of `liLiPivot` vs. `relLiLiPivot` on `spdRelativeContrastMatrix`:
`liLiPivot` selects `(0, 1)` or `(1, 0)` (near the `O(1)` eigenvalues), whereas `relLiLiPivot`
selects `(2, 3)` or `(3, 2)` (near the `10^(-12)` eigenvalues). -/
theorem spdRelativeContrastMatrix_pivot_separation :
    let A := spdRelativeContrastMatrix
    let p := liLiPivot (by decide) A
    let q := relLiLiPivot (by decide) A
    (9 : ℝ) * (10 : ℝ) ^ (-9 : ℤ) < liLiPivotWeight A 0 1 ∧
    liLiPivotWeight A 0 1 < (10 : ℝ) ^ (-8 : ℤ) ∧
    (9 : ℝ) * (10 : ℝ) ^ (-15 : ℤ) < liLiPivotWeight A 2 3 ∧
    liLiPivotWeight A 2 3 < (10 : ℝ) ^ (-14 : ℤ) ∧
    liLiPivotWeight A 2 3 < liLiPivotWeight A 0 1 ∧
    relLiLiPivotWeight A 0 1 < (2 : ℝ) * (10 : ℝ) ^ (-8 : ℤ) ∧
    (10 : ℝ) ^ (-2 : ℤ) < relLiLiPivotWeight A 2 3 ∧
    relLiLiPivotWeight A 0 1 < relLiLiPivotWeight A 2 3 ∧
    (p = (0, 1) ∨ p = (1, 0)) ∧
    (q = (2, 3) ∨ q = (3, 2)) := by
  intro A p q
  have hA01 : |A 0 1| = (10 : ℝ) ^ (-4 : ℤ) := by
    rw [show A 0 1 = (10 : ℝ) ^ (-4 : ℤ) from rfl, abs_of_pos (by norm_num)]
  have hA23 : |A 2 3| = (10 : ℝ) ^ (-13 : ℤ) := by
    rw [show A 2 3 = (10 : ℝ) ^ (-13 : ℤ) from rfl, abs_of_pos (by norm_num)]
  have hgap01 : |A 0 0 - A 1 1| = 1 := by change |(1 : ℝ) - 2| = 1; norm_num
  have hgap23 : |A 2 2 - A 3 3| = (10 : ℝ) ^ (-12 : ℤ) := by
    change |(10 : ℝ) ^ (-12 : ℤ) - 2 * (10 : ℝ) ^ (-12 : ℤ)| = _
    norm_num
  have hL01_gt : (9 : ℝ) * (10 : ℝ) ^ (-9 : ℤ) < liLiPivotWeight A 0 1 := by
    rw [liLiPivotWeight_def, hgap01, hA01]
    have hsqrt : Real.sqrt (1 ^ 2 + 4 * ((10 : ℝ) ^ (-4 : ℤ)) ^ 2) < 11 / 10 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    calc
      (9 : ℝ) * (10 : ℝ) ^ (-9 : ℤ)
          < 2 * ((10 : ℝ) ^ (-4 : ℤ)) ^ 2 / (1 + 11 / 10) := by norm_num
      _ < 2 * ((10 : ℝ) ^ (-4 : ℤ)) ^ 2 /
            (1 + Real.sqrt (1 ^ 2 + 4 * ((10 : ℝ) ^ (-4 : ℤ)) ^ 2)) :=
          div_lt_div_of_pos_left (by norm_num)
            (add_pos zero_lt_one (Real.sqrt_pos.mpr (by norm_num))) (by linarith)
  have hL01_lt : liLiPivotWeight A 0 1 < (10 : ℝ) ^ (-8 : ℤ) := by
    rw [liLiPivotWeight_def]
    exact liLiPivotWeight_lt_of_unit_gap hgap01
      (by change (0 : ℝ) < (10 : ℝ) ^ (-4 : ℤ); norm_num)
      (by change ((10 : ℝ) ^ (-4 : ℤ)) ^ 2 ≤ _; norm_num)
  have hL23_gt : (9 : ℝ) * (10 : ℝ) ^ (-15 : ℤ) < liLiPivotWeight A 2 3 := by
    rw [liLiPivotWeight_def, hgap23, hA23]
    have hsqrt : Real.sqrt (((10 : ℝ) ^ (-12 : ℤ)) ^ 2 + 4 * ((10 : ℝ) ^ (-13 : ℤ)) ^ 2) <
        (11 / 10 : ℝ) * (10 : ℝ) ^ (-12 : ℤ) := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    calc
      (9 : ℝ) * (10 : ℝ) ^ (-15 : ℤ)
          < 2 * ((10 : ℝ) ^ (-13 : ℤ)) ^ 2 /
              ((10 : ℝ) ^ (-12 : ℤ) + (11 / 10 : ℝ) * (10 : ℝ) ^ (-12 : ℤ)) := by norm_num
      _ < 2 * ((10 : ℝ) ^ (-13 : ℤ)) ^ 2 /
            ((10 : ℝ) ^ (-12 : ℤ) + Real.sqrt (((10 : ℝ) ^ (-12 : ℤ)) ^ 2 +
              4 * ((10 : ℝ) ^ (-13 : ℤ)) ^ 2)) :=
          div_lt_div_of_pos_left (by norm_num)
            (add_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))) (by linarith)
  have hL23_lt : liLiPivotWeight A 2 3 < (10 : ℝ) ^ (-14 : ℤ) := by
    rw [liLiPivotWeight_def, hgap23, hA23]
    have hsqrt : (10 : ℝ) ^ (-12 : ℤ) <
        Real.sqrt (((10 : ℝ) ^ (-12 : ℤ)) ^ 2 + 4 * ((10 : ℝ) ^ (-13 : ℤ)) ^ 2) :=
      Real.lt_sqrt_of_sq_lt (by norm_num)
    have hden : 2 * (10 : ℝ) ^ (-12 : ℤ) < (10 : ℝ) ^ (-12 : ℤ) +
        Real.sqrt (((10 : ℝ) ^ (-12 : ℤ)) ^ 2 + 4 * ((10 : ℝ) ^ (-13 : ℤ)) ^ 2) := by linarith
    calc
      2 * ((10 : ℝ) ^ (-13 : ℤ)) ^ 2 / ((10 : ℝ) ^ (-12 : ℤ) +
            Real.sqrt (((10 : ℝ) ^ (-12 : ℤ)) ^ 2 + 4 * ((10 : ℝ) ^ (-13 : ℤ)) ^ 2))
          < 2 * ((10 : ℝ) ^ (-13 : ℤ)) ^ 2 / (2 * (10 : ℝ) ^ (-12 : ℤ)) :=
            div_lt_div_of_pos_left (by norm_num) (by norm_num) hden
      _ = (10 : ℝ) ^ (-14 : ℤ) := by norm_num
  have hL_cmp : liLiPivotWeight A 2 3 < liLiPivotWeight A 0 1 :=
    hL23_lt.trans (lt_trans (by norm_num) hL01_gt)
  have hL32_lt : liLiPivotWeight A 3 2 < liLiPivotWeight A 0 1 := by
    rwa [liLiPivotWeight_comm isSymm_spdRelativeContrastMatrix 3 2]
  have hR01_lt : relLiLiPivotWeight A 0 1 < (2 : ℝ) * (10 : ℝ) ^ (-8 : ℤ) := by
    have hsum01 : (1 / A 0 0 + 1 / A 1 1) = 3 / 2 := by
      change (1 / (1 : ℝ) + 1 / 2) = 3 / 2; norm_num
    rw [relLiLiPivotWeight_def, hsum01]
    have h := mul_lt_mul_of_pos_left hL01_lt (by norm_num : (0 : ℝ) < 3 / 2)
    linarith [show (3 / 2 : ℝ) * (10 : ℝ) ^ (-8 : ℤ) < 2 * (10 : ℝ) ^ (-8 : ℤ) by norm_num]
  have hR23_gt : (10 : ℝ) ^ (-2 : ℤ) < relLiLiPivotWeight A 2 3 := by
    have hsum23 : (1 / A 2 2 + 1 / A 3 3) = (3 / 2 : ℝ) * (10 : ℝ) ^ (12 : ℤ) := by
      change (1 / ((10 : ℝ) ^ (-12 : ℤ)) + 1 / (2 * (10 : ℝ) ^ (-12 : ℤ))) = _
      norm_num
    rw [relLiLiPivotWeight_def, hsum23]
    have h := mul_lt_mul_of_pos_left hL23_gt
      (by norm_num : (0 : ℝ) < (3 / 2 : ℝ) * (10 : ℝ) ^ (12 : ℤ))
    linarith [show (10 : ℝ) ^ (-2 : ℤ) < (3 / 2 : ℝ) * (10 : ℝ) ^ (12 : ℤ) *
      ((9 : ℝ) * (10 : ℝ) ^ (-15 : ℤ)) by norm_num]
  have hR_cmp : relLiLiPivotWeight A 0 1 < relLiLiPivotWeight A 2 3 :=
    hR01_lt.trans (lt_trans (by norm_num) hR23_gt)
  have hR10_lt : relLiLiPivotWeight A 1 0 < relLiLiPivotWeight A 2 3 := by
    rwa [relLiLiPivotWeight_comm isSymm_spdRelativeContrastMatrix 1 0]
  have hp_cases : p = (0, 1) ∨ p = (1, 0) := by
    refine finFour_pair_sat_of_lt (liLiPivotWeight A) (fun x ↦ x = (0, 1) ∨ x = (1, 0)) (0, 1)
      (liLiPivot_ne (by decide) A)
      (le_liLiPivotWeight_liLiPivot (by decide) A (i := 0) (j := 1) (by decide))
      fun r c hrc hnot ↦ ?_
    have hL01_pos : 0 < liLiPivotWeight A 0 1 := lt_trans (by norm_num) hL01_gt
    fin_cases r <;> fin_cases c
    all_goals
      try exact absurd rfl hrc
      try (exfalso; apply hnot; dsimp only; simp; done)
      try (rw [liLiPivotWeight_of_eq_zero rfl]; exact hL01_pos)
    · exact hL_cmp
    · exact hL32_lt
  have hq_cases : q = (2, 3) ∨ q = (3, 2) := by
    refine finFour_pair_sat_of_lt (relLiLiPivotWeight A) (fun x ↦ x = (2, 3) ∨ x = (3, 2))
      (2, 3) (relLiLiPivot_ne (by decide) A)
      (le_relLiLiPivotWeight_relLiLiPivot (by decide) A (i := 2) (j := 3) (by decide))
      fun r c hrc hnot ↦ ?_
    have hR23_pos : 0 < relLiLiPivotWeight A 2 3 := lt_trans (by norm_num) hR23_gt
    fin_cases r <;> fin_cases c
    all_goals
      try exact absurd rfl hrc
      try (exfalso; apply hnot; dsimp only; simp; done)
      try (rw [relLiLiPivotWeight_of_eq_zero rfl]; exact hR23_pos)
    · exact hR_cmp
    · exact hR10_lt
  exact ⟨hL01_gt, hL01_lt, hL23_gt, hL23_lt, hL_cmp, hR01_lt, hR23_gt, hR_cmp, hp_cases, hq_cases⟩

end HilbertAndModifiedPivoting

end Papers.arxiv_2607_23187
