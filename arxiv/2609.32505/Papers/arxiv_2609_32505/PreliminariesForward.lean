module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uliana Parkina, Askar Tsyganov, Sergei
   Kudriashov, Sergey Samsonov, Maxim Rakhuba, "Fast Differentiable SVD on GPU via Polar
   Decomposition", arXiv:2609.32505, https://arxiv.org/abs/2609.32505. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Analysis.Matrix.DetHyperbolaProjection
public import PaperLib.Analysis.Matrix.OperatorNormSchur
public import PaperLib.Analysis.Matrix.RightPolarDecomposition
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.Analysis.Matrix.StiefelTangent
public import PaperLib.Analysis.Matrix.UnitarySVD
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Analysis.Matrix.Order

/-!
# Preliminaries, Polar Decomposition, Forward Polar-to-SVD, and SVD-inv Inconsistency

This module formalizes the matrix preliminaries, right polar decomposition recalls, forward
polar-to-SVD algorithm, rectangular QR preprocessing identity, Newton–Schulz `1`/`∞`-norm
initialization bound, rank-deficient partial polar factor analysis, and the `SVD-inv`
pseudoinverse/backward-pass inconsistency examples from `arXiv:2609.32505` (*Fast
Differentiable SVD on GPU via Polar Decomposition*).

## Main declarations

* Off-diagonal part, symmetric-part Frobenius projection, Gram conditioning, and thin-SVD
  pseudoinverse: `offDiagPart`, `diagonal_diag_add_offDiagPart`,
  `frobenius_inner_symmPart_right`, `frobenius_inner_symmPart_left`,
  `frobenius_norm_symmPart_le`, `gram_l2CondNumber_eq_polarSymmFactor_sq`,
  `polarSymmFactor_l2CondNumber_eq`, `pinv_eq_of_svd_orthonormalCols`, `pinv_eq_of_thin_svd`.
* Right polar decomposition recalls (reusing `PaperLib.Analysis.Matrix.RightPolarDecomposition`:
  `Matrix.IsRightPolarDecomp`, `Matrix.polarSymmFactor`, `Matrix.stiefelPolarFactor`) and polar
  backward forms: `polar_decomp_exists`, `polar_decomp_unique_of_rank_eq_card`, `svd_to_polar`,
  `polarSumMask`, `polarBackwardGrad`.
* Forward polar-to-SVD, QR preprocessing, Newton–Schulz initialization, and rank-deficient polar
  factors: `polarToSvd`, `polar_to_svd`,
  `isCompactSVD_polarToSvd`,
  `isOrderedThinSVD_polarToSvd`, `qr_preprocessing_svd`,
  `nsInitNormalize`, `spectralNorm_le_sqrt_maxColL1Norm_mul_maxRowL1Norm`,
  `spectralNorm_nsInitNormalize_le_one`,
  `spectralNorm_nsInitNormalize_lt_sqrt_three`, `partialPolarFactor`,
  `partialPolarFactor_mul_symm_eq`, `partialPolarFactor_mul_col_of_notMem`,
  `transpose_mul_self_partialPolarFactor_mul`,
  `not_isOrthonormalCols_partialPolarFactor_mul`,
  `exists_col_norm_sub_one_gt_of_partialPolarFactor`.
* `SVD-inv` `2 × 2` pseudoinverse and degenerate identity-SVD gradient inconsistency:
  `pinv_two_by_two_symm_rank_one`, `pinv_two_by_two_symm_rank_one_ne`,
  `svdGapInvMask`, `svdEqualOffDiagMask`, `zhangHuSvdInvGrad`,
  `zhangHuSvdInvGrad_id_zero_left`, `zhangHuSvdInvGrad_id_zero_right`,
  `zhangHuSvdInvGrad_identity_svd`, `zhangHuSvdInvGrad_inconsistency_fin_two`.
* Full-column-rank `3 × 2` witness: `polarForward_witness_fin3_fin2`.

## Source correspondence

* Section 2 (`text/related_work.tex`, `\label{remark:demmel}`):
  `Matrix.l2CondNumber_transpose_mul_self` (imported from `PaperLib.Analysis.Matrix.UnitarySVD`),
  `Matrix.l2CondNumber_polarSymmFactor`,
  `Matrix.l2CondNumber_transpose_mul_self_eq_polarSymmFactor_sq` (imported from
  `PaperLib.Analysis.Matrix.RightPolarDecomposition`),
  `gram_l2CondNumber_eq_polarSymmFactor_sq`, `polarSymmFactor_l2CondNumber_eq`.
* Section 3.1 (`text/preliminaries.tex`, `\label{preleminaries:notation}`):
  `offDiagPart`, `diagonal_diag_add_offDiagPart`,
  `frobenius_inner_symmPart_right`, `frobenius_inner_symmPart_left`,
  `frobenius_norm_symmPart_le`, `pinv_eq_of_svd_orthonormalCols`, `pinv_eq_of_thin_svd`.
* Section 3.2 (`text/preliminaries.tex`, `\label{def:polar_decomp}`,
  `\label{preleminaries:eq:svd_to_polar}`):
  `Matrix.IsRightPolarDecomp`, `Matrix.polarSymmFactor`,
  `Matrix.IsRightPolarDecomp.eq_polarSymmFactor`, `Matrix.IsRightPolarDecomp.transpose_mul_eq`,
  `Matrix.isRightPolarDecomp_of_thin_svd`, `Matrix.polarSymmFactor_eq_of_thin_svd`,
  `Matrix.orthogonal_conj_diagonal_mul_self`, `Matrix.exists_isRightPolarDecomp_of_card_le`,
  `Matrix.stiefelPolarFactor_eq_mul_polarSymmFactor_inv`,
  `Matrix.isRightPolarDecomp_stiefelPolarFactor_polarSymmFactor`,
  `Matrix.existsUnique_isRightPolarDecomp_of_rank_eq_card` (reused from
  `PaperLib.Analysis.Matrix.RightPolarDecomposition`),
  `polar_decomp_exists`, `polar_decomp_unique_of_rank_eq_card`, `svd_to_polar`.
* Section 5.1 (`text/backward_svd.tex`, `\label{thm:polar_backward}`):
  `polarSumMask`, `polarBackwardGrad`.
* Section 4 (`text/forward_svd.tex`, `\label{alg:svd_forward}` and rectangular QR preprocessing):
  `polarToSvd`, `polar_to_svd`,
  `isOrderedThinSVD_polarToSvd`, `qr_preprocessing_svd`,
  `exists_col_norm_sub_one_gt_of_partialPolarFactor`.
* Appendix A.1 (`appendix.tex`, `\label{appendix:impl_details:ns_init}`,
  `\label{alg:normalization}`):
  `nsInitNormalize`, `spectralNorm_le_sqrt_maxColL1Norm_mul_maxRowL1Norm`,
  `spectralNorm_nsInitNormalize_le_one`,
  `spectralNorm_nsInitNormalize_lt_sqrt_three`.
* Appendix A.2 (`appendix.tex`, `\label{appendix:impl_details:rank_deficient}`):
  `partialPolarFactor`, `partialPolarFactor_mul_symm_eq`,
  `partialPolarFactor_mul_col_of_notMem`,
  `transpose_mul_self_partialPolarFactor_mul`,
  `not_isOrthonormalCols_partialPolarFactor_mul`.
* Appendix C (`appendix.tex`, `\label{appendix:example:explanation}`,
  `\label{example:inconsistency}`):
  `pinv_two_by_two_symm_rank_one`, `pinv_two_by_two_symm_rank_one_ne`,
  `zhangHuSvdInvGrad`, `zhangHuSvdInvGrad_id_zero_left`,
  `zhangHuSvdInvGrad_id_zero_right`, `zhangHuSvdInvGrad_identity_svd`,
  `zhangHuSvdInvGrad_inconsistency_fin_two`.

## Formalization notes

None.
-/

@[expose] public section

open scoped InnerProductSpace Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2609_32505

open Matrix

/-! ### 1. Off-diagonal part, symmetric-part Frobenius properties, and thin-SVD pseudoinverse -/

section OffDiagPart

/-- The off-diagonal part $A_{\mathrm{off\text{-}diag}}$ of a square matrix `A`, obtained by setting
all diagonal entries to `0`. -/
def offDiagPart {n R : Type*} [Zero R] [DecidableEq n] (A : Matrix n n R) : Matrix n n R :=
  Matrix.of fun i j ↦ if i = j then 0 else A i j
/-- Definitional expansion of `offDiagPart`. -/
theorem offDiagPart_def {n R : Type*} [Zero R] [DecidableEq n] (A : Matrix n n R) :
    offDiagPart A = Matrix.of fun i j ↦ if i = j then 0 else A i j := rfl
/-- Entrywise formula for `offDiagPart`. -/
@[simp, grind =] theorem offDiagPart_apply {n R : Type*} [Zero R] [DecidableEq n]
    (A : Matrix n n R) (i j : n) : offDiagPart A i j = if i = j then 0 else A i j := rfl
/-- Diagonal entries of `offDiagPart A` vanish. -/
theorem offDiagPart_apply_diag {n R : Type*} [Zero R] [DecidableEq n]
    (A : Matrix n n R) (i : n) : offDiagPart A i i = 0 := by simp
/-- Off-diagonal entries (`i ≠ j`) of `offDiagPart A` coincide with `A i j`. -/
theorem offDiagPart_apply_of_ne {n R : Type*} [Zero R] [DecidableEq n]
    (A : Matrix n n R) {i j : n} (hij : i ≠ j) : offDiagPart A i j = A i j := by simp [hij]

/-- Decomposition of any square matrix into its diagonal matrix plus `offDiagPart`. -/
theorem diagonal_diag_add_offDiagPart {n R : Type*} [AddZeroClass R] [DecidableEq n]
    (A : Matrix n n R) : diagonal A.diag + offDiagPart A = A := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

end OffDiagPart

section SymmPartFrobenius

open scoped Matrix.Norms.Frobenius

/-- Against a symmetric matrix `S` on the right, the Frobenius inner product `⟪A, S⟫_ℝ` depends
only on `Matrix.symmPart A`. -/
theorem frobenius_inner_symmPart_right {n : Type*} [Fintype n] (A : Matrix n n ℝ)
    {S : Matrix n n ℝ} (hS : S.IsSymm) : ⟪A, S⟫_ℝ = ⟪symmPart A, S⟫_ℝ := by
  rw [frobenius_real_inner_eq_sum_mul, frobenius_real_inner_eq_sum_mul]
  have hswap : ∑ i : n, ∑ j : n, A j i * S i j = ∑ i : n, ∑ j : n, A i j * S i j := by
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hji : S j i = S i j := by simpa [transpose_apply] using congr_fun (congr_fun hS i) j
    rw [hji]
  have hsum : ∑ i : n, ∑ j : n, symmPart A i j * S i j =
      (1 / 2 : ℝ) * (∑ i : n, ∑ j : n, A i j * S i j + ∑ i : n, ∑ j : n, A j i * S i j) := by
    simp only [symmPart_apply, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith

/-- Against a symmetric matrix `S` on the left, the Frobenius inner product `⟪S, A⟫_ℝ` depends
only on `Matrix.symmPart A`. -/
theorem frobenius_inner_symmPart_left {n : Type*} [Fintype n] {S : Matrix n n ℝ}
    (hS : S.IsSymm) (A : Matrix n n ℝ) : ⟪S, A⟫_ℝ = ⟪S, symmPart A⟫_ℝ := by
  rw [real_inner_comm, frobenius_inner_symmPart_right A hS, real_inner_comm]

/-- Taking the symmetric part `Matrix.symmPart` is nonexpansive in the Frobenius norm:
`‖symmPart A‖ ≤ ‖A‖`. -/
theorem frobenius_norm_symmPart_le {n : Type*} [Fintype n] (A : Matrix n n ℝ) :
    ‖symmPart A‖ ≤ ‖A‖ := by
  have hpyth := frobenius_dist_sq_eq_symmPart_add (isSymm_zero (n := n) (α := ℝ)) A
  simp only [zero_sub, norm_neg] at hpyth
  exact le_of_sq_le_sq (by linarith [sq_nonneg ‖A - symmPart A‖]) (norm_nonneg A)

end SymmPartFrobenius

section ThinSVDPinv

/-- Closed-form Moore–Penrose pseudoinverse of any real SVD-like factorization
`M = U * diagonal σ * Vᵀ` with orthonormal columns `U.IsOrthonormalCols` and
`V.IsOrthonormalCols`: `M.pinv = V * diagonal (fun i ↦ (σ i)⁻¹) * Uᵀ`, where `(0 : ℝ)⁻¹ = 0`
zeroes out reciprocal singular values on the kernel. -/
theorem pinv_eq_of_svd_orthonormalCols {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq r] {M : Matrix m n ℝ} {U : Matrix m r ℝ} {V : Matrix n r ℝ} {σ : r → ℝ}
    (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols) (hM : M = U * diagonal σ * Vᵀ) :
    M.pinv = V * diagonal (fun i ↦ (σ i)⁻¹) * Uᵀ := by
  rw [pinv_eq_iff_isMoorePenroseInverse, isMoorePenroseInverse_iff]
  have hUtU : Uᵀ * U = 1 := isOrthonormalCols_iff.mp hU
  have hVtV : Vᵀ * V = 1 := isOrthonormalCols_iff.mp hV
  let D : Matrix r r ℝ := diagonal σ
  let Dp : Matrix r r ℝ := diagonal (fun i ↦ (σ i)⁻¹)
  have hDDpD : D * Dp * D = D := by
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1; funext i; by_cases h0 : σ i = 0 <;> [simp [h0]; simp [mul_inv_cancel₀ h0]]
  have hDpDDp : Dp * D * Dp = Dp := by
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1; funext i; by_cases h0 : σ i = 0 <;> [simp [h0]; simp [inv_mul_cancel₀ h0]]
  have hM' : M = U * D * Vᵀ := hM
  have hMG : M * (V * Dp * Uᵀ) = U * (D * Dp) * Uᵀ := by
    calc M * (V * Dp * Uᵀ)
        = U * D * (Vᵀ * V) * Dp * Uᵀ := by rw [hM']; simp only [Matrix.mul_assoc]
      _ = U * (D * Dp) * Uᵀ := by rw [hVtV, Matrix.mul_one, Matrix.mul_assoc U D Dp]
  have hGM : (V * Dp * Uᵀ) * M = V * (Dp * D) * Vᵀ := by
    calc (V * Dp * Uᵀ) * M
        = V * Dp * (Uᵀ * U) * D * Vᵀ := by rw [hM']; simp only [Matrix.mul_assoc]
      _ = V * (Dp * D) * Vᵀ := by rw [hUtU, Matrix.mul_one, Matrix.mul_assoc V Dp D]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc M * (V * Dp * Uᵀ) * M
        = (U * (D * Dp) * Uᵀ) * (U * D * Vᵀ) := by rw [hMG, hM']
      _ = U * (D * Dp * (Uᵀ * U) * D) * Vᵀ := by simp only [Matrix.mul_assoc]
      _ = M := by rw [hUtU, Matrix.mul_one, hDDpD, ← hM']
  · calc (V * Dp * Uᵀ) * M * (V * Dp * Uᵀ)
        = (V * (Dp * D) * Vᵀ) * (V * Dp * Uᵀ) := by rw [hGM]
      _ = V * (Dp * D * (Vᵀ * V) * Dp) * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = V * Dp * Uᵀ := by rw [hVtV, Matrix.mul_one, hDpDDp]
  · rw [hMG, IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_mul,
      transpose_transpose, diagonal_mul_diagonal, diagonal_transpose, Matrix.mul_assoc]
  · rw [hGM, IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_mul,
      transpose_transpose, diagonal_mul_diagonal, diagonal_transpose, Matrix.mul_assoc]

/-- Closed-form Moore–Penrose pseudoinverse of any real thin singular value factorization
`M = U * diagonal σ * Vᵀ` with `U.IsOrthonormalCols` and `V ∈ orthogonalGroup n ℝ`:
`M.pinv = V * diagonal (fun i ↦ (σ i)⁻¹) * Uᵀ`, where `(0 : ℝ)⁻¹ = 0` zeroes out reciprocal
singular values on the kernel. -/
theorem pinv_eq_of_thin_svd {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {M U : Matrix m n ℝ} {V : Matrix n n ℝ} {σ : n → ℝ}
    (hU : U.IsOrthonormalCols) (hV : V ∈ orthogonalGroup n ℝ) (hM : M = U * diagonal σ * Vᵀ) :
    M.pinv = V * diagonal (fun i ↦ (σ i)⁻¹) * Uᵀ :=
  pinv_eq_of_svd_orthonormalCols hU
    (isOrthonormalCols_iff.mpr ((mem_orthogonalGroup_iff' n ℝ).mp hV)) hM

end ThinSVDPinv

/-! ### 2. Right polar decomposition recalls and polar backward form -/

section RightPolarDecomp

/-- Existence of right polar decomposition (`\label{def:polar_decomp}`): every real matrix
`M : Matrix m n ℝ` with `Fintype.card n ≤ Fintype.card m` admits `W` with orthonormal columns and
symmetric positive semidefinite `H` such that `M = W * H`. -/
theorem polar_decomp_exists {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (hcard : Fintype.card n ≤ Fintype.card m) (M : Matrix m n ℝ) :
    ∃ (W : Matrix m n ℝ) (H : Matrix n n ℝ), IsRightPolarDecomp M W H :=
  exists_isRightPolarDecomp_of_card_le hcard M

/-- Full-column-rank uniqueness of the right polar decomposition (`\label{def:polar_decomp}`):
when `M.rank = Fintype.card n`, `(stiefelPolarFactor M, polarSymmFactor M)` is the unique pair
`(W, H)` satisfying `IsRightPolarDecomp M W H`. -/
theorem polar_decomp_unique_of_rank_eq_card {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {M : Matrix m n ℝ} (hrank : M.rank = Fintype.card n) :
    ∃! WH : Matrix m n ℝ × Matrix n n ℝ, IsRightPolarDecomp M WH.1 WH.2 :=
  existsUnique_isRightPolarDecomp_of_rank_eq_card hrank

/-- Right polar decomposition from a thin SVD (`\label{preleminaries:eq:svd_to_polar}`): given
`M = U * diagonal σ * Vᵀ` with `U.IsOrthonormalCols`, `V ∈ orthogonalGroup n ℝ`, and
`∀ i, 0 ≤ σ i`, setting `W = U * Vᵀ` and `H = V * diagonal σ * Vᵀ` yields
`IsRightPolarDecomp M W H`, identifies `polarSymmFactor M = H`, and makes each right singular
vector `V.col i` an eigenvector of `H` with eigenvalue `σ i`. -/
theorem svd_to_polar {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {M U : Matrix m n ℝ} {V : Matrix n n ℝ} {σ : n → ℝ}
    (hU : U.IsOrthonormalCols) (hV : V ∈ orthogonalGroup n ℝ) (hσ : ∀ i, 0 ≤ σ i)
    (hM : M = U * diagonal σ * Vᵀ) :
    IsRightPolarDecomp M (U * Vᵀ) (V * diagonal σ * Vᵀ) ∧
      polarSymmFactor M = V * diagonal σ * Vᵀ ∧
      ∀ i, (V * diagonal σ * Vᵀ) *ᵥ V.col i = σ i • V.col i :=
  ⟨isRightPolarDecomp_of_thin_svd hU hV hσ hM,
    polarSymmFactor_eq_of_thin_svd hU hV hσ hM,
    fun i ↦ (polarSymmFactor_eq_of_thin_svd hU hV hσ hM) ▸
      polarSymmFactor_mulVec_col_of_thin_svd hU hV hσ hM i⟩

/-- Gram matrix condition number squaring (`\label{remark:demmel}`): forming `Mᵀ * M` squares the
Euclidean spectral condition number of the symmetric polar factor `polarSymmFactor M`. -/
theorem gram_l2CondNumber_eq_polarSymmFactor_sq {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) : (Mᵀ * M).l2CondNumber = (polarSymmFactor M).l2CondNumber ^ 2 :=
  l2CondNumber_transpose_mul_self_eq_polarSymmFactor_sq M

/-- Spectral condition number invariance of the symmetric polar factor (`\label{remark:demmel}`):
`(polarSymmFactor M).l2CondNumber = M.l2CondNumber`. -/
theorem polarSymmFactor_l2CondNumber_eq {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) : (polarSymmFactor M).l2CondNumber = M.l2CondNumber :=
  l2CondNumber_polarSymmFactor M

/-- Pairwise singular-value sum reciprocal mask `T` for reverse-mode differentiation of the polar
decomposition: `polarSumMask σ i j = (σ i + σ j)⁻¹` if `0 < σ i + σ j`, and `0` otherwise. -/
noncomputable def polarSumMask {n : Type*} (σ : n → ℝ) : Matrix n n ℝ :=
  Matrix.of fun i j ↦ if 0 < σ i + σ j then (σ i + σ j)⁻¹ else 0
/-- Definitional expansion of `polarSumMask`. -/
theorem polarSumMask_def {n : Type*} (σ : n → ℝ) :
    polarSumMask σ = Matrix.of fun i j ↦ if 0 < σ i + σ j then (σ i + σ j)⁻¹ else 0 := rfl
/-- Entrywise formula for `polarSumMask`. -/
@[simp, grind =] theorem polarSumMask_apply {n : Type*} (σ : n → ℝ) (i j : n) :
    polarSumMask σ i j = if 0 < σ i + σ j then (σ i + σ j)⁻¹ else 0 := rfl
/-- `polarSumMask σ` is always symmetric. -/
@[simp] theorem isSymm_polarSumMask {n : Type*} (σ : n → ℝ) : (polarSumMask σ).IsSymm := by
  ext i j; simp [polarSumMask_apply, add_comm]

/-- Closed-form reverse-mode gradient expression
`Wbar * H⁻¹ + 2 • (M * (V * (polarSumMask σ ⊙ (Vᵀ * symmPart (Hbar - Wᵀ * Wbar * H⁻¹) * V)) * Vᵀ))`
for differentiating a right polar decomposition `M = W * H` with eigendecomposition
`H = V * diagonal σ * Vᵀ`. -/
noncomputable def polarBackwardGrad {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M W : Matrix m n ℝ) (H V : Matrix n n ℝ) (σ : n → ℝ)
    (Wbar : Matrix m n ℝ) (Hbar : Matrix n n ℝ) : Matrix m n ℝ :=
  Wbar * H⁻¹ +
    (2 : ℝ) • (M * (V * (polarSumMask σ ⊙ (Vᵀ * symmPart (Hbar - Wᵀ * Wbar * H⁻¹) * V)) * Vᵀ))

/-- Definitional expansion of `polarBackwardGrad`. -/
theorem polarBackwardGrad_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M W : Matrix m n ℝ) (H V : Matrix n n ℝ) (σ : n → ℝ)
    (Wbar : Matrix m n ℝ) (Hbar : Matrix n n ℝ) :
    polarBackwardGrad M W H V σ Wbar Hbar =
      Wbar * H⁻¹ +
        (2 : ℝ) • (M * (V * (polarSumMask σ ⊙
          (Vᵀ * symmPart (Hbar - Wᵀ * Wbar * H⁻¹) * V)) * Vᵀ)) := rfl

end RightPolarDecomp

/-! ### 3. Forward polar-to-SVD, QR preprocessing, NS normalization, and rank deficiency -/

section ForwardPolarToSVD

/-- Left singular factor `U = W * V` recovered in the forward polar-to-SVD algorithm from the
orthonormal-column polar factor `W` and orthogonal eigenbasis `V` of `H = Wᵀ * M`. -/
def polarToSvd {m n : Type*} [Fintype n] (W : Matrix m n ℝ) (V : Matrix n n ℝ) :
    Matrix m n ℝ := W * V
/-- Definitional expansion of `polarToSvd`. -/
theorem polarToSvd_def {m n : Type*} [Fintype n] (W : Matrix m n ℝ) (V : Matrix n n ℝ) :
    polarToSvd W V = W * V := rfl
/-- Entrywise evaluation of `polarToSvd`. -/
@[simp, grind =] theorem polarToSvd_apply {m n : Type*} [Fintype n]
    (W : Matrix m n ℝ) (V : Matrix n n ℝ) (i : m) (j : n) : polarToSvd W V i j = (W * V) i j := rfl

/-- Forward polar-to-SVD reconstruction: if `IsRightPolarDecomp M W H`, `V ∈ orthogonalGroup n ℝ`,
and `H = V * diagonal σ * Vᵀ`, then `Wᵀ * M = H`, `∀ i, 0 ≤ σ i`, `(W * V).IsOrthonormalCols`,
and `M = (W * V) * diagonal σ * Vᵀ`. -/
theorem polar_to_svd {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {M W : Matrix m n ℝ} {H V : Matrix n n ℝ} {σ : n → ℝ}
    (h : IsRightPolarDecomp M W H) (hV : V ∈ orthogonalGroup n ℝ)
    (hH : H = V * diagonal σ * Vᵀ) :
    Wᵀ * M = H ∧ (∀ i, 0 ≤ σ i) ∧ (polarToSvd W V).IsOrthonormalCols ∧
      M = polarToSvd W V * diagonal σ * Vᵀ := by
  have hV_orth : V.IsOrthonormalCols :=
    isOrthonormalCols_iff.mpr ((mem_orthogonalGroup_iff' n ℝ).mp hV)
  have hσ : ∀ i, 0 ≤ σ i :=
    (posSemidef_orthogonal_mul_diagonal_mul_transpose_iff ⟨V, hV⟩ σ).mp (hH ▸ h.posSemidef)
  refine ⟨h.transpose_mul_eq, hσ, h.isOrthonormalCols.mul hV_orth, ?_⟩
  rw [polarToSvd_def, h.eq_mul, hH]; simp only [Matrix.mul_assoc]

/-- On `Fin m × Fin n`, combining a right polar decomposition `IsRightPolarDecomp M W H` with an
orthogonal eigendecomposition `H = V * diagonal σ * Vᵀ` produces a valid `CompactSVD m n n` of
`M`. -/
theorem isCompactSVD_polarToSvd {m n : ℕ}
    {M W : Matrix (Fin m) (Fin n) ℝ} {H V : Matrix (Fin n) (Fin n) ℝ} {σ : Fin n → ℝ}
    (h : IsRightPolarDecomp M W H) (hV : V ∈ orthogonalGroup (Fin n) ℝ)
    (hH : H = V * diagonal σ * Vᵀ) :
    (CompactSVD.mk (polarToSvd W V) σ V).IsCompactSVD M := by
  obtain ⟨_, hσ, hWV, hM⟩ := polar_to_svd h hV hH
  exact ⟨hWV, isOrthonormalCols_iff.mpr ((mem_orthogonalGroup_iff' (Fin n) ℝ).mp hV), hσ, hM⟩

/-- On `Fin m × Fin n`, when `Antitone σ`, the forward polar-to-SVD factorization cast along
`n = min m n` yields an `IsOrderedThinSVD` of `M`. -/
theorem isOrderedThinSVD_polarToSvd {m n : ℕ}
    {M W : Matrix (Fin m) (Fin n) ℝ} {H V : Matrix (Fin n) (Fin n) ℝ} {σ : Fin n → ℝ}
    (h : IsRightPolarDecomp M W H) (hV : V ∈ orthogonalGroup (Fin n) ℝ)
    (hH : H = V * diagonal σ * Vᵀ) (hanti : Antitone σ) :
    ((CompactSVD.mk (polarToSvd W V) σ V).castRank
      (Nat.min_eq_right h.isOrthonormalCols.le_of_fin).symm).IsOrderedThinSVD M := by
  have hmin : n = min m n := (Nat.min_eq_right h.isOrthonormalCols.le_of_fin).symm
  obtain ⟨hWV, hV_orth, hσ, hM⟩ := (CompactSVD.isCompactSVD_def _ _).mp
    (isCompactSVD_polarToSvd h hV hH)
  refine ⟨⟨?_, ?_, fun i ↦ hσ (Fin.cast hmin.symm i), ?_⟩, fun i j hij ↦ hanti hij⟩
  · rw [CompactSVD.castRank_U, isOrthonormalCols_iff]; ext i j
    simpa [Matrix.mul_apply, Matrix.one_apply, (Fin.cast_injective hmin.symm).eq_iff] using
      congr_fun (congr_fun (isOrthonormalCols_iff.mp hWV) (Fin.cast hmin.symm i))
        (Fin.cast hmin.symm j)
  · rw [CompactSVD.castRank_V, isOrthonormalCols_iff]; ext i j
    simpa [Matrix.mul_apply, Matrix.one_apply, (Fin.cast_injective hmin.symm).eq_iff] using
      congr_fun (congr_fun (isOrthonormalCols_iff.mp hV_orth) (Fin.cast hmin.symm i))
        (Fin.cast hmin.symm j)
  · rw [CompactSVD.castRank_eval]; exact hM

/-- Rectangular QR preprocessing identity for SVD: if `M = Q * R` with `Q.IsOrthonormalCols` and
`R = U * diagonal σ * Vᵀ` with `U.IsOrthonormalCols`, then `(Q * U).IsOrthonormalCols` and
`M = (Q * U) * diagonal σ * Vᵀ`. -/
theorem qr_preprocessing_svd {m k n r : Type*} [Fintype m] [Fintype k] [Fintype r]
    [DecidableEq k] [DecidableEq r] {M : Matrix m n ℝ} {Q : Matrix m k ℝ}
    {R : Matrix k n ℝ} {U : Matrix k r ℝ} {σ : r → ℝ} {V : Matrix n r ℝ}
    (hQ : Q.IsOrthonormalCols) (hM : M = Q * R)
    (hU : U.IsOrthonormalCols) (hR : R = U * diagonal σ * Vᵀ) :
    (Q * U).IsOrthonormalCols ∧ M = (Q * U) * diagonal σ * Vᵀ :=
  ⟨hQ.mul hU, by rw [hM, hR]; simp only [Matrix.mul_assoc]⟩

end ForwardPolarToSVD

section NSInitNormalization

/-- Newton–Schulz `1`/`∞`-norm pre-normalization `M / √(‖M‖₁ ‖M‖_∞)`, where `‖M‖₁` is the maximum
column `ℓ₁` norm (`maxColL1Norm M`) and `‖M‖_∞` is the maximum row `ℓ₁` norm (`maxRowL1Norm M`). -/
noncomputable def nsInitNormalize {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) : Matrix m n ℝ :=
  (Real.sqrt (maxColL1Norm M * maxRowL1Norm M))⁻¹ • M

/-- Definitional expansion of `nsInitNormalize`. -/
theorem nsInitNormalize_def {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    nsInitNormalize M = (Real.sqrt (maxColL1Norm M * maxRowL1Norm M))⁻¹ • M := rfl

/-- Entrywise evaluation of `nsInitNormalize`. -/
@[simp, grind =] theorem nsInitNormalize_apply {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) (i : m) (j : n) :
    nsInitNormalize M i j = (Real.sqrt (maxColL1Norm M * maxRowL1Norm M))⁻¹ * M i j := rfl

/-- `nsInitNormalize` maps `0` to `0`. -/
@[simp] theorem nsInitNormalize_zero {m n : Type*} [Fintype m] [Fintype n] :
    nsInitNormalize (0 : Matrix m n ℝ) = 0 := by simp [nsInitNormalize_def]

/-- Schur's `1`/`∞`-norm upper bound for `Matrix.spectralNorm`:
`spectralNorm M ≤ Real.sqrt (maxColL1Norm M * maxRowL1Norm M)`. -/
theorem spectralNorm_le_sqrt_maxColL1Norm_mul_maxRowL1Norm {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (M : Matrix m n ℝ) :
    spectralNorm M ≤ Real.sqrt (maxColL1Norm M * maxRowL1Norm M) := by
  rw [spectralNorm_eq_l2OpNorm, mul_comm (maxColL1Norm M) (maxRowL1Norm M)]
  exact l2_opNorm_le_sqrt_maxRowL1_mul_maxColL1 M

/-- For any nonzero matrix `M ≠ 0`, the `1`/`∞`-norm geometric mean
`Real.sqrt (maxColL1Norm M * maxRowL1Norm M)` is strictly positive. -/
theorem sqrt_maxColL1Norm_mul_maxRowL1Norm_pos {m n : Type*} [Fintype m] [Fintype n]
    {M : Matrix m n ℝ} (hM : M ≠ 0) :
    0 < Real.sqrt (maxColL1Norm M * maxRowL1Norm M) := by
  have hex : ∃ i j, M i j ≠ 0 := by
    by_contra! hall; exact hM (Matrix.ext fun i j ↦ hall i j)
  obtain ⟨i₀, j₀, hij⟩ := hex
  have hentry : 0 < ‖M i₀ j₀‖ := norm_pos_iff.mpr hij
  have hcol : 0 < maxColL1Norm M := lt_of_lt_of_le
    (colL1Norm_def M j₀ ▸ lt_of_lt_of_le hentry
      (Finset.single_le_sum (fun i _ ↦ norm_nonneg (M i j₀)) (Finset.mem_univ i₀)))
    (colL1Norm_le_maxColL1Norm M j₀)
  have hrow : 0 < maxRowL1Norm M := lt_of_lt_of_le
    (rowL1Norm_def M i₀ ▸ lt_of_lt_of_le hentry
      (Finset.single_le_sum (fun j _ ↦ norm_nonneg (M i₀ j)) (Finset.mem_univ j₀)))
    (rowL1Norm_le_maxRowL1Norm M i₀)
  exact Real.sqrt_pos.mpr (mul_pos hcol hrow)

/-- For any nonzero matrix `M ≠ 0`, `nsInitNormalize M` has strictly positive spectral norm. -/
theorem spectralNorm_nsInitNormalize_pos {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {M : Matrix m n ℝ} (hM : M ≠ 0) : 0 < spectralNorm (nsInitNormalize M) := by
  have hpos := sqrt_maxColL1Norm_mul_maxRowL1Norm_pos hM
  have hMpos : 0 < spectralNorm M :=
    lt_of_le_of_ne (spectralNorm_nonneg M)
      (Ne.symm ((not_congr (spectralNorm_eq_zero_iff M)).mpr hM))
  rw [nsInitNormalize_def, spectralNorm_smul, abs_inv, abs_of_pos hpos]
  exact mul_pos (inv_pos.mpr hpos) hMpos

/-- For any nonzero matrix `M ≠ 0`, `nsInitNormalize M` has spectral norm at most `1`. -/
theorem spectralNorm_nsInitNormalize_le_one {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {M : Matrix m n ℝ} (hM : M ≠ 0) : spectralNorm (nsInitNormalize M) ≤ 1 := by
  have hpos := sqrt_maxColL1Norm_mul_maxRowL1Norm_pos hM
  rw [nsInitNormalize_def, spectralNorm_smul, abs_inv, abs_of_pos hpos, inv_mul_le_iff₀ hpos,
    mul_one]
  exact spectralNorm_le_sqrt_maxColL1Norm_mul_maxRowL1Norm M

/-- For any nonzero matrix `M ≠ 0`, `nsInitNormalize M` strictly satisfies the Newton–Schulz
convergence radius bound `spectralNorm (nsInitNormalize M) < Real.sqrt 3`. -/
theorem spectralNorm_nsInitNormalize_lt_sqrt_three {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {M : Matrix m n ℝ} (hM : M ≠ 0) :
    spectralNorm (nsInitNormalize M) < Real.sqrt 3 := by
  refine (spectralNorm_nsInitNormalize_le_one hM).trans_lt ?_
  rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)

end NSInitNormalization

section RankDeficientPolar

/-- Partial polar factor `W_S = U * diagonal (fun i ↦ if i ∈ S then 1 else 0) * Vᵀ` arising as the
limit of Newton–Schulz/CANS/QDWH iterations on a rank-deficient matrix with support subset `S`. -/
def partialPolarFactor {m n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix m n ℝ) (V : Matrix n n ℝ) (S : Finset n) : Matrix m n ℝ :=
  U * diagonal (fun i ↦ if i ∈ S then (1 : ℝ) else 0) * Vᵀ

/-- Definitional expansion of `partialPolarFactor`. -/
theorem partialPolarFactor_def {m n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix m n ℝ) (V : Matrix n n ℝ) (S : Finset n) :
    partialPolarFactor U V S = U * diagonal (fun i ↦ if i ∈ S then (1 : ℝ) else 0) * Vᵀ := rfl

/-- If `V ∈ orthogonalGroup n ℝ`, `S` contains all indices `i` with `σ i ≠ 0`, and
`M = U * diagonal σ * Vᵀ`, then `partialPolarFactor U V S * (V * diagonal σ * Vᵀ) = M`. -/
theorem partialPolarFactor_mul_symm_eq {m n : Type*} [Fintype n] [DecidableEq n]
    {M U : Matrix m n ℝ} {V : Matrix n n ℝ} {σ : n → ℝ} {S : Finset n}
    (hV : V ∈ orthogonalGroup n ℝ) (hS : ∀ i, σ i ≠ 0 → i ∈ S)
    (hM : M = U * diagonal σ * Vᵀ) :
    partialPolarFactor U V S * (V * diagonal σ * Vᵀ) = M := by
  have hVtV : Vᵀ * V = 1 := (mem_orthogonalGroup_iff' n ℝ).mp hV
  have hdiag : diagonal (fun i ↦ if i ∈ S then (1 : ℝ) else 0) * diagonal σ = diagonal σ := by
    rw [diagonal_mul_diagonal]
    congr 1; funext i; by_cases h0 : σ i = 0 <;> [simp [h0]; simp [hS i h0]]
  calc partialPolarFactor U V S * (V * diagonal σ * Vᵀ)
      = U * (diagonal (fun i ↦ if i ∈ S then (1 : ℝ) else 0) * (Vᵀ * V) * diagonal σ) * Vᵀ := by
          rw [partialPolarFactor_def]; simp only [Matrix.mul_assoc]
    _ = M := by rw [hVtV, Matrix.mul_one, hdiag, ← hM]

/-- For `V ∈ orthogonalGroup n ℝ` and any index `i₀ ∉ S`, column `i₀` of
`partialPolarFactor U V S * V` is identically zero. -/
theorem partialPolarFactor_mul_col_of_notMem {m n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix m n ℝ) {V : Matrix n n ℝ} (hV : V ∈ orthogonalGroup n ℝ)
    {S : Finset n} {i₀ : n} (hi₀ : i₀ ∉ S) :
    (partialPolarFactor U V S * V).col i₀ = 0 := by
  have hmul : partialPolarFactor U V S * V =
      U * diagonal (fun i ↦ if i ∈ S then (1 : ℝ) else 0) := by
    rw [partialPolarFactor_def, Matrix.mul_assoc, (mem_orthogonalGroup_iff' n ℝ).mp hV,
      Matrix.mul_one]
  ext j; simp [hmul, Matrix.col_apply, Matrix.mul_diagonal, hi₀]

/-- When `U.IsOrthonormalCols` and `V ∈ orthogonalGroup n ℝ`, the column Gram matrix of
`partialPolarFactor U V S * V` is the indicator projector
`diagonal (fun i ↦ if i ∈ S then 1 else 0)` (so columns `i ∈ S` have Euclidean norm `1` while
columns `i ∉ S` have Euclidean norm `0`). -/
theorem transpose_mul_self_partialPolarFactor_mul {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {U : Matrix m n ℝ} {V : Matrix n n ℝ}
    (hU : U.IsOrthonormalCols) (hV : V ∈ orthogonalGroup n ℝ) (S : Finset n) :
    (partialPolarFactor U V S * V)ᵀ * (partialPolarFactor U V S * V) =
      diagonal (fun i ↦ if i ∈ S then (1 : ℝ) else 0) := by
  have hmul : partialPolarFactor U V S * V =
      U * diagonal (fun i ↦ if i ∈ S then (1 : ℝ) else 0) := by
    rw [partialPolarFactor_def, Matrix.mul_assoc, (mem_orthogonalGroup_iff' n ℝ).mp hV,
      Matrix.mul_one]
  rw [hmul, hU.transpose_mul_self_mul, diagonal_transpose, diagonal_mul_diagonal]
  congr 1; funext i; by_cases hi : i ∈ S <;> simp [hi]

/-- Whenever `S` omits at least one column index (`∃ i₀, i₀ ∉ S`) and `V ∈ orthogonalGroup n ℝ`,
`partialPolarFactor U V S * V` fails `IsOrthonormalCols`. -/
theorem not_isOrthonormalCols_partialPolarFactor_mul {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (U : Matrix m n ℝ) {V : Matrix n n ℝ}
    (hV : V ∈ orthogonalGroup n ℝ) {S : Finset n} (hS : ∃ i₀, i₀ ∉ S) :
    ¬ (partialPolarFactor U V S * V).IsOrthonormalCols := by
  obtain ⟨i₀, hi₀⟩ := hS
  rw [isOrthonormalCols_iff]
  intro horth
  have hcol := partialPolarFactor_mul_col_of_notMem U hV hi₀
  have hentry := congr_fun (congr_fun horth i₀) i₀
  have hzero : (((partialPolarFactor U V S * V)ᵀ * (partialPolarFactor U V S * V)) i₀ i₀) = 0 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hj : (partialPolarFactor U V S * V) j i₀ = 0 := congr_fun hcol j
    simp [hj]
  rw [hzero, Matrix.one_apply_eq] at hentry
  exact zero_ne_one hentry

/-- Algorithm 1 (`text/forward_svd.tex:58`, `\label{alg:svd_forward}`) QR trigger condition:
whenever `S` omits at least one column index (`∃ i₀, i₀ ∉ S`), `V ∈ orthogonalGroup n ℝ`, and
`ε_QR < 1`, there exists a column index `i : n` whose Euclidean column norm satisfies
`ε_QR < |‖WithLp.toLp 2 ((partialPolarFactor U V S * V).col i)‖ - 1|`. -/
theorem exists_col_norm_sub_one_gt_of_partialPolarFactor {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (U : Matrix m n ℝ) {V : Matrix n n ℝ}
    (hV : V ∈ orthogonalGroup n ℝ) {S : Finset n} (hS : ∃ i₀, i₀ ∉ S)
    {ε_QR : ℝ} (hε : ε_QR < 1) :
    ∃ i : n, ε_QR < |‖WithLp.toLp 2 ((partialPolarFactor U V S * V).col i)‖ - 1| := by
  obtain ⟨i₀, hi₀⟩ := hS
  refine ⟨i₀, ?_⟩
  have hcol : (partialPolarFactor U V S * V).col i₀ = 0 :=
    partialPolarFactor_mul_col_of_notMem U hV hi₀
  have hzero : (WithLp.toLp 2 ((partialPolarFactor U V S * V).col i₀) :
      EuclideanSpace ℝ m) = 0 := by
    rw [hcol]; rfl
  rw [hzero, norm_zero, zero_sub, abs_neg, abs_one]
  exact hε

end RankDeficientPolar

/-! ### 4. SVD-inv `2 × 2` pseudoinverse and degenerate identity-SVD inconsistency -/

section SvdInvInconsistency

/-- For any nonzero real scalar `σ ≠ 0`, the Moore–Penrose pseudoinverse of the symmetric rank-one
`2 × 2` matrix `[[σ, -σ], [-σ, σ]]` equals `(4 * σ)⁻¹ • [[1, -1], [-1, 1]]`. -/
theorem pinv_two_by_two_symm_rank_one {σ : ℝ} (hσ : σ ≠ 0) :
    (Matrix.of ![![σ, -σ], ![-σ, σ]]).pinv =
      (4 * σ)⁻¹ • Matrix.of ![![(1 : ℝ), -1], ![-1, 1]] := by
  rw [pinv_eq_iff_isMoorePenroseInverse, isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp [hσ] <;> ring
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp [hσ] <;> ring
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- For any nonzero real scalar `σ ≠ 0`, the Moore–Penrose pseudoinverse of `[[σ, -σ], [-σ, σ]]`
is not equal to the asymmetric matrix `[[(2 * σ)⁻¹, -(2 * σ)⁻¹], [0, 0]]`. -/
theorem pinv_two_by_two_symm_rank_one_ne {σ : ℝ} (hσ : σ ≠ 0) :
    (Matrix.of ![![σ, -σ], ![-σ, σ]]).pinv ≠
      Matrix.of ![![(2 * σ)⁻¹, -(2 * σ)⁻¹], ![0, 0]] := by
  rw [pinv_two_by_two_symm_rank_one hσ]
  intro heq
  have h11 := congr_fun (congr_fun heq 1) 1
  simp only [Matrix.smul_apply, of_apply, Matrix.cons_val_one, Matrix.cons_val_zero, smul_eq_mul,
    mul_one] at h11
  exact inv_ne_zero (mul_ne_zero four_ne_zero hσ) h11

/-- Squared singular-value gap reciprocal mask `F` in classical/SVD-inv backward expressions:
`svdGapInvMask σ i j = (σ j ^ 2 - σ i ^ 2)⁻¹` when `σ j ^ 2 ≠ σ i ^ 2`, and `0` otherwise. -/
noncomputable def svdGapInvMask {n : Type*} (σ : n → ℝ) : Matrix n n ℝ :=
  Matrix.of fun i j ↦ if σ j ^ 2 - σ i ^ 2 = 0 then 0 else (σ j ^ 2 - σ i ^ 2)⁻¹
/-- Definitional expansion of `svdGapInvMask`. -/
theorem svdGapInvMask_def {n : Type*} (σ : n → ℝ) :
    svdGapInvMask σ =
      Matrix.of fun i j ↦ if σ j ^ 2 - σ i ^ 2 = 0 then 0 else (σ j ^ 2 - σ i ^ 2)⁻¹ := rfl
/-- Entrywise evaluation of `svdGapInvMask`. -/
@[simp, grind =] theorem svdGapInvMask_apply {n : Type*} (σ : n → ℝ) (i j : n) :
    svdGapInvMask σ i j = if σ j ^ 2 - σ i ^ 2 = 0 then 0 else (σ j ^ 2 - σ i ^ 2)⁻¹ := rfl
/-- When all singular values are equal to a constant `c`, `svdGapInvMask` vanishes identically. -/
@[simp] theorem svdGapInvMask_const {n : Type*} (c : ℝ) :
    svdGapInvMask (fun _ : n ↦ c) = 0 := by ext i j; simp

/-- Off-diagonal equal-singular-value mask `T` in the `SVD-inv` backward formula:
`svdEqualOffDiagMask σ i j = 1` if `i ≠ j` and `σ i = σ j`, and `0` otherwise. -/
noncomputable def svdEqualOffDiagMask {n : Type*} [DecidableEq n] (σ : n → ℝ) : Matrix n n ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else if σ i = σ j then 1 else 0
/-- Definitional expansion of `svdEqualOffDiagMask`. -/
theorem svdEqualOffDiagMask_def {n : Type*} [DecidableEq n] (σ : n → ℝ) :
    svdEqualOffDiagMask σ =
      Matrix.of fun i j ↦ if i = j then 0 else if σ i = σ j then 1 else 0 := rfl
/-- Entrywise evaluation of `svdEqualOffDiagMask`. -/
@[simp, grind =] theorem svdEqualOffDiagMask_apply {n : Type*} [DecidableEq n] (σ : n → ℝ)
    (i j : n) :
    svdEqualOffDiagMask σ i j = if i = j then 0 else if σ i = σ j then 1 else 0 := rfl

/-- When all singular values equal a constant `c`, Hadamard multiplication by
`svdEqualOffDiagMask (fun _ ↦ c)` extracts `offDiagPart`. -/
@[simp] theorem svdEqualOffDiagMask_const_hadamard {n : Type*} [DecidableEq n] (c : ℝ)
    (A : Matrix n n ℝ) :
    svdEqualOffDiagMask (fun _ : n ↦ c) ⊙ A = offDiagPart A := by
  ext i j; by_cases hij : i = j <;> simp [hij]

/-- Reverse-mode SVD backward expression `zhangHuSvdInvGrad` from Zhang & Hu (`SVD-inv`) evaluated
at an SVD `(U, σ, V)` with incoming sensitivities `(Ubar, Sigmabar, Vbar)`:
`U * ((F ⊙ (Uᵀ * Ubar - Ubarᵀ * U)) * Σ + T ⊙ (Uᵀ * Ubar)) * Vᵀ`
`+ (I - U * Uᵀ) * Ubar * Σ⁺ * Vᵀ + U * (I ⊙ Sigmabar) * Vᵀ`
`+ U * Σ * (F ⊙ (Vᵀ * Vbar - Vbarᵀ * V)) * Vᵀ + U * Σ⁺ * Vbarᵀ * (I - V * Vᵀ)`. -/
noncomputable def zhangHuSvdInvGrad {m p n : Type*} [Fintype m] [Fintype p] [Fintype n]
    [DecidableEq m] [DecidableEq p] [DecidableEq n]
    (U : Matrix m n ℝ) (σ : n → ℝ) (V : Matrix p n ℝ)
    (Ubar : Matrix m n ℝ) (Sigmabar : Matrix n n ℝ) (Vbar : Matrix p n ℝ) : Matrix m p ℝ :=
  U * ((svdGapInvMask σ ⊙ (Uᵀ * Ubar - Ubarᵀ * U)) * diagonal σ +
      svdEqualOffDiagMask σ ⊙ (Uᵀ * Ubar)) * Vᵀ +
    (1 - U * Uᵀ) * Ubar * diagonal (fun i ↦ (σ i)⁻¹) * Vᵀ +
    U * ((1 : Matrix n n ℝ) ⊙ Sigmabar) * Vᵀ +
    U * diagonal σ * (svdGapInvMask σ ⊙ (Vᵀ * Vbar - Vbarᵀ * V)) * Vᵀ +
    U * diagonal (fun i ↦ (σ i)⁻¹) * Vbarᵀ * (1 - V * Vᵀ)

/-- Definitional expansion of `zhangHuSvdInvGrad`. -/
theorem zhangHuSvdInvGrad_def {m p n : Type*} [Fintype m] [Fintype p] [Fintype n]
    [DecidableEq m] [DecidableEq p] [DecidableEq n]
    (U : Matrix m n ℝ) (σ : n → ℝ) (V : Matrix p n ℝ)
    (Ubar : Matrix m n ℝ) (Sigmabar : Matrix n n ℝ) (Vbar : Matrix p n ℝ) :
    zhangHuSvdInvGrad U σ V Ubar Sigmabar Vbar =
      U * ((svdGapInvMask σ ⊙ (Uᵀ * Ubar - Ubarᵀ * U)) * diagonal σ +
          svdEqualOffDiagMask σ ⊙ (Uᵀ * Ubar)) * Vᵀ +
        (1 - U * Uᵀ) * Ubar * diagonal (fun i ↦ (σ i)⁻¹) * Vᵀ +
        U * ((1 : Matrix n n ℝ) ⊙ Sigmabar) * Vᵀ +
        U * diagonal σ * (svdGapInvMask σ ⊙ (Vᵀ * Vbar - Vbarᵀ * V)) * Vᵀ +
        U * diagonal (fun i ↦ (σ i)⁻¹) * Vbarᵀ * (1 - V * Vᵀ) := rfl

/-- First branch at unit singular values `σ = fun _ ↦ 1`: when `V ∈ orthogonalGroup n ℝ` and
`Ubar = 0`, `Sigmabar = 0`, `zhangHuSvdInvGrad` vanishes identically for every `Vbar`. -/
theorem zhangHuSvdInvGrad_id_zero_left {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℝ) {V : Matrix n n ℝ} (hV : V ∈ orthogonalGroup n ℝ)
    (Vbar : Matrix n n ℝ) :
    zhangHuSvdInvGrad U (fun _ ↦ 1) V 0 0 Vbar = 0 := by
  have hVVt : V * Vᵀ = 1 := (mem_orthogonalGroup_iff n ℝ).mp hV
  simp [zhangHuSvdInvGrad_def, hVVt]

/-- Second branch at unit singular values `σ = fun _ ↦ 1`: when `U ∈ orthogonalGroup n ℝ` and
`Vbar = 0`, `Sigmabar = 0`, `zhangHuSvdInvGrad` evaluates to `U * offDiagPart (Uᵀ * Ubar) * Vᵀ`. -/
theorem zhangHuSvdInvGrad_id_zero_right {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℝ} (hU : U ∈ orthogonalGroup n ℝ) (V Ubar : Matrix n n ℝ) :
    zhangHuSvdInvGrad U (fun _ ↦ 1) V Ubar 0 0 = U * offDiagPart (Uᵀ * Ubar) * Vᵀ := by
  have hUUt : U * Uᵀ = 1 := (mem_orthogonalGroup_iff n ℝ).mp hU
  simp [zhangHuSvdInvGrad_def, hUUt]

/-- Identity-matrix SVD evaluation (`I_n = U * 1 * Vᵀ` with `U = V` and `U ∈ orthogonalGroup n ℝ`):
setting `Ubar = 0, Sigmabar = 0` yields `0`, whereas setting `Vbar = 0, Sigmabar = 0` yields
`U * offDiagPart (Uᵀ * Ubar) * Vᵀ`. -/
theorem zhangHuSvdInvGrad_identity_svd {n : Type*} [Fintype n] [DecidableEq n]
    {U V : Matrix n n ℝ} (hU : U ∈ orthogonalGroup n ℝ) (hUV : U = V)
    (Ubar Vbar : Matrix n n ℝ) :
    U * diagonal (fun _ : n ↦ (1 : ℝ)) * Vᵀ = 1 ∧
      zhangHuSvdInvGrad U (fun _ ↦ 1) V 0 0 Vbar = 0 ∧
      zhangHuSvdInvGrad U (fun _ ↦ 1) V Ubar 0 0 = U * offDiagPart (Uᵀ * Ubar) * Vᵀ := by
  subst hUV
  refine ⟨?_, zhangHuSvdInvGrad_id_zero_left U hU Vbar,
    zhangHuSvdInvGrad_id_zero_right hU U Ubar⟩
  rw [diagonal_one, Matrix.mul_one, (mem_orthogonalGroup_iff n ℝ).mp hU]

/-- Explicit `Fin 2` witness of the `SVD-inv` backward-pass asymmetry at the trivial identity SVD
`U = V = 1`: for the symmetric non-diagonal sensitivity `G = [[0, 1], [1, 0]]`, passing `G`
through `Vbar` returns `0`, whereas passing `G` through `Ubar` returns `G ≠ 0`. -/
theorem zhangHuSvdInvGrad_inconsistency_fin_two :
    let U : Matrix (Fin 2) (Fin 2) ℝ := 1
    let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 1], ![1, 0]]
    U ∈ orthogonalGroup (Fin 2) ℝ ∧
      G.IsSymm ∧
      zhangHuSvdInvGrad U (fun _ ↦ 1) U 0 0 G = 0 ∧
      zhangHuSvdInvGrad U (fun _ ↦ 1) U G 0 0 = U * offDiagPart (Uᵀ * G) * Uᵀ ∧
      zhangHuSvdInvGrad U (fun _ ↦ 1) U 0 0 G ≠ zhangHuSvdInvGrad U (fun _ ↦ 1) U G 0 0 := by
  dsimp only
  have hU : (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ orthogonalGroup (Fin 2) ℝ := one_mem _
  let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 1], ![1, 0]]
  refine ⟨hU, ?_, zhangHuSvdInvGrad_id_zero_left 1 hU G,
    zhangHuSvdInvGrad_id_zero_right hU 1 G, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · rw [zhangHuSvdInvGrad_id_zero_left 1 hU G, zhangHuSvdInvGrad_id_zero_right hU 1 G]
    intro heq; have h01 := congr_fun (congr_fun heq 0) 1; simp [G] at h01

end SvdInvInconsistency

/-! ### 5. Concrete `3 × 2` full-column-rank witness -/

section ConcreteWitness

/-- Concrete `3 × 2` full-column-rank matrix witness (`M : Matrix (Fin 3) (Fin 2) ℝ`) with all six
entries nonzero, non-diagonal symmetric polar factor `H = [[34, 12], [12, 41]]`, Givens-rotated
eigenbasis `V`, and distinct singular values `![50, 25]`, simultaneously instantiating
`IsRightPolarDecomp`, `polarSymmFactor`, `stiefelPolarFactor`, `polarToSvd`, and
`nsInitNormalize`. -/
theorem polarForward_witness_fin3_fin2 :
    let W : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![(3 : ℝ) / 5, 0], ![4 / 5, 0], ![0, 1]]
    let V : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of ![![(3 : ℝ) / 5, -(4 / 5)], ![4 / 5, 3 / 5]]
    let σ : Fin 2 → ℝ := ![50, 25]
    let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![34, 12], ![12, 41]]
    let M : Matrix (Fin 3) (Fin 2) ℝ :=
      Matrix.of ![![102 / 5, 36 / 5], ![136 / 5, 48 / 5], ![12, 41]]
    M.rank = 2 ∧
      IsRightPolarDecomp M W H ∧
      polarSymmFactor M = H ∧
      stiefelPolarFactor M = W ∧
      H = V * diagonal σ * Vᵀ ∧
      (polarToSvd W V).IsOrthonormalCols ∧
      M = polarToSvd W V * diagonal σ * Vᵀ ∧
      0 < spectralNorm (nsInitNormalize M) ∧
      spectralNorm (nsInitNormalize M) ≤ 1 ∧
      spectralNorm (nsInitNormalize M) < Real.sqrt 3 := by
  dsimp only
  let W : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![(3 : ℝ) / 5, 0], ![4 / 5, 0], ![0, 1]]
  let V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(3 : ℝ) / 5, -(4 / 5)], ![4 / 5, 3 / 5]]
  let σ : Fin 2 → ℝ := ![50, 25]
  let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![34, 12], ![12, 41]]
  let M : Matrix (Fin 3) (Fin 2) ℝ :=
    Matrix.of ![![102 / 5, 36 / 5], ![136 / 5, 48 / 5], ![12, 41]]
  have hW : W.IsOrthonormalCols := by
    rw [isOrthonormalCols_iff]; ext i j
    fin_cases i <;> fin_cases j <;> simp [W, Matrix.mul_apply, Fin.sum_univ_three]
    norm_num
  have hV : V ∈ orthogonalGroup (Fin 2) ℝ := by
    rw [mem_orthogonalGroup_iff]; ext i j
    fin_cases i <;> fin_cases j <;> simp [V, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hH_evd : H = V * diagonal σ * Vᵀ := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_diagonal, Matrix.mul_diagonal]
    fin_cases i <;> fin_cases j <;> simp [H, V, σ] <;> norm_num
  have hH_psd : H.PosSemidef := by
    rw [hH_evd]
    refine (posSemidef_orthogonal_mul_diagonal_mul_transpose_iff ⟨V, hV⟩ σ).mpr ?_
    intro i; fin_cases i <;> simp [σ]
  have hH_pd : H.PosDef := by
    rw [hH_evd]
    refine (posDef_orthogonal_mul_diagonal_mul_transpose_iff ⟨V, hV⟩ σ).mpr ?_
    intro i; fin_cases i <;> simp [σ]
  have hM_eq : M = W * H := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M, W, H, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hpol : IsRightPolarDecomp M W H := ⟨hW, hH_psd, hM_eq⟩
  have hH_symm : polarSymmFactor M = H := hpol.eq_polarSymmFactor.symm
  have hrank : M.rank = 2 := by
    have hc := (posDef_polarSymmFactor_iff_rank_eq_card M).mp (hH_symm.symm ▸ hH_pd)
    simpa using hc
  have hrank_card : M.rank = Fintype.card (Fin 2) := by simpa using hrank
  have hW_stiefel : stiefelPolarFactor M = W := by
    rw [stiefelPolarFactor_eq_mul_polarSymmFactor_inv hrank_card,
      (hpol.eq_mul_polarSymmFactor_inv hrank_card).symm]
  obtain ⟨_, _, hWV_orth, hM_svd⟩ := polar_to_svd hpol hV hH_evd
  have hM_ne : M ≠ 0 := by
    intro h0; have h21 := congr_fun (congr_fun h0 2) 1; simp [M] at h21
  exact ⟨hrank, hpol, hH_symm, hW_stiefel, hH_evd, hWV_orth, hM_svd,
    spectralNorm_nsInitNormalize_pos hM_ne,
    spectralNorm_nsInitNormalize_le_one hM_ne,
    spectralNorm_nsInitNormalize_lt_sqrt_three hM_ne⟩

end ConcreteWitness

end Papers.arxiv_2609_32505
