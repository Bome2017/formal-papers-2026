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

public import PaperLib.Analysis.InnerProductSpace.OperatorTikhonov
public import PaperLib.Analysis.Matrix.MatrixSign.PolarFactor
public import PaperLib.Analysis.Matrix.ModulusPerturbation
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.Analysis.Matrix.Order

import PaperLib.Analysis.InnerProductSpace.TikhonovConvergence

/-!
# Perturbed Tikhonov Regularization and Frobenius Modulus Perturbation

Matrix-level perturbation bounds for Tikhonov-regularized least-squares solvers and positive
semidefinite matrix moduli $|A| = (A^\top A)^{1/2}$, formalizing Appendix E of Parkina, Tsyganov,
Kudriashov, Samsonov, and Rakhuba, *Fast Differentiable SVD on GPU via Polar Decomposition*
(`arXiv:2609.32505`), reusing `PaperLib.Analysis.Matrix.ModulusPerturbation` for symmetric and
rectangular modulus perturbation bounds and
`PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares` for the canonical least-squares and
Tikhonov regularization API.

## Main declarations

* **Symmetric and rectangular modulus Lipschitz recalls (`Matrix`)**:
  - `cfc_sqrt_fromBlocks_psd`: recall of `Matrix.cfc_sqrt_fromBlocks_zero` (block-diagonal
    compatibility `CFC.sqrt (fromBlocks P 0 0 Q) = fromBlocks (CFC.sqrt P) 0 0 (CFC.sqrt Q)`
    for positive semidefinite blocks).
  - `lemm_module_error_symm`: recall of `Matrix.frobenius_norm_cfc_sqrt_transpose_mul_self_sub_le`
    (`1`-Lipschitz Frobenius bound `‖CFC.sqrt (Aᵀ * A) - CFC.sqrt (Bᵀ * B)‖ ≤ ‖A - B‖` for
    symmetric real matrices `A, B`).
  - `lemm_module_error_rect`: recall of
    `Matrix.frobenius_norm_cfc_sqrt_transpose_mul_self_sub_le_sqrt_two_mul` (Jordan–Wielandt
    block-dilation corollary `‖CFC.sqrt (Mᵀ * M) - CFC.sqrt (M'ᵀ * M')‖ ≤ √2 * ‖M - M'‖` for
    arbitrary rectangular real matrices `M, M'`).
  - `lemm_module_error_sharp_finTwo`: recall of `Matrix.frobenius_norm_cfc_sqrt_finTwo_sharp`
    (`2 × 2` sharpness witness for the symmetric Frobenius Lipschitz constant `1`).
* **Matrix-vector and matrix-RHS Tikhonov solvers (`Matrix`)**:
  - `tikhonovVecSolve`, `tikhonovVecSolve_def`,
    `tikhonovVecSolve_eq_toEuclideanLin`,
    `tikhonovVecSolve_eq_tikhonovMatrix_toEuclideanLin`: Tikhonov solver
    `(Aᵀ * A + α • 1)⁻¹ Aᵀ b` on Euclidean space and identification with
    `Matrix.tikhonovMatrix`.
  - `posDef_transpose_mul_self_add_smul_one`,
    `isUnit_transpose_mul_self_add_smul_one`,
    `toEuclideanLin_tikhonovVecSolve`, `tikhonovVecSolve_eq_tikhonovOp`: positive
    definiteness, normal equation, and identification with `ContinuousLinearMap.tikhonovOp`.
  - `transpose_mul_self_toEuclideanLin_pinv`,
    `transpose_mul_self_mul_pinv_gram_mul_pinv`,
    `transpose_mul_self_toEuclideanLin_pinv_gram`,
    `exists_transpose_mul_self_toEuclideanLin_eq_pinv`,
    `isLeastSquaresSol_pinv_toEuclideanLin`: exact normal equation, Gram-range
    source condition `(Aᵀ * A) z₀ = A⁺ b` for `z₀ = (Aᵀ * A)⁺ (A⁺ b)` without rank or consistency
    restrictions, and canonical `Matrix.IsLeastSquaresSol` characterization via
    `Matrix.isLeastSquaresSol_pinv`.
  - `norm_tikhonovVecSolve_sub_pinv_le_of_spectralNorm`,
    `exists_tikhonovVecSolve_sub_pinv_le_of_spectralNorm`,
    `exists_tikhonovVecSolve_sub_pinv_le`,
    `exists_tikhonovVecSolve_sub_leastSquares_minNorm_le`: universal `O(√ε)` convergence rate at
    `α = √ε` toward the unique minimum-norm least-squares solution under spectral-norm or
    Frobenius-norm operator perturbations `≤ ε` and data perturbations `‖b - b_ε‖ ≤ ε`.
  - `tikhonovMatSolve`, `tikhonovMatSolve_eq_tikhonovMatrix_mul`,
    `exists_tikhonovMatSolve_sub_pinv_mul_le_of_spectralNorm`,
    `exists_tikhonovMatSolve_sub_pinv_mul_le`,
    `exists_tikhonovMatSolve_one_sub_inv_le_of_spectralNorm`,
    `exists_tikhonovMatSolve_one_sub_inv_le`,
    `exists_symm_tikhonov_sq_inv_sub_inv_le`: columnwise matrix-RHS Tikhonov solver
    `(Aᵀ * A + α • 1)⁻¹ * Aᵀ * B = A.tikhonovMatrix α * B` and regularized matrix inversion
    `(H'ᵀ * H' + √ε • 1)⁻¹ * H'ᵀ`.
* **Concrete `2 × 2` benchmark and rate-sharpness witnesses (`Matrix`)**:
  - `tikhonovVecSolve_finTwo_rankOne_apply_one`,
    `tikhonovVecSolve_finTwo_rankOne_rate_sharp`.

## Source correspondence

* Appendix E (`\label{appendix:regularized_polar}`, `appendix.tex:631-675`) of `arXiv:2609.32505`:
  - `\label{prop:regularization}` (`appendix.tex:635-661`): `tikhonovVecSolve`,
    `tikhonovVecSolve_eq_tikhonovMatrix_toEuclideanLin`, `tikhonovVecSolve_eq_tikhonovOp`,
    `isLeastSquaresSol_pinv_toEuclideanLin`, `transpose_mul_self_toEuclideanLin_pinv`,
    `exists_transpose_mul_self_toEuclideanLin_eq_pinv`,
    `norm_tikhonovVecSolve_sub_pinv_le_of_spectralNorm`,
    `exists_tikhonovVecSolve_sub_pinv_le_of_spectralNorm`,
    `exists_tikhonovVecSolve_sub_pinv_le`,
    `exists_tikhonovVecSolve_sub_leastSquares_minNorm_le`,
    `tikhonovMatSolve`, `tikhonovMatSolve_eq_tikhonovMatrix_mul`,
    `exists_tikhonovMatSolve_sub_pinv_mul_le`,
    `exists_tikhonovMatSolve_one_sub_inv_le`.
  - `\label{lemm:module_error}` (`appendix.tex:663-670`):
    `lemm_module_error_symm` (`Matrix.frobenius_norm_cfc_sqrt_transpose_mul_self_sub_le`),
    `lemm_module_error_rect`
    (`Matrix.frobenius_norm_cfc_sqrt_transpose_mul_self_sub_le_sqrt_two_mul`),
    `lemm_module_error_sharp_finTwo` (`Matrix.frobenius_norm_cfc_sqrt_finTwo_sharp`),
    `cfc_sqrt_fromBlocks_psd` (`Matrix.cfc_sqrt_fromBlocks_zero`).

## Formalization notes

None.
-/

public section

noncomputable section

open scoped InnerProductSpace Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2609_32505

open Matrix

/-! ### 1. Symmetric Modulus Frobenius Lipschitz Bound and Jordan–Wielandt Corollary -/

section ModulusLipschitz

open scoped Matrix.Norms.Frobenius

private theorem frobenius_norm_sq_eq_sum_sq {m n : Type*} [Fintype m] [Fintype n]
    (X : Matrix m n ℝ) : ‖X‖ ^ 2 = ∑ i, ∑ j, (X i j) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq (X i j)).symm

private theorem frobenius_norm_sq_sub_eq_sum_sq {m n : Type*} [Fintype m] [Fintype n]
    (X Y : Matrix m n ℝ) : ‖X - Y‖ ^ 2 = ∑ i, ∑ j, (X i j - Y i j) ^ 2 :=
  frobenius_norm_sq_eq_sum_sq (X - Y)

set_option linter.unusedDecidableInType false in
/-- Block-diagonal compatibility for `CFC.sqrt`:
`CFC.sqrt (fromBlocks P 0 0 Q) = fromBlocks (CFC.sqrt P) 0 0 (CFC.sqrt Q)` for positive
semidefinite blocks `P` and `Q` (recalled from
`PaperLib.Analysis.Matrix.ModulusPerturbation`). -/
theorem cfc_sqrt_fromBlocks_psd {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] {P : Matrix m m ℝ} {Q : Matrix n n ℝ}
    (hP : (0 : Matrix m m ℝ) ≤ P) (hQ : (0 : Matrix n n ℝ) ≤ Q) :
    CFC.sqrt (fromBlocks P 0 0 Q) = fromBlocks (CFC.sqrt P) 0 0 (CFC.sqrt Q) :=
  Matrix.cfc_sqrt_fromBlocks_zero hP hQ

/-- **Symmetric modulus Frobenius Lipschitz inequality** (`\label{lemm:module_error}`): for
symmetric real matrices `A` and `B`, `‖CFC.sqrt (Aᵀ * A) - CFC.sqrt (Bᵀ * B)‖ ≤ ‖A - B‖`
(recalled from `PaperLib.Analysis.Matrix.ModulusPerturbation`). -/
theorem lemm_module_error_symm {N : Type*} [Fintype N] [DecidableEq N] {A B : Matrix N N ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) :
    ‖CFC.sqrt (Aᵀ * A) - CFC.sqrt (Bᵀ * B)‖ ≤ ‖A - B‖ :=
  Matrix.frobenius_norm_cfc_sqrt_transpose_mul_self_sub_le hA hB

/-- **Rectangular Jordan–Wielandt modulus Frobenius Lipschitz bound** (`\label{lemm:module_error}`):
for arbitrary rectangular real matrices `M, M' : Matrix m n ℝ`,
`‖CFC.sqrt (Mᵀ * M) - CFC.sqrt (M'ᵀ * M')‖ ≤ √2 * ‖M - M'‖` (recalled from
`PaperLib.Analysis.Matrix.ModulusPerturbation`). -/
theorem lemm_module_error_rect {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M M' : Matrix m n ℝ) :
    ‖CFC.sqrt (Mᵀ * M) - CFC.sqrt (M'ᵀ * M')‖ ≤ Real.sqrt 2 * ‖M - M'‖ :=
  Matrix.frobenius_norm_cfc_sqrt_transpose_mul_self_sub_le_sqrt_two_mul M M'

/-- **Sharpness witness for the symmetric modulus Frobenius Lipschitz constant `1`**
(`\label{lemm:module_error}`): on `Matrix (Fin 2) (Fin 2) ℝ`, `diag(1, 0)` and `0` attain
`‖CFC.sqrt (Aᵀ * A) - CFC.sqrt (Bᵀ * B)‖ = ‖A - B‖ = 1` (recalled from
`PaperLib.Analysis.Matrix.ModulusPerturbation`). -/
theorem lemm_module_error_sharp_finTwo :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
    let B : Matrix (Fin 2) (Fin 2) ℝ := 0
    A.IsSymm ∧ B.IsSymm ∧ A ≠ B ∧
      ‖CFC.sqrt (Aᵀ * A) - CFC.sqrt (Bᵀ * B)‖ = 1 ∧ ‖A - B‖ = 1 :=
  Matrix.frobenius_norm_cfc_sqrt_finTwo_sharp

end ModulusLipschitz

/-! ### 2. Matrix Tikhonov Solver, Moore–Penrose Source Condition, and Convergence Rate -/

section TikhonovRegularization

/-- Matrix-vector Tikhonov regularization solver `(Aᵀ * A + α • 1)⁻¹ Aᵀ b` on Euclidean space. -/
noncomputable def tikhonovVecSolve {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (α : ℝ) (b : EuclideanSpace ℝ m) : EuclideanSpace ℝ n :=
  ((Aᵀ * A + α • (1 : Matrix n n ℝ))⁻¹).toEuclideanLin (WithLp.toLp 2 (Aᵀ *ᵥ b.ofLp))

/-- Definitional expansion of `tikhonovVecSolve`. -/
theorem tikhonovVecSolve_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (α : ℝ) (b : EuclideanSpace ℝ m) :
    tikhonovVecSolve A α b =
      ((Aᵀ * A + α • (1 : Matrix n n ℝ))⁻¹).toEuclideanLin (WithLp.toLp 2 (Aᵀ *ᵥ b.ofLp)) := by rfl

/-- Evaluation of `tikhonovVecSolve` via `Matrix.toEuclideanLin` on both factors. -/
theorem tikhonovVecSolve_eq_toEuclideanLin {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) (α : ℝ) (b : EuclideanSpace ℝ m) :
    tikhonovVecSolve A α b =
      ((Aᵀ * A + α • (1 : Matrix n n ℝ))⁻¹).toEuclideanLin (Aᵀ.toEuclideanLin b) := by rfl

/-- Identification of `tikhonovVecSolve A α b` with `(A.tikhonovMatrix α).toEuclideanLin b`
from `PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares`. -/
theorem tikhonovVecSolve_eq_tikhonovMatrix_toEuclideanLin {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) (α : ℝ) (b : EuclideanSpace ℝ m) :
    tikhonovVecSolve A α b = (A.tikhonovMatrix α).toEuclideanLin b := by
  rw [tikhonovVecSolve_eq_toEuclideanLin, Matrix.tikhonovMatrix_def,
    conjTranspose_eq_transpose_of_trivial, toEuclideanLin, toLpLin_mul_same]
  rfl

@[simp, grind =] theorem tikhonovVecSolve_zero_right {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) (α : ℝ) : tikhonovVecSolve A α 0 = 0 := by
  simp [tikhonovVecSolve_def]

/-- For every `0 < α`, the regularized Gram matrix `Aᵀ * A + α • 1` is positive definite. -/
theorem posDef_transpose_mul_self_add_smul_one {m n : Type*} [Fintype m] [Finite n]
    [DecidableEq n] (A : Matrix m n ℝ) {α : ℝ} (hα : 0 < α) :
    (Aᵀ * A + α • (1 : Matrix n n ℝ)).PosDef := by
  have hgram : (Aᵀ * A).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self A
  exact PosDef.posSemidef_add hgram (PosDef.one.smul hα)

/-- For every `0 < α`, the regularized Gram matrix `Aᵀ * A + α • 1` is invertible. -/
theorem isUnit_transpose_mul_self_add_smul_one {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) {α : ℝ} (hα : 0 < α) :
    IsUnit (Aᵀ * A + α • (1 : Matrix n n ℝ)) :=
  (posDef_transpose_mul_self_add_smul_one A hα).isUnit

/-- Matrix-vector normal equation `(Aᵀ * A + α • 1) *ᵥ x = Aᵀ *ᵥ b` for `tikhonovVecSolve`
when `0 < α`. -/
theorem transpose_mul_self_add_smul_one_mulVec_tikhonovVecSolve {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) {α : ℝ} (hα : 0 < α)
    (b : EuclideanSpace ℝ m) :
    (Aᵀ * A + α • (1 : Matrix n n ℝ)) *ᵥ (tikhonovVecSolve A α b).ofLp = Aᵀ *ᵥ b.ofLp := by
  have hdet : IsUnit (Aᵀ * A + α • (1 : Matrix n n ℝ)).det :=
    (isUnit_iff_isUnit_det _).mp (isUnit_transpose_mul_self_add_smul_one A hα)
  rw [tikhonovVecSolve_def, ofLp_toLpLin, Matrix.toLin'_apply, mulVec_mulVec,
    mul_nonsing_inv _ hdet, one_mulVec]

/-- Euclidean normal equation `(Aᵀ * A + α • 1).toEuclideanLin (tikhonovVecSolve A α b) =
Aᵀ.toEuclideanLin b` for `0 < α`. -/
theorem toEuclideanLin_tikhonovVecSolve {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) {α : ℝ} (hα : 0 < α)
    (b : EuclideanSpace ℝ m) :
    (Aᵀ * A + α • (1 : Matrix n n ℝ)).toEuclideanLin (tikhonovVecSolve A α b) =
      Aᵀ.toEuclideanLin b := by
  ext i
  exact congrFun (transpose_mul_self_add_smul_one_mulVec_tikhonovVecSolve A hα b) i

private theorem adjoint_toContinuousLinearMap_toEuclideanLin_apply {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) :
    (LinearMap.toContinuousLinearMap A.toEuclideanLin).adjoint b =
      WithLp.toLp 2 (Aᵀ *ᵥ b.ofLp) := by
  refine ext_inner_right ℝ fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [LinearMap.coe_toContinuousLinearMap', toLpLin_apply, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial, mulVec, dotProduct, transpose_apply, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Identification of `tikhonovVecSolve A α b` with the Hilbert-space Tikhonov operator
`(LinearMap.toContinuousLinearMap A.toEuclideanLin).tikhonovOp hα b` when `0 < α`. -/
theorem tikhonovVecSolve_eq_tikhonovOp {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) {α : ℝ} (hα : 0 < α) (b : EuclideanSpace ℝ m) :
    tikhonovVecSolve A α b =
      (LinearMap.toContinuousLinearMap A.toEuclideanLin).tikhonovOp hα b := by
  let T : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m :=
    LinearMap.toContinuousLinearMap A.toEuclideanLin
  refine (T.eq_tikhonovOp_iff_normal_eq hα b (tikhonovVecSolve A α b)).mpr ?_
  rw [ContinuousLinearMap.tikhonovNormalOp_apply,
    show T = LinearMap.toContinuousLinearMap A.toEuclideanLin from rfl,
    adjoint_toContinuousLinearMap_toEuclideanLin_apply,
    adjoint_toContinuousLinearMap_toEuclideanLin_apply]
  ext i
  have hnorm := congrFun (transpose_mul_self_add_smul_one_mulVec_tikhonovVecSolve A hα b) i
  simpa only [LinearMap.coe_toContinuousLinearMap', ofLp_toLpLin, Matrix.toLin'_apply,
    PiLp.add_apply, PiLp.smul_apply, RCLike.ofReal_real_eq_id, id_eq, add_mulVec, smul_mulVec,
    one_mulVec, mulVec_mulVec, Pi.add_apply, Pi.smul_apply] using hnorm

/-- Square-matrix specialization identifying `tikhonovVecSolve` with
`(toEuclideanCLM (𝕜 := ℝ) A).tikhonovOp hα b` for `0 < α`. -/
theorem tikhonovVecSolve_eq_toEuclideanCLM_tikhonovOp {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) {α : ℝ} (hα : 0 < α) (b : EuclideanSpace ℝ n) :
    tikhonovVecSolve A α b = (toEuclideanCLM (𝕜 := ℝ) A).tikhonovOp hα b := by
  have hclm : LinearMap.toContinuousLinearMap A.toEuclideanLin = toEuclideanCLM (𝕜 := ℝ) A := by
    ext x i
    simp [toLpLin_apply]
  rw [tikhonovVecSolve_eq_tikhonovOp A hα b, hclm]

private theorem transpose_mul_self_mul_pinv {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : Aᵀ * A * A.pinv = Aᵀ := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using conjTranspose_mul_self_mul_pinv A

/-- The minimum-norm least-squares solution `x₀ = A.pinv.toEuclideanLin b` satisfies the exact
normal equation `(Aᵀ * A).toEuclideanLin x₀ = Aᵀ.toEuclideanLin b`. -/
theorem transpose_mul_self_toEuclideanLin_pinv {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) :
    (Aᵀ * A).toEuclideanLin (A.pinv.toEuclideanLin b) = Aᵀ.toEuclideanLin b := by
  rw [← LinearMap.comp_apply, ← toLpLin_mul_same, transpose_mul_self_mul_pinv]

/-- Exact Gram-range factorization `(Aᵀ * A) * (Aᵀ * A).pinv * A.pinv = A.pinv` valid for every
rectangular real matrix `A`. -/
theorem transpose_mul_self_mul_pinv_gram_mul_pinv {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) :
    (Aᵀ * A) * (Aᵀ * A).pinv * A.pinv = A.pinv := by
  let G : Matrix n n ℝ := Aᴴ * A
  have hGH : G.IsHermitian := isHermitian_conjTranspose_mul_self A
  have hPG : (G * G.pinv).IsHermitian := isHermitian_mul_pinv G
  have h1 : G * G.pinv * G = G := mul_pinv_mul_self G
  have h2 : G * (G * G.pinv) = G := by
    have hc := congrArg conjTranspose h1
    simpa only [conjTranspose_mul, hGH.eq, hPG.eq] using hc
  let F : Matrix m n ℝ := A * (G * G.pinv) - A
  have hFF : Fᴴ * F = 0 := by
    have hFh : Fᴴ = G * G.pinv * Aᴴ - Aᴴ := by
      simp only [F, conjTranspose_sub, conjTranspose_mul, hPG.eq]
    calc Fᴴ * F
        = (G * G.pinv * Aᴴ - Aᴴ) * (A * (G * G.pinv) - A) := by rw [hFh]
      _ = (G * G.pinv * (Aᴴ * A)) * (G * G.pinv) - (G * G.pinv * (Aᴴ * A)) -
            (Aᴴ * A) * (G * G.pinv) + Aᴴ * A := by
            simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
            abel
      _ = (G * G.pinv * G) * (G * G.pinv) - (G * G.pinv * G) - G * (G * G.pinv) + G := rfl
      _ = G * (G * G.pinv) - G - G + G := by rw [h1, h2]
      _ = 0 := by rw [h2]; abel
  have hF0 : A * (G * G.pinv) = A := sub_eq_zero.mp (conjTranspose_mul_self_eq_zero.mp hFF)
  have hGAh : G * G.pinv * Aᴴ = Aᴴ := by
    have hc := congrArg conjTranspose hF0
    simpa only [conjTranspose_mul, hPG.eq] using hc
  have hpinv_fac : A.pinv = Aᴴ * (A.pinvᴴ * A.pinv) := by
    calc A.pinv
        = (A.pinv * A) * A.pinv := (pinv_mul_self_mul_pinv A).symm
      _ = (A.pinv * A)ᴴ * A.pinv := by rw [(isHermitian_pinv_mul A).eq]
      _ = Aᴴ * (A.pinvᴴ * A.pinv) := by rw [conjTranspose_mul, Matrix.mul_assoc]
  have hmain : G * G.pinv * A.pinv = A.pinv := by
    calc G * G.pinv * A.pinv
        = G * G.pinv * (Aᴴ * (A.pinvᴴ * A.pinv)) := by rw [← hpinv_fac]
      _ = (G * G.pinv * Aᴴ) * (A.pinvᴴ * A.pinv) := by simp only [Matrix.mul_assoc]
      _ = Aᴴ * (A.pinvᴴ * A.pinv) := by rw [hGAh]
      _ = A.pinv := hpinv_fac.symm
  simpa only [G, conjTranspose_eq_transpose_of_trivial] using hmain

/-- Explicit Gram source-condition witness: `z₀ = (Aᵀ * A).pinv.toEuclideanLin x₀` satisfies
`(Aᵀ * A).toEuclideanLin z₀ = x₀` for `x₀ = A.pinv.toEuclideanLin b`. -/
theorem transpose_mul_self_toEuclideanLin_pinv_gram {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) :
    (Aᵀ * A).toEuclideanLin ((Aᵀ * A).pinv.toEuclideanLin (A.pinv.toEuclideanLin b)) =
      A.pinv.toEuclideanLin b := by
  rw [← LinearMap.comp_apply, ← toLpLin_mul_same, ← LinearMap.comp_apply, ← toLpLin_mul_same,
    transpose_mul_self_mul_pinv_gram_mul_pinv]

/-- Every minimum-norm least-squares vector `x₀ = A.pinv.toEuclideanLin b` lies in the range of
`(Aᵀ * A).toEuclideanLin`. -/
theorem exists_transpose_mul_self_toEuclideanLin_eq_pinv {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) :
    ∃ z₀ : EuclideanSpace ℝ n, (Aᵀ * A).toEuclideanLin z₀ = A.pinv.toEuclideanLin b :=
  ⟨(Aᵀ * A).pinv.toEuclideanLin (A.pinv.toEuclideanLin b),
    transpose_mul_self_toEuclideanLin_pinv_gram A b⟩

/-- Canonical Euclidean least-squares optimality of `A.pinv.toEuclideanLin b` in the sense of
`Matrix.IsLeastSquaresSol` (`PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares`). -/
theorem isLeastSquaresSol_pinv_toEuclideanLin {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) :
    A.IsLeastSquaresSol b (A.pinv.toEuclideanLin b) :=
  Matrix.isLeastSquaresSol_pinv A b

private lemma norm_five_term_sub_le {E : Type*} [SeminormedAddCommGroup E]
    (u₁ u₂ u₃ u₄ u₅ : E) :
    ‖u₁ + u₂ + u₃ - u₄ - u₅‖ ≤ ‖u₁‖ + ‖u₂‖ + ‖u₃‖ + ‖u₄‖ + ‖u₅‖ := by
  calc ‖u₁ + u₂ + u₃ - u₄ - u₅‖
      ≤ ‖u₁ + u₂ + u₃ - u₄‖ + ‖u₅‖ := norm_sub_le _ _
    _ ≤ ‖u₁ + u₂ + u₃‖ + ‖u₄‖ + ‖u₅‖ := by gcongr; exact norm_sub_le _ _
    _ ≤ (‖u₁ + u₂‖ + ‖u₃‖) + ‖u₄‖ + ‖u₅‖ := by gcongr; exact norm_add_le _ _
    _ ≤ ‖u₁‖ + ‖u₂‖ + ‖u₃‖ + ‖u₄‖ + ‖u₅‖ := by gcongr; exact norm_add_le _ _

private lemma norm_inv_two_sqrt_mul_le {α ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1)
    (hα_eq : α = Real.sqrt ε) :
    (2 * Real.sqrt α)⁻¹ * ε ≤ (1 / 2) * α := by
  subst hα_eq
  set α : ℝ := Real.sqrt ε
  have hα : 0 < α := Real.sqrt_pos.mpr hε_pos
  have hα_le : α ≤ 1 := Real.sqrt_le_one.mpr hε_le
  have hα_sq : α * α = ε := Real.mul_self_sqrt hε_pos.le
  set s : ℝ := Real.sqrt α
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hα
  have hs_le : s ≤ 1 := Real.sqrt_le_one.mpr hα_le
  have hs_sq : s * s = α := Real.mul_self_sqrt hα.le
  change (2 * s)⁻¹ * ε ≤ (1 / 2) * α
  have heq : (2 * s)⁻¹ * ε = (1 / 2) * s * α := by
    have h1 : (2 * s)⁻¹ * ((s * s) * (s * s)) = (1 / 2) * s * (s * s) := by
      field_simp [hs_pos.ne']
    simpa only [hs_sq, hα_sq] using h1
  rw [heq]
  calc (1 / 2) * s * α ≤ (1 / 2) * 1 * α := by gcongr
    _ = (1 / 2) * α := by ring

private lemma norm_gram_perturb_apply_le {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    [CompleteSpace K] (T T_ε : H →L[ℝ] K) (z₀ : H) {ε α : ℝ}
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1) (hα : 0 < α) (hα_le : α ≤ 1) (hα_sq : α * α = ε)
    (hdiff_le : ‖T - T_ε‖ ≤ ε) :
    ‖T.adjoint (T z₀) - T_ε.adjoint (T_ε z₀)‖ ≤ (2 * ‖T‖ + 1) * ‖z₀‖ * α := by
  have hdiff_rev_le : ‖T_ε - T‖ ≤ ε := by rw [norm_sub_rev]; exact hdiff_le
  have hTε_le : ‖T_ε‖ ≤ ‖T‖ + 1 := by
    have htri : ‖T_ε‖ ≤ ‖T‖ + ‖T_ε - T‖ := by
      simpa only [add_sub_cancel] using norm_add_le T (T_ε - T)
    linarith only [htri, hdiff_rev_le, hε_le]
  have hw_split :
      T.adjoint (T z₀) - T_ε.adjoint (T_ε z₀) =
        T.adjoint ((T - T_ε) z₀) + (T - T_ε).adjoint (T_ε z₀) := by
    simp only [map_sub, sub_apply]
    abel
  have hTadj_norm : ‖T.adjoint‖ = ‖T‖ := ContinuousLinearMap.adjoint.norm_map T
  have hdiff_adj_norm : ‖(T - T_ε).adjoint‖ = ‖T - T_ε‖ :=
    ContinuousLinearMap.adjoint.norm_map (T - T_ε)
  have hw1 : ‖T.adjoint ((T - T_ε) z₀)‖ ≤ ‖T‖ * (ε * ‖z₀‖) := by
    calc ‖T.adjoint ((T - T_ε) z₀)‖
        ≤ ‖T.adjoint‖ * ‖(T - T_ε) z₀‖ := T.adjoint.le_opNorm _
      _ ≤ ‖T‖ * (‖T - T_ε‖ * ‖z₀‖) := by
          rw [hTadj_norm]; gcongr; exact (T - T_ε).le_opNorm z₀
      _ ≤ ‖T‖ * (ε * ‖z₀‖) := by gcongr
  have hw2 : ‖(T - T_ε).adjoint (T_ε z₀)‖ ≤ ε * ((‖T‖ + 1) * ‖z₀‖) := by
    calc ‖(T - T_ε).adjoint (T_ε z₀)‖
        ≤ ‖(T - T_ε).adjoint‖ * ‖T_ε z₀‖ := (T - T_ε).adjoint.le_opNorm _
      _ ≤ ‖T - T_ε‖ * (‖T_ε‖ * ‖z₀‖) := by
          rw [hdiff_adj_norm]
          exact mul_le_mul_of_nonneg_left (T_ε.le_opNorm z₀) (norm_nonneg _)
      _ ≤ ε * ((‖T‖ + 1) * ‖z₀‖) :=
          mul_le_mul hdiff_le (mul_le_mul_of_nonneg_right hTε_le (norm_nonneg z₀))
            (mul_nonneg (norm_nonneg T_ε) (norm_nonneg z₀)) hε_pos.le
  have hw_eps : ‖T.adjoint (T z₀) - T_ε.adjoint (T_ε z₀)‖ ≤ (2 * ‖T‖ + 1) * ‖z₀‖ * ε := by
    calc ‖T.adjoint (T z₀) - T_ε.adjoint (T_ε z₀)‖
        ≤ ‖T.adjoint ((T - T_ε) z₀)‖ + ‖(T - T_ε).adjoint (T_ε z₀)‖ := by
          rw [hw_split]; exact norm_add_le _ _
      _ ≤ ‖T‖ * (ε * ‖z₀‖) + ε * ((‖T‖ + 1) * ‖z₀‖) := add_le_add hw1 hw2
      _ = (2 * ‖T‖ + 1) * ‖z₀‖ * ε := by ring
  have heps_le_α : ε ≤ α := by
    calc ε = α * α := hα_sq.symm
      _ ≤ 1 * α := mul_le_mul_of_nonneg_right hα_le hα.le
      _ = α := one_mul α
  exact hw_eps.trans (mul_le_mul_of_nonneg_left heps_le_α (by positivity))

private lemma adjoint_comp_toEuclideanLin_apply {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) (v : EuclideanSpace ℝ n) :
    let T := LinearMap.toContinuousLinearMap A.toEuclideanLin
    T.adjoint (T v) = (Aᵀ * A).toEuclideanLin v := by
  intro T; rw [show T = LinearMap.toContinuousLinearMap A.toEuclideanLin from rfl,
    adjoint_toContinuousLinearMap_toEuclideanLin_apply]
  ext i; simp [mulVec_mulVec]

private lemma tikhonovVecSolve_sub_pinv_decomp {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A A_ε : Matrix m n ℝ) (b b_ε : EuclideanSpace ℝ m)
    {α : ℝ} (hα : 0 < α) :
    let x₀ := A.pinv.toEuclideanLin b
    let z₀ := (Aᵀ * A).pinv.toEuclideanLin x₀
    let T := LinearMap.toContinuousLinearMap A.toEuclideanLin
    let T_ε := LinearMap.toContinuousLinearMap A_ε.toEuclideanLin
    let R_α := (T_ε.tikhonovNormalEquiv hα).symm.toContinuousLinearMap
    let K_α := T_ε.tikhonovOp hα
    tikhonovVecSolve A_ε α b_ε - x₀ =
      K_α (b_ε - b) + R_α ((T_ε - T).adjoint (b - T x₀)) + K_α ((T - T_ε) x₀) -
        α • K_α (T_ε z₀) - α • R_α (T.adjoint (T z₀) - T_ε.adjoint (T_ε z₀)) := by
  intro x₀ z₀ T T_ε R_α K_α
  have hTb : T.adjoint b = T.adjoint (T x₀) := by
    rw [show T.adjoint b = Aᵀ.toEuclideanLin b from
        adjoint_toContinuousLinearMap_toEuclideanLin_apply A b,
      show T.adjoint (T x₀) = (Aᵀ * A).toEuclideanLin x₀ from
        adjoint_comp_toEuclideanLin_apply A x₀,
      transpose_mul_self_toEuclideanLin_pinv A b]
  have hz₀_eq : T.adjoint (T z₀) = x₀ :=
    (adjoint_comp_toEuclideanLin_apply A z₀).trans (transpose_mul_self_toEuclideanLin_pinv_gram A b)
  have hnormal_decomp :
      T_ε.tikhonovNormalOp α (K_α b_ε - x₀) =
        T_ε.adjoint (b_ε - b) + (T_ε - T).adjoint (b - T x₀) + T_ε.adjoint ((T - T_ε) x₀) -
          α • T_ε.adjoint (T_ε z₀) - α • (T.adjoint (T z₀) - T_ε.adjoint (T_ε z₀)) := by
    rw [map_sub, T_ε.tikhonovNormalOp_tikhonovOp hα b_ε, ContinuousLinearMap.tikhonovNormalOp_apply,
      RCLike.ofReal_real_eq_id, id_eq]
    simp only [map_sub, sub_apply, smul_sub, hz₀_eq, hTb]; abel
  rw [tikhonovVecSolve_eq_tikhonovOp A_ε hα b_ε]
  change K_α b_ε - x₀ = _
  have happ := congrArg R_α hnormal_decomp
  have hlhs : R_α (T_ε.tikhonovNormalOp α (K_α b_ε - x₀)) = K_α b_ε - x₀ :=
    T_ε.tikhonovNormalEquiv_symm_tikhonovNormalOp hα (K_α b_ε - x₀)
  rw [hlhs] at happ
  simpa only [map_sub, map_add, map_smul, K_α, R_α, ContinuousLinearMap.tikhonovOp_apply,
    ContinuousLinearEquiv.coe_coe] using happ

/-- **Explicit perturbed Tikhonov regularization error bound.** For every `A : Matrix m n ℝ`,
`b : EuclideanSpace ℝ m`, `0 < ε`, `ε ≤ 1`, and perturbed data `(A_ε, b_ε)` with
`spectralNorm (A - A_ε) ≤ ε` and `‖b - b_ε‖ ≤ ε`, the regularized solution
`tikhonovVecSolve A_ε √ε b_ε` approximates `x₀ = A.pinv.toEuclideanLin b` with explicit `O(√ε)`
constant depending only on `(A, b)`. -/
theorem norm_tikhonovVecSolve_sub_pinv_le_of_spectralNorm {m n : Type*} [Fintype m]
    [DecidableEq m] [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1) {A_ε : Matrix m n ℝ} {b_ε : EuclideanSpace ℝ m}
    (hA_err : spectralNorm (A - A_ε) ≤ ε) (hb_err : ‖b - b_ε‖ ≤ ε) :
    let x₀ := A.pinv.toEuclideanLin b
    let z₀ := (Aᵀ * A).pinv.toEuclideanLin x₀
    ‖tikhonovVecSolve A_ε (Real.sqrt ε) b_ε - x₀‖ ≤
      (1 / 2 + ‖b - A.toEuclideanLin x₀‖ + ‖x₀‖ / 2 + (2 * spectralNorm A + 2) * ‖z₀‖) *
        Real.sqrt ε := by
  intro x₀ z₀
  set α : ℝ := Real.sqrt ε with hα_def
  have hα : 0 < α := Real.sqrt_pos.mpr hε_pos
  have hα_le : α ≤ 1 := Real.sqrt_le_one.mpr hε_le
  have hα_sq : α * α = ε := Real.mul_self_sqrt hε_pos.le
  have hhalf_bound : (2 * Real.sqrt α)⁻¹ * ε ≤ (1 / 2) * α :=
    norm_inv_two_sqrt_mul_le hε_pos hε_le hα_def
  let T : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m :=
    LinearMap.toContinuousLinearMap A.toEuclideanLin
  let T_ε : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m :=
    LinearMap.toContinuousLinearMap A_ε.toEuclideanLin
  have hdiff_le : ‖T - T_ε‖ ≤ ε := by
    have hdiff_eq : T - T_ε = LinearMap.toContinuousLinearMap (A - A_ε).toEuclideanLin := by
      ext x; simp [T, T_ε]
    rw [hdiff_eq]; exact hA_err
  have hdiff_rev_le : ‖T_ε - T‖ ≤ ε := by rw [norm_sub_rev]; exact hdiff_le
  let R_α : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n :=
    (T_ε.tikhonovNormalEquiv hα).symm.toContinuousLinearMap
  let K_α : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ n := T_ε.tikhonovOp hα
  have hR_le : ‖R_α‖ ≤ α⁻¹ := T_ε.norm_tikhonovNormalEquiv_symm_le hα
  have hterm1 : ‖K_α (b_ε - b)‖ ≤ (1 / 2) * α := by
    calc ‖K_α (b_ε - b)‖
        ≤ (2 * Real.sqrt α)⁻¹ * ‖b_ε - b‖ := T_ε.norm_tikhonovOp_apply_le hα (b_ε - b)
      _ = (2 * Real.sqrt α)⁻¹ * ‖b - b_ε‖ := by rw [norm_sub_rev]
      _ ≤ (2 * Real.sqrt α)⁻¹ * ε := by gcongr
      _ ≤ (1 / 2) * α := hhalf_bound
  have hterm2 : ‖R_α ((T_ε - T).adjoint (b - T x₀))‖ ≤ ‖b - A.toEuclideanLin x₀‖ * α := by
    have hadj_norm : ‖(T_ε - T).adjoint‖ = ‖T_ε - T‖ :=
      ContinuousLinearMap.adjoint.norm_map (T_ε - T)
    calc ‖R_α ((T_ε - T).adjoint (b - T x₀))‖
        ≤ ‖R_α‖ * ‖(T_ε - T).adjoint (b - T x₀)‖ := R_α.le_opNorm _
      _ ≤ α⁻¹ * (‖(T_ε - T).adjoint‖ * ‖b - T x₀‖) :=
          mul_le_mul hR_le ((T_ε - T).adjoint.le_opNorm _) (norm_nonneg _) (by positivity)
      _ = α⁻¹ * (‖T_ε - T‖ * ‖b - A.toEuclideanLin x₀‖) := by rw [hadj_norm]; rfl
      _ ≤ α⁻¹ * (ε * ‖b - A.toEuclideanLin x₀‖) := by gcongr
      _ = ‖b - A.toEuclideanLin x₀‖ * α := by rw [← hα_sq]; field_simp [hα.ne']
  have hterm3 : ‖K_α ((T - T_ε) x₀)‖ ≤ (‖x₀‖ / 2) * α := by
    calc ‖K_α ((T - T_ε) x₀)‖
        ≤ (2 * Real.sqrt α)⁻¹ * ‖(T - T_ε) x₀‖ := T_ε.norm_tikhonovOp_apply_le hα _
      _ ≤ (2 * Real.sqrt α)⁻¹ * (‖T - T_ε‖ * ‖x₀‖) := by
          gcongr; exact (T - T_ε).le_opNorm x₀
      _ ≤ (2 * Real.sqrt α)⁻¹ * (ε * ‖x₀‖) := by gcongr
      _ = ((2 * Real.sqrt α)⁻¹ * ε) * ‖x₀‖ := by ring
      _ ≤ ((1 / 2) * α) * ‖x₀‖ := mul_le_mul_of_nonneg_right hhalf_bound (norm_nonneg x₀)
      _ = (‖x₀‖ / 2) * α := by ring
  have hterm4 : ‖α • K_α (T_ε z₀)‖ ≤ ‖z₀‖ * α := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hα, mul_comm]
    exact mul_le_mul_of_nonneg_right (T_ε.norm_tikhonovOp_apply_self_le hα z₀) hα.le
  have hterm5 : ‖α • R_α (T.adjoint (T z₀) - T_ε.adjoint (T_ε z₀))‖ ≤
      (2 * spectralNorm A + 1) * ‖z₀‖ * α := by
    set w := T.adjoint (T z₀) - T_ε.adjoint (T_ε z₀)
    have hw_le : ‖w‖ ≤ (2 * spectralNorm A + 1) * ‖z₀‖ * α :=
      norm_gram_perturb_apply_le T T_ε z₀ hε_pos hε_le hα hα_le hα_sq hdiff_le
    calc ‖α • R_α w‖
        = α * ‖R_α w‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hα]
      _ ≤ α * (‖R_α‖ * ‖w‖) := mul_le_mul_of_nonneg_left (R_α.le_opNorm w) hα.le
      _ ≤ α * (α⁻¹ * ‖w‖) := by gcongr
      _ = ‖w‖ := by rw [← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul]
      _ ≤ (2 * spectralNorm A + 1) * ‖z₀‖ * α := hw_le
  have htri :
      ‖tikhonovVecSolve A_ε α b_ε - x₀‖ ≤
        ‖K_α (b_ε - b)‖ + ‖R_α ((T_ε - T).adjoint (b - T x₀))‖ + ‖K_α ((T - T_ε) x₀)‖ +
          ‖α • K_α (T_ε z₀)‖ + ‖α • R_α (T.adjoint (T z₀) - T_ε.adjoint (T_ε z₀))‖ := by
    rw [tikhonovVecSolve_sub_pinv_decomp A A_ε b b_ε hα]
    exact norm_five_term_sub_le _ _ _ _ _
  linarith only [htri, hterm1, hterm2, hterm3, hterm4, hterm5]

/-- **Perturbed Tikhonov regularization `O(√ε)` convergence rate (spectral-norm perturbation).**
For every matrix `A : Matrix m n ℝ` and right-hand side `b : EuclideanSpace ℝ m` (with no rank or
consistency assumptions), there exists `c > 0` depending only on `(A, b)` such that whenever
`0 < ε ≤ 1`, `spectralNorm (A - A_ε) ≤ ε`, and `‖b - b_ε‖ ≤ ε`, the regularized solution
`tikhonovVecSolve A_ε √ε b_ε` satisfies
`‖tikhonovVecSolve A_ε √ε b_ε - A.pinv.toEuclideanLin b‖ ≤ c * √ε`. -/
theorem exists_tikhonovVecSolve_sub_pinv_le_of_spectralNorm {m n : Type*} [Fintype m]
    [DecidableEq m] [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ (A_ε : Matrix m n ℝ) (b_ε : EuclideanSpace ℝ m),
        spectralNorm (A - A_ε) ≤ ε → ‖b - b_ε‖ ≤ ε →
        ‖tikhonovVecSolve A_ε (Real.sqrt ε) b_ε - A.pinv.toEuclideanLin b‖ ≤
          c * Real.sqrt ε := by
  let x₀ := A.pinv.toEuclideanLin b
  let z₀ := (Aᵀ * A).pinv.toEuclideanLin x₀
  have hspec : 0 ≤ spectralNorm A := spectralNorm_nonneg A
  refine ⟨1 / 2 + ‖b - A.toEuclideanLin x₀‖ + ‖x₀‖ / 2 + (2 * spectralNorm A + 2) * ‖z₀‖,
    by positivity, fun ε hε_pos hε_le A_ε b_ε hA_err hb_err ↦
      norm_tikhonovVecSolve_sub_pinv_le_of_spectralNorm A b hε_pos hε_le hA_err hb_err⟩

open scoped Matrix.Norms.Frobenius in
/-- **Perturbed Tikhonov regularization `O(√ε)` convergence rate (Frobenius-norm perturbation).**
For every matrix `A : Matrix m n ℝ` and right-hand side `b : EuclideanSpace ℝ m`, there exists
`c > 0` depending only on `(A, b)` such that whenever `0 < ε ≤ 1`, `‖A - A_ε‖ ≤ ε` in the Frobenius
norm, and `‖b - b_ε‖ ≤ ε`, one has
`‖tikhonovVecSolve A_ε √ε b_ε - A.pinv.toEuclideanLin b‖ ≤ c * √ε`. -/
theorem exists_tikhonovVecSolve_sub_pinv_le {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ (A_ε : Matrix m n ℝ) (b_ε : EuclideanSpace ℝ m),
        ‖A - A_ε‖ ≤ ε → ‖b - b_ε‖ ≤ ε →
        ‖tikhonovVecSolve A_ε (Real.sqrt ε) b_ε - A.pinv.toEuclideanLin b‖ ≤
          c * Real.sqrt ε := by
  obtain ⟨c, hc_pos, hc⟩ := exists_tikhonovVecSolve_sub_pinv_le_of_spectralNorm A b
  exact ⟨c, hc_pos, fun ε hε_pos hε_le A_ε b_ε hA_err hb_err ↦
    hc ε hε_pos hε_le A_ε b_ε ((spectralNorm_le_frobenius_norm (A - A_ε)).trans hA_err) hb_err⟩

/-- **Perturbed Tikhonov convergence to the unique minimum-norm least-squares solution.**
For every `A : Matrix m n ℝ` and `b : EuclideanSpace ℝ m`, there exists a unique minimum-norm
least-squares solution `x₀` (`A.IsLeastSquaresSol b x₀` and `‖x₀‖ ≤ ‖y‖` for every
`A.IsLeastSquaresSol b y`, namely `A.pinv.toEuclideanLin b`) and `c > 0` such that for all
`0 < ε ≤ 1`, `spectralNorm (A - A_ε) ≤ ε`, and `‖b - b_ε‖ ≤ ε`, we have
`‖tikhonovVecSolve A_ε (Real.sqrt ε) b_ε - x₀‖ ≤ c * Real.sqrt ε`. -/
theorem exists_tikhonovVecSolve_sub_leastSquares_minNorm_le {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) :
    ∃ x₀ : EuclideanSpace ℝ n,
      (A.IsLeastSquaresSol b x₀ ∧
        ∀ y : EuclideanSpace ℝ n, A.IsLeastSquaresSol b y → ‖x₀‖ ≤ ‖y‖) ∧
      (∀ x' : EuclideanSpace ℝ n,
        (A.IsLeastSquaresSol b x' ∧
          ∀ y : EuclideanSpace ℝ n, A.IsLeastSquaresSol b y → ‖x'‖ ≤ ‖y‖) → x' = x₀) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ∀ (A_ε : Matrix m n ℝ) (b_ε : EuclideanSpace ℝ m),
          spectralNorm (A - A_ε) ≤ ε → ‖b - b_ε‖ ≤ ε →
          ‖tikhonovVecSolve A_ε (Real.sqrt ε) b_ε - x₀‖ ≤ c * Real.sqrt ε := by
  classical
  obtain ⟨x₀, hx₀, huniq⟩ := Matrix.existsUnique_isLeastSquaresSol_norm_eq A b
  have hx₀_eq : x₀ = A.pinv.toEuclideanLin b :=
    (huniq (A.pinv.toEuclideanLin b)
      ⟨isLeastSquaresSol_pinv_toEuclideanLin A b,
        fun _ hy ↦ Matrix.norm_pinv_toEuclideanLin_le hy⟩).symm
  obtain ⟨c, hc_pos, hc⟩ := exists_tikhonovVecSolve_sub_pinv_le_of_spectralNorm A b
  refine ⟨x₀, hx₀, huniq, c, hc_pos, fun ε hε_pos hε_le A_ε b_ε hA_err hb_err ↦ ?_⟩
  rw [hx₀_eq]
  exact hc ε hε_pos hε_le A_ε b_ε hA_err hb_err

/-! ### 3. Matrix-RHS Columnwise Tikhonov Solver and Regularized Matrix Inversion -/

/-- Matrix-RHS Tikhonov regularization solver `(Aᵀ * A + α • 1)⁻¹ * Aᵀ * B`. -/
noncomputable def tikhonovMatSolve {m n p : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (α : ℝ) (B : Matrix m p ℝ) : Matrix n p ℝ :=
  (Aᵀ * A + α • 1)⁻¹ * Aᵀ * B

/-- Definitional expansion of `tikhonovMatSolve`. -/
theorem tikhonovMatSolve_def {m n p : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (α : ℝ) (B : Matrix m p ℝ) :
    tikhonovMatSolve A α B = (Aᵀ * A + α • 1)⁻¹ * Aᵀ * B := by rfl

/-- Identification of the matrix-RHS Tikhonov solver `tikhonovMatSolve` with multiplication by
the canonical regularized operator `Matrix.tikhonovMatrix` from
`PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares`. -/
theorem tikhonovMatSolve_eq_tikhonovMatrix_mul {m n p : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) (α : ℝ) (B : Matrix m p ℝ) :
    tikhonovMatSolve A α B = A.tikhonovMatrix α * B := by
  simp only [tikhonovMatSolve_def, Matrix.tikhonovMatrix_def,
    conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, id_eq]

@[simp, grind =] theorem tikhonovMatSolve_zero_right {m n p : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) (α : ℝ) : tikhonovMatSolve A α (0 : Matrix m p ℝ) = 0 := by
  simp [tikhonovMatSolve_def]

/-- Each `(i, j)` entry of `tikhonovMatSolve A α B` equals the `i`-th coordinate of
`tikhonovVecSolve A α` applied to column `j` of `B`. -/
theorem tikhonovMatSolve_apply_eq_tikhonovVecSolve {m n p : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) (α : ℝ) (B : Matrix m p ℝ) (i : n) (j : p) :
    tikhonovMatSolve A α B i j =
      (tikhonovVecSolve A α (WithLp.toLp 2 fun k ↦ B k j)).ofLp i := by
  rw [tikhonovMatSolve_def, tikhonovVecSolve_def, ofLp_toLpLin, Matrix.toLin'_apply,
    mulVec_mulVec]
  simp only [Matrix.mul_apply, mulVec, dotProduct]

open scoped Matrix.Norms.Frobenius in
/-- **Columnwise matrix-RHS Tikhonov convergence rate (spectral-norm operator perturbation).**
For any `A : Matrix m n ℝ` and `B : Matrix m p ℝ`, there exists `c > 0` depending only on `(A, B)`
such that for all `0 < ε ≤ 1` and all `(A_ε, B_ε)` with `spectralNorm (A - A_ε) ≤ ε` and
`‖B - B_ε‖ ≤ ε` (in Frobenius norm),
`‖tikhonovMatSolve A_ε √ε B_ε - A.pinv * B‖ ≤ c * √ε` in Frobenius norm. -/
theorem exists_tikhonovMatSolve_sub_pinv_mul_le_of_spectralNorm {m n p : Type*} [Fintype m]
    [Fintype n] [DecidableEq n] [Fintype p] (A : Matrix m n ℝ) (B : Matrix m p ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ (A_ε : Matrix m n ℝ) (B_ε : Matrix m p ℝ),
        spectralNorm (A - A_ε) ≤ ε → ‖B - B_ε‖ ≤ ε →
        ‖tikhonovMatSolve A_ε (Real.sqrt ε) B_ε - A.pinv * B‖ ≤ c * Real.sqrt ε := by
  classical
  let bCol : p → EuclideanSpace ℝ m := fun j ↦ WithLp.toLp 2 fun k ↦ B k j
  let cCol : p → ℝ := fun j ↦
    let x₀ := A.pinv.toEuclideanLin (bCol j)
    let z₀ := (Aᵀ * A).pinv.toEuclideanLin x₀
    1 / 2 + ‖bCol j - A.toEuclideanLin x₀‖ + ‖x₀‖ / 2 + (2 * spectralNorm A + 2) * ‖z₀‖
  let Csq : ℝ := 1 + ∑ j : p, (cCol j) ^ 2
  have hCsq_pos : 0 < Csq :=
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun j _ ↦ sq_nonneg (cCol j))
  refine ⟨Real.sqrt Csq, Real.sqrt_pos.mpr hCsq_pos, fun ε hε_pos hε_le A_ε B_ε hA_err hB_err ↦ ?_⟩
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, Real.sq_sqrt hCsq_pos.le, frobenius_norm_sq_eq_sum_sq, Finset.sum_comm]
  have hcol_bound (j : p) :
      ∑ i : n, (tikhonovMatSolve A_ε (Real.sqrt ε) B_ε i j - (A.pinv * B) i j) ^ 2 ≤
        (cCol j * Real.sqrt ε) ^ 2 := by
    let bεCol : EuclideanSpace ℝ m := WithLp.toLp 2 fun k ↦ B_ε k j
    have hb_col_le : ‖bCol j - bεCol‖ ≤ ε := by
      refine (sq_le_sq₀ (norm_nonneg _) hε_pos.le).mp ?_
      have hle_frob : ‖bCol j - bεCol‖ ^ 2 ≤ ‖B - B_ε‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, frobenius_norm_sq_eq_sum_sq, Finset.sum_comm]
        have hsingle : (∑ k : m, ‖(bCol j - bεCol).ofLp k‖ ^ 2) =
            ∑ k : m, (B k j - B_ε k j) ^ 2 :=
          Finset.sum_congr rfl fun k _ ↦ by
            simp only [bCol, bεCol, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
        rw [hsingle]
        exact Finset.single_le_sum (f := fun q : p ↦ ∑ k : m, (B k q - B_ε k q) ^ 2)
          (fun q _ ↦ Finset.sum_nonneg fun k _ ↦ sq_nonneg _) (Finset.mem_univ j)
      exact hle_frob.trans (pow_le_pow_left₀ (norm_nonneg _) hB_err 2)
    have hvec := norm_tikhonovVecSolve_sub_pinv_le_of_spectralNorm A (bCol j) hε_pos hε_le
      hA_err hb_col_le
    have hsq_vec := pow_le_pow_left₀ (norm_nonneg _) hvec 2
    have hsum_eq :
        (∑ i : n, (tikhonovMatSolve A_ε (Real.sqrt ε) B_ε i j - (A.pinv * B) i j) ^ 2) =
          ‖tikhonovVecSolve A_ε (Real.sqrt ε) bεCol - A.pinv.toEuclideanLin (bCol j)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [tikhonovMatSolve_apply_eq_tikhonovVecSolve]
      have hpinv_ij : (A.pinv * B) i j = (A.pinv.toEuclideanLin (bCol j)).ofLp i := by
        simp only [bCol, ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mul_apply, mulVec, dotProduct]
      rw [hpinv_ij, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    rw [hsum_eq]
    exact hsq_vec
  calc ∑ j : p, ∑ i : n, (tikhonovMatSolve A_ε (Real.sqrt ε) B_ε i j - (A.pinv * B) i j) ^ 2
      ≤ ∑ j : p, (cCol j * Real.sqrt ε) ^ 2 := Finset.sum_le_sum fun j _ ↦ hcol_bound j
    _ = (∑ j : p, (cCol j) ^ 2) * Real.sqrt ε ^ 2 := by simp only [mul_pow, ← Finset.sum_mul]
    _ ≤ Csq * Real.sqrt ε ^ 2 :=
        mul_le_mul_of_nonneg_right (by simp only [Csq]; linarith) (sq_nonneg _)

open scoped Matrix.Norms.Frobenius in
/-- **Columnwise matrix-RHS Tikhonov convergence rate (Frobenius-norm perturbation).**
For any `A : Matrix m n ℝ` and `B : Matrix m p ℝ`, there exists `c > 0` depending only on `(A, B)`
such that whenever `0 < ε ≤ 1`, `‖A - A_ε‖ ≤ ε`, and `‖B - B_ε‖ ≤ ε` in Frobenius norm,
`‖tikhonovMatSolve A_ε √ε B_ε - A.pinv * B‖ ≤ c * √ε`. -/
theorem exists_tikhonovMatSolve_sub_pinv_mul_le {m n p : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] [Fintype p] (A : Matrix m n ℝ) (B : Matrix m p ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ (A_ε : Matrix m n ℝ) (B_ε : Matrix m p ℝ),
        ‖A - A_ε‖ ≤ ε → ‖B - B_ε‖ ≤ ε →
        ‖tikhonovMatSolve A_ε (Real.sqrt ε) B_ε - A.pinv * B‖ ≤ c * Real.sqrt ε := by
  obtain ⟨c, hc_pos, hc⟩ := exists_tikhonovMatSolve_sub_pinv_mul_le_of_spectralNorm A B
  exact ⟨c, hc_pos, fun ε hε_pos hε_le A_ε B_ε hA_err hB_err ↦
    hc ε hε_pos hε_le A_ε B_ε ((spectralNorm_le_frobenius_norm (A - A_ε)).trans hA_err) hB_err⟩

open scoped Matrix.Norms.Frobenius in
/-- **Regularized matrix inversion `O(√ε)` error bound (spectral-norm perturbation).**
For any invertible square matrix `H : Matrix n n ℝ`, there exists `c > 0` depending only on `H`
such that whenever `0 < ε ≤ 1` and `spectralNorm (H - H') ≤ ε`, the Tikhonov-regularized inverse
`(H'ᵀ * H' + √ε • 1)⁻¹ * H'ᵀ` approximates `H⁻¹` within `c * √ε` in Frobenius norm. -/
theorem exists_tikhonovMatSolve_one_sub_inv_le_of_spectralNorm {n : Type*} [Fintype n]
    [DecidableEq n] {H : Matrix n n ℝ} (hH : IsUnit H) :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ H' : Matrix n n ℝ,
      spectralNorm (H - H') ≤ ε →
      ‖(H'ᵀ * H' + Real.sqrt ε • (1 : Matrix n n ℝ))⁻¹ * H'ᵀ - H⁻¹‖ ≤ c * Real.sqrt ε := by
  obtain ⟨c, hc_pos, hc⟩ :=
    exists_tikhonovMatSolve_sub_pinv_mul_le_of_spectralNorm H (1 : Matrix n n ℝ)
  refine ⟨c, hc_pos, fun ε hε_pos hε_le H' hH_err ↦ ?_⟩
  have h1 : ‖(1 : Matrix n n ℝ) - 1‖ ≤ ε := by rw [sub_self, norm_zero]; exact hε_pos.le
  have hbound := hc ε hε_pos hε_le H' 1 hH_err h1
  simpa only [tikhonovMatSolve_def, Matrix.mul_one, IsUnit.pinv_eq_inv hH] using hbound

open scoped Matrix.Norms.Frobenius in
/-- **Regularized matrix inversion `O(√ε)` error bound (Frobenius-norm perturbation).**
For any invertible square matrix `H : Matrix n n ℝ`, there exists `c > 0` depending only on `H`
such that whenever `0 < ε ≤ 1` and `‖H - H'‖ ≤ ε` in Frobenius norm,
`‖(H'ᵀ * H' + √ε • 1)⁻¹ * H'ᵀ - H⁻¹‖ ≤ c * √ε`. -/
theorem exists_tikhonovMatSolve_one_sub_inv_le {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} (hH : IsUnit H) :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ H' : Matrix n n ℝ,
      ‖H - H'‖ ≤ ε →
      ‖(H'ᵀ * H' + Real.sqrt ε • (1 : Matrix n n ℝ))⁻¹ * H'ᵀ - H⁻¹‖ ≤ c * Real.sqrt ε := by
  obtain ⟨c, hc_pos, hc⟩ := exists_tikhonovMatSolve_one_sub_inv_le_of_spectralNorm hH
  exact ⟨c, hc_pos, fun ε hε_pos hε_le H' hH_err ↦
    hc ε hε_pos hε_le H' ((spectralNorm_le_frobenius_norm (H - H')).trans hH_err)⟩

open scoped Matrix.Norms.Frobenius in
/-- **Symmetric regularized matrix inversion `O(√ε)` error bound.**
For any invertible square matrix `H : Matrix n n ℝ`, there exists `c > 0` depending only on `H`
such that whenever `0 < ε ≤ 1` and `H' : Matrix n n ℝ` is symmetric with `‖H - H'‖ ≤ ε` in
Frobenius norm, `‖(H' ^ 2 + √ε • 1)⁻¹ * H' - H⁻¹‖ ≤ c * √ε`. -/
theorem exists_symm_tikhonov_sq_inv_sub_inv_le {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} (hH : IsUnit H) :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ H' : Matrix n n ℝ,
      H'.IsSymm → ‖H - H'‖ ≤ ε →
      ‖(H' ^ 2 + Real.sqrt ε • (1 : Matrix n n ℝ))⁻¹ * H' - H⁻¹‖ ≤ c * Real.sqrt ε := by
  obtain ⟨c, hc_pos, hc⟩ := exists_tikhonovMatSolve_one_sub_inv_le hH
  refine ⟨c, hc_pos, fun ε hε_pos hε_le H' hH'_symm hH_err ↦ ?_⟩
  have hbound := hc ε hε_pos hε_le H' hH_err
  rwa [hH'_symm.eq, ← sq] at hbound

end TikhonovRegularization

/-! ### 4. Concrete `2 × 2` Benchmark and Rate-Sharpness Witnesses -/

section BenchmarkWitnesses

/-- Closed-form evaluation on `Matrix (Fin 2) (Fin 2) ℝ`: for the rank-1 projection
`A = Matrix.of ![![1, 0], ![0, 0]]`, inconsistent vector `b = !₂[0, 1]`, and `ε`-perturbed matrix
`A_ε = Matrix.of ![![1, 0], ![0, ε]]` (`0 < ε`), the second coordinate of
`tikhonovVecSolve A_ε √ε b` equals `√ε / (1 + ε * √ε)`. -/
theorem tikhonovVecSolve_finTwo_rankOne_apply_one {ε : ℝ} (hε : 0 < ε) :
    let A_ε : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, ε]]
    let b : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
    tikhonovVecSolve A_ε (Real.sqrt ε) b 1 = Real.sqrt ε / (1 + ε * Real.sqrt ε) := by
  intro A_ε b
  have hα : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hnorm := congrFun
    (transpose_mul_self_add_smul_one_mulVec_tikhonovVecSolve A_ε hα b) 1
  have hlhs : ((A_εᵀ * A_ε + Real.sqrt ε • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ
      (tikhonovVecSolve A_ε (Real.sqrt ε) b).ofLp) 1 =
      (ε ^ 2 + Real.sqrt ε) * tikhonovVecSolve A_ε (Real.sqrt ε) b 1 := by
    simp [A_ε, Matrix.mul_apply, mulVec, dotProduct, Fin.sum_univ_two, sq]
  have hrhs : (A_εᵀ *ᵥ b.ofLp) 1 = ε := by
    simp [A_ε, b, mulVec, dotProduct, Fin.sum_univ_two]
  rw [hlhs, hrhs] at hnorm
  have hden_pos : 0 < 1 + ε * Real.sqrt ε := by positivity
  have hden2_pos : 0 < ε ^ 2 + Real.sqrt ε := by positivity
  have hsq : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε.le
  have hfac : ε ^ 2 + Real.sqrt ε = Real.sqrt ε * (1 + ε * Real.sqrt ε) := by
    calc ε ^ 2 + Real.sqrt ε
        = ε * (Real.sqrt ε * Real.sqrt ε) + Real.sqrt ε := by rw [hsq, sq]
      _ = Real.sqrt ε * (1 + ε * Real.sqrt ε) := by ring
  rw [eq_div_iff hden_pos.ne']
  apply mul_left_cancel₀ hα.ne'
  calc Real.sqrt ε * (tikhonovVecSolve A_ε (Real.sqrt ε) b 1 * (1 + ε * Real.sqrt ε))
      = (Real.sqrt ε * (1 + ε * Real.sqrt ε)) * tikhonovVecSolve A_ε (Real.sqrt ε) b 1 := by ring
    _ = (ε ^ 2 + Real.sqrt ε) * tikhonovVecSolve A_ε (Real.sqrt ε) b 1 := by rw [← hfac]
    _ = ε := hnorm
    _ = Real.sqrt ε * Real.sqrt ε := hsq.symm

open scoped Matrix.Norms.Frobenius in
/-- **Non-vacuity and `O(√ε)` rate-sharpness witness on `Matrix (Fin 2) (Fin 2) ℝ`.**
For `A = Matrix.of ![![1, 0], ![0, 0]]`, `b = !₂[0, 1]`, and `A_ε = Matrix.of ![![1, 0], ![0, ε]]`,
every `ε ∈ (0, 1]` satisfies the perturbation hypotheses `‖A - A_ε‖ ≤ ε` and `‖b - b‖ ≤ ε`, while
`(1 / 2) * √ε ≤ ‖tikhonovVecSolve A_ε √ε b - A.pinv.toEuclideanLin b‖`, confirming that the
`√ε` exponent cannot be improved for general rank-deficient systems. -/
theorem tikhonovVecSolve_finTwo_rankOne_rate_sharp {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
    let A_ε : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, ε]]
    let b : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
    ‖A - A_ε‖ ≤ ε ∧ ‖b - b‖ ≤ ε ∧
      (1 / 2) * Real.sqrt ε ≤
        ‖tikhonovVecSolve A_ε (Real.sqrt ε) b - A.pinv.toEuclideanLin b‖ := by
  intro A A_ε b
  refine ⟨?_, ?_, ?_⟩
  · refine (sq_le_sq₀ (norm_nonneg _) hε_pos.le).mp ?_
    rw [frobenius_norm_sq_eq_sum_sq]; simp [A, A_ε, Fin.sum_univ_two]
  · simp [hε_pos.le]
  · have hx₀ : A.pinv.toEuclideanLin b = 0 := by
      rw [show A = Matrix.of ![![(1 : ℝ), 0], ![0, 0]] from rfl, pinv_fin_two_proj]
      ext i; fin_cases i <;> simp [b, toLpLin_apply]
    rw [hx₀, sub_zero]
    have hcoord_le : |tikhonovVecSolve A_ε (Real.sqrt ε) b 1| ≤
        ‖tikhonovVecSolve A_ε (Real.sqrt ε) b‖ := by
      simpa only [Real.norm_eq_abs] using
        PiLp.norm_apply_le (tikhonovVecSolve A_ε (Real.sqrt ε) b) (1 : Fin 2)
    have hval := tikhonovVecSolve_finTwo_rankOne_apply_one hε_pos
    change tikhonovVecSolve A_ε (Real.sqrt ε) b 1 = Real.sqrt ε / (1 + ε * Real.sqrt ε) at hval
    rw [hval, abs_of_pos (by positivity)] at hcoord_le
    have hrt_le : Real.sqrt ε ≤ 1 := Real.sqrt_le_one.mpr hε_le
    have hden_le : 1 + ε * Real.sqrt ε ≤ 2 := by nlinarith
    have hden_pos : 0 < 1 + ε * Real.sqrt ε := by positivity
    have hlower : (1 / 2) * Real.sqrt ε ≤ Real.sqrt ε / (1 + ε * Real.sqrt ε) := by
      rw [le_div_iff₀ hden_pos]; nlinarith [Real.sqrt_nonneg ε]
    exact hlower.trans hcoord_le

end BenchmarkWitnesses

end Papers.arxiv_2609_32505
