module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandru Meterez, Pranav Ajit Nair, Depen
   Morwani, Cengiz Pehlevan, Sham Kakade, Alex Damian, "A Defense of the Quadratic Model",
   arXiv:2607.21716 (v1), https://arxiv.org/abs/2607.21716v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.PSeries
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The Hessian of Large Language Models: Spectrum, Quadrature, Eigenvectors, and Source Conditions

This module formalizes Section 4 ("The Hessian of LLMs") of *A Defense of the Quadratic Model*
(arXiv:2607.21716v1) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_21716.adamPreconditioner`,
  `Papers.arxiv_2607_21716.preconditionedHessian`,
  `Papers.arxiv_2607_21716.symmetrizedPreconditionedHessian`,
  `Papers.arxiv_2607_21716.preconditionedHessian_eq_similarity`,
  `Papers.arxiv_2607_21716.preconditionedHessian_eigenvector_iff`:
  Adam preconditioner $P = \mathrm{diag}[\sqrt{\nu} + \epsilon]$, $H_P := P^{-1} H$,
  $P^{-1/2} H P^{-1/2}$, and similarity.
* `Papers.arxiv_2607_21716.spectralWeight`,
  `Papers.arxiv_2607_21716.spectralDistributionEval`,
  `Papers.arxiv_2607_21716.IsOrthonormalEigenbasis`,
  `Papers.arxiv_2607_21716.spectralDistributionEval_pow_eq_quadForm`:
  Reweighted empirical spectral distribution $\mu(v)$ and isotropic random probe expectation.
* `Papers.arxiv_2607_21716.lanczosRitzWeight`,
  `Papers.arxiv_2607_21716.lanczosRitzVectorMatrix`,
  `Papers.arxiv_2607_21716.lanczosQuadEval`,
  `Papers.arxiv_2607_21716.lanczosQuadEval_moment_matching`:
  Algorithm 1 (Lanczos quadrature) and exact $2m - 1$ moment matching.
* `Papers.arxiv_2607_21716.gaussRadauGamma`, `Papers.arxiv_2607_21716.gaussRadauMatrix`,
  `Papers.arxiv_2607_21716.gaussRadauMatrix_mulVec_eigenvector`,
  `Papers.arxiv_2607_21716.gaussRadauIMinus`, `Papers.arxiv_2607_21716.gaussRadauIPlus`:
  Algorithm 2 (Gauss-Radau quadrature), exact target eigenvalue theorem, and spectral index bounds.
* `Papers.arxiv_2607_21716.unembedBasisVec`,
  `Papers.arxiv_2607_21716.neuralCollapseUnembedHessian`,
  `Papers.arxiv_2607_21716.layerMass`, `Papers.arxiv_2607_21716.sum_layerMass_partition`:
  Neural collapse rank-$V$ unembedding Hessian and eigenvector parameter-block mass conservation.
* `Papers.arxiv_2607_21716.quadraticObjective_sub_eq_sum_source`,
  `Papers.arxiv_2607_21716.quadraticObjective_sub_eq_sum_preconditioned_source`,
  `Papers.arxiv_2607_21716.summable_powerLawSourceTerm_iff`:
  Source condition excess loss decomposition, preconditioned generalization, and $\beta > 1$
  summability threshold.

## Source correspondence

* Section 4 preamble (lines 256–264): `adamPreconditioner`, `preconditionedHessian`,
  `symmetrizedPreconditionedHessian`, `preconditionedHessian_eq_similarity`.
* Section 4.1 (lines 267–324, 381–383): `spectralDistributionEval`,
  `lanczosQuadEval_moment_matching`, `gaussRadauMatrix_mulVec_eigenvector`.
* Section 4.2.1 & 4.3 (lines 389–421): `neuralCollapseUnembedHessian`, `layerMass`.
* Section 4.4, Eq. (1) (lines 430–442): `quadraticObjective_sub_eq_sum_source`,
  `quadraticObjective_sub_eq_sum_preconditioned_source`, `summable_powerLawSourceTerm_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_21716
open Matrix BigOperators
variable {ι : Type*}

/-! ### 1. Adam Preconditioner and Symmetrized Preconditioned Hessian -/

/-- Diagonal entry $\sqrt{\nu_i} + \epsilon$ of the Adam preconditioner $P$. -/
noncomputable def adamDiagEntry (ν : ι → ℝ) (ε : ℝ) (i : ι) : ℝ := Real.sqrt (ν i) + ε
theorem adamDiagEntry_def (ν : ι → ℝ) (ε : ℝ) :
    adamDiagEntry ν ε = fun i ↦ Real.sqrt (ν i) + ε := rfl
@[simp, grind =] theorem adamDiagEntry_apply (ν : ι → ℝ) (ε : ℝ) (i : ι) :
    adamDiagEntry ν ε i = Real.sqrt (ν i) + ε := rfl
theorem adamDiagEntry_pos (ν : ι → ℝ) {ε : ℝ} (hε : 0 < ε) (i : ι) : 0 < adamDiagEntry ν ε i :=
  add_pos_of_nonneg_of_pos (Real.sqrt_nonneg (ν i)) hε
theorem adamDiagEntry_ne_zero (ν : ι → ℝ) {ε : ℝ} (hε : 0 < ε) (i : ι) :
    adamDiagEntry ν ε i ≠ 0 := (adamDiagEntry_pos ν hε i).ne'
theorem sqrt_adamDiagEntry_pos (ν : ι → ℝ) {ε : ℝ} (hε : 0 < ε) (i : ι) :
    0 < Real.sqrt (adamDiagEntry ν ε i) := Real.sqrt_pos.mpr (adamDiagEntry_pos ν hε i)
theorem sqrt_adamDiagEntry_ne_zero (ν : ι → ℝ) {ε : ℝ} (hε : 0 < ε) (i : ι) :
    Real.sqrt (adamDiagEntry ν ε i) ≠ 0 := (sqrt_adamDiagEntry_pos ν hε i).ne'

section AdamDiagonal
variable [DecidableEq ι]
/-- The Adam diagonal preconditioner $P := \mathrm{diag}[\sqrt{\nu} + \epsilon]$. -/
noncomputable def adamPreconditioner (ν : ι → ℝ) (ε : ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal (adamDiagEntry ν ε)
theorem adamPreconditioner_def (ν : ι → ℝ) (ε : ℝ) :
    adamPreconditioner ν ε = Matrix.diagonal (adamDiagEntry ν ε) := rfl
@[simp, grind =] theorem adamPreconditioner_apply_same (ν : ι → ℝ) (ε : ℝ) (i : ι) :
    adamPreconditioner ν ε i i = adamDiagEntry ν ε i := Matrix.diagonal_apply_eq _ i
/-- Inverse Adam preconditioner $P^{-1} = \mathrm{diag}[(\sqrt{\nu} + \epsilon)^{-1}]$. -/
noncomputable def adamInvPreconditioner (ν : ι → ℝ) (ε : ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal (fun i ↦ (adamDiagEntry ν ε i)⁻¹)
theorem adamInvPreconditioner_def (ν : ι → ℝ) (ε : ℝ) :
    adamInvPreconditioner ν ε = Matrix.diagonal (fun i ↦ (adamDiagEntry ν ε i)⁻¹) := rfl
@[simp, grind =] theorem adamInvPreconditioner_apply_same (ν : ι → ℝ) (ε : ℝ) (i : ι) :
    adamInvPreconditioner ν ε i i = (adamDiagEntry ν ε i)⁻¹ := Matrix.diagonal_apply_eq _ i
/-- The square-root Adam preconditioner $P^{1/2} = \mathrm{diag}[\sqrt{\sqrt{\nu} + \epsilon}]$. -/
noncomputable def adamHalfPreconditioner (ν : ι → ℝ) (ε : ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal (fun i ↦ Real.sqrt (adamDiagEntry ν ε i))
theorem adamHalfPreconditioner_def (ν : ι → ℝ) (ε : ℝ) :
    adamHalfPreconditioner ν ε = Matrix.diagonal (fun i ↦ Real.sqrt (adamDiagEntry ν ε i)) := rfl
@[simp, grind =] theorem adamHalfPreconditioner_apply_same (ν : ι → ℝ) (ε : ℝ) (i : ι) :
    adamHalfPreconditioner ν ε i i = Real.sqrt (adamDiagEntry ν ε i) :=
  Matrix.diagonal_apply_eq _ i
/-- Inverse square-root Adam preconditioner
$P^{-1/2} = \mathrm{diag}[(\sqrt{\sqrt{\nu} + \epsilon})^{-1}]$. -/
noncomputable def adamInvHalfPreconditioner (ν : ι → ℝ) (ε : ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal (fun i ↦ (Real.sqrt (adamDiagEntry ν ε i))⁻¹)
theorem adamInvHalfPreconditioner_def (ν : ι → ℝ) (ε : ℝ) :
    adamInvHalfPreconditioner ν ε =
      Matrix.diagonal (fun i ↦ (Real.sqrt (adamDiagEntry ν ε i))⁻¹) := rfl
@[simp, grind =] theorem adamInvHalfPreconditioner_apply_same (ν : ι → ℝ) (ε : ℝ) (i : ι) :
    adamInvHalfPreconditioner ν ε i i = (Real.sqrt (adamDiagEntry ν ε i))⁻¹ :=
  Matrix.diagonal_apply_eq _ i
@[simp, grind =] theorem adamPreconditioner_transpose (ν : ι → ℝ) (ε : ℝ) :
    (adamPreconditioner ν ε)ᵀ = adamPreconditioner ν ε := Matrix.diagonal_transpose _
@[simp, grind =] theorem adamInvPreconditioner_transpose (ν : ι → ℝ) (ε : ℝ) :
    (adamInvPreconditioner ν ε)ᵀ = adamInvPreconditioner ν ε := Matrix.diagonal_transpose _
@[simp, grind =] theorem adamHalfPreconditioner_transpose (ν : ι → ℝ) (ε : ℝ) :
    (adamHalfPreconditioner ν ε)ᵀ = adamHalfPreconditioner ν ε := Matrix.diagonal_transpose _
@[simp, grind =] theorem adamInvHalfPreconditioner_transpose (ν : ι → ℝ) (ε : ℝ) :
    (adamInvHalfPreconditioner ν ε)ᵀ = adamInvHalfPreconditioner ν ε := Matrix.diagonal_transpose _

variable [Fintype ι]

theorem adamPreconditioner_mul_inv (ν : ι → ℝ) {ε : ℝ} (hε : 0 < ε) :
    adamPreconditioner ν ε * adamInvPreconditioner ν ε = 1 := by
  rw [adamPreconditioner_def, adamInvPreconditioner_def, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with i; exact mul_inv_cancel₀ (adamDiagEntry_ne_zero ν hε i)
theorem adamInvPreconditioner_mul (ν : ι → ℝ) {ε : ℝ} (hε : 0 < ε) :
    adamInvPreconditioner ν ε * adamPreconditioner ν ε = 1 := by
  rw [adamPreconditioner_def, adamInvPreconditioner_def, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with i; exact inv_mul_cancel₀ (adamDiagEntry_ne_zero ν hε i)
theorem adamHalfPreconditioner_sq (ν : ι → ℝ) {ε : ℝ} (hε : 0 < ε) :
    adamHalfPreconditioner ν ε * adamHalfPreconditioner ν ε = adamPreconditioner ν ε := by
  rw [adamHalfPreconditioner_def, adamPreconditioner_def, Matrix.diagonal_mul_diagonal]
  congr 1 with i; exact Real.mul_self_sqrt (adamDiagEntry_pos ν hε i).le
theorem adamInvHalfPreconditioner_sq (ν : ι → ℝ) {ε : ℝ} (hε : 0 < ε) :
    adamInvHalfPreconditioner ν ε * adamInvHalfPreconditioner ν ε = adamInvPreconditioner ν ε := by
  rw [adamInvHalfPreconditioner_def, adamInvPreconditioner_def, Matrix.diagonal_mul_diagonal]
  congr 1 with i; rw [← mul_inv, Real.mul_self_sqrt (adamDiagEntry_pos ν hε i).le]
theorem adamHalf_mul_invHalf (ν : ι → ℝ) {ε : ℝ} (hε : 0 < ε) :
    adamHalfPreconditioner ν ε * adamInvHalfPreconditioner ν ε = 1 := by
  rw [adamHalfPreconditioner_def, adamInvHalfPreconditioner_def, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with i; exact mul_inv_cancel₀ (sqrt_adamDiagEntry_ne_zero ν hε i)
theorem adamInvHalf_mul_half (ν : ι → ℝ) {ε : ℝ} (hε : 0 < ε) :
    adamInvHalfPreconditioner ν ε * adamHalfPreconditioner ν ε = 1 := by
  rw [adamHalfPreconditioner_def, adamInvHalfPreconditioner_def, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with i; exact inv_mul_cancel₀ (sqrt_adamDiagEntry_ne_zero ν hε i)
/-- The preconditioned Hessian $H_P := P^{-1} H$. -/
noncomputable def preconditionedHessian (ν : ι → ℝ) (ε : ℝ) (H : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  adamInvPreconditioner ν ε * H
theorem preconditionedHessian_def (ν : ι → ℝ) (ε : ℝ) (H : Matrix ι ι ℝ) :
    preconditionedHessian ν ε H = adamInvPreconditioner ν ε * H := rfl
/-- The symmetrized preconditioned Hessian $P^{-1/2} H P^{-1/2}$. -/
noncomputable def symmetrizedPreconditionedHessian (ν : ι → ℝ) (ε : ℝ) (H : Matrix ι ι ℝ) :
    Matrix ι ι ℝ :=
  adamInvHalfPreconditioner ν ε * H * adamInvHalfPreconditioner ν ε
theorem symmetrizedPreconditionedHessian_def (ν : ι → ℝ) (ε : ℝ) (H : Matrix ι ι ℝ) :
    symmetrizedPreconditionedHessian ν ε H =
      adamInvHalfPreconditioner ν ε * H * adamInvHalfPreconditioner ν ε := rfl
/-- When $H$ is symmetric, $P^{-1/2} H P^{-1/2}$ is symmetric. -/
theorem symmetrizedPreconditionedHessian_isHermitian (ν : ι → ℝ) (ε : ℝ)
    {H : Matrix ι ι ℝ} (hH : H.IsHermitian) :
    (symmetrizedPreconditionedHessian ν ε H).IsHermitian := by
  have hHt : Hᵀ = H := by simpa using hH.eq
  change (symmetrizedPreconditionedHessian ν ε H)ᵀ = symmetrizedPreconditionedHessian ν ε H
  rw [symmetrizedPreconditionedHessian_def, Matrix.transpose_mul, Matrix.transpose_mul,
    adamInvHalfPreconditioner_transpose, hHt, Matrix.mul_assoc]
/-- When $G$ is positive semidefinite, $P^{-1/2} G P^{-1/2}$ is positive semidefinite. -/
theorem symmetrizedPreconditionedHessian_posSemidef (ν : ι → ℝ) (ε : ℝ)
    {G : Matrix ι ι ℝ} (hG : G.PosSemidef) :
    (symmetrizedPreconditionedHessian ν ε G).PosSemidef := by
  rw [symmetrizedPreconditionedHessian_def]
  simpa [adamInvHalfPreconditioner_transpose] using
    hG.mul_mul_conjTranspose_same (adamInvHalfPreconditioner ν ε)
/-- Similarity $H_P = P^{-1/2} (P^{-1/2} H P^{-1/2}) P^{1/2}$. -/
theorem preconditionedHessian_eq_similarity (ν : ι → ℝ) {ε : ℝ} (hε : 0 < ε) (H : Matrix ι ι ℝ) :
    preconditionedHessian ν ε H =
      adamInvHalfPreconditioner ν ε * symmetrizedPreconditionedHessian ν ε H *
        adamHalfPreconditioner ν ε := by
  rw [preconditionedHessian_def, symmetrizedPreconditionedHessian_def,
    ← adamInvHalfPreconditioner_sq ν hε]
  calc (adamInvHalfPreconditioner ν ε * adamInvHalfPreconditioner ν ε) * H =
      adamInvHalfPreconditioner ν ε * (adamInvHalfPreconditioner ν ε * H) *
        (adamInvHalfPreconditioner ν ε * adamHalfPreconditioner ν ε) := by
        rw [adamInvHalf_mul_half ν hε, Matrix.mul_one, Matrix.mul_assoc]
    _ = adamInvHalfPreconditioner ν ε *
          (adamInvHalfPreconditioner ν ε * H * adamInvHalfPreconditioner ν ε) *
          adamHalfPreconditioner ν ε := by simp only [Matrix.mul_assoc]
/-- Inverse similarity identity $P^{-1/2} H P^{-1/2} = P^{1/2} H_P P^{-1/2}$. -/
theorem symmetrizedPreconditionedHessian_eq_similarity (ν : ι → ℝ) {ε : ℝ} (hε : 0 < ε)
    (H : Matrix ι ι ℝ) :
    symmetrizedPreconditionedHessian ν ε H =
      adamHalfPreconditioner ν ε * preconditionedHessian ν ε H *
        adamInvHalfPreconditioner ν ε := by
  rw [preconditionedHessian_eq_similarity ν hε H]
  calc symmetrizedPreconditionedHessian ν ε H =
      (adamHalfPreconditioner ν ε * adamInvHalfPreconditioner ν ε) *
        symmetrizedPreconditionedHessian ν ε H *
        (adamHalfPreconditioner ν ε * adamInvHalfPreconditioner ν ε) := by
        rw [adamHalf_mul_invHalf ν hε, Matrix.one_mul, Matrix.mul_one]
    _ = adamHalfPreconditioner ν ε *
          (adamInvHalfPreconditioner ν ε * symmetrizedPreconditionedHessian ν ε H *
            adamHalfPreconditioner ν ε) *
          adamInvHalfPreconditioner ν ε := by simp only [Matrix.mul_assoc]
/-- Similarity between $P^{-1/2} H P^{-1/2}$ and $H_P = P^{-1} H$ preserves eigenvalues. -/
theorem preconditionedHessian_eigenvector_iff (ν : ι → ℝ) {ε : ℝ} (hε : 0 < ε)
    (H : Matrix ι ι ℝ) (μ : ℝ) (u : ι → ℝ) :
    symmetrizedPreconditionedHessian ν ε H *ᵥ u = μ • u ↔
      preconditionedHessian ν ε H *ᵥ (adamInvHalfPreconditioner ν ε *ᵥ u) =
        μ • (adamInvHalfPreconditioner ν ε *ᵥ u) := by
  constructor <;> intro hu
  · rw [preconditionedHessian_eq_similarity ν hε H, Matrix.mulVec_mulVec,
      Matrix.mul_assoc (adamInvHalfPreconditioner ν ε * symmetrizedPreconditionedHessian ν ε H),
      adamHalf_mul_invHalf ν hε, Matrix.mul_one, ← Matrix.mulVec_mulVec, hu, Matrix.mulVec_smul]
  · rw [symmetrizedPreconditionedHessian_eq_similarity ν hε H, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, hu, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      adamHalf_mul_invHalf ν hε, Matrix.one_mulVec]
/-- Trace invariance between $H_P$ and $P^{-1/2} H P^{-1/2}$. -/
theorem trace_preconditionedHessian (ν : ι → ℝ) {ε : ℝ} (hε : 0 < ε) (H : Matrix ι ι ℝ) :
    (preconditionedHessian ν ε H).trace = (symmetrizedPreconditionedHessian ν ε H).trace := by
  rw [preconditionedHessian_eq_similarity ν hε H, Matrix.trace_mul_cycle,
    adamHalf_mul_invHalf ν hε, Matrix.one_mul]
/-- Determinant invariance between $H_P$ and $P^{-1/2} H P^{-1/2}$. -/
theorem det_preconditionedHessian (ν : ι → ℝ) {ε : ℝ} (hε : 0 < ε) (H : Matrix ι ι ℝ) :
    (preconditionedHessian ν ε H).det = (symmetrizedPreconditionedHessian ν ε H).det := by
  rw [preconditionedHessian_eq_similarity ν hε H, Matrix.det_mul, Matrix.det_mul]
  calc (adamInvHalfPreconditioner ν ε).det * (symmetrizedPreconditionedHessian ν ε H).det *
        (adamHalfPreconditioner ν ε).det =
      ((adamInvHalfPreconditioner ν ε).det * (adamHalfPreconditioner ν ε).det) *
        (symmetrizedPreconditionedHessian ν ε H).det := by ring
    _ = (symmetrizedPreconditionedHessian ν ε H).det := by
      rw [← Matrix.det_mul, adamInvHalf_mul_half ν hε, Matrix.det_one, one_mul]
end AdamDiagonal

/-! ### 2. Weighted Empirical Spectral Distribution and Isotropic Random Probes -/

section SpectralDistribution
variable [Fintype ι]
/-- Spectral weight $(v \cdot u_i)^2$ assigned to the $i$-th eigenvector $u_i$ by a probe $v$. -/
def spectralWeight (u : ι → (ι → ℝ)) (v : ι → ℝ) (i : ι) : ℝ := (v ⬝ᵥ u i) ^ 2
theorem spectralWeight_def (u : ι → (ι → ℝ)) (v : ι → ℝ) :
    spectralWeight u v = fun i ↦ (v ⬝ᵥ u i) ^ 2 := rfl
@[simp, grind =] theorem spectralWeight_apply (u : ι → (ι → ℝ)) (v : ι → ℝ) (i : ι) :
    spectralWeight u v i = (v ⬝ᵥ u i) ^ 2 := rfl
theorem spectralWeight_nonneg (u : ι → (ι → ℝ)) (v : ι → ℝ) (i : ι) :
    0 ≤ spectralWeight u v i := sq_nonneg (v ⬝ᵥ u i)
/-- Evaluation $\mu(v)(f) := \sum_{i=1}^p (v \cdot u_i)^2 f(\lambda_i)$ of $\mu(v)$. -/
def spectralDistributionEval (u : ι → (ι → ℝ)) (lam : ι → ℝ) (v : ι → ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑ i : ι, spectralWeight u v i * f (lam i)
theorem spectralDistributionEval_def (u : ι → (ι → ℝ)) (lam : ι → ℝ) (v : ι → ℝ) (f : ℝ → ℝ) :
    spectralDistributionEval u lam v f = ∑ i : ι, spectralWeight u v i * f (lam i) := rfl
@[simp, grind =] theorem spectralDistributionEval_apply (u : ι → (ι → ℝ)) (lam : ι → ℝ)
    (v : ι → ℝ) (f : ℝ → ℝ) :
    spectralDistributionEval u lam v f = ∑ i : ι, (v ⬝ᵥ u i) ^ 2 * f (lam i) := rfl
/-- Parseval identity for spectral weights: if $v = \sum_i (v \cdot u_i) u_i$, then
$\sum_i (v \cdot u_i)^2 = v \cdot v$. -/
theorem sum_spectralWeight_eq_dotProduct {u : ι → (ι → ℝ)} {v : ι → ℝ}
    (hv : v = ∑ i : ι, (v ⬝ᵥ u i) • u i) : ∑ i : ι, spectralWeight u v i = v ⬝ᵥ v := by
  calc ∑ i : ι, spectralWeight u v i = v ⬝ᵥ ∑ i : ι, (v ⬝ᵥ u i) • u i := by
        rw [dotProduct_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [spectralWeight_apply, dotProduct_smul, smul_eq_mul, sq]
    _ = v ⬝ᵥ v := by rw [← hv]
/-- For a unit probe vector $v \in S^{p-1}$, the spectral weights $(v \cdot u_i)^2$ sum to $1$. -/
theorem sum_spectralWeight_eq_one {u : ι → (ι → ℝ)} {v : ι → ℝ}
    (hv : v = ∑ i : ι, (v ⬝ᵥ u i) • u i) (hunit : v ⬝ᵥ v = 1) :
    ∑ i : ι, spectralWeight u v i = 1 := by rw [sum_spectralWeight_eq_dotProduct hv, hunit]

variable [DecidableEq ι]
/-- Predicate stating that `u` is an orthonormal eigenbasis of `H` with eigenvalues `lam`. -/
def IsOrthonormalEigenbasis (H : Matrix ι ι ℝ) (u : ι → (ι → ℝ)) (lam : ι → ℝ) : Prop :=
  (∀ i j : ι, u i ⬝ᵥ u j = if i = j then 1 else 0) ∧ (∀ i : ι, H *ᵥ u i = lam i • u i)
theorem isOrthonormalEigenbasis_def (H : Matrix ι ι ℝ) (u : ι → (ι → ℝ)) (lam : ι → ℝ) :
    IsOrthonormalEigenbasis H u lam ↔
      (∀ i j : ι, u i ⬝ᵥ u j = if i = j then 1 else 0) ∧
        (∀ i : ι, H *ᵥ u i = lam i • u i) := Iff.rfl
/-- Action of $H^k$ on an eigenvector $u_i$ with eigenvalue $\lambda_i$. -/
theorem orthonormalEigenbasis_pow_mulVec {H : Matrix ι ι ℝ} {u : ι → (ι → ℝ)} {lam : ι → ℝ}
    (hbasis : IsOrthonormalEigenbasis H u lam) (i : ι) (k : ℕ) :
    (H ^ k) *ᵥ u i = (lam i ^ k) • u i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hbasis.2 i, smul_smul,
      ← pow_succ]
/-- The $k$-th moment of $\mu(v)$ equals the quadratic form $v^\top H^k v$. -/
theorem spectralDistributionEval_pow_eq_quadForm {H : Matrix ι ι ℝ} {u : ι → (ι → ℝ)}
    {lam : ι → ℝ} (hbasis : IsOrthonormalEigenbasis H u lam) {v : ι → ℝ}
    (hv : v = ∑ i : ι, (v ⬝ᵥ u i) • u i) (k : ℕ) :
    spectralDistributionEval u lam v (fun x ↦ x ^ k) = v ⬝ᵥ ((H ^ k) *ᵥ v) := by
  have hmul : (H ^ k) *ᵥ v = ∑ i : ι, ((v ⬝ᵥ u i) * (lam i ^ k)) • u i := by
    conv_lhs => rw [hv]
    rw [Matrix.mulVec_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Matrix.mulVec_smul, orthonormalEigenbasis_pow_mulVec hbasis i k, smul_smul]
  rw [hmul, dotProduct_sum, spectralDistributionEval_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [dotProduct_smul, smul_eq_mul, sq]; ring
/-- Expected spectral weight $u_i^\top (\frac{1}{p} I) u_i$ under an isotropic random probe. -/
noncomputable def isotropicExpectedSpectralWeight (u : ι → (ι → ℝ)) (i : ι) : ℝ :=
  u i ⬝ᵥ (((1 / (Fintype.card ι : ℝ)) • (1 : Matrix ι ι ℝ)) *ᵥ u i)
theorem isotropicExpectedSpectralWeight_def (u : ι → (ι → ℝ)) (i : ι) :
    isotropicExpectedSpectralWeight u i =
      u i ⬝ᵥ (((1 / (Fintype.card ι : ℝ)) • (1 : Matrix ι ι ℝ)) *ᵥ u i) := rfl
@[simp, grind =] theorem isotropicExpectedSpectralWeight_eq {u : ι → (ι → ℝ)} {i : ι}
    (hui : u i ⬝ᵥ u i = 1) :
    isotropicExpectedSpectralWeight u i = 1 / (Fintype.card ι : ℝ) := by
  rw [isotropicExpectedSpectralWeight_def, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, hui, smul_eq_mul, mul_one]
/-- Under an isotropic random probe $v_0 \sim S^{p-1}$, $\mathbb{E}_{v_0} \mu(v_0)$ is the
empirical spectral distribution of $H$. -/
theorem isotropicExpectedSpectralEval_eq_empirical {u : ι → (ι → ℝ)}
    (hu : ∀ i : ι, u i ⬝ᵥ u i = 1) (lam : ι → ℝ) (f : ℝ → ℝ) :
    (∑ i : ι, isotropicExpectedSpectralWeight u i * f (lam i)) =
      (1 / (Fintype.card ι : ℝ)) * ∑ i : ι, f (lam i) := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [isotropicExpectedSpectralWeight_eq (hu i)]
end SpectralDistribution

/-! ### 3. Algorithm 1: Lanczos Quadrature and Exact $2m - 1$ Moment Matching -/

section Lanczos
variable {m : ℕ}
/-- The $i$-th Lanczos Ritz weight $\omega_i := U_{0, i}^2$ from the first row of $U$. -/
def lanczosRitzWeight [NeZero m] (U : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) : ℝ := (U 0 i) ^ 2
theorem lanczosRitzWeight_def [NeZero m] (U : Matrix (Fin m) (Fin m) ℝ) :
    lanczosRitzWeight U = fun i ↦ (U 0 i) ^ 2 := rfl
@[simp, grind =] theorem lanczosRitzWeight_apply [NeZero m] (U : Matrix (Fin m) (Fin m) ℝ)
    (i : Fin m) : lanczosRitzWeight U i = (U 0 i) ^ 2 := rfl
theorem lanczosRitzWeight_nonneg [NeZero m] (U : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) :
    0 ≤ lanczosRitzWeight U i := sq_nonneg (U 0 i)
/-- The Lanczos Ritz weights $\omega_1, \ldots, \omega_m$ sum to $1$ whenever $U U^\top = I$. -/
theorem sum_lanczosRitzWeight_eq_one [NeZero m] {U : Matrix (Fin m) (Fin m) ℝ}
    (hU : U * Uᵀ = 1) : ∑ i : Fin m, lanczosRitzWeight U i = 1 := by
  have h00 := congrArg (fun M : Matrix (Fin m) (Fin m) ℝ ↦ M 0 0) hU
  dsimp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h00
  exact (Finset.sum_congr rfl fun i _ ↦ sq (U 0 i)).trans h00
/-- The matrix $V := Q U$ of Ritz vectors from the Lanczos basis $Q$ and eigenvectors $U$. -/
def lanczosRitzVectorMatrix (Q : Matrix ι (Fin m) ℝ) (U : Matrix (Fin m) (Fin m) ℝ) :
    Matrix ι (Fin m) ℝ := Q * U
theorem lanczosRitzVectorMatrix_def (Q : Matrix ι (Fin m) ℝ) (U : Matrix (Fin m) (Fin m) ℝ) :
    lanczosRitzVectorMatrix Q U = Q * U := rfl
@[simp, grind =] theorem lanczosRitzVectorMatrix_apply (Q : Matrix ι (Fin m) ℝ)
    (U : Matrix (Fin m) (Fin m) ℝ) (l : ι) (i : Fin m) :
    lanczosRitzVectorMatrix Q U l i = ∑ j : Fin m, Q l j * U j i := rfl
/-- Orthonormality of $Q^\top Q = I$ and $U^\top U = I$ implies $(Q U)^\top (Q U) = I$. -/
theorem lanczosRitzVectorMatrix_orthonormal [Fintype ι] {Q : Matrix ι (Fin m) ℝ}
    {U : Matrix (Fin m) (Fin m) ℝ} (hQ : Qᵀ * Q = 1) (hU : Uᵀ * U = 1) :
    (lanczosRitzVectorMatrix Q U)ᵀ * lanczosRitzVectorMatrix Q U = 1 := by
  calc (Q * U)ᵀ * (Q * U) = Uᵀ * (Qᵀ * Q) * U := by
        rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hQ, Matrix.mul_one, hU]
/-- Evaluation $\sum_{i=1}^m \omega_i f(\vartheta_i)$ of the $m$-point Lanczos quadrature rule. -/
def lanczosQuadEval [NeZero m] (U : Matrix (Fin m) (Fin m) ℝ) (ϑ : Fin m → ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑ i : Fin m, lanczosRitzWeight U i * f (ϑ i)
theorem lanczosQuadEval_def [NeZero m] (U : Matrix (Fin m) (Fin m) ℝ) (ϑ : Fin m → ℝ)
    (f : ℝ → ℝ) : lanczosQuadEval U ϑ f = ∑ i : Fin m, lanczosRitzWeight U i * f (ϑ i) := rfl
@[simp, grind =] theorem lanczosQuadEval_apply [NeZero m] (U : Matrix (Fin m) (Fin m) ℝ)
    (ϑ : Fin m → ℝ) (f : ℝ → ℝ) :
    lanczosQuadEval U ϑ f = ∑ i : Fin m, (U 0 i) ^ 2 * f (ϑ i) := rfl
/-- Cumulative spectral index $i_j := p \sum_{k < j} \omega_k$ used in Lanczos spectral plots. -/
def lanczosCumulativeIndex [NeZero m] (p : ℕ) (U : Matrix (Fin m) (Fin m) ℝ) (j : ℕ) : ℝ :=
  (p : ℝ) * ∑ k : Fin m with k.val < j, lanczosRitzWeight U k
theorem lanczosCumulativeIndex_def [NeZero m] (p : ℕ) (U : Matrix (Fin m) (Fin m) ℝ) (j : ℕ) :
    lanczosCumulativeIndex p U j =
      (p : ℝ) * ∑ k : Fin m with k.val < j, lanczosRitzWeight U k := rfl
@[simp, grind =] theorem lanczosCumulativeIndex_zero [NeZero m] (p : ℕ)
    (U : Matrix (Fin m) (Fin m) ℝ) : lanczosCumulativeIndex p U 0 = 0 := by
  simp [lanczosCumulativeIndex_def]
theorem lanczosCumulativeIndex_mono [NeZero m] (p : ℕ) (U : Matrix (Fin m) (Fin m) ℝ)
    {j₁ j₂ : ℕ} (hj : j₁ ≤ j₂) :
    lanczosCumulativeIndex p U j₁ ≤ lanczosCumulativeIndex p U j₂ := by
  unfold lanczosCumulativeIndex
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg p)
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ ↦ lanczosRitzWeight_nonneg U i)
  intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  exact lt_of_lt_of_le hk hj
theorem lanczosCumulativeIndex_full [NeZero m] (p : ℕ) {U : Matrix (Fin m) (Fin m) ℝ}
    (hU : U * Uᵀ = 1) : lanczosCumulativeIndex p U m = (p : ℝ) := by
  unfold lanczosCumulativeIndex
  have hfilter : Finset.filter (fun k : Fin m ↦ k.val < m) Finset.univ = Finset.univ := by
    ext k; simp
  rw [hfilter, sum_lanczosRitzWeight_eq_one hU, mul_one]
/-- Powers of $T_m = U \mathrm{diag}(\vartheta) U^\top$ satisfy
$T_m^k = U \mathrm{diag}(\vartheta^k) U^\top$ when $U^\top U = I$ and $U U^\top = I$. -/
theorem tridiag_pow_eq_diagonal_pow {T_m U : Matrix (Fin m) (Fin m) ℝ} {ϑ : Fin m → ℝ}
    (hT : T_m = U * Matrix.diagonal ϑ * Uᵀ) (hUtU : Uᵀ * U = 1) (hUUt : U * Uᵀ = 1) (k : ℕ) :
    T_m ^ k = U * Matrix.diagonal (fun i ↦ ϑ i ^ k) * Uᵀ := by
  induction k with
  | zero => simp [hUUt]
  | succ k ih =>
    rw [pow_succ, ih, hT]
    calc
      U * Matrix.diagonal (fun i ↦ ϑ i ^ k) * Uᵀ * (U * Matrix.diagonal ϑ * Uᵀ) =
          U * (Matrix.diagonal (fun i ↦ ϑ i ^ k) * (Uᵀ * U) * Matrix.diagonal ϑ) * Uᵀ := by
        simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i ↦ ϑ i ^ (k + 1)) * Uᵀ := by
        rw [hUtU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]; rfl
/-- The $k$-th moment of the Lanczos quadrature measure equals $(T_m^k)_{0, 0}$. -/
theorem lanczosQuadEval_pow_eq_tridiag_entry [NeZero m] {T_m U : Matrix (Fin m) (Fin m) ℝ}
    {ϑ : Fin m → ℝ} (hT : T_m = U * Matrix.diagonal ϑ * Uᵀ)
    (hUtU : Uᵀ * U = 1) (hUUt : U * Uᵀ = 1) (k : ℕ) :
    lanczosQuadEval U ϑ (fun x ↦ x ^ k) = (T_m ^ k) 0 0 := by
  rw [tridiag_pow_eq_diagonal_pow hT hUtU hUUt k]
  simp only [lanczosQuadEval_apply, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp only [↓reduceIte]; ring
  · intro j _ hji; simp [hji]
  · intro hi; exact (hi (Finset.mem_univ i)).elim
/-- Lower-bandwidth propagation: if $T_m(i, j) = 0$ for $j + 1 < i$, then $(T_m^r)(i, 0) = 0$
for all $r < i$. -/
theorem tridiag_pow_apply_zero_of_lt [NeZero m] {T_m : Matrix (Fin m) (Fin m) ℝ}
    (htridiag : ∀ i j : Fin m, j.val + 1 < i.val → T_m i j = 0) :
    ∀ (r : ℕ) (i : Fin m), r < i.val → (T_m ^ r) i 0 = 0
  | 0, i, hi => by
    have hne : i ≠ 0 := fun h0 ↦ by subst h0; exact Nat.not_lt_zero 0 hi
    simp [hne]
  | r + 1, i, hi => by
    rw [pow_succ', Matrix.mul_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj : j.val + 1 < i.val
    · rw [htridiag i j hj, zero_mul]
    · push Not at hj; rw [tridiag_pow_apply_zero_of_lt htridiag r j (by omega), mul_zero]
/-- One step of the three-term Lanczos recurrence
$H Q = Q T_m + \beta_m q_{\mathrm{next}} e_{m-1}^\top$ when $c_{m-1} = 0$. -/
theorem lanczos_recurrence_mulVec_of_last_zero [Fintype ι]
    {H : Matrix ι ι ℝ} {Q : Matrix ι (Fin m) ℝ}
    {T_m : Matrix (Fin m) (Fin m) ℝ} {β_m : ℝ} {q_next : ι → ℝ}
    (hrec : H * Q = Q * T_m +
      Matrix.of (fun l (j : Fin m) ↦ if j.val = m - 1 then β_m * q_next l else 0))
    {c : Fin m → ℝ} (hc : ∀ j : Fin m, j.val = m - 1 → c j = 0) :
    H *ᵥ (Q *ᵥ c) = Q *ᵥ (T_m *ᵥ c) := by
  rw [Matrix.mulVec_mulVec, hrec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec]
  have hres :
      Matrix.of (fun l (j : Fin m) ↦ if j.val = m - 1 then β_m * q_next l else 0) *ᵥ c = 0 := by
    ext l; simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs with hj
    · rw [hc j hj, mul_zero]
    · rw [zero_mul]
  rw [hres, add_zero]
/-- Induction from the three-term Lanczos recurrence: for $r < m$, $H^r q_1 = Q (T_m^r e_0)$. -/
theorem lanczos_krylov_step_of_tridiag [NeZero m] [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} {Q : Matrix ι (Fin m) ℝ}
    {T_m : Matrix (Fin m) (Fin m) ℝ} {β_m : ℝ} {q_next : ι → ℝ}
    (hrec : H * Q = Q * T_m +
      Matrix.of (fun l (j : Fin m) ↦ if j.val = m - 1 then β_m * q_next l else 0))
    (htridiag : ∀ i j : Fin m, j.val + 1 < i.val → T_m i j = 0) :
    ∀ r : ℕ, r < m → (H ^ r) *ᵥ (fun l ↦ Q l 0) = Q *ᵥ (fun i ↦ (T_m ^ r) i 0)
  | 0, _ => by ext l; simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
  | r + 1, hr1 => by
    have hr : r < m := Nat.lt_of_succ_lt hr1
    rw [pow_succ', ← Matrix.mulVec_mulVec, lanczos_krylov_step_of_tridiag hrec htridiag r hr,
      lanczos_recurrence_mulVec_of_last_zero hrec (fun j hj ↦
        tridiag_pow_apply_zero_of_lt htridiag r j (by omega))]
    congr 1; ext i; simp [pow_succ', Matrix.mulVec, dotProduct, Matrix.mul_apply]
/-- At degree $r = m$, the Lanczos recurrence yields $H^m q_1 = Q (T_m^m e_0) + r_m$ with
$Q^\top r_m = 0$. -/
theorem lanczos_krylov_degree_m_of_tridiag [NeZero m] [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} {Q : Matrix ι (Fin m) ℝ}
    {T_m : Matrix (Fin m) (Fin m) ℝ} {β_m : ℝ} {q_next : ι → ℝ}
    (hrec : H * Q = Q * T_m +
      Matrix.of (fun l (j : Fin m) ↦ if j.val = m - 1 then β_m * q_next l else 0))
    (htridiag : ∀ i j : Fin m, j.val + 1 < i.val → T_m i j = 0)
    (horth : Qᵀ *ᵥ q_next = 0) :
    ∃ r_m : ι → ℝ, Qᵀ *ᵥ r_m = 0 ∧
      (H ^ m) *ᵥ (fun l ↦ Q l 0) = Q *ᵥ (fun i ↦ (T_m ^ m) i 0) + r_m := by
  have hm_pos : 0 < m := NeZero.pos m
  let lastIdx : Fin m := ⟨m - 1, Nat.sub_lt hm_pos Nat.one_pos⟩
  let r_m : ι → ℝ := ((T_m ^ (m - 1)) lastIdx 0 * β_m) • q_next
  refine ⟨r_m, by dsimp [r_m]; rw [Matrix.mulVec_smul, horth, smul_zero], ?_⟩
  have hHpow : H ^ m = H * H ^ (m - 1) := by rw [← pow_succ', Nat.sub_add_cancel hm_pos]
  have hTpow : T_m ^ m = T_m * T_m ^ (m - 1) := by rw [← pow_succ', Nat.sub_add_cancel hm_pos]
  rw [hHpow, ← Matrix.mulVec_mulVec,
    lanczos_krylov_step_of_tridiag hrec htridiag (m - 1) (Nat.sub_lt hm_pos Nat.one_pos),
    Matrix.mulVec_mulVec, hrec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec]
  congr 1
  · congr 1; ext i; rw [hTpow]; simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]
  · ext l
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, r_m, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single lastIdx]
    · have hval : lastIdx.val = m - 1 := rfl
      simp only [hval, ↓reduceIte]; ring
    · intro j _ hj; simp [show j.val ≠ m - 1 from fun h ↦ hj (Fin.ext h)]
    · intro hmem; exact (hmem (Finset.mem_univ lastIdx)).elim
private theorem symmetric_pow_transpose {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (r : ℕ) : (A ^ r)ᵀ = A ^ r := by
  have hAt : Aᵀ = A := by simpa using hA.eq
  rw [Matrix.transpose_pow, hAt]
/-- **Exact $2m - 1$ Lanczos Moment Matching Theorem**:
For symmetric $H$, orthonormal $Q$ ($Q^\top Q = I$), and symmetric tridiagonal
$T_m = U \mathrm{diag}(\vartheta) U^\top$ satisfying the Krylov polynomial relations for $r < m$
and $s \le m$, the Lanczos quadrature rule matches $q_1^\top H^{r+s} q_1$. -/
theorem lanczosQuadEval_moment_matching [NeZero m] [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : H.IsHermitian) {Q : Matrix ι (Fin m) ℝ} (hQ : Qᵀ * Q = 1)
    {T_m U : Matrix (Fin m) (Fin m) ℝ} (hTm : T_m.IsHermitian) {ϑ : Fin m → ℝ}
    (hT : T_m = U * Matrix.diagonal ϑ * Uᵀ) (hUtU : Uᵀ * U = 1) (hUUt : U * Uᵀ = 1)
    (hkrylov_lt : ∀ r : ℕ, r < m →
      (H ^ r) *ᵥ (fun l ↦ Q l 0) = Q *ᵥ (fun i ↦ (T_m ^ r) i 0))
    (hkrylov_m : ∃ r_m : ι → ℝ, Qᵀ *ᵥ r_m = 0 ∧
      (H ^ m) *ᵥ (fun l ↦ Q l 0) = Q *ᵥ (fun i ↦ (T_m ^ m) i 0) + r_m)
    {r s : ℕ} (hr : r < m) (hs : s ≤ m) :
    lanczosQuadEval U ϑ (fun x ↦ x ^ (r + s)) =
      (fun l ↦ Q l 0) ⬝ᵥ ((H ^ (r + s)) *ᵥ (fun l ↦ Q l 0)) := by
  let q_1 : ι → ℝ := fun l ↦ Q l 0
  let c : ℕ → (Fin m → ℝ) := fun d i ↦ (T_m ^ d) i 0
  rw [lanczosQuadEval_pow_eq_tridiag_entry hT hUtU hUUt (r + s)]
  have hH_split : q_1 ⬝ᵥ ((H ^ (r + s)) *ᵥ q_1) = ((H ^ r) *ᵥ q_1) ⬝ᵥ ((H ^ s) *ᵥ q_1) := by
    rw [pow_add, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, symmetric_pow_transpose hH r]
  have hT_split : (T_m ^ (r + s)) 0 0 = c r ⬝ᵥ c s := by
    rw [pow_add, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have htr := congrArg (fun M : Matrix (Fin m) (Fin m) ℝ ↦ M 0 i)
      (symmetric_pow_transpose hTm r)
    exact congrArg (· * (T_m ^ s) i 0) htr.symm
  have hQ_dot : ∀ a b : Fin m → ℝ, (Q *ᵥ a) ⬝ᵥ (Q *ᵥ b) = a ⬝ᵥ b := fun a b ↦ by
    calc (Q *ᵥ a) ⬝ᵥ (Q *ᵥ b) = (a ᵥ* Qᵀ) ⬝ᵥ (Q *ᵥ b) := by rw [Matrix.vecMul_transpose]
      _ = a ⬝ᵥ b := by rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]
  rw [hH_split, hT_split, hkrylov_lt r hr]
  rcases lt_or_eq_of_le hs with hs_lt | rfl
  · rw [hkrylov_lt s hs_lt, hQ_dot]
  · rcases hkrylov_m with ⟨r_m, horth, hHm⟩
    rw [hHm, dotProduct_add, hQ_dot]
    have hzero : (Q *ᵥ c r) ⬝ᵥ r_m = 0 := by
      calc (Q *ᵥ c r) ⬝ᵥ r_m = (c r ᵥ* Qᵀ) ⬝ᵥ r_m := by rw [Matrix.vecMul_transpose]
        _ = 0 := by rw [← Matrix.dotProduct_mulVec, horth, dotProduct_zero]
    rw [hzero, add_zero]

/-! ### 4. Algorithm 2: Gauss-Radau Quadrature and Exact Target Eigenvalue Theorem -/

/-- The final index $m - 1 \in \mathrm{Fin}\,m$ corresponding to $e_m$ in 1-indexed notation. -/
def gaussRadauLastIdx (m : ℕ) [NeZero m] : Fin m := ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.one_pos⟩
theorem gaussRadauLastIdx_def (m : ℕ) [NeZero m] :
    gaussRadauLastIdx m = ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.one_pos⟩ := rfl
/-- Gauss-Radau diagonal $\gamma := \lambda + \beta_m^2 e_m^\top (T_m - \lambda I)^{-1} e_m$. -/
def gaussRadauGamma [NeZero m] (β_m lam : ℝ) (R : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  lam + β_m ^ 2 * R (gaussRadauLastIdx m) (gaussRadauLastIdx m)
theorem gaussRadauGamma_def [NeZero m] (β_m lam : ℝ) (R : Matrix (Fin m) (Fin m) ℝ) :
    gaussRadauGamma β_m lam R =
      lam + β_m ^ 2 * R (gaussRadauLastIdx m) (gaussRadauLastIdx m) := rfl
/-- The Gauss-Radau augmented $(m+1) \times (m+1)$ symmetric block matrix $T$. -/
def gaussRadauMatrix [NeZero m] (T_m : Matrix (Fin m) (Fin m) ℝ) (β_m γ : ℝ) :
    Matrix (Fin m ⊕ Unit) (Fin m ⊕ Unit) ℝ :=
  Matrix.fromBlocks T_m
    (Matrix.of fun i _ ↦ if i = gaussRadauLastIdx m then β_m else 0)
    (Matrix.of fun _ j ↦ if j = gaussRadauLastIdx m then β_m else 0)
    (Matrix.of fun _ _ ↦ γ)
theorem gaussRadauMatrix_def [NeZero m] (T_m : Matrix (Fin m) (Fin m) ℝ) (β_m γ : ℝ) :
    gaussRadauMatrix T_m β_m γ =
      Matrix.fromBlocks T_m
        (Matrix.of fun i _ ↦ if i = gaussRadauLastIdx m then β_m else 0)
        (Matrix.of fun _ j ↦ if j = gaussRadauLastIdx m then β_m else 0)
        (Matrix.of fun _ _ ↦ γ) := rfl
/-- If $T_m$ is symmetric, the Gauss-Radau augmented matrix $T$ is symmetric. -/
theorem gaussRadauMatrix_isHermitian [NeZero m] {T_m : Matrix (Fin m) (Fin m) ℝ}
    (hT : T_m.IsHermitian) (β_m γ : ℝ) : (gaussRadauMatrix T_m β_m γ).IsHermitian := by
  have hTt : T_mᵀ = T_m := by simpa using hT.eq
  change (gaussRadauMatrix T_m β_m γ)ᵀ = gaussRadauMatrix T_m β_m γ
  rw [gaussRadauMatrix_def, Matrix.fromBlocks_transpose, hTt]; rfl
/-- Explicit eigenvector of the Gauss-Radau matrix $T$ with eigenvalue $\lambda$. -/
def gaussRadauEigenvector [NeZero m] (β_m : ℝ) (R : Matrix (Fin m) (Fin m) ℝ) :
    Fin m ⊕ Unit → ℝ :=
  Sum.elim (fun i ↦ -β_m * R i (gaussRadauLastIdx m)) (fun _ ↦ 1)
theorem gaussRadauEigenvector_def [NeZero m] (β_m : ℝ) (R : Matrix (Fin m) (Fin m) ℝ) :
    gaussRadauEigenvector β_m R =
      Sum.elim (fun i ↦ -β_m * R i (gaussRadauLastIdx m)) (fun _ ↦ 1) := rfl
@[simp, grind =] theorem gaussRadauEigenvector_inl [NeZero m] (β_m : ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) :
    gaussRadauEigenvector β_m R (Sum.inl i) = -β_m * R i (gaussRadauLastIdx m) := rfl
@[simp, grind =] theorem gaussRadauEigenvector_inr [NeZero m] (β_m : ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (u : Unit) :
    gaussRadauEigenvector β_m R (Sum.inr u) = 1 := rfl
theorem gaussRadauEigenvector_ne_zero [NeZero m] (β_m : ℝ) (R : Matrix (Fin m) (Fin m) ℝ) :
    gaussRadauEigenvector β_m R ≠ 0 := by
  intro h; have h1 := congrFun h (Sum.inr ()); simp at h1
/-- **Gauss-Radau Exact Target Eigenvalue Theorem**:
If $(T_m - \lambda I) R = I$ and $\gamma = \lambda + \beta_m^2 e_m^\top R e_m$, then
$\lambda$ is an exact eigenvalue of `gaussRadauMatrix T_m β_m γ`. -/
theorem gaussRadauMatrix_mulVec_eigenvector [NeZero m] {T_m R : Matrix (Fin m) (Fin m) ℝ}
    {β_m lam : ℝ} (hR : (T_m - lam • (1 : Matrix (Fin m) (Fin m) ℝ)) * R = 1) :
    gaussRadauMatrix T_m β_m (gaussRadauGamma β_m lam R) *ᵥ gaussRadauEigenvector β_m R =
      lam • gaussRadauEigenvector β_m R := by
  ext x; rcases x with i | ⟨⟩
  · have h_entry := congrArg (fun M : Matrix (Fin m) (Fin m) ℝ ↦ M i (gaussRadauLastIdx m)) hR
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply] at h_entry
    have hTm_R :
        (∑ j : Fin m, T_m i j * R j (gaussRadauLastIdx m)) =
          lam * R i (gaussRadauLastIdx m) + (if i = gaussRadauLastIdx m then 1 else 0) := by
      have hsplit :
          (∑ j : Fin m, (T_m i j - lam * if i = j then 1 else 0) * R j (gaussRadauLastIdx m)) =
          (∑ j : Fin m, T_m i j * R j (gaussRadauLastIdx m)) -
            lam * R i (gaussRadauLastIdx m) := by
        simp only [sub_mul, Finset.sum_sub_distrib]; congr 1
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [Ne.symm hji]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      linarith
    simp only [gaussRadauMatrix_def, gaussRadauEigenvector_def, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Sum.elim_inl, Sum.elim_inr, Matrix.of_apply, Finset.univ_unique,
      PUnit.default_eq_unit, Finset.sum_singleton, mul_one, Pi.smul_apply, smul_eq_mul]
    have hfactor :
        (∑ j : Fin m, T_m i j * (-β_m * R j (gaussRadauLastIdx m))) =
          -β_m * (∑ j : Fin m, T_m i j * R j (gaussRadauLastIdx m)) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hfactor, hTm_R]; split_ifs <;> ring
  · simp only [gaussRadauMatrix_def, gaussRadauEigenvector_def, gaussRadauGamma_def,
      Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Sum.elim_inl, Sum.elim_inr, Matrix.of_apply,
      Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, mul_one,
      Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single (gaussRadauLastIdx m)]
    · simp only [↓reduceIte]; ring
    · intro j _ hj; simp [hj]
    · intro hmem; exact (hmem (Finset.mem_univ (gaussRadauLastIdx m))).elim
/-- Gauss-Radau scaled weight $w_k := n U_{0, k}^2$ for $k \in \mathrm{Fin}(m + 1)$. -/
def gaussRadauWeight (n : ℕ) (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (k : Fin (m + 1)) : ℝ := (n : ℝ) * (U 0 k) ^ 2
theorem gaussRadauWeight_def (n : ℕ) (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (k : Fin (m + 1)) : gaussRadauWeight n U k = (n : ℝ) * (U 0 k) ^ 2 := rfl
@[simp, grind =] theorem gaussRadauWeight_apply (n : ℕ) (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (k : Fin (m + 1)) : gaussRadauWeight n U k = (n : ℝ) * (U 0 k) ^ 2 := rfl
theorem gaussRadauWeight_nonneg (n : ℕ) (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (k : Fin (m + 1)) : 0 ≤ gaussRadauWeight n U k :=
  mul_nonneg (Nat.cast_nonneg n) (sq_nonneg (U 0 k))
theorem sum_gaussRadauWeight_eq (n : ℕ) {U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hU : U * Uᵀ = 1) : ∑ k : Fin (m + 1), gaussRadauWeight n U k = (n : ℝ) := by
  unfold gaussRadauWeight
  have hsum : (∑ k : Fin (m + 1), (U 0 k) ^ 2) = 1 :=
    sum_lanczosRitzWeight_eq_one (m := m + 1) hU
  rw [← Finset.mul_sum, hsum, mul_one]
/-- Gauss-Radau lower index bound $i_-(\lambda) := \sum_{k : \vartheta_k > \lambda} w_k$. -/
noncomputable def gaussRadauIMinus (n : ℕ) (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (ϑ : Fin (m + 1) → ℝ) (lam : ℝ) : ℝ :=
  ∑ k : Fin (m + 1) with lam < ϑ k, gaussRadauWeight n U k
theorem gaussRadauIMinus_def (n : ℕ) (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (ϑ : Fin (m + 1) → ℝ) (lam : ℝ) :
    gaussRadauIMinus n U ϑ lam = ∑ k : Fin (m + 1) with lam < ϑ k, gaussRadauWeight n U k := rfl
/-- Gauss-Radau upper spectral index bound $i_+(\lambda) := i_-(\lambda) + w_j$. -/
noncomputable def gaussRadauIPlus (n : ℕ) (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (ϑ : Fin (m + 1) → ℝ) (lam : ℝ) (j : Fin (m + 1)) : ℝ :=
  gaussRadauIMinus n U ϑ lam + gaussRadauWeight n U j
theorem gaussRadauIPlus_def (n : ℕ) (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (ϑ : Fin (m + 1) → ℝ) (lam : ℝ) (j : Fin (m + 1)) :
    gaussRadauIPlus n U ϑ lam j = gaussRadauIMinus n U ϑ lam + gaussRadauWeight n U j := rfl
theorem gaussRadauIMinus_nonneg (n : ℕ) (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (ϑ : Fin (m + 1) → ℝ) (lam : ℝ) : 0 ≤ gaussRadauIMinus n U ϑ lam :=
  Finset.sum_nonneg fun k _ ↦ gaussRadauWeight_nonneg n U k
theorem gaussRadauIMinus_le_iPlus (n : ℕ) (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (ϑ : Fin (m + 1) → ℝ) (lam : ℝ) (j : Fin (m + 1)) :
    gaussRadauIMinus n U ϑ lam ≤ gaussRadauIPlus n U ϑ lam j :=
  le_add_of_nonneg_right (gaussRadauWeight_nonneg n U j)
theorem gaussRadauIPlus_le_dim (n : ℕ) {U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hU : U * Uᵀ = 1) (ϑ : Fin (m + 1) → ℝ) (lam : ℝ) {j : Fin (m + 1)} (hj : ϑ j = lam) :
    gaussRadauIPlus n U ϑ lam j ≤ (n : ℝ) := by
  rw [gaussRadauIPlus_def, gaussRadauIMinus_def, ← sum_gaussRadauWeight_eq n hU, add_comm]
  have hnotmem : j ∉ Finset.filter (fun k : Fin (m + 1) ↦ lam < ϑ k) Finset.univ := by simp [hj]
  rw [← Finset.sum_insert hnotmem]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun k _ _ ↦ gaussRadauWeight_nonneg n U k)
end Lanczos

/-- Lanczos eigenvalue resolution threshold heuristic $\lambda_1 / m^2$. -/
noncomputable def lanczosResolutionThreshold (lam1 : ℝ) (m : ℕ) : ℝ := lam1 / (m : ℝ) ^ 2
theorem lanczosResolutionThreshold_def (lam1 : ℝ) (m : ℕ) :
    lanczosResolutionThreshold lam1 m = lam1 / (m : ℝ) ^ 2 := rfl
@[simp, grind =] theorem lanczosResolutionThreshold_apply (lam1 : ℝ) (m : ℕ) :
    lanczosResolutionThreshold lam1 m = lam1 / (m : ℝ) ^ 2 := rfl
/-- At probe depth $m = 1200$, the resolution factor $m^2$ equals $1.44 \times 10^6$. -/
theorem lanczos_depth_1200_sq : ((1200 : ℕ) : ℝ) ^ 2 = 1440000 := by norm_num

/-! ### 5. Neural Collapse Unembedding Hessian and Eigenvector Layer Mass -/

section NeuralCollapse
variable {D V : Type*} [DecidableEq V]
/-- Flattened rank-1 unembedding basis matrix $h_v e_v^\top \in \mathbb{R}^{D \times V}$. -/
def unembedBasisVec (h : V → D → ℝ) (v : V) : D × V → ℝ :=
  fun idx ↦ if idx.2 = v then h v idx.1 else 0
theorem unembedBasisVec_def (h : V → D → ℝ) (v : V) :
    unembedBasisVec h v = fun idx ↦ if idx.2 = v then h v idx.1 else 0 := rfl
@[simp, grind =] theorem unembedBasisVec_apply (h : V → D → ℝ) (v : V) (idx : D × V) :
    unembedBasisVec h v idx = if idx.2 = v then h v idx.1 else 0 := rfl
/-- Distinct token rank-1 matrices $h_{v_1} e_{v_1}^\top$ and $h_{v_2} e_{v_2}^\top$ are
orthogonal in $\mathbb{R}^{D \times V}$, with squared norm $\|h_v\|_2^2$ when $v_1 = v_2$. -/
theorem unembedBasisVec_dotProduct [Fintype D] [Fintype V] (h : V → D → ℝ) (v₁ v₂ : V) :
    unembedBasisVec h v₁ ⬝ᵥ unembedBasisVec h v₂ =
      if v₁ = v₂ then (h v₁ ⬝ᵥ h v₁) else 0 := by
  simp only [dotProduct, unembedBasisVec_apply, Fintype.sum_prod_type]
  split_ifs with hv
  · subst hv; refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Finset.sum_eq_single v₁]
    · simp
    · intro w _ hw; simp [hw]
    · intro hmem; exact (hmem (Finset.mem_univ v₁)).elim
  · refine Finset.sum_eq_zero fun d _ ↦ Finset.sum_eq_zero fun w _ ↦ ?_
    split_ifs with hw₁ hw₂
    · exact (hv (hw₁.symm.trans hw₂)).elim
    · exact mul_zero _
    · exact zero_mul _
    · exact zero_mul _

variable [Fintype V]
/-- The neural collapse rank-$V$ unembedding Hessian
$H_{\mathrm{unembed}} := \sum_{v \in V} p_v (h_v e_v^\top)^{\otimes 2}$. -/
def neuralCollapseUnembedHessian (p : V → ℝ) (h : V → D → ℝ) : Matrix (D × V) (D × V) ℝ :=
  ∑ v : V, p v • Matrix.of (fun idx₁ idx₂ ↦
    unembedBasisVec h v idx₁ * unembedBasisVec h v idx₂)
theorem neuralCollapseUnembedHessian_def (p : V → ℝ) (h : V → D → ℝ) :
    neuralCollapseUnembedHessian p h =
      ∑ v : V, p v • Matrix.of (fun idx₁ idx₂ ↦
        unembedBasisVec h v idx₁ * unembedBasisVec h v idx₂) := rfl
/-- The neural collapse unembedding Hessian is symmetric. -/
theorem neuralCollapseUnembedHessian_isHermitian (p : V → ℝ) (h : V → D → ℝ) :
    (neuralCollapseUnembedHessian p h).IsHermitian := by
  change (neuralCollapseUnembedHessian p h)ᵀ = neuralCollapseUnembedHessian p h
  ext idx₁ idx₂
  simp only [neuralCollapseUnembedHessian_def, Matrix.transpose_apply, Matrix.sum_apply,
    Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_comm (unembedBasisVec h _ idx₂)]
/-- When token probabilities $p_v \ge 0$, the neural collapse unembedding Hessian is positive
semidefinite. -/
theorem neuralCollapseUnembedHessian_posSemidef {p : V → ℝ} (hp : ∀ v : V, 0 ≤ p v)
    (h : V → D → ℝ) : (neuralCollapseUnembedHessian p h).PosSemidef := by
  rw [neuralCollapseUnembedHessian_def]
  refine Matrix.posSemidef_sum Finset.univ fun v _ ↦ ?_
  let M_v : Matrix (D × V) (D × V) ℝ :=
    Matrix.of (fun idx₁ idx₂ ↦ unembedBasisVec h v idx₁ * unembedBasisVec h v idx₂)
  refine ⟨?_, fun x ↦ ?_⟩
  · change (p v • M_v)ᵀ = p v • M_v
    ext idx₁ idx₂
    simp only [M_v, Matrix.transpose_apply, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul, mul_comm (unembedBasisVec h v idx₂)]
  · have hprod :
        (x.sum fun i xi ↦ xi * unembedBasisVec h v i) *
          (x.sum fun j xj ↦ xj * unembedBasisVec h v j) =
        x.sum fun i xi ↦ x.sum fun j xj ↦
          (xi * unembedBasisVec h v i) * (xj * unembedBasisVec h v j) := by
      rw [Finsupp.sum_mul]; refine Finsupp.sum_congr fun i _ ↦ by rw [Finsupp.mul_sum]
    have hsq :
        (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * (p v • M_v) i j * xj) =
        p v * (x.sum fun i xi ↦ xi * unembedBasisVec h v i) ^ 2 := by
      rw [sq, hprod, Finsupp.mul_sum]
      refine Finsupp.sum_congr fun i _ ↦ ?_
      rw [Finsupp.mul_sum]
      refine Finsupp.sum_congr fun j _ ↦ ?_
      simp only [M_v, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, star_trivial]; ring
    rw [hsq]; exact mul_nonneg (hp v) (sq_nonneg _)
/-- Each token vector $h_v e_v^\top$ is an eigenvector of the neural collapse unembedding Hessian
with eigenvalue $p_v \|h_v\|_2^2$. -/
theorem neuralCollapseUnembedHessian_mulVec_basis [Fintype D]
    (p : V → ℝ) (h : V → D → ℝ) (v : V) :
    neuralCollapseUnembedHessian p h *ᵥ unembedBasisVec h v =
      (p v * (h v ⬝ᵥ h v)) • unembedBasisVec h v := by
  ext idx₁
  simp only [neuralCollapseUnembedHessian_def, Matrix.sum_mulVec, Matrix.smul_mulVec,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hsingle : ∀ w : V,
      (Matrix.of (fun i j ↦ unembedBasisVec h w i * unembedBasisVec h w j) *ᵥ
        unembedBasisVec h v) idx₁ =
      unembedBasisVec h w idx₁ * (unembedBasisVec h w ⬝ᵥ unembedBasisVec h v) := fun w ↦ by
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]; simp_rw [mul_assoc, ← Finset.mul_sum]
  simp_rw [hsingle, unembedBasisVec_dotProduct]
  rw [Finset.sum_eq_single v]
  · simp [mul_comm, mul_left_comm]
  · intro w _ hw; simp [hw]
  · intro hmem; exact (hmem (Finset.mem_univ v)).elim
/-- Under neural collapse with $h_v \in S^{D-1}(\sqrt{D})$ ($\|h_v\|_2^2 = D$), the token mode
$h_v e_v^\top$ has eigenvalue $D p_v$. -/
theorem neuralCollapseUnembedHessian_mulVec_sphere [Fintype D]
    (p : V → ℝ) (h : V → D → ℝ) (v : V) (hsphere : h v ⬝ᵥ h v = (Fintype.card D : ℝ)) :
    neuralCollapseUnembedHessian p h *ᵥ unembedBasisVec h v =
      ((Fintype.card D : ℝ) * p v) • unembedBasisVec h v := by
  rw [neuralCollapseUnembedHessian_mulVec_basis, hsphere, mul_comm]
end NeuralCollapse

/-- Mass $\sum_{i \in \mathcal{I}} v_i^2$ of a vector $v$ in a parameter block
$\mathcal{I} \subseteq \iota$. -/
def layerMass (I : Finset ι) (v : ι → ℝ) : ℝ := ∑ i ∈ I, (v i) ^ 2
theorem layerMass_def (I : Finset ι) (v : ι → ℝ) : layerMass I v = ∑ i ∈ I, (v i) ^ 2 := rfl
@[simp, grind =] theorem layerMass_apply (I : Finset ι) (v : ι → ℝ) :
    layerMass I v = ∑ i ∈ I, (v i) ^ 2 := rfl
theorem layerMass_nonneg (I : Finset ι) (v : ι → ℝ) : 0 ≤ layerMass I v :=
  Finset.sum_nonneg fun i _ ↦ sq_nonneg (v i)
theorem layerMass_univ [Fintype ι] (v : ι → ℝ) :
    layerMass Finset.univ v = v ⬝ᵥ v := by simp only [layerMass_apply, dotProduct, sq]
/-- If the parameter index set is partitioned into pairwise disjoint blocks
$\{I_1, \ldots, I_k\}$, the block masses of $v$ sum to $\|v\|_2^2$. -/
theorem sum_layerMass_partition [Fintype ι] [DecidableEq ι] {k : Type*} [Fintype k]
    (blocks : k → Finset ι)
    (hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset k) : Set k) blocks)
    (hcover : Finset.univ.biUnion blocks = Finset.univ) (v : ι → ℝ) :
    ∑ r : k, layerMass (blocks r) v = v ⬝ᵥ v := by
  unfold layerMass; rw [← Finset.sum_biUnion hdisj, hcover, ← layerMass_apply, layerMass_univ]
/-- For a unit eigenvector $v$ ($\|v\|_2^2 = 1$), the parameter-block masses across a partition
$\{I_1, \ldots, I_k\}$ sum to $1$. -/
theorem sum_layerMass_partition_eq_one [Fintype ι] [DecidableEq ι] {k : Type*} [Fintype k]
    (blocks : k → Finset ι)
    (hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset k) : Set k) blocks)
    (hcover : Finset.univ.biUnion blocks = Finset.univ) {v : ι → ℝ} (hunit : v ⬝ᵥ v = 1) :
    ∑ r : k, layerMass (blocks r) v = 1 := by
  rw [sum_layerMass_partition blocks hdisj hcover v, hunit]

/-! ### 6. Source Conditions and Excess Loss Decomposition -/

section SourceConditions
variable [Fintype ι]
/-- Quadratic objective
$\mathcal{L}(\theta) = \mathcal{L}^\star +
  \frac{1}{2} (\theta - \theta^\star)^\top H (\theta - \theta^\star)$. -/
noncomputable def quadraticObjective (L_star : ℝ) (θ_star : ι → ℝ) (H : Matrix ι ι ℝ)
    (θ : ι → ℝ) : ℝ :=
  L_star + (1 / 2 : ℝ) * ((θ - θ_star) ⬝ᵥ (H *ᵥ (θ - θ_star)))
theorem quadraticObjective_def (L_star : ℝ) (θ_star : ι → ℝ) (H : Matrix ι ι ℝ) (θ : ι → ℝ) :
    quadraticObjective L_star θ_star H θ =
      L_star + (1 / 2 : ℝ) * ((θ - θ_star) ⬝ᵥ (H *ᵥ (θ - θ_star))) := rfl
@[simp, grind =] theorem quadraticObjective_at_star (L_star : ℝ) (θ_star : ι → ℝ)
    (H : Matrix ι ι ℝ) : quadraticObjective L_star θ_star H θ_star = L_star := by
  simp [quadraticObjective_def]
/-- Gradient $\nabla \mathcal{L}(\theta) = H (\theta - \theta^\star)$ of the quadratic objective. -/
def quadraticGradient (θ_star : ι → ℝ) (H : Matrix ι ι ℝ) (θ : ι → ℝ) : ι → ℝ :=
  H *ᵥ (θ - θ_star)
theorem quadraticGradient_def (θ_star : ι → ℝ) (H : Matrix ι ι ℝ) (θ : ι → ℝ) :
    quadraticGradient θ_star H θ = H *ᵥ (θ - θ_star) := rfl

variable [DecidableEq ι]
/-- Semi-preconditioned gradient $P^{-1/2} g$ used in the preconditioned source condition. -/
noncomputable def semiPreconditionedGradient (ν : ι → ℝ) (ε : ℝ) (g : ι → ℝ) : ι → ℝ :=
  adamInvHalfPreconditioner ν ε *ᵥ g
theorem semiPreconditionedGradient_def (ν : ι → ℝ) (ε : ℝ) (g : ι → ℝ) :
    semiPreconditionedGradient ν ε g = adamInvHalfPreconditioner ν ε *ᵥ g := rfl
/-- Projection of the gradient onto the $i$-th eigenvector $u_i$ of $H$:
$\langle u_i, \nabla \mathcal{L}(\theta) \rangle =
  \lambda_i \langle u_i, \theta - \theta^\star \rangle$. -/
theorem u_dot_quadraticGradient {H : Matrix ι ι ℝ} {u : ι → (ι → ℝ)} {lam : ι → ℝ}
    (hbasis : IsOrthonormalEigenbasis H u lam) {θ_star θ : ι → ℝ}
    (hspan : θ - θ_star = ∑ j : ι, ((θ - θ_star) ⬝ᵥ u j) • u j) (i : ι) :
    u i ⬝ᵥ quadraticGradient θ_star H θ = lam i * (u i ⬝ᵥ (θ - θ_star)) := by
  rw [quadraticGradient_def]
  have hmul : H *ᵥ (θ - θ_star) = ∑ j : ι, (((θ - θ_star) ⬝ᵥ u j) * lam j) • u j := by
    conv_lhs => rw [hspan]
    rw [Matrix.mulVec_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.mulVec_smul, hbasis.2 j, smul_smul]
  rw [hmul, dotProduct_sum, Finset.sum_eq_single i]
  · simp [dotProduct_smul, hbasis.1 i i, dotProduct_comm (θ - θ_star) (u i), mul_comm]
  · intro j _ hji; simp [dotProduct_smul, hbasis.1 i j, Ne.symm hji]
  · intro hmem; exact (hmem (Finset.mem_univ i)).elim
/-- **Excess Loss Source-Condition Decomposition**:
For a quadratic objective with orthonormal eigenbasis $\{(u_i, \lambda_i)\}$ and $\lambda_i \ne 0$,
$\mathcal{L}(\theta) - \mathcal{L}^\star =
  \sum_{i=1}^p \frac{\langle u_i, \nabla \mathcal{L}(\theta) \rangle^2}{2 \lambda_i}$. -/
theorem quadraticObjective_sub_eq_sum_source (L_star : ℝ) {θ_star θ : ι → ℝ}
    {H : Matrix ι ι ℝ} {u : ι → (ι → ℝ)} {lam : ι → ℝ}
    (hbasis : IsOrthonormalEigenbasis H u lam) (hlam : ∀ i : ι, lam i ≠ 0)
    (hspan : θ - θ_star = ∑ i : ι, ((θ - θ_star) ⬝ᵥ u i) • u i) :
    quadraticObjective L_star θ_star H θ - L_star =
      ∑ i : ι, (u i ⬝ᵥ quadraticGradient θ_star H θ) ^ 2 / (2 * lam i) := by
  rw [quadraticObjective_def, add_sub_cancel_left]
  have hquad := spectralDistributionEval_pow_eq_quadForm hbasis hspan 1
  simp only [pow_one, spectralDistributionEval_apply] at hquad
  rw [← hquad, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [u_dot_quadraticGradient hbasis hspan i, dotProduct_comm (θ - θ_star) (u i)]
  have hne : lam i ≠ 0 := hlam i
  field_simp [hne]
/-- **Preconditioned Source-Condition Excess Loss Decomposition**:
Replacing $H$ by $\tilde{H} = P^{-1/2} H P^{-1/2}$ with orthonormal eigenbasis
$\{(\tilde{u}_i, \tilde{\lambda}_i)\}$ and $g = \nabla \mathcal{L}(\theta)$ by
$\tilde{g} = P^{-1/2} g$, the same excess loss decomposition holds. -/
theorem quadraticObjective_sub_eq_sum_preconditioned_source (L_star : ℝ)
    (ν : ι → ℝ) {ε : ℝ} (hε : 0 < ε) {θ_star θ : ι → ℝ}
    {H : Matrix ι ι ℝ} {u_tilde : ι → (ι → ℝ)} {lam_tilde : ι → ℝ}
    (hbasis : IsOrthonormalEigenbasis (symmetrizedPreconditionedHessian ν ε H) u_tilde lam_tilde)
    (hlam : ∀ i : ι, lam_tilde i ≠ 0)
    (hspan : adamHalfPreconditioner ν ε *ᵥ (θ - θ_star) =
      ∑ i : ι, ((adamHalfPreconditioner ν ε *ᵥ (θ - θ_star)) ⬝ᵥ u_tilde i) • u_tilde i) :
    quadraticObjective L_star θ_star H θ - L_star =
      ∑ i : ι, (u_tilde i ⬝ᵥ
        semiPreconditionedGradient ν ε (quadraticGradient θ_star H θ)) ^ 2 /
          (2 * lam_tilde i) := by
  let φ_star : ι → ℝ := adamHalfPreconditioner ν ε *ᵥ θ_star
  let φ : ι → ℝ := adamHalfPreconditioner ν ε *ᵥ θ
  have hdiff : φ - φ_star = adamHalfPreconditioner ν ε *ᵥ (θ - θ_star) :=
    (Matrix.mulVec_sub (adamHalfPreconditioner ν ε) θ θ_star).symm
  have hgrad_eq :
      semiPreconditionedGradient ν ε (quadraticGradient θ_star H θ) =
        quadraticGradient φ_star (symmetrizedPreconditionedHessian ν ε H) φ := by
    rw [semiPreconditionedGradient_def, quadraticGradient_def, quadraticGradient_def,
      hdiff, symmetrizedPreconditionedHessian_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    congr 1
    rw [Matrix.mul_assoc (adamInvHalfPreconditioner ν ε * H),
      adamInvHalf_mul_half ν hε, Matrix.mul_one]
  have hobj_eq :
      quadraticObjective L_star θ_star H θ =
        quadraticObjective L_star φ_star (symmetrizedPreconditionedHessian ν ε H) φ := by
    rw [quadraticObjective_def, quadraticObjective_def]; congr 2
    have hmul :
        symmetrizedPreconditionedHessian ν ε H *ᵥ (φ - φ_star) =
          adamInvHalfPreconditioner ν ε *ᵥ (H *ᵥ (θ - θ_star)) := by
      simpa [semiPreconditionedGradient_def, quadraticGradient_def] using hgrad_eq.symm
    rw [hmul, hdiff]
    calc (θ - θ_star) ⬝ᵥ (H *ᵥ (θ - θ_star)) =
          (θ - θ_star) ⬝ᵥ ((adamHalfPreconditioner ν ε * adamInvHalfPreconditioner ν ε) *ᵥ
            (H *ᵥ (θ - θ_star))) := by rw [adamHalf_mul_invHalf ν hε, Matrix.one_mulVec]
      _ = ((adamHalfPreconditioner ν ε)ᵀ *ᵥ (θ - θ_star)) ⬝ᵥ
            (adamInvHalfPreconditioner ν ε *ᵥ (H *ᵥ (θ - θ_star))) := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
      _ = (adamHalfPreconditioner ν ε *ᵥ (θ - θ_star)) ⬝ᵥ
            (adamInvHalfPreconditioner ν ε *ᵥ (H *ᵥ (θ - θ_star))) := by
        rw [adamHalfPreconditioner_transpose]
  rw [hobj_eq, hgrad_eq]
  refine quadraticObjective_sub_eq_sum_source L_star hbasis hlam ?_
  rw [hdiff]; exact hspan
end SourceConditions

/-- Power-law source condition term $\frac{c}{2} i^{-\beta}$ modeling the excess loss in the
$i$-th eigenmode. -/
noncomputable def powerLawSourceTerm (c β : ℝ) (i : ℕ) : ℝ := (c / 2) * (i : ℝ) ^ (-β)
theorem powerLawSourceTerm_def (c β : ℝ) (i : ℕ) :
    powerLawSourceTerm c β i = (c / 2) * (i : ℝ) ^ (-β) := rfl
@[simp, grind =] theorem powerLawSourceTerm_apply (c β : ℝ) (i : ℕ) :
    powerLawSourceTerm c β i = (c / 2) * (i : ℝ) ^ (-β) := rfl
/-- **Source Condition Summability Dichotomy**:
For $c > 0$, the power-law excess loss series $\sum_{i=1}^\infty \frac{c}{2} i^{-\beta}$ is
summable as $p \to \infty$ if and only if $\beta > 1$. -/
theorem summable_powerLawSourceTerm_iff {c : ℝ} (hc : 0 < c) (β : ℝ) :
    Summable (powerLawSourceTerm c β) ↔ 1 < β := by
  have hc2 : c / 2 ≠ 0 := div_ne_zero hc.ne' two_ne_zero
  unfold powerLawSourceTerm
  rw [summable_mul_left_iff hc2, Real.summable_nat_rpow]
  constructor <;> intro h <;> linarith
/-- In the empirically observed LLM regime $\beta \le 1$, the power-law source series
$\sum_i \frac{c}{2} i^{-\beta}$ is not summable as $p \to \infty$. -/
theorem not_summable_powerLawSourceTerm_of_le_one {c : ℝ} (hc : 0 < c) {β : ℝ} (hβ : β ≤ 1) :
    ¬ Summable (powerLawSourceTerm c β) := by
  rw [summable_powerLawSourceTerm_iff hc]; linarith

/-! ### 7. Concrete Intended-Domain Non-Vacuity Witness -/

/-- Non-degenerate 2D diagonal Hessian $H = \mathrm{diag}(4, 9)$ for benchmark verification. -/
def benchmarkHessian2D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 9]
/-- Non-degenerate 2D Adam second-moment buffer $\nu = (1, 4)$. -/
def benchmarkNu2D : Fin 2 → ℝ := ![1, 4]
/-- Standard coordinate basis of $\mathbb{R}^2$ forming an orthonormal eigenbasis of
`benchmarkHessian2D`. -/
def benchmarkEigenbasis2D (i : Fin 2) : Fin 2 → ℝ := fun j ↦ if i = j then 1 else 0
/-- Eigenvalues $(4, 9)$ of `benchmarkHessian2D`. -/
def benchmarkEigenvalues2D : Fin 2 → ℝ := ![4, 9]
theorem benchmarkHessian2D_isOrthonormalEigenbasis :
    IsOrthonormalEigenbasis benchmarkHessian2D benchmarkEigenbasis2D benchmarkEigenvalues2D := by
  constructor
  · intro i j; fin_cases i <;> fin_cases j <;> simp [benchmarkEigenbasis2D, dotProduct]
  · intro i; ext j
    fin_cases i <;> fin_cases j <;>
      simp [benchmarkHessian2D, benchmarkEigenbasis2D, benchmarkEigenvalues2D,
        Matrix.mulVec, dotProduct]
/-- Joint non-vacuity witness verifying Adam preconditioned similarity, trace/determinant
invariance, excess-loss source condition decomposition, and power-law non-summability on
`Fin 2`. -/
theorem section4_nonvacuity_witness :
    let ε : ℝ := 1
    let H := benchmarkHessian2D
    let ν := benchmarkNu2D
    (preconditionedHessian ν ε H).trace = (symmetrizedPreconditionedHessian ν ε H).trace ∧
    (preconditionedHessian ν ε H).det = (symmetrizedPreconditionedHessian ν ε H).det ∧
    (∀ θ_star θ : Fin 2 → ℝ,
      quadraticObjective 2.5 θ_star H θ - 2.5 =
        ∑ i : Fin 2, (benchmarkEigenbasis2D i ⬝ᵥ quadraticGradient θ_star H θ) ^ 2 /
          (2 * benchmarkEigenvalues2D i)) ∧
    ¬ Summable (powerLawSourceTerm 1 (1 / 2 : ℝ)) := by
  refine ⟨trace_preconditionedHessian benchmarkNu2D zero_lt_one benchmarkHessian2D,
    det_preconditionedHessian benchmarkNu2D zero_lt_one benchmarkHessian2D, ?_, ?_⟩
  · intro θ_star θ
    refine quadraticObjective_sub_eq_sum_source 2.5
      benchmarkHessian2D_isOrthonormalEigenbasis ?_ ?_
    · intro i; fin_cases i <;> simp [benchmarkEigenvalues2D]
    · ext j; fin_cases j <;> simp [benchmarkEigenbasis2D, dotProduct]
  · exact not_summable_powerLawSourceTerm_of_le_one zero_lt_one (by norm_num)

end Papers.arxiv_2607_21716
