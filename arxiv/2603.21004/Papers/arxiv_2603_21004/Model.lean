module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcelo J. Moreira, Geert Ridder, Mahrad
   Sharifvaghefi, "Power Bounds and Efficiency Loss for Asymptotically Optimal Tests in IV
   Regression", arXiv:2603.21004 (v1), https://arxiv.org/abs/2603.21004. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.SchurBlock
public import PaperLib.Statistics.Asymptotic.WaldWilks.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Gaussian Reduced-Form IV Model, Rotated Covariance Blocks, and Sufficient/Pivotal Statistics

This module formalizes the reduced-form Gaussian limit experiment and canonical coordinate rotation
from Section 2 of Moreira, Ridder, and Sharifvaghefi (`arXiv:2603.21004v1`):

1. **Rotated model and Schur-complement precision blocks**: the structural/reduced-form vectors
   $a(\beta) = (\beta, 1)'$ and $b(\beta) = (1, -\beta)'$, the rotation matrix
   $B_0 = \begin{pmatrix} 1 & 0 \\ -\beta_0 & 1 \end{pmatrix}$, the rotated covariance
   $\Sigma_0 = (B_0' \otimes I_k) S (B_0 \otimes I_k)$ with blocks
   $\Sigma_{11}, \Sigma_{12}, \Sigma_{21}, \Sigma_{22}$, the profile covariance
   $\Sigma_b = (b(\beta)' \otimes I_k) S (b(\beta) \otimes I_k)$, and Schur-complement precision
   blocks $\Sigma^{22} = (\Sigma_{22} - \Sigma_{21}\Sigma_{11}^{-1}\Sigma_{12})^{-1}$,
   $\Sigma^{11} = (\Sigma_{11} - \Sigma_{12}\Sigma_{22}^{-1}\Sigma_{21})^{-1}$, and
   $\Sigma^{21} = -\Sigma^{22}\Sigma_{21}\Sigma_{11}^{-1}$.
2. **Sufficient and pivotal statistics $(T, S_{\mathrm{piv}})$**:
   $T = [(a_0' \otimes I_k) S^{-1} (a_0 \otimes I_k)]^{-1/2}
     (a_0' \otimes I_k) S^{-1} \mathrm{vec}(R)$ and
   $S_{\mathrm{piv}} = [(b_0' \otimes I_k) S (b_0 \otimes I_k)]^{-1/2}
     (b_0' \otimes I_k) \mathrm{vec}(R)$,
   their exact rotated formulas, invertible affine reconstruction `reconstructVecR`, joint
   independent-covariance Gaussian distribution, and exact null independence.

## Source correspondence

Corresponds to `Low_Power_arxiv.tex` Section 2,
equations (2.3)–(2.8) and `\eqref{eq:sigma22}`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped Kronecker Matrix MatrixOrder NNReal RealInnerProductSpace

namespace Papers.arxiv_2603_21004

section VectorsAndBlocks

/-- Two-dimensional structural/reduced-form vector $a(\beta) = (\beta, 1)'$. -/
def aVec (β : ℝ) : Matrix (Fin 2) Unit ℝ :=
  Matrix.of fun i _ ↦ if i = 0 then β else 1

/-- Unfolding lemma for `aVec`. -/
lemma aVec_def (β : ℝ) :
    aVec β = Matrix.of fun i _ ↦ if i = 0 then β else 1 := by rfl

/-- Evaluation of `aVec` at index `0`. -/
@[simp, grind =]
lemma aVec_zero (β : ℝ) : aVec β 0 0 = β := by rfl

/-- Evaluation of `aVec` at index `1`. -/
@[simp, grind =]
lemma aVec_one (β : ℝ) : aVec β 1 0 = 1 := by rfl

/-- Two-dimensional orthogonal vector $b(\beta) = (1, -\beta)'$. -/
def bVec (β : ℝ) : Matrix (Fin 2) Unit ℝ :=
  Matrix.of fun i _ ↦ if i = 0 then 1 else -β

/-- Unfolding lemma for `bVec`. -/
lemma bVec_def (β : ℝ) :
    bVec β = Matrix.of fun i _ ↦ if i = 0 then 1 else -β := by rfl

/-- Evaluation of `bVec` at index `0`. -/
@[simp, grind =]
lemma bVec_zero (β : ℝ) : bVec β 0 0 = 1 := by rfl

/-- Evaluation of `bVec` at index `1`. -/
@[simp, grind =]
lemma bVec_one (β : ℝ) : bVec β 1 0 = -β := by rfl

/-- Rotation matrix $B_0 = \begin{pmatrix} 1 & 0 \\ -\beta_0 & 1 \end{pmatrix}$. -/
def rotMatrix (β₀ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1
    | 0, 1 => 0
    | 1, 0 => -β₀
    | 1, 1 => 1

/-- Unfolding lemma for `rotMatrix`. -/
lemma rotMatrix_def (β₀ : ℝ) :
    rotMatrix β₀ = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 1
      | 0, 1 => 0
      | 1, 0 => -β₀
      | 1, 1 => 1 := by rfl

/-- Entrywise evaluation of `rotMatrix`. -/
@[simp, grind =]
lemma rotMatrix_apply (β₀ : ℝ) (i j : Fin 2) :
    rotMatrix β₀ i j = match i, j with
      | 0, 0 => 1
      | 0, 1 => 0
      | 1, 0 => -β₀
      | 1, 1 => 1 := by rfl

/-- Inverse rotation matrix $B_0^{-1} = \begin{pmatrix} 1 & 0 \\ \beta_0 & 1 \end{pmatrix}$. -/
def rotMatrixInv (β₀ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1
    | 0, 1 => 0
    | 1, 0 => β₀
    | 1, 1 => 1

/-- Unfolding lemma for `rotMatrixInv`. -/
lemma rotMatrixInv_def (β₀ : ℝ) :
    rotMatrixInv β₀ = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 1
      | 0, 1 => 0
      | 1, 0 => β₀
      | 1, 1 => 1 := by rfl

/-- Entrywise evaluation of `rotMatrixInv`. -/
@[simp, grind =]
lemma rotMatrixInv_apply (β₀ : ℝ) (i j : Fin 2) :
    rotMatrixInv β₀ i j = match i, j with
      | 0, 0 => 1
      | 0, 1 => 0
      | 1, 0 => β₀
      | 1, 1 => 1 := by rfl

@[simp, grind =]
lemma rotMatrix_mul_inv (β₀ : ℝ) : rotMatrix β₀ * rotMatrixInv β₀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

@[simp, grind =]
lemma rotMatrixInv_mul (β₀ : ℝ) : rotMatrixInv β₀ * rotMatrix β₀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

@[simp, grind =]
lemma rotMatrix_det (β₀ : ℝ) : (rotMatrix β₀).det = 1 := by
  rw [Matrix.det_fin_two]
  simp

@[simp, grind =]
lemma rotMatrix_transpose_mul_aVec (β₀ : ℝ) :
    (rotMatrix β₀)ᵀ * aVec β₀ = Matrix.of fun i _ ↦ if i = 0 then 0 else 1 := by
  ext i ⟨⟩
  fin_cases i <;> simp [Matrix.mul_apply, aVec_def]

@[simp, grind =]
lemma rotMatrix_transpose_mul_aVec_add (β₀ Δ : ℝ) :
    (rotMatrix β₀)ᵀ * aVec (β₀ + Δ) = aVec Δ := by
  ext i ⟨⟩
  fin_cases i <;> simp [Matrix.mul_apply, aVec_def]

end VectorsAndBlocks

section CovarianceBlocks

variable {ι : Type*}

/-- Column-stacked outer product $\mathrm{vec}(\mu a') \in \mathbb{R}^{2k}$ with index
`(c, i) : Fin 2 × ι` equal to `a c 0 * μ i`. -/
def vecOuter (μ : EuclideanSpace ℝ ι) (a : Matrix (Fin 2) Unit ℝ) :
    EuclideanSpace ℝ (Fin 2 × ι) :=
  WithLp.toLp 2 fun p : Fin 2 × ι ↦ a p.1 0 * μ p.2

/-- Unfolding lemma for `vecOuter`. -/
lemma vecOuter_def (μ : EuclideanSpace ℝ ι) (a : Matrix (Fin 2) Unit ℝ) :
    vecOuter μ a = WithLp.toLp 2 fun p : Fin 2 × ι ↦ a p.1 0 * μ p.2 := by rfl

/-- Coordinate evaluation of `vecOuter`. -/
@[simp, grind =]
lemma vecOuter_apply (μ : EuclideanSpace ℝ ι) (a : Matrix (Fin 2) Unit ℝ)
    (c : Fin 2) (i : ι) :
    vecOuter μ a (c, i) = a c 0 * μ i := by rfl

/-- Kronecker row operator `(u' ⊗ I_k)` viewed as a `Matrix ι (Fin 2 × ι) ℝ`. -/
def kronRowMat [DecidableEq ι] (u : Matrix (Fin 2) Unit ℝ) : Matrix ι (Fin 2 × ι) ℝ :=
  (uᵀ ⊗ₖ (1 : Matrix ι ι ℝ)).submatrix (fun i ↦ ((), i)) id

/-- Unfolding lemma for `kronRowMat`. -/
lemma kronRowMat_def [DecidableEq ι] (u : Matrix (Fin 2) Unit ℝ) :
    kronRowMat u = (uᵀ ⊗ₖ (1 : Matrix ι ι ℝ)).submatrix (fun i ↦ ((), i)) id := by rfl

variable [Fintype ι] [DecidableEq ι]

private lemma sum_univ_dite_eq {α : Type*} [Fintype α] (a : α)
    (d : ∀ x, Decidable (a = x)) (f : α → ℝ) :
    (∑ x : α, @ite ℝ (a = x) (d x) (f x) 0) = f a := by
  rw [Finset.sum_eq_single a]
  · simp
  · intro x _ hxa
    simp [Ne.symm hxa]
  · intro ha
    exact False.elim (ha (Finset.mem_univ a))

/-- Action of `(kronRowMat u).toEuclideanLin` on `vecOuter μ a`. -/
@[simp, grind =]
lemma kronRowMat_toEuclideanLin_vecOuter (u a : Matrix (Fin 2) Unit ℝ) (μ : EuclideanSpace ℝ ι) :
    (kronRowMat u).toEuclideanLin (vecOuter μ a) =
      (u 0 0 * a 0 0 + u 1 0 * a 1 0) • μ := by
  ext i
  simp only [kronRowMat, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Matrix.submatrix_apply, id_eq, Matrix.kroneckerMap_apply, Matrix.transpose_apply,
    Matrix.one_apply, PiLp.smul_apply, smul_eq_mul, vecOuter]
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  rw [sum_univ_dite_eq i, sum_univ_dite_eq i]
  ring

/-- Injectivity of `(u ⊗ₖ I_k)` on `ι → ℝ` whenever `u ≠ 0`. -/
lemma injective_mulVec_kron_of_ne_zero {u : Matrix (Fin 2) Unit ℝ} (hu : u ≠ 0) :
    Function.Injective (u ⊗ₖ (1 : Matrix ι ι ℝ)).mulVec := by
  have hc : u 0 0 ≠ 0 ∨ u 1 0 ≠ 0 := by
    by_contra h0
    push Not at h0
    apply hu
    ext i ⟨⟩
    fin_cases i <;> [exact h0.1; exact h0.2]
  intro x y hxy
  ext ⟨⟨⟩, i⟩
  rcases hc with h0 | h1
  · have hi := congr_fun hxy (0, i)
    simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply] at hi
    simp_rw [Fintype.sum_prod_type, Fintype.sum_unique] at hi
    simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul] at hi
    rw [sum_univ_dite_eq i, sum_univ_dite_eq i] at hi
    exact mul_left_cancel₀ h0 hi
  · have hi := congr_fun hxy (1, i)
    simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply] at hi
    simp_rw [Fintype.sum_prod_type, Fintype.sum_unique] at hi
    simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul] at hi
    rw [sum_univ_dite_eq i, sum_univ_dite_eq i] at hi
    exact mul_left_cancel₀ h1 hi

/-- Injectivity of `(B ⊗ₖ I_k)` on `(Fin 2 × ι) → ℝ` whenever `B` is invertible. -/
lemma injective_mulVec_kron_mat {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : IsUnit B.det) :
    Function.Injective (B ⊗ₖ (1 : Matrix ι ι ℝ)).mulVec := by
  have hBinv : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B hB
  have hBinv' : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B hB
  have hmul' : (B⁻¹ ⊗ₖ (1 : Matrix ι ι ℝ)) * (B ⊗ₖ (1 : Matrix ι ι ℝ)) = 1 := by
    rw [← Matrix.mul_kronecker_mul, hBinv', Matrix.one_mul, Matrix.one_kronecker_one]
  intro x y hxy
  have h1 := congrArg (B⁻¹ ⊗ₖ (1 : Matrix ι ι ℝ)).mulVec hxy
  simpa only [Matrix.mulVec_mulVec, hmul', Matrix.one_mulVec] using h1

/-- Rotated $2k \times 2k$ covariance matrix $\Sigma_0 = (B_0' \otimes I_k) S (B_0 \otimes I_k)$. -/
def rotatedCov (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ : ℝ) :
    Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ :=
  ((rotMatrix β₀)ᵀ ⊗ₖ (1 : Matrix ι ι ℝ)) * S * (rotMatrix β₀ ⊗ₖ (1 : Matrix ι ι ℝ))

/-- Unfolding lemma for `rotatedCov`. -/
lemma rotatedCov_def (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ : ℝ) :
    rotatedCov S β₀ =
      ((rotMatrix β₀)ᵀ ⊗ₖ (1 : Matrix ι ι ℝ)) * S * (rotMatrix β₀ ⊗ₖ (1 : Matrix ι ι ℝ)) := by rfl

/-- Positive definiteness of `rotatedCov` when `S` is positive definite. -/
theorem posDef_rotatedCov {S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ} (hS : S.PosDef) (β₀ : ℝ) :
    (rotatedCov S β₀).PosDef := by
  have hT : (rotMatrix β₀)ᵀ ⊗ₖ (1 : Matrix ι ι ℝ) =
      (rotMatrix β₀ ⊗ₖ (1 : Matrix ι ι ℝ))ᵀ := by
    rw [← Matrix.kroneckerMap_transpose, Matrix.transpose_one]
  rw [rotatedCov_def, hT]
  refine hS.mul_transpose_mul_of_injective (A := rotMatrix β₀ ⊗ₖ (1 : Matrix ι ι ℝ))
    (injective_mulVec_kron_mat ?_)
  rw [rotMatrix_det]
  exact isUnit_one

/-- Upper-left $k \times k$ block $\Sigma_{11}$ of the rotated covariance matrix $\Sigma_0$. -/
def sigma11 (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ : ℝ) : Matrix ι ι ℝ :=
  (Matrix.reindexFinTwoBlock (rotatedCov S β₀)).toBlocks₁₁

/-- Upper-right $k \times k$ block $\Sigma_{12}$ of the rotated covariance matrix $\Sigma_0$. -/
def sigma12 (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ : ℝ) : Matrix ι ι ℝ :=
  (Matrix.reindexFinTwoBlock (rotatedCov S β₀)).toBlocks₁₂

/-- Lower-left $k \times k$ block $\Sigma_{21}$ of the rotated covariance matrix $\Sigma_0$. -/
def sigma21 (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ : ℝ) : Matrix ι ι ℝ :=
  (Matrix.reindexFinTwoBlock (rotatedCov S β₀)).toBlocks₂₁

/-- Lower-right $k \times k$ block $\Sigma_{22}$ of the rotated covariance matrix $\Sigma_0$. -/
def sigma22 (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ : ℝ) : Matrix ι ι ℝ :=
  (Matrix.reindexFinTwoBlock (rotatedCov S β₀)).toBlocks₂₂

lemma sigma11_def (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ : ℝ) :
    sigma11 S β₀ = (Matrix.reindexFinTwoBlock (rotatedCov S β₀)).toBlocks₁₁ := by rfl

lemma sigma12_def (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ : ℝ) :
    sigma12 S β₀ = (Matrix.reindexFinTwoBlock (rotatedCov S β₀)).toBlocks₁₂ := by rfl

lemma sigma21_def (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ : ℝ) :
    sigma21 S β₀ = (Matrix.reindexFinTwoBlock (rotatedCov S β₀)).toBlocks₂₁ := by rfl

lemma sigma22_def (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ : ℝ) :
    sigma22 S β₀ = (Matrix.reindexFinTwoBlock (rotatedCov S β₀)).toBlocks₂₂ := by rfl

/-- Block reconstruction of `Matrix.reindexFinTwoBlock (rotatedCov S β₀)`. -/
lemma reindexFinTwoBlock_rotatedCov_eq (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ : ℝ) :
    Matrix.reindexFinTwoBlock (rotatedCov S β₀) =
      Matrix.fromBlocks (sigma11 S β₀) (sigma12 S β₀) (sigma21 S β₀) (sigma22 S β₀) := by
  simpa [sigma11_def, sigma12_def, sigma21_def, sigma22_def] using
    (Matrix.fromBlocks_toBlocks (Matrix.reindexFinTwoBlock (rotatedCov S β₀))).symm

/-- Lower-left block symmetry $\Sigma_{21} = \Sigma_{12}'$ for positive-definite `S`. -/
theorem sigma21_eq_transpose {S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ} (hS : S.PosDef) (β₀ : ℝ) :
    sigma21 S β₀ = (sigma12 S β₀)ᵀ := by
  have hblk : (Matrix.fromBlocks (sigma11 S β₀) (sigma12 S β₀)
      (sigma21 S β₀) (sigma22 S β₀)).PosDef := by
    rw [← reindexFinTwoBlock_rotatedCov_eq]
    exact (posDef_rotatedCov hS β₀).reindexFinTwoBlock
  exact hblk.fromBlocks_lowerLeft_eq

/-- Positive definiteness of $\Sigma_{11}$. -/
theorem posDef_sigma11 {S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ} (hS : S.PosDef) (β₀ : ℝ) :
    (sigma11 S β₀).PosDef := by
  rw [sigma11_def]
  exact ((posDef_rotatedCov hS β₀).reindexFinTwoBlock).submatrix Sum.inl_injective

/-- Positive definiteness of $\Sigma_{22}$. -/
theorem posDef_sigma22 {S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ} (hS : S.PosDef) (β₀ : ℝ) :
    (sigma22 S β₀).PosDef := by
  rw [sigma22_def]
  exact ((posDef_rotatedCov hS β₀).reindexFinTwoBlock).submatrix Sum.inr_injective

/-- Schur precision block
$\Sigma^{22} = (\Sigma_{22} - \Sigma_{21}\Sigma_{11}^{-1}\Sigma_{12})^{-1}$
from `\eqref{eq:sigma22}`. -/
def sigmaInv22 (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ : ℝ) : Matrix ι ι ℝ :=
  (sigma22 S β₀ - sigma21 S β₀ * (sigma11 S β₀)⁻¹ * sigma12 S β₀)⁻¹

/-- Schur precision block
$\Sigma^{11} = (\Sigma_{11} - \Sigma_{12}\Sigma_{22}^{-1}\Sigma_{21})^{-1}$. -/
def sigmaInv11 (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ : ℝ) : Matrix ι ι ℝ :=
  (sigma11 S β₀ - sigma12 S β₀ * (sigma22 S β₀)⁻¹ * sigma21 S β₀)⁻¹

/-- Off-diagonal precision block $\Sigma^{21} = -\Sigma^{22}\Sigma_{21}\Sigma_{11}^{-1}$. -/
def sigmaInv21 (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ : ℝ) : Matrix ι ι ℝ :=
  -sigmaInv22 S β₀ * sigma21 S β₀ * (sigma11 S β₀)⁻¹

/-- Off-diagonal precision block $\Sigma^{12} = -\Sigma_{11}^{-1}\Sigma_{12}\Sigma^{22}$. -/
def sigmaInv12 (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ : ℝ) : Matrix ι ι ℝ :=
  -(sigma11 S β₀)⁻¹ * sigma12 S β₀ * sigmaInv22 S β₀

lemma sigmaInv22_def (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ : ℝ) :
    sigmaInv22 S β₀ =
      (sigma22 S β₀ - sigma21 S β₀ * (sigma11 S β₀)⁻¹ * sigma12 S β₀)⁻¹ := by rfl

lemma sigmaInv11_def (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ : ℝ) :
    sigmaInv11 S β₀ =
      (sigma11 S β₀ - sigma12 S β₀ * (sigma22 S β₀)⁻¹ * sigma21 S β₀)⁻¹ := by rfl

lemma sigmaInv21_def (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ : ℝ) :
    sigmaInv21 S β₀ = -sigmaInv22 S β₀ * sigma21 S β₀ * (sigma11 S β₀)⁻¹ := by rfl

lemma sigmaInv12_def (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ : ℝ) :
    sigmaInv12 S β₀ = -(sigma11 S β₀)⁻¹ * sigma12 S β₀ * sigmaInv22 S β₀ := by rfl

/-- Positive definiteness of $\Sigma^{22}$. -/
theorem posDef_sigmaInv22 {S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ} (hS : S.PosDef) (β₀ : ℝ) :
    (sigmaInv22 S β₀).PosDef := by
  have hblk : (Matrix.fromBlocks (sigma11 S β₀) (sigma12 S β₀)
      (sigma21 S β₀) (sigma22 S β₀)).PosDef := by
    rw [← reindexFinTwoBlock_rotatedCov_eq]
    exact (posDef_rotatedCov hS β₀).reindexFinTwoBlock
  exact hblk.schurComplement₂₂.inv

/-- Positive definiteness of $\Sigma^{11}$. -/
theorem posDef_sigmaInv11 {S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ} (hS : S.PosDef) (β₀ : ℝ) :
    (sigmaInv11 S β₀).PosDef := by
  have hblk : (Matrix.fromBlocks (sigma11 S β₀) (sigma12 S β₀)
      (sigma21 S β₀) (sigma22 S β₀)).PosDef := by
    rw [← reindexFinTwoBlock_rotatedCov_eq]
    exact (posDef_rotatedCov hS β₀).reindexFinTwoBlock
  exact hblk.schurComplement₁₁.inv

/-- Explicit $2 \times 2$ block formula for $\Sigma_0^{-1}$ in terms of
$\Sigma^{11}, \Sigma^{12}, \Sigma^{21}, \Sigma^{22}$. -/
theorem reindexFinTwoBlock_rotatedCov_inv_eq {S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ}
    (hS : S.PosDef) (β₀ : ℝ) :
    Matrix.reindexFinTwoBlock (rotatedCov S β₀)⁻¹ =
      Matrix.fromBlocks (sigmaInv11 S β₀) (sigmaInv12 S β₀)
        (sigmaInv21 S β₀) (sigmaInv22 S β₀) := by
  have hblk : (Matrix.fromBlocks (sigma11 S β₀) (sigma12 S β₀)
      (sigma21 S β₀) (sigma22 S β₀)).PosDef := by
    rw [← reindexFinTwoBlock_rotatedCov_eq]
    exact (posDef_rotatedCov hS β₀).reindexFinTwoBlock
  rw [← Matrix.reindexFinTwoBlock_inv, reindexFinTwoBlock_rotatedCov_eq]
  exact hblk.fromBlocks_inv_eq

/-- Woodbury identity for $\Sigma^{11}$:
$\Sigma^{11} = \Sigma_{11}^{-1} +
  \Sigma_{11}^{-1}\Sigma_{12}\Sigma^{22}\Sigma_{21}\Sigma_{11}^{-1}$. -/
theorem sigmaInv11_eq_woodbury {S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ} (hS : S.PosDef) (β₀ : ℝ) :
    sigmaInv11 S β₀ =
      (sigma11 S β₀)⁻¹ + (sigma11 S β₀)⁻¹ * sigma12 S β₀ * sigmaInv22 S β₀ *
        sigma21 S β₀ * (sigma11 S β₀)⁻¹ := by
  have hblk : (Matrix.fromBlocks (sigma11 S β₀) (sigma12 S β₀)
      (sigma21 S β₀) (sigma22 S β₀)).PosDef := by
    rw [← reindexFinTwoBlock_rotatedCov_eq]
    exact (posDef_rotatedCov hS β₀).reindexFinTwoBlock
  exact hblk.inv_schurComplement₁₁_eq

/-- $k \times k$ profile covariance matrix
$\Sigma_b = (b(\beta)' \otimes I_k) S (b(\beta) \otimes I_k)$. -/
def quadCovMatrix (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β : ℝ) : Matrix ι ι ℝ :=
  (((bVec β)ᵀ ⊗ₖ (1 : Matrix ι ι ℝ)) * S * (bVec β ⊗ₖ (1 : Matrix ι ι ℝ))).submatrix
    (fun i ↦ ((), i)) (fun j ↦ ((), j))

lemma quadCovMatrix_def (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β : ℝ) :
    quadCovMatrix S β =
      (((bVec β)ᵀ ⊗ₖ (1 : Matrix ι ι ℝ)) * S * (bVec β ⊗ₖ (1 : Matrix ι ι ℝ))).submatrix
        (fun i ↦ ((), i)) (fun j ↦ ((), j)) := by
  unfold quadCovMatrix; rfl

/-- Positive definiteness of `quadCovMatrix S β` for every `β : ℝ`. -/
theorem posDef_quadCovMatrix {S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ} (hS : S.PosDef) (β : ℝ) :
    (quadCovMatrix S β).PosDef := by
  have hsub : Function.Injective ((bVec β ⊗ₖ (1 : Matrix ι ι ℝ)).submatrix id
      (fun j : ι ↦ ((), j))).mulVec := by
    intro x y hxy
    ext i
    have h0 := congr_fun hxy (0, i)
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq,
      Matrix.kroneckerMap_apply, bVec_def, Matrix.of_apply, ite_true, one_mul,
      Matrix.one_apply, ite_mul, zero_mul] at h0
    rwa [sum_univ_dite_eq i, sum_univ_dite_eq i] at h0
  have hcong : quadCovMatrix S β =
      ((bVec β ⊗ₖ (1 : Matrix ι ι ℝ)).submatrix id (fun j : ι ↦ ((), j)))ᵀ * S *
        ((bVec β ⊗ₖ (1 : Matrix ι ι ℝ)).submatrix id (fun j : ι ↦ ((), j))) := by
    ext i j
    simp only [quadCovMatrix, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
      Matrix.transpose_apply, Matrix.one_apply, id_eq, @eq_comm _ _ i]
  rw [hcong]
  exact hS.mul_transpose_mul_of_injective hsub

/-- Polynomial block expansion of `quadCovMatrix S β` showing continuity in `β : ℝ`. -/
theorem quadCovMatrix_eq_polynomial (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β : ℝ) :
    quadCovMatrix S β =
      S.submatrix (0, ·) (0, ·) + (-β) • S.submatrix (0, ·) (1, ·) +
        (-β) • S.submatrix (1, ·) (0, ·) + β ^ 2 • S.submatrix (1, ·) (1, ·) := by
  rw [quadCovMatrix_def, Matrix.kronecker_block_congruence S (bVec β) (bVec β)]
  simp only [bVec_zero, bVec_one, ← sq]
  norm_num

/-- Continuity of `β ↦ quadCovMatrix S β`. -/
theorem continuous_quadCovMatrix (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) :
    Continuous (quadCovMatrix S) := by
  have hfun : quadCovMatrix S = fun β : ℝ ↦
      S.submatrix (0, ·) (0, ·) + (-β) • S.submatrix (0, ·) (1, ·) +
        (-β) • S.submatrix (1, ·) (0, ·) + β ^ 2 • S.submatrix (1, ·) (1, ·) :=
    funext (quadCovMatrix_eq_polynomial S)
  rw [hfun]
  refine Continuous.add (Continuous.add (Continuous.add continuous_const ?_) ?_) ?_
  · exact continuous_id.neg.smul continuous_const
  · exact continuous_id.neg.smul continuous_const
  · exact (continuous_pow 2).smul continuous_const

/-- At $\beta = \beta_0$, `quadCovMatrix S β₀` equals $\Sigma_{11}$. -/
theorem quadCovMatrix_beta0_eq_sigma11 (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ : ℝ) :
    quadCovMatrix S β₀ = sigma11 S β₀ := by
  let e₀ : Matrix (Fin 2) Unit ℝ := Matrix.of fun i _ ↦ if i = 0 then (1 : ℝ) else 0
  have hre : rotMatrix β₀ * e₀ = bVec β₀ := by
    ext i ⟨⟩
    fin_cases i <;> simp [rotMatrix, e₀, bVec, Matrix.mul_apply]
  have hquad : quadCovMatrix S β₀ =
      ((e₀ᵀ ⊗ₖ (1 : Matrix ι ι ℝ)) * rotatedCov S β₀ * (e₀ ⊗ₖ (1 : Matrix ι ι ℝ))).submatrix
        (fun i ↦ ((), i)) (fun j ↦ ((), j)) := by
    rw [quadCovMatrix_def, rotatedCov_def]
    congr 1
    calc
      (bVec β₀)ᵀ ⊗ₖ (1 : Matrix ι ι ℝ) * S * (bVec β₀ ⊗ₖ (1 : Matrix ι ι ℝ))
          = ((rotMatrix β₀ * e₀)ᵀ ⊗ₖ (1 : Matrix ι ι ℝ)) * S *
              ((rotMatrix β₀ * e₀) ⊗ₖ (1 : Matrix ι ι ℝ)) := by rw [hre]
      _ = ((e₀ᵀ * (rotMatrix β₀)ᵀ) ⊗ₖ ((1 : Matrix ι ι ℝ) * 1)) * S *
            ((rotMatrix β₀ * e₀) ⊗ₖ ((1 : Matrix ι ι ℝ) * 1)) := by
            rw [Matrix.transpose_mul, Matrix.mul_one]
      _ = (e₀ᵀ ⊗ₖ (1 : Matrix ι ι ℝ)) *
            (((rotMatrix β₀)ᵀ ⊗ₖ (1 : Matrix ι ι ℝ)) * S * (rotMatrix β₀ ⊗ₖ (1 : Matrix ι ι ℝ))) *
            (e₀ ⊗ₖ (1 : Matrix ι ι ℝ)) := by
            rw [Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul]
            simp only [Matrix.mul_assoc]
  rw [hquad, Matrix.kronecker_block_congruence]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.submatrix_apply, e₀, Matrix.of_apply,
    ite_true, mul_one, one_smul]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [h10, ite_false, mul_zero, zero_smul, add_zero, sigma11_def, Matrix.toBlocks₁₁,
    Matrix.reindexFinTwoBlock_apply, Matrix.finTwoProdEquivSum_symm_inl, Matrix.of_apply]

/-- Precision matrix $(a_0' \otimes I_k) S^{-1} (a_0 \otimes I_k)$ normalizing $T$. -/
def tPrecMatrix (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ : ℝ) : Matrix ι ι ℝ :=
  (((aVec β₀)ᵀ ⊗ₖ (1 : Matrix ι ι ℝ)) * S⁻¹ * (aVec β₀ ⊗ₖ (1 : Matrix ι ι ℝ))).submatrix
    (fun i ↦ ((), i)) (fun j ↦ ((), j))

lemma tPrecMatrix_def (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ : ℝ) :
    tPrecMatrix S β₀ =
      (((aVec β₀)ᵀ ⊗ₖ (1 : Matrix ι ι ℝ)) * S⁻¹ * (aVec β₀ ⊗ₖ (1 : Matrix ι ι ℝ))).submatrix
        (fun i ↦ ((), i)) (fun j ↦ ((), j)) := by
  unfold tPrecMatrix; rfl

/-- Exact identity $(a_0' \otimes I_k) S^{-1} (a_0 \otimes I_k) = \Sigma^{22}$ for
positive-definite `S`. -/
theorem tPrecMatrix_eq_sigmaInv22 {S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ} (hS : S.PosDef)
    (β₀ : ℝ) :
    tPrecMatrix S β₀ = sigmaInv22 S β₀ := by
  have hB : IsUnit (rotMatrix β₀).det := by
    rw [rotMatrix_det]
    exact isUnit_one
  have hK : IsUnit (rotMatrix β₀ ⊗ₖ (1 : Matrix ι ι ℝ)).det := by
    rw [Matrix.det_kronecker, Fintype.card_fin, Matrix.det_one, one_pow, mul_one]
    exact hB.pow (Fintype.card ι)
  have hKT_eq : (rotMatrix β₀)ᵀ ⊗ₖ (1 : Matrix ι ι ℝ) =
      (rotMatrix β₀ ⊗ₖ (1 : Matrix ι ι ℝ))ᵀ := by
    rw [← Matrix.kroneckerMap_transpose, Matrix.transpose_one]
  have hKT : IsUnit ((rotMatrix β₀)ᵀ ⊗ₖ (1 : Matrix ι ι ℝ)).det := by
    rw [hKT_eq, Matrix.det_transpose]
    exact hK
  have hS_inv : S⁻¹ = (rotMatrix β₀ ⊗ₖ (1 : Matrix ι ι ℝ)) * (rotatedCov S β₀)⁻¹ *
      ((rotMatrix β₀)ᵀ ⊗ₖ (1 : Matrix ι ι ℝ)) := by
    rw [rotatedCov_def, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
      ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hK, Matrix.one_mul,
      Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hKT, Matrix.mul_one]
  let e₁ : Matrix (Fin 2) Unit ℝ := Matrix.of fun i _ ↦ if i = 0 then (0 : ℝ) else 1
  have ha_right : (rotMatrix β₀)ᵀ ⊗ₖ (1 : Matrix ι ι ℝ) * (aVec β₀ ⊗ₖ (1 : Matrix ι ι ℝ)) =
      e₁ ⊗ₖ (1 : Matrix ι ι ℝ) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, rotMatrix_transpose_mul_aVec]
  have ha_left : ((aVec β₀)ᵀ ⊗ₖ (1 : Matrix ι ι ℝ)) * (rotMatrix β₀ ⊗ₖ (1 : Matrix ι ι ℝ)) =
      e₁ᵀ ⊗ₖ (1 : Matrix ι ι ℝ) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
    congr 1
    ext ⟨⟩ i
    fin_cases i <;> simp [aVec, rotMatrix, e₁, Matrix.mul_apply]
  have hprec : tPrecMatrix S β₀ =
      ((e₁ᵀ ⊗ₖ (1 : Matrix ι ι ℝ)) * (rotatedCov S β₀)⁻¹ * (e₁ ⊗ₖ (1 : Matrix ι ι ℝ))).submatrix
        (fun i ↦ ((), i)) (fun j ↦ ((), j)) := by
    rw [tPrecMatrix_def, hS_inv]
    congr 1
    calc
      ((aVec β₀)ᵀ ⊗ₖ (1 : Matrix ι ι ℝ)) *
          ((rotMatrix β₀ ⊗ₖ (1 : Matrix ι ι ℝ)) * (rotatedCov S β₀)⁻¹ *
            ((rotMatrix β₀)ᵀ ⊗ₖ (1 : Matrix ι ι ℝ))) *
          (aVec β₀ ⊗ₖ (1 : Matrix ι ι ℝ))
          = (((aVec β₀)ᵀ ⊗ₖ (1 : Matrix ι ι ℝ)) * (rotMatrix β₀ ⊗ₖ (1 : Matrix ι ι ℝ))) *
              (rotatedCov S β₀)⁻¹ *
            (((rotMatrix β₀)ᵀ ⊗ₖ (1 : Matrix ι ι ℝ)) * (aVec β₀ ⊗ₖ (1 : Matrix ι ι ℝ))) := by
              simp only [Matrix.mul_assoc]
      _ = (e₁ᵀ ⊗ₖ (1 : Matrix ι ι ℝ)) * (rotatedCov S β₀)⁻¹ * (e₁ ⊗ₖ (1 : Matrix ι ι ℝ)) := by
            rw [ha_left, ha_right]
  rw [hprec, Matrix.kronecker_block_congruence]
  have hinv_blk := reindexFinTwoBlock_rotatedCov_inv_eq hS β₀
  ext i j
  have hij : (rotatedCov S β₀)⁻¹ (1, i) (1, j) = sigmaInv22 S β₀ i j := by
    simpa using congrArg (fun M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ ↦ M (Sum.inr i) (Sum.inr j)) hinv_blk
  simp [e₁, hij]

/-- Positive definiteness of `tPrecMatrix S β₀`. -/
theorem posDef_tPrecMatrix {S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ} (hS : S.PosDef) (β₀ : ℝ) :
    (tPrecMatrix S β₀).PosDef :=
  tPrecMatrix_eq_sigmaInv22 hS β₀ ▸ posDef_sigmaInv22 hS β₀

end CovarianceBlocks

section SufficientAndPivotalStatistics

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Sufficient statistic
$T = [(a_0' \otimes I_k) S^{-1} (a_0 \otimes I_k)]^{-1/2} (a_0' \otimes I_k) S^{-1} \mathrm{vec}(R)$
from equation (2.5). -/
def sufficientStat (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ : ℝ)
    (vecR : EuclideanSpace ℝ (Fin 2 × ι)) : EuclideanSpace ℝ ι :=
  ((CFC.sqrt (tPrecMatrix S β₀))⁻¹ *
    (((aVec β₀)ᵀ ⊗ₖ (1 : Matrix ι ι ℝ)) * S⁻¹).submatrix (fun i ↦ ((), i)) id).toEuclideanLin
    vecR

/-- Pivotal statistic
$S_{\mathrm{piv}} = [(b_0' \otimes I_k) S (b_0 \otimes I_k)]^{-1/2}
  (b_0' \otimes I_k)\mathrm{vec}(R)$
from equation (2.6). -/
def pivotalStat (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ : ℝ)
    (vecR : EuclideanSpace ℝ (Fin 2 × ι)) : EuclideanSpace ℝ ι :=
  ((CFC.sqrt (quadCovMatrix S β₀))⁻¹ * kronRowMat (bVec β₀)).toEuclideanLin vecR

lemma sufficientStat_def (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ : ℝ)
    (vecR : EuclideanSpace ℝ (Fin 2 × ι)) :
    sufficientStat S β₀ vecR =
      ((CFC.sqrt (tPrecMatrix S β₀))⁻¹ *
        (((aVec β₀)ᵀ ⊗ₖ (1 : Matrix ι ι ℝ)) * S⁻¹).submatrix
          (fun i ↦ ((), i)) id).toEuclideanLin vecR := by
  unfold sufficientStat; rfl

lemma pivotalStat_def (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ : ℝ)
    (vecR : EuclideanSpace ℝ (Fin 2 × ι)) :
    pivotalStat S β₀ vecR =
      ((CFC.sqrt (quadCovMatrix S β₀))⁻¹ * kronRowMat (bVec β₀)).toEuclideanLin vecR := by
  unfold pivotalStat; rfl

@[fun_prop]
theorem measurable_sufficientStat (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ : ℝ) :
    Measurable (sufficientStat S β₀) :=
  (LinearMap.continuous_of_finiteDimensional
    (((CFC.sqrt (tPrecMatrix S β₀))⁻¹ *
      (((aVec β₀)ᵀ ⊗ₖ (1 : Matrix ι ι ℝ)) * S⁻¹).submatrix
        (fun i ↦ ((), i)) id).toEuclideanLin)).measurable

@[fun_prop]
theorem measurable_pivotalStat (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ : ℝ) :
    Measurable (pivotalStat S β₀) :=
  (LinearMap.continuous_of_finiteDimensional
    (((CFC.sqrt (quadCovMatrix S β₀))⁻¹ * kronRowMat (bVec β₀)).toEuclideanLin)).measurable

/-- Exact linear representation $S_{\mathrm{piv}} = \Sigma_{11}^{-1/2} R_{01}$
in rotated coordinates. -/
theorem pivotalStat_eq_inv_cfcSqrt_rotated (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ : ℝ)
    (vecR : EuclideanSpace ℝ (Fin 2 × ι)) :
    pivotalStat S β₀ vecR =
      ((CFC.sqrt (sigma11 S β₀))⁻¹).toEuclideanLin
        (WithLp.toLp 2 fun i ↦
          (((rotMatrix β₀)ᵀ ⊗ₖ (1 : Matrix ι ι ℝ)).toEuclideanLin vecR) (0, i)) := by
  rw [pivotalStat_def, quadCovMatrix_beta0_eq_sigma11]
  have hkron : kronRowMat (bVec β₀) *ᵥ vecR.ofLp =
      fun i ↦ (((rotMatrix β₀)ᵀ ⊗ₖ (1 : Matrix ι ι ℝ)) *ᵥ vecR.ofLp) (0, i) := by
    ext i
    simp only [kronRowMat, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq,
      Matrix.kroneckerMap_apply, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun ⟨c, j⟩ _ ↦ ?_
    fin_cases c <;> simp [bVec, rotMatrix]
  ext i
  change (((CFC.sqrt (sigma11 S β₀))⁻¹ * kronRowMat (bVec β₀)) *ᵥ vecR.ofLp) i =
    ((CFC.sqrt (sigma11 S β₀))⁻¹ *ᵥ
      (fun i ↦ (((rotMatrix β₀)ᵀ ⊗ₖ (1 : Matrix ι ι ℝ)) *ᵥ vecR.ofLp) (0, i))) i
  rw [← Matrix.mulVec_mulVec, hkron]

private lemma cfcSqrt_mul_inv_self {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    CFC.sqrt M * (CFC.sqrt M)⁻¹ = 1 := by
  have hu : IsUnit (CFC.sqrt M).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hM.isStrictlyPositive.isUnit_cfcSqrt M)
  exact Matrix.mul_nonsing_inv _ hu

private lemma inv_cfcSqrt_mul_self_mat {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    (CFC.sqrt M)⁻¹ * CFC.sqrt M = 1 := by
  have hu : IsUnit (CFC.sqrt M).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hM.isStrictlyPositive.isUnit_cfcSqrt M)
  exact Matrix.nonsing_inv_mul _ hu

/-- Exact linear representation
$T = (\Sigma^{22})^{1/2}(R_{02} - \Sigma_{21}\Sigma_{11}^{-1} R_{01})$ in rotated coordinates. -/
theorem sufficientStat_eq_cfcSqrt_schur {S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ} (hS : S.PosDef)
    (β₀ : ℝ) (vecR : EuclideanSpace ℝ (Fin 2 × ι)) :
    sufficientStat S β₀ vecR =
      (CFC.sqrt (sigmaInv22 S β₀)).toEuclideanLin
        ((WithLp.toLp 2 fun i ↦
            (((rotMatrix β₀)ᵀ ⊗ₖ (1 : Matrix ι ι ℝ)).toEuclideanLin vecR) (1, i)) -
          (sigma21 S β₀ * (sigma11 S β₀)⁻¹).toEuclideanLin
            (WithLp.toLp 2 fun i ↦
              (((rotMatrix β₀)ᵀ ⊗ₖ (1 : Matrix ι ι ℝ)).toEuclideanLin vecR) (0, i))) := by
  have hB : IsUnit (rotMatrix β₀).det := by
    rw [rotMatrix_det]
    exact isUnit_one
  have hK : IsUnit (rotMatrix β₀ ⊗ₖ (1 : Matrix ι ι ℝ)).det := by
    rw [Matrix.det_kronecker, Fintype.card_fin, Matrix.det_one, one_pow, mul_one]
    exact hB.pow (Fintype.card ι)
  have hKT_eq : (rotMatrix β₀)ᵀ ⊗ₖ (1 : Matrix ι ι ℝ) =
      (rotMatrix β₀ ⊗ₖ (1 : Matrix ι ι ℝ))ᵀ := by
    rw [← Matrix.kroneckerMap_transpose, Matrix.transpose_one]
  have hKT : IsUnit ((rotMatrix β₀)ᵀ ⊗ₖ (1 : Matrix ι ι ℝ)).det := by
    rw [hKT_eq, Matrix.det_transpose]
    exact hK
  have hS_inv : S⁻¹ = (rotMatrix β₀ ⊗ₖ (1 : Matrix ι ι ℝ)) * (rotatedCov S β₀)⁻¹ *
      ((rotMatrix β₀)ᵀ ⊗ₖ (1 : Matrix ι ι ℝ)) := by
    rw [rotatedCov_def, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
      ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hK, Matrix.one_mul,
      Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hKT, Matrix.mul_one]
  let e₁ : Matrix (Fin 2) Unit ℝ := Matrix.of fun i _ ↦ if i = 0 then (0 : ℝ) else 1
  have ha_left : ((aVec β₀)ᵀ ⊗ₖ (1 : Matrix ι ι ℝ)) * (rotMatrix β₀ ⊗ₖ (1 : Matrix ι ι ℝ)) =
      e₁ᵀ ⊗ₖ (1 : Matrix ι ι ℝ) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
    congr 1
    ext ⟨⟩ i
    fin_cases i <;> simp [aVec, rotMatrix, e₁, Matrix.mul_apply]
  have hinv_blk := reindexFinTwoBlock_rotatedCov_inv_eq hS β₀
  have hInv21 : ∀ i j, (rotatedCov S β₀)⁻¹ (1, i) (0, j) = sigmaInv21 S β₀ i j := fun i j ↦ by
    simpa using congrArg (fun M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ ↦ M (Sum.inr i) (Sum.inl j)) hinv_blk
  have hInv22 : ∀ i j, (rotatedCov S β₀)⁻¹ (1, i) (1, j) = sigmaInv22 S β₀ i j := fun i j ↦ by
    simpa using congrArg (fun M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ ↦ M (Sum.inr i) (Sum.inr j)) hinv_blk
  have hInv22_pos : (sigmaInv22 S β₀).PosDef := posDef_sigmaInv22 hS β₀
  have hInv_mul : (CFC.sqrt (tPrecMatrix S β₀))⁻¹ * sigmaInv22 S β₀ =
      CFC.sqrt (sigmaInv22 S β₀) := by
    rw [tPrecMatrix_eq_sigmaInv22 hS β₀]
    have hsq : CFC.sqrt (sigmaInv22 S β₀) * CFC.sqrt (sigmaInv22 S β₀) = sigmaInv22 S β₀ :=
      CFC.sqrt_mul_sqrt_self _ hInv22_pos.posSemidef.nonneg
    nth_rewrite 2 [← hsq]
    rw [← Matrix.mul_assoc, inv_cfcSqrt_mul_self_mat hInv22_pos, Matrix.one_mul]
  rw [sufficientStat_def]
  let v : Fin 2 × ι → ℝ := ((rotMatrix β₀)ᵀ ⊗ₖ (1 : Matrix ι ι ℝ)) *ᵥ vecR.ofLp
  let r01 : ι → ℝ := fun i ↦ v (0, i)
  let r02 : ι → ℝ := fun i ↦ v (1, i)
  have hinner_eq : ((((aVec β₀)ᵀ ⊗ₖ (1 : Matrix ι ι ℝ)) * S⁻¹).submatrix (fun i ↦ ((), i)) id *ᵥ
      vecR.ofLp) = sigmaInv22 S β₀ *ᵥ (r02 - (sigma21 S β₀ * (sigma11 S β₀)⁻¹) *ᵥ r01) := by
    ext u
    have hassoc2 : ((aVec β₀)ᵀ ⊗ₖ (1 : Matrix ι ι ℝ)) *
        ((rotMatrix β₀ ⊗ₖ (1 : Matrix ι ι ℝ)) * (rotatedCov S β₀)⁻¹ *
          ((rotMatrix β₀)ᵀ ⊗ₖ (1 : Matrix ι ι ℝ))) =
        (((aVec β₀)ᵀ ⊗ₖ (1 : Matrix ι ι ℝ)) * (rotMatrix β₀ ⊗ₖ (1 : Matrix ι ι ℝ))) *
          (rotatedCov S β₀)⁻¹ * ((rotMatrix β₀)ᵀ ⊗ₖ (1 : Matrix ι ι ℝ)) := by
      simp only [Matrix.mul_assoc]
    rw [hS_inv, hassoc2, ha_left]
    have hsub_mul : (((e₁ᵀ ⊗ₖ (1 : Matrix ι ι ℝ)) * (rotatedCov S β₀)⁻¹ *
        ((rotMatrix β₀)ᵀ ⊗ₖ (1 : Matrix ι ι ℝ))).submatrix (fun i ↦ ((), i)) id *ᵥ vecR.ofLp) =
        (((e₁ᵀ ⊗ₖ (1 : Matrix ι ι ℝ)) * (rotatedCov S β₀)⁻¹).submatrix
          (fun i ↦ ((), i)) id) *ᵥ v := by
      have hsub_eq : (((e₁ᵀ ⊗ₖ (1 : Matrix ι ι ℝ)) * (rotatedCov S β₀)⁻¹ *
          ((rotMatrix β₀)ᵀ ⊗ₖ (1 : Matrix ι ι ℝ))).submatrix (fun i ↦ ((), i)) id) =
          (((e₁ᵀ ⊗ₖ (1 : Matrix ι ι ℝ)) * (rotatedCov S β₀)⁻¹).submatrix
            (fun i ↦ ((), i)) id) * ((rotMatrix β₀)ᵀ ⊗ₖ (1 : Matrix ι ι ℝ)) := rfl
      rw [hsub_eq, Matrix.mulVec_mulVec]
    have he1_mul : (((e₁ᵀ ⊗ₖ (1 : Matrix ι ι ℝ)) * (rotatedCov S β₀)⁻¹).submatrix
        (fun i ↦ ((), i)) id) = (rotatedCov S β₀)⁻¹.submatrix (1, ·) id := by
      ext w p
      simp only [Matrix.submatrix_apply, id_eq, Matrix.mul_apply, Matrix.kroneckerMap_apply,
        Matrix.transpose_apply, e₁, Matrix.of_apply, Matrix.one_apply]
      rw [Fintype.sum_prod_type, Fin.sum_univ_two]
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [ite_true, zero_mul, Finset.sum_const_zero, zero_add, h10, ite_false, one_mul,
        ite_mul]
      exact sum_univ_dite_eq w _ _
    rw [hsub_mul, he1_mul]
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Pi.sub_apply]
    rw [Fintype.sum_prod_type, Fin.sum_univ_two]
    simp_rw [hInv21, hInv22, sigmaInv21_def, Matrix.mul_assoc]
    have hneg : (-sigmaInv22 S β₀ * (sigma21 S β₀ * (sigma11 S β₀)⁻¹)) =
        -(sigmaInv22 S β₀ * (sigma21 S β₀ * (sigma11 S β₀)⁻¹)) := by
      rw [Matrix.neg_mul]
    rw [hneg]
    have h1 : (∑ x, (-(sigmaInv22 S β₀ * (sigma21 S β₀ * (sigma11 S β₀)⁻¹))) u x * v (0, x)) =
        -(((sigmaInv22 S β₀ * (sigma21 S β₀ * (sigma11 S β₀)⁻¹)) *ᵥ r01) u) := by
      simp [Matrix.mulVec, dotProduct, r01, ← Finset.sum_neg_distrib]
    have h2 : (∑ x, sigmaInv22 S β₀ u x * v (1, x)) = (sigmaInv22 S β₀ *ᵥ r02) u := rfl
    rw [h1, h2, ← Matrix.mulVec_mulVec, neg_add_eq_sub]
    exact (congr_fun (Matrix.mulVec_sub (sigmaInv22 S β₀) r02
      ((sigma21 S β₀ * (sigma11 S β₀)⁻¹) *ᵥ r01)) u).symm
  ext i
  change (((CFC.sqrt (tPrecMatrix S β₀))⁻¹ *
    ((((aVec β₀)ᵀ ⊗ₖ (1 : Matrix ι ι ℝ)) * S⁻¹).submatrix (fun i ↦ ((), i)) id)) *ᵥ
      vecR.ofLp) i =
    (CFC.sqrt (sigmaInv22 S β₀) *ᵥ (r02 - (sigma21 S β₀ * (sigma11 S β₀)⁻¹) *ᵥ r01)) i
  rw [← Matrix.mulVec_mulVec, hinner_eq, Matrix.mulVec_mulVec, hInv_mul]

/-- Reconstructs `vec(R)` from `(s, t)` by inverting the linear map
`(pivotalStat, sufficientStat)`. -/
def reconstructVecR (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ : ℝ)
    (s t : EuclideanSpace ℝ ι) : EuclideanSpace ℝ (Fin 2 × ι) :=
  ((rotMatrixInv β₀)ᵀ ⊗ₖ (1 : Matrix ι ι ℝ)).toEuclideanLin
    (WithLp.toLp 2 fun p : Fin 2 × ι ↦
      if p.1 = 0 then ((CFC.sqrt (sigma11 S β₀)).toEuclideanLin s).ofLp p.2
      else (((CFC.sqrt (sigmaInv22 S β₀))⁻¹).toEuclideanLin t +
        (sigma21 S β₀ * (sigma11 S β₀)⁻¹).toEuclideanLin
          ((CFC.sqrt (sigma11 S β₀)).toEuclideanLin s)).ofLp p.2)

lemma reconstructVecR_def (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ : ℝ)
    (s t : EuclideanSpace ℝ ι) :
    reconstructVecR S β₀ s t =
      ((rotMatrixInv β₀)ᵀ ⊗ₖ (1 : Matrix ι ι ℝ)).toEuclideanLin
        (WithLp.toLp 2 fun p : Fin 2 × ι ↦
          if p.1 = 0 then ((CFC.sqrt (sigma11 S β₀)).toEuclideanLin s).ofLp p.2
          else (((CFC.sqrt (sigmaInv22 S β₀))⁻¹).toEuclideanLin t +
            (sigma21 S β₀ * (sigma11 S β₀)⁻¹).toEuclideanLin
              ((CFC.sqrt (sigma11 S β₀)).toEuclideanLin s)).ofLp p.2) := by
  unfold reconstructVecR; rfl

@[fun_prop]
theorem measurable_reconstructVecR (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ : ℝ)
    (t : EuclideanSpace ℝ ι) :
    Measurable (fun s ↦ reconstructVecR S β₀ s t) := by
  simp_rw [reconstructVecR_def]
  fun_prop

private lemma rotated_reconstructVecR (S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (β₀ : ℝ)
    (s t : EuclideanSpace ℝ ι) :
    ((rotMatrix β₀)ᵀ ⊗ₖ (1 : Matrix ι ι ℝ)).toEuclideanLin (reconstructVecR S β₀ s t) =
      WithLp.toLp 2 (fun p : Fin 2 × ι ↦
        if p.1 = 0 then ((CFC.sqrt (sigma11 S β₀)).toEuclideanLin s) p.2
        else (((CFC.sqrt (sigmaInv22 S β₀))⁻¹).toEuclideanLin t +
          (sigma21 S β₀ * (sigma11 S β₀)⁻¹).toEuclideanLin
            ((CFC.sqrt (sigma11 S β₀)).toEuclideanLin s)) p.2) := by
  rw [reconstructVecR_def]
  have hmul : ((rotMatrix β₀)ᵀ ⊗ₖ (1 : Matrix ι ι ℝ)) *
      ((rotMatrixInv β₀)ᵀ ⊗ₖ (1 : Matrix ι ι ℝ)) = 1 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, ← Matrix.transpose_mul, rotMatrixInv_mul,
      Matrix.transpose_one, Matrix.one_kronecker_one]
  ext ⟨c, i⟩
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hmul,
    Matrix.one_mulVec, WithLp.ofLp_toLp]

/-- Left inverse: recovering `pivotalStat` from `reconstructVecR`. -/
theorem pivotalStat_reconstructVecR {S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ} (hS : S.PosDef)
    (β₀ : ℝ) (s t : EuclideanSpace ℝ ι) :
    pivotalStat S β₀ (reconstructVecR S β₀ s t) = s := by
  rw [pivotalStat_eq_inv_cfcSqrt_rotated, rotated_reconstructVecR]
  have hS11 : (sigma11 S β₀).PosDef := posDef_sigma11 hS β₀
  have hmul : (CFC.sqrt (sigma11 S β₀))⁻¹ * CFC.sqrt (sigma11 S β₀) = 1 :=
    inv_cfcSqrt_mul_self_mat hS11
  ext i
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, ite_true, WithLp.toLp_ofLp,
    Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]

/-- Left inverse: recovering `sufficientStat` from `reconstructVecR`. -/
theorem sufficientStat_reconstructVecR {S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ} (hS : S.PosDef)
    (β₀ : ℝ) (s t : EuclideanSpace ℝ ι) :
    sufficientStat S β₀ (reconstructVecR S β₀ s t) = t := by
  rw [sufficientStat_eq_cfcSqrt_schur hS, rotated_reconstructVecR]
  have hInv22 : (sigmaInv22 S β₀).PosDef := posDef_sigmaInv22 hS β₀
  have h1 : (WithLp.toLp 2 fun i : ι ↦
      if (1 : Fin 2) = 0 then ((CFC.sqrt (sigma11 S β₀)).toEuclideanLin s) i
      else (((CFC.sqrt (sigmaInv22 S β₀))⁻¹).toEuclideanLin t +
        (sigma21 S β₀ * (sigma11 S β₀)⁻¹).toEuclideanLin
          ((CFC.sqrt (sigma11 S β₀)).toEuclideanLin s)) i) =
      ((CFC.sqrt (sigmaInv22 S β₀))⁻¹).toEuclideanLin t +
        (sigma21 S β₀ * (sigma11 S β₀)⁻¹).toEuclideanLin
          ((CFC.sqrt (sigma11 S β₀)).toEuclideanLin s) := by
    ext i; simp
  have h0 : (WithLp.toLp 2 fun i : ι ↦
      if (0 : Fin 2) = 0 then ((CFC.sqrt (sigma11 S β₀)).toEuclideanLin s) i
      else (((CFC.sqrt (sigmaInv22 S β₀))⁻¹).toEuclideanLin t +
        (sigma21 S β₀ * (sigma11 S β₀)⁻¹).toEuclideanLin
          ((CFC.sqrt (sigma11 S β₀)).toEuclideanLin s)) i) =
      (CFC.sqrt (sigma11 S β₀)).toEuclideanLin s := by
    ext i; simp
  rw [h1, h0, add_sub_cancel_right]
  ext i
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
    cfcSqrt_mul_inv_self hInv22, Matrix.one_mulVec]

/-- Right inverse:
`reconstructVecR S β₀ (pivotalStat S β₀ vecR) (sufficientStat S β₀ vecR) = vecR`. -/
theorem reconstructVecR_pivotalStat_sufficientStat {S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ}
    (hS : S.PosDef) (β₀ : ℝ) (vecR : EuclideanSpace ℝ (Fin 2 × ι)) :
    reconstructVecR S β₀ (pivotalStat S β₀ vecR) (sufficientStat S β₀ vecR) = vecR := by
  rw [pivotalStat_eq_inv_cfcSqrt_rotated, sufficientStat_eq_cfcSqrt_schur hS, reconstructVecR_def]
  have hS11 : (sigma11 S β₀).PosDef := posDef_sigma11 hS β₀
  have hInv22 : (sigmaInv22 S β₀).PosDef := posDef_sigmaInv22 hS β₀
  have h11 : CFC.sqrt (sigma11 S β₀) * (CFC.sqrt (sigma11 S β₀))⁻¹ = 1 :=
    cfcSqrt_mul_inv_self hS11
  have h22 : (CFC.sqrt (sigmaInv22 S β₀))⁻¹ * CFC.sqrt (sigmaInv22 S β₀) = 1 :=
    inv_cfcSqrt_mul_self_mat hInv22
  have hmul : ((rotMatrixInv β₀)ᵀ ⊗ₖ (1 : Matrix ι ι ℝ)) *
      ((rotMatrix β₀)ᵀ ⊗ₖ (1 : Matrix ι ι ℝ)) = 1 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, ← Matrix.transpose_mul, rotMatrix_mul_inv,
      Matrix.transpose_one, Matrix.one_kronecker_one]
  let r01 : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦
    (((rotMatrix β₀)ᵀ ⊗ₖ (1 : Matrix ι ι ℝ)).toEuclideanLin vecR) (0, i)
  let r02 : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦
    (((rotMatrix β₀)ᵀ ⊗ₖ (1 : Matrix ι ι ℝ)).toEuclideanLin vecR) (1, i)
  have hs11 : (CFC.sqrt (sigma11 S β₀)).toEuclideanLin
      ((CFC.sqrt (sigma11 S β₀))⁻¹.toEuclideanLin r01) = r01 := by
    ext i
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec, h11]
  have hs22 : (CFC.sqrt (sigmaInv22 S β₀))⁻¹.toEuclideanLin
      ((CFC.sqrt (sigmaInv22 S β₀)).toEuclideanLin
        (r02 - (sigma21 S β₀ * (sigma11 S β₀)⁻¹).toEuclideanLin r01)) =
      r02 - (sigma21 S β₀ * (sigma11 S β₀)⁻¹).toEuclideanLin r01 := by
    ext i
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec, h22]
  rw [hs11, hs22, sub_add_cancel]
  have hvec : (WithLp.toLp 2 fun p : Fin 2 × ι ↦
      if p.1 = 0 then r01.ofLp p.2 else r02.ofLp p.2) =
      ((rotMatrix β₀)ᵀ ⊗ₖ (1 : Matrix ι ι ℝ)).toEuclideanLin vecR := by
    ext ⟨c, i⟩
    fin_cases c <;> rfl
  rw [hvec]
  ext p
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hmul,
    Matrix.one_mulVec]

/-- Joint Gaussian distribution of `(S_piv, T)` under `vec(R) ~ N(vec(μ a_{β₀ + Δ}'), S)`:
$(S_{\mathrm{piv}}, T) \sim \mathcal{N}\!\left(\begin{pmatrix} \Delta \Sigma_{11}^{-1/2}\mu \\
(\Sigma^{22})^{1/2}(I_k - \Delta \Sigma_{21}\Sigma_{11}^{-1})\mu \end{pmatrix}, I_{2k}\right)$. -/
theorem hasLaw_joint_pivotalStat_sufficientStat {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ} (hS : S.PosDef) (β₀ Δ : ℝ)
    (μ : EuclideanSpace ℝ ι) {vecR : Ω → EuclideanSpace ℝ (Fin 2 × ι)}
    (hR : HasLaw vecR (multivariateGaussian (vecOuter μ (aVec (β₀ + Δ))) S) P) :
    HasLaw
      (fun ω ↦ WithLp.toLp 2 (Sum.elim (pivotalStat S β₀ (vecR ω)).ofLp
        (sufficientStat S β₀ (vecR ω)).ofLp))
      (multivariateGaussian
        (WithLp.toLp 2 (Sum.elim
          (Δ • ((CFC.sqrt (sigma11 S β₀))⁻¹.toEuclideanLin μ)).ofLp
          ((CFC.sqrt (sigmaInv22 S β₀)).toEuclideanLin
            (μ - Δ • (sigma21 S β₀ * (sigma11 S β₀)⁻¹).toEuclideanLin μ)).ofLp))
        (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)) P := by
  have hS11 : (sigma11 S β₀).PosDef := posDef_sigma11 hS β₀
  have hInv22 : (sigmaInv22 S β₀).PosDef := posDef_sigmaInv22 hS β₀
  have hS0 : (rotatedCov S β₀).PosDef := posDef_rotatedCov hS β₀
  have hR0_law : HasLaw
      (fun ω ↦ ((rotMatrix β₀)ᵀ ⊗ₖ (1 : Matrix ι ι ℝ)).toEuclideanLin (vecR ω))
      (multivariateGaussian (vecOuter μ (aVec Δ)) (rotatedCov S β₀)) P := by
    refine (HasLaw.mk (by fun_prop) ?_).fun_comp hR
    have hmean : ((rotMatrix β₀)ᵀ ⊗ₖ (1 : Matrix ι ι ℝ)).toEuclideanLin
        (vecOuter μ (aVec (β₀ + Δ))) = vecOuter μ (aVec Δ) := by
      ext ⟨c, i⟩
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Matrix.kroneckerMap_apply, Matrix.transpose_apply, Matrix.one_apply, vecOuter_apply]
      rw [Fintype.sum_prod_type, Fin.sum_univ_two]
      fin_cases c
      · simp [rotMatrix, aVec]
        ring
      · simp [rotMatrix, aVec]
    have hcov : ((rotMatrix β₀)ᵀ ⊗ₖ (1 : Matrix ι ι ℝ)) * S *
        ((rotMatrix β₀)ᵀ ⊗ₖ (1 : Matrix ι ι ℝ))ᵀ = rotatedCov S β₀ := by
      rw [← Matrix.kroneckerMap_transpose, Matrix.transpose_transpose, Matrix.transpose_one]
      rfl
    simpa only [add_zero, hmean, hcov] using
      TauCeti.Probability.map_affine_multivariateGaussian (vecOuter μ (aVec (β₀ + Δ)))
        hS.posSemidef ((rotMatrix β₀)ᵀ ⊗ₖ (1 : Matrix ι ι ℝ)) 0
  have hreidx_law : HasLaw
      (fun ω ↦ WithLp.toLp 2 (fun s : ι ⊕ ι ↦
        (((rotMatrix β₀)ᵀ ⊗ₖ (1 : Matrix ι ι ℝ)).toEuclideanLin (vecR ω))
          ((Matrix.finTwoProdEquivSum ι).symm s)))
      (multivariateGaussian
        (WithLp.toLp 2 (Sum.elim (Δ • μ).ofLp μ.ofLp))
        (Matrix.reindexFinTwoBlock (rotatedCov S β₀))) P := by
    have hcomp := (HasLaw.mk (by fun_prop)
      (TauCeti.Probability.map_comp_multivariateGaussian (vecOuter μ (aVec Δ))
        hS0.posSemidef (Matrix.finTwoProdEquivSum ι).symm)).fun_comp hR0_law
    have hmean_eq : (WithLp.toLp 2 fun k : ι ⊕ ι ↦
        vecOuter μ (aVec Δ) ((Matrix.finTwoProdEquivSum ι).symm k)) =
        WithLp.toLp 2 (Sum.elim (Δ • μ).ofLp μ.ofLp) := by
      ext (i | i) <;> simp [vecOuter, aVec]
    have hcov_eq : (rotatedCov S β₀).submatrix (Matrix.finTwoProdEquivSum ι).symm
        (Matrix.finTwoProdEquivSum ι).symm = Matrix.reindexFinTwoBlock (rotatedCov S β₀) := by
      ext (i | i) (j | j) <;> simp
    rwa [hmean_eq, hcov_eq] at hcomp
  let R11 := (CFC.sqrt (sigma11 S β₀))⁻¹
  let Q22 := CFC.sqrt (sigmaInv22 S β₀)
  let C21 := sigma21 S β₀ * (sigma11 S β₀)⁻¹
  let L : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := Matrix.fromBlocks R11 0 (-Q22 * C21) Q22
  have hS12T : (sigma12 S β₀)ᵀ = sigma21 S β₀ := (sigma21_eq_transpose hS β₀).symm
  have hR11_pos : R11.PosDef := ProbabilityTheory.posDef_inv_cfcSqrt hS11
  have hR11T : R11ᵀ = R11 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hR11_pos.isHermitian.eq
  have hQ22T : Q22ᵀ = Q22 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (sigmaInv22 S β₀))).isHermitian.eq
  have hS11_sqrt_unit : IsUnit (CFC.sqrt (sigma11 S β₀)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hS11.isStrictlyPositive.isUnit_cfcSqrt _)
  have hR11_sq : R11 * sigma11 S β₀ * R11 = 1 := by
    have hsq : CFC.sqrt (sigma11 S β₀) * CFC.sqrt (sigma11 S β₀) = sigma11 S β₀ :=
      CFC.sqrt_mul_sqrt_self _ hS11.posSemidef.nonneg
    calc
      R11 * sigma11 S β₀ * R11
          = (CFC.sqrt (sigma11 S β₀))⁻¹ *
              (CFC.sqrt (sigma11 S β₀) * CFC.sqrt (sigma11 S β₀)) *
              (CFC.sqrt (sigma11 S β₀))⁻¹ := by rw [hsq]
      _ = ((CFC.sqrt (sigma11 S β₀))⁻¹ * CFC.sqrt (sigma11 S β₀)) *
            (CFC.sqrt (sigma11 S β₀) * (CFC.sqrt (sigma11 S β₀))⁻¹) := by
              simp only [Matrix.mul_assoc]
      _ = 1 := by
            rw [Matrix.nonsing_inv_mul _ hS11_sqrt_unit,
              Matrix.mul_nonsing_inv _ hS11_sqrt_unit, Matrix.mul_one]
  have hM_pos : (sigma22 S β₀ - sigma21 S β₀ * (sigma11 S β₀)⁻¹ * sigma12 S β₀).PosDef := by
    have hblk : (Matrix.fromBlocks (sigma11 S β₀) (sigma12 S β₀)
        (sigma21 S β₀) (sigma22 S β₀)).PosDef := by
      rw [← reindexFinTwoBlock_rotatedCov_eq]
      exact (posDef_rotatedCov hS β₀).reindexFinTwoBlock
    exact hblk.schurComplement₂₂
  have hQ22_unit : IsUnit Q22.det :=
    (Matrix.isUnit_iff_isUnit_det Q22).mp (hInv22.isStrictlyPositive.isUnit_cfcSqrt _)
  have hQ22_sq : Q22 * (sigmaInv22 S β₀)⁻¹ * Q22 = 1 := by
    have hQQ : Q22 * Q22 = sigmaInv22 S β₀ :=
      CFC.sqrt_mul_sqrt_self _ hInv22.posSemidef.nonneg
    have hQM : Q22 * (sigmaInv22 S β₀)⁻¹ = Q22⁻¹ := by
      calc
        Q22 * (sigmaInv22 S β₀)⁻¹
            = (Q22⁻¹ * Q22) * (Q22 * (sigmaInv22 S β₀)⁻¹) := by
                rw [Matrix.nonsing_inv_mul _ hQ22_unit, Matrix.one_mul]
        _ = Q22⁻¹ * ((Q22 * Q22) * (sigmaInv22 S β₀)⁻¹) := by
              simp only [Matrix.mul_assoc]
        _ = Q22⁻¹ := by
              rw [hQQ, hInv22.mul_nonsing_inv_self, Matrix.mul_one]
    rw [hQM, Matrix.nonsing_inv_mul _ hQ22_unit]
  have hcov_blk : L * Matrix.fromBlocks (sigma11 S β₀) (sigma12 S β₀)
      (sigma21 S β₀) (sigma22 S β₀) * Lᵀ = 1 := by
    have hLT : Lᵀ = Matrix.fromBlocks R11 (-C21ᵀ * Q22) 0 Q22 := by
      rw [Matrix.fromBlocks_transpose, hR11T, Matrix.transpose_zero, Matrix.transpose_mul,
        Matrix.transpose_neg, hQ22T, Matrix.mul_neg, Matrix.neg_mul]
    rw [hLT, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    congr 1
    · simpa [Matrix.mul_assoc] using hR11_sq
    · have h12 : R11 * sigma11 S β₀ * (-C21ᵀ * Q22) + R11 * sigma12 S β₀ * Q22 = 0 := by
        have hS11_invT : (sigma11 S β₀)⁻¹ᵀ = (sigma11 S β₀)⁻¹ := by
          rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
          exact hS11.inv.isHermitian.eq
        have hC21T : C21ᵀ = (sigma11 S β₀)⁻¹ * sigma12 S β₀ := by
          dsimp [C21]
          rw [Matrix.transpose_mul, hS11_invT, ← hS12T, Matrix.transpose_transpose]
        rw [hC21T]
        calc
          R11 * sigma11 S β₀ * (-((sigma11 S β₀)⁻¹ * sigma12 S β₀) * Q22) +
              R11 * sigma12 S β₀ * Q22
              = -(R11 * (sigma11 S β₀ * (sigma11 S β₀)⁻¹) * sigma12 S β₀ * Q22) +
                  R11 * sigma12 S β₀ * Q22 := by
                  simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
          _ = -(R11 * sigma12 S β₀ * Q22) + R11 * sigma12 S β₀ * Q22 := by
                rw [hS11.mul_nonsing_inv_self, Matrix.mul_one]
          _ = 0 := neg_add_cancel _
      simpa [Matrix.mul_assoc] using h12
    · have h21 : (-Q22 * C21 * sigma11 S β₀ + Q22 * sigma21 S β₀) * R11 = 0 := by
        have hsub : -Q22 * C21 * sigma11 S β₀ + Q22 * sigma21 S β₀ = 0 := by
          dsimp [C21]
          calc
            -Q22 * (sigma21 S β₀ * (sigma11 S β₀)⁻¹) * sigma11 S β₀ + Q22 * sigma21 S β₀
                = -(Q22 * sigma21 S β₀ * ((sigma11 S β₀)⁻¹ * sigma11 S β₀)) +
                    Q22 * sigma21 S β₀ := by
                    simp only [Matrix.neg_mul, Matrix.mul_assoc]
            _ = -(Q22 * sigma21 S β₀) + Q22 * sigma21 S β₀ := by
                  rw [hS11.nonsing_inv_mul_self, Matrix.mul_one]
            _ = 0 := neg_add_cancel _
        rw [hsub, Matrix.zero_mul]
      simpa [Matrix.mul_assoc] using h21
    · have h22_mid : (-Q22 * C21 * sigma11 S β₀ + Q22 * sigma21 S β₀) * (-C21ᵀ * Q22) +
          (-Q22 * C21 * sigma12 S β₀ + Q22 * sigma22 S β₀) * Q22 =
          Q22 * (sigmaInv22 S β₀)⁻¹ * Q22 := by
        have hsub : -Q22 * C21 * sigma11 S β₀ + Q22 * sigma21 S β₀ = 0 := by
          dsimp [C21]
          calc
            -Q22 * (sigma21 S β₀ * (sigma11 S β₀)⁻¹) * sigma11 S β₀ + Q22 * sigma21 S β₀
                = -(Q22 * sigma21 S β₀ * ((sigma11 S β₀)⁻¹ * sigma11 S β₀)) +
                    Q22 * sigma21 S β₀ := by
                    simp only [Matrix.neg_mul, Matrix.mul_assoc]
            _ = -(Q22 * sigma21 S β₀) + Q22 * sigma21 S β₀ := by
                  rw [hS11.nonsing_inv_mul_self, Matrix.mul_one]
            _ = 0 := neg_add_cancel _
        rw [hsub, Matrix.zero_mul, zero_add]
        have hschur_inv : (sigmaInv22 S β₀)⁻¹ =
            sigma22 S β₀ - sigma21 S β₀ * (sigma11 S β₀)⁻¹ * sigma12 S β₀ :=
          Matrix.nonsing_inv_nonsing_inv _ hM_pos.det_pos.ne'.isUnit
        rw [hschur_inv]
        dsimp [C21]
        calc
          (-Q22 * (sigma21 S β₀ * (sigma11 S β₀)⁻¹) * sigma12 S β₀ + Q22 * sigma22 S β₀) * Q22
              = (Q22 * sigma22 S β₀ -
                  Q22 * (sigma21 S β₀ * (sigma11 S β₀)⁻¹ * sigma12 S β₀)) * Q22 := by
                  simp only [Matrix.neg_mul, Matrix.mul_assoc, sub_eq_add_neg, add_comm]
          _ = Q22 * (sigma22 S β₀ - sigma21 S β₀ * (sigma11 S β₀)⁻¹ * sigma12 S β₀) * Q22 := by
                  rw [Matrix.mul_sub]
      rw [h22_mid, hQ22_sq]
  have hmapL := (HasLaw.mk (by fun_prop)
    (TauCeti.Probability.map_affine_multivariateGaussian
      (WithLp.toLp 2 (Sum.elim (Δ • μ).ofLp μ.ofLp))
      (hS0.reindexFinTwoBlock.posSemidef) L 0)).fun_comp hreidx_law
  have hcov_eq : L * Matrix.reindexFinTwoBlock (rotatedCov S β₀) * Lᵀ = 1 := by
    rw [reindexFinTwoBlock_rotatedCov_eq]
    exact hcov_blk
  have hL_elim : ∀ u v : EuclideanSpace ℝ ι,
      L.toEuclideanLin (WithLp.toLp 2 (Sum.elim u.ofLp v.ofLp)) =
        WithLp.toLp 2 (Sum.elim
          (R11.toEuclideanLin u).ofLp
          (Q22.toEuclideanLin (v - C21.toEuclideanLin u)).ofLp) := by
    intro u v
    ext s
    have hmv : (L *ᵥ Sum.elim u.ofLp v.ofLp) s =
        Sum.elim (R11 *ᵥ u.ofLp) (Q22 *ᵥ (v.ofLp - C21 *ᵥ u.ofLp)) s := by
      dsimp [L]
      rw [Matrix.fromBlocks_mulVec]
      rcases s with i | i
      · simp
      · simp only [Sum.elim_inr, Matrix.mulVec_mulVec, Matrix.mulVec_sub]
        have hcomp_inl : (u.ofLp ⊕ᵥ v.ofLp) ∘ Sum.inl = u.ofLp := rfl
        have hcomp_inr : (u.ofLp ⊕ᵥ v.ofLp) ∘ Sum.inr = v.ofLp := rfl
        rw [hcomp_inl, hcomp_inr, Matrix.neg_mul, Matrix.neg_mulVec, add_comm]
        rfl
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hmv
  have hmean_eq : L.toEuclideanLin (WithLp.toLp 2 (Sum.elim (Δ • μ).ofLp μ.ofLp)) =
      WithLp.toLp 2 (Sum.elim
        (Δ • ((CFC.sqrt (sigma11 S β₀))⁻¹.toEuclideanLin μ)).ofLp
        ((CFC.sqrt (sigmaInv22 S β₀)).toEuclideanLin
          (μ - Δ • (sigma21 S β₀ * (sigma11 S β₀)⁻¹).toEuclideanLin μ)).ofLp) := by
    have h := hL_elim (Δ • μ) μ
    simpa [R11, Q22, C21, map_smul] using h
  have hfun_eq : (fun ω ↦ L.toEuclideanLin (WithLp.toLp 2 fun s : ι ⊕ ι ↦
      (((rotMatrix β₀)ᵀ ⊗ₖ (1 : Matrix ι ι ℝ)).toEuclideanLin (vecR ω))
        ((Matrix.finTwoProdEquivSum ι).symm s))) =
      fun ω ↦ WithLp.toLp 2 (Sum.elim (pivotalStat S β₀ (vecR ω)).ofLp
        (sufficientStat S β₀ (vecR ω)).ofLp) := by
    ext ω
    let r01 : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦
      (((rotMatrix β₀)ᵀ ⊗ₖ (1 : Matrix ι ι ℝ)).toEuclideanLin (vecR ω)) (0, i)
    let r02 : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦
      (((rotMatrix β₀)ᵀ ⊗ₖ (1 : Matrix ι ι ℝ)).toEuclideanLin (vecR ω)) (1, i)
    have hreidx_eq : (WithLp.toLp 2 fun s : ι ⊕ ι ↦
        (((rotMatrix β₀)ᵀ ⊗ₖ (1 : Matrix ι ι ℝ)).toEuclideanLin (vecR ω))
          ((Matrix.finTwoProdEquivSum ι).symm s)) =
        WithLp.toLp 2 (Sum.elim r01.ofLp r02.ofLp) := by
      ext (i | i) <;> simp [r01, r02]
    rw [hreidx_eq, hL_elim r01 r02, pivotalStat_eq_inv_cfcSqrt_rotated,
      sufficientStat_eq_cfcSqrt_schur hS]
  simpa only [add_zero, hcov_eq, hmean_eq, hfun_eq] using hmapL

/-- Exact marginal Gaussian law of the pivotal statistic $S_{\mathrm{piv}}$:
$S_{\mathrm{piv}} \sim \mathcal{N}(\Delta \Sigma_{11}^{-1/2}\mu, I_k)$. -/
theorem hasLaw_pivotalStat {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ} (hS : S.PosDef) (β₀ Δ : ℝ)
    (μ : EuclideanSpace ℝ ι) {vecR : Ω → EuclideanSpace ℝ (Fin 2 × ι)}
    (hR : HasLaw vecR (multivariateGaussian (vecOuter μ (aVec (β₀ + Δ))) S) P) :
    HasLaw (fun ω ↦ pivotalStat S β₀ (vecR ω))
      (multivariateGaussian (Δ • ((CFC.sqrt (sigma11 S β₀))⁻¹.toEuclideanLin μ)) 1) P := by
  have hj := hasLaw_joint_pivotalStat_sufficientStat hS β₀ Δ μ hR
  have hcomp := (HasLaw.mk (by fun_prop)
    (TauCeti.Probability.map_comp_multivariateGaussian _ Matrix.PosSemidef.one
      (Sum.inl : ι → ι ⊕ ι))).fun_comp hj
  have hfun : (fun ω ↦ WithLp.toLp 2 fun k : ι ↦
      (WithLp.toLp 2 (Sum.elim (pivotalStat S β₀ (vecR ω)).ofLp
        (sufficientStat S β₀ (vecR ω)).ofLp)) (Sum.inl k)) =
      fun ω ↦ pivotalStat S β₀ (vecR ω) := by
    ext ω i; rfl
  have hmean : (WithLp.toLp 2 fun k : ι ↦
      (WithLp.toLp 2 (Sum.elim
        (Δ • ((CFC.sqrt (sigma11 S β₀))⁻¹.toEuclideanLin μ)).ofLp
        ((CFC.sqrt (sigmaInv22 S β₀)).toEuclideanLin
          (μ - Δ • (sigma21 S β₀ * (sigma11 S β₀)⁻¹).toEuclideanLin μ)).ofLp)) (Sum.inl k)) =
      Δ • ((CFC.sqrt (sigma11 S β₀))⁻¹.toEuclideanLin μ) := by
    ext i; rfl
  have hcov : (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ).submatrix Sum.inl Sum.inl = 1 := by
    ext i j; simp [Matrix.one_apply]
  rwa [hfun, hmean, hcov] at hcomp

/-- Under the null hypothesis $\Delta = 0$, $S_{\mathrm{piv}}$ is pivotal with law
$\mathcal{N}(0, I_k)$. -/
theorem hasLaw_pivotalStat_null {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ} (hS : S.PosDef) (β₀ : ℝ)
    (μ : EuclideanSpace ℝ ι) {vecR : Ω → EuclideanSpace ℝ (Fin 2 × ι)}
    (hR : HasLaw vecR (multivariateGaussian (vecOuter μ (aVec β₀)) S) P) :
    HasLaw (fun ω ↦ pivotalStat S β₀ (vecR ω)) (multivariateGaussian 0 1) P := by
  simpa using hasLaw_pivotalStat hS β₀ 0 μ (by simpa using hR)

/-- Exact marginal Gaussian law of the sufficient statistic $T$:
$T \sim \mathcal{N}((\Sigma^{22})^{1/2}(I_k - \Delta \Sigma_{21}\Sigma_{11}^{-1})\mu, I_k)$. -/
theorem hasLaw_sufficientStat {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ} (hS : S.PosDef) (β₀ Δ : ℝ)
    (μ : EuclideanSpace ℝ ι) {vecR : Ω → EuclideanSpace ℝ (Fin 2 × ι)}
    (hR : HasLaw vecR (multivariateGaussian (vecOuter μ (aVec (β₀ + Δ))) S) P) :
    HasLaw (fun ω ↦ sufficientStat S β₀ (vecR ω))
      (multivariateGaussian
        ((CFC.sqrt (sigmaInv22 S β₀)).toEuclideanLin
          (μ - Δ • (sigma21 S β₀ * (sigma11 S β₀)⁻¹).toEuclideanLin μ)) 1) P := by
  have hj := hasLaw_joint_pivotalStat_sufficientStat hS β₀ Δ μ hR
  have hcomp := (HasLaw.mk (by fun_prop)
    (TauCeti.Probability.map_comp_multivariateGaussian _ Matrix.PosSemidef.one
      (Sum.inr : ι → ι ⊕ ι))).fun_comp hj
  have hfun : (fun ω ↦ WithLp.toLp 2 fun k : ι ↦
      (WithLp.toLp 2 (Sum.elim (pivotalStat S β₀ (vecR ω)).ofLp
        (sufficientStat S β₀ (vecR ω)).ofLp)) (Sum.inr k)) =
      fun ω ↦ sufficientStat S β₀ (vecR ω) := by
    ext ω i; rfl
  have hmean : (WithLp.toLp 2 fun k : ι ↦
      (WithLp.toLp 2 (Sum.elim
        (Δ • ((CFC.sqrt (sigma11 S β₀))⁻¹.toEuclideanLin μ)).ofLp
        ((CFC.sqrt (sigmaInv22 S β₀)).toEuclideanLin
          (μ - Δ • (sigma21 S β₀ * (sigma11 S β₀)⁻¹).toEuclideanLin μ)).ofLp)) (Sum.inr k)) =
      (CFC.sqrt (sigmaInv22 S β₀)).toEuclideanLin
        (μ - Δ • (sigma21 S β₀ * (sigma11 S β₀)⁻¹).toEuclideanLin μ) := by
    ext i; rfl
  have hcov : (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ).submatrix Sum.inr Sum.inr = 1 := by
    ext i j; simp [Matrix.one_apply]
  rwa [hfun, hmean, hcov] at hcomp

/-- Independence of the pivotal statistic $S_{\mathrm{piv}}$ and sufficient statistic $T$ under
any parameter value $(\Delta, \mu)$. -/
theorem indepFun_pivotalStat_sufficientStat {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ} (hS : S.PosDef) (β₀ Δ : ℝ)
    (μ : EuclideanSpace ℝ ι) {vecR : Ω → EuclideanSpace ℝ (Fin 2 × ι)}
    (hR : HasLaw vecR (multivariateGaussian (vecOuter μ (aVec (β₀ + Δ))) S) P) :
    IndepFun (fun ω ↦ pivotalStat S β₀ (vecR ω)) (fun ω ↦ sufficientStat S β₀ (vecR ω)) P := by
  have hj := hasLaw_joint_pivotalStat_sufficientStat hS β₀ Δ μ hR
  have : IsProbabilityMeasure P := hR.isProbabilityMeasure
  let Z : Ω → EuclideanSpace ℝ (ι ⊕ ι) := fun ω ↦
    WithLp.toLp 2 (Sum.elim (pivotalStat S β₀ (vecR ω)).ofLp
      (sufficientStat S β₀ (vecR ω)).ofLp)
  let m : EuclideanSpace ℝ (ι ⊕ ι) :=
    WithLp.toLp 2 (Sum.elim
      (Δ • ((CFC.sqrt (sigma11 S β₀))⁻¹.toEuclideanLin μ)).ofLp
      ((CFC.sqrt (sigmaInv22 S β₀)).toEuclideanLin
        (μ - Δ • (sigma21 S β₀ * (sigma11 S β₀)⁻¹).toEuclideanLin μ)).ofLp)
  let μpi : Measure (ι ⊕ ι → ℝ) := Measure.pi fun k : ι ⊕ ι ↦ gaussianReal (m k) 1
  have hind_pi : iIndepFun (fun (k : ι ⊕ ι) (x : ι ⊕ ι → ℝ) ↦ x k) μpi :=
    iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  let sL : Finset (ι ⊕ ι) := Finset.univ.image Sum.inl
  let sR : Finset (ι ⊕ ι) := Finset.univ.image Sum.inr
  have hdisj : Disjoint sL sR := Finset.disjoint_left.mpr fun x hxL hxR ↦ by
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hxL
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hxR
    exact Sum.inl_ne_inr hb.symm
  have hind_fin := hind_pi.indepFun_finset sL sR hdisj (fun _ ↦ by fun_prop)
  let pL : (sL → ℝ) → EuclideanSpace ℝ ι := fun x ↦
    WithLp.toLp 2 fun i : ι ↦ x ⟨Sum.inl i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  let pR : (sR → ℝ) → EuclideanSpace ℝ ι := fun x ↦
    WithLp.toLp 2 fun i : ι ↦ x ⟨Sum.inr i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  have hpL_m : Measurable pL := by fun_prop
  have hpR_m : Measurable pR := by fun_prop
  have hind_pi_LR : IndepFun (fun x : ι ⊕ ι → ℝ ↦ WithLp.toLp 2 fun i ↦ x (Sum.inl i))
      (fun x : ι ⊕ ι → ℝ ↦ WithLp.toLp 2 fun i ↦ x (Sum.inr i)) μpi :=
    hind_fin.comp hpL_m hpR_m
  have hZ_eq : P.map Z = μpi.map (WithLp.toLp 2) :=
    hj.map_eq.trans (TauCeti.Probability.multivariateGaussian_one_eq_map_pi m)
  let fL : EuclideanSpace ℝ (ι ⊕ ι) → EuclideanSpace ℝ ι := fun z ↦
    WithLp.toLp 2 fun i ↦ z (Sum.inl i)
  let fR : EuclideanSpace ℝ (ι ⊕ ι) → EuclideanSpace ℝ ι := fun z ↦
    WithLp.toLp 2 fun i ↦ z (Sum.inr i)
  have hfL_m : Measurable fL := by fun_prop
  have hfR_m : Measurable fR := by fun_prop
  have hP_pair : (fun ω ↦ (pivotalStat S β₀ (vecR ω), sufficientStat S β₀ (vecR ω))) =
      (fun z ↦ (fL z, fR z)) ∘ Z := by
    ext ω <;> rfl
  have hP_L : (fun ω ↦ pivotalStat S β₀ (vecR ω)) = fL ∘ Z := by
    ext ω i; rfl
  have hP_R : (fun ω ↦ sufficientStat S β₀ (vecR ω)) = fR ∘ Z := by
    ext ω i; rfl
  have h1 : AEMeasurable (fun ω ↦ pivotalStat S β₀ (vecR ω)) P :=
    hP_L.symm ▸ hfL_m.comp_aemeasurable hj.aemeasurable
  have h2 : AEMeasurable (fun ω ↦ sufficientStat S β₀ (vecR ω)) P :=
    hP_R.symm ▸ hfR_m.comp_aemeasurable hj.aemeasurable
  rw [indepFun_iff_map_prod_eq_prod_map_map h1 h2, hP_pair, hP_L, hP_R,
    ← AEMeasurable.map_map_of_aemeasurable (hfL_m.prodMk hfR_m).aemeasurable hj.aemeasurable,
    ← AEMeasurable.map_map_of_aemeasurable hfL_m.aemeasurable hj.aemeasurable,
    ← AEMeasurable.map_map_of_aemeasurable hfR_m.aemeasurable hj.aemeasurable,
    hZ_eq,
    Measure.map_map (hfL_m.prodMk hfR_m) (by fun_prop),
    Measure.map_map hfL_m (by fun_prop),
    Measure.map_map hfR_m (by fun_prop)]
  exact (indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)).mp hind_pi_LR

end SufficientAndPivotalStatistics

end Papers.arxiv_2603_21004

end

