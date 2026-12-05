module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ohad Sheelo, Tal Golan, Ari Pakman,
   "Gaussian BROJA Partial Information Decomposition in Closed Form", arXiv:2610.13464 (v1),
   https://arxiv.org/abs/2610.13464. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2610_13464.BrojaDefinitions
public import Papers.arxiv_2610_13464.MatrixTools
public import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.Analysis.Matrix.CovariancePseudoInverse
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Independence

/-!
# Linear-Gaussian Channel Representations and Garbling Kernels

This module formalizes Section 3.2 (`subsec:gaussian-matrix-tools`, `eq:gaussian-experiment`,
`eq:posterior-precision`) and Appendix B.2 (`app:gaussian-garbling`, Lemma 3
`lem:gaussian-garbling`, and Remark 2 two-stage sufficient-statistic factorization) of
`arXiv:2610.13464v1`:

1. **Linear-Gaussian channel representation (`eq:gaussian-experiment`)**:
   constructing the joint Gaussian law `(M, A)` of `A = μ_A + H_A (M - μ_M) + N_A` and verifying
   its marginal laws, joint covariance matrix, and posterior precision
   `Γ_A⁻¹ = S_M⁻¹ + H_Aᵀ R_A⁻¹ H_A`.
2. **Simultaneous Gaussian garbling**: building a single Gaussian probability space realizing
   `(M, Z, A')` (and for two sources `(M, Z, X', Y')` conditionally independent given `Z`) by
   applying block affine transforms to independent Gaussian components.
3. **Lemma 3 (`lem:gaussian-garbling`)**:
   * **Case 1 (`J_Z ≻ 0`)**: explicit `G = H_A J_Z⁻¹ H_Zᵀ R_Z⁻¹` and
     `S = R_A - H_A J_Z⁻¹ H_Aᵀ ⪰ 0` (`gaussianGarbling_of_posDef`), together with the two-stage
     sufficient-statistic factorization `G (Z - μ_Z) = H_A J_Z⁻¹ T_Z` (Remark 2,
     `sufficientStat` and `gaussianGarbling_twoStage`).
   * **General case (including singular `J_Z`)**: splitting along `U = ker J_Z` (equivalently via
     `J_Z`'s symmetric Moore–Penrose pseudoinverse `J_Z.covariancePseudoInverse` on `range J_Z`),
     yielding `G` and `S ⪰ 0` satisfying `G H_Z = H_A` and `G R_Z Gᵀ + S = R_A` in full generality
     (`exists_gaussianGarbling_matrices`, `exists_gaussianGarbling`).
4. **Joint source–target channel parameters**: extracting `(H_A, R_A)` from an arbitrary
   nondegenerate joint Gaussian law `N(μ, S)` (`channelGain`, `channelNoiseCov`,
   `posDef_channelNoiseCov`, `channel_jointCovMatrix_eq`).

## Main declarations

* `linearChannelMatrix`, `linearChannelMatrix_def`, `linearChannelJointCov`,
  `linearChannelJointCov_def`, `isUnit_linearChannelMatrix`, `posDef_linearChannelJointCov`,
  `inv_gaussianCondCov_linearChannelJointCov`, `channelGain`, `channelGain_def`,
  `channelNoiseCov`, `channelNoiseCov_def`, `posDef_channelNoiseCov`,
  `channel_jointCovMatrix_eq`.
* `garblingGain`, `garblingGain_def`, `garblingNoiseCov`, `garblingNoiseCov_def`,
  `sufficientStat`, `sufficientStat_def`, `gaussianGarbling_twoStage`.
* `garblingMatrices_of_posDef`, `exists_gaussianGarbling_matrices`,
  `gaussianGarbling_of_posDef` (Lemma 3, Case 1), `exists_gaussianGarbling` (Lemma 3, general),
  `exists_compatibleGaussianCoupling_of_common_experiment`.

## Source correspondence

Formalizes Section 3.2 (`subsec:gaussian-matrix-tools`, `eq:gaussian-experiment`,
`eq:posterior-precision`) and Appendix B.2 (`app:gaussian-garbling`, Lemma 3
`lem:gaussian-garbling`, Equations `eq:gaussian-experiment-A`–`eq:garbling-G-S`, Steps 1–4,
Case 2 `eq:H-vanish-on-U`–`eq:reduced-G-S`, and Remark 2 two-stage interpretation) of
Ohad Sheelo, Tal Golan, and Ari Pakman, "Gaussian BROJA Partial Information Decomposition in
Closed Form" (`arXiv:2610.13464v1`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2610_13464

section LinearGaussianGarbling

/-! ### 1. Linear-Gaussian Channel Covariance and Parameter Extraction -/

/-- Block linear transformation `[[I, 0]; [H_A, I]]` mapping `(M - μ_M, N_A)` to
`(M - μ_M, H_A (M - μ_M) + N_A)`. -/
def linearChannelMatrix {ιM ιA : Type*} [DecidableEq ιM] [DecidableEq ιA]
    (H_A : Matrix ιA ιM ℝ) : Matrix (ιM ⊕ ιA) (ιM ⊕ ιA) ℝ :=
  Matrix.fromBlocks (1 : Matrix ιM ιM ℝ) 0 H_A (1 : Matrix ιA ιA ℝ)

/-- Definitional unfolding of `linearChannelMatrix`. -/
theorem linearChannelMatrix_def {ιM ιA : Type*} [DecidableEq ιM] [DecidableEq ιA]
    (H_A : Matrix ιA ιM ℝ) :
    linearChannelMatrix H_A = Matrix.fromBlocks 1 0 H_A 1 := by
  rfl

/-- Joint covariance matrix `[[S_M, S_M H_Aᵀ]; [H_A S_M, R_A + H_A S_M H_Aᵀ]]` of `(M, A)`
for the linear-Gaussian channel `A = μ_A + H_A (M - μ_M) + N_A` (`eq:gaussian-experiment`). -/
def linearChannelJointCov {ιM ιA : Type*} [Fintype ιM]
    (S_M : Matrix ιM ιM ℝ) (H_A : Matrix ιA ιM ℝ) (R_A : Matrix ιA ιA ℝ) :
    Matrix (ιM ⊕ ιA) (ιM ⊕ ιA) ℝ :=
  Matrix.fromBlocks S_M (S_M * H_Aᵀ) (H_A * S_M) (R_A + H_A * S_M * H_Aᵀ)

/-- Definitional unfolding of `linearChannelJointCov`. -/
theorem linearChannelJointCov_def {ιM ιA : Type*} [Fintype ιM]
    (S_M : Matrix ιM ιM ℝ) (H_A : Matrix ιA ιM ℝ) (R_A : Matrix ιA ιA ℝ) :
    linearChannelJointCov S_M H_A R_A =
      Matrix.fromBlocks S_M (S_M * H_Aᵀ) (H_A * S_M) (R_A + H_A * S_M * H_Aᵀ) := by
  rfl

private lemma fromBlocks_diagonal_posSemidef {α β : Type*} [Finite α] [Finite β]
    {A : Matrix α α ℝ} {B : Matrix β β ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (Matrix.fromBlocks A 0 0 B).PosSemidef := by
  classical
  cases nonempty_fintype α
  cases nonempty_fintype β
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ ?_⟩
  · ext (i | i) (j | j)
    · simpa using hA.isHermitian.apply i j
    · simp
    · simp
    · simpa using hB.isHermitian.apply i j
  · have hsplit : star v ⬝ᵥ (Matrix.fromBlocks A 0 0 B *ᵥ v) =
        star (v ∘ Sum.inl) ⬝ᵥ (A *ᵥ (v ∘ Sum.inl)) +
          star (v ∘ Sum.inr) ⬝ᵥ (B *ᵥ (v ∘ Sum.inr)) := by
      simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Finset.mul_sum]
    rw [hsplit]
    exact add_nonneg (hA.dotProduct_mulVec_nonneg _) (hB.dotProduct_mulVec_nonneg _)

private lemma fromBlocks_diagonal_posDef {α β : Type*} [Finite α] [Finite β]
    {A : Matrix α α ℝ} {B : Matrix β β ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    (Matrix.fromBlocks A 0 0 B).PosDef := by
  classical
  cases nonempty_fintype α
  cases nonempty_fintype β
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨(fromBlocks_diagonal_posSemidef hA.posSemidef hB.posSemidef).isHermitian,
    fun v hv ↦ ?_⟩
  have hsplit : star v ⬝ᵥ (Matrix.fromBlocks A 0 0 B *ᵥ v) =
      star (v ∘ Sum.inl) ⬝ᵥ (A *ᵥ (v ∘ Sum.inl)) +
        star (v ∘ Sum.inr) ⬝ᵥ (B *ᵥ (v ∘ Sum.inr)) := by
    simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Finset.mul_sum]
  rw [hsplit]
  by_cases h1 : v ∘ Sum.inl = 0
  · have h2 : v ∘ Sum.inr ≠ 0 := by
      intro h2; apply hv; ext (i | j)
      · exact congr_fun h1 i
      · exact congr_fun h2 j
    exact add_pos_of_nonneg_of_pos (hA.posSemidef.dotProduct_mulVec_nonneg _)
      ((Matrix.posDef_iff_dotProduct_mulVec.mp hB).2 h2)
  · exact add_pos_of_pos_of_nonneg ((Matrix.posDef_iff_dotProduct_mulVec.mp hA).2 h1)
      (hB.posSemidef.dotProduct_mulVec_nonneg _)

private lemma linearChannelMatrix_mul_blockDiag {ιM ιA : Type*}
    [Fintype ιM] [Fintype ιA] [DecidableEq ιM] [DecidableEq ιA]
    (S_M : Matrix ιM ιM ℝ) (H_A : Matrix ιA ιM ℝ) (R_A : Matrix ιA ιA ℝ) :
    linearChannelMatrix H_A * Matrix.fromBlocks S_M 0 0 R_A * (linearChannelMatrix H_A)ᵀ =
      linearChannelJointCov S_M H_A R_A := by
  rw [linearChannelMatrix_def, linearChannelJointCov_def]
  have hT : (Matrix.fromBlocks (1 : Matrix ιM ιM ℝ) 0 H_A (1 : Matrix ιA ιA ℝ))ᵀ =
      Matrix.fromBlocks 1 H_Aᵀ 0 1 := by
    ext (i | i) (j | j) <;> simp [Matrix.transpose_apply, Matrix.one_apply, eq_comm]
  rw [hT, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero,
    add_zero, zero_add]
  congr 1
  simp only [Matrix.mul_assoc, add_comm]

/-- Invertibility of `linearChannelMatrix H_A`. -/
theorem isUnit_linearChannelMatrix {ιM ιA : Type*}
    [Fintype ιM] [Fintype ιA] [DecidableEq ιM] [DecidableEq ιA]
    (H_A : Matrix ιA ιM ℝ) :
    IsUnit (linearChannelMatrix H_A) := by
  have hmul : linearChannelMatrix H_A * linearChannelMatrix (-H_A) = 1 := by
    rw [linearChannelMatrix_def, linearChannelMatrix_def, Matrix.fromBlocks_multiply]
    simp [Matrix.fromBlocks_one]
  have hdet : (linearChannelMatrix H_A).det * (linearChannelMatrix (-H_A)).det = 1 := by
    rw [← Matrix.det_mul, hmul, Matrix.det_one]
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  exact left_ne_zero_of_mul_eq_one hdet

/-- The joint covariance matrix of `(M, H_A (M - μ_M) + N_A)` is positive definite whenever
`S_M ≻ 0` and `R_A ≻ 0`. -/
theorem posDef_linearChannelJointCov {ιM ιA : Type*} [Fintype ιM] [Finite ιA]
    {S_M : Matrix ιM ιM ℝ} {R_A : Matrix ιA ιA ℝ}
    (hS_M : S_M.PosDef) (hR : R_A.PosDef) (H_A : Matrix ιA ιM ℝ) :
    (linearChannelJointCov S_M H_A R_A).PosDef := by
  classical
  cases nonempty_fintype ιA
  rw [← linearChannelMatrix_mul_blockDiag S_M H_A R_A,
    congruence_posDef_iff (isUnit_linearChannelMatrix H_A)]
  exact fromBlocks_diagonal_posDef hS_M hR

/-- The conditional covariance `Γ_A = (linearChannelJointCov S_M H_A R_A).gaussianCondCov` is
positive definite and satisfies the **posterior-precision identity** (`eq:posterior-precision`):
`Γ_A⁻¹ = S_M⁻¹ + H_Aᵀ R_A⁻¹ H_A`. -/
theorem inv_gaussianCondCov_linearChannelJointCov {ιM ιA : Type*}
    [Fintype ιM] [Fintype ιA] [DecidableEq ιM] [DecidableEq ιA]
    {S_M : Matrix ιM ιM ℝ} {R_A : Matrix ιA ιA ℝ}
    (hS_M : S_M.PosDef) (hR : R_A.PosDef) (H_A : Matrix ιA ιM ℝ) :
    let S := linearChannelJointCov S_M H_A R_A
    S.gaussianCondCov.PosDef ∧
      S.gaussianCondCov⁻¹ = S_M⁻¹ + H_Aᵀ * R_A⁻¹ * H_A := by
  intro S
  have hS : S.PosDef := posDef_linearChannelJointCov hS_M hR H_A
  refine ⟨hS.gaussianCondCov, ?_⟩
  have hS_sub : (S.submatrix Sum.inr Sum.inr).PosDef := hS.submatrix Sum.inr_injective
  have hS_MT : S_Mᵀ = S_M := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hS_M.isHermitian.eq
  have h12T : (S_M * H_Aᵀ)ᵀ = H_A * S_M := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, hS_MT]
  have hS_eq : S = Matrix.fromBlocks S_M (S_M * H_Aᵀ) (S_M * H_Aᵀ)ᵀ
      (R_A + H_A * S_M * H_Aᵀ) := by
    dsimp only [S]
    rw [linearChannelJointCov_def, h12T]
  have hwood := inv_gaussianCondCov_fromBlocks_eq_posteriorPrecision (hS_eq ▸ hS)
  have hschur_eq : (Matrix.fromBlocks S_M (S_M * H_Aᵀ) (S_M * H_Aᵀ)ᵀ
      (R_A + H_A * S_M * H_Aᵀ)).gaussianCondCov = S.gaussianCondCov := by
    rw [← hS_eq]
  have hH_eq : (S_M * H_Aᵀ)ᵀ * S_M⁻¹ = H_A := by
    rw [h12T, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv S_M ((Matrix.isUnit_iff_isUnit_det _).mp hS_M.isUnit),
      Matrix.mul_one]
  have hR_eq : R_A + H_A * S_M * H_Aᵀ - H_A * (S_M * H_Aᵀ) = R_A := by
    rw [← Matrix.mul_assoc H_A S_M H_Aᵀ, add_sub_cancel_right]
  rw [hschur_eq] at hwood
  dsimp only at hwood
  rw [hH_eq, hR_eq] at hwood
  exact hwood

/-- Linear-Gaussian channel gain matrix `H_A := Σ_{AM} S_M⁻¹` extracted from a joint covariance
matrix `S` of `(M, A)`. -/
def channelGain {ιM ιA : Type*} [Fintype ιM] [DecidableEq ιM]
    (S : Matrix (ιM ⊕ ιA) (ιM ⊕ ιA) ℝ) : Matrix ιA ιM ℝ :=
  S.submatrix Sum.inr Sum.inl * (S.submatrix Sum.inl Sum.inl)⁻¹

/-- Definitional unfolding of `channelGain`. -/
theorem channelGain_def {ιM ιA : Type*} [Fintype ιM] [DecidableEq ιM]
    (S : Matrix (ιM ⊕ ιA) (ιM ⊕ ιA) ℝ) :
    channelGain S = S.submatrix Sum.inr Sum.inl * (S.submatrix Sum.inl Sum.inl)⁻¹ := by
  rfl

/-- Linear-Gaussian channel noise covariance `R_A := Σ_A - Σ_{AM} S_M⁻¹ Σ_{MA}` extracted from
a joint covariance matrix `S` of `(M, A)`. -/
def channelNoiseCov {ιM ιA : Type*} [Fintype ιM] [DecidableEq ιM]
    (S : Matrix (ιM ⊕ ιA) (ιM ⊕ ιA) ℝ) : Matrix ιA ιA ℝ :=
  S.submatrix Sum.inr Sum.inr -
    S.submatrix Sum.inr Sum.inl * (S.submatrix Sum.inl Sum.inl)⁻¹ * S.submatrix Sum.inl Sum.inr

/-- Definitional unfolding of `channelNoiseCov`. -/
theorem channelNoiseCov_def {ιM ιA : Type*} [Fintype ιM] [DecidableEq ιM]
    (S : Matrix (ιM ⊕ ιA) (ιM ⊕ ιA) ℝ) :
    channelNoiseCov S =
      S.submatrix Sum.inr Sum.inr -
        S.submatrix Sum.inr Sum.inl * (S.submatrix Sum.inl Sum.inl)⁻¹ *
          S.submatrix Sum.inl Sum.inr := by
  rfl

/-- The extracted channel noise covariance `R_A` of a nondegenerate joint Gaussian covariance `S`
is positive definite. -/
theorem posDef_channelNoiseCov {ιM ιA : Type*}
    [Fintype ιM] [DecidableEq ιM] [Finite ιA]
    {S : Matrix (ιM ⊕ ιA) (ιM ⊕ ιA) ℝ} (hS : S.PosDef) :
    (channelNoiseCov S).PosDef := by
  have hS_blk : Matrix.fromBlocks (S.submatrix Sum.inl Sum.inl) (S.submatrix Sum.inl Sum.inr)
      (S.submatrix Sum.inl Sum.inr)ᵀ (S.submatrix Sum.inr Sum.inr) = S := by
    ext (i | i) (j | j)
    · rfl
    · rfl
    · exact hS.isHermitian.apply (Sum.inr i) (Sum.inl j)
    · rfl
  have h21 : (S.submatrix Sum.inl Sum.inr)ᵀ = S.submatrix Sum.inr Sum.inl := by
    ext i j; exact hS.isHermitian.apply (Sum.inr i) (Sum.inl j)
  rw [channelNoiseCov_def, ← h21]
  exact posDef_schurComplement₁₁ (hS_blk.symm ▸ hS)

/-- Every positive-definite joint covariance matrix `S` of `(M, A)` can be written in
linear-Gaussian channel form (`eq:gaussian-experiment`):
`S = linearChannelJointCov S_M (channelGain S) (channelNoiseCov S)`. -/
theorem channel_jointCovMatrix_eq {ιM ιA : Type*}
    [Fintype ιM] [Finite ιA] [DecidableEq ιM]
    {S : Matrix (ιM ⊕ ιA) (ιM ⊕ ιA) ℝ} (hS : S.PosDef) :
    linearChannelJointCov (S.submatrix Sum.inl Sum.inl) (channelGain S) (channelNoiseCov S) =
      S := by
  cases nonempty_fintype ιA
  let S_M := S.submatrix Sum.inl Sum.inl
  let S_MA := S.submatrix Sum.inl Sum.inr
  let S_AM := S.submatrix Sum.inr Sum.inl
  let S_A := S.submatrix Sum.inr Sum.inr
  have hS_M : S_M.PosDef := hS.submatrix Sum.inl_injective
  have h21 : S_MAᵀ = S_AM := by
    ext i j; exact hS.isHermitian.apply (Sum.inr i) (Sum.inl j)
  have hS_MT : S_Mᵀ = S_M := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hS_M.isHermitian.eq
  have hH_mul : channelGain S * S_M = S_AM := by
    change S_AM * S_M⁻¹ * S_M = S_AM
    rw [← h21]
    exact channelMatrix_mul_cov S_MA hS_M
  have hS_M_H_T : S_M * (channelGain S)ᵀ = S_MA := by
    have hT := congrArg Matrix.transpose hH_mul
    rw [Matrix.transpose_mul, hS_MT, ← h21, Matrix.transpose_transpose] at hT
    exact hT
  have h22 : channelNoiseCov S + channelGain S * S_M * (channelGain S)ᵀ = S_A := by
    change (S_A - S_AM * S_M⁻¹ * S_MA) + (S_AM * S_M⁻¹) * S_M * (S_AM * S_M⁻¹)ᵀ = S_A
    rw [← h21]
    exact (cov_eq_schurComplement₁₁_add S_MA S_A hS_M).symm
  rw [linearChannelJointCov_def]
  change Matrix.fromBlocks S_M (S_M * (channelGain S)ᵀ) (channelGain S * S_M)
    (channelNoiseCov S + channelGain S * S_M * (channelGain S)ᵀ) = S
  rw [h22, hH_mul, hS_M_H_T]
  ext (i | i) (j | j) <;> rfl

/-! ### 2. Explicit Garbling Matrices, Two-Stage Factorization, and Singular Case -/

/-- Explicit garbling gain matrix `G = H_A J_Z⁻¹ H_Zᵀ R_Z⁻¹` (`eq:garbling-G-S`). -/
def garblingGain {ιM ιA ιZ : Type*} [Fintype ιM] [DecidableEq ιM] [Fintype ιZ] [DecidableEq ιZ]
    (H_A : Matrix ιA ιM ℝ) (H_Z : Matrix ιZ ιM ℝ) (R_Z : Matrix ιZ ιZ ℝ) : Matrix ιA ιZ ℝ :=
  H_A * (H_Zᵀ * R_Z⁻¹ * H_Z)⁻¹ * H_Zᵀ * R_Z⁻¹

/-- Definitional unfolding of `garblingGain`. -/
theorem garblingGain_def {ιM ιA ιZ : Type*} [Fintype ιM] [DecidableEq ιM]
    [Fintype ιZ] [DecidableEq ιZ]
    (H_A : Matrix ιA ιM ℝ) (H_Z : Matrix ιZ ιM ℝ) (R_Z : Matrix ιZ ιZ ℝ) :
    garblingGain H_A H_Z R_Z =
      H_A * (H_Zᵀ * R_Z⁻¹ * H_Z)⁻¹ * H_Zᵀ * R_Z⁻¹ := by
  rfl

/-- Explicit garbling noise covariance `S = R_A - H_A J_Z⁻¹ H_Aᵀ` (`eq:garbling-G-S`). -/
def garblingNoiseCov {ιM ιA ιZ : Type*} [Fintype ιM] [DecidableEq ιM]
    [Fintype ιZ] [DecidableEq ιZ]
    (H_A : Matrix ιA ιM ℝ) (R_A : Matrix ιA ιA ℝ) (H_Z : Matrix ιZ ιM ℝ) (R_Z : Matrix ιZ ιZ ℝ) :
    Matrix ιA ιA ℝ :=
  R_A - H_A * (H_Zᵀ * R_Z⁻¹ * H_Z)⁻¹ * H_Aᵀ

/-- Definitional unfolding of `garblingNoiseCov`. -/
theorem garblingNoiseCov_def {ιM ιA ιZ : Type*} [Fintype ιM] [DecidableEq ιM]
    [Fintype ιZ] [DecidableEq ιZ]
    (H_A : Matrix ιA ιM ℝ) (R_A : Matrix ιA ιA ℝ) (H_Z : Matrix ιZ ιM ℝ) (R_Z : Matrix ιZ ιZ ℝ) :
    garblingNoiseCov H_A R_A H_Z R_Z = R_A - H_A * (H_Zᵀ * R_Z⁻¹ * H_Z)⁻¹ * H_Aᵀ := by
  rfl

/-- Sufficient statistic `T_Z(z) := H_Zᵀ R_Z⁻¹ (z - μ_Z)` from Remark 2 (Appendix B.2,
`app:gaussian-garbling`). -/
def sufficientStat {ιM ιZ : Type*} [Fintype ιZ] [DecidableEq ιZ]
    (H_Z : Matrix ιZ ιM ℝ) (R_Z : Matrix ιZ ιZ ℝ) (μ_Z : EuclideanSpace ℝ ιZ)
    (z : EuclideanSpace ℝ ιZ) : EuclideanSpace ℝ ιM :=
  (H_Zᵀ * R_Z⁻¹).toEuclideanLin (z - μ_Z)

/-- Definitional unfolding of `sufficientStat`. -/
theorem sufficientStat_def {ιM ιZ : Type*} [Fintype ιZ] [DecidableEq ιZ]
    (H_Z : Matrix ιZ ιM ℝ) (R_Z : Matrix ιZ ιZ ℝ) (μ_Z z : EuclideanSpace ℝ ιZ) :
    sufficientStat H_Z R_Z μ_Z z = (H_Zᵀ * R_Z⁻¹).toEuclideanLin (z - μ_Z) := by
  rfl

private lemma toEuclideanLin_mul_apply {α β γ : Type*}
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    (A : Matrix α β ℝ) (B : Matrix β γ ℝ) (v : EuclideanSpace ℝ γ) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]

/-- **Remark 2 (Two-stage interpretation, Appendix B.2)**: the explicit garbling map factors
through the sufficient statistic `T_Z` via `G (z - μ_Z) = H_A J_Z⁻¹ T_Z(z)`. -/
theorem gaussianGarbling_twoStage {ιM ιA ιZ : Type*} [Fintype ιM] [DecidableEq ιM]
    [Fintype ιZ] [DecidableEq ιZ]
    (H_A : Matrix ιA ιM ℝ) (H_Z : Matrix ιZ ιM ℝ) (R_Z : Matrix ιZ ιZ ℝ)
    (μ_Z z : EuclideanSpace ℝ ιZ) :
    (garblingGain H_A H_Z R_Z).toEuclideanLin (z - μ_Z) =
      (H_A * (H_Zᵀ * R_Z⁻¹ * H_Z)⁻¹).toEuclideanLin (sufficientStat H_Z R_Z μ_Z z) := by
  rw [garblingGain_def, sufficientStat_def, ← toEuclideanLin_mul_apply, Matrix.mul_assoc,
    Matrix.mul_assoc]

/-- **Algebraic core of Lemma 3 (Case 1, `J_Z ≻ 0`)**: Steps 1–3 of `lem:gaussian-garbling`.
When `Γ_Z ≤ Γ_A` and `J_Z = H_Zᵀ R_Z⁻¹ H_Z ≻ 0`, the explicit `(G, S)` of `eq:garbling-G-S`
satisfies `S ⪰ 0`, `G H_Z = H_A`, and `G R_Z Gᵀ + S = R_A`. -/
theorem garblingMatrices_of_posDef {ιM ιA ιZ : Type*}
    [Fintype ιM] [Fintype ιA] [Fintype ιZ]
    [DecidableEq ιM] [DecidableEq ιA] [DecidableEq ιZ]
    {S_M : Matrix ιM ιM ℝ} (hS_M : S_M.PosDef)
    {H_A : Matrix ιA ιM ℝ} {R_A : Matrix ιA ιA ℝ} (hR_A : R_A.PosDef)
    {H_Z : Matrix ιZ ιM ℝ} {R_Z : Matrix ιZ ιZ ℝ} (hR_Z : R_Z.PosDef)
    (hJZ : (H_Zᵀ * R_Z⁻¹ * H_Z).PosDef)
    (horder : (linearChannelJointCov S_M H_Z R_Z).gaussianCondCov ≤
      (linearChannelJointCov S_M H_A R_A).gaussianCondCov) :
    let G := garblingGain H_A H_Z R_Z
    let S := garblingNoiseCov H_A R_A H_Z R_Z
    S.PosSemidef ∧ G * H_Z = H_A ∧ G * R_Z * Gᵀ + S = R_A := by
  intro G S
  let J_A : Matrix ιM ιM ℝ := H_Aᵀ * R_A⁻¹ * H_A
  let J_Z : Matrix ιM ιM ℝ := H_Zᵀ * R_Z⁻¹ * H_Z
  obtain ⟨hΓ_Z_pd, hΓ_Z_inv⟩ := inv_gaussianCondCov_linearChannelJointCov hS_M hR_Z H_Z
  obtain ⟨_, hΓ_A_inv⟩ := inv_gaussianCondCov_linearChannelJointCov hS_M hR_A H_A
  have hinv_le := hΓ_Z_pd.inv_le_inv horder
  rw [hΓ_A_inv, hΓ_Z_inv] at hinv_le
  have hJA_le_JZ : J_A ≤ J_Z := by
    rw [Matrix.le_iff] at hinv_le ⊢
    simpa only [J_A, J_Z, add_sub_add_left_eq_sub] using hinv_le
  have hGH : G * H_Z = H_A := by
    dsimp only [G]
    rw [garblingGain_def, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc H_Zᵀ R_Z⁻¹ H_Z,
      Matrix.mul_assoc H_A J_Z⁻¹ J_Z,
      Matrix.nonsing_inv_mul J_Z ((Matrix.isUnit_iff_isUnit_det _).mp hJZ.isUnit),
      Matrix.mul_one]
  have hblk_A : (Matrix.fromBlocks R_A H_A H_Aᵀ J_A).PosSemidef := by
    cases hR_A.isUnit.nonempty_invertible
    have hcomp : (J_A - H_Aᴴ * R_A⁻¹ * H_A).PosSemidef := by
      have h0 : J_A - H_Aᴴ * R_A⁻¹ * H_A = 0 := by
        simp [J_A, Matrix.conjTranspose_eq_transpose_of_trivial]
      rw [h0]
      exact Matrix.PosSemidef.zero
    have h1 := (Matrix.PosDef.fromBlocks₁₁ H_A J_A hR_A).mpr hcomp
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using h1
  have hblk_diff : (Matrix.fromBlocks (0 : Matrix ιA ιA ℝ) 0 0 (J_Z - J_A)).PosSemidef :=
    fromBlocks_diagonal_posSemidef Matrix.PosSemidef.zero (posSemidef_sub_of_le hJA_le_JZ)
  have hblk_Z : (Matrix.fromBlocks R_A H_A H_Aᵀ J_Z).PosSemidef := by
    have hsum : Matrix.fromBlocks R_A H_A H_Aᵀ J_Z =
        Matrix.fromBlocks R_A H_A H_Aᵀ J_A +
        Matrix.fromBlocks (0 : Matrix ιA ιA ℝ) 0 0 (J_Z - J_A) := by
      ext (i | i) (j | j) <;> simp
    rw [hsum]
    exact hblk_A.add hblk_diff
  have hS_psd : S.PosSemidef := by
    dsimp only [S]
    rw [garblingNoiseCov_def]
    cases hJZ.isUnit.nonempty_invertible
    have hsch := (Matrix.PosDef.fromBlocks₂₂ R_A H_A hJZ).mp
      (by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hblk_Z)
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hsch
  have hR_ZT : (R_Z⁻¹)ᵀ = R_Z⁻¹ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hR_Z.inv.isHermitian.eq
  have hJZ_T : (J_Z⁻¹)ᵀ = J_Z⁻¹ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hJZ.inv.isHermitian.eq
  have hGT : Gᵀ = R_Z⁻¹ * H_Z * J_Z⁻¹ * H_Aᵀ := by
    dsimp only [G]
    rw [garblingGain_def]
    change (H_A * J_Z⁻¹ * H_Zᵀ * R_Z⁻¹)ᵀ = R_Z⁻¹ * H_Z * J_Z⁻¹ * H_Aᵀ
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hR_ZT, hJZ_T, Matrix.mul_assoc]
  have hR1 : R_Z⁻¹ * R_Z * R_Z⁻¹ = R_Z⁻¹ := by
    rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hR_Z.isUnit), Matrix.one_mul]
  have hcov_eq : G * R_Z * Gᵀ + S = R_A := by
    have hGRG : G * R_Z * Gᵀ = H_A * J_Z⁻¹ * H_Aᵀ := by
      calc G * R_Z * Gᵀ
          = H_A * J_Z⁻¹ * H_Zᵀ * (R_Z⁻¹ * R_Z * R_Z⁻¹) * H_Z * J_Z⁻¹ * H_Aᵀ := by
              rw [hGT]; dsimp only [G]; rw [garblingGain_def]
              change (H_A * J_Z⁻¹ * H_Zᵀ * R_Z⁻¹) * R_Z * (R_Z⁻¹ * H_Z * J_Z⁻¹ * H_Aᵀ) = _
              simp only [Matrix.mul_assoc]
        _ = H_A * J_Z⁻¹ * (H_Zᵀ * R_Z⁻¹ * H_Z) * J_Z⁻¹ * H_Aᵀ := by
              rw [hR1]; simp only [Matrix.mul_assoc]
        _ = H_A * (J_Z⁻¹ * J_Z) * J_Z⁻¹ * H_Aᵀ := by simp only [J_Z, Matrix.mul_assoc]
        _ = H_A * J_Z⁻¹ * H_Aᵀ := by
              rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hJZ.isUnit),
                Matrix.mul_one]
    rw [hGRG]
    dsimp only [S]
    rw [garblingNoiseCov_def]
    exact add_sub_cancel _ _
  exact ⟨hS_psd, hGH, hcov_eq⟩

/-- **Algebraic core of Lemma 3 (General case, including singular `J_Z`)**:
using the symmetric Moore–Penrose pseudoinverse `J_Z⁺ = J_Z.covariancePseudoInverse` (which agrees
with the reduced-subspace construction `B (Bᵀ J_Z B)⁻¹ Bᵀ` of Case 2 in `lem:gaussian-garbling`),
there always exist `G` and `S ⪰ 0` with `G H_Z = H_A` and `G R_Z Gᵀ + S = R_A`. -/
theorem exists_gaussianGarbling_matrices {ιM ιA ιZ : Type*}
    [Fintype ιM] [Fintype ιA] [Fintype ιZ]
    [DecidableEq ιA] [DecidableEq ιZ]
    {S_M : Matrix ιM ιM ℝ} (hS_M : S_M.PosDef)
    {H_A : Matrix ιA ιM ℝ} {R_A : Matrix ιA ιA ℝ} (hR_A : R_A.PosDef)
    {H_Z : Matrix ιZ ιM ℝ} {R_Z : Matrix ιZ ιZ ℝ} (hR_Z : R_Z.PosDef)
    (horder : (linearChannelJointCov S_M H_Z R_Z).gaussianCondCov ≤
      (linearChannelJointCov S_M H_A R_A).gaussianCondCov) :
    ∃ (G : Matrix ιA ιZ ℝ) (S : Matrix ιA ιA ℝ),
      S.PosSemidef ∧ G * H_Z = H_A ∧ G * R_Z * Gᵀ + S = R_A := by
  classical
  let J_A : Matrix ιM ιM ℝ := H_Aᵀ * R_A⁻¹ * H_A
  let J_Z : Matrix ιM ιM ℝ := H_Zᵀ * R_Z⁻¹ * H_Z
  let Jp : Matrix ιM ιM ℝ := J_Z.covariancePseudoInverse
  obtain ⟨hΓ_Z_pd, hΓ_Z_inv⟩ := inv_gaussianCondCov_linearChannelJointCov hS_M hR_Z H_Z
  obtain ⟨_, hΓ_A_inv⟩ := inv_gaussianCondCov_linearChannelJointCov hS_M hR_A H_A
  have hinv_le := hΓ_Z_pd.inv_le_inv horder
  rw [hΓ_A_inv, hΓ_Z_inv] at hinv_le
  have hJA_le_JZ : J_A ≤ J_Z := by
    rw [Matrix.le_iff] at hinv_le ⊢
    simpa only [J_A, J_Z, add_sub_add_left_eq_sub] using hinv_le
  have hJZ_psd : J_Z.PosSemidef := by
    simpa only [J_Z, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hR_Z.inv.posSemidef.conjTranspose_mul_mul_same H_Z
  have hblk_A : (Matrix.fromBlocks R_A H_A H_Aᵀ J_A).PosSemidef := by
    cases hR_A.isUnit.nonempty_invertible
    have hcomp : (J_A - H_Aᴴ * R_A⁻¹ * H_A).PosSemidef := by
      have h0 : J_A - H_Aᴴ * R_A⁻¹ * H_A = 0 := by
        simp [J_A, Matrix.conjTranspose_eq_transpose_of_trivial]
      rw [h0]
      exact Matrix.PosSemidef.zero
    have h1 := (Matrix.PosDef.fromBlocks₁₁ H_A J_A hR_A).mpr hcomp
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using h1
  have hblk_diff : (Matrix.fromBlocks (0 : Matrix ιA ιA ℝ) 0 0 (J_Z - J_A)).PosSemidef :=
    fromBlocks_diagonal_posSemidef Matrix.PosSemidef.zero (posSemidef_sub_of_le hJA_le_JZ)
  have hblk_Z : (Matrix.fromBlocks R_A H_A H_Aᵀ J_Z).PosSemidef := by
    have hsum : Matrix.fromBlocks R_A H_A H_Aᵀ J_Z =
        Matrix.fromBlocks R_A H_A H_Aᵀ J_A +
        Matrix.fromBlocks (0 : Matrix ιA ιA ℝ) 0 0 (J_Z - J_A) := by
      ext (i | i) (j | j) <;> simp
    rw [hsum]
    exact hblk_A.add hblk_diff
  have hHA_proj : H_A * Jp * J_Z = H_A := by
    have h := hblk_Z.toBlocks₁₂_mul_covariancePseudoInverse_mul
    simpa only [Matrix.toBlocks_fromBlocks₁₂, Matrix.toBlocks_fromBlocks₂₂, Jp] using h
  have hS_psd : (R_A - H_A * Jp * H_Aᵀ).PosSemidef := by
    have h := Matrix.PosSemidef.schur_complement₂₂_covariancePseudoInverse
      (by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hblk_Z)
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Jp] using h
  refine ⟨H_A * Jp * H_Zᵀ * R_Z⁻¹, R_A - H_A * Jp * H_Aᵀ, hS_psd, ?_, ?_⟩
  · calc (H_A * Jp * H_Zᵀ * R_Z⁻¹) * H_Z
        = H_A * Jp * (H_Zᵀ * R_Z⁻¹ * H_Z) := by simp only [Matrix.mul_assoc]
      _ = H_A := hHA_proj
  · have hR_ZT : (R_Z⁻¹)ᵀ = R_Z⁻¹ := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact hR_Z.inv.isHermitian.eq
    have hJpT : Jpᵀ = Jp := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact (Matrix.posSemidef_covariancePseudoInverse J_Z).isHermitian.eq
    have hGT : (H_A * Jp * H_Zᵀ * R_Z⁻¹)ᵀ = R_Z⁻¹ * H_Z * Jp * H_Aᵀ := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hR_ZT, hJpT, Matrix.mul_assoc]
    have hR1 : R_Z⁻¹ * R_Z * R_Z⁻¹ = R_Z⁻¹ := by
      rw [Matrix.nonsing_inv_mul _
        ((Matrix.isUnit_iff_isUnit_det _).mp hR_Z.isUnit), Matrix.one_mul]
    have hJp_id : Jp * J_Z * Jp = Jp := Matrix.covariancePseudoInverse_mul_self_mul J_Z
    have hGRG : (H_A * Jp * H_Zᵀ * R_Z⁻¹) * R_Z * (H_A * Jp * H_Zᵀ * R_Z⁻¹)ᵀ =
        H_A * Jp * H_Aᵀ := by
      calc (H_A * Jp * H_Zᵀ * R_Z⁻¹) * R_Z * (H_A * Jp * H_Zᵀ * R_Z⁻¹)ᵀ
          = H_A * Jp * H_Zᵀ * (R_Z⁻¹ * R_Z * R_Z⁻¹) * H_Z * Jp * H_Aᵀ := by
              rw [hGT]; simp only [Matrix.mul_assoc]
        _ = H_A * (Jp * (H_Zᵀ * R_Z⁻¹ * H_Z) * Jp) * H_Aᵀ := by
              rw [hR1]; simp only [Matrix.mul_assoc]
        _ = H_A * Jp * H_Aᵀ := by rw [hJp_id]
    rw [hGRG]
    exact add_sub_cancel _ _

/-! ### 3. Joint Gaussian Space Realization for Single and Simultaneous Garblings -/

private lemma sumEquivProd_fst_ofLp {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x : EuclideanSpace ℝ (ι ⊕ κ)) (i : ι) :
    (EuclideanSpace.sumEquivProd x).1.ofLp i = x.ofLp (Sum.inl i) :=
  rfl

private lemma sumEquivProd_snd_ofLp {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x : EuclideanSpace ℝ (ι ⊕ κ)) (j : κ) :
    (EuclideanSpace.sumEquivProd x).2.ofLp j = x.ofLp (Sum.inr j) :=
  rfl

private lemma sumEquivProd_symm_inl_ofLp {ι κ : Type*} [Fintype ι] [Fintype κ]
    (u : EuclideanSpace ℝ ι) (v : EuclideanSpace ℝ κ) (i : ι) :
    (EuclideanSpace.sumEquivProd.symm (u, v)).ofLp (Sum.inl i) = u.ofLp i :=
  rfl

private lemma sumEquivProd_symm_inr_ofLp {ι κ : Type*} [Fintype ι] [Fintype κ]
    (u : EuclideanSpace ℝ ι) (v : EuclideanSpace ℝ κ) (j : κ) :
    (EuclideanSpace.sumEquivProd.symm (u, v)).ofLp (Sum.inr j) = v.ofLp j :=
  rfl

@[simp]
private lemma toEuclideanLin_ofLp {α β : Type*} [Fintype β] [DecidableEq β]
    (A : Matrix α β ℝ) (v : EuclideanSpace ℝ β) (i : α) :
    (A.toEuclideanLin v).ofLp i = ∑ j, A i j * v.ofLp j :=
  rfl

@[simp]
private lemma mulVec_apply_sum {α β : Type*} [Fintype β]
    (A : Matrix α β ℝ) (v : β → ℝ) (i : α) :
    (A *ᵥ v) i = ∑ j, A i j * v j :=
  rfl

private abbrev garblingSpace (ιM ιZ ιA : Type*) : Type _ :=
  EuclideanSpace ℝ ((ιM ⊕ ιZ) ⊕ ιA)

private def garblingBaseMean {ιM ιZ ιA : Type*} [Fintype ιM] [Fintype ιZ] [Fintype ιA]
    (μ_M : EuclideanSpace ℝ ιM) : EuclideanSpace ℝ ((ιM ⊕ ιZ) ⊕ ιA) :=
  EuclideanSpace.sumEquivProd.symm (EuclideanSpace.sumEquivProd.symm (μ_M, 0), 0)

private def garblingBaseCov {ιM ιZ ιA : Type*}
    (S_M : Matrix ιM ιM ℝ) (R_Z : Matrix ιZ ιZ ℝ) (S : Matrix ιA ιA ℝ) :
    Matrix ((ιM ⊕ ιZ) ⊕ ιA) ((ιM ⊕ ιZ) ⊕ ιA) ℝ :=
  Matrix.fromBlocks (Matrix.fromBlocks S_M 0 0 R_Z) 0 0 S

private def garblingCoordM {ιM ιZ ιA : Type*} [Fintype ιM] [Fintype ιZ] [Fintype ιA]
    (ω : EuclideanSpace ℝ ((ιM ⊕ ιZ) ⊕ ιA)) : EuclideanSpace ℝ ιM :=
  (EuclideanSpace.sumEquivProd (EuclideanSpace.sumEquivProd ω).1).1

private def garblingCoordNZ {ιM ιZ ιA : Type*} [Fintype ιM] [Fintype ιZ] [Fintype ιA]
    (ω : EuclideanSpace ℝ ((ιM ⊕ ιZ) ⊕ ιA)) : EuclideanSpace ℝ ιZ :=
  (EuclideanSpace.sumEquivProd (EuclideanSpace.sumEquivProd ω).1).2

private def garblingCoordW {ιM ιZ ιA : Type*} [Fintype ιM] [Fintype ιZ] [Fintype ιA]
    (ω : EuclideanSpace ℝ ((ιM ⊕ ιZ) ⊕ ιA)) : EuclideanSpace ℝ ιA :=
  (EuclideanSpace.sumEquivProd ω).2

private def garblingObsZ {ιM ιZ ιA : Type*} [Fintype ιM] [DecidableEq ιM]
    [Fintype ιZ] [Fintype ιA]
    (μ_M : EuclideanSpace ℝ ιM) (μ_Z : EuclideanSpace ℝ ιZ) (H_Z : Matrix ιZ ιM ℝ)
    (ω : EuclideanSpace ℝ ((ιM ⊕ ιZ) ⊕ ιA)) : EuclideanSpace ℝ ιZ :=
  μ_Z + H_Z.toEuclideanLin (garblingCoordM ω - μ_M) + garblingCoordNZ ω

private def garblingObsA {ιM ιZ ιA : Type*} [Fintype ιM] [DecidableEq ιM]
    [Fintype ιZ] [DecidableEq ιZ] [Fintype ιA]
    (μ_M : EuclideanSpace ℝ ιM) (μ_Z : EuclideanSpace ℝ ιZ) (H_Z : Matrix ιZ ιM ℝ)
    (μ_A : EuclideanSpace ℝ ιA) (G : Matrix ιA ιZ ℝ)
    (ω : EuclideanSpace ℝ ((ιM ⊕ ιZ) ⊕ ιA)) : EuclideanSpace ℝ ιA :=
  μ_A + G.toEuclideanLin (garblingObsZ μ_M μ_Z H_Z ω - μ_Z) + garblingCoordW ω

private lemma measurable_garblingCoordM {ιM ιZ ιA : Type*}
    [Fintype ιM] [Fintype ιZ] [Fintype ιA] :
    Measurable (garblingCoordM (ιM := ιM) (ιZ := ιZ) (ιA := ιA)) := by
  unfold garblingCoordM
  fun_prop

private lemma measurable_garblingCoordNZ {ιM ιZ ιA : Type*}
    [Fintype ιM] [Fintype ιZ] [Fintype ιA] :
    Measurable (garblingCoordNZ (ιM := ιM) (ιZ := ιZ) (ιA := ιA)) := by
  unfold garblingCoordNZ
  fun_prop

private lemma measurable_garblingCoordW {ιM ιZ ιA : Type*}
    [Fintype ιM] [Fintype ιZ] [Fintype ιA] :
    Measurable (garblingCoordW (ιM := ιM) (ιZ := ιZ) (ιA := ιA)) := by
  unfold garblingCoordW
  fun_prop

private lemma measurable_garblingObsZ {ιM ιZ ιA : Type*}
    [Fintype ιM] [DecidableEq ιM] [Fintype ιZ] [Fintype ιA]
    (μ_M : EuclideanSpace ℝ ιM) (μ_Z : EuclideanSpace ℝ ιZ) (H_Z : Matrix ιZ ιM ℝ) :
    Measurable (garblingObsZ (ιA := ιA) μ_M μ_Z H_Z) :=
  (measurable_const.add
    (H_Z.toEuclideanLin.toContinuousLinearMap.measurable.comp
      (measurable_garblingCoordM.sub measurable_const))).add measurable_garblingCoordNZ

private lemma measurable_garblingObsA {ιM ιZ ιA : Type*}
    [Fintype ιM] [DecidableEq ιM] [Fintype ιZ] [DecidableEq ιZ] [Fintype ιA]
    (μ_M : EuclideanSpace ℝ ιM) (μ_Z : EuclideanSpace ℝ ιZ) (H_Z : Matrix ιZ ιM ℝ)
    (μ_A : EuclideanSpace ℝ ιA) (G : Matrix ιA ιZ ℝ) :
    Measurable (garblingObsA μ_M μ_Z H_Z μ_A G) :=
  (measurable_const.add
    (G.toEuclideanLin.toContinuousLinearMap.measurable.comp
      ((measurable_garblingObsZ μ_M μ_Z H_Z).sub measurable_const))).add measurable_garblingCoordW

private lemma blockTripleTransform_law {ιM ιZ ιA : Type*}
    [Fintype ιM] [Fintype ιZ] [Fintype ιA]
    [DecidableEq ιM] [DecidableEq ιZ] [DecidableEq ιA]
    (μ_M : EuclideanSpace ℝ ιM) {S_M : Matrix ιM ιM ℝ} (hS_M : S_M.PosSemidef)
    (μ_Z : EuclideanSpace ℝ ιZ) (H_Z : Matrix ιZ ιM ℝ) {R_Z : Matrix ιZ ιZ ℝ}
    (hR_Z : R_Z.PosSemidef)
    (μ_A : EuclideanSpace ℝ ιA) (H_A : Matrix ιA ιM ℝ) {R_A : Matrix ιA ιA ℝ}
    (G : Matrix ιA ιZ ℝ) {S : Matrix ιA ιA ℝ} (hS : S.PosSemidef)
    (hGH : G * H_Z = H_A) (hcov : G * R_Z * Gᵀ + S = R_A) :
    HasLaw (fun ω ↦ EuclideanSpace.sumEquivProd.symm
        (garblingCoordM ω, garblingObsZ μ_M μ_Z H_Z ω))
      (multivariateGaussian (EuclideanSpace.sumEquivProd.symm (μ_M, μ_Z))
        (linearChannelJointCov S_M H_Z R_Z))
      (multivariateGaussian (garblingBaseMean (ιZ := ιZ) (ιA := ιA) μ_M)
        (garblingBaseCov S_M R_Z S)) ∧
    HasLaw (garblingCoordW (ιM := ιM) (ιZ := ιZ) (ιA := ιA))
      (multivariateGaussian 0 S)
      (multivariateGaussian (garblingBaseMean (ιZ := ιZ) (ιA := ιA) μ_M)
        (garblingBaseCov S_M R_Z S)) ∧
    IndepFun (fun ω ↦ (garblingObsZ (ιA := ιA) μ_M μ_Z H_Z ω, garblingCoordM ω))
      garblingCoordW
      (multivariateGaussian (garblingBaseMean (ιZ := ιZ) (ιA := ιA) μ_M)
        (garblingBaseCov S_M R_Z S)) ∧
    HasLaw (fun ω ↦ EuclideanSpace.sumEquivProd.symm
        (garblingCoordM ω, garblingObsA μ_M μ_Z H_Z μ_A G ω))
      (multivariateGaussian (EuclideanSpace.sumEquivProd.symm (μ_M, μ_A))
        (linearChannelJointCov S_M H_A R_A))
      (multivariateGaussian (garblingBaseMean (ιZ := ιZ) (ιA := ιA) μ_M)
        (garblingBaseCov S_M R_Z S)) ∧
    (garblingCoordM ⟂ᵢ[garblingObsZ μ_M μ_Z H_Z, measurable_garblingObsZ μ_M μ_Z H_Z;
        multivariateGaussian (garblingBaseMean (ιZ := ιZ) (ιA := ιA) μ_M)
          (garblingBaseCov S_M R_Z S)]
      garblingObsA μ_M μ_Z H_Z μ_A G) ∧
    IsGaussian ((multivariateGaussian (garblingBaseMean (ιZ := ιZ) (ιA := ιA) μ_M)
        (garblingBaseCov S_M R_Z S)).map
      (fun ω ↦ EuclideanSpace.sumEquivProd.symm
        (garblingCoordM ω, EuclideanSpace.sumEquivProd.symm
          (garblingObsZ μ_M μ_Z H_Z ω, garblingObsA μ_M μ_Z H_Z μ_A G ω)))) := by
  have hS₀_psd : (garblingBaseCov S_M R_Z S).PosSemidef :=
    fromBlocks_diagonal_posSemidef (fromBlocks_diagonal_posSemidef hS_M hR_Z) hS
  have hM_meas := measurable_garblingCoordM (ιM := ιM) (ιZ := ιZ) (ιA := ιA)
  have hW_meas := measurable_garblingCoordW (ιM := ιM) (ιZ := ιZ) (ιA := ιA)
  have hZ_meas := measurable_garblingObsZ (ιA := ιA) μ_M μ_Z H_Z
  have hA'_meas := measurable_garblingObsA μ_M μ_Z H_Z μ_A G
  -- 1. Law of (M, Z) via affine projection
  have hMZ_law : HasLaw (fun ω ↦ EuclideanSpace.sumEquivProd.symm
        (garblingCoordM ω, garblingObsZ (ιA := ιA) μ_M μ_Z H_Z ω))
      (multivariateGaussian (EuclideanSpace.sumEquivProd.symm (μ_M, μ_Z))
        (linearChannelJointCov S_M H_Z R_Z))
      (multivariateGaussian (garblingBaseMean μ_M) (garblingBaseCov S_M R_Z S)) := by
    refine ⟨(EuclideanSpace.sumEquivProd.symm.continuous.measurable.comp
      (hM_meas.prodMk hZ_meas)).aemeasurable, ?_⟩
    let L_MZ : Matrix (ιM ⊕ ιZ) ((ιM ⊕ ιZ) ⊕ ιA) ℝ :=
      Matrix.fromCols (linearChannelMatrix H_Z) 0
    let c_MZ : EuclideanSpace ℝ (ιM ⊕ ιZ) :=
      EuclideanSpace.sumEquivProd.symm (0, μ_Z - H_Z.toEuclideanLin μ_M)
    have hfun : (fun ω : EuclideanSpace ℝ ((ιM ⊕ ιZ) ⊕ ιA) ↦ EuclideanSpace.sumEquivProd.symm
          (garblingCoordM ω, garblingObsZ μ_M μ_Z H_Z ω)) =
        fun ω ↦ L_MZ.toEuclideanLin ω + c_MZ := by
      ext ω (i | j)
      · simp [L_MZ, c_MZ, garblingCoordM, linearChannelMatrix_def, Fintype.sum_sum_type,
          Matrix.one_apply]
      · simp [L_MZ, c_MZ, garblingObsZ, garblingCoordM, garblingCoordNZ,
          linearChannelMatrix_def, Fintype.sum_sum_type, Matrix.one_apply]
        ring
    have hmean : L_MZ.toEuclideanLin (garblingBaseMean μ_M) + c_MZ =
        EuclideanSpace.sumEquivProd.symm (μ_M, μ_Z) := by
      ext (i | j) <;>
        simp [L_MZ, c_MZ, garblingBaseMean, linearChannelMatrix_def, Fintype.sum_sum_type,
          Matrix.one_apply]
    have hcov_MZ : L_MZ * garblingBaseCov S_M R_Z S * L_MZᵀ =
        linearChannelJointCov S_M H_Z R_Z := by
      rw [← linearChannelMatrix_mul_blockDiag S_M H_Z R_Z]
      ext (i | i) (j | j) <;>
        simp [L_MZ, garblingBaseCov, Matrix.mul_apply, Fintype.sum_sum_type]
    rw [hfun, TauCeti.Probability.map_affine_multivariateGaussian _ hS₀_psd L_MZ c_MZ,
      hmean, hcov_MZ]
  -- 2. Law of W
  have hW_law : HasLaw (garblingCoordW (ιM := ιM) (ιZ := ιZ) (ιA := ιA))
      (multivariateGaussian 0 S)
      (multivariateGaussian (garblingBaseMean μ_M) (garblingBaseCov S_M R_Z S)) := by
    refine ⟨hW_meas.aemeasurable, ?_⟩
    have hcomp : (garblingCoordW (ιM := ιM) (ιZ := ιZ) (ιA := ιA)) =
        fun x ↦ WithLp.toLp 2 fun k ↦ x (Sum.inr k) := by
      ext ω k; rfl
    rw [hcomp, TauCeti.Probability.map_comp_multivariateGaussian _ hS₀_psd Sum.inr]
    have hμ0 : (WithLp.toLp 2 fun k ↦ (garblingBaseMean (ιZ := ιZ) (ιA := ιA) μ_M) (Sum.inr k)) =
        0 := by ext k; simp [garblingBaseMean]
    rw [hμ0]
    rfl
  -- 3. Independence of (Z, M) and W
  have hind : IndepFun (fun ω ↦ (garblingObsZ (ιA := ιA) μ_M μ_Z H_Z ω, garblingCoordM ω))
      garblingCoordW
      (multivariateGaussian (garblingBaseMean μ_M) (garblingBaseCov S_M R_Z S)) := by
    have hind_base : IndepFun (fun ω : EuclideanSpace ℝ ((ιM ⊕ ιZ) ⊕ ιA) ↦
        (EuclideanSpace.sumEquivProd ω).1) garblingCoordW
        (multivariateGaussian (garblingBaseMean μ_M) (garblingBaseCov S_M R_Z S)) := by
      unfold garblingCoordW
      rw [TauCeti.Probability.indepFun_sumEquivProd_multivariateGaussian_iff _ hS₀_psd]
      rfl
    let φ : EuclideanSpace ℝ (ιM ⊕ ιZ) → EuclideanSpace ℝ ιZ × EuclideanSpace ℝ ιM :=
      fun p ↦ (μ_Z + H_Z.toEuclideanLin ((EuclideanSpace.sumEquivProd p).1 - μ_M) +
        (EuclideanSpace.sumEquivProd p).2, (EuclideanSpace.sumEquivProd p).1)
    exact hind_base.comp (by fun_prop : Measurable φ) measurable_id
  -- 4. Law of (M, A') via affine projection
  have hGH_lin : ∀ v : EuclideanSpace ℝ ιM,
      G.toEuclideanLin (H_Z.toEuclideanLin v) = H_A.toEuclideanLin v := fun v ↦ by
    rw [← toEuclideanLin_mul_apply, hGH]
  have hMA'_law : HasLaw (fun ω ↦ EuclideanSpace.sumEquivProd.symm
        (garblingCoordM ω, garblingObsA μ_M μ_Z H_Z μ_A G ω))
      (multivariateGaussian (EuclideanSpace.sumEquivProd.symm (μ_M, μ_A))
        (linearChannelJointCov S_M H_A R_A))
      (multivariateGaussian (garblingBaseMean μ_M) (garblingBaseCov S_M R_Z S)) := by
    refine ⟨(EuclideanSpace.sumEquivProd.symm.continuous.measurable.comp
      (hM_meas.prodMk hA'_meas)).aemeasurable, ?_⟩
    let L_MA : Matrix (ιM ⊕ ιA) ((ιM ⊕ ιZ) ⊕ ιA) ℝ :=
      Matrix.fromRows
        (Matrix.fromCols (Matrix.fromCols (1 : Matrix ιM ιM ℝ) 0) 0)
        (Matrix.fromCols (Matrix.fromCols H_A G) (1 : Matrix ιA ιA ℝ))
    let c_MA : EuclideanSpace ℝ (ιM ⊕ ιA) :=
      EuclideanSpace.sumEquivProd.symm (0, μ_A - H_A.toEuclideanLin μ_M)
    have hfun : (fun ω : EuclideanSpace ℝ ((ιM ⊕ ιZ) ⊕ ιA) ↦ EuclideanSpace.sumEquivProd.symm
          (garblingCoordM ω, garblingObsA μ_M μ_Z H_Z μ_A G ω)) =
        fun ω ↦ L_MA.toEuclideanLin ω + c_MA := by
      ext ω (i | j)
      · simp [L_MA, c_MA, garblingCoordM, Fintype.sum_sum_type, Matrix.one_apply]
      · have hZ_sub : garblingObsZ μ_M μ_Z H_Z ω - μ_Z =
            H_Z.toEuclideanLin (garblingCoordM ω - μ_M) + garblingCoordNZ ω := by
          unfold garblingObsZ; abel
        have hA'_val : garblingObsA μ_M μ_Z H_Z μ_A G ω =
            μ_A + H_A.toEuclideanLin (garblingCoordM ω - μ_M) +
            G.toEuclideanLin (garblingCoordNZ ω) + garblingCoordW ω := by
          unfold garblingObsA
          rw [hZ_sub, map_add, hGH_lin]
          abel
        simp [hA'_val, L_MA, c_MA, garblingCoordM, garblingCoordNZ, garblingCoordW,
          Fintype.sum_sum_type, Matrix.one_apply]
        ring
    have hmean : L_MA.toEuclideanLin (garblingBaseMean μ_M) + c_MA =
        EuclideanSpace.sumEquivProd.symm (μ_M, μ_A) := by
      ext (i | j) <;>
        simp [L_MA, c_MA, garblingBaseMean, Fintype.sum_sum_type, Matrix.one_apply]
    have hcov_MA : L_MA * garblingBaseCov S_M R_Z S * L_MAᵀ =
        linearChannelJointCov S_M H_A R_A := by
      have hL_mul : L_MA * garblingBaseCov S_M R_Z S * L_MAᵀ =
          Matrix.fromBlocks S_M (S_M * H_Aᵀ) (H_A * S_M)
            ((G * R_Z * Gᵀ + S) + H_A * S_M * H_Aᵀ) := by
        ext (i | i) (j | j)
        · simp [L_MA, garblingBaseCov, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
        · simp [L_MA, garblingBaseCov, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply,
            Matrix.transpose_apply]
        · simp [L_MA, garblingBaseCov, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply,
            Matrix.transpose_apply]
        · simp [L_MA, garblingBaseCov, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply,
            Matrix.transpose_apply]
          ring
      rw [hL_mul, hcov, linearChannelJointCov_def]
    rw [hfun, TauCeti.Probability.map_affine_multivariateGaussian _ hS₀_psd L_MA c_MA,
      hmean, hcov_MA]
  -- 5. Markov chain M - Z - A'
  have hci : garblingCoordM ⟂ᵢ[garblingObsZ μ_M μ_Z H_Z, hZ_meas;
      multivariateGaussian (garblingBaseMean μ_M) (garblingBaseCov S_M R_Z S)]
      garblingObsA μ_M μ_Z H_Z μ_A G :=
    condIndepFun_of_indepFun_prod hM_meas hZ_meas hW_meas hind
      (g := fun p : EuclideanSpace ℝ ιZ × EuclideanSpace ℝ ιA ↦
        μ_A + G.toEuclideanLin (p.1 - μ_Z) + p.2) (by fun_prop)
  -- 6. Joint Gaussianity of (M, Z, A') via explicit affine map L_MZA
  have hgauss : IsGaussian ((multivariateGaussian (garblingBaseMean μ_M)
        (garblingBaseCov S_M R_Z S)).map
      (fun ω ↦ EuclideanSpace.sumEquivProd.symm
        (garblingCoordM ω, EuclideanSpace.sumEquivProd.symm
          (garblingObsZ μ_M μ_Z H_Z ω, garblingObsA μ_M μ_Z H_Z μ_A G ω)))) := by
    let L_MZA : Matrix (ιM ⊕ (ιZ ⊕ ιA)) ((ιM ⊕ ιZ) ⊕ ιA) ℝ :=
      Matrix.fromRows
        (Matrix.fromCols (Matrix.fromCols (1 : Matrix ιM ιM ℝ) 0) 0)
        (Matrix.fromRows
          (Matrix.fromCols (Matrix.fromCols H_Z (1 : Matrix ιZ ιZ ℝ)) 0)
          (Matrix.fromCols (Matrix.fromCols H_A G) (1 : Matrix ιA ιA ℝ)))
    let c_MZA : EuclideanSpace ℝ (ιM ⊕ (ιZ ⊕ ιA)) :=
      EuclideanSpace.sumEquivProd.symm (0, EuclideanSpace.sumEquivProd.symm
        (μ_Z - H_Z.toEuclideanLin μ_M, μ_A - H_A.toEuclideanLin μ_M))
    have hfun_MZA : (fun ω : EuclideanSpace ℝ ((ιM ⊕ ιZ) ⊕ ιA) ↦ EuclideanSpace.sumEquivProd.symm
          (garblingCoordM ω, EuclideanSpace.sumEquivProd.symm
            (garblingObsZ μ_M μ_Z H_Z ω, garblingObsA μ_M μ_Z H_Z μ_A G ω))) =
        fun ω ↦ L_MZA.toEuclideanLin ω + c_MZA := by
      ext ω (i | (j | k))
      · simp [L_MZA, c_MZA, garblingCoordM, Fintype.sum_sum_type, Matrix.one_apply]
      · simp [L_MZA, c_MZA, garblingObsZ, garblingCoordM, garblingCoordNZ,
          Fintype.sum_sum_type, Matrix.one_apply]
        ring
      · have hZ_sub : garblingObsZ μ_M μ_Z H_Z ω - μ_Z =
            H_Z.toEuclideanLin (garblingCoordM ω - μ_M) + garblingCoordNZ ω := by
          unfold garblingObsZ; abel
        have hA'_val : garblingObsA μ_M μ_Z H_Z μ_A G ω =
            μ_A + H_A.toEuclideanLin (garblingCoordM ω - μ_M) +
            G.toEuclideanLin (garblingCoordNZ ω) + garblingCoordW ω := by
          unfold garblingObsA
          rw [hZ_sub, map_add, hGH_lin]
          abel
        simp [hA'_val, L_MZA, c_MZA, garblingCoordM, garblingCoordNZ, garblingCoordW,
          Fintype.sum_sum_type, Matrix.one_apply]
        ring
    rw [hfun_MZA, TauCeti.Probability.map_affine_multivariateGaussian _ hS₀_psd L_MZA c_MZA]
    exact inferInstance
  exact ⟨hMZ_law, hW_law, hind, hMA'_law, hci, hgauss⟩

section GarblingExistential

universe uM uA uZ

/-- **Lemma 3 (`lem:gaussian-garbling`, Case 1: `J_Z ≻ 0`)**:
when `Γ_Z ≤ Γ_A` and `J_Z ≻ 0`, the explicit `(G, S)` of `eq:garbling-G-S` satisfies `S ⪰ 0`,
and realizes a jointly Gaussian triple `(M, Z, A')` with `A' = μ_A + G (Z - μ_Z) + W`,
`W ~ N(0, S)` independent of `(M, Z)`, `(M, A') =^d (M, A)`, and `M - Z - A'`. -/
theorem gaussianGarbling_of_posDef
    {ιM : Type uM} {ιA : Type uA} {ιZ : Type uZ}
    [Fintype ιM] [Fintype ιA] [Fintype ιZ]
    [DecidableEq ιM] [DecidableEq ιA] [DecidableEq ιZ]
    (μ_M : EuclideanSpace ℝ ιM) {S_M : Matrix ιM ιM ℝ} (hS_M : S_M.PosDef)
    (μ_A : EuclideanSpace ℝ ιA) (H_A : Matrix ιA ιM ℝ) {R_A : Matrix ιA ιA ℝ} (hR_A : R_A.PosDef)
    (μ_Z : EuclideanSpace ℝ ιZ) (H_Z : Matrix ιZ ιM ℝ) {R_Z : Matrix ιZ ιZ ℝ} (hR_Z : R_Z.PosDef)
    (hJZ : (H_Zᵀ * R_Z⁻¹ * H_Z).PosDef)
    (horder : (linearChannelJointCov S_M H_Z R_Z).gaussianCondCov ≤
      (linearChannelJointCov S_M H_A R_A).gaussianCondCov) :
    let G := garblingGain H_A H_Z R_Z
    let S := garblingNoiseCov H_A R_A H_Z R_Z
    S.PosSemidef ∧
      ∃ (Ω : Type (max uM uZ uA)) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (P : Measure Ω)
        (_ : IsProbabilityMeasure P) (M : Ω → EuclideanSpace ℝ ιM) (Z : Ω → EuclideanSpace ℝ ιZ)
        (W : Ω → EuclideanSpace ℝ ιA) (_ : Measurable M) (hZ : Measurable Z) (_ : Measurable W),
        HasLaw (fun ω ↦ EuclideanSpace.sumEquivProd.symm (M ω, Z ω))
          (multivariateGaussian (EuclideanSpace.sumEquivProd.symm (μ_M, μ_Z))
            (linearChannelJointCov S_M H_Z R_Z)) P ∧
        HasLaw W (multivariateGaussian 0 S) P ∧
        IndepFun (fun ω ↦ (Z ω, M ω)) W P ∧
        let A' : Ω → EuclideanSpace ℝ ιA :=
          fun ω ↦ μ_A + G.toEuclideanLin (Z ω - μ_Z) + W ω
        HasLaw (fun ω ↦ EuclideanSpace.sumEquivProd.symm (M ω, A' ω))
          (multivariateGaussian (EuclideanSpace.sumEquivProd.symm (μ_M, μ_A))
            (linearChannelJointCov S_M H_A R_A)) P ∧
        (M ⟂ᵢ[Z, hZ; P] A') ∧
        IsGaussian (P.map (fun ω ↦ EuclideanSpace.sumEquivProd.symm
          (M ω, EuclideanSpace.sumEquivProd.symm (Z ω, A' ω)))) := by
  intro G S
  obtain ⟨hS_psd, hGH, hcov⟩ := garblingMatrices_of_posDef hS_M hR_A hR_Z hJZ horder
  obtain ⟨hMZ, hW, hind, hMA', hci, hgauss⟩ :=
    blockTripleTransform_law μ_M hS_M.posSemidef μ_Z H_Z hR_Z.posSemidef μ_A H_A G
      hS_psd hGH hcov
  exact ⟨hS_psd, garblingSpace ιM ιZ ιA, inferInstance, inferInstance,
    multivariateGaussian (garblingBaseMean μ_M) (garblingBaseCov S_M R_Z S), inferInstance,
    garblingCoordM, garblingObsZ μ_M μ_Z H_Z, garblingCoordW,
    measurable_garblingCoordM, measurable_garblingObsZ μ_M μ_Z H_Z, measurable_garblingCoordW,
    hMZ, hW, hind, hMA', hci, hgauss⟩

/-- **Lemma 3 (`lem:gaussian-garbling`, full general form including singular `J_Z`)**:
given `M ~ N(μ_M, S_M)` and linear-Gaussian experiments `A, Z` with `S_M, R_A, R_Z ≻ 0` and
`Γ_Z ≤ Γ_A`, there exist a matrix `G` and a positive-semidefinite matrix `S ⪰ 0` realizing a
jointly Gaussian triple `(M, Z, A')` with `A' = μ_A + G (Z - μ_Z) + W`, `W ~ N(0, S)` independent
of `(M, Z)`, `(M, A') =^d (M, A)`, and the Markov chain `M - Z - A'`. -/
theorem exists_gaussianGarbling
    {ιM : Type uM} {ιA : Type uA} {ιZ : Type uZ}
    [Fintype ιM] [Fintype ιA] [Fintype ιZ]
    [DecidableEq ιM] [DecidableEq ιA] [DecidableEq ιZ]
    (μ_M : EuclideanSpace ℝ ιM) {S_M : Matrix ιM ιM ℝ} (hS_M : S_M.PosDef)
    (μ_A : EuclideanSpace ℝ ιA) (H_A : Matrix ιA ιM ℝ) {R_A : Matrix ιA ιA ℝ} (hR_A : R_A.PosDef)
    (μ_Z : EuclideanSpace ℝ ιZ) (H_Z : Matrix ιZ ιM ℝ) {R_Z : Matrix ιZ ιZ ℝ} (hR_Z : R_Z.PosDef)
    (horder : (linearChannelJointCov S_M H_Z R_Z).gaussianCondCov ≤
      (linearChannelJointCov S_M H_A R_A).gaussianCondCov) :
    ∃ (G : Matrix ιA ιZ ℝ) (S : Matrix ιA ιA ℝ),
      S.PosSemidef ∧
      ∃ (Ω : Type (max uM uZ uA)) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (P : Measure Ω)
        (_ : IsProbabilityMeasure P) (M : Ω → EuclideanSpace ℝ ιM) (Z : Ω → EuclideanSpace ℝ ιZ)
        (W : Ω → EuclideanSpace ℝ ιA) (_ : Measurable M) (hZ : Measurable Z) (_ : Measurable W),
        HasLaw (fun ω ↦ EuclideanSpace.sumEquivProd.symm (M ω, Z ω))
          (multivariateGaussian (EuclideanSpace.sumEquivProd.symm (μ_M, μ_Z))
            (linearChannelJointCov S_M H_Z R_Z)) P ∧
        HasLaw W (multivariateGaussian 0 S) P ∧
        IndepFun (fun ω ↦ (Z ω, M ω)) W P ∧
        let A' : Ω → EuclideanSpace ℝ ιA :=
          fun ω ↦ μ_A + G.toEuclideanLin (Z ω - μ_Z) + W ω
        HasLaw (fun ω ↦ EuclideanSpace.sumEquivProd.symm (M ω, A' ω))
          (multivariateGaussian (EuclideanSpace.sumEquivProd.symm (μ_M, μ_A))
            (linearChannelJointCov S_M H_A R_A)) P ∧
        (M ⟂ᵢ[Z, hZ; P] A') ∧
        IsGaussian (P.map (fun ω ↦ EuclideanSpace.sumEquivProd.symm
          (M ω, EuclideanSpace.sumEquivProd.symm (Z ω, A' ω)))) := by
  obtain ⟨G, S, hS_psd, hGH, hcov⟩ := exists_gaussianGarbling_matrices hS_M hR_A hR_Z horder
  obtain ⟨hMZ, hW, hind, hMA', hci, hgauss⟩ :=
    blockTripleTransform_law μ_M hS_M.posSemidef μ_Z H_Z hR_Z.posSemidef μ_A H_A G
      hS_psd hGH hcov
  exact ⟨G, S, hS_psd, garblingSpace ιM ιZ ιA, inferInstance, inferInstance,
    multivariateGaussian (garblingBaseMean μ_M) (garblingBaseCov S_M R_Z S), inferInstance,
    garblingCoordM, garblingObsZ μ_M μ_Z H_Z, garblingCoordW,
    measurable_garblingCoordM, measurable_garblingObsZ μ_M μ_Z H_Z, measurable_garblingCoordW,
    hMZ, hW, hind, hMA', hci, hgauss⟩

end GarblingExistential

private lemma measurable_garblingPairMap {ιZ ιX ιY : Type*}
    [Fintype ιZ] [Fintype ιX] [Fintype ιY] [DecidableEq ιZ]
    (μ_X : EuclideanSpace ℝ ιX) (G_X : Matrix ιX ιZ ℝ)
    (μ_Y : EuclideanSpace ℝ ιY) (G_Y : Matrix ιY ιZ ℝ) :
    Measurable (fun p : EuclideanSpace ℝ ιZ × EuclideanSpace ℝ (ιX ⊕ ιY) ↦
      (μ_X + G_X.toEuclideanLin (p.1 - 0) + (EuclideanSpace.sumEquivProd p.2).1,
        μ_Y + G_Y.toEuclideanLin (p.1 - 0) + (EuclideanSpace.sumEquivProd p.2).2)) := by
  fun_prop

private lemma garblingObsPair_isGaussian {ιM ιX ιY ιZ : Type*}
    [Fintype ιM] [Fintype ιX] [Fintype ιY] [Fintype ιZ]
    [DecidableEq ιM] [DecidableEq ιX] [DecidableEq ιY] [DecidableEq ιZ]
    (μ_M : EuclideanSpace ℝ ιM) {S_M : Matrix ιM ιM ℝ}
    (H_Z : Matrix ιZ ιM ℝ) {R_Z : Matrix ιZ ιZ ℝ}
    (μ_X : EuclideanSpace ℝ ιX) (H_X : Matrix ιX ιM ℝ) (G_X : Matrix ιX ιZ ℝ) {S_X : Matrix ιX ιX ℝ}
    (hGH_X : G_X * H_Z = H_X)
    (μ_Y : EuclideanSpace ℝ ιY) (H_Y : Matrix ιY ιM ℝ) (G_Y : Matrix ιY ιZ ℝ) {S_Y : Matrix ιY ιY ℝ}
    (hGH_Y : G_Y * H_Z = H_Y)
    (hS₀_psd : (garblingBaseCov S_M R_Z (Matrix.fromBlocks S_X 0 0 S_Y)).PosSemidef) :
    let M := garblingCoordM (ιM := ιM) (ιZ := ιZ) (ιA := ιX ⊕ ιY)
    let W_XY := garblingCoordW (ιM := ιM) (ιZ := ιZ) (ιA := ιX ⊕ ιY)
    let W_X := fun ω ↦ (EuclideanSpace.sumEquivProd (W_XY ω)).1
    let W_Y := fun ω ↦ (EuclideanSpace.sumEquivProd (W_XY ω)).2
    let Z := garblingObsZ (ιA := ιX ⊕ ιY) μ_M 0 H_Z
    let X' := fun ω ↦ μ_X + G_X.toEuclideanLin (Z ω - 0) + W_X ω
    let Y' := fun ω ↦ μ_Y + G_Y.toEuclideanLin (Z ω - 0) + W_Y ω
    IsGaussian (((multivariateGaussian
      (garblingBaseMean (ιZ := ιZ) (ιA := ιX ⊕ ιY) μ_M)
      (garblingBaseCov S_M R_Z (Matrix.fromBlocks S_X 0 0 S_Y))).map
      fun ω ↦ (M ω, X' ω, Y' ω)).map (EuclideanSpace.sumEquivProd.symm ∘
      fun q ↦ (q.1, EuclideanSpace.sumEquivProd.symm q.2))) := by
  intro M W_XY W_X W_Y Z X' Y'
  let N_Z := garblingCoordNZ (ιM := ιM) (ιZ := ιZ) (ιA := ιX ⊕ ιY)
  have hGH_X_lin : ∀ v : EuclideanSpace ℝ ιM,
      G_X.toEuclideanLin (H_Z.toEuclideanLin v) = H_X.toEuclideanLin v := fun v ↦ by
    rw [← toEuclideanLin_mul_apply, hGH_X]
  have hGH_Y_lin : ∀ v : EuclideanSpace ℝ ιM,
      G_Y.toEuclideanLin (H_Z.toEuclideanLin v) = H_Y.toEuclideanLin v := fun v ↦ by
    rw [← toEuclideanLin_mul_apply, hGH_Y]
  have hWX_meas : Measurable W_X :=
    measurable_fst.comp (EuclideanSpace.sumEquivProd.continuous.measurable.comp
      measurable_garblingCoordW)
  have hWY_meas : Measurable W_Y :=
    measurable_snd.comp (EuclideanSpace.sumEquivProd.continuous.measurable.comp
      measurable_garblingCoordW)
  have hZ_meas : Measurable Z := measurable_garblingObsZ μ_M 0 H_Z
  have hfTrip : Measurable (fun ω ↦ (M ω, X' ω, Y' ω)) :=
    measurable_garblingCoordM.prodMk
      (((measurable_const.add
          (G_X.toEuclideanLin.toContinuousLinearMap.measurable.comp
            (hZ_meas.sub measurable_const))).add hWX_meas).prodMk
        ((measurable_const.add
          (G_Y.toEuclideanLin.toContinuousLinearMap.measurable.comp
            (hZ_meas.sub measurable_const))).add hWY_meas))
  let L_MXY : Matrix (ιM ⊕ (ιX ⊕ ιY)) ((ιM ⊕ ιZ) ⊕ (ιX ⊕ ιY)) ℝ :=
    Matrix.fromRows
      (Matrix.fromCols (Matrix.fromCols (1 : Matrix ιM ιM ℝ) 0) 0)
      (Matrix.fromRows
        (Matrix.fromCols (Matrix.fromCols H_X G_X) (Matrix.fromCols (1 : Matrix ιX ιX ℝ) 0))
        (Matrix.fromCols (Matrix.fromCols H_Y G_Y) (Matrix.fromCols 0 (1 : Matrix ιY ιY ℝ))))
  let c_MXY : EuclideanSpace ℝ (ιM ⊕ (ιX ⊕ ιY)) :=
    EuclideanSpace.sumEquivProd.symm (0, EuclideanSpace.sumEquivProd.symm
      (μ_X - H_X.toEuclideanLin μ_M, μ_Y - H_Y.toEuclideanLin μ_M))
  let fPack : EuclideanSpace ℝ ιM × EuclideanSpace ℝ ιX × EuclideanSpace ℝ ιY →
      EuclideanSpace ℝ (ιM ⊕ (ιX ⊕ ιY)) :=
    fun q ↦ EuclideanSpace.sumEquivProd.symm (q.1, EuclideanSpace.sumEquivProd.symm q.2)
  have hfPack : Measurable fPack :=
    EuclideanSpace.sumEquivProd.symm.continuous.measurable.comp
      (measurable_fst.prodMk
        (EuclideanSpace.sumEquivProd.symm.continuous.measurable.comp measurable_snd))
  have hfun_MXY : fPack ∘ (fun ω ↦ (M ω, X' ω, Y' ω)) =
      fun ω ↦ L_MXY.toEuclideanLin ω + c_MXY := by
    ext ω (i | (j | k))
    · change (M ω).ofLp i = (L_MXY.toEuclideanLin ω).ofLp (Sum.inl i) + 0
      rw [add_zero, toEuclideanLin_ofLp, Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [L_MXY, M, garblingCoordM, sumEquivProd_fst_ofLp,
        Matrix.fromRows_apply_inl, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr,
        Matrix.one_apply, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
        ite_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    · have hX'_val : X' ω = μ_X + H_X.toEuclideanLin (M ω) - H_X.toEuclideanLin μ_M +
          G_X.toEuclideanLin (N_Z ω) + W_X ω := by
        dsimp only [X', Z]
        unfold garblingObsZ
        rw [zero_add, sub_zero, map_add, hGH_X_lin, map_sub]
        abel
      have hLHS : (fPack (M ω, X' ω, Y' ω)).ofLp (Sum.inr (Sum.inl j)) =
          μ_X.ofLp j + ∑ m, H_X j m * ω.ofLp (Sum.inl (Sum.inl m)) -
            ∑ m, H_X j m * μ_M.ofLp m +
            ∑ z, G_X j z * ω.ofLp (Sum.inl (Sum.inr z)) +
            ω.ofLp (Sum.inr (Sum.inl j)) := by
        change (X' ω).ofLp j = _
        rw [hX'_val]
        simp only [M, N_Z, W_X, W_XY, garblingCoordM, garblingCoordNZ, garblingCoordW,
          PiLp.add_apply, PiLp.sub_apply, toEuclideanLin_ofLp,
          sumEquivProd_fst_ofLp, sumEquivProd_snd_ofLp]
      have hRHS : (L_MXY.toEuclideanLin ω + c_MXY).ofLp (Sum.inr (Sum.inl j)) =
          ((∑ m, H_X j m * ω.ofLp (Sum.inl (Sum.inl m)) +
            ∑ z, G_X j z * ω.ofLp (Sum.inl (Sum.inr z))) +
            (ω.ofLp (Sum.inr (Sum.inl j)) + 0)) +
            (μ_X.ofLp j - ∑ m, H_X j m * μ_M.ofLp m) := by
        change (L_MXY.toEuclideanLin ω).ofLp (Sum.inr (Sum.inl j)) +
          (μ_X - H_X.toEuclideanLin μ_M).ofLp j = _
        rw [toEuclideanLin_ofLp, Fintype.sum_sum_type, Fintype.sum_sum_type,
          Fintype.sum_sum_type]
        simp only [L_MXY, Matrix.fromRows_apply_inr, Matrix.fromRows_apply_inl,
          Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.one_apply,
          Matrix.zero_apply, zero_mul, Finset.sum_const_zero, ite_mul, one_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, PiLp.sub_apply,
          toEuclideanLin_ofLp]
      change (fPack (M ω, X' ω, Y' ω)).ofLp (Sum.inr (Sum.inl j)) =
        (L_MXY.toEuclideanLin ω + c_MXY).ofLp (Sum.inr (Sum.inl j))
      rw [hLHS, hRHS]
      ring
    · have hY'_val : Y' ω = μ_Y + H_Y.toEuclideanLin (M ω) - H_Y.toEuclideanLin μ_M +
          G_Y.toEuclideanLin (N_Z ω) + W_Y ω := by
        dsimp only [Y', Z]
        unfold garblingObsZ
        rw [zero_add, sub_zero, map_add, hGH_Y_lin, map_sub]
        abel
      have hLHS : (fPack (M ω, X' ω, Y' ω)).ofLp (Sum.inr (Sum.inr k)) =
          μ_Y.ofLp k + ∑ m, H_Y k m * ω.ofLp (Sum.inl (Sum.inl m)) -
            ∑ m, H_Y k m * μ_M.ofLp m +
            ∑ z, G_Y k z * ω.ofLp (Sum.inl (Sum.inr z)) +
            ω.ofLp (Sum.inr (Sum.inr k)) := by
        change (Y' ω).ofLp k = _
        rw [hY'_val]
        simp only [M, N_Z, W_Y, W_XY, garblingCoordM, garblingCoordNZ, garblingCoordW,
          PiLp.add_apply, PiLp.sub_apply, toEuclideanLin_ofLp,
          sumEquivProd_fst_ofLp, sumEquivProd_snd_ofLp]
      have hRHS : (L_MXY.toEuclideanLin ω + c_MXY).ofLp (Sum.inr (Sum.inr k)) =
          ((∑ m, H_Y k m * ω.ofLp (Sum.inl (Sum.inl m)) +
            ∑ z, G_Y k z * ω.ofLp (Sum.inl (Sum.inr z))) +
            (0 + ω.ofLp (Sum.inr (Sum.inr k)))) +
            (μ_Y.ofLp k - ∑ m, H_Y k m * μ_M.ofLp m) := by
        change (L_MXY.toEuclideanLin ω).ofLp (Sum.inr (Sum.inr k)) +
          (μ_Y - H_Y.toEuclideanLin μ_M).ofLp k = _
        rw [toEuclideanLin_ofLp, Fintype.sum_sum_type, Fintype.sum_sum_type,
          Fintype.sum_sum_type]
        simp only [L_MXY, Matrix.fromRows_apply_inr, Matrix.fromCols_apply_inl,
          Matrix.fromCols_apply_inr, Matrix.one_apply, Matrix.zero_apply, zero_mul,
          Finset.sum_const_zero, ite_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ,
          ↓reduceIte, PiLp.sub_apply, toEuclideanLin_ofLp]
      change (fPack (M ω, X' ω, Y' ω)).ofLp (Sum.inr (Sum.inr k)) =
        (L_MXY.toEuclideanLin ω + c_MXY).ofLp (Sum.inr (Sum.inr k))
      rw [hLHS, hRHS]
      ring
  change IsGaussian (((multivariateGaussian
    (garblingBaseMean (ιZ := ιZ) (ιA := ιX ⊕ ιY) μ_M)
    (garblingBaseCov S_M R_Z (Matrix.fromBlocks S_X 0 0 S_Y))).map
    fun ω ↦ (M ω, X' ω, Y' ω)).map fPack)
  rw [Measure.map_map hfPack hfTrip, hfun_MXY,
    TauCeti.Probability.map_affine_multivariateGaussian _ hS₀_psd L_MXY c_MXY]
  exact inferInstance

private lemma simultaneousGarbling_of_matrices {ιM ιX ιY ιZ : Type*}
    [Fintype ιM] [Fintype ιX] [Fintype ιY] [Fintype ιZ]
    [DecidableEq ιM] [DecidableEq ιX] [DecidableEq ιY] [DecidableEq ιZ]
    (μ_M : EuclideanSpace ℝ ιM) {S_M : Matrix ιM ιM ℝ} (hS_M : S_M.PosSemidef)
    (H_Z : Matrix ιZ ιM ℝ) {R_Z : Matrix ιZ ιZ ℝ} (hR_Z : R_Z.PosSemidef)
    (μ_X : EuclideanSpace ℝ ιX) (H_X : Matrix ιX ιM ℝ) {R_X : Matrix ιX ιX ℝ}
    (G_X : Matrix ιX ιZ ℝ) {S_X : Matrix ιX ιX ℝ} (hS_X_psd : S_X.PosSemidef)
    (hGH_X : G_X * H_Z = H_X) (hcov_X : G_X * R_Z * G_Xᵀ + S_X = R_X)
    (μ_Y : EuclideanSpace ℝ ιY) (H_Y : Matrix ιY ιM ℝ) {R_Y : Matrix ιY ιY ℝ}
    (G_Y : Matrix ιY ιZ ℝ) {S_Y : Matrix ιY ιY ℝ} (hS_Y_psd : S_Y.PosSemidef)
    (hGH_Y : G_Y * H_Z = H_Y) (hcov_Y : G_Y * R_Z * G_Yᵀ + S_Y = R_Y) :
    ∃ Q ∈ compatibleGaussianCouplings
        ((multivariateGaussian (EuclideanSpace.sumEquivProd.symm (μ_M, μ_X))
          (linearChannelJointCov S_M H_X R_X)).map EuclideanSpace.sumEquivProd)
        ((multivariateGaussian (EuclideanSpace.sumEquivProd.symm (μ_M, μ_Y))
          (linearChannelJointCov S_M H_Y R_Y)).map EuclideanSpace.sumEquivProd),
      mutualInfoBase 2 Prod.fst Prod.snd Q ≤
        mutualInfoBase 2 Prod.fst Prod.snd
          ((multivariateGaussian (EuclideanSpace.sumEquivProd.symm (μ_M, (0 : EuclideanSpace ℝ ιZ)))
            (linearChannelJointCov S_M H_Z R_Z)).map EuclideanSpace.sumEquivProd) := by
  have hS_W_psd : (Matrix.fromBlocks S_X 0 0 S_Y).PosSemidef :=
    fromBlocks_diagonal_posSemidef hS_X_psd hS_Y_psd
  have hS₀_psd : (garblingBaseCov S_M R_Z (Matrix.fromBlocks S_X 0 0 S_Y)).PosSemidef :=
    fromBlocks_diagonal_posSemidef (fromBlocks_diagonal_posSemidef hS_M hR_Z) hS_W_psd
  obtain ⟨hMZ_W, _, hind_W, _, _, _⟩ :=
    blockTripleTransform_law μ_M hS_M (0 : EuclideanSpace ℝ ιZ) H_Z hR_Z
      (0 : EuclideanSpace ℝ (ιX ⊕ ιY)) (Matrix.fromRows H_X H_Y)
      (R_A := Matrix.fromRows G_X G_Y * R_Z * (Matrix.fromRows G_X G_Y)ᵀ +
        Matrix.fromBlocks S_X 0 0 S_Y)
      (Matrix.fromRows G_X G_Y) hS_W_psd
      (by
        ext (i | j) m
        · simpa [Matrix.mul_apply] using congrFun (congrFun hGH_X i) m
        · simpa [Matrix.mul_apply] using congrFun (congrFun hGH_Y j) m)
      rfl
  let M := garblingCoordM (ιM := ιM) (ιZ := ιZ) (ιA := ιX ⊕ ιY)
  let N_Z := garblingCoordNZ (ιM := ιM) (ιZ := ιZ) (ιA := ιX ⊕ ιY)
  let W_XY := garblingCoordW (ιM := ιM) (ιZ := ιZ) (ιA := ιX ⊕ ιY)
  let W_X := fun ω ↦ (EuclideanSpace.sumEquivProd (W_XY ω)).1
  let W_Y := fun ω ↦ (EuclideanSpace.sumEquivProd (W_XY ω)).2
  let Z := garblingObsZ (ιA := ιX ⊕ ιY) μ_M 0 H_Z
  let X' := fun ω ↦ μ_X + G_X.toEuclideanLin (Z ω - 0) + W_X ω
  let Y' := fun ω ↦ μ_Y + G_Y.toEuclideanLin (Z ω - 0) + W_Y ω
  have hM_meas : Measurable M := measurable_garblingCoordM
  have hNZ_meas : Measurable N_Z := measurable_garblingCoordNZ
  have hWXY_meas : Measurable W_XY := measurable_garblingCoordW
  have hWX_meas : Measurable W_X :=
    measurable_fst.comp (EuclideanSpace.sumEquivProd.continuous.measurable.comp hWXY_meas)
  have hWY_meas : Measurable W_Y :=
    measurable_snd.comp (EuclideanSpace.sumEquivProd.continuous.measurable.comp hWXY_meas)
  have hZ_meas : Measurable Z := measurable_garblingObsZ μ_M 0 H_Z
  have hX'_meas : Measurable X' :=
    (measurable_const.add
      (G_X.toEuclideanLin.toContinuousLinearMap.measurable.comp
        (hZ_meas.sub measurable_const))).add hWX_meas
  have hY'_meas : Measurable Y' :=
    (measurable_const.add
      (G_Y.toEuclideanLin.toContinuousLinearMap.measurable.comp
        (hZ_meas.sub measurable_const))).add hWY_meas
  have hfTrip : Measurable (fun ω ↦ (M ω, X' ω, Y' ω)) :=
    hM_meas.prodMk (hX'_meas.prodMk hY'_meas)
  have hproj_X : (multivariateGaussian (garblingBaseMean (ιZ := ιZ) (ιA := ιX ⊕ ιY) μ_M)
      (garblingBaseCov S_M R_Z (Matrix.fromBlocks S_X 0 0 S_Y))).map
      (fun ω ↦ EuclideanSpace.sumEquivProd.symm
        (EuclideanSpace.sumEquivProd.symm (M ω, N_Z ω), W_X ω)) =
      multivariateGaussian (garblingBaseMean μ_M) (garblingBaseCov S_M R_Z S_X) := by
    let fX : (ιM ⊕ ιZ) ⊕ ιX → (ιM ⊕ ιZ) ⊕ (ιX ⊕ ιY) := Sum.map id Sum.inl
    have hcomp : (fun ω ↦ EuclideanSpace.sumEquivProd.symm
        (EuclideanSpace.sumEquivProd.symm (M ω, N_Z ω), W_X ω)) =
        fun ω ↦ WithLp.toLp 2 fun k ↦ ω (fX k) := by
      ext ω ((i | j) | k) <;> rfl
    rw [hcomp, TauCeti.Probability.map_comp_multivariateGaussian _ hS₀_psd fX]
    have hμ : (WithLp.toLp 2 fun k ↦
        (garblingBaseMean (ιZ := ιZ) (ιA := ιX ⊕ ιY) μ_M) (fX k)) =
        garblingBaseMean (ιZ := ιZ) (ιA := ιX) μ_M := by
      ext ((i | j) | k) <;> simp [garblingBaseMean, fX]
    have hS : (garblingBaseCov S_M R_Z (Matrix.fromBlocks S_X 0 0 S_Y)).submatrix fX fX =
        garblingBaseCov S_M R_Z S_X := by
      ext ((i | j) | k) ((i' | j') | k') <;> rfl
    rw [hμ, hS]
  have hproj_Y : (multivariateGaussian (garblingBaseMean (ιZ := ιZ) (ιA := ιX ⊕ ιY) μ_M)
      (garblingBaseCov S_M R_Z (Matrix.fromBlocks S_X 0 0 S_Y))).map
      (fun ω ↦ EuclideanSpace.sumEquivProd.symm
        (EuclideanSpace.sumEquivProd.symm (M ω, N_Z ω), W_Y ω)) =
      multivariateGaussian (garblingBaseMean μ_M) (garblingBaseCov S_M R_Z S_Y) := by
    let fY : (ιM ⊕ ιZ) ⊕ ιY → (ιM ⊕ ιZ) ⊕ (ιX ⊕ ιY) := Sum.map id Sum.inr
    have hcomp : (fun ω ↦ EuclideanSpace.sumEquivProd.symm
        (EuclideanSpace.sumEquivProd.symm (M ω, N_Z ω), W_Y ω)) =
        fun ω ↦ WithLp.toLp 2 fun k ↦ ω (fY k) := by
      ext ω ((i | j) | k) <;> rfl
    rw [hcomp, TauCeti.Probability.map_comp_multivariateGaussian _ hS₀_psd fY]
    have hμ : (WithLp.toLp 2 fun k ↦
        (garblingBaseMean (ιZ := ιZ) (ιA := ιX ⊕ ιY) μ_M) (fY k)) =
        garblingBaseMean (ιZ := ιZ) (ιA := ιY) μ_M := by
      ext ((i | j) | k) <;> simp [garblingBaseMean, fY]
    have hS : (garblingBaseCov S_M R_Z (Matrix.fromBlocks S_X 0 0 S_Y)).submatrix fY fY =
        garblingBaseCov S_M R_Z S_Y := by
      ext ((i | j) | k) ((i' | j') | k') <;> rfl
    rw [hμ, hS]
  obtain ⟨_, _, _, hMA_X, _, _⟩ :=
    blockTripleTransform_law μ_M hS_M (0 : EuclideanSpace ℝ ιZ) H_Z hR_Z μ_X H_X G_X
      hS_X_psd hGH_X hcov_X
  obtain ⟨_, _, _, hMA_Y, _, _⟩ :=
    blockTripleTransform_law μ_M hS_M (0 : EuclideanSpace ℝ ιZ) H_Z hR_Z μ_Y H_Y G_Y
      hS_Y_psd hGH_Y hcov_Y
  have hproj_X_meas : Measurable (fun ω ↦ EuclideanSpace.sumEquivProd.symm
      (EuclideanSpace.sumEquivProd.symm (M ω, N_Z ω), W_X ω)) :=
    EuclideanSpace.sumEquivProd.symm.continuous.measurable.comp
      ((EuclideanSpace.sumEquivProd.symm.continuous.measurable.comp
        (hM_meas.prodMk hNZ_meas)).prodMk hWX_meas)
  have hproj_Y_meas : Measurable (fun ω ↦ EuclideanSpace.sumEquivProd.symm
      (EuclideanSpace.sumEquivProd.symm (M ω, N_Z ω), W_Y ω)) :=
    EuclideanSpace.sumEquivProd.symm.continuous.measurable.comp
      ((EuclideanSpace.sumEquivProd.symm.continuous.measurable.comp
        (hM_meas.prodMk hNZ_meas)).prodMk hWY_meas)
  have hQ_MX : ((multivariateGaussian (garblingBaseMean (ιZ := ιZ) (ιA := ιX ⊕ ιY) μ_M)
        (garblingBaseCov S_M R_Z (Matrix.fromBlocks S_X 0 0 S_Y))).map
        fun ω ↦ (M ω, X' ω, Y' ω)).map (fun q ↦ (q.1, q.2.1)) =
      (multivariateGaussian (EuclideanSpace.sumEquivProd.symm (μ_M, μ_X))
        (linearChannelJointCov S_M H_X R_X)).map EuclideanSpace.sumEquivProd := by
    let gX : EuclideanSpace ℝ ((ιM ⊕ ιZ) ⊕ ιX) → EuclideanSpace ℝ (ιM ⊕ ιX) :=
      fun p ↦ EuclideanSpace.sumEquivProd.symm
        (garblingCoordM p, garblingObsA μ_M 0 H_Z μ_X G_X p)
    have hgX_meas : Measurable gX :=
      EuclideanSpace.sumEquivProd.symm.continuous.measurable.comp
        (measurable_garblingCoordM.prodMk (measurable_garblingObsA μ_M 0 H_Z μ_X G_X))
    have hcomp1 : (fun q : EuclideanSpace ℝ ιM × EuclideanSpace ℝ ιX × EuclideanSpace ℝ ιY ↦
        (q.1, q.2.1)) ∘ (fun ω ↦ (M ω, X' ω, Y' ω)) =
        EuclideanSpace.sumEquivProd ∘ gX ∘
          (fun ω ↦ EuclideanSpace.sumEquivProd.symm
            (EuclideanSpace.sumEquivProd.symm (M ω, N_Z ω), W_X ω)) := by
      ext ω i <;>
        simp [gX, garblingObsA, garblingObsZ, garblingCoordM, garblingCoordNZ, garblingCoordW,
          X', Z, M, N_Z, W_X]
    have hq1 : Measurable (fun q : EuclideanSpace ℝ ιM × EuclideanSpace ℝ ιX × EuclideanSpace ℝ ιY ↦
        (q.1, q.2.1)) := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    rw [Measure.map_map hq1 hfTrip, hcomp1,
      ← Measure.map_map EuclideanSpace.sumEquivProd.continuous.measurable
        (hgX_meas.comp hproj_X_meas),
      ← Measure.map_map hgX_meas hproj_X_meas, hproj_X, hMA_X.map_eq]
  have hQ_MY : ((multivariateGaussian (garblingBaseMean (ιZ := ιZ) (ιA := ιX ⊕ ιY) μ_M)
        (garblingBaseCov S_M R_Z (Matrix.fromBlocks S_X 0 0 S_Y))).map
        fun ω ↦ (M ω, X' ω, Y' ω)).map (fun q ↦ (q.1, q.2.2)) =
      (multivariateGaussian (EuclideanSpace.sumEquivProd.symm (μ_M, μ_Y))
        (linearChannelJointCov S_M H_Y R_Y)).map EuclideanSpace.sumEquivProd := by
    let gY : EuclideanSpace ℝ ((ιM ⊕ ιZ) ⊕ ιY) → EuclideanSpace ℝ (ιM ⊕ ιY) :=
      fun p ↦ EuclideanSpace.sumEquivProd.symm
        (garblingCoordM p, garblingObsA μ_M 0 H_Z μ_Y G_Y p)
    have hgY_meas : Measurable gY :=
      EuclideanSpace.sumEquivProd.symm.continuous.measurable.comp
        (measurable_garblingCoordM.prodMk (measurable_garblingObsA μ_M 0 H_Z μ_Y G_Y))
    have hcomp1 : (fun q : EuclideanSpace ℝ ιM × EuclideanSpace ℝ ιX × EuclideanSpace ℝ ιY ↦
        (q.1, q.2.2)) ∘ (fun ω ↦ (M ω, X' ω, Y' ω)) =
        EuclideanSpace.sumEquivProd ∘ gY ∘
          (fun ω ↦ EuclideanSpace.sumEquivProd.symm
            (EuclideanSpace.sumEquivProd.symm (M ω, N_Z ω), W_Y ω)) := by
      ext ω i <;>
        simp [gY, garblingObsA, garblingObsZ, garblingCoordM, garblingCoordNZ, garblingCoordW,
          Y', Z, M, N_Z, W_Y]
    have hq2 : Measurable (fun q : EuclideanSpace ℝ ιM × EuclideanSpace ℝ ιX × EuclideanSpace ℝ ιY ↦
        (q.1, q.2.2)) := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
    rw [Measure.map_map hq2 hfTrip, hcomp1,
      ← Measure.map_map EuclideanSpace.sumEquivProd.continuous.measurable
        (hgY_meas.comp hproj_Y_meas),
      ← Measure.map_map hgY_meas hproj_Y_meas, hproj_Y, hMA_Y.map_eq]
  have hQ_gauss :=
    garblingObsPair_isGaussian μ_M H_Z μ_X H_X G_X hGH_X μ_Y H_Y G_Y hGH_Y hS₀_psd
  refine ⟨(multivariateGaussian (garblingBaseMean (ιZ := ιZ) (ιA := ιX ⊕ ιY) μ_M)
      (garblingBaseCov S_M R_Z (Matrix.fromBlocks S_X 0 0 S_Y))).map
      fun ω ↦ (M ω, X' ω, Y' ω),
    (compatibleGaussianCouplings_mem_iff _ _ _).mpr
      ⟨(compatibleCouplings_mem_iff _ _ _).mpr ⟨hQ_MX, hQ_MY⟩, hQ_gauss⟩, ?_⟩
  have hci : M ⟂ᵢ[Z, hZ_meas;
      multivariateGaussian (garblingBaseMean (ιZ := ιZ) (ιA := ιX ⊕ ιY) μ_M)
        (garblingBaseCov S_M R_Z (Matrix.fromBlocks S_X 0 0 S_Y))]
      (fun ω ↦ (X' ω, Y' ω)) :=
    condIndepFun_of_indepFun_prod hM_meas hZ_meas hWXY_meas hind_W
      (measurable_garblingPairMap μ_X G_X μ_Y G_Y)
  have hdp := mutualInfoBase_le_of_condIndepFun one_lt_two
    hM_meas hZ_meas (hX'_meas.prodMk hY'_meas) hci
  have hMZ_map : (multivariateGaussian (garblingBaseMean (ιZ := ιZ) (ιA := ιX ⊕ ιY) μ_M)
      (garblingBaseCov S_M R_Z (Matrix.fromBlocks S_X 0 0 S_Y))).map (fun ω ↦ (M ω, Z ω)) =
      (multivariateGaussian (EuclideanSpace.sumEquivProd.symm (μ_M, (0 : EuclideanSpace ℝ ιZ)))
        (linearChannelJointCov S_M H_Z R_Z)).map EuclideanSpace.sumEquivProd := by
    have hMZ_symm_meas : Measurable (fun ω ↦ EuclideanSpace.sumEquivProd.symm
        (garblingCoordM (ιM := ιM) (ιZ := ιZ) (ιA := ιX ⊕ ιY) ω,
          garblingObsZ (ιA := ιX ⊕ ιY) μ_M 0 H_Z ω)) :=
      EuclideanSpace.sumEquivProd.symm.continuous.measurable.comp (hM_meas.prodMk hZ_meas)
    rw [← hMZ_W.map_eq, Measure.map_map EuclideanSpace.sumEquivProd.continuous.measurable
      hMZ_symm_meas]
    congr 1
  rw [mutualInfoBase_map_fst_snd_eq, ← hMZ_map, mutualInfoBase_map_fst_snd_eq]
  exact hdp

/-- **Simultaneous independent garbling from a common Gaussian experiment `Z`**:
given nondegenerate Gaussian target–source marginals `(μ_MX, S_MX)` and `(μ_MY, S_MY)` sharing
the target marginal `(μ_M, S_M)`, and a linear-Gaussian experiment `Z = H_Z (M - μ_M) + N_Z`
with `R_Z ≻ 0`, `Γ_Z ≤ Γ_X`, and `Γ_Z ≤ Γ_Y`, there exists a compatible jointly Gaussian coupling
`Q ∈ compatibleGaussianCouplings P_MX P_MY` obtained by garbling `Z` into independent copies
`X^\star` and `Y^\star` conditional on `Z`, satisfying `M - Z - (X^\star, Y^\star)` and hence
`I_2(M; X^\star, Y^\star) ≤ I_2(M; Z)`. -/
theorem exists_compatibleGaussianCoupling_of_common_experiment {ιM ιX ιY ιZ : Type*}
    [Fintype ιM] [Fintype ιX] [Fintype ιY] [Fintype ιZ]
    [DecidableEq ιM] [DecidableEq ιX] [DecidableEq ιY] [DecidableEq ιZ]
    (μ_MX : EuclideanSpace ℝ (ιM ⊕ ιX)) {S_MX : Matrix (ιM ⊕ ιX) (ιM ⊕ ιX) ℝ} (hS_MX : S_MX.PosDef)
    (μ_MY : EuclideanSpace ℝ (ιM ⊕ ιY)) {S_MY : Matrix (ιM ⊕ ιY) (ιM ⊕ ιY) ℝ} (hS_MY : S_MY.PosDef)
    (hμ_eq : (EuclideanSpace.sumEquivProd μ_MX).1 = (EuclideanSpace.sumEquivProd μ_MY).1)
    (hS_M_eq : S_MX.submatrix Sum.inl Sum.inl = S_MY.submatrix Sum.inl Sum.inl)
    (H_Z : Matrix ιZ ιM ℝ) {R_Z : Matrix ιZ ιZ ℝ} (hR_Z : R_Z.PosDef)
    (hΓ_X : (linearChannelJointCov (S_MX.submatrix Sum.inl Sum.inl) H_Z R_Z).gaussianCondCov ≤
      S_MX.gaussianCondCov)
    (hΓ_Y : (linearChannelJointCov (S_MX.submatrix Sum.inl Sum.inl) H_Z R_Z).gaussianCondCov ≤
      S_MY.gaussianCondCov) :
    ∃ Q ∈ compatibleGaussianCouplings
        ((multivariateGaussian μ_MX S_MX).map EuclideanSpace.sumEquivProd)
        ((multivariateGaussian μ_MY S_MY).map EuclideanSpace.sumEquivProd),
      mutualInfoBase 2 Prod.fst Prod.snd Q ≤
        mutualInfoBase 2 Prod.fst Prod.snd
          ((multivariateGaussian (EuclideanSpace.sumEquivProd.symm
              ((EuclideanSpace.sumEquivProd μ_MX).1, (0 : EuclideanSpace ℝ ιZ)))
            (linearChannelJointCov (S_MX.submatrix Sum.inl Sum.inl) H_Z R_Z)).map
            EuclideanSpace.sumEquivProd) := by
  have hS_M : (S_MX.submatrix Sum.inl Sum.inl).PosDef := hS_MX.submatrix Sum.inl_injective
  have hR_X : (channelNoiseCov S_MX).PosDef := posDef_channelNoiseCov hS_MX
  have hR_Y : (channelNoiseCov S_MY).PosDef := posDef_channelNoiseCov hS_MY
  have hS_MX_eq : linearChannelJointCov (S_MX.submatrix Sum.inl Sum.inl) (channelGain S_MX)
      (channelNoiseCov S_MX) = S_MX := channel_jointCovMatrix_eq hS_MX
  have hS_MY_eq : linearChannelJointCov (S_MX.submatrix Sum.inl Sum.inl) (channelGain S_MY)
      (channelNoiseCov S_MY) = S_MY := by
    rw [hS_M_eq]
    exact channel_jointCovMatrix_eq hS_MY
  obtain ⟨G_X, S_X, hS_X_psd, hGH_X, hcov_X⟩ :=
    exists_gaussianGarbling_matrices hS_M hR_X hR_Z (hS_MX_eq.symm ▸ hΓ_X)
  obtain ⟨G_Y, S_Y, hS_Y_psd, hGH_Y, hcov_Y⟩ :=
    exists_gaussianGarbling_matrices hS_M hR_Y hR_Z (hS_MY_eq.symm ▸ hΓ_Y)
  obtain ⟨Q, hQ_mem, hQ_mi⟩ :=
    simultaneousGarbling_of_matrices (EuclideanSpace.sumEquivProd μ_MX).1 hS_M.posSemidef
      H_Z hR_Z.posSemidef (EuclideanSpace.sumEquivProd μ_MX).2 (channelGain S_MX) G_X
      hS_X_psd hGH_X hcov_X (EuclideanSpace.sumEquivProd μ_MY).2 (channelGain S_MY) G_Y
      hS_Y_psd hGH_Y hcov_Y
  have hμ_MX : EuclideanSpace.sumEquivProd.symm
      ((EuclideanSpace.sumEquivProd μ_MX).1, (EuclideanSpace.sumEquivProd μ_MX).2) = μ_MX :=
    EuclideanSpace.sumEquivProd.symm_apply_apply μ_MX
  have hμ_MY : EuclideanSpace.sumEquivProd.symm
      ((EuclideanSpace.sumEquivProd μ_MX).1, (EuclideanSpace.sumEquivProd μ_MY).2) = μ_MY := by
    rw [hμ_eq]
    exact EuclideanSpace.sumEquivProd.symm_apply_apply μ_MY
  rw [hμ_MX, hμ_MY, hS_MX_eq, hS_MY_eq] at hQ_mem
  exact ⟨Q, hQ_mem, hQ_mi⟩

end LinearGaussianGarbling

end Papers.arxiv_2610_13464
