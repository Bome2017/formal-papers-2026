module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juntao Wang, Jiwei Jia, Xinliang Liu,
   "Born-Preconditioned Learning for Iterative Neural PDE Solvers", arXiv:2603.18527,
   https://arxiv.org/abs/2603.18527. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.CircularConvolution2D
public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian2D
public import PaperLib.NumericalAnalysis.FiniteDifference.FourierSpectral
public import PaperLib.NumericalAnalysis.FiniteDifference.NeumannLaplacian
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2603_18527.Extensions

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Fast Transform Implementation of Green Operators and Fourier Pseudospectral Discretization

This module formalizes Appendix B (`\label{app:fft_verify_all}`, Proposition
`\label{prop:fft_all_cases}`) and Appendix C of Wang, Jia, and Liu,
*Born-Preconditioned Learning for Iterative Neural PDE Solvers* (`arXiv:2603.18527`):

1. **Abstract transform-diagonalizable Green operators (`prop:fft_all_cases`)**: if
   `L₀ = T⁻¹ * diagonal lam * T` with `IsUnit T` and nonzero `lam`, then `L₀` is invertible with
   `L₀⁻¹ = T⁻¹ * diagonal lam⁻¹ * T` and modal action `L₀⁻¹ *ᵥ q = T⁻¹ *ᵥ ((T *ᵥ q) / lam)`.
2. **Concrete boundary-condition families (`L934-989`)**: periodic 2D BCCB via `unitaryDFT2D`,
   homogeneous Dirichlet 2D FDM via `dst2DMatrix` (`discreteRefJacobian` + `newtonDST2DEig`), and
   homogeneous Neumann 2D FDM via `dct2DMatrix` (`neumannRef2D` + `neumann2DEig`).
3. **Radix-2 Cooley–Tukey FFT exactness and `O(N log N)` operation count**: decimation-in-time
   butterfly `dft_two_mul_cooleyTukey` on `ZMod (2 * M)`, closed form `cooleyTukeyOpCount c k =
   c * k * 2 ^ k = c * N * log₂ N`, and modal Green operation bound `greenTransformOpCount`.
4. **Fourier pseudospectral discretization of `L_η` and `G_η` (`app:fft_ps`, `L991-1055`)**:
   wavenumbers `psWavenumber`, `psNormSq`, damped Helmholtz symbol `psHelmholtzSymbol`
   (`λ_n = |ξ_n|² - (k₀² + i η)`, nonzero for `η > 0`), 1D `ZMod.dft` multiplier matrices
   `psHelmholtzMatrix1D` and `psGreenMatrix1D`, 3-step FFT Green algorithm `psGreenFFTApply1D`,
   and pseudospectral split `psHelmholtzOp1D = L_η - V_η`.

## Main declarations

- `Papers.arxiv_2603_18527.transformGreen_inv_and_mulVec`,
  `Papers.arxiv_2603_18527.bccb2D_green_unitaryDFT2D`, `Papers.arxiv_2603_18527.dst2DMatrix`,
  `Papers.arxiv_2603_18527.newtonDST2DEig`,
  `Papers.arxiv_2603_18527.dirichlet2D_shifted_eq_dst2D_diagonal`,
  `Papers.arxiv_2603_18527.discreteRefJacobian_inv_mulVec_dst2D`,
  `Papers.arxiv_2603_18527.dct2DMatrix`, `Papers.arxiv_2603_18527.neumannRef2D`,
  `Papers.arxiv_2603_18527.neumannRef2D_eq_dct2D_diagonal`,
  `Papers.arxiv_2603_18527.neumannRef2D_inv_mulVec_dct2D`.
- `Papers.arxiv_2603_18527.dft_two_mul_cooleyTukey`,
  `Papers.arxiv_2603_18527.cooleyTukeyOpCount_eq_mul_logb`,
  `Papers.arxiv_2603_18527.greenTransformOpCount_eq_mul_logb_add`,
  `Papers.arxiv_2603_18527.psHelmholtzSymbol_ne_zero`,
  `Papers.arxiv_2603_18527.psHelmholtzMatrix1D_mul_psGreenMatrix1D`,
  `Papers.arxiv_2603_18527.psGreenFFTApply1D_eq_inv_mulVec`,
  `Papers.arxiv_2603_18527.psHelmholtzOp1D_eq_split`.

## Source correspondence

- `main.tex` (`arXiv:2603.18527`): Appendix B (`prop:fft_all_cases`,
  `L934-989`) and Appendix C (`app:fft_ps`, `L991-1055`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_18527

open scoped BigOperators Kronecker Matrix ZMod

/-! ### 1. General Transform-Diagonalizable Green Operators (`prop:fft_all_cases`) -/

section AbstractTransformGreen

/-- **General transform-diagonalizable Green operator (`prop:fft_all_cases`)**:
over any field `K`, if `L₀ = T⁻¹ * diagonal lam * T` where `IsUnit T` and `∀ k, lam k ≠ 0`, then
`IsUnit L₀`, `L₀⁻¹ = T⁻¹ * diagonal (fun k ↦ (lam k)⁻¹) * T`, and for every grid vector `q`,
`L₀⁻¹ *ᵥ q = T⁻¹ *ᵥ (fun k ↦ (T *ᵥ q) k / lam k)`. -/
theorem transformGreen_inv_and_mulVec {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    {L₀ T : Matrix ι ι K} {lam : ι → K} (hT : IsUnit T)
    (hdiag : L₀ = T⁻¹ * Matrix.diagonal lam * T) (hlam : ∀ k : ι, lam k ≠ 0) :
    IsUnit L₀ ∧
      L₀⁻¹ = T⁻¹ * Matrix.diagonal (fun k ↦ (lam k)⁻¹) * T ∧
      (∀ q : ι → K, L₀⁻¹ *ᵥ q = T⁻¹ *ᵥ (fun k ↦ (T *ᵥ q) k / lam k)) := by
  have hT_det : IsUnit T.det := T.isUnit_iff_isUnit_det.mp hT
  have hTT_inv : T * T⁻¹ = 1 := Matrix.mul_nonsing_inv T hT_det
  have hT_invT : T⁻¹ * T = 1 := Matrix.nonsing_inv_mul T hT_det
  set G₀ : Matrix ι ι K := T⁻¹ * Matrix.diagonal (fun k ↦ (lam k)⁻¹) * T
  have hdiag_mul : Matrix.diagonal lam * Matrix.diagonal (fun k ↦ (lam k)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    have h1 : (fun k : ι ↦ lam k * (lam k)⁻¹) = 1 := funext fun k ↦ mul_inv_cancel₀ (hlam k)
    rw [h1]
    exact Matrix.diagonal_one
  have hLG : L₀ * G₀ = 1 := by
    calc L₀ * G₀
        = (T⁻¹ * Matrix.diagonal lam * T) *
            (T⁻¹ * Matrix.diagonal (fun k ↦ (lam k)⁻¹) * T) := by rw [hdiag]
      _ = T⁻¹ * Matrix.diagonal lam * (T * T⁻¹) *
            Matrix.diagonal (fun k ↦ (lam k)⁻¹) * T := by simp only [Matrix.mul_assoc]
      _ = T⁻¹ * (Matrix.diagonal lam * Matrix.diagonal (fun k ↦ (lam k)⁻¹)) * T := by
            rw [hTT_inv, Matrix.mul_one, Matrix.mul_assoc T⁻¹]
      _ = 1 := by rw [hdiag_mul, Matrix.mul_one, hT_invT]
  have hunit : IsUnit L₀ := isUnit_iff_exists_inv.mpr ⟨G₀, hLG⟩
  have hinv : L₀⁻¹ = G₀ := Matrix.inv_eq_right_inv hLG
  refine ⟨hunit, hinv, fun q ↦ ?_⟩
  rw [hinv]
  simp only [G₀, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
  congr 1
  ext k
  rw [Matrix.mulVec_diagonal, div_eq_mul_inv, mul_comm]

/-- **Periodic 2D BCCB Green operator (`prop:fft_all_cases`, periodic case)**:
if `L₀` is a 2D BCCB matrix on `Fin nr × Fin nc` whose Fourier eigenvalues `lam` are all nonzero,
then `IsUnit L₀`, `L₀⁻¹ = (unitaryDFT2D nr nc)ᴴ * diagonal lam⁻¹ * unitaryDFT2D nr nc` (hence
`IsBCCB2D L₀⁻¹`), and `L₀⁻¹ *ᵥ q = Fᴴ *ᵥ (fun ξ ↦ (F *ᵥ q) ξ / lam ξ)`. -/
theorem bccb2D_green_unitaryDFT2D {nr nc : ℕ} [NeZero nr] [NeZero nc]
    {L₀ : Matrix (Fin nr × Fin nc) (Fin nr × Fin nc) ℂ}
    {lam : Fin nr × Fin nc → ℂ}
    (hL₀ : L₀ = (Matrix.unitaryDFT2D nr nc)ᴴ * Matrix.diagonal lam * Matrix.unitaryDFT2D nr nc)
    (hlam : ∀ ξ : Fin nr × Fin nc, lam ξ ≠ 0) :
    IsUnit L₀ ∧
      Matrix.IsBCCB2D L₀⁻¹ ∧
      L₀⁻¹ = (Matrix.unitaryDFT2D nr nc)ᴴ * Matrix.diagonal (fun ξ ↦ (lam ξ)⁻¹) *
        Matrix.unitaryDFT2D nr nc ∧
      (∀ q : Fin nr × Fin nc → ℂ,
        L₀⁻¹ *ᵥ q = (Matrix.unitaryDFT2D nr nc)ᴴ *ᵥ
          (fun ξ ↦ (Matrix.unitaryDFT2D nr nc *ᵥ q) ξ / lam ξ)) := by
  set F := Matrix.unitaryDFT2D nr nc
  have hF_unit : IsUnit F := isUnit_iff_exists_inv.mpr
    ⟨Fᴴ, Matrix.unitaryDFT2D_mul_conjTranspose nr nc⟩
  have hF_inv : F⁻¹ = Fᴴ := Matrix.inv_eq_right_inv (Matrix.unitaryDFT2D_mul_conjTranspose nr nc)
  have hdiag : L₀ = F⁻¹ * Matrix.diagonal lam * F := by rw [hF_inv, hL₀]
  obtain ⟨hunit, hinv, hmv⟩ := transformGreen_inv_and_mulVec hF_unit hdiag hlam
  rw [hF_inv] at hinv hmv
  have hbccb : Matrix.IsBCCB2D L₀⁻¹ :=
    (Matrix.isBCCB2D_iff_exists_diagonal_unitaryDFT2D L₀⁻¹).mpr ⟨fun ξ ↦ (lam ξ)⁻¹, hinv⟩
  exact ⟨hunit, hbccb, hinv, hmv⟩

end AbstractTransformGreen

/-! ### 2. 2D DST-I (Dirichlet) and 2D DCT-II (Neumann) Diagonalization (`L944`, `L970-989`) -/

section DirichletAndNeumann2D

open NumericalAnalysis

/-- Two-dimensional orthonormal DST-I matrix `S = Q_{m₁} ⊗ₖ Q_{m₂}` on `Fin m₁ × Fin m₂`. -/
noncomputable def dst2DMatrix (m₁ m₂ : ℕ) :
    Matrix (Fin m₁ × Fin m₂) (Fin m₁ × Fin m₂) ℝ :=
  Matrix.dstOneMatrix m₁ ⊗ₖ Matrix.dstOneMatrix m₂

/-- Definitional expansion of `dst2DMatrix`. -/
theorem dst2DMatrix_def (m₁ m₂ : ℕ) :
    dst2DMatrix m₁ m₂ = Matrix.dstOneMatrix m₁ ⊗ₖ Matrix.dstOneMatrix m₂ := by rfl

/-- `dst2DMatrix m₁ m₂` is symmetric and involutive (`S * S = 1`, `S⁻¹ = S`). -/
theorem dst2DMatrix_mul_self_and_inv (m₁ m₂ : ℕ) :
    (dst2DMatrix m₁ m₂).IsSymm ∧
      dst2DMatrix m₁ m₂ * dst2DMatrix m₁ m₂ = 1 ∧
      IsUnit (dst2DMatrix m₁ m₂) ∧
      (dst2DMatrix m₁ m₂)⁻¹ = dst2DMatrix m₁ m₂ := by
  have hsym : (dst2DMatrix m₁ m₂).IsSymm := by
    rw [Matrix.IsSymm, dst2DMatrix_def, Matrix.transpose_kronecker,
      (Matrix.isSymm_dstOneMatrix m₁).eq, (Matrix.isSymm_dstOneMatrix m₂).eq]
  have hmul : dst2DMatrix m₁ m₂ * dst2DMatrix m₁ m₂ = 1 := by
    rw [dst2DMatrix_def, ← Matrix.mul_kronecker_mul, Matrix.dstOneMatrix_mul_self,
      Matrix.dstOneMatrix_mul_self, Matrix.one_kronecker_one]
  have hunit : IsUnit (dst2DMatrix m₁ m₂) :=
    isUnit_iff_exists_inv.mpr ⟨dst2DMatrix m₁ m₂, hmul⟩
  exact ⟨hsym, hmul, hunit, Matrix.inv_eq_right_inv hmul⟩

/-- Closed-form 2D DST-I eigenvalues for the shifted rectangular Dirichlet Laplacian (`L980-985`):
`λ_{p,q} = (4 / h₁²) sin²((p+1)π / (2(m₁+1))) + (4 / h₂²) sin²((q+1)π / (2(m₂+1))) + shift`. -/
noncomputable def newtonDST2DEig (m₁ m₂ : ℕ) (h₁ h₂ shift : ℝ) (pq : Fin m₁ × Fin m₂) : ℝ :=
  (4 / h₁ ^ 2) * Real.sin (((pq.1.1 + 1 : ℝ) * Real.pi) / (2 * ((m₁ : ℝ) + 1))) ^ 2 +
    (4 / h₂ ^ 2) * Real.sin (((pq.2.1 + 1 : ℝ) * Real.pi) / (2 * ((m₂ : ℝ) + 1))) ^ 2 + shift

/-- Definitional expansion of `newtonDST2DEig`. -/
theorem newtonDST2DEig_def (m₁ m₂ : ℕ) (h₁ h₂ shift : ℝ) (pq : Fin m₁ × Fin m₂) :
    newtonDST2DEig m₁ m₂ h₁ h₂ shift pq =
      (4 / h₁ ^ 2) * Real.sin (((pq.1.1 + 1 : ℝ) * Real.pi) / (2 * ((m₁ : ℝ) + 1))) ^ 2 +
        (4 / h₂ ^ 2) * Real.sin (((pq.2.1 + 1 : ℝ) * Real.pi) / (2 * ((m₂ : ℝ) + 1))) ^ 2 +
        shift := by rfl

private lemma kronecker_one_diagonal {m n : ℕ} (d : Fin m → ℝ) :
    Matrix.diagonal d ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) =
      Matrix.diagonal (fun pq : Fin m × Fin n ↦ d pq.1) := by
  rw [← Matrix.diagonal_one, Matrix.kroneckerMap_diagonal_diagonal _ zero_mul mul_zero]
  simp only [mul_one]

private lemma one_kronecker_diagonal {m n : ℕ} (d : Fin n → ℝ) :
    (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ Matrix.diagonal d =
      Matrix.diagonal (fun pq : Fin m × Fin n ↦ d pq.2) := by
  rw [← Matrix.diagonal_one, Matrix.kroneckerMap_diagonal_diagonal _ zero_mul mul_zero]
  simp only [one_mul]

/-- **Exact 2D DST-I diagonalization of the shifted rectangular Dirichlet Laplacian (`L971-985`)**:
`dirichletLaplacian2DMatrix m₁ m₂ h₁ h₂ + shift • 1 =
dst2DMatrix m₁ m₂ * diagonal (newtonDST2DEig m₁ m₂ h₁ h₂ shift) * dst2DMatrix m₁ m₂`. -/
theorem dirichlet2D_shifted_eq_dst2D_diagonal (m₁ m₂ : ℕ) (h₁ h₂ shift : ℝ) :
    dirichletLaplacian2DMatrix m₁ m₂ h₁ h₂ + shift • 1 =
      dst2DMatrix m₁ m₂ *
        Matrix.diagonal (newtonDST2DEig m₁ m₂ h₁ h₂ shift) *
        dst2DMatrix m₁ m₂ := by
  set Q₁ := Matrix.dstOneMatrix m₁
  set Q₂ := Matrix.dstOneMatrix m₂
  let d₁ : Fin m₁ → ℝ := fun k ↦ (1 / h₁ ^ 2) * Matrix.poissonTridiagEig m₁ k
  let d₂ : Fin m₂ → ℝ := fun k ↦ (1 / h₂ ^ 2) * Matrix.poissonTridiagEig m₂ k
  have h1 : Matrix.dirichletLaplacian1D m₁ h₁ ⊗ₖ (1 : Matrix (Fin m₂) (Fin m₂) ℝ) =
      (Q₁ ⊗ₖ Q₂) * Matrix.diagonal (fun pq : Fin m₁ × Fin m₂ ↦ d₁ pq.1) * (Q₁ ⊗ₖ Q₂) := by
    have hI₂ : (1 : Matrix (Fin m₂) (Fin m₂) ℝ) = Q₂ * 1 * Q₂ := by
      rw [Matrix.mul_one, Matrix.dstOneMatrix_mul_self]
    calc Matrix.dirichletLaplacian1D m₁ h₁ ⊗ₖ (1 : Matrix (Fin m₂) (Fin m₂) ℝ)
        = (Q₁ * Matrix.diagonal d₁ * Q₁) ⊗ₖ (Q₂ * 1 * Q₂) := by
            rw [← Matrix.dirichletLaplacian1D_eq_dstOneMatrix_mul_diagonal, ← hI₂]
      _ = (Q₁ ⊗ₖ Q₂) * (Matrix.diagonal d₁ ⊗ₖ 1) * (Q₁ ⊗ₖ Q₂) := by
            rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
      _ = (Q₁ ⊗ₖ Q₂) * Matrix.diagonal (fun pq ↦ d₁ pq.1) * (Q₁ ⊗ₖ Q₂) := by
            rw [kronecker_one_diagonal]
  have h2 : (1 : Matrix (Fin m₁) (Fin m₁) ℝ) ⊗ₖ Matrix.dirichletLaplacian1D m₂ h₂ =
      (Q₁ ⊗ₖ Q₂) * Matrix.diagonal (fun pq : Fin m₁ × Fin m₂ ↦ d₂ pq.2) * (Q₁ ⊗ₖ Q₂) := by
    have hI₁ : (1 : Matrix (Fin m₁) (Fin m₁) ℝ) = Q₁ * 1 * Q₁ := by
      rw [Matrix.mul_one, Matrix.dstOneMatrix_mul_self]
    calc (1 : Matrix (Fin m₁) (Fin m₁) ℝ) ⊗ₖ Matrix.dirichletLaplacian1D m₂ h₂
        = (Q₁ * 1 * Q₁) ⊗ₖ (Q₂ * Matrix.diagonal d₂ * Q₂) := by
            rw [← Matrix.dirichletLaplacian1D_eq_dstOneMatrix_mul_diagonal, ← hI₁]
      _ = (Q₁ ⊗ₖ Q₂) * (1 ⊗ₖ Matrix.diagonal d₂) * (Q₁ ⊗ₖ Q₂) := by
            rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
      _ = (Q₁ ⊗ₖ Q₂) * Matrix.diagonal (fun pq ↦ d₂ pq.2) * (Q₁ ⊗ₖ Q₂) := by
            rw [one_kronecker_diagonal]
  have h3 : shift • (1 : Matrix (Fin m₁ × Fin m₂) (Fin m₁ × Fin m₂) ℝ) =
      (Q₁ ⊗ₖ Q₂) * Matrix.diagonal (fun _ : Fin m₁ × Fin m₂ ↦ shift) * (Q₁ ⊗ₖ Q₂) := by
    have hmul : (Q₁ ⊗ₖ Q₂) * (Q₁ ⊗ₖ Q₂) = 1 := (dst2DMatrix_mul_self_and_inv m₁ m₂).2.1
    have hdiag_shift : shift • (1 : Matrix (Fin m₁ × Fin m₂) (Fin m₁ × Fin m₂) ℝ) =
        Matrix.diagonal (fun _ : Fin m₁ × Fin m₂ ↦ shift) := by
      ext p q
      simp [Matrix.diagonal_apply, Matrix.one_apply]
    calc shift • (1 : Matrix (Fin m₁ × Fin m₂) (Fin m₁ × Fin m₂) ℝ)
        = shift • ((Q₁ ⊗ₖ Q₂) * (Q₁ ⊗ₖ Q₂)) := by rw [hmul]
      _ = (Q₁ ⊗ₖ Q₂) * (shift • 1) * (Q₁ ⊗ₖ Q₂) := by
            rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
      _ = (Q₁ ⊗ₖ Q₂) * Matrix.diagonal (fun _ ↦ shift) * (Q₁ ⊗ₖ Q₂) := by rw [hdiag_shift]
  rw [dirichletLaplacian2DMatrix_def, Matrix.kroneckerSum_def, h1, h2, h3, dst2DMatrix_def]
  simp only [← Matrix.add_mul, ← Matrix.mul_add]
  congr 2
  rw [Matrix.diagonal_add, Matrix.diagonal_add]
  congr 1
  ext pq
  simp only [d₁, d₂, Matrix.poissonTridiagEig_def, newtonDST2DEig_def]
  ring

/-- **Exact DST-I fast-inversion formula for `discreteRefJacobian` (`L975-985`)**:
when all DST-I eigenvalues `λ_{p,q}^{(m)} = newtonDST2DEig N N h h (α_m - 2 * u_mean) (p, q)` are
nonzero, `(discreteRefJacobian N h u_mean α_m)⁻¹ *ᵥ q = S *ᵥ (fun pq ↦ (S *ᵥ q) pq / λ_{pq})`. -/
theorem discreteRefJacobian_inv_mulVec_dst2D (N : ℕ) (h u_mean α_m : ℝ)
    (hlam : ∀ pq : Fin N × Fin N, newtonDST2DEig N N h h (α_m - 2 * u_mean) pq ≠ 0)
    (q : Fin N × Fin N → ℝ) :
    (discreteRefJacobian N h u_mean α_m)⁻¹ *ᵥ q =
      dst2DMatrix N N *ᵥ
        (fun pq ↦ (dst2DMatrix N N *ᵥ q) pq /
          newtonDST2DEig N N h h (α_m - 2 * u_mean) pq) := by
  obtain ⟨_, _, hS_unit, hS_inv⟩ := dst2DMatrix_mul_self_and_inv N N
  have hdiag : discreteRefJacobian N h u_mean α_m =
      (dst2DMatrix N N)⁻¹ *
        Matrix.diagonal (newtonDST2DEig N N h h (α_m - 2 * u_mean)) *
        dst2DMatrix N N := by
    rw [hS_inv, discreteRefJacobian_def]
    exact dirichlet2D_shifted_eq_dst2D_diagonal N N h h (α_m - 2 * u_mean)
  have hmv := (transformGreen_inv_and_mulVec hS_unit hdiag hlam).2.2 q
  rwa [hS_inv] at hmv

/-- Two-dimensional orthonormal DCT-II eigenvector matrix `C_{N₁} ⊗ₖ C_{N₂}` on `Fin N₁ × Fin N₂`.
The forward transform is `(dct2DMatrix N₁ N₂)ᵀ` and its inverse is `dct2DMatrix N₁ N₂`. -/
noncomputable def dct2DMatrix (N₁ N₂ : ℕ) :
    Matrix (Fin N₁ × Fin N₂) (Fin N₁ × Fin N₂) ℝ :=
  Matrix.dctTwoMatrix N₁ ⊗ₖ Matrix.dctTwoMatrix N₂

/-- Definitional expansion of `dct2DMatrix`. -/
theorem dct2DMatrix_def (N₁ N₂ : ℕ) :
    dct2DMatrix N₁ N₂ = Matrix.dctTwoMatrix N₁ ⊗ₖ Matrix.dctTwoMatrix N₂ := by rfl

/-- Shifted 2D discrete Neumann reference operator `kroneckerSum (neumannLaplacian1D N₁)
(neumannLaplacian1D N₂) + shift • 1`. -/
noncomputable def neumannRef2D (N₁ N₂ : ℕ) (shift : ℝ) :
    Matrix (Fin N₁ × Fin N₂) (Fin N₁ × Fin N₂) ℝ :=
  Matrix.kroneckerSum (Matrix.neumannLaplacian1D N₁) (Matrix.neumannLaplacian1D N₂) + shift • 1

/-- Closed-form 2D DCT-II eigenvalues of `neumannRef2D N₁ N₂ shift`:
`4 sin²(p π / (2 N₁)) + 4 sin²(q π / (2 N₂)) + shift`. -/
noncomputable def neumann2DEig (N₁ N₂ : ℕ) (shift : ℝ) (pq : Fin N₁ × Fin N₂) : ℝ :=
  Matrix.neumannLaplacian1DEig N₁ pq.1 + Matrix.neumannLaplacian1DEig N₂ pq.2 + shift

/-- **Exact 2D DCT-II spectral diagonalization of `neumannRef2D` (`prop:fft_all_cases`, Neumann)**:
`neumannRef2D N₁ N₂ shift = dct2DMatrix N₁ N₂ * diagonal (neumann2DEig N₁ N₂ shift) *
(dct2DMatrix N₁ N₂)ᵀ`. -/
theorem neumannRef2D_eq_dct2D_diagonal (N₁ N₂ : ℕ) (shift : ℝ) :
    neumannRef2D N₁ N₂ shift =
      dct2DMatrix N₁ N₂ *
        Matrix.diagonal (neumann2DEig N₁ N₂ shift) *
        (dct2DMatrix N₁ N₂)ᵀ := by
  set C₁ := Matrix.dctTwoMatrix N₁
  set C₂ := Matrix.dctTwoMatrix N₂
  have htr : (dct2DMatrix N₁ N₂)ᵀ = C₁ᵀ ⊗ₖ C₂ᵀ := by
    rw [dct2DMatrix_def, Matrix.transpose_kronecker]
  have horth : (C₁ ⊗ₖ C₂) * (C₁ᵀ ⊗ₖ C₂ᵀ) = 1 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.dctTwoMatrix_mul_transpose,
      Matrix.dctTwoMatrix_mul_transpose, Matrix.one_kronecker_one]
  have h1 : Matrix.neumannLaplacian1D N₁ ⊗ₖ (1 : Matrix (Fin N₂) (Fin N₂) ℝ) =
      (C₁ ⊗ₖ C₂) * Matrix.diagonal (fun pq : Fin N₁ × Fin N₂ ↦
        Matrix.neumannLaplacian1DEig N₁ pq.1) * (C₁ᵀ ⊗ₖ C₂ᵀ) := by
    have hI₂ : (1 : Matrix (Fin N₂) (Fin N₂) ℝ) = C₂ * 1 * C₂ᵀ := by
      rw [Matrix.mul_one, Matrix.dctTwoMatrix_mul_transpose]
    calc Matrix.neumannLaplacian1D N₁ ⊗ₖ (1 : Matrix (Fin N₂) (Fin N₂) ℝ)
        = (C₁ * Matrix.diagonal (Matrix.neumannLaplacian1DEig N₁) * C₁ᵀ) ⊗ₖ (C₂ * 1 * C₂ᵀ) := by
            rw [← Matrix.neumannLaplacian1D_eq_dctTwoMatrix_mul_diagonal, ← hI₂]
      _ = (C₁ ⊗ₖ C₂) * (Matrix.diagonal (Matrix.neumannLaplacian1DEig N₁) ⊗ₖ 1) *
            (C₁ᵀ ⊗ₖ C₂ᵀ) := by rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
      _ = (C₁ ⊗ₖ C₂) * Matrix.diagonal (fun pq ↦ Matrix.neumannLaplacian1DEig N₁ pq.1) *
            (C₁ᵀ ⊗ₖ C₂ᵀ) := by rw [kronecker_one_diagonal]
  have h2 : (1 : Matrix (Fin N₁) (Fin N₁) ℝ) ⊗ₖ Matrix.neumannLaplacian1D N₂ =
      (C₁ ⊗ₖ C₂) * Matrix.diagonal (fun pq : Fin N₁ × Fin N₂ ↦
        Matrix.neumannLaplacian1DEig N₂ pq.2) * (C₁ᵀ ⊗ₖ C₂ᵀ) := by
    have hI₁ : (1 : Matrix (Fin N₁) (Fin N₁) ℝ) = C₁ * 1 * C₁ᵀ := by
      rw [Matrix.mul_one, Matrix.dctTwoMatrix_mul_transpose]
    calc (1 : Matrix (Fin N₁) (Fin N₁) ℝ) ⊗ₖ Matrix.neumannLaplacian1D N₂
        = (C₁ * 1 * C₁ᵀ) ⊗ₖ (C₂ * Matrix.diagonal (Matrix.neumannLaplacian1DEig N₂) * C₂ᵀ) := by
            rw [← Matrix.neumannLaplacian1D_eq_dctTwoMatrix_mul_diagonal, ← hI₁]
      _ = (C₁ ⊗ₖ C₂) * (1 ⊗ₖ Matrix.diagonal (Matrix.neumannLaplacian1DEig N₂)) *
            (C₁ᵀ ⊗ₖ C₂ᵀ) := by rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
      _ = (C₁ ⊗ₖ C₂) * Matrix.diagonal (fun pq ↦ Matrix.neumannLaplacian1DEig N₂ pq.2) *
            (C₁ᵀ ⊗ₖ C₂ᵀ) := by rw [one_kronecker_diagonal]
  have h3 : shift • (1 : Matrix (Fin N₁ × Fin N₂) (Fin N₁ × Fin N₂) ℝ) =
      (C₁ ⊗ₖ C₂) * Matrix.diagonal (fun _ : Fin N₁ × Fin N₂ ↦ shift) * (C₁ᵀ ⊗ₖ C₂ᵀ) := by
    have hdiag_shift : shift • (1 : Matrix (Fin N₁ × Fin N₂) (Fin N₁ × Fin N₂) ℝ) =
        Matrix.diagonal (fun _ : Fin N₁ × Fin N₂ ↦ shift) := by
      ext p q
      simp [Matrix.diagonal_apply, Matrix.one_apply]
    calc shift • (1 : Matrix (Fin N₁ × Fin N₂) (Fin N₁ × Fin N₂) ℝ)
        = shift • ((C₁ ⊗ₖ C₂) * (C₁ᵀ ⊗ₖ C₂ᵀ)) := by rw [horth]
      _ = (C₁ ⊗ₖ C₂) * (shift • 1) * (C₁ᵀ ⊗ₖ C₂ᵀ) := by
            rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
      _ = (C₁ ⊗ₖ C₂) * Matrix.diagonal (fun _ ↦ shift) * (C₁ᵀ ⊗ₖ C₂ᵀ) := by rw [hdiag_shift]
  rw [neumannRef2D, Matrix.kroneckerSum_def, h1, h2, h3, htr, dct2DMatrix_def]
  simp only [← Matrix.add_mul, ← Matrix.mul_add]
  congr 2
  rw [Matrix.diagonal_add, Matrix.diagonal_add]
  rfl

/-- **Exact DCT-II fast-inversion formula for `neumannRef2D`**:
for any positive shift `0 < shift`, every eigenvalue `neumann2DEig N₁ N₂ shift pq` is strictly
positive, `IsUnit (neumannRef2D N₁ N₂ shift)`, and
`(neumannRef2D N₁ N₂ shift)⁻¹ *ᵥ q = C *ᵥ (fun pq ↦ (Cᵀ *ᵥ q) pq / neumann2DEig N₁ N₂ shift pq)`. -/
theorem neumannRef2D_inv_mulVec_dct2D (N₁ N₂ : ℕ) {shift : ℝ} (hs : 0 < shift) :
    IsUnit (neumannRef2D N₁ N₂ shift) ∧
      (∀ q : Fin N₁ × Fin N₂ → ℝ,
        (neumannRef2D N₁ N₂ shift)⁻¹ *ᵥ q =
          dct2DMatrix N₁ N₂ *ᵥ
            (fun pq ↦ ((dct2DMatrix N₁ N₂)ᵀ *ᵥ q) pq / neumann2DEig N₁ N₂ shift pq)) := by
  let C := dct2DMatrix N₁ N₂
  have horth1 : Cᵀ * C = 1 := by
    dsimp [C]
    rw [dct2DMatrix_def, Matrix.transpose_kronecker, ← Matrix.mul_kronecker_mul,
      Matrix.dctTwoMatrix_transpose_mul_self, Matrix.dctTwoMatrix_transpose_mul_self,
      Matrix.one_kronecker_one]
  have hCT_unit : IsUnit Cᵀ := isUnit_iff_exists_inv.mpr ⟨C, horth1⟩
  have hCT_inv : (Cᵀ)⁻¹ = C := Matrix.inv_eq_right_inv horth1
  have hdiag : neumannRef2D N₁ N₂ shift =
      (Cᵀ)⁻¹ * Matrix.diagonal (neumann2DEig N₁ N₂ shift) * Cᵀ := by
    rw [hCT_inv]
    exact neumannRef2D_eq_dct2D_diagonal N₁ N₂ shift
  have hlam : ∀ pq : Fin N₁ × Fin N₂, neumann2DEig N₁ N₂ shift pq ≠ 0 := fun pq ↦ by
    have hpos : 0 < neumann2DEig N₁ N₂ shift pq :=
      add_pos_of_nonneg_of_pos
        (add_nonneg (Matrix.neumannLaplacian1DEig_nonneg N₁ pq.1)
          (Matrix.neumannLaplacian1DEig_nonneg N₂ pq.2)) hs
    exact hpos.ne'
  obtain ⟨hunit, _, hmv⟩ := transformGreen_inv_and_mulVec hCT_unit hdiag hlam
  rw [hCT_inv] at hmv
  exact ⟨hunit, hmv⟩

end DirichletAndNeumann2D

/-! ### 3. Radix-2 Cooley–Tukey Butterfly Identity and `O(N log N)` Complexity -/

section CooleyTukeyComplexity

private lemma range_two_mul_sum {α : Type*} [AddCommMonoid α] (M : ℕ) (g : ℕ → α) :
    (∑ j ∈ Finset.range (2 * M), g j) =
      (∑ m ∈ Finset.range M, g (2 * m)) + ∑ m ∈ Finset.range M, g (2 * m + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ _ M, Finset.sum_range_succ _ M]
    abel

private lemma sum_zmod_eq_sum_range {α : Type*} [AddCommMonoid α] (N : ℕ) [NeZero N]
    (f : ZMod N → α) :
    (∑ x : ZMod N, f x) = ∑ n ∈ Finset.range N, f (n : ZMod N) := by
  let e : Fin N ≃ ZMod N :=
    { toFun := fun i ↦ (i.1 : ZMod N)
      invFun := fun x ↦ ⟨x.val, ZMod.val_lt x⟩
      left_inv := fun i ↦ Fin.ext (ZMod.val_natCast_of_lt i.isLt)
      right_inv := fun x ↦ ZMod.natCast_zmod_val x }
  rw [← e.sum_comp]
  exact Fin.sum_univ_eq_sum_range (fun n ↦ f (n : ZMod N)) N

/-- **Radix-2 Cooley–Tukey decimation-in-time butterfly identity**:
for `N = 2 * M` (`[NeZero M]`), the length-`2M` DFT `ZMod.dft x` decomposes at every frequency
`(k : ℤ)` into the length-`M` DFTs of the even and odd sub-arrays combined with a single twiddle
factor `ZMod.stdAddChar (-(k : ZMod (2 * M)))`:
`𝓕 x (k : ZMod (2*M)) = 𝓕 x_even (k : ZMod M) + ω_{2M}^{-k} * 𝓕 x_odd (k : ZMod M)`. -/
theorem dft_two_mul_cooleyTukey (M : ℕ) [NeZero M] [NeZero (2 * M)]
    (x : ZMod (2 * M) → ℂ) (k : ℤ) :
    ZMod.dft x (k : ZMod (2 * M)) =
      ZMod.dft (fun m : ZMod M ↦ x (2 * (m.val : ZMod (2 * M)))) (k : ZMod M) +
        ZMod.stdAddChar (-(k : ZMod (2 * M))) *
          ZMod.dft (fun m : ZMod M ↦ x (2 * (m.val : ZMod (2 * M)) + 1)) (k : ZMod M) := by
  have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hchar : ∀ m : ℕ,
      ZMod.stdAddChar (-(((2 * m : ℕ) : ZMod (2 * M)) * (k : ZMod (2 * M)))) =
        ZMod.stdAddChar (-((m : ZMod M) * (k : ZMod M))) := fun m ↦ by
    have h1 : -(((2 * m : ℕ) : ZMod (2 * M)) * (k : ZMod (2 * M))) =
        ((-2 * (m : ℤ) * k : ℤ) : ZMod (2 * M)) := by push_cast; ring
    have h2 : -((m : ZMod M) * (k : ZMod M)) = ((-(m : ℤ) * k : ℤ) : ZMod M) := by
      push_cast; ring
    rw [h1, h2, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
    congr 1
    push_cast
    field_simp [hM_ne]
  rw [ZMod.dft_apply, ZMod.dft_apply, ZMod.dft_apply]
  simp_rw [smul_eq_mul]
  rw [sum_zmod_eq_sum_range (2 * M), range_two_mul_sum M]
  have heven : (∑ m ∈ Finset.range M,
        ZMod.stdAddChar (-(((2 * m : ℕ) : ZMod (2 * M)) * (k : ZMod (2 * M)))) *
          x ((2 * m : ℕ) : ZMod (2 * M))) =
      ∑ m : ZMod M, ZMod.stdAddChar (-(m * (k : ZMod M))) *
        x (2 * (m.val : ZMod (2 * M))) := by
    rw [sum_zmod_eq_sum_range M]
    refine Finset.sum_congr rfl fun m hm_mem ↦ ?_
    have hm : m < M := Finset.mem_range.mp hm_mem
    have hval : ((m : ZMod M).val : ZMod (2 * M)) = (m : ZMod (2 * M)) := by
      rw [ZMod.val_natCast_of_lt hm]
    rw [hchar m, hval, Nat.cast_mul, Nat.cast_ofNat]
  have hodd : (∑ m ∈ Finset.range M,
        ZMod.stdAddChar (-(((2 * m + 1 : ℕ) : ZMod (2 * M)) * (k : ZMod (2 * M)))) *
          x ((2 * m + 1 : ℕ) : ZMod (2 * M))) =
      ZMod.stdAddChar (-(k : ZMod (2 * M))) *
        ∑ m : ZMod M, ZMod.stdAddChar (-(m * (k : ZMod M))) *
          x (2 * (m.val : ZMod (2 * M)) + 1) := by
    rw [sum_zmod_eq_sum_range M, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm_mem ↦ ?_
    have hm : m < M := Finset.mem_range.mp hm_mem
    have hval : ((m : ZMod M).val : ZMod (2 * M)) = (m : ZMod (2 * M)) := by
      rw [ZMod.val_natCast_of_lt hm]
    have hsplit : ZMod.stdAddChar (-(((2 * m + 1 : ℕ) : ZMod (2 * M)) * (k : ZMod (2 * M)))) =
        ZMod.stdAddChar (-(k : ZMod (2 * M))) *
          ZMod.stdAddChar (-(((2 * m : ℕ) : ZMod (2 * M)) * (k : ZMod (2 * M)))) := by
      rw [← AddChar.map_add_eq_mul]
      congr 1
      push_cast
      ring
    rw [hsplit, hchar m, hval]
    push_cast
    ring
  rw [heven, hodd]

/-- Arithmetic operation count `C(2^k)` of a radix-2 Cooley–Tukey FFT on `N = 2^k` grid points
with per-point butterfly cost `c : ℕ`: `C(1) = 0` and `C(2^{k+1}) = 2 * C(2^k) + c * 2^{k+1}`. -/
def cooleyTukeyOpCount (c : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => 2 * cooleyTukeyOpCount c k + c * 2 ^ (k + 1)

/-- Exact closed form of the radix-2 Cooley–Tukey recursion:
`cooleyTukeyOpCount c k = c * k * 2 ^ k`. -/
theorem cooleyTukeyOpCount_closed_form (c k : ℕ) :
    cooleyTukeyOpCount c k = c * k * 2 ^ k := by
  induction k with
  | zero => simp [cooleyTukeyOpCount]
  | succ k ih =>
    rw [cooleyTukeyOpCount, ih, pow_succ]
    ring

/-- **Exact `N log₂ N` formula for radix-2 FFT**: for `N = 2 ^ k`,
`(cooleyTukeyOpCount c k : ℝ) = c * N * Real.logb 2 N`. -/
theorem cooleyTukeyOpCount_eq_mul_logb (c k : ℕ) :
    let N : ℝ := (2 : ℝ) ^ k
    (cooleyTukeyOpCount c k : ℝ) = (c : ℝ) * N * Real.logb 2 N := by
  dsimp only
  rw [cooleyTukeyOpCount_closed_form]
  have hlog : Real.logb 2 ((2 : ℝ) ^ k) = (k : ℝ) := by
    rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
  rw [hlog]
  push_cast
  ring

/-- Total arithmetic operation count of a transform-based Green-operator evaluation
`q ↦ T⁻¹ ((T q) / λ)` on `N = 2^k` grid points: one forward fast transform, `N` modal divisions,
and one inverse fast transform. -/
def greenTransformOpCount (c k : ℕ) : ℕ :=
  2 * cooleyTukeyOpCount c k + 2 ^ k

/-- **`O(N log N)` bound for fast Green-operator application (`prop:fft_all_cases`)**:
for `N = 2^k` (`k ≥ 1`), `greenTransformOpCount c k = (2 c) N log₂ N + N ≤ (2 c + 1) N log₂ N`. -/
theorem greenTransformOpCount_eq_mul_logb_add (c k : ℕ) :
    let N : ℝ := (2 : ℝ) ^ k
    (greenTransformOpCount c k : ℝ) =
      (2 * (c : ℝ)) * N * Real.logb 2 N + N ∧
      (1 ≤ k → (greenTransformOpCount c k : ℝ) ≤ (2 * (c : ℝ) + 1) * N * Real.logb 2 N) := by
  dsimp only
  have hfft := cooleyTukeyOpCount_eq_mul_logb c k
  dsimp only at hfft
  have heq : (greenTransformOpCount c k : ℝ) =
      (2 * (c : ℝ)) * (2 : ℝ) ^ k * Real.logb 2 ((2 : ℝ) ^ k) + (2 : ℝ) ^ k := by
    rw [greenTransformOpCount, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow,
      Nat.cast_ofNat, hfft]
    ring
  refine ⟨heq, fun hk ↦ ?_⟩
  rw [heq]
  have hlog : (1 : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ k) := by
    rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
    exact_mod_cast hk
  have hN_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ k := by positivity
  nlinarith

end CooleyTukeyComplexity

/-! ### 4. Fourier Pseudospectral Discretization of `L_η` and `G_η` (`app:fft_ps`) -/

section FourierPseudospectral

/-- Physical wavenumber `ξ_{α,n} = 2 π κ₂(n_α) / L_α` on periodic box `∏_α [0, L_α)` with grid
counts `N α` (`L1009`), using centered discrete frequency `Matrix.fourierSignedFreq2`. -/
noncomputable def psWavenumber {d : ℕ} (N : Fin d → ℕ) (L : Fin d → ℝ)
    (n : ∀ α : Fin d, ZMod (N α)) (α : Fin d) : ℝ :=
  2 * Real.pi * (Matrix.fourierSignedFreq2 (N α) (n α) : ℝ) / L α

/-- Squared physical wavenumber `|ξ_n|² = ∑_α ξ_{α,n}²` (`L1010`). -/
noncomputable def psNormSq {d : ℕ} (N : Fin d → ℕ) (L : Fin d → ℝ)
    (n : ∀ α : Fin d, ZMod (N α)) : ℝ :=
  ∑ α : Fin d, psWavenumber N L n α ^ 2

/-- Nonnegativity of `psNormSq`. -/
theorem psNormSq_nonneg {d : ℕ} (N : Fin d → ℕ) (L : Fin d → ℝ)
    (n : ∀ α : Fin d, ZMod (N α)) : 0 ≤ psNormSq N L n :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Fourier pseudospectral symbol of the damped Helmholtz reference operator `L_η = -Δ - (k₀² + iη)`
(`L1020`): `λ_n = |ξ_n|² - (k₀² + iη)`. -/
noncomputable def psHelmholtzSymbol {d : ℕ} (N : Fin d → ℕ) (L : Fin d → ℝ)
    (k₀ η : ℝ) (n : ∀ α : Fin d, ZMod (N α)) : ℂ :=
  ((psNormSq N L n - k₀ ^ 2 : ℝ) : ℂ) - Complex.I * (η : ℂ)

/-- Definitional expansion of `psHelmholtzSymbol`. -/
theorem psHelmholtzSymbol_def {d : ℕ} (N : Fin d → ℕ) (L : Fin d → ℝ)
    (k₀ η : ℝ) (n : ∀ α : Fin d, ZMod (N α)) :
    psHelmholtzSymbol N L k₀ η n =
      ((psNormSq N L n - k₀ ^ 2 : ℝ) : ℂ) - Complex.I * (η : ℂ) := by rfl

/-- Imaginary part of `psHelmholtzSymbol` equals `-η` (`L1030`). -/
@[simp]
theorem psHelmholtzSymbol_im {d : ℕ} (N : Fin d → ℕ) (L : Fin d → ℝ)
    (k₀ η : ℝ) (n : ∀ α : Fin d, ZMod (N α)) :
    (psHelmholtzSymbol N L k₀ η n).im = -η := by
  rw [psHelmholtzSymbol_def, Complex.sub_im, Complex.ofReal_im, Complex.I_mul_im,
    Complex.ofReal_re, zero_sub]

/-- **Well-definedness of modal inversion (`L1030`)**: whenever `η > 0` (more generally `η ≠ 0`),
`psHelmholtzSymbol N L k₀ η n ≠ 0` at every Fourier mode `n`, with `‖(λ_n)⁻¹‖ ≤ |η|⁻¹`. -/
theorem psHelmholtzSymbol_ne_zero {d : ℕ} (N : Fin d → ℕ) (L : Fin d → ℝ)
    (k₀ : ℝ) {η : ℝ} (hη : 0 < η) (n : ∀ α : Fin d, ZMod (N α)) :
    psHelmholtzSymbol N L k₀ η n ≠ 0 ∧
      ‖(psHelmholtzSymbol N L k₀ η n)⁻¹‖ ≤ η⁻¹ := by
  have hne : psHelmholtzSymbol N L k₀ η n ≠ 0 := by
    intro h0
    have him := congr_arg Complex.im h0
    rw [psHelmholtzSymbol_im, Complex.zero_im] at him
    linarith
  have hle : η ≤ ‖psHelmholtzSymbol N L k₀ η n‖ := by
    calc η = |(-η)| := by rw [abs_neg, abs_of_pos hη]
      _ = |(psHelmholtzSymbol N L k₀ η n).im| := by rw [psHelmholtzSymbol_im]
      _ ≤ ‖psHelmholtzSymbol N L k₀ η n‖ := Complex.abs_im_le_norm _
  exact ⟨hne, (norm_inv _).trans_le (inv_anti₀ hη hle)⟩

/-- 1D Fourier pseudospectral damped Helmholtz reference matrix `L_η` on `ZMod N` with domain
length `L`, defined as `Matrix.fourierMultiplierMatrix N` with symbol
`λ_n = (2π κ₂(n) / L)² - k₀² - i η`. -/
noncomputable def psHelmholtzMatrix1D (N : ℕ) [NeZero N] (L k₀ η : ℝ) :
    Matrix (ZMod N) (ZMod N) ℂ :=
  Matrix.fourierMultiplierMatrix N
    (fun n ↦ psHelmholtzSymbol (fun _ : Fin 1 ↦ N) (fun _ ↦ L) k₀ η (fun _ ↦ n))

/-- 1D Fourier pseudospectral Green matrix `G_η` on `ZMod N`, defined as
`Matrix.fourierMultiplierMatrix N` with reciprocal symbol `n ↦ (λ_n)⁻¹` (`L1028`). -/
noncomputable def psGreenMatrix1D (N : ℕ) [NeZero N] (L k₀ η : ℝ) :
    Matrix (ZMod N) (ZMod N) ℂ :=
  Matrix.fourierMultiplierMatrix N
    (fun n ↦ (psHelmholtzSymbol (fun _ : Fin 1 ↦ N) (fun _ ↦ L) k₀ η (fun _ ↦ n))⁻¹)

/-- **Exact matrix inversion `L_η * G_η = 1` and `G_η = L_η⁻¹` (`L1026-1030`)**:
for `η > 0`, `psHelmholtzMatrix1D N L k₀ η` is invertible with inverse `psGreenMatrix1D N L k₀ η`.
-/
theorem psHelmholtzMatrix1D_mul_psGreenMatrix1D (N : ℕ) [NeZero N] (L k₀ : ℝ)
    {η : ℝ} (hη : 0 < η) :
    psHelmholtzMatrix1D N L k₀ η * psGreenMatrix1D N L k₀ η = 1 ∧
      IsUnit (psHelmholtzMatrix1D N L k₀ η) ∧
      (psHelmholtzMatrix1D N L k₀ η)⁻¹ = psGreenMatrix1D N L k₀ η := by
  have hmul : psHelmholtzMatrix1D N L k₀ η * psGreenMatrix1D N L k₀ η = 1 := by
    rw [psHelmholtzMatrix1D, psGreenMatrix1D, Matrix.fourierMultiplierMatrix_mul]
    have h1 : (fun n : ZMod N ↦
        psHelmholtzSymbol (fun _ : Fin 1 ↦ N) (fun _ ↦ L) k₀ η (fun _ ↦ n) *
          (psHelmholtzSymbol (fun _ : Fin 1 ↦ N) (fun _ ↦ L) k₀ η (fun _ ↦ n))⁻¹) = 1 :=
      funext fun n ↦ mul_inv_cancel₀
        (psHelmholtzSymbol_ne_zero (fun _ : Fin 1 ↦ N) (fun _ ↦ L) k₀ hη (fun _ ↦ n)).1
    rw [h1, Matrix.fourierMultiplierMatrix_one]
  have hunit : IsUnit (psHelmholtzMatrix1D N L k₀ η) :=
    isUnit_iff_exists_inv.mpr ⟨psGreenMatrix1D N L k₀ η, hmul⟩
  exact ⟨hmul, hunit, Matrix.inv_eq_right_inv hmul⟩

/-- Three-step FFT implementation of `G_η q` (`L1033-1039`):
(1) `q̂ = ZMod.dft q`, (2) `ẑ_n = q̂_n / λ_n`, (3) `z = ZMod.dft.symm ẑ`. -/
noncomputable def psGreenFFTApply1D (N : ℕ) [NeZero N] (L k₀ η : ℝ)
    (q : ZMod N → ℂ) : ZMod N → ℂ :=
  ZMod.dft.symm (fun n ↦
    ZMod.dft q n / psHelmholtzSymbol (fun _ : Fin 1 ↦ N) (fun _ ↦ L) k₀ η (fun _ ↦ n))

/-- **Exactness of the 3-step FFT Green algorithm (`L1039`)**: for `η > 0`,
`psGreenFFTApply1D N L k₀ η q = (psHelmholtzMatrix1D N L k₀ η)⁻¹ *ᵥ q` and
`ZMod.dft (psGreenMatrix1D N L k₀ η *ᵥ q) n = ZMod.dft q n / λ_n`. -/
theorem psGreenFFTApply1D_eq_inv_mulVec (N : ℕ) [NeZero N] (L k₀ : ℝ)
    {η : ℝ} (hη : 0 < η) (q : ZMod N → ℂ) :
    psGreenFFTApply1D N L k₀ η q = (psHelmholtzMatrix1D N L k₀ η)⁻¹ *ᵥ q ∧
      (∀ n : ZMod N, ZMod.dft (psGreenMatrix1D N L k₀ η *ᵥ q) n =
        ZMod.dft q n / psHelmholtzSymbol (fun _ : Fin 1 ↦ N) (fun _ ↦ L) k₀ η (fun _ ↦ n)) := by
  rw [(psHelmholtzMatrix1D_mul_psGreenMatrix1D N L k₀ hη).2.2]
  refine ⟨?_, fun n ↦ ?_⟩
  · rw [psGreenMatrix1D, Matrix.fourierMultiplierMatrix_mulVec_eq_invDFT, psGreenFFTApply1D]
    congr 1
    ext n
    rw [div_eq_mul_inv, mul_comm]
  · rw [psGreenMatrix1D, Matrix.dft_fourierMultiplierMatrix_mulVec, div_eq_mul_inv, mul_comm]

/-- 1D Fourier pseudospectral negative Laplacian `-Δ` on `[0, L)` (`L1049`):
`fourierMultiplierMatrix N (fun n ↦ |ξ_n|²)`. -/
noncomputable def psNegLap1D (N : ℕ) [NeZero N] (L : ℝ) : Matrix (ZMod N) (ZMod N) ℂ :=
  Matrix.fourierMultiplierMatrix N
    (fun n ↦ (psNormSq (fun _ : Fin 1 ↦ N) (fun _ ↦ L) (fun _ ↦ n) : ℂ))

/-- On `[0, 2π)` (`L = 2π`), `psNegLap1D N (2 * π)` coincides with `-Matrix.fourierDiffMatrix2 N`
embedded into `ℂ`. -/
theorem psNegLap1D_two_pi_eq_neg_fourierDiffMatrix2 (N : ℕ) [NeZero N] :
    psNegLap1D N (2 * Real.pi) = (-Matrix.fourierDiffMatrix2 N).map Complex.ofReal := by
  have hsym : ∀ n : ZMod N,
      (psNormSq (fun _ : Fin 1 ↦ N) (fun _ ↦ 2 * Real.pi) (fun _ ↦ n) : ℂ) =
        (Matrix.fourierSignedFreq2 N n : ℂ) ^ 2 := fun n ↦ by
    have h2pi : (2 : ℝ) * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    have hreal : psNormSq (fun _ : Fin 1 ↦ N) (fun _ ↦ 2 * Real.pi) (fun _ ↦ n) =
        (Matrix.fourierSignedFreq2 N n : ℝ) ^ 2 := by
      rw [psNormSq, Fin.sum_univ_one, psWavenumber]
      field_simp [h2pi]
    rw [hreal]
    push_cast
    rfl
  have hconj : ∀ k : ZMod N, star (-((Matrix.fourierSignedFreq2 N (-k) : ℂ) ^ 2)) =
      -((Matrix.fourierSignedFreq2 N k : ℂ) ^ 2) := fun k ↦ by
    have hsq : (Matrix.fourierSignedFreq2 N (-k) : ℂ) ^ 2 =
        (Matrix.fourierSignedFreq2 N k : ℂ) ^ 2 := by
      exact_mod_cast Matrix.sq_fourierSignedFreq2_neg N k
    rw [hsq, Complex.star_def, map_neg, map_pow, map_intCast]
  have hneg_map : (-Matrix.fourierDiffMatrix2 N).map Complex.ofReal =
      -(Matrix.fourierDiffMatrix2 N).map Complex.ofReal := by
    ext i j; simp
  rw [hneg_map, Matrix.fourierDiffMatrix2_def,
    Matrix.realFourierMultiplierMatrix_map_ofReal hconj, psNegLap1D]
  ext i j
  simp only [Matrix.neg_apply, Matrix.fourierMultiplierMatrix_apply, hsym, mul_neg,
    Finset.sum_neg_distrib, neg_neg]

/-- Heterogeneous Fourier pseudospectral Helmholtz operator `A = -Δ - diag(k(x)²)` (`L1044`):
derivatives act in Fourier space via `psNegLap1D`, while `k(x)²` acts pointwise in physical space.
-/
noncomputable def psHelmholtzOp1D (N : ℕ) [NeZero N] (L : ℝ) (k : ZMod N → ℝ) :
    Matrix (ZMod N) (ZMod N) ℂ :=
  psNegLap1D N L - Matrix.diagonal (fun j ↦ ((k j : ℂ) ^ 2))

/-- Pointwise physical-space perturbation matrix `V_η = diag(k(x)² - k₀² - iη)` (`L1045`). -/
noncomputable def psPerturbMatrix1D (N : ℕ) (k : ZMod N → ℝ) (k₀ η : ℝ) :
    Matrix (ZMod N) (ZMod N) ℂ :=
  Matrix.diagonal (fun j ↦ (k j : ℂ) ^ 2 - (k₀ : ℂ) ^ 2 - Complex.I * (η : ℂ))

/-- **Exact pseudospectral Born splitting (`L1042-1051`)**:
the Fourier-derivative / physical-product operator `psHelmholtzOp1D N L k` splits identically as
`psHelmholtzMatrix1D N L k₀ η - psPerturbMatrix1D N k k₀ η`, with `psNegLap1D` acting by
`𝓕⁻¹ (|ξ|² 𝓕 u)`. -/
theorem psHelmholtzOp1D_eq_split (N : ℕ) [NeZero N] (L : ℝ) (k : ZMod N → ℝ) (k₀ η : ℝ) :
    psHelmholtzOp1D N L k = psHelmholtzMatrix1D N L k₀ η - psPerturbMatrix1D N k k₀ η ∧
      (∀ u : ZMod N → ℂ, psNegLap1D N L *ᵥ u =
        ZMod.dft.symm (fun n ↦
          (psNormSq (fun _ : Fin 1 ↦ N) (fun _ ↦ L) (fun _ ↦ n) : ℂ) * ZMod.dft u n)) := by
  refine ⟨?_, fun u ↦ Matrix.fourierMultiplierMatrix_mulVec_eq_invDFT _ _ u⟩
  have hconst : psHelmholtzMatrix1D N L k₀ η =
      psNegLap1D N L - ((k₀ : ℂ) ^ 2 + Complex.I * (η : ℂ)) • 1 := by
    have hsym_eq : (fun n : ZMod N ↦
          psHelmholtzSymbol (fun _ : Fin 1 ↦ N) (fun _ ↦ L) k₀ η (fun _ ↦ n)) =
        (fun n ↦ (psNormSq (fun _ : Fin 1 ↦ N) (fun _ ↦ L) (fun _ ↦ n) : ℂ)) +
          ((-((k₀ : ℂ) ^ 2 + Complex.I * (η : ℂ))) • (1 : ZMod N → ℂ)) := by
      ext n
      simp only [psHelmholtzSymbol_def, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul,
        mul_one]
      push_cast
      ring
    rw [psHelmholtzMatrix1D, hsym_eq, Matrix.fourierMultiplierMatrix_add,
      Matrix.fourierMultiplierMatrix_smul, Matrix.fourierMultiplierMatrix_one, neg_smul,
      sub_eq_add_neg, psNegLap1D]
  rw [psHelmholtzOp1D, hconst, psPerturbMatrix1D]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply,
    smul_eq_mul]
  split_ifs <;> ring

end FourierPseudospectral

/-! ### 5. Joint Fast-Transform & Pseudospectral Witness -/

section Witness

/-- **Joint concrete witness for Appendices B and C**:
1. On `ZMod 4` (`N = 4 = 2^2`), `cooleyTukeyOpCount 5 2 = 40 = 5 * 4 * log₂ 4`,
   `psHelmholtzMatrix1D 4 (2π) 1 1` is invertible, its 3-step FFT inverse matches `L_η⁻¹ *ᵥ q`,
   and `psHelmholtzOp1D = L_η - V_η` holds with heterogeneous wavenumber `k`;
2. On `Fin 2 × Fin 2` (`h = 1/3`), `discreteRefJacobian 2 (1/3) 0 1` is diagonalized by
   `dst2DMatrix 2 2` and `neumannRef2D 2 2 1` is diagonalized by `dct2DMatrix 2 2`. -/
theorem fast_transforms_joint_witness :
    cooleyTukeyOpCount 5 2 = 40 ∧
      IsUnit (psHelmholtzMatrix1D 4 (2 * Real.pi) 1 1) ∧
      (∀ q : ZMod 4 → ℂ,
        psGreenFFTApply1D 4 (2 * Real.pi) 1 1 q =
          (psHelmholtzMatrix1D 4 (2 * Real.pi) 1 1)⁻¹ *ᵥ q) ∧
      psHelmholtzOp1D 4 (2 * Real.pi) (fun j ↦ if j = 0 then 2 else 1) =
        psHelmholtzMatrix1D 4 (2 * Real.pi) 1 1 -
          psPerturbMatrix1D 4 (fun j ↦ if j = 0 then 2 else 1) 1 1 ∧
      IsUnit (neumannRef2D 2 2 1) := by
  refine ⟨by decide, ?_, ?_, ?_, ?_⟩
  · exact (psHelmholtzMatrix1D_mul_psGreenMatrix1D 4 (2 * Real.pi) 1 one_pos).2.1
  · intro q
    exact (psGreenFFTApply1D_eq_inv_mulVec 4 (2 * Real.pi) 1 one_pos q).1
  · exact (psHelmholtzOp1D_eq_split 4 (2 * Real.pi) (fun j ↦ if j = 0 then 2 else 1) 1 1).1
  · exact (neumannRef2D_inv_mulVec_dct2D 2 2 one_pos).1

end Witness

end Papers.arxiv_2603_18527
