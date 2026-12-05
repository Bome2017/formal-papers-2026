module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaichen Shen, Peng Chen, "Sequential
   Bayesian Optimal Experimental Design in Infinite Dimensions via Policy Gradient
   Reinforcement Learning", arXiv:2601.05868 (v1), https://arxiv.org/abs/2601.05868.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_05868.SurrogateLano

import PaperLib.Analysis.Matrix.CongruenceDiag
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FinCases

/-!
# Surrogate-Accelerated Bayesian Inversion, Sylvester D-Optimality, and Evaluation Metrics

This module formalizes Subsection 5.4 (`\label{subsection: Acceleration of solving Bayesian
inverse problems}`, lines 556–584) and the accuracy/benchmark metrics of Section 7
(`\label{section: Numerical experiments}`, lines 914–1035) of Kaichen Shen and Peng Chen,
*Sequential Bayesian Optimal Experimental Design in Infinite Dimensions via Policy Gradient
Reinforcement Learning* (`arXiv:2601.05868v1`), under standard Lean axioms, building on
`Papers.arxiv_2601_05868.SurrogateLano`.

## Main declarations

- **Accelerated MAP & reduced Gauss–Newton Hessian**: `mulVec_lanoDecodeState`, `reducedMapCost`,
  `reducedMapCost_nonneg`, `reducedMapCost_eq_discreteMapCost_asReconstruct`, `reducedObsGram`,
  `reducedGaussNewtonHessian`, `surrogateFullGaussNewtonHessian`,
  `surrogateFullGaussNewtonHessian_eq_gaussNewtonHessian`, `surrogateFullGaussNewtonHessian_eq`.
- **Reduced-vs.-full spectral & D-optimality equivalence and MAP proxy stability**:
  `isPencilEigenpair_surrogateFull_of_reduced`,
  `reducedEigenpair_of_isPencilEigenpair_surrogateFull`,
  `covDOptimality_surrogateFull_eq_log_det_reduced`,
  `covDOptimality_surrogateFull_eq_spectralDOptimality`, `covDOptimality_surrogateFull_nonneg`,
  `abs_half_log_det_one_add_sub_le`, `abs_covDOptimality_surrogateFull_sub_le`.
- **Evaluation metrics & benchmark**: `relativeRmse`, `relativeRmse_eq_zero_iff`,
  `empiricalCorrelation`, `abs_empiricalCorrelation_le_one`, `policyWinRatePct`,
  `policyWinRatePct_eq_hundred_iff`, `policyWinRatePct_mono_policy`, `benchmark_lano_reduced_dOpt`.

## Source correspondence

From `main-r1.tex`: Subsection 5.4 (lines 556–584,
`\eqref{eq: accelerated MAP}`–`\eqref{eq: reduced geneig}`) and Section 7 (lines 914–1035,
relative RMSE, Pearson correlation, prior-sample MAP proxy stability, and policy win rate).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ContDiff InnerProductSpace Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2601_05868

private lemma norm_sq_toLp_eq_sum_sq {n : ℕ} (v : Fin n → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = ∑ j : Fin n, (v j) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]

/-! ### 4. Accelerated Bayesian Inversion, Sylvester D-Optimality, MAP Proxy & Evaluation Metrics -/

section AcceleratedInversionAndMetrics
variable {n_stage K d_y d_u d_m r_u r_m : ℕ}
/-- Affine sensor precomputation identity $\mathbf{B}_\ell (\bar{\mathbf{u}} + \boldsymbol{\Psi}_u
\boldsymbol{\beta}_u) = \mathbf{B}_\ell \bar{\mathbf{u}} + (\mathbf{B}_\ell \boldsymbol{\Psi}_u)
\boldsymbol{\beta}_u$. -/
theorem mulVec_lanoDecodeState (B_ℓ : Matrix (Fin d_y) (Fin d_u) ℝ) (u_bar : Fin d_u → ℝ)
    (Ψ_u : Matrix (Fin d_u) (Fin r_u) ℝ) (β_u : Fin r_u → ℝ) :
    B_ℓ *ᵥ lanoDecodeState u_bar Ψ_u β_u = B_ℓ *ᵥ u_bar + (B_ℓ * Ψ_u) *ᵥ β_u := by
  rw [lanoDecodeState_def, Matrix.mulVec_add, Matrix.mulVec_mulVec]
/-- Reduced-space MAP variational cost functional $\hat{\mathcal{J}}_n(\boldsymbol{\beta}_m)$. -/
def reducedMapCost (Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ)
    (B : Fin n_stage → Matrix (Fin d_y) (Fin d_u) ℝ) (K_stage : Fin n_stage → Finset (Fin K))
    (u_bar : Fin d_u → ℝ) (Ψ_u : Matrix (Fin d_u) (Fin r_u) ℝ)
    (β_u_surr : (Fin r_m → ℝ) → Fin K → Fin r_u → ℝ) (y : Fin n_stage → Fin K → Fin d_y → ℝ)
    (β_m : Fin r_m → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∑ ℓ : Fin n_stage, ∑ k ∈ K_stage ℓ,
      quadForm Γ_noise⁻¹ (y ℓ k - B ℓ *ᵥ lanoDecodeState u_bar Ψ_u (β_u_surr β_m k))) +
    (1 / 2 : ℝ) * ‖WithLp.toLp 2 β_m‖ ^ 2
/-- Definitional unfolding of `reducedMapCost`. -/
theorem reducedMapCost_def (Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ)
    (B : Fin n_stage → Matrix (Fin d_y) (Fin d_u) ℝ) (K_stage : Fin n_stage → Finset (Fin K))
    (u_bar : Fin d_u → ℝ) (Ψ_u : Matrix (Fin d_u) (Fin r_u) ℝ)
    (β_u_surr : (Fin r_m → ℝ) → Fin K → Fin r_u → ℝ) (y : Fin n_stage → Fin K → Fin d_y → ℝ)
    (β_m : Fin r_m → ℝ) : reducedMapCost Γ_noise B K_stage u_bar Ψ_u β_u_surr y β_m =
      (1 / 2 : ℝ) * (∑ ℓ : Fin n_stage, ∑ k ∈ K_stage ℓ,
          quadForm Γ_noise⁻¹ (y ℓ k - B ℓ *ᵥ lanoDecodeState u_bar Ψ_u (β_u_surr β_m k))) +
        (1 / 2 : ℝ) * ‖WithLp.toLp 2 β_m‖ ^ 2 := by rfl
/-- Nonnegativity of `reducedMapCost` for `Γ_noise.PosDef`. -/
theorem reducedMapCost_nonneg {Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ} (hΓ : Γ_noise.PosDef)
    (B : Fin n_stage → Matrix (Fin d_y) (Fin d_u) ℝ) (K_stage : Fin n_stage → Finset (Fin K))
    (u_bar : Fin d_u → ℝ) (Ψ_u : Matrix (Fin d_u) (Fin r_u) ℝ)
    (β_u_surr : (Fin r_m → ℝ) → Fin K → Fin r_u → ℝ) (y : Fin n_stage → Fin K → Fin d_y → ℝ)
    (β_m : Fin r_m → ℝ) : 0 ≤ reducedMapCost Γ_noise B K_stage u_bar Ψ_u β_u_surr y β_m :=
  add_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun ℓ _ ↦ Finset.sum_nonneg fun k _ ↦
    quadForm_nonneg_of_posSemidef hΓ.inv.posSemidef _)) (mul_nonneg (by norm_num) (sq_nonneg _))
/-- **Exact subspace equivalence between `reducedMapCost` and full-space `discreteMapCost`**. -/
theorem reducedMapCost_eq_discreteMapCost_asReconstruct
    {Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ} {C_prior : Matrix (Fin d_m) (Fin d_m) ℝ}
    {Ψ_m : Matrix (Fin d_m) (Fin r_m) ℝ} {B : Fin n_stage → Matrix (Fin d_y) (Fin d_u) ℝ}
    {B_step : Fin K → Matrix (Fin d_y) (Fin d_u) ℝ} {K_stage : Fin n_stage → Finset (Fin K)}
    {y : Fin n_stage → Fin K → Fin d_y → ℝ} {y_step : Fin K → Fin d_y → ℝ}
    (hΨ_m : Ψ_mᵀ * C_prior⁻¹ * Ψ_m = 1) (m_prior : Fin d_m → ℝ)
    (hdisj : Pairwise fun ℓ₁ ℓ₂ ↦ Disjoint (K_stage ℓ₁) (K_stage ℓ₂))
    (hB : ∀ ℓ, ∀ k ∈ K_stage ℓ, B_step k = B ℓ) (u_bar : Fin d_u → ℝ)
    (Ψ_u : Matrix (Fin d_u) (Fin r_u) ℝ) (β_u_surr : (Fin r_m → ℝ) → Fin K → Fin r_u → ℝ)
    (hy : ∀ ℓ, ∀ k ∈ K_stage ℓ, y_step k = y ℓ k) (β_m : Fin r_m → ℝ) :
    reducedMapCost Γ_noise B K_stage u_bar Ψ_u β_u_surr y β_m =
      discreteMapCost Γ_noise C_prior m_prior
        (fun k m ↦ B_step k *ᵥ lanoDecodeState u_bar Ψ_u
          (β_u_surr (asProject C_prior m_prior Ψ_m m) k))
        y_step (Finset.univ.biUnion K_stage) (asReconstruct m_prior Ψ_m β_m) := by
  rw [reducedMapCost_def, discreteMapCost_def, norm_sq_toLp_eq_sum_sq,
    quadForm_inv_asReconstruct_sub hΨ_m m_prior β_m, asProject_asReconstruct hΨ_m m_prior β_m,
    Finset.sum_biUnion (fun ℓ₁ _ ℓ₂ _ hne ↦ hdisj hne)]
  congr 2; exact Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun k hk ↦ by
    rw [hB ℓ k hk, hy ℓ k hk]
/-- Precomputed $r_u \times r_u$ reduced observation Gram matrix $\mathbf{R}_\ell$. -/
def reducedObsGram (Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ) (B_ℓ : Matrix (Fin d_y) (Fin d_u) ℝ)
    (Ψ_u : Matrix (Fin d_u) (Fin r_u) ℝ) : Matrix (Fin r_u) (Fin r_u) ℝ :=
  Ψ_uᵀ * B_ℓᵀ * Γ_noise⁻¹ * B_ℓ * Ψ_u
/-- Definitional unfolding of `reducedObsGram`. -/
theorem reducedObsGram_def (Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ)
    (B_ℓ : Matrix (Fin d_y) (Fin d_u) ℝ) (Ψ_u : Matrix (Fin d_u) (Fin r_u) ℝ) :
    reducedObsGram Γ_noise B_ℓ Ψ_u = Ψ_uᵀ * B_ℓᵀ * Γ_noise⁻¹ * B_ℓ * Ψ_u := by rfl
/-- Positive semidefiniteness of `reducedObsGram` when `Γ_noise.PosDef`. -/
theorem posSemidef_reducedObsGram {Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ} (hΓ : Γ_noise.PosDef)
    (B_ℓ : Matrix (Fin d_y) (Fin d_u) ℝ) (Ψ_u : Matrix (Fin d_u) (Fin r_u) ℝ) :
    (reducedObsGram Γ_noise B_ℓ Ψ_u).PosSemidef := by
  have heq : reducedObsGram Γ_noise B_ℓ Ψ_u = (B_ℓ * Ψ_u)ᵀ * Γ_noise⁻¹ * (B_ℓ * Ψ_u) := by
    simp only [reducedObsGram_def, Matrix.transpose_mul, Matrix.mul_assoc]
  rw [heq]; simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hΓ.inv.posSemidef.conjTranspose_mul_mul_same (B_ℓ * Ψ_u)
/-- Symmetry of `reducedObsGram` when `Γ_noise.PosDef`. -/
theorem isSymm_reducedObsGram {Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ} (hΓ : Γ_noise.PosDef)
    (B_ℓ : Matrix (Fin d_y) (Fin d_u) ℝ) (Ψ_u : Matrix (Fin d_u) (Fin r_u) ℝ) :
    (reducedObsGram Γ_noise B_ℓ Ψ_u).IsSymm :=
  (posSemidef_reducedObsGram hΓ B_ℓ Ψ_u).isHermitian.isSymm
/-- Reduced $r_m \times r_m$ Gauss–Newton Hessian $\hat{\mathbf{H}}_{\mathrm{GN}}$. -/
def reducedGaussNewtonHessian (Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ)
    (B : Fin n_stage → Matrix (Fin d_y) (Fin d_u) ℝ) (K_stage : Fin n_stage → Finset (Fin K))
    (Ψ_u : Matrix (Fin d_u) (Fin r_u) ℝ) (J_red : Fin K → Matrix (Fin r_u) (Fin r_m) ℝ) :
    Matrix (Fin r_m) (Fin r_m) ℝ :=
  ∑ ℓ : Fin n_stage, ∑ k ∈ K_stage ℓ, (J_red k)ᵀ * reducedObsGram Γ_noise (B ℓ) Ψ_u * J_red k
/-- Definitional unfolding of `reducedGaussNewtonHessian`. -/
theorem reducedGaussNewtonHessian_def (Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ)
    (B : Fin n_stage → Matrix (Fin d_y) (Fin d_u) ℝ) (K_stage : Fin n_stage → Finset (Fin K))
    (Ψ_u : Matrix (Fin d_u) (Fin r_u) ℝ) (J_red : Fin K → Matrix (Fin r_u) (Fin r_m) ℝ) :
    reducedGaussNewtonHessian Γ_noise B K_stage Ψ_u J_red =
      ∑ ℓ : Fin n_stage, ∑ k ∈ K_stage ℓ,
        (J_red k)ᵀ * reducedObsGram Γ_noise (B ℓ) Ψ_u * J_red k := by rfl
/-- Full-space $d_m \times d_m$ surrogate Gauss–Newton Hessian from decoded LANO Jacobians. -/
def surrogateFullGaussNewtonHessian (Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ)
    (C_prior : Matrix (Fin d_m) (Fin d_m) ℝ) (B : Fin n_stage → Matrix (Fin d_y) (Fin d_u) ℝ)
    (K_stage : Fin n_stage → Finset (Fin K)) (Ψ_u : Matrix (Fin d_u) (Fin r_u) ℝ)
    (Ψ_m : Matrix (Fin d_m) (Fin r_m) ℝ) (J_red : Fin K → Matrix (Fin r_u) (Fin r_m) ℝ) :
    Matrix (Fin d_m) (Fin d_m) ℝ :=
  ∑ ℓ : Fin n_stage, ∑ k ∈ K_stage ℓ,
    (B ℓ * lanoDecodeJacobian C_prior Ψ_u Ψ_m (J_red k))ᵀ * Γ_noise⁻¹ *
      (B ℓ * lanoDecodeJacobian C_prior Ψ_u Ψ_m (J_red k))
/-- Definitional unfolding of `surrogateFullGaussNewtonHessian`. -/
theorem surrogateFullGaussNewtonHessian_def (Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ)
    (C_prior : Matrix (Fin d_m) (Fin d_m) ℝ) (B : Fin n_stage → Matrix (Fin d_y) (Fin d_u) ℝ)
    (K_stage : Fin n_stage → Finset (Fin K)) (Ψ_u : Matrix (Fin d_u) (Fin r_u) ℝ)
    (Ψ_m : Matrix (Fin d_m) (Fin r_m) ℝ) (J_red : Fin K → Matrix (Fin r_u) (Fin r_m) ℝ) :
    surrogateFullGaussNewtonHessian Γ_noise C_prior B K_stage Ψ_u Ψ_m J_red =
      ∑ ℓ : Fin n_stage, ∑ k ∈ K_stage ℓ,
        (B ℓ * lanoDecodeJacobian C_prior Ψ_u Ψ_m (J_red k))ᵀ * Γ_noise⁻¹ *
          (B ℓ * lanoDecodeJacobian C_prior Ψ_u Ψ_m (J_red k)) := by rfl

section SurrogateHessianTheorems
variable {Γ_noise : Matrix (Fin d_y) (Fin d_y) ℝ} {C_prior : Matrix (Fin d_m) (Fin d_m) ℝ}
  {B : Fin n_stage → Matrix (Fin d_y) (Fin d_u) ℝ} {K_stage : Fin n_stage → Finset (Fin K)}
  {Ψ_u : Matrix (Fin d_u) (Fin r_u) ℝ} {Ψ_m : Matrix (Fin d_m) (Fin r_m) ℝ}
  {J_red : Fin K → Matrix (Fin r_u) (Fin r_m) ℝ}
/-- Positive semidefiniteness of `reducedGaussNewtonHessian` when `Γ_noise.PosDef`. -/
theorem posSemidef_reducedGaussNewtonHessian (hΓ : Γ_noise.PosDef)
    (B : Fin n_stage → Matrix (Fin d_y) (Fin d_u) ℝ) (K_stage : Fin n_stage → Finset (Fin K))
    (Ψ_u : Matrix (Fin d_u) (Fin r_u) ℝ) (J_red : Fin K → Matrix (Fin r_u) (Fin r_m) ℝ) :
    (reducedGaussNewtonHessian Γ_noise B K_stage Ψ_u J_red).PosSemidef :=
  Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂) Matrix.PosSemidef.zero
    fun ℓ _ ↦ Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂)
      Matrix.PosSemidef.zero fun k _ ↦ by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
          (posSemidef_reducedObsGram hΓ (B ℓ) Ψ_u).conjTranspose_mul_mul_same (J_red k)
/-- Symmetry of `reducedGaussNewtonHessian` when `Γ_noise.PosDef`. -/
theorem isSymm_reducedGaussNewtonHessian (hΓ : Γ_noise.PosDef) :
    (reducedGaussNewtonHessian Γ_noise B K_stage Ψ_u J_red).IsSymm :=
  (posSemidef_reducedGaussNewtonHessian hΓ B K_stage Ψ_u J_red).isHermitian.isSymm
/-- Bridge identifying `surrogateFullGaussNewtonHessian` with `gaussNewtonHessian` on disjoint
stage windows. -/
theorem surrogateFullGaussNewtonHessian_eq_gaussNewtonHessian
    {B_step : Fin K → Matrix (Fin d_y) (Fin d_u) ℝ}
    (hdisj : Pairwise fun ℓ₁ ℓ₂ ↦ Disjoint (K_stage ℓ₁) (K_stage ℓ₂))
    (hB : ∀ ℓ, ∀ k ∈ K_stage ℓ, B_step k = B ℓ) :
    surrogateFullGaussNewtonHessian Γ_noise C_prior B K_stage Ψ_u Ψ_m J_red =
      gaussNewtonHessian Γ_noise
        (fun k ↦ B_step k * lanoDecodeJacobian C_prior Ψ_u Ψ_m (J_red k))
        (Finset.univ.biUnion K_stage) := by
  rw [surrogateFullGaussNewtonHessian_def, gaussNewtonHessian_def,
    Finset.sum_biUnion (fun ℓ₁ _ ℓ₂ _ hne ↦ hdisj hne)]
  exact Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun k hk ↦ by rw [hB ℓ k hk]
/-- **Exact low-rank factorization**: $\mathbf{H}_{\mathrm{GN}}^{\mathrm{surr}} =
\mathbf{C}_{\mathrm{prior}}^{-1} \boldsymbol{\Psi}_m \hat{\mathbf{H}}_{\mathrm{GN}}
\boldsymbol{\Psi}_m^\top \mathbf{C}_{\mathrm{prior}}^{-1}$. -/
theorem surrogateFullGaussNewtonHessian_eq (hC : C_prior.IsSymm) :
    surrogateFullGaussNewtonHessian Γ_noise C_prior B K_stage Ψ_u Ψ_m J_red =
      C_prior⁻¹ * Ψ_m * reducedGaussNewtonHessian Γ_noise B K_stage Ψ_u J_red *
        Ψ_mᵀ * C_prior⁻¹ := by
  have hCinv : (C_prior⁻¹)ᵀ = C_prior⁻¹ := by rw [Matrix.transpose_nonsing_inv, hC.eq]
  rw [surrogateFullGaussNewtonHessian_def, reducedGaussNewtonHessian_def, Matrix.mul_sum,
    Matrix.sum_mul, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by
    simp only [lanoDecodeJacobian_def, reducedObsGram_def, Matrix.transpose_mul,
      Matrix.transpose_transpose, hCinv, Matrix.mul_assoc]
/-- Positive semidefiniteness of `surrogateFullGaussNewtonHessian` for `Γ_noise.PosDef` and
symmetric `C_prior`. -/
theorem posSemidef_surrogateFullGaussNewtonHessian (hΓ : Γ_noise.PosDef) (hC : C_prior.IsSymm) :
    (surrogateFullGaussNewtonHessian Γ_noise C_prior B K_stage Ψ_u Ψ_m J_red).PosSemidef := by
  have hCinv : (C_prior⁻¹)ᵀ = C_prior⁻¹ := by rw [Matrix.transpose_nonsing_inv, hC.eq]
  rw [surrogateFullGaussNewtonHessian_eq hC]
  have hassoc : C_prior⁻¹ * Ψ_m * reducedGaussNewtonHessian Γ_noise B K_stage Ψ_u J_red *
      Ψ_mᵀ * C_prior⁻¹ = (Ψ_mᵀ * C_prior⁻¹)ᵀ *
        reducedGaussNewtonHessian Γ_noise B K_stage Ψ_u J_red * (Ψ_mᵀ * C_prior⁻¹) := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hCinv, Matrix.mul_assoc]
  rw [hassoc]; simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (posSemidef_reducedGaussNewtonHessian hΓ B K_stage Ψ_u J_red).conjTranspose_mul_mul_same _
/-- **Eigenpair lifting** from reduced $r_m \times r_m$ Hessian to full $d_m \times d_m$ pencil. -/
theorem isPencilEigenpair_surrogateFull_of_reduced (hC : C_prior.IsSymm)
    (hΨ_m : Ψ_mᵀ * C_prior⁻¹ * Ψ_m = 1) {lam : ℝ} {v : Fin r_m → ℝ} (hv : v ≠ 0)
    (heig : reducedGaussNewtonHessian Γ_noise B K_stage Ψ_u J_red *ᵥ v = lam • v) :
    Matrix.IsPencilEigenpair
      (surrogateFullGaussNewtonHessian Γ_noise C_prior B K_stage Ψ_u Ψ_m J_red)
      C_prior⁻¹ lam (Ψ_m *ᵥ v) := by
  refine Matrix.isPencilEigenpair_iff.mpr ⟨fun hw0 ↦ hv ?_, ?_⟩
  · calc v = (Ψ_mᵀ * C_prior⁻¹ * Ψ_m) *ᵥ v := by rw [hΨ_m, Matrix.one_mulVec]
      _ = Ψ_mᵀ *ᵥ (C_prior⁻¹ *ᵥ (Ψ_m *ᵥ v)) := by simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
      _ = 0 := by rw [hw0, Matrix.mulVec_zero, Matrix.mulVec_zero]
  · rw [surrogateFullGaussNewtonHessian_eq hC]
    calc (C_prior⁻¹ * Ψ_m * reducedGaussNewtonHessian Γ_noise B K_stage Ψ_u J_red *
            Ψ_mᵀ * C_prior⁻¹) *ᵥ (Ψ_m *ᵥ v)
        = (C_prior⁻¹ * Ψ_m) *ᵥ (reducedGaussNewtonHessian Γ_noise B K_stage Ψ_u J_red *ᵥ
            ((Ψ_mᵀ * C_prior⁻¹ * Ψ_m) *ᵥ v)) := by
          simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
      _ = (C_prior⁻¹ * Ψ_m) *ᵥ (lam • v) := by rw [hΨ_m, Matrix.one_mulVec, heig]
      _ = lam • (C_prior⁻¹ *ᵥ (Ψ_m *ᵥ v)) := by rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec]
/-- Every $\mathbf{C}_{\mathrm{prior}}^{-1}$-orthogonal vector `Ψ_mᵀ *ᵥ (C_prior⁻¹ *ᵥ u) = 0` lies
in the kernel of `surrogateFullGaussNewtonHessian`. -/
theorem mulVec_surrogateFull_eq_zero_of_ortho (hC : C_prior.IsSymm) {u : Fin d_m → ℝ}
    (hortho : Ψ_mᵀ *ᵥ (C_prior⁻¹ *ᵥ u) = 0) :
    surrogateFullGaussNewtonHessian Γ_noise C_prior B K_stage Ψ_u Ψ_m J_red *ᵥ u = 0 := by
  rw [surrogateFullGaussNewtonHessian_eq hC]
  calc (C_prior⁻¹ * Ψ_m * reducedGaussNewtonHessian Γ_noise B K_stage Ψ_u J_red *
          Ψ_mᵀ * C_prior⁻¹) *ᵥ u
      = (C_prior⁻¹ * Ψ_m * reducedGaussNewtonHessian Γ_noise B K_stage Ψ_u J_red) *ᵥ
          (Ψ_mᵀ *ᵥ (C_prior⁻¹ *ᵥ u)) := by simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
    _ = 0 := by rw [hortho, Matrix.mulVec_zero]
/-- **Converse spectral reduction** from full surrogate pencil eigenpairs (`lam ≠ 0`) to
`reducedGaussNewtonHessian`. -/
theorem reducedEigenpair_of_isPencilEigenpair_surrogateFull (hC : C_prior.PosDef)
    (hΨ_m : Ψ_mᵀ * C_prior⁻¹ * Ψ_m = 1) {lam : ℝ} (hlam : lam ≠ 0) {w : Fin d_m → ℝ}
    (heig : Matrix.IsPencilEigenpair
      (surrogateFullGaussNewtonHessian Γ_noise C_prior B K_stage Ψ_u Ψ_m J_red) C_prior⁻¹ lam w) :
    let v := Ψ_mᵀ *ᵥ (C_prior⁻¹ *ᵥ w)
    v ≠ 0 ∧ reducedGaussNewtonHessian Γ_noise B K_stage Ψ_u J_red *ᵥ v = lam • v ∧
      w = Ψ_m *ᵥ v := by
  intro v; let H_hat := reducedGaussNewtonHessian Γ_noise B K_stage Ψ_u J_red
  have hC_det : IsUnit C_prior.det := isUnit_iff_ne_zero.mpr hC.det_pos.ne'
  have hmul := heig.mulVec_eq; rw [surrogateFullGaussNewtonHessian_eq hC.isHermitian.isSymm] at hmul
  have hC_left := congrArg (C_prior *ᵥ ·) hmul
  have hL : C_prior *ᵥ ((C_prior⁻¹ * Ψ_m * H_hat * Ψ_mᵀ * C_prior⁻¹) *ᵥ w) =
      Ψ_m *ᵥ (H_hat *ᵥ v) := by
    calc C_prior *ᵥ ((C_prior⁻¹ * Ψ_m * H_hat * Ψ_mᵀ * C_prior⁻¹) *ᵥ w)
        = ((C_prior * C_prior⁻¹) * Ψ_m) *ᵥ (H_hat *ᵥ (Ψ_mᵀ *ᵥ (C_prior⁻¹ *ᵥ w))) := by
          simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
      _ = Ψ_m *ᵥ (H_hat *ᵥ v) := by rw [Matrix.mul_nonsing_inv C_prior hC_det, Matrix.one_mul]
  have hR : C_prior *ᵥ (lam • (C_prior⁻¹ *ᵥ w)) = lam • w := by
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv C_prior hC_det,
      Matrix.one_mulVec]
  rw [hL, hR] at hC_left
  have hv_eig : H_hat *ᵥ v = lam • v := by
    have hp := congrArg (fun u ↦ Ψ_mᵀ *ᵥ (C_prior⁻¹ *ᵥ u)) hC_left
    have hL' : Ψ_mᵀ *ᵥ (C_prior⁻¹ *ᵥ (Ψ_m *ᵥ (H_hat *ᵥ v))) = H_hat *ᵥ v := by
      calc Ψ_mᵀ *ᵥ (C_prior⁻¹ *ᵥ (Ψ_m *ᵥ (H_hat *ᵥ v)))
          = (Ψ_mᵀ * C_prior⁻¹ * Ψ_m) *ᵥ (H_hat *ᵥ v) := by
            simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
        _ = H_hat *ᵥ v := by rw [hΨ_m, Matrix.one_mulVec]
    have hR' : Ψ_mᵀ *ᵥ (C_prior⁻¹ *ᵥ (lam • w)) = lam • v := by simp only [v, Matrix.mulVec_smul]
    rwa [hL', hR'] at hp
  have hv_ne : v ≠ 0 := fun hv0 ↦ by
    rw [hv0, Matrix.mulVec_zero, Matrix.mulVec_zero] at hC_left
    exact heig.ne_zero ((smul_eq_zero.mp hC_left.symm).resolve_left hlam)
  rw [hv_eig, Matrix.mulVec_smul] at hC_left
  exact ⟨hv_ne, hv_eig, (smul_right_injective _ hlam hC_left).symm⟩
/-- **Exact Sylvester / Weinstein–Aronszajn D-optimality equivalence** between the full surrogate
posterior and `(1 / 2) * log (1 + H_hat).det`. -/
theorem covDOptimality_surrogateFull_eq_log_det_reduced (hC : C_prior.PosDef)
    (hΨ_m : Ψ_mᵀ * C_prior⁻¹ * Ψ_m = 1) :
    covDOptimality C_prior (laplacePostCov C_prior
        (surrogateFullGaussNewtonHessian Γ_noise C_prior B K_stage Ψ_u Ψ_m J_red)) =
      (1 / 2 : ℝ) * Real.log (1 + reducedGaussNewtonHessian Γ_noise B K_stage Ψ_u J_red).det := by
  let H_hat := reducedGaussNewtonHessian Γ_noise B K_stage Ψ_u J_red
  let H_surr := surrogateFullGaussNewtonHessian Γ_noise C_prior B K_stage Ψ_u Ψ_m J_red
  have hC_det : IsUnit C_prior.det := isUnit_iff_ne_zero.mpr hC.det_pos.ne'
  have hratio : C_prior.det / (laplacePostCov C_prior H_surr).det =
      (C_prior * (H_surr + C_prior⁻¹)).det := by
    rw [laplacePostCov_def, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', div_inv_eq_mul,
      ← Matrix.det_mul]
  have hmul : C_prior * (H_surr + C_prior⁻¹) = 1 + (Ψ_m * H_hat) * (Ψ_mᵀ * C_prior⁻¹) := by
    calc C_prior * (H_surr + C_prior⁻¹)
        = (C_prior * C_prior⁻¹) * Ψ_m * H_hat * Ψ_mᵀ * C_prior⁻¹ + C_prior * C_prior⁻¹ := by
          rw [Matrix.mul_add]; dsimp only [H_surr, H_hat]
          rw [surrogateFullGaussNewtonHessian_eq hC.isHermitian.isSymm]
          simp only [Matrix.mul_assoc]
      _ = 1 + (Ψ_m * H_hat) * (Ψ_mᵀ * C_prior⁻¹) := by
          rw [Matrix.mul_nonsing_inv C_prior hC_det, Matrix.one_mul, add_comm]
          simp only [Matrix.mul_assoc]
  have hdet : (C_prior * (H_surr + C_prior⁻¹)).det = (1 + H_hat).det := by
    rw [hmul, Matrix.det_one_add_mul_comm (Ψ_m * H_hat) (Ψ_mᵀ * C_prior⁻¹)]; congr 1
    calc 1 + (Ψ_mᵀ * C_prior⁻¹) * (Ψ_m * H_hat)
        = 1 + (Ψ_mᵀ * C_prior⁻¹ * Ψ_m) * H_hat := by simp only [Matrix.mul_assoc]
      _ = 1 + H_hat := by rw [hΨ_m, Matrix.one_mul]
  rw [covDOptimality_def, hratio, hdet]
/-- **Spectral D-optimality equivalence on the reduced space**. -/
theorem covDOptimality_surrogateFull_eq_spectralDOptimality (hC : C_prior.PosDef)
    (hΓ : Γ_noise.PosDef) (hΨ_m : Ψ_mᵀ * C_prior⁻¹ * Ψ_m = 1) {V : Matrix (Fin r_m) (Fin r_m) ℝ}
    {lam : Fin r_m → ℝ} (hV : Matrix.IsPencilEigenbasis
      (reducedGaussNewtonHessian Γ_noise B K_stage Ψ_u J_red) 1 V lam) :
    covDOptimality C_prior (laplacePostCov C_prior
        (surrogateFullGaussNewtonHessian Γ_noise C_prior B K_stage Ψ_u Ψ_m J_red)) =
      spectralDOptimality lam := by
  let H_hat := reducedGaussNewtonHessian Γ_noise B K_stage Ψ_u J_red
  have hH_psd := posSemidef_reducedGaussNewtonHessian hΓ B K_stage Ψ_u J_red
  have hlam : ∀ j, 0 ≤ lam j := fun j ↦
    generalizedEigenvalue_nonneg (C_prior := 1) Matrix.PosDef.one hH_psd
      (by simpa using hV.isPencilEigenpair j)
  have hV1 : Matrix.IsPencilEigenbasis H_hat (1 : Matrix (Fin r_m) (Fin r_m) ℝ)⁻¹ V lam := by
    simpa only [inv_one] using hV
  have hdopt := covDOptimality_inv_add_eq_spectralDOptimality hV1 Matrix.PosDef.one hlam
  rw [covDOptimality_def, Matrix.det_one, inv_one, Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
    div_inv_eq_mul, one_mul, add_comm H_hat 1] at hdopt
  rw [covDOptimality_surrogateFull_eq_log_det_reduced hC hΨ_m, hdopt]
private lemma det_le_det_of_posDef_of_le {m : ℕ} {A D : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.PosDef) (hle : A ≤ D) : A.det ≤ D.det := by
  have hD : D.PosDef := by
    simpa only [add_sub_cancel] using hA.add_posSemidef (Matrix.le_iff.mp hle)
  obtain ⟨P, d, hP, hPAP, hPDP, _⟩ := hA.exists_simultaneous_congruence_diag_pos hD
  have hdiff : Pᵀ * (D - A) * P = Matrix.diagonal (fun i ↦ d i - 1) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hPDP, hPAP, ← Matrix.diagonal_one, Matrix.diagonal_sub]
  have hd1 : ∀ i, 1 ≤ d i := fun i ↦ by
    linarith [(Matrix.posSemidef_iff_forall_nonneg_of_congruence_diag hP hdiff).mp
      (Matrix.le_iff.mp hle) i]
  have hprod : 1 ≤ ∏ i : Fin m, d i := Finset.prod_induction _ (fun x : ℝ ↦ 1 ≤ x)
    (fun _ _ ha hb ↦ one_le_mul_of_one_le_of_one_le ha hb) le_rfl fun i _ ↦ hd1 i
  have hdetA : P.det * P.det * A.det = 1 := by
    have h1 := congrArg Matrix.det hPAP
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1; linarith
  have hdetD : D.det = A.det * ∏ i : Fin m, d i := by
    have h2 := congrArg Matrix.det hPDP
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal] at h2
    calc D.det = (P.det * P.det * A.det) * D.det := by rw [hdetA, one_mul]
      _ = A.det * (P.det * D.det * P.det) := by ring
      _ = A.det * ∏ i : Fin m, d i := by rw [h2]
  rw [hdetD]; exact le_mul_of_one_le_right hA.det_pos.le hprod
/-- Posterior positive-definiteness and nonnegativity of full surrogate D-optimality. -/
theorem covDOptimality_surrogateFull_nonneg (hC : C_prior.PosDef) (hΓ : Γ_noise.PosDef)
    (hΨ_m : Ψ_mᵀ * C_prior⁻¹ * Ψ_m = 1) :
    (laplacePostCov C_prior
        (surrogateFullGaussNewtonHessian Γ_noise C_prior B K_stage Ψ_u Ψ_m J_red)).PosDef ∧
      0 ≤ covDOptimality C_prior (laplacePostCov C_prior
          (surrogateFullGaussNewtonHessian Γ_noise C_prior B K_stage Ψ_u Ψ_m J_red)) := by
  refine ⟨(posDef_laplacePostCov hC
    (posSemidef_surrogateFullGaussNewtonHessian hΓ hC.isHermitian.isSymm)).2, ?_⟩
  rw [covDOptimality_surrogateFull_eq_log_det_reduced hC hΨ_m]
  have hle : (1 : Matrix (Fin r_m) (Fin r_m) ℝ) ≤
      1 + reducedGaussNewtonHessian Γ_noise B K_stage Ψ_u J_red := by
    rw [Matrix.le_iff, add_sub_cancel_left]
    exact posSemidef_reducedGaussNewtonHessian hΓ B K_stage Ψ_u J_red
  have hdet := det_le_det_of_posDef_of_le Matrix.PosDef.one hle
  rw [Matrix.det_one] at hdet; exact mul_nonneg (by norm_num) (Real.log_nonneg hdet)
/-- **Prior-sample MAP proxy stability bound** under Loewner perturbation `± ε • 1`. -/
theorem abs_half_log_det_one_add_sub_le {H₁ H₂ : Matrix (Fin r_m) (Fin r_m) ℝ}
    (hH₁ : H₁.PosSemidef) (hH₂ : H₂.PosSemidef) {ε : ℝ} (hε : 0 ≤ ε)
    (h₁₂ : H₁ ≤ H₂ + ε • 1) (h₂₁ : H₂ ≤ H₁ + ε • 1) :
    |(1 / 2 : ℝ) * Real.log (1 + H₁).det - (1 / 2 : ℝ) * Real.log (1 + H₂).det| ≤
        ((r_m : ℝ) / 2) * Real.log (1 + ε) ∧
      ((r_m : ℝ) / 2) * Real.log (1 + ε) ≤ ((r_m : ℝ) / 2) * ε := by
  have hone : ∀ {M N : Matrix (Fin r_m) (Fin r_m) ℝ}, M.PosSemidef → N.PosSemidef →
      M ≤ N + ε • 1 → Real.log (1 + M).det ≤ Real.log (1 + N).det + (r_m : ℝ) * Real.log (1 + ε) :=
    fun {M N} hM hN hMN ↦ by
      have h1M : (1 + M).PosDef := Matrix.PosDef.one.add_posSemidef hM
      have h1N : (1 + N).PosDef := Matrix.PosDef.one.add_posSemidef hN
      have hle : 1 + M ≤ (1 + ε) • (1 + N) := Matrix.le_iff.mpr (by
        have hsplit : (1 + ε) • (1 + N) - (1 + M) = (N + ε • 1 - M) + ε • N := by module
        rw [hsplit]; exact (Matrix.le_iff.mp hMN).add (hN.smul hε))
      have hdet_le := det_le_det_of_posDef_of_le h1M hle
      rw [Matrix.det_smul, Fintype.card_fin] at hdet_le
      have hε_pos : 0 < 1 + ε := by linarith
      have hlog := Real.log_le_log h1M.det_pos hdet_le
      rw [Real.log_mul (pow_pos hε_pos r_m).ne' h1N.det_pos.ne', Real.log_pow] at hlog; linarith
  have hA := hone hH₁ hH₂ h₁₂; have hB := hone hH₂ hH₁ h₂₁
  refine ⟨abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩, ?_⟩
  have hlog_ε : Real.log (1 + ε) ≤ ε := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + ε)]
  exact mul_le_mul_of_nonneg_left hlog_ε (by positivity)
/-- Full-space `covDOptimality` stability corollary between MAP and prior surrogate evaluations. -/
theorem abs_covDOptimality_surrogateFull_sub_le (hC : C_prior.PosDef) (hΓ : Γ_noise.PosDef)
    (hΨ_m : Ψ_mᵀ * C_prior⁻¹ * Ψ_m = 1) (J_MAP J_prior : Fin K → Matrix (Fin r_u) (Fin r_m) ℝ)
    {ε : ℝ} (hε : 0 ≤ ε)
    (h₁₂ : reducedGaussNewtonHessian Γ_noise B K_stage Ψ_u J_MAP ≤
      reducedGaussNewtonHessian Γ_noise B K_stage Ψ_u J_prior + ε • 1)
    (h₂₁ : reducedGaussNewtonHessian Γ_noise B K_stage Ψ_u J_prior ≤
      reducedGaussNewtonHessian Γ_noise B K_stage Ψ_u J_MAP + ε • 1) :
    |covDOptimality C_prior (laplacePostCov C_prior
        (surrogateFullGaussNewtonHessian Γ_noise C_prior B K_stage Ψ_u Ψ_m J_MAP)) -
      covDOptimality C_prior (laplacePostCov C_prior
        (surrogateFullGaussNewtonHessian Γ_noise C_prior B K_stage Ψ_u Ψ_m J_prior))| ≤
      ((r_m : ℝ) / 2) * Real.log (1 + ε) := by
  rw [covDOptimality_surrogateFull_eq_log_det_reduced hC hΨ_m,
    covDOptimality_surrogateFull_eq_log_det_reduced hC hΨ_m]
  exact (abs_half_log_det_one_add_sub_le
    (posSemidef_reducedGaussNewtonHessian hΓ B K_stage Ψ_u J_MAP)
    (posSemidef_reducedGaussNewtonHessian hΓ B K_stage Ψ_u J_prior) hε h₁₂ h₂₁).1
end SurrogateHessianTheorems

/-- Relative root mean square error `rootMeanSquareError pred ref / rootMeanSquareError ref 0`. -/
def relativeRmse {ι : Type*} [Fintype ι] (pred ref : ι → ℝ) : ℝ :=
  NumericalAnalysis.rootMeanSquareError pred ref / NumericalAnalysis.rootMeanSquareError ref 0
/-- Definitional unfolding of `relativeRmse`. -/
theorem relativeRmse_def {ι : Type*} [Fintype ι] (pred ref : ι → ℝ) : relativeRmse pred ref =
    NumericalAnalysis.rootMeanSquareError pred ref /
      NumericalAnalysis.rootMeanSquareError ref 0 := by rfl
/-- Nonnegativity of `relativeRmse`. -/
theorem relativeRmse_nonneg {ι : Type*} [Fintype ι] (pred ref : ι → ℝ) :
    0 ≤ relativeRmse pred ref :=
  div_nonneg (NumericalAnalysis.rootMeanSquareError_nonneg pred ref)
    (NumericalAnalysis.rootMeanSquareError_nonneg ref 0)
@[simp, grind =] theorem relativeRmse_self {ι : Type*} [Fintype ι] (ref : ι → ℝ) :
    relativeRmse ref ref = 0 := by
  rw [relativeRmse_def, NumericalAnalysis.rootMeanSquareError_self, zero_div]
/-- For any nonzero reference ensemble `ref ≠ 0`, `relativeRmse pred ref = 0 ↔ pred = ref`. -/
theorem relativeRmse_eq_zero_iff {ι : Type*} [Fintype ι] {pred ref : ι → ℝ}
    (href : ref ≠ 0) : relativeRmse pred ref = 0 ↔ pred = ref := by
  have hden : NumericalAnalysis.rootMeanSquareError ref 0 ≠ 0 := fun h0 ↦
    href ((NumericalAnalysis.rootMeanSquareError_eq_zero_iff ref 0).mp h0)
  rw [relativeRmse_def, div_eq_zero_iff, or_iff_left hden,
    NumericalAnalysis.rootMeanSquareError_eq_zero_iff]
/-- Empirical Pearson correlation coefficient across a finite test ensemble `ι`. -/
def empiricalCorrelation {ι : Type*} [Fintype ι] (x y : ι → ℝ) : ℝ :=
  let x_bar := NumericalAnalysis.meanGridValue x; let y_bar := NumericalAnalysis.meanGridValue y
  (∑ i : ι, (x i - x_bar) * (y i - y_bar)) /
    (Real.sqrt (∑ i : ι, (x i - x_bar) ^ 2) * Real.sqrt (∑ i : ι, (y i - y_bar) ^ 2))
/-- Definitional unfolding of `empiricalCorrelation`. -/
theorem empiricalCorrelation_def {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    empiricalCorrelation x y = (∑ i : ι, (x i - NumericalAnalysis.meanGridValue x) *
      (y i - NumericalAnalysis.meanGridValue y)) /
      (Real.sqrt (∑ i : ι, (x i - NumericalAnalysis.meanGridValue x) ^ 2) *
        Real.sqrt (∑ i : ι, (y i - NumericalAnalysis.meanGridValue y) ^ 2)) := by rfl
/-- Guarded degeneration: when `x` has zero centered variance, `empiricalCorrelation x y = 0`. -/
theorem empiricalCorrelation_eq_zero_of_var_left_zero {ι : Type*} [Fintype ι] {x : ι → ℝ}
    (hx : ∑ i : ι, (x i - NumericalAnalysis.meanGridValue x) ^ 2 = 0) (y : ι → ℝ) :
    empiricalCorrelation x y = 0 := by
  rw [empiricalCorrelation_def, hx, Real.sqrt_zero, zero_mul, div_zero]
/-- **Cauchy–Schwarz bound `|empiricalCorrelation x y| ≤ 1`** for all `x, y : ι → ℝ`. -/
theorem abs_empiricalCorrelation_le_one {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    |empiricalCorrelation x y| ≤ 1 := by
  let u : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦ x i - NumericalAnalysis.meanGridValue x
  let v : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦ y i - NumericalAnalysis.meanGridValue y
  have hnum : (∑ i : ι, (x i - NumericalAnalysis.meanGridValue x) *
      (y i - NumericalAnalysis.meanGridValue y)) = ⟪u, v⟫_ℝ := by
    simp [u, v, PiLp.inner_apply, mul_comm]
  have hu : Real.sqrt (∑ i : ι, (x i - NumericalAnalysis.meanGridValue x) ^ 2) = ‖u‖ := by
    rw [EuclideanSpace.norm_eq]; simp [u, Real.norm_eq_abs, sq_abs]
  have hv : Real.sqrt (∑ i : ι, (y i - NumericalAnalysis.meanGridValue y) ^ 2) = ‖v‖ := by
    rw [EuclideanSpace.norm_eq]; simp [v, Real.norm_eq_abs, sq_abs]
  rw [empiricalCorrelation_def, hnum, hu, hv, abs_div,
    abs_of_nonneg (mul_nonneg (norm_nonneg u) (norm_nonneg v))]
  exact div_le_one_of_le₀ (abs_real_inner_le_norm u v) (mul_nonneg (norm_nonneg u) (norm_nonneg v))
/-- `empiricalCorrelation x y` lies in `[-1, 1]` for all `x, y : ι → ℝ`. -/
theorem empiricalCorrelation_mem_Icc {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    empiricalCorrelation x y ∈ Set.Icc (-1) 1 := abs_le.mp (abs_empiricalCorrelation_le_one x y)
/-- Unit self-correlation `empiricalCorrelation x x = 1` under strictly positive variance. -/
theorem empiricalCorrelation_self {ι : Type*} [Fintype ι] {x : ι → ℝ}
    (hx : 0 < ∑ i : ι, (x i - NumericalAnalysis.meanGridValue x) ^ 2) :
    empiricalCorrelation x x = 1 := by
  rw [empiricalCorrelation_def, Real.mul_self_sqrt hx.le]
  have hsq : (∑ i : ι, (x i - NumericalAnalysis.meanGridValue x) *
      (x i - NumericalAnalysis.meanGridValue x)) =
      ∑ i : ι, (x i - NumericalAnalysis.meanGridValue x) ^ 2 :=
    Finset.sum_congr rfl fun _ _ ↦ (sq _).symm
  rw [hsq, div_self hx.ne']
/-- Anti-aligned correlation `empiricalCorrelation x (-x) = -1` under strictly positive variance. -/
theorem empiricalCorrelation_neg_self {ι : Type*} [Fintype ι] {x : ι → ℝ}
    (hx : 0 < ∑ i : ι, (x i - NumericalAnalysis.meanGridValue x) ^ 2) :
    empiricalCorrelation x (-x) = -1 := by
  rw [empiricalCorrelation_def, NumericalAnalysis.meanGridValue_neg]
  have hsq : (∑ i : ι, ((-x) i - -NumericalAnalysis.meanGridValue x) ^ 2) =
      ∑ i : ι, (x i - NumericalAnalysis.meanGridValue x) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by simp only [Pi.neg_apply]; ring
  have hnum : (∑ i : ι, (x i - NumericalAnalysis.meanGridValue x) *
      ((-x) i - -NumericalAnalysis.meanGridValue x)) =
      -(∑ i : ι, (x i - NumericalAnalysis.meanGridValue x) ^ 2) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [Pi.neg_apply]; ring
  rw [hsq, hnum, Real.mul_self_sqrt hx.le, neg_div, div_self hx.ne']
/-- Percentage of random design configurations outperformed by the policy (`0` when `M_rand = 0`).
-/
def policyWinRatePct {M_rand : ℕ} (dOpt_policy : ℝ) (dOpt_rand : Fin M_rand → ℝ) : ℝ :=
  if M_rand = 0 then 0 else (100 : ℝ) *
    ((Finset.univ.filter (fun j : Fin M_rand ↦ dOpt_rand j < dOpt_policy)).card : ℝ) / (M_rand : ℝ)
/-- Definitional unfolding of `policyWinRatePct`. -/
theorem policyWinRatePct_def {M_rand : ℕ} (dOpt_policy : ℝ) (dOpt_rand : Fin M_rand → ℝ) :
    policyWinRatePct dOpt_policy dOpt_rand = if M_rand = 0 then 0 else (100 : ℝ) *
      ((Finset.univ.filter (fun j : Fin M_rand ↦ dOpt_rand j < dOpt_policy)).card : ℝ) /
        (M_rand : ℝ) := by rfl
/-- `policyWinRatePct` always lies in `[0, 100]`. -/
theorem policyWinRatePct_mem_Icc {M_rand : ℕ} (dOpt_policy : ℝ) (dOpt_rand : Fin M_rand → ℝ) :
    policyWinRatePct dOpt_policy dOpt_rand ∈ Set.Icc 0 100 := by
  rw [policyWinRatePct_def]; split_ifs with h0
  · exact ⟨le_rfl, by norm_num⟩
  · have hpos : (0 : ℝ) < (M_rand : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    have hcard : ((Finset.univ.filter (fun j : Fin M_rand ↦ dOpt_rand j < dOpt_policy)).card : ℝ) ≤
        (M_rand : ℝ) := by
      exact_mod_cast (Finset.card_filter_le (Finset.univ : Finset (Fin M_rand)) _).trans_eq
        (Finset.card_fin M_rand)
    exact ⟨by positivity, (div_le_iff₀ hpos).mpr (by linarith)⟩
/-- For `0 < M_rand`, `policyWinRatePct = 100` iff the policy strictly beats every random baseline.
-/
theorem policyWinRatePct_eq_hundred_iff {M_rand : ℕ} (hM : 0 < M_rand) (dOpt_policy : ℝ)
    (dOpt_rand : Fin M_rand → ℝ) :
    policyWinRatePct dOpt_policy dOpt_rand = 100 ↔ ∀ j : Fin M_rand, dOpt_rand j < dOpt_policy := by
  have hM0 : (M_rand : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [policyWinRatePct_def, ite_eq_right_iff.mpr fun h ↦ absurd h hM.ne', div_eq_iff hM0]
  have hcast : (100 : ℝ) *
      ((Finset.univ.filter (fun j : Fin M_rand ↦ dOpt_rand j < dOpt_policy)).card : ℝ) =
      100 * (M_rand : ℝ) ↔
      (Finset.univ.filter (fun j : Fin M_rand ↦ dOpt_rand j < dOpt_policy)).card =
        (Finset.univ : Finset (Fin M_rand)).card := by
    rw [Finset.card_fin]
    exact ⟨fun h ↦ by exact_mod_cast (by linarith :
      ((Finset.univ.filter (fun j : Fin M_rand ↦ dOpt_rand j < dOpt_policy)).card : ℝ) =
        (M_rand : ℝ)), fun h ↦ by rw [h]⟩
  rw [hcast, Finset.card_filter_eq_iff]; simp
/-- Monotonicity of `policyWinRatePct` in the policy utility `dOpt_policy`. -/
theorem policyWinRatePct_mono_policy {M_rand : ℕ} {d₁ d₂ : ℝ} (hd : d₁ ≤ d₂)
    (dOpt_rand : Fin M_rand → ℝ) :
    policyWinRatePct d₁ dOpt_rand ≤ policyWinRatePct d₂ dOpt_rand := by
  rw [policyWinRatePct_def, policyWinRatePct_def]; split_ifs with h0
  · exact le_rfl
  · have hsub : Finset.univ.filter (fun j : Fin M_rand ↦ dOpt_rand j < d₁) ⊆
        Finset.univ.filter (fun j : Fin M_rand ↦ dOpt_rand j < d₂) := fun j hj ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2.trans_le hd⟩
    have hcard : ((Finset.univ.filter (fun j : Fin M_rand ↦ dOpt_rand j < d₁)).card : ℝ) ≤
        ((Finset.univ.filter (fun j : Fin M_rand ↦ dOpt_rand j < d₂)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg M_rand)
end AcceleratedInversionAndMetrics

/-! ### 5. Concrete Non-Degenerate Benchmark (`d_m = 3, r_m = 2, d_u = 2, r_u = 1, K = 2`) -/

section BenchmarkSurrogateLano
/-- **Comprehensive surrogate-accelerated SBOED benchmark** (`d_m = 3, r_m = 2, d_u = 2, r_u = 1,
K = 2`) verifying active subspace & PCA bases, Gaussian prior whitening, `C¹` LANO regularity,
Sylvester D-optimality `(1 / 2) * log 10`, and §7 evaluation metrics. -/
theorem benchmark_lano_reduced_dOpt :
    let C_prior : Matrix (Fin 3) (Fin 3) ℝ := !![2, 1, 0; 1, 1, 0; 0, 0, 1]
    let J_bar : Matrix (Fin 3) (Fin 3) ℝ := !![5, -5, 0; -5, 7, 0; 0, 0, 0]
    let Ψ_m : Matrix (Fin 3) (Fin 2) ℝ := !![1, 1; 0, 1; 0, 0]
    let Ψ_u : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
    let B : Fin 1 → Matrix (Fin 1) (Fin 2) ℝ := fun _ ↦ !![2, 1]
    let K_stage : Fin 1 → Finset (Fin 2) := fun _ ↦ Finset.univ
    let J_red : Fin 2 → Matrix (Fin 1) (Fin 2) ℝ := ![!![1, 0], !![0, (1 / 2 : ℝ)]]
    let mlp2 : NeuralNetwork.ANNChain 2 1 :=
      NeuralNetwork.ANNChain.cons ⟨1, 0⟩ (NeuralNetwork.ANNChain.single ⟨!![1, 1], 0⟩)
    let net : LanoNetwork 2 1 1 1 2 1 2 2 :=
      { paramProj := ⟨!![1, 0], 0⟩, initProj := fun _ ↦ ⟨!![1], 0⟩
        latentProj := fun _ ↦ ⟨1, 0⟩, posEmbed := sinusoidalPosEmbed
        attnHead := ⟨⟨!![1, 0], 0⟩, ⟨!![1, 0], 0⟩, ⟨!![0, 1], 0⟩⟩, attnProj := !![1, 0]
        norm1 := ⟨1, 0⟩, ffn := ⟨⟨1, 0⟩, ⟨1, 0⟩⟩, norm2 := ⟨1, 0⟩
        mlpState := fun _ ↦ mlp2, mlpJacobian := fun _ ↦ mlp2 }
    C_prior.PosDef ∧ IsActiveSubspaceBasis C_prior J_bar Ψ_m ![5, 2] ∧ IsPcaBasis Ψ_u ∧
    (multivariateGaussian (WithLp.toLp 2 ![1, -1, 2]) C_prior).map
        (fun m : EuclideanSpace ℝ (Fin 3) ↦
          WithLp.toLp 2 (asProject C_prior ![1, -1, 2] Ψ_m m.ofLp)) =
      multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
    ContDiff ℝ 1 (fun p : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦
      net.latentJacobianRep Real.tanh (Real.elu 1) 1 p.1 p.2 (Fin.last 2)) ∧
    reducedGaussNewtonHessian (1 : Matrix (Fin 1) (Fin 1) ℝ) B K_stage Ψ_u J_red =
      !![(4 : ℝ), 0; 0, 1] ∧
    covDOptimality C_prior (laplacePostCov C_prior
        (surrogateFullGaussNewtonHessian 1 C_prior B K_stage Ψ_u Ψ_m J_red)) =
      (1 / 2 : ℝ) * Real.log 10 ∧
    policyWinRatePct 3 ![1, 2, 4, 0] = 75 := by
  intro C_prior J_bar Ψ_m Ψ_u B K_stage J_red mlp2 net
  let C_inv : Matrix (Fin 3) (Fin 3) ℝ := !![1, -1, 0; -1, 2, 0; 0, 0, 1]
  let P : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; -1, 1, 0; 0, 0, 1]
  have hC_inv : C_prior⁻¹ = C_inv := by
    refine Matrix.inv_eq_left_inv ?_; ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_three, C_prior, C_inv]
  have hC_pd : C_prior.PosDef := by
    have hP : IsUnit P := (Matrix.isUnit_iff_isUnit_det P).mpr
      (by rw [Matrix.det_fin_three]; norm_num [P])
    have hdiag : Pᵀ * C_prior * P = Matrix.diagonal (fun _ : Fin 3 ↦ (1 : ℝ)) := by
      rw [Matrix.diagonal_one]; ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [Matrix.mul_apply, Fin.sum_univ_three, P, C_prior]
    exact (Matrix.posDef_iff_forall_pos_of_congruence_diag hP hdiag).mpr fun _ ↦ zero_lt_one
  have has_basis : IsActiveSubspaceBasis C_prior J_bar Ψ_m ![5, 2] := by
    refine isActiveSubspaceBasis_iff.mpr ⟨?_, ?_, ?_⟩
    · rw [hC_inv]; ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [Matrix.mul_apply, Fin.sum_univ_three, Ψ_m, C_inv]
    · rw [hC_inv]; ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two, Matrix.diagonal_apply,
          J_bar, C_inv, Ψ_m]
    · intro i j hij; fin_cases i; all_goals (fin_cases j; simp at hij ⊢; norm_num)
  have hpca : IsPcaBasis Ψ_u := by
    rw [isPcaBasis_iff]; ext i j; fin_cases i; fin_cases j
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, Ψ_u]
  have hgram : reducedObsGram (1 : Matrix (Fin 1) (Fin 1) ℝ) (B 0) Ψ_u = !![(4 : ℝ)] := by
    ext i j; fin_cases i; fin_cases j
    norm_num [reducedObsGram_def, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_one, B, Ψ_u]
  have hred_H : reducedGaussNewtonHessian (1 : Matrix (Fin 1) (Fin 1) ℝ) B K_stage Ψ_u J_red =
      !![(4 : ℝ), 0; 0, 1] := by
    rw [reducedGaussNewtonHessian_def, Fin.sum_univ_one]
    have hK : K_stage 0 = {0, 1} := by ext k; fin_cases k <;> simp [K_stage]
    rw [hK, Finset.sum_pair (by decide), hgram]; ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_one, J_red]
  have hdopt : covDOptimality C_prior (laplacePostCov C_prior
        (surrogateFullGaussNewtonHessian 1 C_prior B K_stage Ψ_u Ψ_m J_red)) =
      (1 / 2 : ℝ) * Real.log 10 := by
    rw [covDOptimality_surrogateFull_eq_log_det_reduced hC_pd
      (isActiveSubspaceBasis_iff.mp has_basis).1, hred_H]
    have hdet10 : (1 + !![(4 : ℝ), 0; 0, 1]).det = 10 := by rw [Matrix.det_fin_two]; norm_num
    rw [hdet10]
  have hwin : policyWinRatePct 3 ![1, 2, 4, 0] = 75 := by
    rw [policyWinRatePct_def]
    have hcard : (Finset.univ.filter (fun j : Fin 4 ↦ (![1, 2, 4, 0] : Fin 4 → ℝ) j < 3)).card =
        3 := by
      have heq : Finset.univ.filter (fun j : Fin 4 ↦ (![1, 2, 4, 0] : Fin 4 → ℝ) j < 3) =
          {0, 1, 3} := by ext j; fin_cases j <;> norm_num
      rw [heq]; decide
    norm_num [hcard]
  exact ⟨hC_pd, has_basis, hpca,
    map_asProject_multivariateGaussian hC_pd (isActiveSubspaceBasis_iff.mp has_basis).1
      ![1, -1, 2],
    net.contDiff_one_latentJacobianRep_tanh_elu zero_lt_one (Fin.last 2), hred_H, hdopt, hwin⟩
end BenchmarkSurrogateLano

end Papers.arxiv_2601_05868
