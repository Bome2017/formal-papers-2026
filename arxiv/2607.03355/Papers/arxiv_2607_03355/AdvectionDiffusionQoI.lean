module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sonia Reilly, Georg Stadler, "Amortized
   low-rank approximation for hyperparameter marginalization in PDE-governed Bayesian inverse
   problems", arXiv:2607.03355, https://arxiv.org/abs/2607.03355v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2607_03355.AmortizedPreconditioning

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Moments.CovarianceBilin

/-!
# Advection–Diffusion Initial-Condition Inference, Linear QoI Marginals, and Non-Vacuity

This module completes the formalization of Sonia Reilly and Georg Stadler, *Amortized low-rank
approximation for hyperparameter marginalization in PDE-governed Bayesian inverse problems*
(`arXiv:2607.03355v1`) under standard Lean axioms, covering the negative-log marginal error
decomposition, the discretized advection–diffusion initial-condition inverse problem and linear
quantity-of-interest (QoI) marginalization of Section 5, a concrete 3-node finite-element +
continuous uniform-hyperprior intended-domain witness, and a hypothesis-sharpness counterexample
for the reference-prior Loewner condition.

## Main declarations

* `Papers.arxiv_2607_03355.cholesky_gevp_mulVec_iff`,
  `Papers.arxiv_2607_03355.negLogHyperparamMarginal`,
  `Papers.arxiv_2607_03355.negLogHyperparamMarginal_sub_approx_eq`: single-vector Cholesky GEVP
  reduction and exact decomposition of the error in `-log π(θ | y)` into
  `totalMarginalError = e_1 + e_2`.
* `Papers.arxiv_2607_03355.advectionDiffusionStepMatrix`,
  `Papers.arxiv_2607_03355.isUnit_det_advectionDiffusionStepMatrix`,
  `Papers.arxiv_2607_03355.advectionDiffusionState`,
  `Papers.arxiv_2607_03355.advectionDiffusionForwardMatrix`: backward-Euler finite-element
  advection–diffusion step operator, coercivity and nonsingularity for skew-symmetric or
  stabilized non-symmetric advection, exact implicit time-stepping recurrence, and linear
  `θ`-independent spatiotemporal parameter-to-observable matrix.
* `Papers.arxiv_2607_03355.massLinearQoI`,
  `Papers.arxiv_2607_03355.map_multivariateGaussian_innerSL`,
  `Papers.arxiv_2607_03355.map_multivariateGaussian_massLinearQoI`,
  `Papers.arxiv_2607_03355.qoiMarginal_eq_bind`,
  `Papers.arxiv_2607_03355.map_quadraturePosteriorMixture_massLinearQoI`: linear QoI pushforward
  of Gaussian conditional posteriors to `ProbabilityTheory.gaussianReal`, measure-theoretic QoI
  marginalization, and finite Gaussian-mixture quadrature on `ℝ`.
* `Papers.arxiv_2607_03355.feMass3`, `Papers.arxiv_2607_03355.feStiffness3`,
  `Papers.arxiv_2607_03355.feAdvection3`, `Papers.arxiv_2607_03355.uniformBoxHyperprior`,
  `Papers.arxiv_2607_03355.advectionDiffusion_matern_intended_domain_nonvacuous`,
  `Papers.arxiv_2607_03355.wp_logDetError_bound_false_without_domination`: concrete tridiagonal
  P1 finite-element + non-symmetric advection–diffusion + continuous 3D uniform-hyperprior witness
  and sharpness counterexample when `R_hatᵀ * R_hat ≤ Rᵀ * R` is omitted.

## Source correspondence

* Section 2.4 (`latent.tex`, lines 242–252): `cholesky_gevp_mulVec_iff`.
* Section 3 & 3.1 (`latent.tex`, lines 282–309, `eq:pi(theta|y)`, `eq:e1`, `eq:e2`):
  `negLogHyperparamMarginal`, `negLogHyperparamMarginal_sub_approx_eq`.
* Section 5 (`latent.tex`, lines 680–778, 1030–1040, `sec:adv_diff`, `eq:adv-diff`):
  `advectionDiffusionStepMatrix`, `isUnit_det_advectionDiffusionStepMatrix`,
  `advectionDiffusionState`, `advectionDiffusionState_succ_step`,
  `advectionDiffusionForwardMatrix`, `infoVector_zero_priorMean_isotropicNoise`,
  `uniformBoxHyperprior`, `advectionDiffusion_matern_intended_domain_nonvacuous`.
* Section 5.1.2 (`latent.tex`, lines 944–954, `sec:QoI`): `massLinearQoI`,
  `map_multivariateGaussian_innerSL`, `map_multivariateGaussian_massLinearQoI`,
  `qoiMarginal_eq_bind`, `qoiMarginal_real_apply`, `map_quadraturePosteriorMixture_massLinearQoI`.
* Section 4.1 (`latent.tex`, lines 463–483, 564–568, `eq:R-cond`, `eq:wk_precon_error`):
  `wp_logDetError_bound_false_without_domination`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Real WithLp
open scoped ENNReal NNReal RealInnerProductSpace BigOperators MatrixOrder

namespace Papers.arxiv_2607_03355

/-! ### Single-Vector Cholesky GEVP and Negative-Log Hyperparameter Marginal Error -/

/-- Single-eigenvector Cholesky reduction of `H *ᵥ x = lam • (B *ᵥ x)` with `B = L * Lᵀ` and
`y = Lᵀ *ᵥ x` to the standard symmetric eigenvalue equation `(L⁻¹ * H * (L⁻¹)ᵀ) *ᵥ y = lam • y`. -/
theorem cholesky_gevp_mulVec_iff {n : ℕ} {H B L : Matrix (Fin n) (Fin n) ℝ}
    (hL : IsUnit L.det) (hB : B = L * Lᵀ) {x y : Fin n → ℝ} (hy : y = Lᵀ *ᵥ x) (lam : ℝ) :
    H *ᵥ x = lam • (B *ᵥ x) ↔ (L⁻¹ * H * (L⁻¹)ᵀ) *ᵥ y = lam • y := by
  have hLinvT_LT : (L⁻¹)ᵀ * Lᵀ = 1 := by
    rw [← transpose_mul, Matrix.mul_nonsing_inv L hL, transpose_one]
  have hprod : (L⁻¹ * H * (L⁻¹)ᵀ) *ᵥ y = L⁻¹ *ᵥ (H *ᵥ x) := by
    rw [hy, mulVec_mulVec, Matrix.mul_assoc (L⁻¹ * H) (L⁻¹)ᵀ Lᵀ, hLinvT_LT,
      Matrix.mul_one, ← mulVec_mulVec]
  rw [hprod, hB, hy]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [h, mulVec_smul, mulVec_mulVec,
      ← Matrix.mul_assoc L⁻¹ L Lᵀ, Matrix.nonsing_inv_mul L hL, Matrix.one_mul]
  · calc
      H *ᵥ x = L *ᵥ (L⁻¹ *ᵥ (H *ᵥ x)) := by
        rw [mulVec_mulVec, Matrix.mul_nonsing_inv L hL, one_mulVec]
      _ = lam • ((L * Lᵀ) *ᵥ x) := by rw [h, mulVec_smul, mulVec_mulVec]

/-- Negative logarithm (up to the parameter-independent additive constant `(q / 2) log (2 π)`) of
the unnormalized hyperparameter marginal expression
`((|Q_pr| |Q_ε|) / |Q_post|)^{1/2}` times
`exp(-1/2 [‖y‖²_{Q_ε} + ‖μ_pr‖²_{M Q_pr} - ‖μ_post‖²_{M Q_post}]) π(θ)`. -/
def negLogHyperparamMarginal {n q : ℕ} (M Q_pr : Matrix (Fin n) (Fin n) ℝ)
    (μ_pr : Fin n → ℝ) (Q_ε : Matrix (Fin q) (Fin q) ℝ) (y : Fin q → ℝ)
    (Q_post : Matrix (Fin n) (Fin n) ℝ) (μ_post : Fin n → ℝ) (π_θ : ℝ) : ℝ :=
  -(1 / 2) * Real.log ((Q_pr.det * Q_ε.det) / Q_post.det) +
    (1 / 2) * (weightedQuadNormSq Q_ε y + weightedQuadNormSq (M * Q_pr) μ_pr -
      weightedQuadNormSq (M * Q_post) μ_post) - Real.log π_θ

/-- Explicit definition of `negLogHyperparamMarginal`. -/
theorem negLogHyperparamMarginal_def {n q : ℕ} (M Q_pr : Matrix (Fin n) (Fin n) ℝ)
    (μ_pr : Fin n → ℝ) (Q_ε : Matrix (Fin q) (Fin q) ℝ) (y : Fin q → ℝ)
    (Q_post : Matrix (Fin n) (Fin n) ℝ) (μ_post : Fin n → ℝ) (π_θ : ℝ) :
    negLogHyperparamMarginal M Q_pr μ_pr Q_ε y Q_post μ_post π_θ =
      -(1 / 2) * Real.log ((Q_pr.det * Q_ε.det) / Q_post.det) +
        (1 / 2) * (weightedQuadNormSq Q_ε y + weightedQuadNormSq (M * Q_pr) μ_pr -
          weightedQuadNormSq (M * Q_post) μ_post) - Real.log π_θ := by rfl

/-- Exact decomposition of the error in `-log π(θ | y)` when substituting an approximate posterior
precision `Q_post_r` and mean `μ_post_r` into `negLogHyperparamMarginal`: all `Q_pr`, `Q_ε`, `y`,
`μ_pr`, and `π_θ` terms cancel, leaving `totalMarginalError = e_1 + e_2`. -/
theorem negLogHyperparamMarginal_sub_approx_eq {n q : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) {Q_pr Q_post Q_post_r : Matrix (Fin n) (Fin n) ℝ}
    {Q_ε : Matrix (Fin q) (Fin q) ℝ}
    (hpr : 0 < Q_pr.det) (heps : 0 < Q_ε.det) (hpost : 0 < Q_post.det)
    (hpost_r : 0 < Q_post_r.det)
    (μ_pr : Fin n → ℝ) (y : Fin q → ℝ) (μ_post μ_post_r : Fin n → ℝ) (π_θ : ℝ) :
    negLogHyperparamMarginal M Q_pr μ_pr Q_ε y Q_post μ_post π_θ -
        negLogHyperparamMarginal M Q_pr μ_pr Q_ε y Q_post_r μ_post_r π_θ =
      totalMarginalError M Q_post μ_post Q_post_r μ_post_r := by
  have hnum : Q_pr.det * Q_ε.det ≠ 0 := (mul_pos hpr heps).ne'
  rw [negLogHyperparamMarginal_def, negLogHyperparamMarginal_def,
    totalMarginalError_def, logDetError_def, meanQuadError_def,
    Real.log_div hnum hpost.ne', Real.log_div hnum hpost_r.ne',
    Real.log_div hpost.ne' hpost_r.ne']
  ring

/-! ### Section 5: Discretized Backward-Euler Advection–Diffusion Forward Operator -/

/-- Implicit backward-Euler finite-element step matrix `M_u + dt • (κ • K_diff + C_adv)` for the
advection–diffusion PDE `u_t - κ Δ u + v · ∇ u = 0` with homogeneous Neumann boundary conditions,
state mass matrix `M_u`, diffusion stiffness matrix `K_diff`, advection matrix `C_adv`, time step
`dt`, and diffusivity `κ`. -/
def advectionDiffusionStepMatrix {n_u : ℕ}
    (M_u K_diff C_adv : Matrix (Fin n_u) (Fin n_u) ℝ) (dt κ : ℝ) :
    Matrix (Fin n_u) (Fin n_u) ℝ :=
  M_u + dt • (κ • K_diff + C_adv)

/-- Explicit definition of `advectionDiffusionStepMatrix`. -/
theorem advectionDiffusionStepMatrix_def {n_u : ℕ}
    (M_u K_diff C_adv : Matrix (Fin n_u) (Fin n_u) ℝ) (dt κ : ℝ) :
    advectionDiffusionStepMatrix M_u K_diff C_adv dt κ =
      M_u + dt • (κ • K_diff + C_adv) := by rfl

/-- Vanishing of the advection quadratic form `x ⬝ᵥ (C_adv *ᵥ x) = 0` whenever `C_adv` is
skew-symmetric (`C_advᵀ = -C_adv`), as arises from Galerkin discretization of `v · ∇ u` for a
divergence-free velocity field `v` with no-penetration/no-slip boundary conditions. -/
theorem dotProduct_mulVec_eq_zero_of_skewSymm {n_u : ℕ}
    {C_adv : Matrix (Fin n_u) (Fin n_u) ℝ} (hSkew : C_advᵀ = -C_adv) (x : Fin n_u → ℝ) :
    x ⬝ᵥ (C_adv *ᵥ x) = 0 := by
  have h : x ⬝ᵥ (C_adv *ᵥ x) = -(x ⬝ᵥ (C_adv *ᵥ x)) := by
    calc
      x ⬝ᵥ (C_adv *ᵥ x) = (C_advᵀ *ᵥ x) ⬝ᵥ x := by
        rw [dotProduct_mulVec, ← mulVec_transpose]
      _ = -(x ⬝ᵥ (C_adv *ᵥ x)) := by rw [hSkew, neg_mulVec, neg_dotProduct, dotProduct_comm]
  linarith

/-- Nonnegativity of `x ⬝ᵥ (C_adv *ᵥ x)` whenever the symmetric part `C_adv + C_advᵀ` is positive
semidefinite (covering both skew-symmetric advection and Galerkin least-squares stabilization). -/
theorem dotProduct_mulVec_nonneg_of_symmPart_posSemidef {n_u : ℕ}
    {C_adv : Matrix (Fin n_u) (Fin n_u) ℝ} (hSymmPart : (C_adv + C_advᵀ).PosSemidef)
    (x : Fin n_u → ℝ) :
    0 ≤ x ⬝ᵥ (C_adv *ᵥ x) := by
  have h0 : 0 ≤ x ⬝ᵥ ((C_adv + C_advᵀ) *ᵥ x) := hSymmPart.dotProduct_mulVec_nonneg x
  have htr : x ⬝ᵥ (C_advᵀ *ᵥ x) = x ⬝ᵥ (C_adv *ᵥ x) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, dotProduct_comm]
  rw [add_mulVec, dotProduct_add, htr] at h0
  linarith

/-- Coercivity of `advectionDiffusionStepMatrix` in the Euclidean quadratic form: when `K_diff` is
positive semidefinite, `0 ≤ x ⬝ᵥ (C_adv *ᵥ x)`, `0 ≤ dt`, and `0 ≤ κ`, the step operator dominates
the state mass matrix `M_u`. -/
theorem advectionDiffusionStepMatrix_coercive {n_u : ℕ}
    (M_u : Matrix (Fin n_u) (Fin n_u) ℝ)
    {K_diff C_adv : Matrix (Fin n_u) (Fin n_u) ℝ} (hK : K_diff.PosSemidef)
    (hC : ∀ x, 0 ≤ x ⬝ᵥ (C_adv *ᵥ x)) {dt κ : ℝ} (hdt : 0 ≤ dt) (hκ : 0 ≤ κ)
    (x : Fin n_u → ℝ) :
    x ⬝ᵥ (M_u *ᵥ x) ≤ x ⬝ᵥ (advectionDiffusionStepMatrix M_u K_diff C_adv dt κ *ᵥ x) := by
  rw [advectionDiffusionStepMatrix_def, add_mulVec, smul_mulVec, add_mulVec, smul_mulVec,
    dotProduct_add, dotProduct_smul, dotProduct_add, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hKx : 0 ≤ x ⬝ᵥ (K_diff *ᵥ x) := hK.dotProduct_mulVec_nonneg x
  have hCx : 0 ≤ x ⬝ᵥ (C_adv *ᵥ x) := hC x
  have hextra : 0 ≤ dt * (κ * (x ⬝ᵥ (K_diff *ᵥ x)) + x ⬝ᵥ (C_adv *ᵥ x)) :=
    mul_nonneg hdt (add_nonneg (mul_nonneg hκ hKx) hCx)
  linarith

/-- Unconditional nonsingularity of the implicit backward-Euler advection–diffusion step matrix
`M_u + dt • (κ • K_diff + C_adv)` whenever `M_u` is positive definite, `K_diff` is positive
semidefinite, `C_adv` is accretive (`0 ≤ x ⬝ᵥ (C_adv *ᵥ x)`), `0 ≤ dt`, and `0 ≤ κ`, even when
`C_adv` is non-symmetric. -/
theorem isUnit_det_advectionDiffusionStepMatrix {n_u : ℕ}
    {M_u K_diff C_adv : Matrix (Fin n_u) (Fin n_u) ℝ}
    (hM_u : M_u.PosDef) (hK : K_diff.PosSemidef)
    (hC : ∀ x, 0 ≤ x ⬝ᵥ (C_adv *ᵥ x)) {dt κ : ℝ} (hdt : 0 ≤ dt) (hκ : 0 ≤ κ) :
    IsUnit (advectionDiffusionStepMatrix M_u K_diff C_adv dt κ).det := by
  rw [isUnit_iff_ne_zero]
  intro hdet0
  obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have hpos : 0 < v ⬝ᵥ (M_u *ᵥ v) := hM_u.dotProduct_mulVec_pos hv_ne
  have hle := advectionDiffusionStepMatrix_coercive M_u hK hC hdt hκ v
  rw [hv_eq, dotProduct_zero] at hle
  linarith

/-- Discrete advection–diffusion state vector `u_k` at backward-Euler step `k : ℕ` generated from
initial-condition parameter `m : Fin n → ℝ` via initial-condition projection `P_init`. -/
def advectionDiffusionState {n n_u : ℕ}
    (M_u K_diff C_adv : Matrix (Fin n_u) (Fin n_u) ℝ)
    (P_init : Matrix (Fin n_u) (Fin n) ℝ) (dt κ : ℝ) (m : Fin n → ℝ) (k : ℕ) :
    Fin n_u → ℝ :=
  (((advectionDiffusionStepMatrix M_u K_diff C_adv dt κ)⁻¹ * M_u) ^ k) *ᵥ (P_init *ᵥ m)

/-- Explicit definition of `advectionDiffusionState`. -/
theorem advectionDiffusionState_def {n n_u : ℕ}
    (M_u K_diff C_adv : Matrix (Fin n_u) (Fin n_u) ℝ)
    (P_init : Matrix (Fin n_u) (Fin n) ℝ) (dt κ : ℝ) (m : Fin n → ℝ) (k : ℕ) :
    advectionDiffusionState M_u K_diff C_adv P_init dt κ m k =
      (((advectionDiffusionStepMatrix M_u K_diff C_adv dt κ)⁻¹ * M_u) ^ k) *ᵥ (P_init *ᵥ m) := by
  rfl

/-- Initial condition `u_0 = P_init *ᵥ m` at time step `k = 0`. -/
@[simp, grind =]
theorem advectionDiffusionState_zero {n n_u : ℕ}
    (M_u K_diff C_adv : Matrix (Fin n_u) (Fin n_u) ℝ)
    (P_init : Matrix (Fin n_u) (Fin n) ℝ) (dt κ : ℝ) (m : Fin n → ℝ) :
    advectionDiffusionState M_u K_diff C_adv P_init dt κ m 0 = P_init *ᵥ m := by
  rw [advectionDiffusionState_def, pow_zero, one_mulVec]

/-- Exact implicit backward-Euler PDE recurrence satisfied at every step `k`:
`(M_u + dt • (κ • K_diff + C_adv)) *ᵥ u_{k+1} = M_u *ᵥ u_k`. -/
theorem advectionDiffusionState_succ_step {n n_u : ℕ}
    {M_u K_diff C_adv : Matrix (Fin n_u) (Fin n_u) ℝ}
    {dt κ : ℝ} (hStep : IsUnit (advectionDiffusionStepMatrix M_u K_diff C_adv dt κ).det)
    (P_init : Matrix (Fin n_u) (Fin n) ℝ) (m : Fin n → ℝ) (k : ℕ) :
    advectionDiffusionStepMatrix M_u K_diff C_adv dt κ *ᵥ
        advectionDiffusionState M_u K_diff C_adv P_init dt κ m (k + 1) =
      M_u *ᵥ advectionDiffusionState M_u K_diff C_adv P_init dt κ m k := by
  let S := advectionDiffusionStepMatrix M_u K_diff C_adv dt κ
  rw [advectionDiffusionState_def, advectionDiffusionState_def, pow_succ',
    mulVec_mulVec, ← Matrix.mul_assoc S (S⁻¹ * M_u), ← Matrix.mul_assoc S S⁻¹ M_u,
    Matrix.mul_nonsing_inv S hStep, Matrix.one_mul, ← mulVec_mulVec]

/-- Linear parameter-to-observable matrix `A : Matrix (Fin q) (Fin n) ℝ` mapping discretized
initial-condition parameters `m` to spatiotemporal observations `y_i = obsRow_i ⬝ᵥ u_{obsStep_i}`
across `q` space-time sensors `(x_i, t_i)`. -/
def advectionDiffusionForwardMatrix {n n_u q : ℕ}
    (M_u K_diff C_adv : Matrix (Fin n_u) (Fin n_u) ℝ)
    (P_init : Matrix (Fin n_u) (Fin n) ℝ) (dt κ : ℝ)
    (obsStep : Fin q → ℕ) (obsRow : Fin q → Fin n_u → ℝ) :
    Matrix (Fin q) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    ((obsRow i) ᵥ*
      ((((advectionDiffusionStepMatrix M_u K_diff C_adv dt κ)⁻¹ * M_u) ^ (obsStep i)) * P_init)) j

/-- Explicit definition of `advectionDiffusionForwardMatrix`. -/
theorem advectionDiffusionForwardMatrix_def {n n_u q : ℕ}
    (M_u K_diff C_adv : Matrix (Fin n_u) (Fin n_u) ℝ)
    (P_init : Matrix (Fin n_u) (Fin n) ℝ) (dt κ : ℝ)
    (obsStep : Fin q → ℕ) (obsRow : Fin q → Fin n_u → ℝ) :
    advectionDiffusionForwardMatrix M_u K_diff C_adv P_init dt κ obsStep obsRow =
      Matrix.of fun i j ↦
        ((obsRow i) ᵥ*
          ((((advectionDiffusionStepMatrix M_u K_diff C_adv dt κ)⁻¹ * M_u) ^ (obsStep i)) *
            P_init)) j := by rfl

/-- Exact sensor evaluation identity: `(A *ᵥ m) i` equals the `i`-th spatial observation functional
applied to the backward-Euler PDE solution `advectionDiffusionState` at step `obsStep i`. -/
@[simp, grind =]
theorem advectionDiffusionForwardMatrix_mulVec_apply {n n_u q : ℕ}
    (M_u K_diff C_adv : Matrix (Fin n_u) (Fin n_u) ℝ)
    (P_init : Matrix (Fin n_u) (Fin n) ℝ) (dt κ : ℝ)
    (obsStep : Fin q → ℕ) (obsRow : Fin q → Fin n_u → ℝ) (m : Fin n → ℝ) (i : Fin q) :
    (advectionDiffusionForwardMatrix M_u K_diff C_adv P_init dt κ obsStep obsRow *ᵥ m) i =
      obsRow i ⬝ᵥ advectionDiffusionState M_u K_diff C_adv P_init dt κ m (obsStep i) := by
  rw [advectionDiffusionForwardMatrix_def, advectionDiffusionState_def]
  change ((obsRow i) ᵥ*
      ((((advectionDiffusionStepMatrix M_u K_diff C_adv dt κ)⁻¹ * M_u) ^ (obsStep i)) * P_init)) ⬝ᵥ
    m = _
  rw [← dotProduct_mulVec, ← mulVec_mulVec]

/-- Zero-prior-mean and isotropic-noise (`Q_ε = (1 / σ^2) • 1`) specialization of `infoVector` in
the advection–diffusion inverse problem: the `Q_pr μ_pr` term vanishes identically, leaving
`g = (1 / σ^2) • (A^♯ *ᵥ y)`. -/
@[simp, grind =]
theorem infoVector_zero_priorMean_isotropicNoise {n q : ℕ}
    (M Q_pr : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin q) (Fin n) ℝ)
    (σ : ℝ) (y : Fin q → ℝ) :
    infoVector M Q_pr 0 A (scaledNoisePrecision σ 1) y =
      (1 / σ ^ 2) • (sharpAdjoint M A *ᵥ y) := by
  rw [infoVector_def, mulVec_zero, zero_add, scaledNoisePrecision_def,
    smul_mulVec, one_mulVec, mulVec_smul]

/-! ### Section 5.1.2: Linear Quantity of Interest (QoI) Marginal and Quadrature -/

/-- Exact 1D Gaussian pushforward of `multivariateGaussian μ S` (`S.PosSemidef`) under the
continuous linear functional `innerSL ℝ w`: the law of `⟪w, m⟫` is
`ProbabilityTheory.gaussianReal ⟪w, μ⟫ (wᵀ S w).toNNReal`. -/
theorem map_multivariateGaussian_innerSL {n : ℕ}
    (μ w : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) :
    (multivariateGaussian μ S).map (innerSL ℝ w) =
      ProbabilityTheory.gaussianReal ⟪w, μ⟫ (w.ofLp ⬝ᵥ (S *ᵥ w.ofLp)).toNNReal := by
  rw [IsGaussian.map_eq_gaussianReal (innerSL ℝ w)]
  have hmean : (multivariateGaussian μ S)[innerSL ℝ w] = ⟪w, μ⟫ := by
    rw [IsGaussian.integral_dual, integral_id_multivariateGaussian, innerSL_apply_apply]
  have hfun : (⇑(innerSL ℝ w) : EuclideanSpace ℝ (Fin n) → ℝ) = fun u ↦ ⟪w, u⟫ := by
    ext u; exact innerSL_apply_apply ℝ w u
  have hvar : Var[innerSL ℝ w; multivariateGaussian μ S] = w.ofLp ⬝ᵥ (S *ᵥ w.ofLp) := by
    rw [hfun, ← covarianceBilin_self IsGaussian.memLp_two_id w,
      covarianceBilin_multivariateGaussian hS w w]
  rw [hmean, hvar]

/-- Mass-weighted continuous linear quantity-of-interest functional
`q(m) = ⟨c, m⟩_M = c ⬝ᵥ (M *ᵥ m)` on `EuclideanSpace ℝ (Fin n)` (e.g., spatial subdomain average of
a finite-element field). -/
def massLinearQoI {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) :
    StrongDual ℝ (EuclideanSpace ℝ (Fin n)) :=
  innerSL ℝ (WithLp.toLp 2 (Mᵀ *ᵥ c))

/-- Explicit definition of `massLinearQoI`. -/
theorem massLinearQoI_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) :
    massLinearQoI M c = innerSL ℝ (WithLp.toLp 2 (Mᵀ *ᵥ c)) := by rfl

/-- Pointwise evaluation `massLinearQoI M c m = massInner M c m.ofLp`. -/
@[simp, grind =]
theorem massLinearQoI_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ)
    (m : EuclideanSpace ℝ (Fin n)) :
    massLinearQoI M c m = massInner M c m.ofLp := by
  rw [massLinearQoI_def, innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  change m.ofLp ⬝ᵥ (Mᵀ *ᵥ c) = massInner M c m.ofLp
  rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, dotProduct_comm, massInner_apply]

/-- Discretization-invariant 1D Gaussian pushforward of the conditional posterior
`multivariateGaussian μ_post (M * Q_post)⁻¹` through `massLinearQoI M c`: the conditional QoI law
`π(q | θ, y)` is `gaussianReal (⟨c, μ_post⟩_M) (⟨c, Q_post⁻¹ c⟩_M).toNNReal`. -/
theorem map_multivariateGaussian_massLinearQoI {n : ℕ}
    {M Q_post : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) (hMQ : (M * Q_post).PosDef)
    (μ_post : EuclideanSpace ℝ (Fin n)) (c : Fin n → ℝ) :
    (multivariateGaussian μ_post (M * Q_post)⁻¹).map (massLinearQoI M c) =
      ProbabilityTheory.gaussianReal (massInner M c μ_post.ofLp)
        (massInner M c (Q_post⁻¹ *ᵥ c)).toNNReal := by
  rw [massLinearQoI_def, map_multivariateGaussian_innerSL μ_post _ hMQ.inv.posSemidef]
  have hmean : ⟪WithLp.toLp 2 (Mᵀ *ᵥ c), μ_post⟫ = massInner M c μ_post.ofLp := by
    rw [← innerSL_apply_apply ℝ, ← massLinearQoI_def, massLinearQoI_apply]
  have hMt : Mᵀ = M := by simpa [conjTranspose_eq_transpose_of_trivial] using hM.isHermitian.eq
  have hQu : IsUnit Q_post.det := by
    have hp : 0 < M.det * Q_post.det := by rw [← det_mul]; exact hMQ.det_pos
    exact isUnit_iff_ne_zero.mpr (pos_of_mul_pos_right hp hM.det_pos.le).ne'
  have hMQ_inv_mul : (M * Q_post)⁻¹ * M = Q_post⁻¹ := by
    have hMQu : IsUnit (M * Q_post).det := isUnit_iff_ne_zero.mpr hMQ.det_pos.ne'
    calc
      (M * Q_post)⁻¹ * M = (M * Q_post)⁻¹ * (M * (Q_post * Q_post⁻¹)) := by
        rw [Matrix.mul_nonsing_inv Q_post hQu, Matrix.mul_one]
      _ = ((M * Q_post)⁻¹ * (M * Q_post)) * Q_post⁻¹ := by simp only [Matrix.mul_assoc]
      _ = Q_post⁻¹ := by rw [Matrix.nonsing_inv_mul _ hMQu, Matrix.one_mul]
  have hvar : (Mᵀ *ᵥ c) ⬝ᵥ ((M * Q_post)⁻¹ *ᵥ (Mᵀ *ᵥ c)) = massInner M c (Q_post⁻¹ *ᵥ c) := by
    rw [hMt, mulVec_mulVec, hMQ_inv_mul, dotProduct_comm, dotProduct_mulVec,
      ← mulVec_transpose, hMt, dotProduct_comm, massInner_apply]
  rw [hmean]
  simp only [hvar]

/-- Hierarchical QoI marginalization identity on a separable Banach/Hilbert parameter space `X`:
pushing `paramMarginalPosteriorKernel π_θ κ_pr κ_lik y` forward through a continuous linear QoI
functional `L : X →L[ℝ] ℝ` integrates the conditional QoI posterior laws `(κ_post(θ, y)).map L`
against the hyperparameter posterior `hyperparamPosteriorKernel π_θ κ_pr κ_lik y`. -/
theorem qoiMarginal_eq_bind {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [TopologicalSpace.SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    {k q : ℕ}
    (π_θ : Measure (EuclideanSpace ℝ (Fin k)))
    (κ_pr : Kernel (EuclideanSpace ℝ (Fin k)) X)
    (κ_lik : Kernel (EuclideanSpace ℝ (Fin k) × X) (EuclideanSpace ℝ (Fin q)))
    [IsFiniteMeasure π_θ] [IsFiniteKernel κ_pr] [IsFiniteKernel κ_lik]
    (L : X →L[ℝ] ℝ) (y : EuclideanSpace ℝ (Fin q)) :
    (paramMarginalPosteriorKernel π_θ κ_pr κ_lik y).map L =
      (hyperparamPosteriorKernel π_θ κ_pr κ_lik y).bind
        (fun θ ↦ (condParamPosteriorKernel π_θ κ_pr κ_lik (θ, y)).map L) := by
  have hm : Measurable (fun θ ↦ condParamPosteriorKernel π_θ κ_pr κ_lik (θ, y)) := by fun_prop
  rw [paramMarginalPosteriorKernel_eq_bind,
    Measure.map_bind hm.aemeasurable L.continuous.measurable.aemeasurable]

/-- Real-valued Bochner-integral form of QoI marginalization
(`P(q ∈ B | y) = ∫ P(q ∈ B | θ, y) dP(θ | y)`) for any measurable subset `B ⊆ ℝ`. -/
theorem qoiMarginal_real_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [TopologicalSpace.SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    {k q : ℕ}
    (π_θ : Measure (EuclideanSpace ℝ (Fin k)))
    (κ_pr : Kernel (EuclideanSpace ℝ (Fin k)) X)
    (κ_lik : Kernel (EuclideanSpace ℝ (Fin k) × X) (EuclideanSpace ℝ (Fin q)))
    [IsFiniteMeasure π_θ] [IsFiniteKernel κ_pr] [IsFiniteKernel κ_lik]
    (L : X →L[ℝ] ℝ) (y : EuclideanSpace ℝ (Fin q)) {B : Set ℝ} (hB : MeasurableSet B) :
    ((paramMarginalPosteriorKernel π_θ κ_pr κ_lik y).map L).real B =
      ∫ θ, ((condParamPosteriorKernel π_θ κ_pr κ_lik (θ, y)).map L).real B
        ∂(hyperparamPosteriorKernel π_θ κ_pr κ_lik y) := by
  have hpre : MeasurableSet (L ⁻¹' B) := hB.preimage L.continuous.measurable
  simp only [measureReal_def, Measure.map_apply L.continuous.measurable hB]
  simpa only [measureReal_def] using paramMarginalPosteriorKernel_real_apply π_θ κ_pr κ_lik y hpre

/-- Pushing a finite quadrature mixture of discretized Gaussian conditional posteriors forward
through `massLinearQoI M c` yields an explicit finite mixture of 1D `gaussianReal` distributions on
`ℝ`. -/
theorem map_quadraturePosteriorMixture_massLinearQoI {ι : Type*} [Fintype ι] {k q n : ℕ}
    (κ_post : Kernel (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin q))
      (EuclideanSpace ℝ (Fin n)))
    (θ_nodes : ι → EuclideanSpace ℝ (Fin k)) (w : ι → ℝ) (y : EuclideanSpace ℝ (Fin q))
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    (μ_node : ι → EuclideanSpace ℝ (Fin n)) (Q_node : ι → Matrix (Fin n) (Fin n) ℝ)
    (hMQ : ∀ i, (M * Q_node i).PosDef)
    (hfib : ∀ i, κ_post (θ_nodes i, y) = multivariateGaussian (μ_node i) (M * Q_node i)⁻¹)
    (c : Fin n → ℝ) :
    (quadraturePosteriorMixture κ_post θ_nodes w y).map (massLinearQoI M c) =
      ∑ i, ENNReal.ofReal (w i) •
        ProbabilityTheory.gaussianReal (massInner M c (μ_node i).ofLp)
          (massInner M c ((Q_node i)⁻¹ *ᵥ c)).toNNReal := by
  ext B hB
  have hL : Measurable (massLinearQoI M c) := (massLinearQoI M c).continuous.measurable
  have hrhs :
      (∑ i, ENNReal.ofReal (w i) •
        ProbabilityTheory.gaussianReal (massInner M c (μ_node i).ofLp)
          (massInner M c ((Q_node i)⁻¹ *ᵥ c)).toNNReal) B =
      ∑ i, ENNReal.ofReal (w i) *
        (ProbabilityTheory.gaussianReal (massInner M c (μ_node i).ofLp)
          (massInner M c ((Q_node i)⁻¹ *ᵥ c)).toNNReal) B := by simp
  rw [Measure.map_apply hL hB, quadraturePosteriorMixture_apply_set, hrhs]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hfib i, ← Measure.map_apply hL hB, map_multivariateGaussian_massLinearQoI hM (hMQ i) _ c]

/-! ### Concrete 3-Node P1 Finite-Element + Continuous 3D Hyperprior Non-Vacuity Witness -/

/-- Concrete 3-node (`n = 3`) tridiagonal P1 finite-element mass matrix
`[[2, 1, 0], [1, 4, 1], [0, 1, 2]]` on a uniform two-element interval mesh. -/
def feMass3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦
    match i.val, j.val with
    | 0, 0 => 2 | 0, 1 => 1 | 0, 2 => 0
    | 1, 0 => 1 | 1, 1 => 4 | 1, 2 => 1
    | 2, 0 => 0 | 2, 1 => 1 | _, _ => 2

/-- Concrete 3-node (`n = 3`) Robin-stabilized P1 Laplacian stiffness matrix
`[[2, -1, 0], [-1, 2, -1], [0, -1, 2]]`. -/
def feStiffness3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦
    match i.val, j.val with
    | 0, 0 => 2  | 0, 1 => -1 | 0, 2 => 0
    | 1, 0 => -1 | 1, 1 => 2  | 1, 2 => -1
    | 2, 0 => 0  | 2, 1 => -1 | _, _ => 2

/-- Concrete 3-node (`n = 3`) non-zero skew-symmetric discrete advection matrix
`[[0, 1, 0], [-1, 0, 1], [0, -1, 0]]`. -/
def feAdvection3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦
    match i.val, j.val with
    | 0, 1 => 1  | 1, 0 => -1
    | 1, 2 => 1  | 2, 1 => -1
    | _, _ => 0

/-- Strict positive definiteness of the tridiagonal P1 finite-element mass matrix `feMass3`. -/
theorem feMass3_posDef : feMass3.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [feMass3]
  · have hq : star x ⬝ᵥ (feMass3 *ᵥ x) =
        (x 0) ^ 2 + (x 0 + x 1) ^ 2 + 2 * (x 1) ^ 2 + (x 1 + x 2) ^ 2 + (x 2) ^ 2 := by
      simp [feMass3, Fin.sum_univ_three, dotProduct, mulVec]
      ring
    rw [hq]
    by_contra hle
    have h0 : x 0 = 0 := by
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 0 + x 1),
        sq_nonneg (x 1), sq_nonneg (x 1 + x 2), sq_nonneg (x 2)]
    have h1 : x 1 = 0 := by
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 0 + x 1),
        sq_nonneg (x 1), sq_nonneg (x 1 + x 2), sq_nonneg (x 2)]
    have h2 : x 2 = 0 := by
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 0 + x 1),
        sq_nonneg (x 1), sq_nonneg (x 1 + x 2), sq_nonneg (x 2)]
    apply hx; ext i; fin_cases i <;> assumption

/-- Strict positive definiteness of the Robin-stabilized P1 stiffness matrix `feStiffness3`. -/
theorem feStiffness3_posDef : feStiffness3.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [feStiffness3]
  · have hq : star x ⬝ᵥ (feStiffness3 *ᵥ x) =
        (x 0) ^ 2 + (x 0 - x 1) ^ 2 + (x 1 - x 2) ^ 2 + (x 2) ^ 2 := by
      simp [feStiffness3, Fin.sum_univ_three, dotProduct, mulVec]
      ring
    rw [hq]
    by_contra hle
    have h0 : x 0 = 0 := by
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 0 - x 1),
        sq_nonneg (x 1 - x 2), sq_nonneg (x 2)]
    have h2 : x 2 = 0 := by
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 0 - x 1),
        sq_nonneg (x 1 - x 2), sq_nonneg (x 2)]
    have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0 - x 1)]
    apply hx; ext i; fin_cases i <;> assumption

/-- Skew-symmetry `feAdvection3ᵀ = -feAdvection3` of the discrete advection matrix
`feAdvection3`. -/
theorem feAdvection3_skewSymm : feAdvection3ᵀ = -feAdvection3 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [feAdvection3]

/-- Non-symmetry of `advectionDiffusionStepMatrix feMass3 feStiffness3 feAdvection3 dt κ` whenever
`dt ≠ 0`, witnessing genuine non-self-adjoint advection in the forward PDE operator. -/
theorem not_isSymm_feStep3 {dt : ℝ} (hdt : dt ≠ 0) (κ : ℝ) :
    ¬(advectionDiffusionStepMatrix feMass3 feStiffness3 feAdvection3 dt κ).IsSymm := by
  intro hsym
  have h01 := congrFun₂ hsym.eq 0 1
  simp [advectionDiffusionStepMatrix, feMass3, feStiffness3, feAdvection3] at h01
  exact hdt (by linarith)

/-- Normalized uniform Lebesgue probability measure on an open interval `(a, b) ⊆ ℝ`. -/
def uniformIntervalMeasure (a b : ℝ) : Measure ℝ :=
  (ENNReal.ofReal (b - a))⁻¹ • (volume.restrict (Set.Ioo a b))

private theorem isProbabilityMeasure_uniformIntervalMeasure {a b : ℝ} (hab : a < b) :
    IsProbabilityMeasure (uniformIntervalMeasure a b) where
  measure_univ := by
    have hpos : 0 < b - a := sub_pos.mpr hab
    have hne0 : ENNReal.ofReal (b - a) ≠ 0 := (ENNReal.ofReal_pos.mpr hpos).ne'
    rw [uniformIntervalMeasure, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
      Real.volume_Ioo, ENNReal.inv_mul_cancel hne0 ENNReal.ofReal_ne_top]

private theorem support_uniformIntervalMeasure {a b : ℝ} (hab : a < b) :
    (uniformIntervalMeasure a b).support = Set.Icc a b := by
  have hpos : 0 < b - a := sub_pos.mpr hab
  have hinv_ne : (ENNReal.ofReal (b - a))⁻¹ ≠ 0 :=
    ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top
  rw [uniformIntervalMeasure, Measure.support_smul_measure _ _ hinv_ne,
    Measure.support_restrict_of_isOpen volume isOpen_Ioo, closure_Ioo hab.ne]

/-- Continuous product uniform hyperprior probability measure on the compact hyperparameter box
`∏ j, [lo j, hi j]` in `EuclideanSpace ℝ (Fin k)`. -/
def uniformBoxHyperprior {k : ℕ} (lo hi : Fin k → ℝ) : Measure (EuclideanSpace ℝ (Fin k)) :=
  (Measure.pi fun j ↦ uniformIntervalMeasure (lo j) (hi j)).map
    (EuclideanSpace.equiv (Fin k) ℝ).symm

/-- When `lo j < hi j` for every coordinate `j`, `uniformBoxHyperprior lo hi` is a probability
measure whose topological support is the exact compact box `{θ | ∀ j, θ j ∈ [lo j, hi j]}`. -/
theorem uniformBoxHyperprior_isProb_and_support {k : ℕ} {lo hi : Fin k → ℝ}
    (h : ∀ j, lo j < hi j) :
    IsProbabilityMeasure (uniformBoxHyperprior lo hi) ∧
      (uniformBoxHyperprior lo hi).support =
        {θ : EuclideanSpace ℝ (Fin k) | ∀ j, θ j ∈ Set.Icc (lo j) (hi j)} := by
  let _instProb : ∀ j, IsProbabilityMeasure (uniformIntervalMeasure (lo j) (hi j)) :=
    fun j ↦ isProbabilityMeasure_uniformIntervalMeasure (h j)
  let e : (Fin k → ℝ) ≃ₜ EuclideanSpace ℝ (Fin k) :=
    (EuclideanSpace.equiv (Fin k) ℝ).symm.toHomeomorph
  have hprob : IsProbabilityMeasure (uniformBoxHyperprior lo hi) :=
    (Measure.isProbabilityMeasure_map_iff e.continuous.measurable.aemeasurable).mpr inferInstance
  refine ⟨hprob, ?_⟩
  change ((Measure.pi fun j ↦ uniformIntervalMeasure (lo j) (hi j)).map e).support = _
  rw [Measure.support_map_homeomorph _ e, Measure.support_pi]
  ext θ
  constructor
  · rintro ⟨x, hx, rfl⟩ j
    have hxj : x j ∈ (uniformIntervalMeasure (lo j) (hi j)).support := hx j (Set.mem_univ j)
    rw [support_uniformIntervalMeasure (h j)] at hxj
    exact hxj
  · intro hθ
    refine ⟨(EuclideanSpace.equiv (Fin k) ℝ) θ, fun j _ ↦ ?_, e.apply_symm_apply θ⟩
    dsimp only
    rw [support_uniformIntervalMeasure (h j)]
    exact hθ j

/-- Joint intended-domain non-vacuity theorem on the 3-node (`n = 3`) tridiagonal P1 finite-element
advection–diffusion inverse problem with `q = 2` space-time observations, nontrivial truncation rank
`r = 1 < q = 2 < n = 3`, and the continuous uniform hyperprior on
`[γ_min, γ_max] × [δ_min, δ_max] × [σ_min, σ_max]` (applicable directly to both the 2D box
`[0.0015, 10] × [1, 100] × [0.003, 0.1]` and the 3D box `[0.01, 10] × [1, 100] × [0.003, 0.1]`):
1. `feMass3` and `feStiffness3` are positive definite, while the backward-Euler step operator is
   genuinely non-symmetric yet invertible;
2. `uniformBoxHyperprior` is a probability measure with nonempty continuum support containing the
   lower corner `(γ_min, δ_min, σ_min)` and upper corner `(γ_max, δ_max, σ_max)`;
3. Every `θ` in the hyperprior support simultaneously satisfies the Matérn Loewner domination and
   both `θ`-specific and uniform weakest-prior `e_1` bounds at rank `r = 1`; and
4. At observation rank `r = 2 = q < n = 3`, `wpApproxPrecision` is exact (`e_1 = 0 ∧ e_2 = 0`). -/
theorem advectionDiffusion_matern_intended_domain_nonvacuous
    {γ_min γ_max δ_min δ_max σ_min σ_max dt κ : ℝ}
    (hγ0 : 0 ≤ γ_min) (hγ : γ_min < γ_max)
    (hδ0 : 0 < δ_min) (hδ : δ_min < δ_max)
    (hσ0 : 0 < σ_min) (hσ : σ_min < σ_max)
    (hdt : 0 < dt) (hκ : 0 ≤ κ)
    (obsStep : Fin 2 → ℕ) (obsRow : Fin 2 → Fin 3 → ℝ) (g : Fin 3 → ℝ) :
    let lo : Fin 3 → ℝ := ![γ_min, δ_min, σ_min]
    let hi : Fin 3 → ℝ := ![γ_max, δ_max, σ_max]
    let π_hyp := uniformBoxHyperprior lo hi
    let S_step := advectionDiffusionStepMatrix feMass3 feStiffness3 feAdvection3 dt κ
    let A := advectionDiffusionForwardMatrix feMass3 feStiffness3 feAdvection3 1 dt κ obsStep obsRow
    let P : Matrix (Fin 2) (Fin 2) ℝ := 1
    let R_hat := maternPriorFactor feMass3 feStiffness3 γ_min
    let hPSD_hat := posSemidef_ppUpdateMatrix
      (isUnit_iff_ne_zero.mpr feMass3_posDef.det_pos.ne')
      (isUnit_det_maternPriorFactor feMass3_posDef feStiffness3_posDef.posSemidef hγ0)
      A Matrix.PosSemidef.one
    let V_hat := canonicalEigenbasisMatrix hPSD_hat.isHermitian
    let lam_hat := sortedEigenvalues hPSD_hat.isHermitian
    let tail1 := ((1 : ℕ) : ℝ) * lam_hat ⟨1, by decide⟩ +
      ∑ i ∈ Finset.univ.filter (fun i : Fin 3 ↦ 1 ≤ (i : ℕ)), lam_hat i
    feMass3.PosDef ∧ feStiffness3.PosDef ∧ ¬S_step.IsSymm ∧ IsUnit S_step.det ∧
      IsProbabilityMeasure π_hyp ∧
      WithLp.toLp 2 lo ∈ π_hyp.support ∧ WithLp.toLp 2 hi ∈ π_hyp.support ∧
      (∀ θ ∈ π_hyp.support,
        R_hatᵀ * R_hat ≤ (maternPriorFactor feMass3 feStiffness3 (θ 0))ᵀ *
            maternPriorFactor feMass3 feStiffness3 (θ 0) ∧
        ppLogDetError (maternPriorPrecision feMass3 feStiffness3 (θ 0) (θ 1))
            (ppExactPrecision feMass3 (maternPriorFactor feMass3 feStiffness3 (θ 0)) A P
              (θ 1) (θ 2))
            (wpApproxPrecision feMass3 (maternPriorFactor feMass3 feStiffness3 (θ 0)) R_hat
              (θ 1) (θ 2) 1 V_hat lam_hat) ≤
          (1 / (2 * (θ 2) ^ 2 * (θ 1) ^ 2)) * tail1 ∧
        (1 / (2 * (θ 2) ^ 2 * (θ 1) ^ 2)) * tail1 ≤
          (1 / (2 * σ_min ^ 2 * δ_min ^ 2)) * tail1 ∧
        ppLogDetError (ppPriorPrecision feMass3
              (maternPriorFactor feMass3 feStiffness3 (θ 0)) (θ 1))
            (ppExactPrecision feMass3 (maternPriorFactor feMass3 feStiffness3 (θ 0)) A P
              (θ 1) (θ 2))
            (wpApproxPrecision feMass3 (maternPriorFactor feMass3 feStiffness3 (θ 0)) R_hat
              (θ 1) (θ 2) 2 V_hat lam_hat) = 0 ∧
        ppMeanError feMass3
            (ppExactPrecision feMass3 (maternPriorFactor feMass3 feStiffness3 (θ 0)) A P
              (θ 1) (θ 2))
            (wpApproxPrecision feMass3 (maternPriorFactor feMass3 feStiffness3 (θ 0)) R_hat
              (θ 1) (θ 2) 2 V_hat lam_hat) g = 0) := by
  intro lo hi π_hyp S_step A P R_hat hPSD_hat V_hat lam_hat tail1
  have hbox : ∀ j : Fin 3, lo j < hi j := fun j ↦ by
    fin_cases j <;> simp [lo, hi, hγ, hδ, hσ]
  obtain ⟨hProb, hSupp⟩ := uniformBoxHyperprior_isProb_and_support hbox
  have hlo_mem : WithLp.toLp 2 lo ∈ π_hyp.support := by
    rw [hSupp]; intro j; fin_cases j <;> simp [lo, hi, hγ.le, hδ.le, hσ.le]
  have hhi_mem : WithLp.toLp 2 hi ∈ π_hyp.support := by
    rw [hSupp]; intro j; fin_cases j <;> simp [lo, hi, hγ.le, hδ.le, hσ.le]
  have hC_nonneg : ∀ x, 0 ≤ x ⬝ᵥ (feAdvection3 *ᵥ x) := fun x ↦
    (dotProduct_mulVec_eq_zero_of_skewSymm feAdvection3_skewSymm x).ge
  have hStepUnit : IsUnit S_step.det :=
    isUnit_det_advectionDiffusionStepMatrix feMass3_posDef feStiffness3_posDef.posSemidef
      hC_nonneg hdt.le hκ
  have hEigHat : IsDescendingEigenbasis (ppUpdateMatrix feMass3 R_hat A P) V_hat lam_hat :=
    isDescendingEigenbasis_canonical hPSD_hat.isHermitian
  have hγ_supp : ∀ θ ∈ π_hyp.support, γ_min ≤ θ 0 := fun θ hθ ↦ by
    rw [hSupp] at hθ; exact (hθ 0).1
  have hδ_supp : ∀ θ ∈ π_hyp.support, δ_min ≤ θ 1 := fun θ hθ ↦ by
    rw [hSupp] at hθ; exact (hθ 1).1
  have hσ_supp : ∀ θ ∈ π_hyp.support, σ_min ≤ θ 2 := fun θ hθ ↦ by
    rw [hSupp] at hθ; exact (hθ 2).1
  have hMatern := matern_wp_logDetError_le_on_hyperprior_support π_hyp
    feMass3_posDef feStiffness3_posDef.posSemidef
    (fun θ ↦ θ 0) (fun θ ↦ θ 1) (fun θ ↦ θ 2)
    hγ0 hδ0 hσ0 hγ_supp hδ_supp hσ_supp Matrix.PosSemidef.one (by decide : 1 < 3) hEigHat
  refine ⟨feMass3_posDef, feStiffness3_posDef, not_isSymm_feStep3 hdt.ne' κ, hStepUnit,
    hProb, hlo_mem, hhi_mem, fun θ hθ ↦ ?_⟩
  obtain ⟨hDom, hB1, hB2⟩ := hMatern θ hθ
  have hMu : IsUnit feMass3.det := isUnit_iff_ne_zero.mpr feMass3_posDef.det_pos.ne'
  have hRhat_u : IsUnit R_hat.det :=
    isUnit_det_maternPriorFactor feMass3_posDef feStiffness3_posDef.posSemidef hγ0
  have hR_u : IsUnit (maternPriorFactor feMass3 feStiffness3 (θ 0)).det :=
    isUnit_det_maternPriorFactor feMass3_posDef feStiffness3_posDef.posSemidef
      (hγ0.trans (hγ_supp θ hθ))
  have hδ_ne : θ 1 ≠ 0 := (lt_of_lt_of_le hδ0 (hδ_supp θ hθ)).ne'
  have hσ_ne : θ 2 ≠ 0 := (lt_of_lt_of_le hσ0 (hσ_supp θ hθ)).ne'
  obtain ⟨_, he1_2, he2_2⟩ := wpApproxPrecision_exact_of_obs_le hMu hR_u hRhat_u
    Matrix.PosSemidef.one hδ_ne hσ_ne (le_rfl : 2 ≤ 2) hEigHat g
  exact ⟨hDom, hB1, hB2, he1_2, he2_2⟩

/-! ### Hypothesis-Sharpness Counterexample: Necessity of `R_hatᵀ * R_hat ≤ Rᵀ * R` -/

/-- Hypothesis-sharpness counterexample for the weakest-prior truncation error bound:
on `Fin 2` at rank `r = 1 < 2`, with `M = 1`, `R = 1`, `P = 1`, `δ = 1`, `σ = 1`, `A = diag(2, 4)`,
and overly strong reference prior factor `R_hat = diag(1, 4)` (satisfying every hypothesis of
`wp_logDetError_le` *except* `R_hatᵀ * R_hat ≤ Rᵀ * R`), the reference spectrum swaps mode ordering
to `lam_hat = ![4, 1]` and the weakest-prior log-determinant error `e_1 = (1 / 2) log 17` strictly
exceeds the claimed upper bound `(1 / (2 * σ^2 * δ^2)) * (r * lam_hat 1 + lam_hat 1) = 1`. -/
theorem wp_logDetError_bound_false_without_domination :
    let M : Matrix (Fin 2) (Fin 2) ℝ := 1
    let R : Matrix (Fin 2) (Fin 2) ℝ := 1
    let R_hat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 4]
    let P : Matrix (Fin 2) (Fin 2) ℝ := 1
    let V_hat : Matrix (Fin 2) (Fin 2) ℝ := 1
    let lam_hat : Fin 2 → ℝ := ![4, 1]
    IsUnit M.det ∧ IsUnit R.det ∧ IsUnit R_hat.det ∧ P.PosDef ∧
      IsDescendingEigenbasis (ppUpdateMatrix M R_hat A P) V_hat lam_hat ∧
      ¬(R_hatᵀ * R_hat ≤ Rᵀ * R) ∧
      (1 / (2 * (1 : ℝ) ^ 2 * (1 : ℝ) ^ 2)) *
          ((1 : ℝ) * lam_hat ⟨1, by decide⟩ +
            ∑ i ∈ Finset.univ.filter (fun i : Fin 2 ↦ 1 ≤ (i : ℕ)), lam_hat i) <
        ppLogDetError (ppPriorPrecision M R 1) (ppExactPrecision M R A P 1 1)
          (wpApproxPrecision M R R_hat 1 1 1 V_hat lam_hat) := by
  intro M R R_hat A P V_hat lam_hat
  have hMu : IsUnit M.det := by simp [M]
  have hRu : IsUnit R.det := by simp [R]
  have hRhat_det : R_hat.det = 4 := by simp [R_hat, Matrix.det_diagonal, Fin.prod_univ_two]
  have hRhat_u : IsUnit R_hat.det := by rw [hRhat_det]; norm_num
  have hRhat_inv : R_hat⁻¹ = Matrix.diagonal ![1, (1 / 4 : ℝ)] := by
    refine Matrix.inv_eq_right_inv ?_
    dsimp only [R_hat]
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext i; fin_cases i <;> norm_num
  have hUpdateHat : ppUpdateMatrix M R_hat A P = Matrix.diagonal lam_hat := by
    rw [ppUpdateMatrix_eq_congruence hMu hRhat_u A P, hRhat_inv]
    dsimp only [A, P, lam_hat]
    rw [Matrix.mul_one, Matrix.diagonal_mul_diagonal, Matrix.diagonal_transpose,
      Matrix.diagonal_mul_diagonal]
    congr 1; ext i; fin_cases i <;> norm_num
  have hAnti : Antitone lam_hat := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [lam_hat] at hij ⊢
  have hEigHat : IsDescendingEigenbasis (ppUpdateMatrix M R_hat A P) V_hat lam_hat := by
    rw [isDescendingEigenbasis_iff]
    refine ⟨by simp [V_hat], hAnti, ?_⟩
    rw [hUpdateHat]; simp [V_hat]
  have hNotDom : ¬(R_hatᵀ * R_hat ≤ Rᵀ * R) := by
    intro hle
    have hpsd := Matrix.le_iff.mp hle
    have h1 := hpsd.dotProduct_mulVec_nonneg ![0, 1]
    simp [R_hat, R, dotProduct, mulVec, Fin.sum_univ_two] at h1
    norm_num at h1
  have hPriorDet : (ppPriorPrecision M R 1).det = 1 := by simp [ppPriorPrecision_def, M, R]
  have hExact : ppExactPrecision M R A P 1 1 = Matrix.diagonal ![5, 17] := by
    rw [ppExactPrecision_def, ppPriorPrecision_def]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M, R, A, P] <;> norm_num
  have hExactDet : (ppExactPrecision M R A P 1 1).det = 85 := by
    rw [hExact, Matrix.det_diagonal, Fin.prod_univ_two]; norm_num
  have hB : wpTransferMatrix M R R_hat = R_hat := by
    rw [wpTransferMatrix_eq_transpose hMu hRu R_hat]
    simp [R, R_hat, Matrix.diagonal_transpose]
  have hWp : wpApproxPrecision M R R_hat 1 1 1 V_hat lam_hat = Matrix.diagonal ![5, 1] := by
    rw [wpApproxPrecision_def, wpTransferredApprox_def, hB,
      truncSpectralApprox_eq_diagonal 1 V_hat lam_hat]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, R, R_hat, V_hat, lam_hat, truncDiag_apply]; norm_num
  have hWpDet : (wpApproxPrecision M R R_hat 1 1 1 V_hat lam_hat).det = 5 := by
    rw [hWp, Matrix.det_diagonal, Fin.prod_univ_two]; norm_num
  have hfilt : Finset.univ.filter (fun i : Fin 2 ↦ 1 ≤ (i : ℕ)) = {1} := by decide
  have hsum : ∑ i ∈ Finset.univ.filter (fun i : Fin 2 ↦ 1 ≤ (i : ℕ)), lam_hat i = 1 := by
    rw [hfilt]; simp [lam_hat]
  have hRhs : (1 / (2 * (1 : ℝ) ^ 2 * (1 : ℝ) ^ 2)) *
      ((1 : ℝ) * lam_hat ⟨1, by decide⟩ +
        ∑ i ∈ Finset.univ.filter (fun i : Fin 2 ↦ 1 ≤ (i : ℕ)), lam_hat i) = 1 := by
    rw [hsum]; simp [lam_hat]; norm_num
  have hErr : ppLogDetError (ppPriorPrecision M R 1) (ppExactPrecision M R A P 1 1)
      (wpApproxPrecision M R R_hat 1 1 1 V_hat lam_hat) = (1 / 2) * Real.log 17 := by
    rw [ppLogDetError_eq_half_log_ratio (by rw [hPriorDet]; norm_num)
      (by rw [hExactDet]; norm_num) (by rw [hWpDet]; norm_num), hExactDet, hWpDet]
    norm_num
  have hexp2 : Real.exp 2 < 17 := by
    have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    have h0 : 0 < Real.exp 1 := Real.exp_pos 1
    nlinarith
  have hlog17 : 2 < Real.log 17 :=
    (Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 17)).mpr hexp2
  refine ⟨hMu, hRu, hRhat_u, Matrix.PosDef.one, hEigHat, hNotDom, ?_⟩
  rw [hRhs, hErr]
  linarith

end Papers.arxiv_2607_03355
