module

/- Source paper attribution (adapted work):
   Adapted from: Nilo Schwencke and Roland Maier, "Beyond PINNs: A Unified
   Gauss--Newton and Petrov--Galerkin Framework for Neural and Hybrid PDE
   Solvers", arXiv:2609.20641 (v1), https://arxiv.org/abs/2609.20641v1.
   Copyright (c) 2026 Nilo Schwencke, Roland Maier. Licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization;
   no endorsement by the original authors or licensors is implied.
-/

public import PaperLib.Analysis.SeipSamplingInterpolation.ReproducingKernel
public import Papers.arxiv_2609_20641.GaussNewton

/-!
# Classical Methods, Sketching, and Regularized Gauss--Newton Solvers

This module formalizes Appendix A and Section 5.1.3 of `arXiv:2609.20641v1`, realizing classical
variational, kernel, collocation, sketched, and regularized optimization schemes within the
functional Petrov--Galerkin Gauss--Newton framework:

1. **Natural gradient** (§A.1): functional half-squared-norm loss
   $\ell(\theta) = \frac{1}{2} \|r_\theta\|_{\mathcal{H}}^2$, Fréchet derivative representation via
   the Euclidean gradient vector $\nabla_\theta \ell(\theta)_i = \langle r_\theta,
   \partial_i v_\theta \rangle_{\mathcal{H}}$, symmetric positive semidefinite tangent Gram matrix
   $G_{\theta, ij} = \langle \partial_i v_\theta, \partial_j v_\theta \rangle_{\mathcal{H}}$,
   identity with `discreteFunctionalJacobian` and `discreteFunctionalResidual` when testing against
   coordinate tangent vectors, equivalence between $G_\theta \xi = \nabla_\theta \ell(\theta)$ and
   orthogonal tangent projection $\mathrm{d}v_\theta[\xi] = \Pi_{T_\theta \mathcal{M}_v} r_\theta$
   without full-rank assumptions, and exact solvability by the minimum-norm Moore--Penrose
   natural-gradient direction.
2. **Kernel interpolation and empirical natural gradient** (§A.2): finite-sample reproducing kernel
   subspaces $\widehat{\mathcal{H}}_X = \mathrm{span}\{k(x_i, \bullet)\}_{i=1}^N$, exact pointwise
   interpolation and minimum-norm optimality of the orthogonal projection
   $\Pi_{\widehat{\mathcal{H}}_X} y$, finite-dimensional tangent-space point-evaluation representers
   $k_\theta(x, \bullet) \in T_\theta \mathcal{M}_v$, empirical tangent subspaces
   $\widehat{T}_{\theta, X} \mathcal{M}_v \le T_\theta \mathcal{M}_v$, orthogonal-projection
   characterization of the empirical natural-gradient correction, and RKHS tangent projection
   specialization $k_\theta(x, \bullet) = \Pi_{T_\theta \mathcal{M}_v} k(x, \bullet)$.
3. **Pointwise Gauss--Newton, PINN collocation, and data augmentation** (§A.3): collocation
   measurements $\lambda_i^\theta(w) = w(x_i)$ on the extended tangent space, entrywise reduction of
   the discrete residual and Jacobian to pointwise evaluations, Petrov--Galerkin Riesz test
   representation, and supervised data augmentation $(L, \mathrm{Id}_{\mathcal{H}}) \circ v$ with
   additive PDE-plus-data squared-norm decomposition.
4. **Sketching, functional ridge regularization, and SVD Gauss--Newton solvers** (§A.4 & §5.1.3):
   parameter-side sketching $v \circ P$ restricting the tangent approximation space, residual-side
   sketching $S \Lambda_\theta$ forming linear combinations of test functionals, two-sided sketched
   linear systems $S J_\theta^{\Lambda_\theta} P \eta = S r_\theta^{\Lambda_\theta}$, recentered
   functional ridge augmentation $v_\theta^\alpha = (v_\theta, \alpha \theta)$ yielding the
   penalized local objective $\frac{1}{2} \|r_\theta - \mathrm{d}v_\theta[\xi]\|_{\mathcal{H}}^2 +
   \frac{\alpha^2}{2} \|\xi\|_{\mathbb{R}^p}^2$, and singular-value cutoff (`gnCutoffStep`) and
   ridge (`gnRidgeStep`) Gauss--Newton updates with Moore--Penrose recovery and unique Tikhonov
   normal-equation / least-squares optimality.

## Main declarations

* `functionalLoss`, `naturalGradientRhs`,
  `tangentGramMatrix`, `tangentGramCLM`,
  `naturalGradientDirection`: functional loss, Euclidean loss gradient, tangent
  Gram matrix and operator, and minimum-norm Moore--Penrose natural-gradient update.
* `kernelSubspace`, `empiricalTangentKernel`,
  `empiricalTangentSpace`, `rkhsTangentEval`: finite-sample RKHS
  kernel subspaces and local empirical natural-gradient tangent spaces.
* `collocationMeasurement`, `dataAugmentedOperator`,
  `dataAugmentedModel`: pointwise PINN collocation measurements and supervised
  data-augmented compound models.
* `paramSketchedMeasurement`, `sketchedMeasurement`,
  `ridgeAugmentedModel`, `ridgeRecenteredTarget`,
  `gnCutoffStep`, `gnRidgeStep`: parameter/residual sketching,
  functional ridge augmentation, and SVD cutoff and Tikhonov/ridge Gauss--Newton solvers.

## Source correspondence

* `main.tex` (`arXiv:2609.20641v1`):
  * `\label{app:gn-approximation-and-test-examples}`, `\label{eq:app-natural-gradient}`
    (§A.1, lines 2879--2928): `functionalLoss`,
    `differentiableAt_functionalLoss`,
    `fderiv_functionalLoss_apply`, `naturalGradientRhs`,
    `tangentGramMatrix`, `isSymm_tangentGramMatrix`,
    `posSemidef_tangentGramMatrix`, `tangentGramCLM`,
    `discreteFunctionalResidual_tangentTestMeasurement`,
    `discreteFunctionalJacobian_tangentTestMeasurement`,
    `tangentGramCLM_eq_naturalGradientRhs_iff`,
    `exists_tangentGramCLM_eq_naturalGradientRhs`,
    `naturalGradientDirection`,
    `tangentGramCLM_naturalGradientDirection`,
    `fderiv_naturalGradientDirection_eq_starProjection`.
  * §A.2 (lines 2929--2976): `kernelSubspace`,
    `kernelSubspace_starProjection_apply_pts`,
    `norm_kernelSubspace_starProjection_le`,
    `norm_kernelSubspace_starProjection_eq_iff`,
    `empiricalTangentKernel`, `empiricalTangentSpace`,
    `empiricalTangentSpace_le_paramTangentSpace`,
    `empiricalTangentSpace_eq_starProjection_iff`,
    `empiricalTangentKernel_rkhsTangentEval`.
  * `\label{eq:app-pointwise-gn}` (§A.3, lines 2977--3008):
    `collocationMeasurement`,
    `discreteFunctionalResidual_collocationMeasurement`,
    `discreteFunctionalJacobianMatrix_collocationMeasurement`,
    `collocation_petrov_galerkin_iff`,
    `dataAugmentedOperator`, `dataAugmentedModel`,
    `norm_sq_functionalResidual_dataAugmentedModel`.
  * §A.4 (lines 3009--3049): `paramTangentSpace_comp_le`,
    `discreteFunctionalJacobian_comp_paramSketch`,
    `sketchedMeasurement`,
    `discreteFunctionalResidual_sketchedMeasurement`,
    `discreteFunctionalJacobianMatrix_sketchedMeasurement`,
    `sketched_both_sides_system_iff`,
    `sketchedMeasurement_pairingMeasurement`,
    `ridgeAugmentedModel`, `ridgeRecenteredTarget`,
    `functionalResidual_ridgeAugmentedModel`,
    `ridgeAugmentedModel_linearized_objective`.
  * `\label{eq:exp-cutoff-gn}`, `\label{eq:exp-ridge-gn}` (§5.1.3, lines 1848--1885):
    `gnCutoffStep`, `gnCutoffStep_eq_moorePenroseInverse`,
    `gnRidgeStep`, `ridgeNormalEquations_iff_eq_gnRidgeStep`,
    `existsUnique_ridgeNormalEquations`,
    `forall_gnRidgeObjective_le_iff_eq_gnRidgeStep`,
    `existsUnique_gnRidgeStep_minimizer`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2609_20641


/-! ### Private Orthogonality Helper -/

private lemma mem_orthogonal_span_range_iff {ι ℋ : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] (g : ι → ℋ) (u : ℋ) :
    u ∈ (Submodule.span ℝ (Set.range g))ᗮ ↔ ∀ i : ι, ⟪u, g i⟫_ℝ = 0 := by
  rw [Submodule.mem_orthogonal]
  constructor
  · intro hu i
    rw [real_inner_comm]
    exact hu (g i) (Submodule.subset_span ⟨i, rfl⟩)
  · intro hu w hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      rw [real_inner_comm]
      exact hu i
    | zero => simp
    | add x z _ _ hx hz => rw [inner_add_left, hx, hz, add_zero]
    | smul c x _ hx => rw [inner_smul_left, RCLike.conj_to_real, hx, mul_zero]

/-! ### 1. Natural Gradient as Tangent-Space Galerkin Projection (§A.1) -/

section FunctionalLoss

variable {p : ℕ} {ℋ : Type*} [NormedAddCommGroup ℋ]

/-- The functional half-squared-norm loss
$\ell(\theta) = \frac{1}{2} \|v_\theta - y\|_{\mathcal{H}}^2$ associated with a parametric model
$v : \mathbb{R}^p \to \mathcal{H}$ and target $y \in \mathcal{H}$. -/
def functionalLoss (v : EuclideanSpace ℝ (Fin p) → ℋ) (y : ℋ)
    (θ : EuclideanSpace ℝ (Fin p)) : ℝ :=
  (1 / 2 : ℝ) * ‖functionalResidual v y θ‖ ^ 2

theorem functionalLoss_def (v : EuclideanSpace ℝ (Fin p) → ℋ) (y : ℋ) :
    functionalLoss v y = fun θ ↦ (1 / 2 : ℝ) * ‖functionalResidual v y θ‖ ^ 2 := by rfl

@[simp, grind =]
theorem functionalLoss_apply (v : EuclideanSpace ℝ (Fin p) → ℋ) (y : ℋ)
    (θ : EuclideanSpace ℝ (Fin p)) :
    functionalLoss v y θ = (1 / 2 : ℝ) * ‖v θ - y‖ ^ 2 := by
  change (1 / 2 : ℝ) * ‖functionalResidual v y θ‖ ^ 2 = (1 / 2 : ℝ) * ‖v θ - y‖ ^ 2
  rw [functionalResidual_apply]

/-- Nonnegativity of the functional least-squares loss `functionalLoss`. -/
theorem functionalLoss_nonneg (v : EuclideanSpace ℝ (Fin p) → ℋ) (y : ℋ)
    (θ : EuclideanSpace ℝ (Fin p)) :
    0 ≤ functionalLoss v y θ := by
  rw [functionalLoss_apply]
  positivity

/-- `functionalLoss v y θ` vanishes if and only if $v_\theta = y$. -/
theorem functionalLoss_eq_zero_iff (v : EuclideanSpace ℝ (Fin p) → ℋ) (y : ℋ)
    (θ : EuclideanSpace ℝ (Fin p)) :
    functionalLoss v y θ = 0 ↔ v θ = y := by
  simp [functionalLoss_apply, sub_eq_zero]

end FunctionalLoss

section NaturalGradient

variable {p : ℕ} {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ]

/-- Real inner product on $\mathcal{H}$ bundled as a bilinear map $\mathcal{H} \to_l \mathcal{H}
\to_l \mathbb{R}$ for Petrov--Galerkin pairing measurements. -/
def realInnerPairing : ℋ →ₗ[ℝ] ℋ →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun w z ↦ ⟪w, z⟫_ℝ)
    (fun _ _ _ ↦ inner_add_left _ _ _)
    (fun c w z ↦ by rw [inner_smul_left, RCLike.conj_to_real, smul_eq_mul])
    (fun _ _ _ ↦ inner_add_right _ _ _)
    (fun _ _ _ ↦ by rw [inner_smul_right, smul_eq_mul])

theorem realInnerPairing_def :
    (realInnerPairing (ℋ := ℋ)) =
      LinearMap.mk₂ ℝ (fun w z ↦ ⟪w, z⟫_ℝ)
        (fun _ _ _ ↦ inner_add_left _ _ _)
        (fun c w z ↦ by rw [inner_smul_left, RCLike.conj_to_real, smul_eq_mul])
        (fun _ _ _ ↦ inner_add_right _ _ _)
        (fun _ _ _ ↦ by rw [inner_smul_right, smul_eq_mul]) := by rfl

@[simp, grind =]
theorem realInnerPairing_apply (w z : ℋ) : realInnerPairing w z = ⟪w, z⟫_ℝ := by rfl

/-- The Euclidean loss-gradient vector $\nabla_\theta \ell(\theta) \in \mathbb{R}^p$ with entries
$\langle r_\theta, \partial_i v_\theta \rangle_{\mathcal{H}}$. -/
def naturalGradientRhs (v : EuclideanSpace ℝ (Fin p) → ℋ) (y : ℋ)
    (θ : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 fun i ↦ ⟪functionalResidual v y θ, paramDeriv v θ i⟫_ℝ

theorem naturalGradientRhs_def (v : EuclideanSpace ℝ (Fin p) → ℋ) (y : ℋ)
    (θ : EuclideanSpace ℝ (Fin p)) :
    naturalGradientRhs v y θ =
      WithLp.toLp 2 fun i ↦ ⟪functionalResidual v y θ, paramDeriv v θ i⟫_ℝ := by rfl

@[simp, grind =]
theorem naturalGradientRhs_apply (v : EuclideanSpace ℝ (Fin p) → ℋ) (y : ℋ)
    (θ : EuclideanSpace ℝ (Fin p)) (i : Fin p) :
    naturalGradientRhs v y θ i = ⟪functionalResidual v y θ, paramDeriv v θ i⟫_ℝ := by rfl

/-- Inner product of `naturalGradientRhs v y θ` with a parameter perturbation $\xi \in \mathbb{R}^p$
equals $\langle r_\theta, \mathrm{d}v_\theta[\xi] \rangle_{\mathcal{H}}$. -/
theorem inner_naturalGradientRhs (v : EuclideanSpace ℝ (Fin p) → ℋ) (y : ℋ)
    (θ ξ : EuclideanSpace ℝ (Fin p)) :
    ⟪naturalGradientRhs v y θ, ξ⟫_ℝ = ⟪functionalResidual v y θ, fderiv ℝ v θ ξ⟫_ℝ := by
  rw [PiLp.inner_apply, fderiv_apply_eq_sum_paramDeriv, inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [naturalGradientRhs_apply, inner_smul_right, RCLike.inner_apply, RCLike.conj_to_real]

private lemma functionalLoss_eq_half_inner (v : EuclideanSpace ℝ (Fin p) → ℋ) (y : ℋ) :
    functionalLoss v y = fun θ ↦ (1 / 2 : ℝ) * ⟪v θ - y, v θ - y⟫_ℝ := by
  ext θ
  rw [functionalLoss_apply, real_inner_self_eq_norm_sq]

/-- Differentiability of `functionalLoss v y` at $\theta$ from differentiability of $v$. -/
theorem differentiableAt_functionalLoss {v : EuclideanSpace ℝ (Fin p) → ℋ}
    {θ : EuclideanSpace ℝ (Fin p)} (y : ℋ) (hv : DifferentiableAt ℝ v θ) :
    DifferentiableAt ℝ (functionalLoss v y) θ := by
  rw [functionalLoss_eq_half_inner]
  have hsub : DifferentiableAt ℝ (fun τ ↦ v τ - y) θ := hv.sub (differentiableAt_const y)
  exact (hsub.inner ℝ hsub).const_mul (1 / 2 : ℝ)

/-- Directional Fréchet derivative $\mathrm{d}\ell(\theta)[\xi] = \langle r_\theta,
\mathrm{d}v_\theta[\xi] \rangle_{\mathcal{H}}$ of `functionalLoss`. -/
theorem fderiv_functionalLoss_apply_eq_inner_fderiv {v : EuclideanSpace ℝ (Fin p) → ℋ}
    {θ : EuclideanSpace ℝ (Fin p)} (y : ℋ) (hv : DifferentiableAt ℝ v θ)
    (ξ : EuclideanSpace ℝ (Fin p)) :
    fderiv ℝ (functionalLoss v y) θ ξ = ⟪functionalResidual v y θ, fderiv ℝ v θ ξ⟫_ℝ := by
  have hsub : DifferentiableAt ℝ (fun τ ↦ v τ - y) θ := hv.sub (differentiableAt_const y)
  have hinner : DifferentiableAt ℝ (fun τ ↦ ⟪v τ - y, v τ - y⟫_ℝ) θ := hsub.inner ℝ hsub
  rw [functionalLoss_eq_half_inner, fderiv_const_mul hinner, smul_apply,
    fderiv_inner_apply ℝ hsub hsub, fderiv_sub_const, real_inner_comm (v θ - y) (fderiv ℝ v θ ξ),
    functionalResidual_apply, smul_eq_mul]
  ring

/-- Euclidean gradient representation $\mathrm{d}\ell(\theta)[\xi] = \langle \nabla_\theta
\ell(\theta), \xi \rangle_{\mathbb{R}^p}$ of `functionalLoss` via `naturalGradientRhs`. -/
theorem fderiv_functionalLoss_apply {v : EuclideanSpace ℝ (Fin p) → ℋ}
    {θ : EuclideanSpace ℝ (Fin p)} (y : ℋ) (hv : DifferentiableAt ℝ v θ)
    (ξ : EuclideanSpace ℝ (Fin p)) :
    fderiv ℝ (functionalLoss v y) θ ξ = ⟪naturalGradientRhs v y θ, ξ⟫_ℝ := by
  rw [fderiv_functionalLoss_apply_eq_inner_fderiv y hv ξ, inner_naturalGradientRhs]

/-- The $p \times p$ tangent Gram matrix $G_\theta$ with entries
$G_{\theta, ij} = \langle \partial_i v_\theta, \partial_j v_\theta \rangle_{\mathcal{H}}$. -/
def tangentGramMatrix (v : EuclideanSpace ℝ (Fin p) → ℋ)
    (θ : EuclideanSpace ℝ (Fin p)) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j ↦ ⟪paramDeriv v θ i, paramDeriv v θ j⟫_ℝ

theorem tangentGramMatrix_def (v : EuclideanSpace ℝ (Fin p) → ℋ)
    (θ : EuclideanSpace ℝ (Fin p)) :
    tangentGramMatrix v θ = Matrix.of fun i j ↦ ⟪paramDeriv v θ i, paramDeriv v θ j⟫_ℝ := by rfl

@[simp, grind =]
theorem tangentGramMatrix_apply (v : EuclideanSpace ℝ (Fin p) → ℋ)
    (θ : EuclideanSpace ℝ (Fin p)) (i j : Fin p) :
    tangentGramMatrix v θ i j = ⟪paramDeriv v θ i, paramDeriv v θ j⟫_ℝ := by rfl

/-- Symmetry $G_\theta^\top = G_\theta$ of the tangent Gram matrix. -/
theorem isSymm_tangentGramMatrix (v : EuclideanSpace ℝ (Fin p) → ℋ)
    (θ : EuclideanSpace ℝ (Fin p)) :
    (tangentGramMatrix v θ).IsSymm := by
  ext i j
  simp [real_inner_comm]

/-- Positive semidefiniteness of the tangent Gram matrix $G_\theta$. -/
theorem posSemidef_tangentGramMatrix (v : EuclideanSpace ℝ (Fin p) → ℋ)
    (θ : EuclideanSpace ℝ (Fin p)) :
    (tangentGramMatrix v θ).PosSemidef := by
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact isSymm_tangentGramMatrix v θ
  · have hsum :
        (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * tangentGramMatrix v θ i j * xj) =
          ‖∑ i : Fin p, x i • paramDeriv v θ i‖ ^ 2 := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      trans ∑ i : Fin p, ∑ j : Fin p, x i * ⟪paramDeriv v θ i, paramDeriv v θ j⟫_ℝ * x j
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
        exact Finset.sum_congr rfl fun j _ ↦ by simp
      · rw [← real_inner_self_eq_norm_sq, sum_inner]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [inner_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
        ring
    rw [hsum]
    positivity

/-- The continuous linear tangent Gram operator $G_\theta : \mathbb{R}^p \to_L \mathbb{R}^p$
associated with `tangentGramMatrix v θ`. -/
def tangentGramCLM (v : EuclideanSpace ℝ (Fin p) → ℋ)
    (θ : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (tangentGramMatrix v θ))

theorem tangentGramCLM_def (v : EuclideanSpace ℝ (Fin p) → ℋ)
    (θ : EuclideanSpace ℝ (Fin p)) :
    tangentGramCLM v θ =
      LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (tangentGramMatrix v θ)) := by rfl

@[simp, grind =]
theorem tangentGramCLM_apply (v : EuclideanSpace ℝ (Fin p) → ℋ)
    (θ ξ : EuclideanSpace ℝ (Fin p)) (i : Fin p) :
    tangentGramCLM v θ ξ i = ⟪fderiv ℝ v θ ξ, paramDeriv v θ i⟫_ℝ := by
  rw [tangentGramCLM_def, LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply]
  change Matrix.mulVec (tangentGramMatrix v θ) ξ.ofLp i = _
  simp only [Matrix.mulVec, dotProduct, tangentGramMatrix_apply]
  rw [fderiv_apply_eq_sum_paramDeriv, sum_inner]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm (paramDeriv v θ j), mul_comm]

/-- Quadratic-form identity $\langle \xi, G_\theta \xi \rangle_{\mathbb{R}^p} =
\|\mathrm{d}v_\theta[\xi]\|_{\mathcal{H}}^2$. -/
theorem inner_tangentGramCLM_self (v : EuclideanSpace ℝ (Fin p) → ℋ)
    (θ ξ : EuclideanSpace ℝ (Fin p)) :
    ⟪ξ, tangentGramCLM v θ ξ⟫_ℝ = ‖fderiv ℝ v θ ξ‖ ^ 2 := by
  calc ⟪ξ, tangentGramCLM v θ ξ⟫_ℝ
      = ∑ i : Fin p, ξ i * ⟪fderiv ℝ v θ ξ, paramDeriv v θ i⟫_ℝ := by
        simp [PiLp.inner_apply, mul_comm]
    _ = ⟪fderiv ℝ v θ ξ, ∑ i : Fin p, ξ i • paramDeriv v θ i⟫_ℝ := by
        rw [inner_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [inner_smul_right]
    _ = ‖fderiv ℝ v θ ξ‖ ^ 2 := by
        rw [← fderiv_apply_eq_sum_paramDeriv, real_inner_self_eq_norm_sq]

/-- The local tangent measurement family $\lambda_i^\theta(w) = \langle w, \partial_i v_\theta
\rangle_{\mathcal{H}}$ obtained by choosing the coordinate parameter derivatives themselves as test
functions in `pairingMeasurement`. -/
def tangentTestMeasurement (v : EuclideanSpace ℝ (Fin p) → ℋ) (y : ℋ)
    (θ : EuclideanSpace ℝ (Fin p)) :
    Fin p → Module.Dual ℝ (extendedTangentSpace v y θ) :=
  pairingMeasurement v y θ realInnerPairing (paramDeriv v θ)

theorem tangentTestMeasurement_def (v : EuclideanSpace ℝ (Fin p) → ℋ) (y : ℋ)
    (θ : EuclideanSpace ℝ (Fin p)) :
    tangentTestMeasurement v y θ =
      pairingMeasurement v y θ realInnerPairing (paramDeriv v θ) := by rfl

@[simp, grind =]
theorem tangentTestMeasurement_apply (v : EuclideanSpace ℝ (Fin p) → ℋ) (y : ℋ)
    (θ : EuclideanSpace ℝ (Fin p)) (i : Fin p) (w : extendedTangentSpace v y θ) :
    tangentTestMeasurement v y θ i w = ⟪(w : ℋ), paramDeriv v θ i⟫_ℝ := by
  rw [tangentTestMeasurement_def, pairingMeasurement_apply, realInnerPairing_apply]

/-- Testing the functional residual against the coordinate tangent vectors yields the Euclidean
loss gradient `naturalGradientRhs`. -/
theorem discreteFunctionalResidual_tangentTestMeasurement
    (v : EuclideanSpace ℝ (Fin p) → ℋ) (y : ℋ) (θ : EuclideanSpace ℝ (Fin p)) :
    discreteFunctionalResidual v y θ (tangentTestMeasurement v y θ) =
      naturalGradientRhs v y θ := by
  ext i; simp

/-- Testing the coordinate derivatives against themselves yields `tangentGramMatrix`. -/
theorem discreteFunctionalJacobianMatrix_tangentTestMeasurement
    (v : EuclideanSpace ℝ (Fin p) → ℋ) (y : ℋ) (θ : EuclideanSpace ℝ (Fin p)) :
    discreteFunctionalJacobianMatrix v y θ (tangentTestMeasurement v y θ) =
      tangentGramMatrix v θ := by
  ext i j; simp [real_inner_comm]

/-- Testing directional variations against the coordinate tangent vectors yields
`tangentGramCLM`. -/
theorem discreteFunctionalJacobian_tangentTestMeasurement
    (v : EuclideanSpace ℝ (Fin p) → ℋ) (y : ℋ) (θ : EuclideanSpace ℝ (Fin p)) :
    discreteFunctionalJacobian v y θ (tangentTestMeasurement v y θ) =
      tangentGramCLM v θ := by
  ext ξ i; simp

/-- **Natural-gradient tangent-projection equivalence**: for every parameter update
$\xi \in \mathbb{R}^p$ (without assuming $G_\theta$ has full rank), $G_\theta \xi =
\nabla_\theta \ell(\theta)$ holds if and only if $\mathrm{d}v_\theta[\xi]$ equals the orthogonal
projection $\Pi_{T_\theta \mathcal{M}_v} r_\theta$ of the functional residual onto the tangent
space. -/
theorem tangentGramCLM_eq_naturalGradientRhs_iff
    (v : EuclideanSpace ℝ (Fin p) → ℋ) (y : ℋ) (θ ξ : EuclideanSpace ℝ (Fin p)) :
    tangentGramCLM v θ ξ = naturalGradientRhs v y θ ↔
      fderiv ℝ v θ ξ = (paramTangentSpace v θ).starProjection (functionalResidual v y θ) := by
  rw [PiLp.ext_iff]
  have horth_iff :
      (∀ i : Fin p, tangentGramCLM v θ ξ i = naturalGradientRhs v y θ i) ↔
        functionalResidual v y θ - fderiv ℝ v θ ξ ∈ (paramTangentSpace v θ)ᗮ := by
    rw [paramTangentSpace_eq_span_paramDeriv, mem_orthogonal_span_range_iff]
    refine forall_congr' fun i ↦ ?_
    rw [tangentGramCLM_apply, naturalGradientRhs_apply, inner_sub_left, sub_eq_zero, eq_comm]
  rw [horth_iff]
  exact ⟨fun horth ↦ (Submodule.eq_starProjection_of_mem_orthogonal
      (fderiv_apply_mem_paramTangentSpace v θ ξ) horth).symm,
    fun hproj ↦ hproj ▸ (paramTangentSpace v θ).sub_starProjection_mem_orthogonal
      (functionalResidual v y θ)⟩

/-- The natural-gradient linear system $G_\theta \xi = \nabla_\theta \ell(\theta)$ is consistent
for every parametric model $v$, target $y$, and parameter $\theta$, even when $G_\theta$ is
rank-deficient. -/
theorem exists_tangentGramCLM_eq_naturalGradientRhs
    (v : EuclideanSpace ℝ (Fin p) → ℋ) (y : ℋ) (θ : EuclideanSpace ℝ (Fin p)) :
    ∃ ξ : EuclideanSpace ℝ (Fin p), tangentGramCLM v θ ξ = naturalGradientRhs v y θ := by
  obtain ⟨ξ, hξ⟩ := mem_paramTangentSpace_iff.mp
    ((paramTangentSpace v θ).starProjection_apply_mem (functionalResidual v y θ))
  exact ⟨ξ, (tangentGramCLM_eq_naturalGradientRhs_iff v y θ ξ).mpr hξ⟩

/-- The minimum-norm Moore--Penrose natural-gradient parameter update
$\xi_\theta^{\mathrm{NG}} = G_\theta^\dagger \nabla_\theta \ell(\theta) \in \mathbb{R}^p$. -/
def naturalGradientDirection (v : EuclideanSpace ℝ (Fin p) → ℋ) (y : ℋ)
    (θ : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  (tangentGramCLM v θ).toLinearMap.moorePenroseInverse (naturalGradientRhs v y θ)

theorem naturalGradientDirection_def (v : EuclideanSpace ℝ (Fin p) → ℋ) (y : ℋ)
    (θ : EuclideanSpace ℝ (Fin p)) :
    naturalGradientDirection v y θ =
      (tangentGramCLM v θ).toLinearMap.moorePenroseInverse (naturalGradientRhs v y θ) := by rfl

/-- `naturalGradientDirection v y θ` solves $G_\theta \xi = \nabla_\theta \ell(\theta)$ without any
rank assumption on $G_\theta$. -/
theorem tangentGramCLM_naturalGradientDirection
    (v : EuclideanSpace ℝ (Fin p) → ℋ) (y : ℋ) (θ : EuclideanSpace ℝ (Fin p)) :
    tangentGramCLM v θ (naturalGradientDirection v y θ) = naturalGradientRhs v y θ := by
  have hG : IsClosed ((tangentGramCLM v θ).range : Set (EuclideanSpace ℝ (Fin p))) :=
    Submodule.isClosed_of_finiteDimensional _
  rw [naturalGradientDirection_def,
    ← (tangentGramCLM v θ).moorePenrose_eq_linearMap_moorePenroseInverse hG]
  exact (tangentGramCLM v θ).apply_moorePenrose_of_mem_range hG
    (exists_tangentGramCLM_eq_naturalGradientRhs v y θ)

/-- Applying $\mathrm{d}v_\theta$ to `naturalGradientDirection v y θ` realizes the orthogonal
projection $\Pi_{T_\theta \mathcal{M}_v} r_\theta$ of the functional residual onto the tangent
space. -/
theorem fderiv_naturalGradientDirection_eq_starProjection
    (v : EuclideanSpace ℝ (Fin p) → ℋ) (y : ℋ) (θ : EuclideanSpace ℝ (Fin p)) :
    fderiv ℝ v θ (naturalGradientDirection v y θ) =
      (paramTangentSpace v θ).starProjection (functionalResidual v y θ) :=
  (tangentGramCLM_eq_naturalGradientRhs_iff v y θ (naturalGradientDirection v y θ)).mp
    (tangentGramCLM_naturalGradientDirection v y θ)

/-- Every solution $\xi$ of $G_\theta \xi = \nabla_\theta \ell(\theta)$ has Euclidean norm at least
`‖naturalGradientDirection v y θ‖`. -/
theorem norm_naturalGradientDirection_le
    {v : EuclideanSpace ℝ (Fin p) → ℋ} {y : ℋ} {θ ξ : EuclideanSpace ℝ (Fin p)}
    (hξ : tangentGramCLM v θ ξ = naturalGradientRhs v y θ) :
    ‖naturalGradientDirection v y θ‖ ≤ ‖ξ‖ := by
  have hG : IsClosed ((tangentGramCLM v θ).range : Set (EuclideanSpace ℝ (Fin p))) :=
    Submodule.isClosed_of_finiteDimensional _
  have hls : ∀ z : EuclideanSpace ℝ (Fin p),
      ‖tangentGramCLM v θ ξ - naturalGradientRhs v y θ‖ ≤
        ‖tangentGramCLM v θ z - naturalGradientRhs v y θ‖ := fun z ↦ by
    rw [hξ, sub_self, norm_zero]
    exact norm_nonneg _
  rw [naturalGradientDirection_def,
    ← (tangentGramCLM v θ).moorePenrose_eq_linearMap_moorePenroseInverse hG]
  exact (tangentGramCLM v θ).norm_moorePenrose_le_of_isLeastSquares hG hls

end NaturalGradient

/-! ### 2. Kernel Interpolation and Empirical Natural-Gradient Methods (§A.2) -/

section KernelInterpolation

variable {Ω : Type*} {N : ℕ} {ℋ : Type*}
  [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ] [RKHS ℝ ℋ Ω ℝ]

/-- The finite-sample reproducing kernel subspace
$\widehat{\mathcal{H}}_X = \mathrm{span}\{k(x_i, \bullet)\}_{i=1}^N \subseteq \mathcal{H}$
spanned by the scalar reproducing kernels at collocation points `pts : Fin N → Ω`. -/
def kernelSubspace (pts : Fin N → Ω) : Submodule ℝ ℋ :=
  Submodule.span ℝ (Set.range fun i : Fin N ↦ RKHS.scalarKer ℋ (pts i))

theorem kernelSubspace_def (pts : Fin N → Ω) :
    kernelSubspace (ℋ := ℋ) pts =
      Submodule.span ℝ (Set.range fun i : Fin N ↦ RKHS.scalarKer ℋ (pts i)) := by rfl

/-- Each kernel section `RKHS.scalarKer ℋ (pts i)` belongs to `kernelSubspace pts`. -/
theorem scalarKer_pts_mem_kernelSubspace (pts : Fin N → Ω) (i : Fin N) :
    RKHS.scalarKer ℋ (pts i) ∈ kernelSubspace (ℋ := ℋ) pts :=
  Submodule.subset_span ⟨i, rfl⟩

/-- `kernelSubspace pts` is finite-dimensional over $\mathbb{R}$. -/
theorem finiteDimensional_kernelSubspace (pts : Fin N → Ω) :
    FiniteDimensional ℝ (kernelSubspace (ℋ := ℋ) pts) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

/-- Finite-dimensionality instance for `kernelSubspace pts`. -/
instance instFiniteDimensionalKernelSubspace (pts : Fin N → Ω) :
    FiniteDimensional ℝ (kernelSubspace (ℋ := ℋ) pts) :=
  finiteDimensional_kernelSubspace pts

/-- **RKHS kernel interpolation property**: the orthogonal projection of $y \in \mathcal{H}$ onto
$\widehat{\mathcal{H}}_X$ interpolates $y$ exactly at every point $x_i$ (`i : Fin N`). -/
theorem kernelSubspace_starProjection_apply_pts (pts : Fin N → Ω) (y : ℋ) (i : Fin N) :
    ((kernelSubspace (ℋ := ℋ) pts).starProjection y : ℋ) (pts i) = y (pts i) := by
  have horth :
      ⟪RKHS.scalarKer ℋ (pts i),
        y - (kernelSubspace (ℋ := ℋ) pts).starProjection y⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal _ _).mp
      ((kernelSubspace (ℋ := ℋ) pts).sub_starProjection_mem_orthogonal y)
      (RKHS.scalarKer ℋ (pts i)) (scalarKer_pts_mem_kernelSubspace pts i)
  rw [inner_sub_right, RKHS.inner_scalarKer_left, RKHS.inner_scalarKer_left, sub_eq_zero] at horth
  exact horth.symm

/-- Pythagorean norm identity for RKHS interpolants: for every $w \in \mathcal{H}$ agreeing with
$y$ at all collocation points `pts i`, $\|w\|_{\mathcal{H}}^2 = \|\Pi_{\widehat{\mathcal{H}}_X}
y\|_{\mathcal{H}}^2 + \|w - \Pi_{\widehat{\mathcal{H}}_X} y\|_{\mathcal{H}}^2$. -/
theorem norm_sq_eq_add_of_pts_eq (pts : Fin N → Ω) (y : ℋ) {w : ℋ}
    (hw : ∀ i : Fin N, w (pts i) = y (pts i)) :
    ‖w‖ ^ 2 =
      ‖((kernelSubspace (ℋ := ℋ) pts).starProjection y : ℋ)‖ ^ 2 +
        ‖w - ((kernelSubspace (ℋ := ℋ) pts).starProjection y : ℋ)‖ ^ 2 := by
  set u : ℋ := (kernelSubspace (ℋ := ℋ) pts).starProjection y
  have hu_mem : u ∈ kernelSubspace (ℋ := ℋ) pts :=
    (kernelSubspace (ℋ := ℋ) pts).starProjection_apply_mem y
  have hdiff_orth : w - u ∈ (kernelSubspace (ℋ := ℋ) pts)ᗮ := by
    rw [kernelSubspace_def, mem_orthogonal_span_range_iff]
    intro i
    rw [inner_sub_left, RKHS.inner_scalarKer_right, RKHS.inner_scalarKer_right,
      RCLike.conj_to_real, RCLike.conj_to_real, hw i,
      kernelSubspace_starProjection_apply_pts pts y i, sub_self]
  have hortho : ⟪u, w - u⟫_ℝ = 0 := (Submodule.mem_orthogonal _ _).mp hdiff_orth u hu_mem
  have hadd := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero u (w - u) hortho
  rw [add_sub_cancel] at hadd
  simpa only [sq] using hadd

/-- **Minimum-norm optimality of the RKHS kernel interpolant**: among all $w \in \mathcal{H}$
satisfying $w(x_i) = y(x_i)$ for every $i$, `(kernelSubspace pts).starProjection y` minimizes the
$\mathcal{H}$-norm. -/
theorem norm_kernelSubspace_starProjection_le (pts : Fin N → Ω) (y : ℋ) {w : ℋ}
    (hw : ∀ i : Fin N, w (pts i) = y (pts i)) :
    ‖((kernelSubspace (ℋ := ℋ) pts).starProjection y : ℋ)‖ ≤ ‖w‖ := by
  have hpyth := norm_sq_eq_add_of_pts_eq pts y hw
  set u : ℋ := (kernelSubspace (ℋ := ℋ) pts).starProjection y
  have hsq : ‖u‖ ^ 2 ≤ ‖w‖ ^ 2 := by linarith [sq_nonneg ‖w - u‖]
  nlinarith [norm_nonneg u, norm_nonneg w]

/-- An interpolant $w \in \mathcal{H}$ with $w(x_i) = y(x_i)$ for all $i$ attains the minimum
$\mathcal{H}$-norm `‖(kernelSubspace pts).starProjection y‖` if and only if
$w = \Pi_{\widehat{\mathcal{H}}_X} y$. -/
theorem norm_kernelSubspace_starProjection_eq_iff (pts : Fin N → Ω) (y : ℋ) {w : ℋ}
    (hw : ∀ i : Fin N, w (pts i) = y (pts i)) :
    ‖((kernelSubspace (ℋ := ℋ) pts).starProjection y : ℋ)‖ = ‖w‖ ↔
      w = (kernelSubspace (ℋ := ℋ) pts).starProjection y := by
  refine ⟨fun hnorm ↦ ?_, fun h ↦ by rw [h]⟩
  have hpyth := norm_sq_eq_add_of_pts_eq pts y hw
  set u : ℋ := (kernelSubspace (ℋ := ℋ) pts).starProjection y
  have hsub_sq : ‖w - u‖ ^ 2 = 0 := by
    rw [hnorm] at hpyth
    linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsub_sq))

end KernelInterpolation

section EmpiricalNaturalGradient

variable {Ω : Type*} {p N : ℕ} {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ]

/-- The local tangent-space Riesz representer $k_\theta(x, \bullet) \in T_\theta \mathcal{M}_v$ of a
linear point-evaluation functional `evalAt x` on the finite-dimensional tangent space
`paramTangentSpace v θ`. -/
def empiricalTangentKernel (v : EuclideanSpace ℝ (Fin p) → ℋ)
    (θ : EuclideanSpace ℝ (Fin p))
    (evalAt : Ω → Module.Dual ℝ (paramTangentSpace v θ)) (x : Ω) : ℋ :=
  ((InnerProductSpace.toDual ℝ (paramTangentSpace v θ)).symm
    (evalAt x).toContinuousLinearMap : paramTangentSpace v θ)

theorem empiricalTangentKernel_def (v : EuclideanSpace ℝ (Fin p) → ℋ)
    (θ : EuclideanSpace ℝ (Fin p))
    (evalAt : Ω → Module.Dual ℝ (paramTangentSpace v θ)) (x : Ω) :
    empiricalTangentKernel v θ evalAt x =
      ((InnerProductSpace.toDual ℝ (paramTangentSpace v θ)).symm
        (evalAt x).toContinuousLinearMap : paramTangentSpace v θ) := by rfl

/-- Every local tangent kernel representer `empiricalTangentKernel v θ evalAt x` belongs to the
tangent space `paramTangentSpace v θ`. -/
theorem empiricalTangentKernel_mem (v : EuclideanSpace ℝ (Fin p) → ℋ)
    (θ : EuclideanSpace ℝ (Fin p))
    (evalAt : Ω → Module.Dual ℝ (paramTangentSpace v θ)) (x : Ω) :
    empiricalTangentKernel v θ evalAt x ∈ paramTangentSpace v θ := by
  rw [empiricalTangentKernel_def]
  exact Subtype.coe_prop _

/-- Reproducing property $\langle w, k_\theta(x, \bullet) \rangle_{\mathcal{H}} = w(x)$ on the
tangent space $T_\theta \mathcal{M}_v$. -/
@[simp, grind =]
theorem inner_empiricalTangentKernel (v : EuclideanSpace ℝ (Fin p) → ℋ)
    (θ : EuclideanSpace ℝ (Fin p))
    (evalAt : Ω → Module.Dual ℝ (paramTangentSpace v θ)) (x : Ω)
    (w : paramTangentSpace v θ) :
    ⟪(w : ℋ), empiricalTangentKernel v θ evalAt x⟫_ℝ = evalAt x w := by
  rw [empiricalTangentKernel_def, ← Submodule.coe_inner, real_inner_comm]
  change (InnerProductSpace.toDual ℝ (paramTangentSpace v θ)
    ((InnerProductSpace.toDual ℝ (paramTangentSpace v θ)).symm
      (evalAt x).toContinuousLinearMap)) w = evalAt x w
  simp

/-- Existence and uniqueness of the local tangent kernel representer
$k_\theta(x, \bullet) \in T_\theta \mathcal{M}_v$ representing `evalAt x`. -/
theorem existsUnique_empiricalTangentKernel (v : EuclideanSpace ℝ (Fin p) → ℋ)
    (θ : EuclideanSpace ℝ (Fin p))
    (evalAt : Ω → Module.Dual ℝ (paramTangentSpace v θ)) (x : Ω) :
    ∃! κ : ℋ,
      κ ∈ paramTangentSpace v θ ∧
        ∀ w : paramTangentSpace v θ, ⟪(w : ℋ), κ⟫_ℝ = evalAt x w := by
  refine ⟨empiricalTangentKernel v θ evalAt x,
    ⟨empiricalTangentKernel_mem v θ evalAt x, inner_empiricalTangentKernel v θ evalAt x⟩, ?_⟩
  rintro κ ⟨hκ_mem, hκ⟩
  set κ₀ := empiricalTangentKernel v θ evalAt x
  have hsub_mem : κ - κ₀ ∈ paramTangentSpace v θ :=
    Submodule.sub_mem _ hκ_mem (empiricalTangentKernel_mem v θ evalAt x)
  have hinner : ⟪κ - κ₀, κ - κ₀⟫_ℝ = 0 := by
    rw [inner_sub_right, hκ ⟨κ - κ₀, hsub_mem⟩,
      inner_empiricalTangentKernel v θ evalAt x ⟨κ - κ₀, hsub_mem⟩, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hinner)

/-- The empirical tangent subspace
$\widehat{T}_{\theta, X} \mathcal{M}_v = \mathrm{span}\{k_\theta(x_i, \bullet) \mid 1 \le i \le N\}$
generated by the local tangent kernel representers at `pts : Fin N → Ω`. -/
def empiricalTangentSpace (v : EuclideanSpace ℝ (Fin p) → ℋ)
    (θ : EuclideanSpace ℝ (Fin p))
    (evalAt : Ω → Module.Dual ℝ (paramTangentSpace v θ))
    (pts : Fin N → Ω) : Submodule ℝ ℋ :=
  Submodule.span ℝ (Set.range fun i : Fin N ↦ empiricalTangentKernel v θ evalAt (pts i))

theorem empiricalTangentSpace_def (v : EuclideanSpace ℝ (Fin p) → ℋ)
    (θ : EuclideanSpace ℝ (Fin p))
    (evalAt : Ω → Module.Dual ℝ (paramTangentSpace v θ))
    (pts : Fin N → Ω) :
    empiricalTangentSpace v θ evalAt pts =
      Submodule.span ℝ (Set.range fun i : Fin N ↦ empiricalTangentKernel v θ evalAt (pts i)) := by
  rfl

/-- Every sampled tangent kernel representer $k_\theta(x_i, \bullet)$ lies in
`empiricalTangentSpace v θ evalAt pts`. -/
theorem empiricalTangentKernel_pts_mem_empiricalTangentSpace
    (v : EuclideanSpace ℝ (Fin p) → ℋ) (θ : EuclideanSpace ℝ (Fin p))
    (evalAt : Ω → Module.Dual ℝ (paramTangentSpace v θ)) (pts : Fin N → Ω) (i : Fin N) :
    empiricalTangentKernel v θ evalAt (pts i) ∈ empiricalTangentSpace v θ evalAt pts :=
  Submodule.subset_span ⟨i, rfl⟩

/-- The empirical tangent space $\widehat{T}_{\theta, X} \mathcal{M}_v$ is a subspace of the full
tangent space $T_\theta \mathcal{M}_v$. -/
theorem empiricalTangentSpace_le_paramTangentSpace
    (v : EuclideanSpace ℝ (Fin p) → ℋ) (θ : EuclideanSpace ℝ (Fin p))
    (evalAt : Ω → Module.Dual ℝ (paramTangentSpace v θ)) (pts : Fin N → Ω) :
    empiricalTangentSpace v θ evalAt pts ≤ paramTangentSpace v θ := by
  rw [empiricalTangentSpace_def, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  exact empiricalTangentKernel_mem v θ evalAt (pts i)

/-- `empiricalTangentSpace v θ evalAt pts` is finite-dimensional over $\mathbb{R}$. -/
theorem finiteDimensional_empiricalTangentSpace
    (v : EuclideanSpace ℝ (Fin p) → ℋ) (θ : EuclideanSpace ℝ (Fin p))
    (evalAt : Ω → Module.Dual ℝ (paramTangentSpace v θ)) (pts : Fin N → Ω) :
    FiniteDimensional ℝ (empiricalTangentSpace v θ evalAt pts) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

/-- Finite-dimensionality instance for `empiricalTangentSpace v θ evalAt pts`. -/
instance instFiniteDimensionalEmpiricalTangentSpace
    (v : EuclideanSpace ℝ (Fin p) → ℋ) (θ : EuclideanSpace ℝ (Fin p))
    (evalAt : Ω → Module.Dual ℝ (paramTangentSpace v θ)) (pts : Fin N → Ω) :
    FiniteDimensional ℝ (empiricalTangentSpace v θ evalAt pts) :=
  finiteDimensional_empiricalTangentSpace v θ evalAt pts

/-- **Empirical natural-gradient projection characterization**: a vector $\widehat{w}$ in the
empirical tangent space $\widehat{T}_{\theta, X} \mathcal{M}_v$ satisfies the point-evaluation
testing conditions
$\widehat{w}(x_i) = \langle r_\theta, k_\theta(x_i, \bullet) \rangle_{\mathcal{H}}$ for all $i$ if
and only if $\widehat{w} = \Pi_{\widehat{T}_{\theta, X} \mathcal{M}_v} r_\theta$. -/
theorem empiricalTangentSpace_eq_starProjection_iff
    (v : EuclideanSpace ℝ (Fin p) → ℋ) (y : ℋ) (θ : EuclideanSpace ℝ (Fin p))
    (evalAt : Ω → Module.Dual ℝ (paramTangentSpace v θ)) (pts : Fin N → Ω)
    {w_hat : ℋ} (hw : w_hat ∈ empiricalTangentSpace v θ evalAt pts) :
    (∀ i : Fin N,
        evalAt (pts i) ⟨w_hat, empiricalTangentSpace_le_paramTangentSpace v θ evalAt pts hw⟩ =
          ⟪functionalResidual v y θ, empiricalTangentKernel v θ evalAt (pts i)⟫_ℝ) ↔
      w_hat = (empiricalTangentSpace v θ evalAt pts).starProjection (functionalResidual v y θ) := by
  have horth_iff :
      (∀ i : Fin N,
          evalAt (pts i) ⟨w_hat, empiricalTangentSpace_le_paramTangentSpace v θ evalAt pts hw⟩ =
            ⟪functionalResidual v y θ, empiricalTangentKernel v θ evalAt (pts i)⟫_ℝ) ↔
        functionalResidual v y θ - w_hat ∈ (empiricalTangentSpace v θ evalAt pts)ᗮ := by
    rw [empiricalTangentSpace_def, mem_orthogonal_span_range_iff]
    refine forall_congr' fun i ↦ ?_
    rw [inner_sub_left,
      inner_empiricalTangentKernel v θ evalAt (pts i)
        ⟨w_hat, empiricalTangentSpace_le_paramTangentSpace v θ evalAt pts hw⟩,
      sub_eq_zero, eq_comm]
  rw [horth_iff]
  exact ⟨fun horth ↦ (Submodule.eq_starProjection_of_mem_orthogonal hw horth).symm,
    fun hproj ↦ hproj ▸
      (empiricalTangentSpace v θ evalAt pts).sub_starProjection_mem_orthogonal
        (functionalResidual v y θ)⟩

section RKHSEmpiricalSpecialization

variable [RKHS ℝ ℋ Ω ℝ]

/-- Restriction of RKHS point evaluation $w \mapsto w(x)$ to the tangent space
`paramTangentSpace v θ`. -/
def rkhsTangentEval (v : EuclideanSpace ℝ (Fin p) → ℋ)
    (θ : EuclideanSpace ℝ (Fin p)) (x : Ω) :
    Module.Dual ℝ (paramTangentSpace v θ) :=
  (RKHS.eval ℋ x).toLinearMap.comp (paramTangentSpace v θ).subtype

theorem rkhsTangentEval_def (v : EuclideanSpace ℝ (Fin p) → ℋ)
    (θ : EuclideanSpace ℝ (Fin p)) (x : Ω) :
    rkhsTangentEval v θ x =
      (RKHS.eval ℋ x).toLinearMap.comp (paramTangentSpace v θ).subtype := by rfl

@[simp, grind =]
theorem rkhsTangentEval_apply (v : EuclideanSpace ℝ (Fin p) → ℋ)
    (θ : EuclideanSpace ℝ (Fin p)) (x : Ω) (w : paramTangentSpace v θ) :
    rkhsTangentEval v θ x w = (w : ℋ) x := by
  rw [rkhsTangentEval_def]
  simp

variable [CompleteSpace ℋ]

/-- In a scalar RKHS $\mathcal{H}$, the local tangent kernel representer $k_\theta(x, \bullet)$
equals the orthogonal projection $\Pi_{T_\theta \mathcal{M}_v} k(x, \bullet)$ of the ambient
reproducing kernel onto the tangent space. -/
theorem empiricalTangentKernel_rkhsTangentEval
    (v : EuclideanSpace ℝ (Fin p) → ℋ) (θ : EuclideanSpace ℝ (Fin p)) (x : Ω) :
    empiricalTangentKernel v θ (rkhsTangentEval v θ) x =
      (paramTangentSpace v θ).starProjection (RKHS.scalarKer ℋ x) := by
  refine (existsUnique_empiricalTangentKernel v θ (rkhsTangentEval v θ) x).unique
    ⟨empiricalTangentKernel_mem v θ (rkhsTangentEval v θ) x,
      inner_empiricalTangentKernel v θ (rkhsTangentEval v θ) x⟩ ?_
  refine ⟨(paramTangentSpace v θ).starProjection_apply_mem (RKHS.scalarKer ℋ x), fun w ↦ ?_⟩
  have horth :
      ⟪(w : ℋ),
        RKHS.scalarKer ℋ x - (paramTangentSpace v θ).starProjection (RKHS.scalarKer ℋ x)⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal _ _).mp
      ((paramTangentSpace v θ).sub_starProjection_mem_orthogonal (RKHS.scalarKer ℋ x)) w.1 w.2
  rw [inner_sub_right, sub_eq_zero] at horth
  rw [← horth, RKHS.inner_scalarKer_right, RCLike.conj_to_real, rkhsTangentEval_apply]

end RKHSEmpiricalSpecialization

end EmpiricalNaturalGradient

/-! ### 3. Pointwise Gauss--Newton, PINN Collocation, and Data Augmentation (§A.3) -/

section PointwiseCollocation

variable {Ω : Type*} {p N : ℕ} {𝒴 : Type*} [NormedAddCommGroup 𝒴] [NormedSpace ℝ 𝒴]

/-- The collocation measurement family $\lambda_i^\theta(w) = w(x_i)$ on the extended tangent space
$\overline{T_\theta \mathcal{M}_\Gamma}$ induced by point evaluations `evalAt` at collocation points
`pts : Fin N → Ω`. -/
def collocationMeasurement (Γ : EuclideanSpace ℝ (Fin p) → 𝒴) (y : 𝒴)
    (θ : EuclideanSpace ℝ (Fin p))
    (evalAt : Ω → Module.Dual ℝ (extendedTangentSpace Γ y θ))
    (pts : Fin N → Ω) (i : Fin N) :
    Module.Dual ℝ (extendedTangentSpace Γ y θ) :=
  evalAt (pts i)

theorem collocationMeasurement_def (Γ : EuclideanSpace ℝ (Fin p) → 𝒴) (y : 𝒴)
    (θ : EuclideanSpace ℝ (Fin p))
    (evalAt : Ω → Module.Dual ℝ (extendedTangentSpace Γ y θ))
    (pts : Fin N → Ω) (i : Fin N) :
    collocationMeasurement Γ y θ evalAt pts i = evalAt (pts i) := by rfl

@[simp, grind =]
theorem collocationMeasurement_apply (Γ : EuclideanSpace ℝ (Fin p) → 𝒴) (y : 𝒴)
    (θ : EuclideanSpace ℝ (Fin p))
    (evalAt : Ω → Module.Dual ℝ (extendedTangentSpace Γ y θ))
    (pts : Fin N → Ω) (i : Fin N) (w : extendedTangentSpace Γ y θ) :
    collocationMeasurement Γ y θ evalAt pts i w = evalAt (pts i) w := by rfl

/-- Pointwise evaluation formula $(r_\theta^X)_i = r_\theta(x_i)$ for the collocation-discretized
functional residual. -/
theorem discreteFunctionalResidual_collocationMeasurement
    (Γ : EuclideanSpace ℝ (Fin p) → 𝒴) (y : 𝒴) (θ : EuclideanSpace ℝ (Fin p))
    (evalAt : Ω → Module.Dual ℝ (extendedTangentSpace Γ y θ))
    (pts : Fin N → Ω) (i : Fin N) :
    discreteFunctionalResidual Γ y θ (collocationMeasurement Γ y θ evalAt pts) i =
      evalAt (pts i)
        ⟨functionalResidual Γ y θ, functionalResidual_mem_extendedTangentSpace Γ y θ⟩ := by
  rw [discreteFunctionalResidual_apply, collocationMeasurement_apply]

/-- Pointwise evaluation formula $(J_\theta^X)_{ij} = \partial_j \Gamma_\theta(x_i)$ for the
collocation-discretized Jacobian matrix. -/
theorem discreteFunctionalJacobianMatrix_collocationMeasurement
    (Γ : EuclideanSpace ℝ (Fin p) → 𝒴) (y : 𝒴) (θ : EuclideanSpace ℝ (Fin p))
    (evalAt : Ω → Module.Dual ℝ (extendedTangentSpace Γ y θ))
    (pts : Fin N → Ω) (i : Fin N) (j : Fin p) :
    discreteFunctionalJacobianMatrix Γ y θ (collocationMeasurement Γ y θ evalAt pts) i j =
      evalAt (pts i) ⟨paramDeriv Γ θ j, paramDeriv_mem_extendedTangentSpace Γ y θ j⟩ := by
  rw [discreteFunctionalJacobianMatrix_apply, collocationMeasurement_apply]

/-- Pointwise evaluation $(J_\theta^X \xi)_i = \mathrm{d}\Gamma_\theta[\xi](x_i)$ of the
collocation-discretized Jacobian operator. -/
theorem discreteFunctionalJacobian_collocationMeasurement_apply
    (Γ : EuclideanSpace ℝ (Fin p) → 𝒴) (y : 𝒴) (θ : EuclideanSpace ℝ (Fin p))
    (evalAt : Ω → Module.Dual ℝ (extendedTangentSpace Γ y θ))
    (pts : Fin N → Ω) (ξ : EuclideanSpace ℝ (Fin p)) (i : Fin N) :
    discreteFunctionalJacobian Γ y θ (collocationMeasurement Γ y θ evalAt pts) ξ i =
      evalAt (pts i) ⟨fderiv ℝ Γ θ ξ, fderiv_apply_mem_extendedTangentSpace Γ y θ ξ⟩ := by
  rw [discreteFunctionalJacobian_apply, collocationMeasurement_apply]

/-- Pointwise least-squares characterization of `IsDiscretizedGNStep` for `collocationMeasurement`:
$\xi$ is a discretized Gauss--Newton step if and only if it minimizes the empirical collocation sum
of squares $\frac{1}{2} \sum_{i=1}^N (r_\theta(x_i) - \mathrm{d}\Gamma_\theta[\eta](x_i))^2$. -/
theorem isDiscretizedGNStep_collocationMeasurement_iff
    (Γ : EuclideanSpace ℝ (Fin p) → 𝒴) (y : 𝒴) (θ : EuclideanSpace ℝ (Fin p))
    (evalAt : Ω → Module.Dual ℝ (extendedTangentSpace Γ y θ))
    (pts : Fin N → Ω) (ξ : EuclideanSpace ℝ (Fin p)) :
    IsDiscretizedGNStep Γ y θ (collocationMeasurement Γ y θ evalAt pts) ξ ↔
      ∀ η : EuclideanSpace ℝ (Fin p),
        (1 / 2 : ℝ) * ∑ i : Fin N,
            (evalAt (pts i)
                ⟨functionalResidual Γ y θ, functionalResidual_mem_extendedTangentSpace Γ y θ⟩ -
              evalAt (pts i)
                ⟨fderiv ℝ Γ θ ξ, fderiv_apply_mem_extendedTangentSpace Γ y θ ξ⟩) ^ 2 ≤
          (1 / 2 : ℝ) * ∑ i : Fin N,
            (evalAt (pts i)
                ⟨functionalResidual Γ y θ, functionalResidual_mem_extendedTangentSpace Γ y θ⟩ -
              evalAt (pts i)
                ⟨fderiv ℝ Γ θ η, fderiv_apply_mem_extendedTangentSpace Γ y θ η⟩) ^ 2 := by
  rw [isDiscretizedGNStep_iff]
  refine forall_congr' fun η ↦ ?_
  have hnorm : ∀ ζ : EuclideanSpace ℝ (Fin p),
      ‖discreteFunctionalResidual Γ y θ (collocationMeasurement Γ y θ evalAt pts) -
          discreteFunctionalJacobian Γ y θ (collocationMeasurement Γ y θ evalAt pts) ζ‖ ^ 2 =
        ∑ i : Fin N,
          (evalAt (pts i)
              ⟨functionalResidual Γ y θ, functionalResidual_mem_extendedTangentSpace Γ y θ⟩ -
            evalAt (pts i)
              ⟨fderiv ℝ Γ θ ζ, fderiv_apply_mem_extendedTangentSpace Γ y θ ζ⟩) ^ 2 := fun ζ ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PiLp.sub_apply, discreteFunctionalResidual_collocationMeasurement,
      discreteFunctionalJacobian_collocationMeasurement_apply, Real.norm_eq_abs, sq_abs]
  rw [hnorm ξ, hnorm η]

end PointwiseCollocation

section CollocationPetrovGalerkin

variable {Ω : Type*} {p N : ℕ} {𝒴 : Type*} [NormedAddCommGroup 𝒴] [InnerProductSpace ℝ 𝒴]

/-- On any inner product space $\mathcal{Y}$, pointwise collocation Gauss--Newton equations admit an
exact Petrov--Galerkin test-function representation in the finite-dimensional extended tangent space
$\overline{T_\theta \mathcal{M}_\Gamma}$ via `rieszMeasurementRepresenter`. -/
theorem collocation_petrov_galerkin_iff
    (Γ : EuclideanSpace ℝ (Fin p) → 𝒴) (y : 𝒴) (θ : EuclideanSpace ℝ (Fin p))
    (evalAt : Ω → Module.Dual ℝ (extendedTangentSpace Γ y θ))
    (pts : Fin N → Ω) (ξ : EuclideanSpace ℝ (Fin p)) :
    discreteFunctionalJacobian Γ y θ (collocationMeasurement Γ y θ evalAt pts) ξ =
        discreteFunctionalResidual Γ y θ (collocationMeasurement Γ y θ evalAt pts) ↔
      ∀ i : Fin N,
        ⟪fderiv ℝ Γ θ ξ - functionalResidual Γ y θ,
          rieszMeasurementRepresenter Γ y θ (evalAt (pts i))⟫_ℝ = 0 :=
  discreteFunctionalJacobian_eq_discreteFunctionalResidual_iff_riesz
    Γ y θ (collocationMeasurement Γ y θ evalAt pts) ξ

end CollocationPetrovGalerkin

section DataAugmentation

variable {p : ℕ} {ℋ 𝒴 : Type*}
  [NormedAddCommGroup ℋ] [NormedSpace ℝ ℋ]
  [NormedAddCommGroup 𝒴] [NormedSpace ℝ 𝒴]

/-- The continuous linear data-augmentation operator
$(L, \mathrm{Id}_{\mathcal{H}}) : \mathcal{H} \to_L \mathcal{Y} \times_{\ell^2} \mathcal{H}$
pairing a PDE operator $L : \mathcal{H} \to_L \mathcal{Y}$ with the state-space identity. -/
def dataAugmentedOperator (L : ℋ →L[ℝ] 𝒴) : ℋ →L[ℝ] WithLp 2 (𝒴 × ℋ) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ 𝒴 ℋ).symm.toContinuousLinearMap.comp
    (L.prod (ContinuousLinearMap.id ℝ ℋ))

theorem dataAugmentedOperator_def (L : ℋ →L[ℝ] 𝒴) :
    dataAugmentedOperator L =
      (WithLp.prodContinuousLinearEquiv 2 ℝ 𝒴 ℋ).symm.toContinuousLinearMap.comp
        (L.prod (ContinuousLinearMap.id ℝ ℋ)) := by rfl

@[simp, grind =]
theorem dataAugmentedOperator_apply (L : ℋ →L[ℝ] 𝒴) (u : ℋ) :
    dataAugmentedOperator L u = WithLp.toLp 2 (L u, u) := by rfl

/-- The supervised data-augmented compound parametric model
$(L, \mathrm{Id}_{\mathcal{H}}) \circ v : \mathbb{R}^p \to
\mathcal{Y} \times_{\ell^2} \mathcal{H}$. -/
def dataAugmentedModel (L : ℋ →L[ℝ] 𝒴) (v : EuclideanSpace ℝ (Fin p) → ℋ) :
    EuclideanSpace ℝ (Fin p) → WithLp 2 (𝒴 × ℋ) :=
  compoundParamModel (dataAugmentedOperator L) v

theorem dataAugmentedModel_def (L : ℋ →L[ℝ] 𝒴) (v : EuclideanSpace ℝ (Fin p) → ℋ) :
    dataAugmentedModel L v = compoundParamModel (dataAugmentedOperator L) v := by rfl

@[simp, grind =]
theorem dataAugmentedModel_apply (L : ℋ →L[ℝ] 𝒴) (v : EuclideanSpace ℝ (Fin p) → ℋ)
    (θ : EuclideanSpace ℝ (Fin p)) :
    dataAugmentedModel L v θ = WithLp.toLp 2 (L (v θ), v θ) := by
  rw [dataAugmentedModel_def, compoundParamModel_apply, dataAugmentedOperator_apply]

/-- Componentwise formula for the functional residual of `dataAugmentedModel L v` against
$(y_{\mathrm{pde}}, u_{\mathrm{obs}})$. -/
theorem functionalResidual_dataAugmentedModel (L : ℋ →L[ℝ] 𝒴)
    (v : EuclideanSpace ℝ (Fin p) → ℋ) (y_pde : 𝒴) (u_obs : ℋ)
    (θ : EuclideanSpace ℝ (Fin p)) :
    functionalResidual (dataAugmentedModel L v) (WithLp.toLp 2 (y_pde, u_obs)) θ =
      WithLp.toLp 2 (L (v θ) - y_pde, v θ - u_obs) := by
  rw [functionalResidual_apply, dataAugmentedModel_apply]
  rfl

/-- The squared $\ell^2$-product norm of the data-augmented residual splits additively into the PDE
residual squared norm $\|L(v_\theta) - y_{\mathrm{pde}}\|_{\mathcal{Y}}^2$ plus the observational
data residual squared norm $\|v_\theta - u_{\mathrm{obs}}\|_{\mathcal{H}}^2$. -/
theorem norm_sq_functionalResidual_dataAugmentedModel (L : ℋ →L[ℝ] 𝒴)
    (v : EuclideanSpace ℝ (Fin p) → ℋ) (y_pde : 𝒴) (u_obs : ℋ)
    (θ : EuclideanSpace ℝ (Fin p)) :
    ‖functionalResidual (dataAugmentedModel L v) (WithLp.toLp 2 (y_pde, u_obs)) θ‖ ^ 2 =
      ‖L (v θ) - y_pde‖ ^ 2 + ‖v θ - u_obs‖ ^ 2 := by
  rw [functionalResidual_dataAugmentedModel, WithLp.prod_norm_sq_eq_of_L2]
  rfl

/-- Additive decomposition of `functionalLoss` for `dataAugmentedModel L v` into PDE loss and
observational data loss. -/
theorem functionalLoss_dataAugmentedModel (L : ℋ →L[ℝ] 𝒴)
    (v : EuclideanSpace ℝ (Fin p) → ℋ) (y_pde : 𝒴) (u_obs : ℋ)
    (θ : EuclideanSpace ℝ (Fin p)) :
    functionalLoss (dataAugmentedModel L v) (WithLp.toLp 2 (y_pde, u_obs)) θ =
      functionalLoss (compoundParamModel L v) y_pde θ + functionalLoss v u_obs θ := by
  have hlhs :
      functionalLoss (dataAugmentedModel L v) (WithLp.toLp 2 (y_pde, u_obs)) θ =
        (1 / 2 : ℝ) *
          ‖functionalResidual (dataAugmentedModel L v) (WithLp.toLp 2 (y_pde, u_obs)) θ‖ ^ 2 :=
    congrFun (functionalLoss_def (dataAugmentedModel L v) (WithLp.toLp 2 (y_pde, u_obs))) θ
  rw [hlhs, norm_sq_functionalResidual_dataAugmentedModel,
    functionalLoss_apply, compoundParamModel_apply, functionalLoss_apply]
  ring

end DataAugmentation

/-! ### 4. Sketching, Functional Ridge Regularization, and SVD Solvers (§A.4 & §5.1.3) -/

section Sketching

variable {p s_p N s_t : ℕ} {ℋ 𝒵 : Type*}
  [NormedAddCommGroup ℋ] [NormedSpace ℝ ℋ]
  [AddCommMonoid 𝒵] [Module ℝ 𝒵]

private lemma fderiv_comp_paramSketch {v : EuclideanSpace ℝ (Fin p) → ℋ}
    (P : EuclideanSpace ℝ (Fin s_p) →L[ℝ] EuclideanSpace ℝ (Fin p))
    {η : EuclideanSpace ℝ (Fin s_p)} (hv : DifferentiableAt ℝ v (P η)) :
    fderiv ℝ (v ∘ P) η = (fderiv ℝ v (P η)).comp P := by
  rw [fderiv_comp η hv P.differentiableAt, P.fderiv]

/-- Parameter-side sketching $v \circ P$ restricts the local tangent approximation space:
$T_\eta \mathcal{M}_{v \circ P} \le T_{P\eta} \mathcal{M}_v$. -/
theorem paramTangentSpace_comp_le {v : EuclideanSpace ℝ (Fin p) → ℋ}
    (P : EuclideanSpace ℝ (Fin s_p) →L[ℝ] EuclideanSpace ℝ (Fin p))
    {η : EuclideanSpace ℝ (Fin s_p)} (hv : DifferentiableAt ℝ v (P η)) :
    paramTangentSpace (v ∘ P) η ≤ paramTangentSpace v (P η) := by
  intro w hw
  obtain ⟨ζ, rfl⟩ := mem_paramTangentSpace_iff.mp hw
  rw [fderiv_comp_paramSketch P hv, ContinuousLinearMap.comp_apply]
  exact fderiv_apply_mem_paramTangentSpace v (P η) (P ζ)

/-- Parameter-side sketching $v \circ P$ restricts the extended tangent space:
$\overline{T_\eta \mathcal{M}_{v \circ P}} \le \overline{T_{P\eta} \mathcal{M}_v}$. -/
theorem extendedTangentSpace_comp_le {v : EuclideanSpace ℝ (Fin p) → ℋ} (y : ℋ)
    (P : EuclideanSpace ℝ (Fin s_p) →L[ℝ] EuclideanSpace ℝ (Fin p))
    {η : EuclideanSpace ℝ (Fin s_p)} (hv : DifferentiableAt ℝ v (P η)) :
    extendedTangentSpace (v ∘ P) y η ≤ extendedTangentSpace v y (P η) := by
  rw [extendedTangentSpace_def, extendedTangentSpace_def]
  have hres : functionalResidual (v ∘ P) y η = functionalResidual v y (P η) := by simp
  rw [hres]
  exact sup_le_sup_left (paramTangentSpace_comp_le P hv) _

/-- Restriction of a measurement family $\Lambda$ on $\overline{T_{P\eta} \mathcal{M}_v}$ to the
parameter-sketched extended tangent space $\overline{T_\eta \mathcal{M}_{v \circ P}}$. -/
def paramSketchedMeasurement {v : EuclideanSpace ℝ (Fin p) → ℋ} (y : ℋ)
    {P : EuclideanSpace ℝ (Fin s_p) →L[ℝ] EuclideanSpace ℝ (Fin p)}
    {η : EuclideanSpace ℝ (Fin s_p)} (hv : DifferentiableAt ℝ v (P η))
    (Λ : Fin N → Module.Dual ℝ (extendedTangentSpace v y (P η))) (i : Fin N) :
    Module.Dual ℝ (extendedTangentSpace (v ∘ P) y η) :=
  (Λ i).comp (Submodule.inclusion (extendedTangentSpace_comp_le y P hv))

theorem paramSketchedMeasurement_def {v : EuclideanSpace ℝ (Fin p) → ℋ} (y : ℋ)
    {P : EuclideanSpace ℝ (Fin s_p) →L[ℝ] EuclideanSpace ℝ (Fin p)}
    {η : EuclideanSpace ℝ (Fin s_p)} (hv : DifferentiableAt ℝ v (P η))
    (Λ : Fin N → Module.Dual ℝ (extendedTangentSpace v y (P η))) (i : Fin N) :
    paramSketchedMeasurement y hv Λ i =
      (Λ i).comp (Submodule.inclusion (extendedTangentSpace_comp_le y P hv)) := by rfl

@[simp, grind =]
theorem paramSketchedMeasurement_apply {v : EuclideanSpace ℝ (Fin p) → ℋ} (y : ℋ)
    {P : EuclideanSpace ℝ (Fin s_p) →L[ℝ] EuclideanSpace ℝ (Fin p)}
    {η : EuclideanSpace ℝ (Fin s_p)} (hv : DifferentiableAt ℝ v (P η))
    (Λ : Fin N → Module.Dual ℝ (extendedTangentSpace v y (P η))) (i : Fin N)
    (w : extendedTangentSpace (v ∘ P) y η) :
    paramSketchedMeasurement y hv Λ i w =
      Λ i ⟨(w : ℋ), extendedTangentSpace_comp_le y P hv w.2⟩ := by rfl

/-- Parameter-side sketching leaves the discretized residual vector invariant:
$r_\eta^{\Lambda|_{v \circ P}} = r_{P\eta}^\Lambda$. -/
theorem discreteFunctionalResidual_comp_paramSketch {v : EuclideanSpace ℝ (Fin p) → ℋ} (y : ℋ)
    (P : EuclideanSpace ℝ (Fin s_p) →L[ℝ] EuclideanSpace ℝ (Fin p))
    {η : EuclideanSpace ℝ (Fin s_p)} (hv : DifferentiableAt ℝ v (P η))
    (Λ : Fin N → Module.Dual ℝ (extendedTangentSpace v y (P η))) :
    discreteFunctionalResidual (v ∘ P) y η (paramSketchedMeasurement y hv Λ) =
      discreteFunctionalResidual v y (P η) Λ := by
  ext i
  rw [discreteFunctionalResidual_apply, discreteFunctionalResidual_apply,
    paramSketchedMeasurement_apply]
  congr 1
  ext
  simp

/-- Parameter-side sketching right-multiplies the discretized functional Jacobian by $P$:
$J_\eta^{\Lambda|_{v \circ P}} = J_{P\eta}^\Lambda \circ P$. -/
theorem discreteFunctionalJacobian_comp_paramSketch {v : EuclideanSpace ℝ (Fin p) → ℋ} (y : ℋ)
    (P : EuclideanSpace ℝ (Fin s_p) →L[ℝ] EuclideanSpace ℝ (Fin p))
    {η : EuclideanSpace ℝ (Fin s_p)} (hv : DifferentiableAt ℝ v (P η))
    (Λ : Fin N → Module.Dual ℝ (extendedTangentSpace v y (P η))) :
    discreteFunctionalJacobian (v ∘ P) y η (paramSketchedMeasurement y hv Λ) =
      (discreteFunctionalJacobian v y (P η) Λ).comp P := by
  ext ζ i
  rw [discreteFunctionalJacobian_apply, paramSketchedMeasurement_apply,
    ContinuousLinearMap.comp_apply, discreteFunctionalJacobian_apply]
  congr 1
  ext
  exact DFunLike.congr_fun (fderiv_comp_paramSketch P hv) ζ

/-- The residual-sketched measurement family $(S \Lambda)_k = \sum_{i=1}^N S_{ki} \lambda_i^\theta$
obtained by applying a sketching matrix $S \in \mathbb{R}^{s_t \times N}$ to $\Lambda$. -/
def sketchedMeasurement {v : EuclideanSpace ℝ (Fin p) → ℋ} {y : ℋ}
    {θ : EuclideanSpace ℝ (Fin p)} (S : Matrix (Fin s_t) (Fin N) ℝ)
    (Λ : Fin N → Module.Dual ℝ (extendedTangentSpace v y θ))
    (k : Fin s_t) : Module.Dual ℝ (extendedTangentSpace v y θ) :=
  ∑ i : Fin N, S k i • Λ i

theorem sketchedMeasurement_def {v : EuclideanSpace ℝ (Fin p) → ℋ} {y : ℋ}
    {θ : EuclideanSpace ℝ (Fin p)} (S : Matrix (Fin s_t) (Fin N) ℝ)
    (Λ : Fin N → Module.Dual ℝ (extendedTangentSpace v y θ)) (k : Fin s_t) :
    sketchedMeasurement S Λ k = ∑ i : Fin N, S k i • Λ i := by rfl

@[simp, grind =]
theorem sketchedMeasurement_apply {v : EuclideanSpace ℝ (Fin p) → ℋ} {y : ℋ}
    {θ : EuclideanSpace ℝ (Fin p)} (S : Matrix (Fin s_t) (Fin N) ℝ)
    (Λ : Fin N → Module.Dual ℝ (extendedTangentSpace v y θ))
    (k : Fin s_t) (w : extendedTangentSpace v y θ) :
    sketchedMeasurement S Λ k w = ∑ i : Fin N, S k i * Λ i w := by
  rw [sketchedMeasurement_def, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [LinearMap.smul_apply, smul_eq_mul]

/-- Residual-side sketching left-multiplies `discreteFunctionalResidual` by $S$:
$r_\theta^{S \Lambda_\theta} = S r_\theta^{\Lambda_\theta}$. -/
theorem discreteFunctionalResidual_sketchedMeasurement
    (v : EuclideanSpace ℝ (Fin p) → ℋ) (y : ℋ) (θ : EuclideanSpace ℝ (Fin p))
    (S : Matrix (Fin s_t) (Fin N) ℝ)
    (Λ : Fin N → Module.Dual ℝ (extendedTangentSpace v y θ)) :
    discreteFunctionalResidual v y θ (sketchedMeasurement S Λ) =
      Matrix.toEuclideanLin S (discreteFunctionalResidual v y θ Λ) := by
  ext k
  rw [discreteFunctionalResidual_apply, sketchedMeasurement_apply, Matrix.toLpLin_apply]
  change _ = Matrix.mulVec S (discreteFunctionalResidual v y θ Λ).ofLp k
  simp [Matrix.mulVec, dotProduct]

/-- Residual-side sketching left-multiplies `discreteFunctionalJacobianMatrix` by $S$:
$J_\theta^{S \Lambda_\theta} = S J_\theta^{\Lambda_\theta}$. -/
theorem discreteFunctionalJacobianMatrix_sketchedMeasurement
    (v : EuclideanSpace ℝ (Fin p) → ℋ) (y : ℋ) (θ : EuclideanSpace ℝ (Fin p))
    (S : Matrix (Fin s_t) (Fin N) ℝ)
    (Λ : Fin N → Module.Dual ℝ (extendedTangentSpace v y θ)) :
    discreteFunctionalJacobianMatrix v y θ (sketchedMeasurement S Λ) =
      S * discreteFunctionalJacobianMatrix v y θ Λ := by
  ext k j
  simp [Matrix.mul_apply]

/-- Operator-level residual sketching identity
$J_\theta^{S \Lambda_\theta} = S \circ J_\theta^{\Lambda_\theta}$. -/
theorem discreteFunctionalJacobian_sketchedMeasurement
    (v : EuclideanSpace ℝ (Fin p) → ℋ) (y : ℋ) (θ : EuclideanSpace ℝ (Fin p))
    (S : Matrix (Fin s_t) (Fin N) ℝ)
    (Λ : Fin N → Module.Dual ℝ (extendedTangentSpace v y θ)) :
    discreteFunctionalJacobian v y θ (sketchedMeasurement S Λ) =
      (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin S)).comp
        (discreteFunctionalJacobian v y θ Λ) := by
  ext ξ k
  rw [discreteFunctionalJacobian_eq_toEuclideanLin_apply,
    discreteFunctionalJacobianMatrix_sketchedMeasurement, ContinuousLinearMap.comp_apply,
    LinearMap.coe_toContinuousLinearMap', discreteFunctionalJacobian_eq_toEuclideanLin_apply,
    Matrix.toLpLin_mul_same, LinearMap.comp_apply]

/-- **Two-sided sketched Gauss--Newton linear system**: combining parameter-side sketching
$P \in \mathbb{R}^{p \times s_p}$ and residual-side sketching $S \in \mathbb{R}^{s_t \times N}$
yields the reduced linear system $S J_{P\eta}^{\Lambda} P \zeta = S r_{P\eta}^{\Lambda}$. -/
theorem sketched_both_sides_system_iff {v : EuclideanSpace ℝ (Fin p) → ℋ} (y : ℋ)
    (P : Matrix (Fin p) (Fin s_p) ℝ) (S : Matrix (Fin s_t) (Fin N) ℝ)
    {η : EuclideanSpace ℝ (Fin s_p)}
    (hv : DifferentiableAt ℝ v
      (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin P) η))
    (Λ : Fin N → Module.Dual ℝ
      (extendedTangentSpace v y
        (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin P) η)))
    (ζ : EuclideanSpace ℝ (Fin s_p)) :
    discreteFunctionalJacobian
        (v ∘ LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin P)) y η
        (sketchedMeasurement S (paramSketchedMeasurement y hv Λ)) ζ =
      discreteFunctionalResidual
        (v ∘ LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin P)) y η
        (sketchedMeasurement S (paramSketchedMeasurement y hv Λ)) ↔
      (S * discreteFunctionalJacobianMatrix v y
          (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin P) η) Λ * P) *ᵥ ζ.ofLp =
        S *ᵥ (discreteFunctionalResidual v y
          (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin P) η) Λ).ofLp := by
  let P_clm := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin P)
  rw [discreteFunctionalJacobian_sketchedMeasurement,
    discreteFunctionalResidual_sketchedMeasurement, ContinuousLinearMap.comp_apply,
    discreteFunctionalJacobian_comp_paramSketch y P_clm hv Λ,
    discreteFunctionalResidual_comp_paramSketch y P_clm hv Λ,
    LinearMap.coe_toContinuousLinearMap', ContinuousLinearMap.comp_apply,
    discreteFunctionalJacobian_eq_toEuclideanLin_apply]
  have hP : P_clm ζ = Matrix.toEuclideanLin P ζ := rfl
  rw [hP, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, ← LinearMap.comp_apply,
    ← Matrix.toLpLin_mul_same, Matrix.mul_assoc, PiLp.ext_iff, funext_iff]
  rfl

/-- **Petrov--Galerkin interpretation of residual-side sketching**: sketching pairing measurements
by $S \in \mathbb{R}^{s_t \times N}$ replaces the test family $(\mathfrak{z}_i)_{i=1}^N$ by the
linear combinations $\widetilde{\mathfrak{z}}_k = \sum_{i=1}^N S_{ki} \mathfrak{z}_i$. -/
theorem sketchedMeasurement_pairingMeasurement
    (v : EuclideanSpace ℝ (Fin p) → ℋ) (y : ℋ) (θ : EuclideanSpace ℝ (Fin p))
    (S : Matrix (Fin s_t) (Fin N) ℝ) (pair : ℋ →ₗ[ℝ] 𝒵 →ₗ[ℝ] ℝ) (z : Fin N → 𝒵) :
    sketchedMeasurement S (pairingMeasurement v y θ pair z) =
      pairingMeasurement v y θ pair (fun k ↦ ∑ i : Fin N, S k i • z i) := by
  ext k w
  rw [sketchedMeasurement_apply, pairingMeasurement_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [pairingMeasurement_apply, LinearMap.map_smul,
    smul_eq_mul]

end Sketching

section FunctionalRidgeAugmentation

section Defs

variable {p : ℕ} {ℋ : Type*}

/-- The ridge-augmented functional parametric model
$v_\theta^\alpha = (v_\theta, \alpha \theta) \in \mathcal{H} \times_{\ell^2} \mathbb{R}^p$. -/
def ridgeAugmentedModel (α : ℝ) (v : EuclideanSpace ℝ (Fin p) → ℋ) :
    EuclideanSpace ℝ (Fin p) → WithLp 2 (ℋ × EuclideanSpace ℝ (Fin p)) :=
  fun θ ↦ WithLp.toLp 2 (v θ, α • θ)

theorem ridgeAugmentedModel_def (α : ℝ) (v : EuclideanSpace ℝ (Fin p) → ℋ) :
    ridgeAugmentedModel α v = fun θ ↦ WithLp.toLp 2 (v θ, α • θ) := by rfl

@[simp, grind =]
theorem ridgeAugmentedModel_apply (α : ℝ) (v : EuclideanSpace ℝ (Fin p) → ℋ)
    (θ : EuclideanSpace ℝ (Fin p)) :
    ridgeAugmentedModel α v θ = WithLp.toLp 2 (v θ, α • θ) := by rfl

/-- The recentered target $(y, \alpha \theta) \in \mathcal{H} \times_{\ell^2} \mathbb{R}^p$ at the
current iterate $\theta \in \mathbb{R}^p$ for functional ridge Gauss--Newton. -/
def ridgeRecenteredTarget (α : ℝ) (y : ℋ) (θ : EuclideanSpace ℝ (Fin p)) :
    WithLp 2 (ℋ × EuclideanSpace ℝ (Fin p)) :=
  WithLp.toLp 2 (y, α • θ)

theorem ridgeRecenteredTarget_def (α : ℝ) (y : ℋ) (θ : EuclideanSpace ℝ (Fin p)) :
    ridgeRecenteredTarget α y θ = WithLp.toLp 2 (y, α • θ) := by rfl

end Defs

variable {p : ℕ} {ℋ : Type*}

/-- At the recentered target `ridgeRecenteredTarget α y θ`, the augmented functional residual
equals $(r_\theta, 0)$. -/
theorem functionalResidual_ridgeAugmentedModel [AddCommGroup ℋ] (α : ℝ)
    (v : EuclideanSpace ℝ (Fin p) → ℋ) (y : ℋ) (θ : EuclideanSpace ℝ (Fin p)) :
    functionalResidual (ridgeAugmentedModel α v) (ridgeRecenteredTarget α y θ) θ =
      WithLp.toLp 2 (functionalResidual v y θ, 0) := by
  rw [functionalResidual_apply, functionalResidual_apply, ridgeAugmentedModel_apply,
    ridgeRecenteredTarget_def]
  change WithLp.toLp 2 (v θ - y, α • θ - α • θ) = WithLp.toLp 2 (v θ - y, 0)
  rw [sub_self]

variable [NormedAddCommGroup ℋ] [NormedSpace ℝ ℋ]

private lemma hasFDerivAt_ridgeAugmentedModel (α : ℝ) {v : EuclideanSpace ℝ (Fin p) → ℋ}
    {θ : EuclideanSpace ℝ (Fin p)} (hv : DifferentiableAt ℝ v θ) :
    HasFDerivAt (ridgeAugmentedModel α v)
      ((WithLp.prodContinuousLinearEquiv 2 ℝ ℋ
        (EuclideanSpace ℝ (Fin p))).symm.toContinuousLinearMap.comp
          ((fderiv ℝ v θ).prod (α • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin p))))) θ := by
  have hpair : HasFDerivAt (fun τ ↦ (v τ, α • τ))
      ((fderiv ℝ v θ).prod (α • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin p)))) θ :=
    hv.hasFDerivAt.prodMk ((hasFDerivAt_id θ).const_smul α)
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℋ
    (EuclideanSpace ℝ (Fin p))).symm.toContinuousLinearMap.hasFDerivAt.comp θ hpair

/-- Differentiability of `ridgeAugmentedModel α v` at $\theta$ from differentiability of $v$. -/
theorem differentiableAt_ridgeAugmentedModel (α : ℝ) {v : EuclideanSpace ℝ (Fin p) → ℋ}
    {θ : EuclideanSpace ℝ (Fin p)} (hv : DifferentiableAt ℝ v θ) :
    DifferentiableAt ℝ (ridgeAugmentedModel α v) θ :=
  (hasFDerivAt_ridgeAugmentedModel α hv).differentiableAt

/-- Directional Fréchet derivative $\mathrm{d}v_\theta^\alpha[\xi] =
(\mathrm{d}v_\theta[\xi], \alpha \xi)$ of `ridgeAugmentedModel`. -/
theorem fderiv_ridgeAugmentedModel_apply (α : ℝ) {v : EuclideanSpace ℝ (Fin p) → ℋ}
    {θ : EuclideanSpace ℝ (Fin p)} (hv : DifferentiableAt ℝ v θ)
    (ξ : EuclideanSpace ℝ (Fin p)) :
    fderiv ℝ (ridgeAugmentedModel α v) θ ξ = WithLp.toLp 2 (fderiv ℝ v θ ξ, α • ξ) := by
  rw [(hasFDerivAt_ridgeAugmentedModel α hv).fderiv]
  rfl

/-- **Functional ridge Gauss--Newton objective identity**: the linearized least-squares objective
for the recentered augmented model $v_\theta^\alpha = (v_\theta, \alpha \theta)$ equals
$\frac{1}{2} \|r_\theta - \mathrm{d}v_\theta[\xi]\|_{\mathcal{H}}^2 + \frac{\alpha^2}{2}
\|\xi\|_{\mathbb{R}^p}^2$. -/
theorem ridgeAugmentedModel_linearized_objective (α : ℝ) {v : EuclideanSpace ℝ (Fin p) → ℋ}
    (y : ℋ) {θ : EuclideanSpace ℝ (Fin p)} (hv : DifferentiableAt ℝ v θ)
    (ξ : EuclideanSpace ℝ (Fin p)) :
    (1 / 2 : ℝ) *
        ‖functionalResidual (ridgeAugmentedModel α v) (ridgeRecenteredTarget α y θ) θ -
          fderiv ℝ (ridgeAugmentedModel α v) θ ξ‖ ^ 2 =
      (1 / 2 : ℝ) * ‖functionalResidual v y θ - fderiv ℝ v θ ξ‖ ^ 2 +
        (α ^ 2 / 2 : ℝ) * ‖ξ‖ ^ 2 := by
  rw [functionalResidual_ridgeAugmentedModel, fderiv_ridgeAugmentedModel_apply α hv,
    WithLp.prod_norm_sq_eq_of_L2]
  change (1 / 2 : ℝ) * (‖functionalResidual v y θ - fderiv ℝ v θ ξ‖ ^ 2 +
      ‖(0 : EuclideanSpace ℝ (Fin p)) - α • ξ‖ ^ 2) = _
  rw [zero_sub, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

end FunctionalRidgeAugmentation

section SVDSolvers

variable {p N : ℕ}

/-- The singular-value **cutoff Gauss--Newton step**
$\xi_{\mathrm{cut}} = \sum_i \mathbf{1}_{\{\sigma_i \ge \tau\}} \sigma_i^{-1}
\langle u_i, r \rangle_{\mathbb{R}^N} v_i$ built from the singular system
`LinearMap.singularValues`, `LinearMap.leftSingularVector`, and `LinearMap.rightSingularBasis` of
$J : \mathbb{R}^p \to \mathbb{R}^N$. -/
def gnCutoffStep (J : EuclideanSpace ℝ (Fin p) →ₗ[ℝ] EuclideanSpace ℝ (Fin N))
    (τ : ℝ) (r : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin p) :=
  ∑ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin p))),
    (if τ ≤ J.singularValues i then (J.singularValues i)⁻¹ else 0) •
      ⟪J.leftSingularVector i, r⟫_ℝ • J.rightSingularBasis i

theorem gnCutoffStep_def (J : EuclideanSpace ℝ (Fin p) →ₗ[ℝ] EuclideanSpace ℝ (Fin N))
    (τ : ℝ) (r : EuclideanSpace ℝ (Fin N)) :
    gnCutoffStep J τ r =
      ∑ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin p))),
        (if τ ≤ J.singularValues i then (J.singularValues i)⁻¹ else 0) •
          ⟪J.leftSingularVector i, r⟫_ℝ • J.rightSingularBasis i := by rfl

/-- Whenever the cutoff threshold $\tau$ is at most every nonzero singular value of $J$, the cutoff
Gauss--Newton update `gnCutoffStep J τ r` coincides exactly with the Moore--Penrose pseudoinverse
update `J.moorePenroseInverse r`. -/
theorem gnCutoffStep_eq_moorePenroseInverse
    (J : EuclideanSpace ℝ (Fin p) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) (τ : ℝ)
    (r : EuclideanSpace ℝ (Fin N))
    (hτ : ∀ i : ℕ, J.singularValues i ≠ 0 → τ ≤ J.singularValues i) :
    gnCutoffStep J τ r = J.moorePenroseInverse r := by
  rw [gnCutoffStep_def, J.moorePenroseInverse_apply r]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hσ : J.singularValues i = 0
  · have hu : J.leftSingularVector i = 0 := J.leftSingularVector_eq_zero_iff.mpr hσ
    have hv : J (J.rightSingularBasis i) = 0 := J.apply_rightSingularBasis_eq_zero_iff.mpr hσ
    rw [hu, hv, inner_zero_left, zero_smul, smul_zero, smul_zero]
  · split_ifs with hle
    · rw [J.apply_rightSingularBasis i, RCLike.ofReal_real_eq_id, id_eq,
        inner_smul_left, RCLike.conj_to_real, smul_smul, smul_smul]
      congr 1
      simp only [id_eq]
      field_simp [hσ]
    · exact absurd (hτ i hσ) hle

/-- The singular-value **ridge (Tikhonov) Gauss--Newton step**
$\xi_{\mathrm{ridge}} = \sum_i \frac{\sigma_i}{\sigma_i^2 + \mu}
\langle u_i, r \rangle_{\mathbb{R}^N} v_i$ built from the singular system of
$J : \mathbb{R}^p \to \mathbb{R}^N$ with regularization parameter $\mu \in \mathbb{R}$. -/
def gnRidgeStep (J : EuclideanSpace ℝ (Fin p) →ₗ[ℝ] EuclideanSpace ℝ (Fin N))
    (μ : ℝ) (r : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin p) :=
  ∑ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin p))),
    (J.singularValues i / (J.singularValues i ^ 2 + μ)) •
      ⟪J.leftSingularVector i, r⟫_ℝ • J.rightSingularBasis i

theorem gnRidgeStep_def (J : EuclideanSpace ℝ (Fin p) →ₗ[ℝ] EuclideanSpace ℝ (Fin N))
    (μ : ℝ) (r : EuclideanSpace ℝ (Fin N)) :
    gnRidgeStep J μ r =
      ∑ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin p))),
        (J.singularValues i / (J.singularValues i ^ 2 + μ)) •
          ⟪J.leftSingularVector i, r⟫_ℝ • J.rightSingularBasis i := by rfl

/-- For $\mu > 0$, `gnRidgeStep J μ r` solves the Tikhonov/ridge normal equations
$(J^\top J + \mu I) \xi = J^\top r$. -/
theorem ridgeNormalEquations_gnRidgeStep
    (J : EuclideanSpace ℝ (Fin p) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) {μ : ℝ} (hμ : 0 < μ)
    (r : EuclideanSpace ℝ (Fin N)) :
    (J.adjoint ∘ₗ J + μ • (LinearMap.id : Module.End ℝ (EuclideanSpace ℝ (Fin p))))
        (gnRidgeStep J μ r) =
      J.adjoint r := by
  rw [gnRidgeStep_def, map_sum]
  conv_rhs => rw [← J.rightSingularBasis.sum_repr' (J.adjoint r)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hTi :
      (J.adjoint ∘ₗ J + μ • (LinearMap.id : Module.End ℝ (EuclideanSpace ℝ (Fin p))))
          (J.rightSingularBasis i) =
        (J.singularValues i ^ 2 + μ) • J.rightSingularBasis i := by
    rw [LinearMap.add_apply, J.adjoint_comp_self_rightSingularBasis i,
      RCLike.ofReal_real_eq_id, id_eq, LinearMap.smul_apply, LinearMap.id_apply, ← add_smul]
  have hadj_inner :
      ⟪J.rightSingularBasis i, J.adjoint r⟫_ℝ =
        J.singularValues i * ⟪J.leftSingularVector i, r⟫_ℝ := by
    rw [LinearMap.adjoint_inner_right, J.apply_rightSingularBasis i,
      RCLike.ofReal_real_eq_id, id_eq, inner_smul_left, RCLike.conj_to_real]
  have hdenom : J.singularValues i ^ 2 + μ ≠ 0 := by positivity
  rw [LinearMap.map_smul, LinearMap.map_smul, hTi, hadj_inner, smul_smul, smul_smul]
  congr 1
  field_simp [hdenom]

private lemma eq_of_ridgeNormalEquations_eq
    (J : EuclideanSpace ℝ (Fin p) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) {μ : ℝ} (hμ : 0 < μ)
    {ξ η : EuclideanSpace ℝ (Fin p)}
    (h : (J.adjoint ∘ₗ J + μ • (LinearMap.id : Module.End ℝ (EuclideanSpace ℝ (Fin p)))) ξ =
      (J.adjoint ∘ₗ J + μ • (LinearMap.id : Module.End ℝ (EuclideanSpace ℝ (Fin p)))) η) :
    ξ = η := by
  set T : Module.End ℝ (EuclideanSpace ℝ (Fin p)) :=
    J.adjoint ∘ₗ J + μ • (LinearMap.id : Module.End ℝ (EuclideanSpace ℝ (Fin p)))
  have hsub : T (ξ - η) = 0 := by rw [map_sub, h, sub_self]
  have hinner : ⟪ξ - η, T (ξ - η)⟫_ℝ = 0 := by rw [hsub, inner_zero_right]
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
    inner_add_right, LinearMap.adjoint_inner_right, inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hinner
  have hsq : ‖ξ - η‖ ^ 2 = 0 := by
    nlinarith [sq_nonneg ‖J (ξ - η)‖, sq_nonneg ‖ξ - η‖]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))

/-- Characterization of the ridge normal equations for $\mu > 0$: $(J^\top J + \mu I) \xi =
J^\top r$ holds if and only if $\xi = \xi_{\mathrm{ridge}}$. -/
theorem ridgeNormalEquations_iff_eq_gnRidgeStep
    (J : EuclideanSpace ℝ (Fin p) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) {μ : ℝ} (hμ : 0 < μ)
    (r : EuclideanSpace ℝ (Fin N)) (ξ : EuclideanSpace ℝ (Fin p)) :
    (J.adjoint ∘ₗ J + μ • (LinearMap.id : Module.End ℝ (EuclideanSpace ℝ (Fin p)))) ξ =
        J.adjoint r ↔
      ξ = gnRidgeStep J μ r :=
  ⟨fun h ↦ eq_of_ridgeNormalEquations_eq J hμ
      (h.trans (ridgeNormalEquations_gnRidgeStep J hμ r).symm),
    fun h ↦ h ▸ ridgeNormalEquations_gnRidgeStep J hμ r⟩

/-- Existence and uniqueness of the solution to the Tikhonov/ridge normal equations
$(J^\top J + \mu I) \xi = J^\top r$ for $\mu > 0$, realized by `gnRidgeStep J μ r`. -/
theorem existsUnique_ridgeNormalEquations
    (J : EuclideanSpace ℝ (Fin p) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) {μ : ℝ} (hμ : 0 < μ)
    (r : EuclideanSpace ℝ (Fin N)) :
    ∃! ξ : EuclideanSpace ℝ (Fin p),
      (J.adjoint ∘ₗ J + μ • (LinearMap.id : Module.End ℝ (EuclideanSpace ℝ (Fin p)))) ξ =
        J.adjoint r :=
  ⟨gnRidgeStep J μ r, ridgeNormalEquations_gnRidgeStep J hμ r,
    fun _ h ↦ (ridgeNormalEquations_iff_eq_gnRidgeStep J hμ r _).mp h⟩

/-- Exact strong-convexity quadratic decomposition of the ridge Gauss--Newton objective around
`gnRidgeStep J μ r` for $\mu > 0$. -/
theorem gnRidgeObjective_eq_add
    (J : EuclideanSpace ℝ (Fin p) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) {μ : ℝ} (hμ : 0 < μ)
    (r : EuclideanSpace ℝ (Fin N)) (ξ : EuclideanSpace ℝ (Fin p)) :
    (1 / 2 : ℝ) * ‖r - J ξ‖ ^ 2 + (μ / 2 : ℝ) * ‖ξ‖ ^ 2 =
      ((1 / 2 : ℝ) * ‖r - J (gnRidgeStep J μ r)‖ ^ 2 +
          (μ / 2 : ℝ) * ‖gnRidgeStep J μ r‖ ^ 2) +
        (1 / 2 : ℝ) * ‖J (ξ - gnRidgeStep J μ r)‖ ^ 2 +
        (μ / 2 : ℝ) * ‖ξ - gnRidgeStep J μ r‖ ^ 2 := by
  set ξ₀ := gnRidgeStep J μ r
  set δ := ξ - ξ₀
  have hξ : ξ = ξ₀ + δ := (add_sub_cancel ξ₀ ξ).symm
  have hres : r - J ξ = (r - J ξ₀) - J δ := by
    rw [hξ, map_add, sub_add_eq_sub_sub]
  have hnorm_res : ‖r - J ξ‖ ^ 2 =
      ‖r - J ξ₀‖ ^ 2 - 2 * ⟪r - J ξ₀, J δ⟫_ℝ + ‖J δ‖ ^ 2 := by
    rw [hres, norm_sub_sq_real]
  have hnorm_xi : ‖ξ‖ ^ 2 = ‖ξ₀‖ ^ 2 + 2 * ⟪ξ₀, δ⟫_ℝ + ‖δ‖ ^ 2 := by
    conv_lhs => rw [hξ]
    exact norm_add_sq_real ξ₀ δ
  have hlin : ⟪r - J ξ₀, J δ⟫_ℝ = μ * ⟪ξ₀, δ⟫_ℝ := by
    have hnorm_eq := ridgeNormalEquations_gnRidgeStep J hμ r
    rw [← LinearMap.adjoint_inner_left, map_sub, ← LinearMap.comp_apply]
    have hJadj : J.adjoint r - (J.adjoint ∘ₗ J) ξ₀ = μ • ξ₀ := by
      rw [← hnorm_eq, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
        add_sub_cancel_left]
    rw [hJadj, inner_smul_left, RCLike.conj_to_real]
  rw [hnorm_res, hnorm_xi, hlin]
  ring

/-- For $\mu > 0$, `gnRidgeStep J μ r` globally minimizes the Tikhonov/ridge Gauss--Newton
objective $\xi \mapsto \frac{1}{2} \|r - J \xi\|_{\mathbb{R}^N}^2 + \frac{\mu}{2}
\|\xi\|_{\mathbb{R}^p}^2$. -/
theorem gnRidgeObjective_gnRidgeStep_le
    (J : EuclideanSpace ℝ (Fin p) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) {μ : ℝ} (hμ : 0 < μ)
    (r : EuclideanSpace ℝ (Fin N)) (ξ : EuclideanSpace ℝ (Fin p)) :
    (1 / 2 : ℝ) * ‖r - J (gnRidgeStep J μ r)‖ ^ 2 + (μ / 2 : ℝ) * ‖gnRidgeStep J μ r‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖r - J ξ‖ ^ 2 + (μ / 2 : ℝ) * ‖ξ‖ ^ 2 := by
  rw [gnRidgeObjective_eq_add J hμ r ξ]
  have h1 : 0 ≤ (1 / 2 : ℝ) * ‖J (ξ - gnRidgeStep J μ r)‖ ^ 2 := by positivity
  have h2 : 0 ≤ (μ / 2 : ℝ) * ‖ξ - gnRidgeStep J μ r‖ ^ 2 := by positivity
  linarith

/-- For $\mu > 0$, a vector $\xi \in \mathbb{R}^p$ is a global minimizer of
$\eta \mapsto \frac{1}{2} \|r - J \eta\|_{\mathbb{R}^N}^2 + \frac{\mu}{2}
\|\eta\|_{\mathbb{R}^p}^2$ if and only if $\xi = \xi_{\mathrm{ridge}}$. -/
theorem forall_gnRidgeObjective_le_iff_eq_gnRidgeStep
    (J : EuclideanSpace ℝ (Fin p) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) {μ : ℝ} (hμ : 0 < μ)
    (r : EuclideanSpace ℝ (Fin N)) (ξ : EuclideanSpace ℝ (Fin p)) :
    (∀ η : EuclideanSpace ℝ (Fin p),
        (1 / 2 : ℝ) * ‖r - J ξ‖ ^ 2 + (μ / 2 : ℝ) * ‖ξ‖ ^ 2 ≤
          (1 / 2 : ℝ) * ‖r - J η‖ ^ 2 + (μ / 2 : ℝ) * ‖η‖ ^ 2) ↔
      ξ = gnRidgeStep J μ r := by
  constructor
  · intro hmin
    have hle := hmin (gnRidgeStep J μ r)
    rw [gnRidgeObjective_eq_add J hμ r ξ] at hle
    have h1 : 0 ≤ (1 / 2 : ℝ) * ‖J (ξ - gnRidgeStep J μ r)‖ ^ 2 := by positivity
    have h2 : (μ / 2 : ℝ) * ‖ξ - gnRidgeStep J μ r‖ ^ 2 ≤ 0 := by linarith
    have hsq0 : ‖ξ - gnRidgeStep J μ r‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖ξ - gnRidgeStep J μ r‖]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))
  · rintro rfl η
    exact gnRidgeObjective_gnRidgeStep_le J hμ r η

/-- Existence and uniqueness of the global minimizer of the Tikhonov/ridge Gauss--Newton objective
for $\mu > 0$, realized by `gnRidgeStep J μ r`. -/
theorem existsUnique_gnRidgeStep_minimizer
    (J : EuclideanSpace ℝ (Fin p) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) {μ : ℝ} (hμ : 0 < μ)
    (r : EuclideanSpace ℝ (Fin N)) :
    ∃! ξ : EuclideanSpace ℝ (Fin p),
      ∀ η : EuclideanSpace ℝ (Fin p),
        (1 / 2 : ℝ) * ‖r - J ξ‖ ^ 2 + (μ / 2 : ℝ) * ‖ξ‖ ^ 2 ≤
          (1 / 2 : ℝ) * ‖r - J η‖ ^ 2 + (μ / 2 : ℝ) * ‖η‖ ^ 2 :=
  ⟨gnRidgeStep J μ r, gnRidgeObjective_gnRidgeStep_le J hμ r,
    fun _ h ↦ (forall_gnRidgeObjective_le_iff_eq_gnRidgeStep J hμ r _).mp h⟩

end SVDSolvers

end Papers.arxiv_2609_20641
