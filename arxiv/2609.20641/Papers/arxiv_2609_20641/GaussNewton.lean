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

public import PaperLib.Analysis.InnerProductSpace.MoorePenrose
public import Papers.arxiv_2609_20641.Basic

/-!
# Finite-Dimensional, Functional, and Weak Petrov--Galerkin Gauss--Newton Methods

This module formalizes Section 3 of `arXiv:2609.20641v1`, connecting nonlinear least-squares
Gauss--Newton optimization with Petrov--Galerkin discretizations of functional and weak elliptic
equations:

1. **Finite-dimensional Gauss--Newton** (§3.1): discrete residuals $b_\theta = \varrho_\theta - y$,
   nonlinear least-squares losses $\ell(\theta) = \frac{1}{2} \|b_\theta\|_{\mathbb{R}^N}^2$,
   Jacobians $J_\theta = \mathrm{d}\varrho_\theta$, first-order asymptotic expansion
   $b_{\theta - \xi} = b_\theta - J_\theta \xi + o(\|\xi\|)$, local Gauss--Newton minimizers
   `IsGNStep`, equivalent characterizations via column testing, normal equations
   $J_\theta^\top J_\theta \xi = J_\theta^\top b_\theta$, and Euclidean orthogonal projection onto
   $\mathrm{Im}(J_\theta)$, and the unique minimum-norm Moore--Penrose correction
   $\xi_\theta^{\mathrm{GN}} = J_\theta^\dagger b_\theta$.
2. **Discretized functional Gauss--Newton and Petrov--Galerkin equivalence** (§3.2): first-order
   functional residual expansion $r_{\theta - \xi} = r_\theta - \mathrm{d}v_\theta[\xi] +
   o(\|\xi\|)$, measurement-discretized Gauss--Newton steps `IsDiscretizedGNStep` and Moore--Penrose
   corrections `discretizedGNCorrection`, equivalence with Petrov--Galerkin testing when
   measurements arise from a bilinear pairing $\langle \cdot, \cdot \rangle_{\mathcal{H} \times
   \mathcal{Z}}$, unique Riesz representers on the finite-dimensional extended tangent space
   $\overline{T_\theta \mathcal{M}_v}$, and exact reduction to ordinary Gauss--Newton for global
   observation maps $\mathcal{E}_\Lambda$ and discrete compound models $\varrho^\Lambda =
   \mathcal{E}_\Lambda \circ v$.
3. **Weak elliptic formulations and Green sections** (§3.3): elliptic compound models
   $\Gamma^A = \mathfrak{L}_a \circ v : \mathbb{R}^p \to V'$, existence and uniqueness of local
   Green sections $\mathfrak{g}_{\theta, x} \in \overline{T_\theta \mathcal{M}_v}$ via discrete
   Lax--Milgram on $\mathrm{span}\{v_\theta - u\} + T_\theta \mathcal{M}_v$, the Green
   interpolation condition transforming weak PDE residual tests into solution-space evaluations,
   general weak residual vectors $b_\theta^Z$ and Jacobians $J_\theta^Z$, the global Green-lift
   measurement identity $\lambda_i(\mathrm{d}v_\theta[\xi]) = \lambda_i(v_\theta - u)$, and
   concrete specialization to $H_0^1(\Omega)$ (`TauCeti.W1p0 volume Omega 2`) with
   `TauCeti.PDE.energyFormH1L0` and $L^2(\Omega)$ forcing `TauCeti.PDE.dirichletForcing`.

## Main declarations

* `gnFiniteResidual`, `gnFiniteLoss`,
  `gnFiniteJacobian`, `IsGNStep`,
  `gnCorrection`: finite-dimensional Gauss--Newton residual, loss, Jacobian,
  optimality predicate, and minimum-norm Moore--Penrose update.
* `IsDiscretizedGNStep`, `discretizedGNCorrection`,
  `pairingMeasurement`, `rieszMeasurementRepresenter`,
  `observationCLM`, `globalDiscreteModel`: functional
  Gauss--Newton discretization, Petrov--Galerkin pairing measurements, Riesz representers on
  extended tangent spaces, and global discrete compound models.
* `ellipticCompoundModel`, `localGreenSection`,
  `weakTestMeasurement`, `weakResidualVec`,
  `weakJacobianMatrix`, `weakJacobian`,
  `sobolevEnergyFormL0`, `sobolevDirichletForcing`: weak
  elliptic compound models, local Green sections, weak Petrov--Galerkin residual and Jacobian
  operators, and concrete $H_0^1(\Omega)$ Sobolev specializations.

## Source correspondence

* `main.tex` (`arXiv:2609.20641v1`):
  * `\label{subsec:gauss-newton-finite-dimensional}`, `\label{eq:gn-finite-loss}`:
    `gnFiniteResidual`, `gnFiniteLoss`, `gnFiniteJacobian`.
  * `\label{eq:gn-finite-linearization}`: `gnFiniteResidual_sub_isLittleO`.
  * `\label{eq:gn-finite-minimization}`, `\label{eq:gn-finite-pseudoinverse}`: `IsGNStep`,
    `isGNStep_iff_forall_norm_sub_le`, `isGNStep_iff_forall_inner_single_eq_zero`,
    `isGNStep_iff_adjoint_apply_eq`, `isGNStep_iff_apply_eq_starProjection`, `gnCorrection`,
    `gnCorrection_eq_moorePenrose_apply`, `isGNStep_gnCorrection`,
    `gnFiniteJacobian_gnCorrection_eq_starProjection`, `norm_gnCorrection_le_of_isGNStep`,
    `existsUnique_minNorm_isGNStep`.
  * `\label{subsec:discretized-functional-gn}`, `\label{eq:discretized-gn-pseudoinverse}`:
    `functionalResidual_sub_isLittleO`, `functionalResidual_mem_paramTangentSpace_iff`,
    `IsDiscretizedGNStep`, `discretizedGNCorrection`, `isDiscretizedGNStep_discretizedGNCorrection`,
    `discreteFunctionalJacobian_discretizedGNCorrection_eq_starProjection`,
    `existsUnique_minNorm_isDiscretizedGNStep`.
  * `\label{eq:measurement-test-pairing}`,
    `\label{eq:discrete-compound-model}`: `pairingMeasurement`,
    `discreteFunctionalJacobian_eq_discreteFunctionalResidual_iff_pair_eq_zero`,
    `rieszMeasurementRepresenter`, `existsUnique_rieszMeasurementRepresenter`,
    `discreteFunctionalJacobian_eq_discreteFunctionalResidual_iff_riesz`, `observationCLM`,
    `restrictMeasurement`, `globalDiscreteModel`, `gnFiniteResidual_globalDiscreteModel`,
    `gnFiniteJacobian_globalDiscreteModel`, `gnCorrection_globalDiscreteModel`.
  * `\label{subsec:gn-weak-formulations}`, `\label{eq:green-interpolation-condition}`:
    `ellipticCompoundModel`, `functionalResidual_ellipticCompoundModel`,
    `fderiv_ellipticCompoundModel`, `localGreenSection`, `existsUnique_localGreenSection`,
    `green_interpolation_condition_iff`.
  * `\label{subsubsec:general-weak-test-functions}`, `\label{eq:green-lift-measurement-correction}`:
    `weak_petrov_galerkin_iff`, `weakTestMeasurement`, `weakResidualVec`, `weakJacobianMatrix`,
    `weakJacobian`, `weakResidualVec_eq_discreteFunctionalResidual`,
    `weakJacobian_eq_discreteFunctionalJacobian`, `greenLift_measurement_correction_iff`,
    `sobolevEnergyFormL0`, `sobolevDirichletForcing`,
    `weakResidualVec_energyFormH1L0_dirichletForcing_eq_setIntegral`,
    `weakResidualVec_energyFormH1L0_eq_discreteFunctionalResidual`,
    `weakJacobianMatrix_energyFormH1L0_apply_eq_setIntegral`,
    `weakJacobian_energyFormH1L0_eq_discreteFunctionalJacobian`,
    `greenLift_energyFormH1L0_dirichletForcing_correction_iff`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped Asymptotics InnerProductSpace

namespace Papers.arxiv_2609_20641


/-! ### Private Least-Squares and Linearization Helpers -/

section Helpers

private lemma half_mul_sq_le_half_mul_sq_iff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (1 / 2 : ℝ) * a ^ 2 ≤ (1 / 2 : ℝ) * b ^ 2 ↔ a ≤ b := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hsq : a ^ 2 ≤ b ^ 2 := by linarith
    nlinarith
  · have hsq : a ^ 2 ≤ b ^ 2 := by nlinarith
    linarith

private lemma forall_half_norm_sub_sq_le_iff {p N : ℕ}
    (J : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (b : EuclideanSpace ℝ (Fin N)) (ξ : EuclideanSpace ℝ (Fin p)) :
    (∀ η : EuclideanSpace ℝ (Fin p),
        (1 / 2 : ℝ) * ‖b - J ξ‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖b - J η‖ ^ 2) ↔
      ∀ η : EuclideanSpace ℝ (Fin p), ‖J ξ - b‖ ≤ ‖J η - b‖ := by
  refine forall_congr' fun η ↦ ?_
  rw [half_mul_sq_le_half_mul_sq_iff (norm_nonneg _) (norm_nonneg _),
    norm_sub_rev b (J ξ), norm_sub_rev b (J η)]

private lemma sub_fderiv_isLittleO_nhds_zero {p : ℕ} {ℋ : Type*}
    [NormedAddCommGroup ℋ] [NormedSpace ℝ ℋ]
    {v : EuclideanSpace ℝ (Fin p) → ℋ} {θ : EuclideanSpace ℝ (Fin p)} (y : ℋ)
    (hv : DifferentiableAt ℝ v θ) :
    (fun ξ ↦ (v (θ - ξ) - y) - ((v θ - y) - fderiv ℝ v θ ξ)) =o[nhds 0] id := by
  have hf : (fun h ↦ v (θ + h) - v θ - fderiv ℝ v θ h) =o[nhds 0] id :=
    hasFDerivAt_iff_isLittleO_nhds_zero.mp hv.hasFDerivAt
  have hneg : Filter.Tendsto (fun ξ : EuclideanSpace ℝ (Fin p) ↦ -ξ) (nhds 0) (nhds 0) := by
    simpa only [neg_zero] using continuous_neg.tendsto (0 : EuclideanSpace ℝ (Fin p))
  refine (hf.comp_tendsto hneg).neg_right.congr'
    (Filter.Eventually.of_forall fun ξ ↦ ?_) (Filter.Eventually.of_forall fun ξ ↦ neg_neg ξ)
  simp only [Function.comp_apply, sub_eq_add_neg, map_neg]
  abel

end Helpers

/-! ### 1. Finite-Dimensional Gauss--Newton Optimization (§3.1) -/

section FiniteDimensionalGN

variable {p N : ℕ}

/-- The finite-dimensional residual vector $b_\theta = \varrho_\theta - y \in \mathbb{R}^N$ of a
discrete parametric model $\varrho : \mathbb{R}^p \to \mathbb{R}^N$ relative to $y \in
\mathbb{R}^N$. -/
def gnFiniteResidual (ϱ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin N))
    (y : EuclideanSpace ℝ (Fin N)) (θ : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin N) :=
  ϱ θ - y

theorem gnFiniteResidual_def (ϱ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin N))
    (y : EuclideanSpace ℝ (Fin N)) :
    gnFiniteResidual ϱ y = fun θ ↦ ϱ θ - y := by rfl

@[simp, grind =]
theorem gnFiniteResidual_apply (ϱ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin N))
    (y : EuclideanSpace ℝ (Fin N)) (θ : EuclideanSpace ℝ (Fin p)) :
    gnFiniteResidual ϱ y θ = ϱ θ - y := by rfl

/-- The finite-dimensional nonlinear least-squares loss
$\ell(\theta) = \frac{1}{2} \|\varrho_\theta - y\|_{\mathbb{R}^N}^2$. -/
def gnFiniteLoss (ϱ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin N))
    (y : EuclideanSpace ℝ (Fin N)) (θ : EuclideanSpace ℝ (Fin p)) : ℝ :=
  (1 / 2 : ℝ) * ‖gnFiniteResidual ϱ y θ‖ ^ 2

theorem gnFiniteLoss_def (ϱ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin N))
    (y : EuclideanSpace ℝ (Fin N)) :
    gnFiniteLoss ϱ y = fun θ ↦ (1 / 2 : ℝ) * ‖gnFiniteResidual ϱ y θ‖ ^ 2 := by rfl

@[simp, grind =]
theorem gnFiniteLoss_apply (ϱ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin N))
    (y : EuclideanSpace ℝ (Fin N)) (θ : EuclideanSpace ℝ (Fin p)) :
    gnFiniteLoss ϱ y θ = (1 / 2 : ℝ) * ‖ϱ θ - y‖ ^ 2 := by rfl

/-- Nonnegativity of the nonlinear least-squares loss `gnFiniteLoss`. -/
theorem gnFiniteLoss_nonneg (ϱ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin N))
    (y : EuclideanSpace ℝ (Fin N)) (θ : EuclideanSpace ℝ (Fin p)) :
    0 ≤ gnFiniteLoss ϱ y θ := by
  rw [gnFiniteLoss_apply]
  positivity

/-- The nonlinear least-squares loss vanishes at $\theta$ if and only if $\varrho_\theta = y$. -/
theorem gnFiniteLoss_eq_zero_iff (ϱ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin N))
    (y : EuclideanSpace ℝ (Fin N)) (θ : EuclideanSpace ℝ (Fin p)) :
    gnFiniteLoss ϱ y θ = 0 ↔ ϱ θ = y := by
  simp [gnFiniteLoss_apply, sub_eq_zero]

/-- The Jacobian operator $J_\theta = \mathrm{d}\varrho_\theta : \mathbb{R}^p \to_L \mathbb{R}^N$
of a discrete model $\varrho$ at $\theta \in \mathbb{R}^p$. -/
def gnFiniteJacobian (ϱ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin N))
    (θ : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  fderiv ℝ ϱ θ

theorem gnFiniteJacobian_def (ϱ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin N))
    (θ : EuclideanSpace ℝ (Fin p)) :
    gnFiniteJacobian ϱ θ = fderiv ℝ ϱ θ := by rfl

@[simp, grind =]
theorem gnFiniteJacobian_apply (ϱ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin N))
    (θ ξ : EuclideanSpace ℝ (Fin p)) :
    gnFiniteJacobian ϱ θ ξ = fderiv ℝ ϱ θ ξ := by rfl

/-- The range $\mathrm{Im}(J_\theta)$ of the Jacobian equals the linear span of its columns
$\{J_\theta e_j \mid j \in \mathrm{Fin}\,p\}$. -/
theorem range_gnFiniteJacobian_eq_span
    (ϱ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin N))
    (θ : EuclideanSpace ℝ (Fin p)) :
    (gnFiniteJacobian ϱ θ).range =
      Submodule.span ℝ
        (Set.range fun j : Fin p ↦ gnFiniteJacobian ϱ θ (EuclideanSpace.single j 1)) := by
  have hcol : paramDeriv ϱ θ =
      fun j : Fin p ↦ fderiv ℝ ϱ θ (EuclideanSpace.single j 1) :=
    funext fun j ↦ paramDeriv_def ϱ θ j
  rw [gnFiniteJacobian_def, ← paramTangentSpace_def, paramTangentSpace_eq_span_paramDeriv, hcol]

/-- First-order Taylor linearization $b_{\theta - \xi} = b_\theta - J_\theta \xi + o(\|\xi\|)$ of
the discrete residual under differentiability of $\varrho$ at $\theta$. -/
theorem gnFiniteResidual_sub_isLittleO
    {ϱ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin N)}
    {θ : EuclideanSpace ℝ (Fin p)} (y : EuclideanSpace ℝ (Fin N))
    (hϱ : DifferentiableAt ℝ ϱ θ) :
    (fun ξ ↦ gnFiniteResidual ϱ y (θ - ξ) - (gnFiniteResidual ϱ y θ - gnFiniteJacobian ϱ θ ξ))
      =o[nhds 0] id :=
  sub_fderiv_isLittleO_nhds_zero y hϱ

/-- Local Gauss--Newton optimality predicate: $\xi \in \mathbb{R}^p$ minimizes the linearized
least-squares objective $\eta \mapsto \frac{1}{2} \|b_\theta - J_\theta \eta\|_{\mathbb{R}^N}^2$. -/
def IsGNStep (ϱ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin N))
    (y : EuclideanSpace ℝ (Fin N)) (θ ξ : EuclideanSpace ℝ (Fin p)) : Prop :=
  ∀ η : EuclideanSpace ℝ (Fin p),
    (1 / 2 : ℝ) * ‖gnFiniteResidual ϱ y θ - gnFiniteJacobian ϱ θ ξ‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖gnFiniteResidual ϱ y θ - gnFiniteJacobian ϱ θ η‖ ^ 2

theorem isGNStep_def (ϱ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin N))
    (y : EuclideanSpace ℝ (Fin N)) (θ ξ : EuclideanSpace ℝ (Fin p)) :
    IsGNStep ϱ y θ ξ =
      (∀ η : EuclideanSpace ℝ (Fin p),
        (1 / 2 : ℝ) * ‖gnFiniteResidual ϱ y θ - gnFiniteJacobian ϱ θ ξ‖ ^ 2 ≤
          (1 / 2 : ℝ) * ‖gnFiniteResidual ϱ y θ - gnFiniteJacobian ϱ θ η‖ ^ 2) := by rfl

@[simp, grind =]
theorem isGNStep_iff {ϱ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin N)}
    {y : EuclideanSpace ℝ (Fin N)} {θ ξ : EuclideanSpace ℝ (Fin p)} :
    IsGNStep ϱ y θ ξ ↔
      ∀ η : EuclideanSpace ℝ (Fin p),
        (1 / 2 : ℝ) * ‖gnFiniteResidual ϱ y θ - gnFiniteJacobian ϱ θ ξ‖ ^ 2 ≤
          (1 / 2 : ℝ) * ‖gnFiniteResidual ϱ y θ - gnFiniteJacobian ϱ θ η‖ ^ 2 := by rfl

/-- Norm-minimization characterization of `IsGNStep`: $\xi$ is a Gauss--Newton step if and only if
$\|J_\theta \xi - b_\theta\| \le \|J_\theta \eta - b_\theta\|$ for every $\eta \in \mathbb{R}^p$. -/
theorem isGNStep_iff_forall_norm_sub_le
    (ϱ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin N))
    (y : EuclideanSpace ℝ (Fin N)) (θ ξ : EuclideanSpace ℝ (Fin p)) :
    IsGNStep ϱ y θ ξ ↔
      ∀ η : EuclideanSpace ℝ (Fin p),
        ‖gnFiniteJacobian ϱ θ ξ - gnFiniteResidual ϱ y θ‖ ≤
          ‖gnFiniteJacobian ϱ θ η - gnFiniteResidual ϱ y θ‖ := by
  rw [isGNStep_def]
  exact forall_half_norm_sub_sq_le_iff (gnFiniteJacobian ϱ θ) (gnFiniteResidual ϱ y θ) ξ

/-- Normal-equation characterization of `IsGNStep`: $\xi$ is a Gauss--Newton step if and only if
$J_\theta^\top J_\theta \xi = J_\theta^\top b_\theta$. -/
theorem isGNStep_iff_adjoint_apply_eq
    (ϱ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin N))
    (y : EuclideanSpace ℝ (Fin N)) (θ ξ : EuclideanSpace ℝ (Fin p)) :
    IsGNStep ϱ y θ ξ ↔
      (gnFiniteJacobian ϱ θ).adjoint (gnFiniteJacobian ϱ θ ξ) =
        (gnFiniteJacobian ϱ θ).adjoint (gnFiniteResidual ϱ y θ) := by
  rw [isGNStep_iff_forall_norm_sub_le]
  have hrev :
      (∀ η : EuclideanSpace ℝ (Fin p),
          ‖gnFiniteJacobian ϱ θ ξ - gnFiniteResidual ϱ y θ‖ ≤
            ‖gnFiniteJacobian ϱ θ η - gnFiniteResidual ϱ y θ‖) ↔
        ∀ η : EuclideanSpace ℝ (Fin p),
          ‖gnFiniteResidual ϱ y θ - gnFiniteJacobian ϱ θ ξ‖ ≤
            ‖gnFiniteResidual ϱ y θ - gnFiniteJacobian ϱ θ η‖ := by
    simp only [norm_sub_rev]
  rw [hrev,
    (gnFiniteJacobian ϱ θ).forall_norm_sub_apply_le_iff_adjoint_apply_sub_eq_zero
      (gnFiniteResidual ϱ y θ) ξ,
    map_sub, sub_eq_zero, eq_comm]

/-- Column-testing optimality characterization of `IsGNStep`: $\xi$ is a Gauss--Newton step if and
only if the linearized residual $b_\theta - J_\theta \xi$ is orthogonal in $\mathbb{R}^N$ to every
Jacobian column $J_\theta e_j$. -/
theorem isGNStep_iff_forall_inner_single_eq_zero
    (ϱ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin N))
    (y : EuclideanSpace ℝ (Fin N)) (θ ξ : EuclideanSpace ℝ (Fin p)) :
    IsGNStep ϱ y θ ξ ↔
      ∀ j : Fin p,
        ⟪gnFiniteJacobian ϱ θ (EuclideanSpace.single j 1),
          gnFiniteResidual ϱ y θ - gnFiniteJacobian ϱ θ ξ⟫_ℝ = 0 := by
  rw [isGNStep_iff_adjoint_apply_eq, eq_comm, ← sub_eq_zero, ← map_sub]
  set w : EuclideanSpace ℝ (Fin p) :=
    (gnFiniteJacobian ϱ θ).adjoint (gnFiniteResidual ϱ y θ - gnFiniteJacobian ϱ θ ξ)
  have hsingle : ∀ j : Fin p,
      ⟪gnFiniteJacobian ϱ θ (EuclideanSpace.single j 1),
        gnFiniteResidual ϱ y θ - gnFiniteJacobian ϱ θ ξ⟫_ℝ = w j := fun j ↦ by
    rw [← ContinuousLinearMap.adjoint_inner_right]
    simp [w, EuclideanSpace.inner_single_left]
  simp_rw [hsingle]
  exact ⟨fun hw j ↦ by simp [hw], fun hj ↦ by ext j; exact hj j⟩

/-- Euclidean orthogonal-projection characterization of `IsGNStep`: $\xi$ is a Gauss--Newton step
if and only if $J_\theta \xi = \Pi_{\mathrm{Im}(J_\theta)} b_\theta$. -/
theorem isGNStep_iff_apply_eq_starProjection
    (ϱ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin N))
    (y : EuclideanSpace ℝ (Fin N)) (θ ξ : EuclideanSpace ℝ (Fin p)) :
    IsGNStep ϱ y θ ξ ↔
      gnFiniteJacobian ϱ θ ξ =
        (gnFiniteJacobian ϱ θ).range.starProjection (gnFiniteResidual ϱ y θ) := by
  have : CompleteSpace (gnFiniteJacobian ϱ θ).range :=
    (Submodule.isClosed_of_finiteDimensional _).completeSpace_coe
  exact (isGNStep_iff_forall_norm_sub_le ϱ y θ ξ).trans
    ((gnFiniteJacobian ϱ θ).norm_sub_le_iff_apply_eq_starProjection ξ (gnFiniteResidual ϱ y θ))

/-- The minimum-norm Moore--Penrose Gauss--Newton parameter correction
$\xi_\theta^{\mathrm{GN}} = J_\theta^\dagger b_\theta \in \mathbb{R}^p$. -/
def gnCorrection (ϱ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin N))
    (y : EuclideanSpace ℝ (Fin N)) (θ : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin p) :=
  (gnFiniteJacobian ϱ θ).toLinearMap.moorePenroseInverse (gnFiniteResidual ϱ y θ)

theorem gnCorrection_def (ϱ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin N))
    (y : EuclideanSpace ℝ (Fin N)) (θ : EuclideanSpace ℝ (Fin p)) :
    gnCorrection ϱ y θ =
      (gnFiniteJacobian ϱ θ).toLinearMap.moorePenroseInverse (gnFiniteResidual ϱ y θ) := by rfl

/-- Agreement of `gnCorrection` with the bounded Hilbert-space Moore--Penrose operator
`ContinuousLinearMap.moorePenrose` applied to `gnFiniteResidual ϱ y θ`. -/
theorem gnCorrection_eq_moorePenrose_apply
    (ϱ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin N))
    (y : EuclideanSpace ℝ (Fin N)) (θ : EuclideanSpace ℝ (Fin p))
    (hJ : IsClosed ((gnFiniteJacobian ϱ θ).range : Set (EuclideanSpace ℝ (Fin N)))) :
    gnCorrection ϱ y θ =
      (gnFiniteJacobian ϱ θ).moorePenrose hJ (gnFiniteResidual ϱ y θ) := by
  rw [gnCorrection_def, ← (gnFiniteJacobian ϱ θ).moorePenrose_eq_linearMap_moorePenroseInverse hJ]
  rfl

/-- The Moore--Penrose correction `gnCorrection ϱ y θ` is a Gauss--Newton step. -/
theorem isGNStep_gnCorrection
    (ϱ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin N))
    (y : EuclideanSpace ℝ (Fin N)) (θ : EuclideanSpace ℝ (Fin p)) :
    IsGNStep ϱ y θ (gnCorrection ϱ y θ) := by
  have hJ : IsClosed ((gnFiniteJacobian ϱ θ).range : Set (EuclideanSpace ℝ (Fin N))) :=
    Submodule.isClosed_of_finiteDimensional _
  rw [gnCorrection_eq_moorePenrose_apply ϱ y θ hJ, isGNStep_iff_forall_norm_sub_le]
  exact (gnFiniteJacobian ϱ θ).moorePenrose_isLeastSquares hJ (gnFiniteResidual ϱ y θ)

/-- Applying the Jacobian $J_\theta$ to `gnCorrection ϱ y θ` produces the orthogonal projection of
the residual $b_\theta$ onto $\mathrm{Im}(J_\theta)$. -/
theorem gnFiniteJacobian_gnCorrection_eq_starProjection
    (ϱ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin N))
    (y : EuclideanSpace ℝ (Fin N)) (θ : EuclideanSpace ℝ (Fin p)) :
    gnFiniteJacobian ϱ θ (gnCorrection ϱ y θ) =
      (gnFiniteJacobian ϱ θ).range.starProjection (gnFiniteResidual ϱ y θ) :=
  (isGNStep_iff_apply_eq_starProjection ϱ y θ (gnCorrection ϱ y θ)).mp
    (isGNStep_gnCorrection ϱ y θ)

/-- Every Gauss--Newton step $\xi$ has Euclidean norm at least `‖gnCorrection ϱ y θ‖`. -/
theorem norm_gnCorrection_le_of_isGNStep
    {ϱ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin N)}
    {y : EuclideanSpace ℝ (Fin N)} {θ ξ : EuclideanSpace ℝ (Fin p)}
    (hξ : IsGNStep ϱ y θ ξ) :
    ‖gnCorrection ϱ y θ‖ ≤ ‖ξ‖ := by
  have hJ : IsClosed ((gnFiniteJacobian ϱ θ).range : Set (EuclideanSpace ℝ (Fin N))) :=
    Submodule.isClosed_of_finiteDimensional _
  rw [gnCorrection_eq_moorePenrose_apply ϱ y θ hJ]
  exact (gnFiniteJacobian ϱ θ).norm_moorePenrose_le_of_isLeastSquares hJ
    ((isGNStep_iff_forall_norm_sub_le ϱ y θ ξ).mp hξ)

/-- Any Gauss--Newton step $\xi$ with `‖ξ‖ ≤ ‖gnCorrection ϱ y θ‖` equals `gnCorrection ϱ y θ`. -/
theorem eq_gnCorrection_of_isGNStep_of_norm_le
    {ϱ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin N)}
    {y : EuclideanSpace ℝ (Fin N)} {θ ξ : EuclideanSpace ℝ (Fin p)}
    (hξ : IsGNStep ϱ y θ ξ) (hnorm : ‖ξ‖ ≤ ‖gnCorrection ϱ y θ‖) :
    ξ = gnCorrection ϱ y θ := by
  have hJ : IsClosed ((gnFiniteJacobian ϱ θ).range : Set (EuclideanSpace ℝ (Fin N))) :=
    Submodule.isClosed_of_finiteDimensional _
  rw [gnCorrection_eq_moorePenrose_apply ϱ y θ hJ] at hnorm ⊢
  exact (gnFiniteJacobian ϱ θ).eq_moorePenrose_of_isLeastSquares_of_norm_le hJ
    ((isGNStep_iff_forall_norm_sub_le ϱ y θ ξ).mp hξ) hnorm

/-- Existence and uniqueness of the minimum-norm Gauss--Newton parameter correction, realized by
`gnCorrection ϱ y θ`. -/
theorem existsUnique_minNorm_isGNStep
    (ϱ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin N))
    (y : EuclideanSpace ℝ (Fin N)) (θ : EuclideanSpace ℝ (Fin p)) :
    ∃! ξ : EuclideanSpace ℝ (Fin p),
      IsGNStep ϱ y θ ξ ∧ ∀ η : EuclideanSpace ℝ (Fin p), IsGNStep ϱ y θ η → ‖ξ‖ ≤ ‖η‖ :=
  ⟨gnCorrection ϱ y θ,
    ⟨isGNStep_gnCorrection ϱ y θ, fun _ hη ↦ norm_gnCorrection_le_of_isGNStep hη⟩,
    fun _ ⟨hξ, hmin⟩ ↦
      eq_gnCorrection_of_isGNStep_of_norm_le hξ (hmin _ (isGNStep_gnCorrection ϱ y θ))⟩

end FiniteDimensionalGN

/-! ### 2. Discretized Functional Gauss--Newton and Petrov--Galerkin Equivalence (§3.2) -/

section DiscretizedFunctionalGN

variable {p N : ℕ} {ℋ 𝒵 : Type*}
  [NormedAddCommGroup ℋ] [NormedSpace ℝ ℋ]
  [AddCommMonoid 𝒵] [Module ℝ 𝒵]

/-- First-order functional residual expansion
$r_{\theta - \xi} = r_\theta - \mathrm{d}v_\theta[\xi] + o(\|\xi\|)$ for a parametric model
$v : \mathbb{R}^p \to \mathcal{H}$ differentiable at $\theta$. -/
theorem functionalResidual_sub_isLittleO
    {v : EuclideanSpace ℝ (Fin p) → ℋ} {θ : EuclideanSpace ℝ (Fin p)} (y : ℋ)
    (hv : DifferentiableAt ℝ v θ) :
    (fun ξ ↦ functionalResidual v y (θ - ξ) - (functionalResidual v y θ - fderiv ℝ v θ ξ))
      =o[nhds 0] id := by
  simpa only [functionalResidual_apply] using sub_fderiv_isLittleO_nhds_zero y hv

/-- Solvability of the exact linearized functional equation $\mathrm{d}v_\theta[\xi] = r_\theta$
holds if and only if $r_\theta$ lies in the tangent space $T_\theta \mathcal{M}_v$. -/
theorem functionalResidual_mem_paramTangentSpace_iff
    (v : EuclideanSpace ℝ (Fin p) → ℋ) (y : ℋ) (θ : EuclideanSpace ℝ (Fin p)) :
    functionalResidual v y θ ∈ paramTangentSpace v θ ↔
      ∃ ξ : EuclideanSpace ℝ (Fin p), fderiv ℝ v θ ξ = functionalResidual v y θ :=
  mem_paramTangentSpace_iff

/-- The difference $v_\theta - y$ belongs to `extendedTangentSpace v y θ`. -/
theorem sub_mem_extendedTangentSpace_self
    (v : EuclideanSpace ℝ (Fin p) → ℋ) (y : ℋ) (θ : EuclideanSpace ℝ (Fin p)) :
    v θ - y ∈ extendedTangentSpace v y θ := by
  rw [← functionalResidual_apply]
  exact functionalResidual_mem_extendedTangentSpace v y θ

/-- Discretized Gauss--Newton optimality predicate for a functional model $v$, target $y \in
\mathcal{H}$, parameter $\theta \in \mathbb{R}^p$, and measurement family
$\Lambda_\theta : \mathrm{Fin}\,N \to (\overline{T_\theta \mathcal{M}_v})'$. -/
def IsDiscretizedGNStep (v : EuclideanSpace ℝ (Fin p) → ℋ) (y : ℋ)
    (θ : EuclideanSpace ℝ (Fin p))
    (Λ : Fin N → Module.Dual ℝ (extendedTangentSpace v y θ))
    (ξ : EuclideanSpace ℝ (Fin p)) : Prop :=
  ∀ η : EuclideanSpace ℝ (Fin p),
    (1 / 2 : ℝ) * ‖discreteFunctionalResidual v y θ Λ - discreteFunctionalJacobian v y θ Λ ξ‖ ^ 2 ≤
      (1 / 2 : ℝ) *
        ‖discreteFunctionalResidual v y θ Λ - discreteFunctionalJacobian v y θ Λ η‖ ^ 2

theorem isDiscretizedGNStep_def (v : EuclideanSpace ℝ (Fin p) → ℋ) (y : ℋ)
    (θ : EuclideanSpace ℝ (Fin p))
    (Λ : Fin N → Module.Dual ℝ (extendedTangentSpace v y θ))
    (ξ : EuclideanSpace ℝ (Fin p)) :
    IsDiscretizedGNStep v y θ Λ ξ =
      (∀ η : EuclideanSpace ℝ (Fin p),
        (1 / 2 : ℝ) *
            ‖discreteFunctionalResidual v y θ Λ - discreteFunctionalJacobian v y θ Λ ξ‖ ^ 2 ≤
          (1 / 2 : ℝ) *
            ‖discreteFunctionalResidual v y θ Λ - discreteFunctionalJacobian v y θ Λ η‖ ^ 2) := by
  rfl

@[simp, grind =]
theorem isDiscretizedGNStep_iff {v : EuclideanSpace ℝ (Fin p) → ℋ} {y : ℋ}
    {θ : EuclideanSpace ℝ (Fin p)}
    {Λ : Fin N → Module.Dual ℝ (extendedTangentSpace v y θ)}
    {ξ : EuclideanSpace ℝ (Fin p)} :
    IsDiscretizedGNStep v y θ Λ ξ ↔
      ∀ η : EuclideanSpace ℝ (Fin p),
        (1 / 2 : ℝ) *
            ‖discreteFunctionalResidual v y θ Λ - discreteFunctionalJacobian v y θ Λ ξ‖ ^ 2 ≤
          (1 / 2 : ℝ) *
            ‖discreteFunctionalResidual v y θ Λ - discreteFunctionalJacobian v y θ Λ η‖ ^ 2 := by
  rfl

/-- Norm-minimization characterization of `IsDiscretizedGNStep`. -/
theorem isDiscretizedGNStep_iff_forall_norm_sub_le
    (v : EuclideanSpace ℝ (Fin p) → ℋ) (y : ℋ) (θ : EuclideanSpace ℝ (Fin p))
    (Λ : Fin N → Module.Dual ℝ (extendedTangentSpace v y θ)) (ξ : EuclideanSpace ℝ (Fin p)) :
    IsDiscretizedGNStep v y θ Λ ξ ↔
      ∀ η : EuclideanSpace ℝ (Fin p),
        ‖discreteFunctionalJacobian v y θ Λ ξ - discreteFunctionalResidual v y θ Λ‖ ≤
          ‖discreteFunctionalJacobian v y θ Λ η - discreteFunctionalResidual v y θ Λ‖ := by
  rw [isDiscretizedGNStep_def]
  exact forall_half_norm_sub_sq_le_iff
    (discreteFunctionalJacobian v y θ Λ) (discreteFunctionalResidual v y θ Λ) ξ

/-- Euclidean orthogonal-projection characterization of `IsDiscretizedGNStep`. -/
theorem isDiscretizedGNStep_iff_apply_eq_starProjection
    (v : EuclideanSpace ℝ (Fin p) → ℋ) (y : ℋ) (θ : EuclideanSpace ℝ (Fin p))
    (Λ : Fin N → Module.Dual ℝ (extendedTangentSpace v y θ)) (ξ : EuclideanSpace ℝ (Fin p)) :
    IsDiscretizedGNStep v y θ Λ ξ ↔
      discreteFunctionalJacobian v y θ Λ ξ =
        (discreteFunctionalJacobian v y θ Λ).range.starProjection
          (discreteFunctionalResidual v y θ Λ) := by
  have : CompleteSpace (discreteFunctionalJacobian v y θ Λ).range :=
    (Submodule.isClosed_of_finiteDimensional _).completeSpace_coe
  exact (isDiscretizedGNStep_iff_forall_norm_sub_le v y θ Λ ξ).trans
    ((discreteFunctionalJacobian v y θ Λ).norm_sub_le_iff_apply_eq_starProjection ξ
      (discreteFunctionalResidual v y θ Λ))

/-- Normal-equation characterization of `IsDiscretizedGNStep`. -/
theorem isDiscretizedGNStep_iff_adjoint_apply_eq
    (v : EuclideanSpace ℝ (Fin p) → ℋ) (y : ℋ) (θ : EuclideanSpace ℝ (Fin p))
    (Λ : Fin N → Module.Dual ℝ (extendedTangentSpace v y θ)) (ξ : EuclideanSpace ℝ (Fin p)) :
    IsDiscretizedGNStep v y θ Λ ξ ↔
      (discreteFunctionalJacobian v y θ Λ).adjoint (discreteFunctionalJacobian v y θ Λ ξ) =
        (discreteFunctionalJacobian v y θ Λ).adjoint (discreteFunctionalResidual v y θ Λ) := by
  rw [isDiscretizedGNStep_iff_forall_norm_sub_le]
  have hrev :
      (∀ η : EuclideanSpace ℝ (Fin p),
          ‖discreteFunctionalJacobian v y θ Λ ξ - discreteFunctionalResidual v y θ Λ‖ ≤
            ‖discreteFunctionalJacobian v y θ Λ η - discreteFunctionalResidual v y θ Λ‖) ↔
        ∀ η : EuclideanSpace ℝ (Fin p),
          ‖discreteFunctionalResidual v y θ Λ - discreteFunctionalJacobian v y θ Λ ξ‖ ≤
            ‖discreteFunctionalResidual v y θ Λ - discreteFunctionalJacobian v y θ Λ η‖ := by
    simp only [norm_sub_rev]
  rw [hrev,
    (discreteFunctionalJacobian v y θ Λ).forall_norm_sub_apply_le_iff_adjoint_apply_sub_eq_zero
      (discreteFunctionalResidual v y θ Λ) ξ,
    map_sub, sub_eq_zero, eq_comm]

/-- The minimum-norm discretized functional Gauss--Newton correction
$\xi_\theta^{\Lambda_\theta} = (J_\theta^{\Lambda_\theta})^\dagger r_\theta^{\Lambda_\theta} \in
\mathbb{R}^p$. -/
def discretizedGNCorrection (v : EuclideanSpace ℝ (Fin p) → ℋ) (y : ℋ)
    (θ : EuclideanSpace ℝ (Fin p))
    (Λ : Fin N → Module.Dual ℝ (extendedTangentSpace v y θ)) :
    EuclideanSpace ℝ (Fin p) :=
  (discreteFunctionalJacobian v y θ Λ).toLinearMap.moorePenroseInverse
    (discreteFunctionalResidual v y θ Λ)

theorem discretizedGNCorrection_def (v : EuclideanSpace ℝ (Fin p) → ℋ) (y : ℋ)
    (θ : EuclideanSpace ℝ (Fin p))
    (Λ : Fin N → Module.Dual ℝ (extendedTangentSpace v y θ)) :
    discretizedGNCorrection v y θ Λ =
      (discreteFunctionalJacobian v y θ Λ).toLinearMap.moorePenroseInverse
        (discreteFunctionalResidual v y θ Λ) := by rfl

/-- Agreement of `discretizedGNCorrection` with `ContinuousLinearMap.moorePenrose` applied to
`discreteFunctionalResidual v y θ Λ`. -/
theorem discretizedGNCorrection_eq_moorePenrose_apply
    (v : EuclideanSpace ℝ (Fin p) → ℋ) (y : ℋ) (θ : EuclideanSpace ℝ (Fin p))
    (Λ : Fin N → Module.Dual ℝ (extendedTangentSpace v y θ))
    (hJ : IsClosed ((discreteFunctionalJacobian v y θ Λ).range : Set (EuclideanSpace ℝ (Fin N)))) :
    discretizedGNCorrection v y θ Λ =
      (discreteFunctionalJacobian v y θ Λ).moorePenrose hJ
        (discreteFunctionalResidual v y θ Λ) := by
  rw [discretizedGNCorrection_def,
    ← (discreteFunctionalJacobian v y θ Λ).moorePenrose_eq_linearMap_moorePenroseInverse hJ]
  rfl

/-- `discretizedGNCorrection v y θ Λ` is a minimizer of the discretized Gauss--Newton problem. -/
theorem isDiscretizedGNStep_discretizedGNCorrection
    (v : EuclideanSpace ℝ (Fin p) → ℋ) (y : ℋ) (θ : EuclideanSpace ℝ (Fin p))
    (Λ : Fin N → Module.Dual ℝ (extendedTangentSpace v y θ)) :
    IsDiscretizedGNStep v y θ Λ (discretizedGNCorrection v y θ Λ) := by
  have hJ : IsClosed ((discreteFunctionalJacobian v y θ Λ).range :
      Set (EuclideanSpace ℝ (Fin N))) := Submodule.isClosed_of_finiteDimensional _
  rw [discretizedGNCorrection_eq_moorePenrose_apply v y θ Λ hJ,
    isDiscretizedGNStep_iff_forall_norm_sub_le]
  exact (discreteFunctionalJacobian v y θ Λ).moorePenrose_isLeastSquares hJ
    (discreteFunctionalResidual v y θ Λ)

/-- Applying `discreteFunctionalJacobian` to `discretizedGNCorrection` yields the Euclidean
orthogonal projection of `discreteFunctionalResidual` onto the discrete Jacobian range. -/
theorem discreteFunctionalJacobian_discretizedGNCorrection_eq_starProjection
    (v : EuclideanSpace ℝ (Fin p) → ℋ) (y : ℋ) (θ : EuclideanSpace ℝ (Fin p))
    (Λ : Fin N → Module.Dual ℝ (extendedTangentSpace v y θ)) :
    discreteFunctionalJacobian v y θ Λ (discretizedGNCorrection v y θ Λ) =
      (discreteFunctionalJacobian v y θ Λ).range.starProjection
        (discreteFunctionalResidual v y θ Λ) :=
  (isDiscretizedGNStep_iff_apply_eq_starProjection v y θ Λ (discretizedGNCorrection v y θ Λ)).mp
    (isDiscretizedGNStep_discretizedGNCorrection v y θ Λ)

/-- Every discretized Gauss--Newton step has norm at least `‖discretizedGNCorrection v y θ Λ‖`. -/
theorem norm_discretizedGNCorrection_le_of_isDiscretizedGNStep
    {v : EuclideanSpace ℝ (Fin p) → ℋ} {y : ℋ} {θ : EuclideanSpace ℝ (Fin p)}
    {Λ : Fin N → Module.Dual ℝ (extendedTangentSpace v y θ)} {ξ : EuclideanSpace ℝ (Fin p)}
    (hξ : IsDiscretizedGNStep v y θ Λ ξ) :
    ‖discretizedGNCorrection v y θ Λ‖ ≤ ‖ξ‖ := by
  have hJ : IsClosed ((discreteFunctionalJacobian v y θ Λ).range :
      Set (EuclideanSpace ℝ (Fin N))) := Submodule.isClosed_of_finiteDimensional _
  rw [discretizedGNCorrection_eq_moorePenrose_apply v y θ Λ hJ]
  exact (discreteFunctionalJacobian v y θ Λ).norm_moorePenrose_le_of_isLeastSquares hJ
    ((isDiscretizedGNStep_iff_forall_norm_sub_le v y θ Λ ξ).mp hξ)

/-- Any discretized Gauss--Newton step whose norm is at most `‖discretizedGNCorrection v y θ Λ‖`
equals `discretizedGNCorrection v y θ Λ`. -/
theorem eq_discretizedGNCorrection_of_isDiscretizedGNStep_of_norm_le
    {v : EuclideanSpace ℝ (Fin p) → ℋ} {y : ℋ} {θ : EuclideanSpace ℝ (Fin p)}
    {Λ : Fin N → Module.Dual ℝ (extendedTangentSpace v y θ)} {ξ : EuclideanSpace ℝ (Fin p)}
    (hξ : IsDiscretizedGNStep v y θ Λ ξ)
    (hnorm : ‖ξ‖ ≤ ‖discretizedGNCorrection v y θ Λ‖) :
    ξ = discretizedGNCorrection v y θ Λ := by
  have hJ : IsClosed ((discreteFunctionalJacobian v y θ Λ).range :
      Set (EuclideanSpace ℝ (Fin N))) := Submodule.isClosed_of_finiteDimensional _
  rw [discretizedGNCorrection_eq_moorePenrose_apply v y θ Λ hJ] at hnorm ⊢
  exact (discreteFunctionalJacobian v y θ Λ).eq_moorePenrose_of_isLeastSquares_of_norm_le hJ
    ((isDiscretizedGNStep_iff_forall_norm_sub_le v y θ Λ ξ).mp hξ) hnorm

/-- Existence and uniqueness of the minimum-norm discretized functional Gauss--Newton step,
realized by `discretizedGNCorrection v y θ Λ`. -/
theorem existsUnique_minNorm_isDiscretizedGNStep
    (v : EuclideanSpace ℝ (Fin p) → ℋ) (y : ℋ) (θ : EuclideanSpace ℝ (Fin p))
    (Λ : Fin N → Module.Dual ℝ (extendedTangentSpace v y θ)) :
    ∃! ξ : EuclideanSpace ℝ (Fin p),
      IsDiscretizedGNStep v y θ Λ ξ ∧
        ∀ η : EuclideanSpace ℝ (Fin p), IsDiscretizedGNStep v y θ Λ η → ‖ξ‖ ≤ ‖η‖ :=
  ⟨discretizedGNCorrection v y θ Λ,
    ⟨isDiscretizedGNStep_discretizedGNCorrection v y θ Λ,
      fun _ hη ↦ norm_discretizedGNCorrection_le_of_isDiscretizedGNStep hη⟩,
    fun _ ⟨hξ, hmin⟩ ↦ eq_discretizedGNCorrection_of_isDiscretizedGNStep_of_norm_le hξ
      (hmin _ (isDiscretizedGNStep_discretizedGNCorrection v y θ Λ))⟩

/-- The local measurement family $\lambda_i^\theta(w) = \langle w, \mathfrak{z}_i^\theta
\rangle_{\mathcal{H} \times \mathcal{Z}}$ on $\overline{T_\theta \mathcal{M}_v}$ induced by a
bilinear pairing `pair : ℋ →ₗ[ℝ] 𝒵 →ₗ[ℝ] ℝ` and test vectors `z : Fin N → 𝒵`. -/
def pairingMeasurement (v : EuclideanSpace ℝ (Fin p) → ℋ) (y : ℋ)
    (θ : EuclideanSpace ℝ (Fin p)) (pair : ℋ →ₗ[ℝ] 𝒵 →ₗ[ℝ] ℝ) (z : Fin N → 𝒵)
    (i : Fin N) : Module.Dual ℝ (extendedTangentSpace v y θ) :=
  (pair.flip (z i)).comp (extendedTangentSpace v y θ).subtype

theorem pairingMeasurement_def (v : EuclideanSpace ℝ (Fin p) → ℋ) (y : ℋ)
    (θ : EuclideanSpace ℝ (Fin p)) (pair : ℋ →ₗ[ℝ] 𝒵 →ₗ[ℝ] ℝ) (z : Fin N → 𝒵)
    (i : Fin N) :
    pairingMeasurement v y θ pair z i =
      (pair.flip (z i)).comp (extendedTangentSpace v y θ).subtype := by rfl

@[simp, grind =]
theorem pairingMeasurement_apply (v : EuclideanSpace ℝ (Fin p) → ℋ) (y : ℋ)
    (θ : EuclideanSpace ℝ (Fin p)) (pair : ℋ →ₗ[ℝ] 𝒵 →ₗ[ℝ] ℝ) (z : Fin N → 𝒵)
    (i : Fin N) (w : extendedTangentSpace v y θ) :
    pairingMeasurement v y θ pair z i w = pair (w : ℋ) (z i) := by rfl

/-- **Petrov--Galerkin equivalence for measurement-discretized functional equations**: whenever a
linear measurement family $\Lambda_\theta$ on $\overline{T_\theta \mathcal{M}_v}$ is represented by
test elements $(\mathfrak{z}_i^\theta)_{i=1}^N$ in $\mathcal{Z}$ via a bilinear pairing `pair`, the
discrete system $J_\theta^{\Lambda_\theta} \xi = r_\theta^{\Lambda_\theta}$ holds if and only if
$\langle \mathrm{d}v_\theta[\xi] - r_\theta, \mathfrak{z}_i^\theta \rangle_{\mathcal{H} \times
\mathcal{Z}} = 0$ for all $i$. -/
theorem discreteFunctionalJacobian_eq_discreteFunctionalResidual_iff_pair_eq_zero
    {v : EuclideanSpace ℝ (Fin p) → ℋ} {y : ℋ} {θ : EuclideanSpace ℝ (Fin p)}
    {Λ : Fin N → Module.Dual ℝ (extendedTangentSpace v y θ)}
    (pair : ℋ →ₗ[ℝ] 𝒵 →ₗ[ℝ] ℝ) (z : Fin N → 𝒵) (ξ : EuclideanSpace ℝ (Fin p))
    (hΛ : ∀ (i : Fin N) (w : extendedTangentSpace v y θ), Λ i w = pair (w : ℋ) (z i)) :
    discreteFunctionalJacobian v y θ Λ ξ = discreteFunctionalResidual v y θ Λ ↔
      ∀ i : Fin N, pair (fderiv ℝ v θ ξ - functionalResidual v y θ) (z i) = 0 := by
  rw [discreteFunctionalJacobian_eq_discreteFunctionalResidual_iff]
  refine forall_congr' fun i ↦ ?_
  rw [hΛ i ⟨fderiv ℝ v θ ξ - functionalResidual v y θ, sub_mem_extendedTangentSpace v y θ ξ⟩]

end DiscretizedFunctionalGN

section RieszMeasurement

variable {p N : ℕ} {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ]

/-- Every linear measurement functional on the finite-dimensional extended tangent space
$\overline{T_\theta \mathcal{M}_v}$ is automatically continuous. -/
theorem continuous_extendedTangentSpace_dual (v : EuclideanSpace ℝ (Fin p) → ℋ) (y : ℋ)
    (θ : EuclideanSpace ℝ (Fin p))
    (ℓ : Module.Dual ℝ (extendedTangentSpace v y θ)) :
    Continuous ℓ :=
  ℓ.continuous_of_finiteDimensional

/-- The canonical Riesz representer $\zeta^\theta \in \overline{T_\theta \mathcal{M}_v} \subseteq
\mathcal{H}$ of a linear measurement functional $\ell \in (\overline{T_\theta \mathcal{M}_v})'$ on
a real inner product space $\mathcal{H}$. -/
def rieszMeasurementRepresenter (v : EuclideanSpace ℝ (Fin p) → ℋ) (y : ℋ)
    (θ : EuclideanSpace ℝ (Fin p))
    (ℓ : Module.Dual ℝ (extendedTangentSpace v y θ)) : ℋ :=
  ((InnerProductSpace.toDual ℝ (extendedTangentSpace v y θ)).symm
    ℓ.toContinuousLinearMap : extendedTangentSpace v y θ)

theorem rieszMeasurementRepresenter_def (v : EuclideanSpace ℝ (Fin p) → ℋ) (y : ℋ)
    (θ : EuclideanSpace ℝ (Fin p))
    (ℓ : Module.Dual ℝ (extendedTangentSpace v y θ)) :
    rieszMeasurementRepresenter v y θ ℓ =
      ((InnerProductSpace.toDual ℝ (extendedTangentSpace v y θ)).symm
        ℓ.toContinuousLinearMap : extendedTangentSpace v y θ) := by rfl

@[simp]
theorem rieszMeasurementRepresenter_mem (v : EuclideanSpace ℝ (Fin p) → ℋ) (y : ℋ)
    (θ : EuclideanSpace ℝ (Fin p))
    (ℓ : Module.Dual ℝ (extendedTangentSpace v y θ)) :
    rieszMeasurementRepresenter v y θ ℓ ∈ extendedTangentSpace v y θ := by
  rw [rieszMeasurementRepresenter_def]
  exact Subtype.coe_prop _

/-- Inner-product reproducing identity $\langle w, \zeta^\theta \rangle_{\mathcal{H}} = \ell(w)$
for `rieszMeasurementRepresenter` across all $w \in \overline{T_\theta \mathcal{M}_v}$. -/
@[simp, grind =]
theorem inner_rieszMeasurementRepresenter (v : EuclideanSpace ℝ (Fin p) → ℋ) (y : ℋ)
    (θ : EuclideanSpace ℝ (Fin p))
    (ℓ : Module.Dual ℝ (extendedTangentSpace v y θ))
    (w : extendedTangentSpace v y θ) :
    ⟪(w : ℋ), rieszMeasurementRepresenter v y θ ℓ⟫_ℝ = ℓ w := by
  rw [rieszMeasurementRepresenter_def, ← Submodule.coe_inner, real_inner_comm]
  change (InnerProductSpace.toDual ℝ (extendedTangentSpace v y θ)
    ((InnerProductSpace.toDual ℝ (extendedTangentSpace v y θ)).symm
      ℓ.toContinuousLinearMap)) w = ℓ w
  simp

/-- Existence and uniqueness of the Riesz representer $\zeta \in \overline{T_\theta \mathcal{M}_v}$
representing any linear measurement $\ell \in (\overline{T_\theta \mathcal{M}_v})'$ via the ambient
inner product of $\mathcal{H}$. -/
theorem existsUnique_rieszMeasurementRepresenter (v : EuclideanSpace ℝ (Fin p) → ℋ) (y : ℋ)
    (θ : EuclideanSpace ℝ (Fin p))
    (ℓ : Module.Dual ℝ (extendedTangentSpace v y θ)) :
    ∃! ζ : ℋ,
      ζ ∈ extendedTangentSpace v y θ ∧
        ∀ w : extendedTangentSpace v y θ, ℓ w = ⟪(w : ℋ), ζ⟫_ℝ := by
  refine ⟨rieszMeasurementRepresenter v y θ ℓ,
    ⟨rieszMeasurementRepresenter_mem v y θ ℓ,
      fun w ↦ (inner_rieszMeasurementRepresenter v y θ ℓ w).symm⟩, ?_⟩
  rintro ζ ⟨hζ_mem, hζ⟩
  set ζ₀ := rieszMeasurementRepresenter v y θ ℓ
  have hsub_mem : ζ - ζ₀ ∈ extendedTangentSpace v y θ :=
    Submodule.sub_mem _ hζ_mem (rieszMeasurementRepresenter_mem v y θ ℓ)
  have hinner : ⟪ζ - ζ₀, ζ - ζ₀⟫_ℝ = 0 := by
    rw [inner_sub_right]
    have h1 : ⟪ζ - ζ₀, ζ⟫_ℝ = ℓ ⟨ζ - ζ₀, hsub_mem⟩ := (hζ ⟨ζ - ζ₀, hsub_mem⟩).symm
    have h2 : ⟪ζ - ζ₀, ζ₀⟫_ℝ = ℓ ⟨ζ - ζ₀, hsub_mem⟩ :=
      inner_rieszMeasurementRepresenter v y θ ℓ ⟨ζ - ζ₀, hsub_mem⟩
    rw [h1, h2, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hinner)

/-- Every linear measurement discretization on a real inner product space $\mathcal{H}$ has a
canonical Petrov--Galerkin test-function formulation against the Riesz representers
`rieszMeasurementRepresenter v y θ (Λ i)` in $\overline{T_\theta \mathcal{M}_v}$. -/
theorem discreteFunctionalJacobian_eq_discreteFunctionalResidual_iff_riesz
    (v : EuclideanSpace ℝ (Fin p) → ℋ) (y : ℋ) (θ : EuclideanSpace ℝ (Fin p))
    (Λ : Fin N → Module.Dual ℝ (extendedTangentSpace v y θ))
    (ξ : EuclideanSpace ℝ (Fin p)) :
    discreteFunctionalJacobian v y θ Λ ξ = discreteFunctionalResidual v y θ Λ ↔
      ∀ i : Fin N,
        ⟪fderiv ℝ v θ ξ - functionalResidual v y θ,
          rieszMeasurementRepresenter v y θ (Λ i)⟫_ℝ = 0 := by
  let innerPair : ℋ →ₗ[ℝ] ℋ →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun w z ↦ ⟪w, z⟫_ℝ)
      (fun _ _ _ ↦ inner_add_left _ _ _)
      (fun c w z ↦ by rw [inner_smul_left, RCLike.conj_to_real, smul_eq_mul])
      (fun _ _ _ ↦ inner_add_right _ _ _)
      (fun _ _ _ ↦ by rw [inner_smul_right, smul_eq_mul])
  exact discreteFunctionalJacobian_eq_discreteFunctionalResidual_iff_pair_eq_zero
    innerPair (fun i ↦ rieszMeasurementRepresenter v y θ (Λ i)) ξ
    (fun i w ↦ (inner_rieszMeasurementRepresenter v y θ (Λ i) w).symm)

end RieszMeasurement

section GlobalObservationModel

variable {p N : ℕ} {ℋ : Type*} [NormedAddCommGroup ℋ] [NormedSpace ℝ ℋ]

/-- The global continuous linear observation operator
$\mathcal{E}_\Lambda : \mathcal{H} \to_L \mathbb{R}^N$ sending $w \in \mathcal{H}$ to the vector
$(\ell_i(w))_{i=1}^N$ for parameter-independent continuous linear functionals
$\ell : \mathrm{Fin}\,N \to \mathcal{H}'$. -/
def observationCLM (ℓ : Fin N → StrongDual ℝ ℋ) : ℋ →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  ∑ i : Fin N, (ℓ i).smulRight (EuclideanSpace.single i (1 : ℝ))

theorem observationCLM_def (ℓ : Fin N → StrongDual ℝ ℋ) :
    observationCLM ℓ = ∑ i : Fin N, (ℓ i).smulRight (EuclideanSpace.single i (1 : ℝ)) := by rfl

@[simp, grind =]
theorem observationCLM_apply (ℓ : Fin N → StrongDual ℝ ℋ) (w : ℋ) (i : Fin N) :
    observationCLM ℓ w i = ℓ i w := by
  rw [observationCLM_def]
  simp [Pi.single_apply]

/-- Restriction of a global measurement family $\ell : \mathrm{Fin}\,N \to \mathcal{H}'$ to the
local extended tangent space $\overline{T_\theta \mathcal{M}_v}$. -/
def restrictMeasurement (v : EuclideanSpace ℝ (Fin p) → ℋ) (y : ℋ)
    (θ : EuclideanSpace ℝ (Fin p)) (ℓ : Fin N → StrongDual ℝ ℋ) (i : Fin N) :
    Module.Dual ℝ (extendedTangentSpace v y θ) :=
  (ℓ i).toLinearMap.comp (extendedTangentSpace v y θ).subtype

theorem restrictMeasurement_def (v : EuclideanSpace ℝ (Fin p) → ℋ) (y : ℋ)
    (θ : EuclideanSpace ℝ (Fin p)) (ℓ : Fin N → StrongDual ℝ ℋ) (i : Fin N) :
    restrictMeasurement v y θ ℓ i =
      (ℓ i).toLinearMap.comp (extendedTangentSpace v y θ).subtype := by rfl

@[simp, grind =]
theorem restrictMeasurement_apply (v : EuclideanSpace ℝ (Fin p) → ℋ) (y : ℋ)
    (θ : EuclideanSpace ℝ (Fin p)) (ℓ : Fin N → StrongDual ℝ ℋ) (i : Fin N)
    (w : extendedTangentSpace v y θ) :
    restrictMeasurement v y θ ℓ i w = ℓ i (w : ℋ) := by rfl

/-- The global discrete compound model
$\varrho^\Lambda = \mathcal{E}_\Lambda \circ v : \mathbb{R}^p \to \mathbb{R}^N$ associated with
parameter-independent continuous linear measurements $\ell : \mathrm{Fin}\,N \to \mathcal{H}'$. -/
def globalDiscreteModel (ℓ : Fin N → StrongDual ℝ ℋ) (v : EuclideanSpace ℝ (Fin p) → ℋ) :
    EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin N) :=
  compoundParamModel (observationCLM ℓ) v

theorem globalDiscreteModel_def (ℓ : Fin N → StrongDual ℝ ℋ)
    (v : EuclideanSpace ℝ (Fin p) → ℋ) :
    globalDiscreteModel ℓ v = observationCLM ℓ ∘ v := by
  rw [globalDiscreteModel, compoundParamModel_def]

@[simp, grind =]
theorem globalDiscreteModel_apply (ℓ : Fin N → StrongDual ℝ ℋ)
    (v : EuclideanSpace ℝ (Fin p) → ℋ) (θ : EuclideanSpace ℝ (Fin p)) :
    globalDiscreteModel ℓ v θ = observationCLM ℓ (v θ) := by
  rw [globalDiscreteModel, compoundParamModel_apply]

/-- The finite-dimensional residual of `globalDiscreteModel ℓ v` relative to `observationCLM ℓ y`
coincides with `discreteFunctionalResidual` for the restricted measurements. -/
theorem gnFiniteResidual_globalDiscreteModel (ℓ : Fin N → StrongDual ℝ ℋ)
    (v : EuclideanSpace ℝ (Fin p) → ℋ) (y : ℋ) (θ : EuclideanSpace ℝ (Fin p)) :
    gnFiniteResidual (globalDiscreteModel ℓ v) (observationCLM ℓ y) θ =
      discreteFunctionalResidual v y θ (restrictMeasurement v y θ ℓ) := by
  ext i
  simp [← map_sub]

/-- When $v$ is differentiable at $\theta$, the Jacobian of `globalDiscreteModel ℓ v` coincides
with `discreteFunctionalJacobian` for the restricted measurements. -/
theorem gnFiniteJacobian_globalDiscreteModel (ℓ : Fin N → StrongDual ℝ ℋ)
    {v : EuclideanSpace ℝ (Fin p) → ℋ} (y : ℋ) {θ : EuclideanSpace ℝ (Fin p)}
    (hv : DifferentiableAt ℝ v θ) :
    gnFiniteJacobian (globalDiscreteModel ℓ v) θ =
      discreteFunctionalJacobian v y θ (restrictMeasurement v y θ ℓ) := by
  ext ξ i
  have hfderiv :
      fderiv ℝ (globalDiscreteModel ℓ v) θ = (observationCLM ℓ).comp (fderiv ℝ v θ) := by
    rw [globalDiscreteModel_def, ← compoundParamModel_def]
    exact fderiv_compoundParamModel_clm (observationCLM ℓ) hv
  rw [gnFiniteJacobian_apply, hfderiv, ContinuousLinearMap.comp_apply, observationCLM_apply,
    discreteFunctionalJacobian_apply, restrictMeasurement_apply]

/-- Equivalence between ordinary Gauss--Newton steps for `globalDiscreteModel ℓ v` and discretized
functional Gauss--Newton steps for `v` when $v$ is differentiable at $\theta$. -/
theorem isGNStep_globalDiscreteModel_iff (ℓ : Fin N → StrongDual ℝ ℋ)
    {v : EuclideanSpace ℝ (Fin p) → ℋ} (y : ℋ) {θ : EuclideanSpace ℝ (Fin p)}
    (ξ : EuclideanSpace ℝ (Fin p)) (hv : DifferentiableAt ℝ v θ) :
    IsGNStep (globalDiscreteModel ℓ v) (observationCLM ℓ y) θ ξ ↔
      IsDiscretizedGNStep v y θ (restrictMeasurement v y θ ℓ) ξ := by
  rw [isGNStep_def, isDiscretizedGNStep_def, gnFiniteResidual_globalDiscreteModel ℓ v y θ,
    gnFiniteJacobian_globalDiscreteModel ℓ y hv]

/-- When $v$ is differentiable at $\theta$, the Moore--Penrose Gauss--Newton update of
`globalDiscreteModel ℓ v` relative to `observationCLM ℓ y` equals `discretizedGNCorrection`. -/
theorem gnCorrection_globalDiscreteModel (ℓ : Fin N → StrongDual ℝ ℋ)
    {v : EuclideanSpace ℝ (Fin p) → ℋ} (y : ℋ) {θ : EuclideanSpace ℝ (Fin p)}
    (hv : DifferentiableAt ℝ v θ) :
    gnCorrection (globalDiscreteModel ℓ v) (observationCLM ℓ y) θ =
      discretizedGNCorrection v y θ (restrictMeasurement v y θ ℓ) := by
  rw [gnCorrection_def, discretizedGNCorrection_def, gnFiniteResidual_globalDiscreteModel ℓ v y θ,
    gnFiniteJacobian_globalDiscreteModel ℓ y hv]

end GlobalObservationModel

/-! ### 3. Weak Formulations, Local Green Sections, and Sobolev Specialization (§3.3) -/

section WeakEllipticCompound

variable {p N : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The weak elliptic compound parametric model
$\Gamma^A = \mathfrak{L}_a \circ v : \mathbb{R}^p \to V'$ sending $\theta \in \mathbb{R}^p$ to the
functional $z \mapsto a(v_\theta, z)$. -/
def ellipticCompoundModel (a : V →L[ℝ] V →L[ℝ] ℝ) (v : EuclideanSpace ℝ (Fin p) → V) :
    EuclideanSpace ℝ (Fin p) → StrongDual ℝ V :=
  compoundParamModel (weakBilinOperator a) v

theorem ellipticCompoundModel_def (a : V →L[ℝ] V →L[ℝ] ℝ)
    (v : EuclideanSpace ℝ (Fin p) → V) :
    ellipticCompoundModel a v = compoundParamModel (weakBilinOperator a) v := by rfl

@[simp, grind =]
theorem ellipticCompoundModel_apply (a : V →L[ℝ] V →L[ℝ] ℝ)
    (v : EuclideanSpace ℝ (Fin p) → V) (θ : EuclideanSpace ℝ (Fin p)) :
    ellipticCompoundModel a v θ = weakBilinOperator a (v θ) := by
  rw [ellipticCompoundModel_def, compoundParamModel_apply]

/-- Differentiability of `ellipticCompoundModel a v` at $\theta$ from differentiability of $v$. -/
theorem differentiableAt_ellipticCompoundModel (a : V →L[ℝ] V →L[ℝ] ℝ)
    {v : EuclideanSpace ℝ (Fin p) → V} {θ : EuclideanSpace ℝ (Fin p)}
    (hv : DifferentiableAt ℝ v θ) :
    DifferentiableAt ℝ (ellipticCompoundModel a v) θ := by
  rw [ellipticCompoundModel_def]
  exact differentiableAt_compoundParamModel_clm (weakBilinOperator a) hv

/-- Chain-rule identity $\mathrm{d}\Gamma_\theta^A = \mathfrak{L}_a \circ \mathrm{d}v_\theta$ for
`ellipticCompoundModel`. -/
theorem fderiv_ellipticCompoundModel (a : V →L[ℝ] V →L[ℝ] ℝ)
    {v : EuclideanSpace ℝ (Fin p) → V} {θ : EuclideanSpace ℝ (Fin p)}
    (hv : DifferentiableAt ℝ v θ) :
    fderiv ℝ (ellipticCompoundModel a v) θ = (weakBilinOperator a).comp (fderiv ℝ v θ) := by
  rw [ellipticCompoundModel_def]
  exact fderiv_compoundParamModel_clm (weakBilinOperator a) hv

/-- Directional derivative formula $\mathrm{d}\Gamma_\theta^A[\xi] =
\mathfrak{L}_a(\mathrm{d}v_\theta[\xi])$ for `ellipticCompoundModel`. -/
theorem fderiv_ellipticCompoundModel_apply (a : V →L[ℝ] V →L[ℝ] ℝ)
    {v : EuclideanSpace ℝ (Fin p) → V} {θ : EuclideanSpace ℝ (Fin p)}
    (ξ : EuclideanSpace ℝ (Fin p)) (hv : DifferentiableAt ℝ v θ) :
    fderiv ℝ (ellipticCompoundModel a v) θ ξ = weakBilinOperator a (fderiv ℝ v θ ξ) := by
  rw [fderiv_ellipticCompoundModel a hv, ContinuousLinearMap.comp_apply]

/-- Coordinate parameter derivative $\partial_j \Gamma_\theta^A = \mathfrak{L}_a(\partial_j
v_\theta)$ of `ellipticCompoundModel`. -/
theorem paramDeriv_ellipticCompoundModel (a : V →L[ℝ] V →L[ℝ] ℝ)
    {v : EuclideanSpace ℝ (Fin p) → V} {θ : EuclideanSpace ℝ (Fin p)}
    (j : Fin p) (hv : DifferentiableAt ℝ v θ) :
    paramDeriv (ellipticCompoundModel a v) θ j = weakBilinOperator a (paramDeriv v θ j) := by
  rw [ellipticCompoundModel_def]
  exact paramDeriv_compoundParamModel_clm (weakBilinOperator a) hv j

/-- Equivalence between the weak Petrov--Galerkin residual test
$\langle \mathrm{d}\Gamma_\theta^A[\xi] - r_\theta^A, \mathfrak{z}_i \rangle = 0$ and the
variational equation $a(\mathrm{d}v_\theta[\xi], \mathfrak{z}_i) = a(v_\theta, \mathfrak{z}_i) -
f(\mathfrak{z}_i)$. -/
theorem weak_petrov_galerkin_iff (a : V →L[ℝ] V →L[ℝ] ℝ) (f : StrongDual ℝ V)
    {v : EuclideanSpace ℝ (Fin p) → V} {θ : EuclideanSpace ℝ (Fin p)}
    (z : Fin N → V) (ξ : EuclideanSpace ℝ (Fin p)) (i : Fin N)
    (hv : DifferentiableAt ℝ v θ) :
    (fderiv ℝ (ellipticCompoundModel a v) θ ξ -
        functionalResidual (ellipticCompoundModel a v) f θ) (z i) = 0 ↔
      a (fderiv ℝ v θ ξ) (z i) = a (v θ) (z i) - f (z i) := by
  rw [fderiv_ellipticCompoundModel_apply a ξ hv, functionalResidual_apply,
    ellipticCompoundModel_apply, sub_apply, sub_apply,
    weakBilinOperator_apply, weakBilinOperator_apply, sub_eq_zero]

/-- The local duality measurement family $\lambda_i^\theta(r) = \langle r, \mathfrak{z}_i
\rangle_{V' \times V}$ induced on the extended tangent space of `ellipticCompoundModel a v` by weak
test functions `z : Fin N → V`. -/
def weakTestMeasurement (a : V →L[ℝ] V →L[ℝ] ℝ) (f : StrongDual ℝ V)
    (v : EuclideanSpace ℝ (Fin p) → V) (θ : EuclideanSpace ℝ (Fin p)) (z : Fin N → V)
    (i : Fin N) :
    Module.Dual ℝ (extendedTangentSpace (ellipticCompoundModel a v) f θ) :=
  (ContinuousLinearMap.apply ℝ ℝ (z i)).toLinearMap.comp
    (extendedTangentSpace (ellipticCompoundModel a v) f θ).subtype

theorem weakTestMeasurement_def (a : V →L[ℝ] V →L[ℝ] ℝ) (f : StrongDual ℝ V)
    (v : EuclideanSpace ℝ (Fin p) → V) (θ : EuclideanSpace ℝ (Fin p)) (z : Fin N → V)
    (i : Fin N) :
    weakTestMeasurement a f v θ z i =
      (ContinuousLinearMap.apply ℝ ℝ (z i)).toLinearMap.comp
        (extendedTangentSpace (ellipticCompoundModel a v) f θ).subtype := by rfl

@[simp, grind =]
theorem weakTestMeasurement_apply (a : V →L[ℝ] V →L[ℝ] ℝ) (f : StrongDual ℝ V)
    (v : EuclideanSpace ℝ (Fin p) → V) (θ : EuclideanSpace ℝ (Fin p)) (z : Fin N → V)
    (i : Fin N) (r : extendedTangentSpace (ellipticCompoundModel a v) f θ) :
    weakTestMeasurement a f v θ z i r = (r : StrongDual ℝ V) (z i) := by rfl

/-- The weak residual vector $b_\theta^Z \in \mathbb{R}^N$ with entries
$b_{\theta, i}^Z = a(v_\theta, \mathfrak{z}_i) - f(\mathfrak{z}_i)$. -/
def weakResidualVec (a : V →L[ℝ] V →L[ℝ] ℝ) (f : StrongDual ℝ V)
    (v : EuclideanSpace ℝ (Fin p) → V) (z : Fin N → V)
    (θ : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun i ↦ a (v θ) (z i) - f (z i)

theorem weakResidualVec_def (a : V →L[ℝ] V →L[ℝ] ℝ) (f : StrongDual ℝ V)
    (v : EuclideanSpace ℝ (Fin p) → V) (z : Fin N → V)
    (θ : EuclideanSpace ℝ (Fin p)) :
    weakResidualVec a f v z θ = WithLp.toLp 2 fun i ↦ a (v θ) (z i) - f (z i) := by rfl

@[simp, grind =]
theorem weakResidualVec_apply (a : V →L[ℝ] V →L[ℝ] ℝ) (f : StrongDual ℝ V)
    (v : EuclideanSpace ℝ (Fin p) → V) (z : Fin N → V)
    (θ : EuclideanSpace ℝ (Fin p)) (i : Fin N) :
    weakResidualVec a f v z θ i = a (v θ) (z i) - f (z i) := by rfl

/-- The $N \times p$ weak Jacobian matrix $J_\theta^Z$ with entries
$J_{\theta, ij}^Z = a(\partial_j v_\theta, \mathfrak{z}_i)$. -/
def weakJacobianMatrix (a : V →L[ℝ] V →L[ℝ] ℝ) (v : EuclideanSpace ℝ (Fin p) → V)
    (z : Fin N → V) (θ : EuclideanSpace ℝ (Fin p)) : Matrix (Fin N) (Fin p) ℝ :=
  Matrix.of fun i j ↦ a (paramDeriv v θ j) (z i)

theorem weakJacobianMatrix_def (a : V →L[ℝ] V →L[ℝ] ℝ) (v : EuclideanSpace ℝ (Fin p) → V)
    (z : Fin N → V) (θ : EuclideanSpace ℝ (Fin p)) :
    weakJacobianMatrix a v z θ = Matrix.of fun i j ↦ a (paramDeriv v θ j) (z i) := by rfl

@[simp, grind =]
theorem weakJacobianMatrix_apply (a : V →L[ℝ] V →L[ℝ] ℝ) (v : EuclideanSpace ℝ (Fin p) → V)
    (z : Fin N → V) (θ : EuclideanSpace ℝ (Fin p)) (i : Fin N) (j : Fin p) :
    weakJacobianMatrix a v z θ i j = a (paramDeriv v θ j) (z i) := by rfl

/-- The weak Jacobian continuous linear operator $J_\theta^Z : \mathbb{R}^p \to_L \mathbb{R}^N$
induced by `weakJacobianMatrix a v z θ`. -/
def weakJacobian (a : V →L[ℝ] V →L[ℝ] ℝ) (v : EuclideanSpace ℝ (Fin p) → V)
    (z : Fin N → V) (θ : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (weakJacobianMatrix a v z θ))

theorem weakJacobian_def (a : V →L[ℝ] V →L[ℝ] ℝ) (v : EuclideanSpace ℝ (Fin p) → V)
    (z : Fin N → V) (θ : EuclideanSpace ℝ (Fin p)) :
    weakJacobian a v z θ =
      LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (weakJacobianMatrix a v z θ)) := by
  rfl

@[simp, grind =]
theorem weakJacobian_apply (a : V →L[ℝ] V →L[ℝ] ℝ) (v : EuclideanSpace ℝ (Fin p) → V)
    (z : Fin N → V) (θ ξ : EuclideanSpace ℝ (Fin p)) (i : Fin N) :
    weakJacobian a v z θ ξ i = a (fderiv ℝ v θ ξ) (z i) := by
  rw [weakJacobian_def, LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply]
  change Matrix.mulVec (weakJacobianMatrix a v z θ) ξ.ofLp i = _
  simp only [Matrix.mulVec, dotProduct, weakJacobianMatrix_apply]
  rw [fderiv_apply_eq_sum_paramDeriv, map_sum, sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ContinuousLinearMap.map_smul, smul_apply, smul_eq_mul, mul_comm]

/-- `weakResidualVec` coincides with `discreteFunctionalResidual` of `ellipticCompoundModel a v`
under the evaluation measurements `weakTestMeasurement`. -/
theorem weakResidualVec_eq_discreteFunctionalResidual
    (a : V →L[ℝ] V →L[ℝ] ℝ) (f : StrongDual ℝ V) (v : EuclideanSpace ℝ (Fin p) → V)
    (z : Fin N → V) (θ : EuclideanSpace ℝ (Fin p)) :
    weakResidualVec a f v z θ =
      discreteFunctionalResidual (ellipticCompoundModel a v) f θ
        (weakTestMeasurement a f v θ z) := by
  ext i
  simp

/-- When $v$ is differentiable at $\theta$, `weakJacobianMatrix` coincides with
`discreteFunctionalJacobianMatrix` of `ellipticCompoundModel a v` for `weakTestMeasurement`. -/
theorem weakJacobianMatrix_eq_discreteFunctionalJacobianMatrix
    (a : V →L[ℝ] V →L[ℝ] ℝ) (f : StrongDual ℝ V)
    {v : EuclideanSpace ℝ (Fin p) → V} {θ : EuclideanSpace ℝ (Fin p)}
    (z : Fin N → V) (hv : DifferentiableAt ℝ v θ) :
    weakJacobianMatrix a v z θ =
      discreteFunctionalJacobianMatrix (ellipticCompoundModel a v) f θ
        (weakTestMeasurement a f v θ z) := by
  ext i j
  simp [paramDeriv_ellipticCompoundModel a j hv]

/-- When $v$ is differentiable at $\theta$, `weakJacobian` coincides with
`discreteFunctionalJacobian` of `ellipticCompoundModel a v` for `weakTestMeasurement`. -/
theorem weakJacobian_eq_discreteFunctionalJacobian
    (a : V →L[ℝ] V →L[ℝ] ℝ) (f : StrongDual ℝ V)
    {v : EuclideanSpace ℝ (Fin p) → V} {θ : EuclideanSpace ℝ (Fin p)}
    (z : Fin N → V) (hv : DifferentiableAt ℝ v θ) :
    weakJacobian a v z θ =
      discreteFunctionalJacobian (ellipticCompoundModel a v) f θ
        (weakTestMeasurement a f v θ z) := by
  ext ξ i
  simp [fderiv_ellipticCompoundModel_apply a ξ hv]

end WeakEllipticCompound

section GreenSections

variable {p N : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  {a : V →L[ℝ] V →L[ℝ] ℝ}

/-- Solution-space error representation $r_\theta^A = \mathfrak{L}_a(v_\theta - u)$ of the weak
compound functional residual relative to the exact Lax--Milgram solution
$u = \text{`greenLift`}\,h_a\,f$. -/
theorem functionalResidual_ellipticCompoundModel (ha : IsCoercive a)
    (v : EuclideanSpace ℝ (Fin p) → V) (f : StrongDual ℝ V)
    (θ : EuclideanSpace ℝ (Fin p)) :
    functionalResidual (ellipticCompoundModel a v) f θ =
      weakBilinOperator a (v θ - greenLift ha f) := by
  rw [functionalResidual_apply, ellipticCompoundModel_apply, map_sub, weakBilinOperator_greenLift]

/-- The local Green section $\mathfrak{g}_{\theta, x} \in \overline{T_\theta \mathcal{M}_v} =
\mathrm{span}\{v_\theta - u\} + T_\theta \mathcal{M}_v$ associated with a linear functional
`ev_x` on the finite-dimensional local solution space
`extendedTangentSpace v (greenLift ha f) θ`. -/
def localGreenSection (ha : IsCoercive a) (v : EuclideanSpace ℝ (Fin p) → V)
    (f : StrongDual ℝ V) (θ : EuclideanSpace ℝ (Fin p))
    (ev_x : Module.Dual ℝ (extendedTangentSpace v (greenLift ha f) θ)) : V :=
  ((ha.flip.restrictSubmodule (extendedTangentSpace v (greenLift ha f) θ)).solutionOfFunctional
    ev_x.toContinuousLinearMap : extendedTangentSpace v (greenLift ha f) θ)

theorem localGreenSection_def (ha : IsCoercive a) (v : EuclideanSpace ℝ (Fin p) → V)
    (f : StrongDual ℝ V) (θ : EuclideanSpace ℝ (Fin p))
    (ev_x : Module.Dual ℝ (extendedTangentSpace v (greenLift ha f) θ)) :
    localGreenSection ha v f θ ev_x =
      ((ha.flip.restrictSubmodule (extendedTangentSpace v (greenLift ha f) θ)).solutionOfFunctional
        ev_x.toContinuousLinearMap : extendedTangentSpace v (greenLift ha f) θ) := by rfl

@[simp]
theorem localGreenSection_mem (ha : IsCoercive a) (v : EuclideanSpace ℝ (Fin p) → V)
    (f : StrongDual ℝ V) (θ : EuclideanSpace ℝ (Fin p))
    (ev_x : Module.Dual ℝ (extendedTangentSpace v (greenLift ha f) θ)) :
    localGreenSection ha v f θ ev_x ∈ extendedTangentSpace v (greenLift ha f) θ := by
  rw [localGreenSection_def]
  exact Subtype.coe_prop _

/-- Right variational reproducing property $a(w, \mathfrak{g}_{\theta, x}) = \mathrm{ev}_x(w)$ of
`localGreenSection` across all $w \in \overline{T_\theta \mathcal{M}_v}$. -/
@[simp, grind =]
theorem apply_localGreenSection (ha : IsCoercive a) (v : EuclideanSpace ℝ (Fin p) → V)
    (f : StrongDual ℝ V) (θ : EuclideanSpace ℝ (Fin p))
    (ev_x : Module.Dual ℝ (extendedTangentSpace v (greenLift ha f) θ))
    (w : extendedTangentSpace v (greenLift ha f) θ) :
    a (w : V) (localGreenSection ha v f θ ev_x) = ev_x w := by
  rw [localGreenSection_def]
  have h :=
    (ha.flip.restrictSubmodule
      (extendedTangentSpace v (greenLift ha f) θ)).apply_solutionOfFunctional_eq
      ev_x.toContinuousLinearMap w
  simpa only [ContinuousLinearMap.bilinearComp_apply, Submodule.subtypeL_apply,
    ContinuousLinearMap.flip_apply, LinearMap.coe_toContinuousLinearMap'] using h

/-- Uniqueness of `localGreenSection` inside `extendedTangentSpace v (greenLift ha f) θ`. -/
theorem eq_localGreenSection (ha : IsCoercive a) {v : EuclideanSpace ℝ (Fin p) → V}
    {f : StrongDual ℝ V} {θ : EuclideanSpace ℝ (Fin p)}
    {ev_x : Module.Dual ℝ (extendedTangentSpace v (greenLift ha f) θ)} {g : V}
    (hg_mem : g ∈ extendedTangentSpace v (greenLift ha f) θ)
    (hg : ∀ w : extendedTangentSpace v (greenLift ha f) θ, a (w : V) g = ev_x w) :
    g = localGreenSection ha v f θ ev_x := by
  rw [localGreenSection_def]
  refine congrArg Subtype.val
    ((ha.flip.restrictSubmodule
      (extendedTangentSpace v (greenLift ha f) θ)).eq_solutionOfFunctional
      (u := ⟨g, hg_mem⟩) fun w ↦ ?_)
  simpa only [ContinuousLinearMap.bilinearComp_apply, Submodule.subtypeL_apply,
    ContinuousLinearMap.flip_apply, LinearMap.coe_toContinuousLinearMap'] using hg w

/-- Existence and uniqueness of the local Green section
$\mathfrak{g}_{\theta, x} \in \overline{T_\theta \mathcal{M}_v}$ reproducing `ev_x` on
`extendedTangentSpace v (greenLift ha f) θ`. -/
theorem existsUnique_localGreenSection (ha : IsCoercive a) (v : EuclideanSpace ℝ (Fin p) → V)
    (f : StrongDual ℝ V) (θ : EuclideanSpace ℝ (Fin p))
    (ev_x : Module.Dual ℝ (extendedTangentSpace v (greenLift ha f) θ)) :
    ∃! g : V,
      g ∈ extendedTangentSpace v (greenLift ha f) θ ∧
        ∀ w : extendedTangentSpace v (greenLift ha f) θ, a (w : V) g = ev_x w :=
  ⟨localGreenSection ha v f θ ev_x,
    ⟨localGreenSection_mem ha v f θ ev_x, apply_localGreenSection ha v f θ ev_x⟩,
    fun _ ⟨hg_mem, hg⟩ ↦ eq_localGreenSection ha hg_mem hg⟩

/-- **Green interpolation equivalence**: testing the linearized weak PDE residual
$\mathrm{d}\Gamma_\theta^A[\xi] - r_\theta^A$ against the local Green sections
$\mathfrak{g}_{\theta, x_i}$ vanishes at all collocation points $x_i$ if and only if the model
variation $\mathrm{d}v_\theta[\xi]$ interpolates the solution error $v_\theta - u$ under `evalAt`
at every $x_i$. -/
theorem green_interpolation_condition_iff {Ω : Type*}
    (ha : IsCoercive a) {v : EuclideanSpace ℝ (Fin p) → V}
    (f : StrongDual ℝ V) {θ : EuclideanSpace ℝ (Fin p)}
    (evalAt : Ω → Module.Dual ℝ (extendedTangentSpace v (greenLift ha f) θ))
    (pts : Fin N → Ω) (ξ : EuclideanSpace ℝ (Fin p))
    (hv : DifferentiableAt ℝ v θ) :
    (∀ i : Fin N,
        (fderiv ℝ (ellipticCompoundModel a v) θ ξ -
            functionalResidual (ellipticCompoundModel a v) f θ)
          (localGreenSection ha v f θ (evalAt (pts i))) = 0) ↔
      ∀ i : Fin N,
        evalAt (pts i)
          ⟨fderiv ℝ v θ ξ,
            fderiv_apply_mem_extendedTangentSpace v (greenLift ha f) θ ξ⟩ =
        evalAt (pts i)
          ⟨v θ - greenLift ha f,
            sub_mem_extendedTangentSpace_self v (greenLift ha f) θ⟩ := by
  refine forall_congr' fun i ↦ ?_
  rw [fderiv_ellipticCompoundModel_apply a ξ hv, functionalResidual_ellipticCompoundModel ha v f θ,
    sub_apply, weakBilinOperator_apply, weakBilinOperator_apply, ← sub_apply, ← map_sub]
  have hmem :
      fderiv ℝ v θ ξ - (v θ - greenLift ha f) ∈ extendedTangentSpace v (greenLift ha f) θ := by
    simpa only [functionalResidual_apply] using
      sub_mem_extendedTangentSpace v (greenLift ha f) θ ξ
  have hsub :
      (⟨fderiv ℝ v θ ξ - (v θ - greenLift ha f), hmem⟩ :
          extendedTangentSpace v (greenLift ha f) θ) =
        ⟨fderiv ℝ v θ ξ, fderiv_apply_mem_extendedTangentSpace v (greenLift ha f) θ ξ⟩ -
          ⟨v θ - greenLift ha f,
            sub_mem_extendedTangentSpace_self v (greenLift ha f) θ⟩ :=
    rfl
  change a (↑(⟨fderiv ℝ v θ ξ - (v θ - greenLift ha f), hmem⟩ :
      extendedTangentSpace v (greenLift ha f) θ))
    (localGreenSection ha v f θ (evalAt (pts i))) = 0 ↔ _
  rw [apply_localGreenSection, hsub, map_sub, sub_eq_zero]

/-- **Global Green-lift measurement correction identity**: for a symmetric coercive bilinear form
$a$ and global Lax--Milgram Green lifts $\mathfrak{g}_{\ell_i} = \mathfrak{L}_a^{-1}[\ell_i]$, the
weak Petrov--Galerkin equation against $\mathfrak{g}_{\ell_i}$ is equivalent to the solution-space
measurement equation $\ell_i(\mathrm{d}v_\theta[\xi]) = \ell_i(v_\theta - u)$. -/
theorem greenLift_measurement_correction_iff
    (ha : IsCoercive a) (f : StrongDual ℝ V) (v : EuclideanSpace ℝ (Fin p) → V)
    (θ : EuclideanSpace ℝ (Fin p)) (ℓ : Fin N → StrongDual ℝ V)
    (ξ : EuclideanSpace ℝ (Fin p)) (i : Fin N)
    (hsymm : ∀ w₁ w₂ : V, a w₁ w₂ = a w₂ w₁) :
    (a (fderiv ℝ v θ ξ) (greenLift ha (ℓ i)) =
        a (v θ) (greenLift ha (ℓ i)) - f (greenLift ha (ℓ i))) ↔
      ℓ i (fderiv ℝ v θ ξ) = ℓ i (v θ - greenLift ha f) := by
  have hf : f (greenLift ha (ℓ i)) = ℓ i (greenLift ha f) := by
    rw [← apply_greenLift_left ha f (greenLift ha (ℓ i)),
      apply_greenLift_right hsymm ha (ℓ i) (greenLift ha f)]
  rw [apply_greenLift_right hsymm ha (ℓ i) (fderiv ℝ v θ ξ),
    apply_greenLift_right hsymm ha (ℓ i) (v θ), hf, ← map_sub]

/-- Weak residual component formula $b_{\theta, i}^Z = \ell_i(v_\theta - u)$ when the test
functions are global Green lifts $\mathfrak{z}_i = \mathfrak{g}_{\ell_i}$ of a symmetric coercive
form $a$. -/
theorem weakResidualVec_greenLift_apply
    (ha : IsCoercive a) (f : StrongDual ℝ V) (v : EuclideanSpace ℝ (Fin p) → V)
    (ℓ : Fin N → StrongDual ℝ V) (θ : EuclideanSpace ℝ (Fin p)) (i : Fin N)
    (hsymm : ∀ w₁ w₂ : V, a w₁ w₂ = a w₂ w₁) :
    weakResidualVec a f v (fun j ↦ greenLift ha (ℓ j)) θ i =
      ℓ i (v θ - greenLift ha f) := by
  rw [weakResidualVec_apply, apply_greenLift_right hsymm ha (ℓ i) (v θ),
    ← apply_greenLift_left ha f (greenLift ha (ℓ i)),
    apply_greenLift_right hsymm ha (ℓ i) (greenLift ha f), ← map_sub]

/-- Weak Jacobian action $(J_\theta^Z \xi)_i = \ell_i(\mathrm{d}v_\theta[\xi])$ when the test
functions are global Green lifts $\mathfrak{z}_i = \mathfrak{g}_{\ell_i}$ of a symmetric coercive
form $a$. -/
theorem weakJacobian_greenLift_apply
    (ha : IsCoercive a) (v : EuclideanSpace ℝ (Fin p) → V) (ℓ : Fin N → StrongDual ℝ V)
    (θ ξ : EuclideanSpace ℝ (Fin p)) (i : Fin N)
    (hsymm : ∀ w₁ w₂ : V, a w₁ w₂ = a w₂ w₁) :
    weakJacobian a v (fun j ↦ greenLift ha (ℓ j)) θ ξ i = ℓ i (fderiv ℝ v θ ξ) := by
  rw [weakJacobian_apply, apply_greenLift_right hsymm ha (ℓ i) (fderiv ℝ v θ ξ)]

end GreenSections

section EllipticSobolevGN

open MeasureTheory

attribute [local instance] TauCeti.W1p0.instInnerProductSpace TauCeti.W1p0.instNormedAddCommGroup
attribute [local instance] TauCeti.PDE.instSeminormedAddCommGroupW1p TauCeti.PDE.instNormedSpaceW1p

variable {p N n : ℕ} {Omega : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1)))}
  {A : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
  {α β : ℝ}

/-- The principal divergence-form energy bilinear form `TauCeti.PDE.energyFormH1L0` on the Hilbert
space $H_0^1(\Omega)$ (`TauCeti.W1p0 volume Omega 2` equipped with its Hilbert inner-product norm).
-/
def sobolevEnergyFormL0
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (A x) 0 0) ⊤ (volume.restrict Omega)) :
    TauCeti.W1p0 volume Omega 2 →L[ℝ] TauCeti.W1p0 volume Omega 2 →L[ℝ] ℝ :=
  TauCeti.PDE.energyFormH1L0 (mu := volume) (Omega := Omega) (a := A) (b := 0) (c := 0) hcoeff

/-- Pointwise definitional formula for `sobolevEnergyFormL0`. -/
theorem sobolevEnergyFormL0_def
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (A x) 0 0) ⊤ (volume.restrict Omega))
    (u v : TauCeti.W1p0 volume Omega 2) :
    sobolevEnergyFormL0 hcoeff u v =
      TauCeti.PDE.energyFormH1 A 0 0 (u : TauCeti.W1p volume Omega 2)
        (v : TauCeti.W1p volume Omega 2) :=
  TauCeti.PDE.energyFormH1L0_apply (mu := volume) (Omega := Omega) (a := A) (b := 0) (c := 0)
    hcoeff u v

@[simp, grind =]
theorem sobolevEnergyFormL0_apply
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (A x) 0 0) ⊤ (volume.restrict Omega))
    (u v : TauCeti.W1p0 volume Omega 2) :
    sobolevEnergyFormL0 hcoeff u v =
      TauCeti.PDE.energyFormH1 A 0 0 (u : TauCeti.W1p volume Omega 2)
        (v : TauCeti.W1p volume Omega 2) :=
  sobolevEnergyFormL0_def hcoeff u v

/-- The $L^2(\Omega)$ Dirichlet forcing functional `TauCeti.PDE.dirichletForcing` on the Hilbert
space $H_0^1(\Omega)$ (`TauCeti.W1p0 volume Omega 2`). -/
def sobolevDirichletForcing
    (f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    StrongDual ℝ (TauCeti.W1p0 volume Omega 2) :=
  TauCeti.PDE.dirichletForcing (ι := Fin (n + 1)) (mu := volume) (Omega := Omega) f

/-- Pointwise definitional formula for `sobolevDirichletForcing`. -/
theorem sobolevDirichletForcing_def
    (f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (v : TauCeti.W1p0 volume Omega 2) :
    sobolevDirichletForcing f v = ⟪f, TauCeti.W1p.value (v : TauCeti.W1p volume Omega 2)⟫_ℝ :=
  TauCeti.PDE.dirichletForcing_apply (ι := Fin (n + 1)) (mu := volume) (Omega := Omega) f v

@[simp, grind =]
theorem sobolevDirichletForcing_apply
    (f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (v : TauCeti.W1p0 volume Omega 2) :
    sobolevDirichletForcing f v = ⟪f, TauCeti.W1p.value (v : TauCeti.W1p volume Omega 2)⟫_ℝ :=
  TauCeti.PDE.dirichletForcing_apply (ι := Fin (n + 1)) (mu := volume) (Omega := Omega) f v

/-- Coercivity of `sobolevEnergyFormL0` on $H_0^1(\Omega)$ for a measurable uniformly elliptic
matrix field $A$ on $\Omega \subseteq B(z_0, R)$. -/
theorem isCoercive_sobolevEnergyFormL0_of_subset_ball
    (hA : TauCeti.PDE.UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) A α β)
    (hA_meas : AEStronglyMeasurable A (volume.restrict Omega))
    {z₀ : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    (hball : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Metric.ball z₀ R)
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (A x) 0 0) ⊤ (volume.restrict Omega)) :
    IsCoercive (sobolevEnergyFormL0 hcoeff) :=
  isCoercive_energyFormH1L0_of_uniformlyEllipticOn_subset_ball hA hA_meas hball hcoeff

/-- Concrete instantiation of `weakResidualVec` on $H_0^1(\Omega)$ (`TauCeti.W1p0 volume Omega 2`)
with `sobolevEnergyFormL0` and $L^2(\Omega)$ right-hand side `sobolevDirichletForcing`: each weak
residual entry equals the gradient integral minus $\int_\Omega f \mathfrak{z}_i\,\mathrm{d}x$. -/
theorem weakResidualVec_energyFormH1L0_dirichletForcing_eq_setIntegral
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (A x) 0 0) ⊤ (volume.restrict Omega))
    (f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (v : EuclideanSpace ℝ (Fin p) → TauCeti.W1p0 volume Omega 2)
    (z : Fin N → TauCeti.W1p0 volume Omega 2)
    (θ : EuclideanSpace ℝ (Fin p)) (i : Fin N) :
    weakResidualVec (V := TauCeti.W1p0 volume Omega 2)
        (sobolevEnergyFormL0 hcoeff) (sobolevDirichletForcing f) v z θ i =
      (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))),
          TauCeti.PDE.matrixBilinearForm (A x)
            (TauCeti.W1p.gradient (z i : TauCeti.W1p volume Omega 2) x)
            (TauCeti.W1p.gradient (v θ : TauCeti.W1p volume Omega 2) x)) -
        ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))),
          f x * TauCeti.W1p.value (z i : TauCeti.W1p volume Omega 2) x :=
  (weakResidualVec_apply (V := TauCeti.W1p0 volume Omega 2)
    (sobolevEnergyFormL0 hcoeff) (sobolevDirichletForcing f) v z θ i).trans
    (congrArg₂ Sub.sub
      ((sobolevEnergyFormL0_apply hcoeff (v θ) (z i)).trans
        (TauCeti.PDE.energyFormH1_zero_zero_eq_setIntegral A
          (v θ : TauCeti.W1p volume Omega 2) (z i : TauCeti.W1p volume Omega 2)))
      (TauCeti.PDE.dirichletForcing_apply_eq_setIntegral
        (ι := Fin (n + 1)) (mu := volume) (Omega := Omega) f (z i)))

/-- Concrete instantiation of `weakJacobian` on $H_0^1(\Omega)$ (`TauCeti.W1p0 volume Omega 2`):
for a differentiable $H_0^1(\Omega)$-valued parametric model $v$, `weakJacobian` for
`sobolevEnergyFormL0` coincides with `discreteFunctionalJacobian` of `ellipticCompoundModel` with
$L^2(\Omega)$ forcing `sobolevDirichletForcing`. -/
theorem weakJacobian_energyFormH1L0_eq_discreteFunctionalJacobian
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (A x) 0 0) ⊤ (volume.restrict Omega))
    (f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    {v : EuclideanSpace ℝ (Fin p) → TauCeti.W1p0 volume Omega 2}
    {θ : EuclideanSpace ℝ (Fin p)}
    (z : Fin N → TauCeti.W1p0 volume Omega 2) (hv : DifferentiableAt ℝ v θ) :
    weakJacobian (V := TauCeti.W1p0 volume Omega 2) (sobolevEnergyFormL0 hcoeff) v z θ =
      discreteFunctionalJacobian
        (ℋ := StrongDual ℝ (TauCeti.W1p0 volume Omega 2))
        (ellipticCompoundModel (V := TauCeti.W1p0 volume Omega 2) (sobolevEnergyFormL0 hcoeff) v)
        (sobolevDirichletForcing f) θ
        (weakTestMeasurement (V := TauCeti.W1p0 volume Omega 2)
          (sobolevEnergyFormL0 hcoeff) (sobolevDirichletForcing f) v θ z) :=
  weakJacobian_eq_discreteFunctionalJacobian (V := TauCeti.W1p0 volume Omega 2)
    (sobolevEnergyFormL0 hcoeff) (sobolevDirichletForcing f) z hv

/-- Concrete instantiation of `weakResidualVec_eq_discreteFunctionalResidual` on $H_0^1(\Omega)$
(`TauCeti.W1p0 volume Omega 2`) with `sobolevEnergyFormL0` and $L^2(\Omega)$ forcing
`sobolevDirichletForcing`. -/
theorem weakResidualVec_energyFormH1L0_eq_discreteFunctionalResidual
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (A x) 0 0) ⊤ (volume.restrict Omega))
    (f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (v : EuclideanSpace ℝ (Fin p) → TauCeti.W1p0 volume Omega 2)
    (z : Fin N → TauCeti.W1p0 volume Omega 2)
    (θ : EuclideanSpace ℝ (Fin p)) :
    weakResidualVec (V := TauCeti.W1p0 volume Omega 2)
        (sobolevEnergyFormL0 hcoeff) (sobolevDirichletForcing f) v z θ =
      discreteFunctionalResidual
        (ellipticCompoundModel (V := TauCeti.W1p0 volume Omega 2) (sobolevEnergyFormL0 hcoeff) v)
        (sobolevDirichletForcing f) θ
        (weakTestMeasurement (V := TauCeti.W1p0 volume Omega 2)
          (sobolevEnergyFormL0 hcoeff) (sobolevDirichletForcing f) v θ z) :=
  weakResidualVec_eq_discreteFunctionalResidual (V := TauCeti.W1p0 volume Omega 2)
    (sobolevEnergyFormL0 hcoeff) (sobolevDirichletForcing f) v z θ

/-- Entrywise gradient-integral formula for `weakJacobianMatrix` on $H_0^1(\Omega)$
(`TauCeti.W1p0 volume Omega 2`) with `sobolevEnergyFormL0`. -/
theorem weakJacobianMatrix_energyFormH1L0_apply_eq_setIntegral
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (A x) 0 0) ⊤ (volume.restrict Omega))
    (v : EuclideanSpace ℝ (Fin p) → TauCeti.W1p0 volume Omega 2)
    (z : Fin N → TauCeti.W1p0 volume Omega 2)
    (θ : EuclideanSpace ℝ (Fin p)) (i : Fin N) (j : Fin p) :
    weakJacobianMatrix (V := TauCeti.W1p0 volume Omega 2) (sobolevEnergyFormL0 hcoeff) v z θ i j =
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        TauCeti.PDE.matrixBilinearForm (A x)
          (TauCeti.W1p.gradient (z i : TauCeti.W1p volume Omega 2) x)
          (TauCeti.W1p.gradient
            (paramDeriv (ℋ := TauCeti.W1p0 volume Omega 2) v θ j :
              TauCeti.W1p volume Omega 2) x) :=
  (weakJacobianMatrix_apply (V := TauCeti.W1p0 volume Omega 2)
    (sobolevEnergyFormL0 hcoeff) v z θ i j).trans
    ((sobolevEnergyFormL0_apply hcoeff
        (paramDeriv (ℋ := TauCeti.W1p0 volume Omega 2) v θ j) (z i)).trans
      (TauCeti.PDE.energyFormH1_zero_zero_eq_setIntegral A
        (paramDeriv (ℋ := TauCeti.W1p0 volume Omega 2) v θ j : TauCeti.W1p volume Omega 2)
        (z i : TauCeti.W1p volume Omega 2)))

/-- Symmetry of `sobolevEnergyFormL0` on $H_0^1(\Omega)$ for an almost-everywhere symmetric
diffusion matrix field $A$. -/
theorem sobolevEnergyFormL0_comm
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (A x) 0 0) ⊤ (volume.restrict Omega))
    (hA_symm : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      (A x).IsSymm)
    (u w : TauCeti.W1p0 volume Omega 2) :
    sobolevEnergyFormL0 hcoeff u w = sobolevEnergyFormL0 hcoeff w u :=
  (sobolevEnergyFormL0_apply hcoeff u w).trans
    ((TauCeti.PDE.energyFormH1_comm_of_isSymm_ae hA_symm u w).trans
      (sobolevEnergyFormL0_apply hcoeff w u).symm)

/-- Concrete instantiation of the global Green-lift measurement identity on $H_0^1(\Omega)$
(`TauCeti.W1p0 volume Omega 2`) for an almost-everywhere symmetric uniformly elliptic matrix field
$A$ on $\Omega$ and $L^2(\Omega)$ forcing `sobolevDirichletForcing`: testing the weak
Petrov--Galerkin equation against the Green lifts $\mathfrak{g}_{\ell_j}$ reduces to the
solution-space error measurement $\ell_i(\mathrm{d}v_\theta[\xi]) = \ell_i(v_\theta - u)$. -/
theorem greenLift_energyFormH1L0_dirichletForcing_correction_iff
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (A x) 0 0) ⊤ (volume.restrict Omega))
    (ha : IsCoercive (sobolevEnergyFormL0 hcoeff))
    (f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (v : EuclideanSpace ℝ (Fin p) → TauCeti.W1p0 volume Omega 2)
    (θ : EuclideanSpace ℝ (Fin p))
    (ℓ : Fin N → StrongDual ℝ (TauCeti.W1p0 volume Omega 2))
    (ξ : EuclideanSpace ℝ (Fin p)) (i : Fin N)
    (hA_symm : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      (A x).IsSymm) :
    weakJacobian (V := TauCeti.W1p0 volume Omega 2) (sobolevEnergyFormL0 hcoeff) v
        (fun j ↦ greenLift (V := TauCeti.W1p0 volume Omega 2) ha (ℓ j)) θ ξ i =
      weakResidualVec (V := TauCeti.W1p0 volume Omega 2)
        (sobolevEnergyFormL0 hcoeff) (sobolevDirichletForcing f) v
        (fun j ↦ greenLift (V := TauCeti.W1p0 volume Omega 2) ha (ℓ j)) θ i ↔
      ℓ i (fderiv ℝ v θ ξ) =
        ℓ i (v θ -
          greenLift (V := TauCeti.W1p0 volume Omega 2) ha (sobolevDirichletForcing f)) :=
  Eq.to_iff (congrArg₂ Eq
    (weakJacobian_greenLift_apply (V := TauCeti.W1p0 volume Omega 2) ha v ℓ θ ξ i
      (sobolevEnergyFormL0_comm hcoeff hA_symm))
    (weakResidualVec_greenLift_apply (V := TauCeti.W1p0 volume Omega 2) ha
      (sobolevDirichletForcing f) v ℓ θ i (sobolevEnergyFormL0_comm hcoeff hA_symm)))

end EllipticSobolevGN

end Papers.arxiv_2609_20641
