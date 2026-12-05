module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Veronica Centorrino, Rawan Hoteit,
Efe C. Balta, and John Lygeros, "A Unified Control-Theoretic Framework for Saddle-Point
Dynamics in Constrained Optimization", arXiv:2604.09252 (v2),
https://arxiv.org/abs/2604.09252. Original paper copyright (c) 2026 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Equality-Constrained Optimization and PID Saddle-Point Flow Definitions

This module formalizes the foundational objects, differential operators, control-theoretic plant,
and closed-loop proportional-integral-derivative (PID) dynamical systems from Sections 1, 3, and
4.1 of Veronica Centorrino, Rawan Hoteit, Efe C. Balta, and John Lygeros, *"A Unified
Control-Theoretic Framework for Saddle-Point Dynamics in Constrained Optimization"*
(`arXiv:2604.09252v2`).

All primal and dual variables are modeled on the canonical Euclidean spaces
`EuclideanSpace ℝ (Fin n)` and `EuclideanSpace ℝ (Fin m)`. We establish coordinate and inner-product
bridges between Fréchet derivatives, gradients, and matrix-vector multiplication via
`Papers.arxiv_2604_09252.jacobian` and `Matrix.toEuclideanLin`, and then formalize:

1. Equality-constrained optimization problems $\min_{x \in \mathbb{R}^n} f(x)$ subject to
   $h(x) = 0_m$, their feasible sets, Lagrangians $L(x, \lambda) = f(x) + \langle \lambda, h(x)
   \rangle$, partial Lagrangian gradients, and first-order stationary points.
2. The open-loop primal-dual input-output system $\dot{x} = -\nabla f(x) - J_h(x)^\top \lambda$,
   $y = h(x)$, together with the equivalence between stationary points and feasible open-loop
   equilibria.
3. The PID multiplier feedback law, the second-order PID-CMO closed-loop system, the
   state-dependent Riemannian metric $M(x) = I_n + k_d J_h(x)^\top J_h(x)$ and its positive
   definiteness and Loewner lower bound $I_n \preceq M(x)$ for $k_d \ge 0$, the augmented
   Lagrangian $L_{\mathrm{aug}}(x, \xi) = f(x) + \langle \xi, h(x) \rangle + \frac{k_p}{2}
   \|h(x)\|^2$, the closed-loop PID saddle-point flow (PID-SPF), and its explicit Riemannian
   saddle-point vector field.
4. A concrete two-variable equality-constrained quadratic benchmark $\min \frac{1}{2}(x_0^2 +
   x_1^2)$ subject to $x_0 + x_1 - 1 = 0$, verifying that $((1/2, 1/2), -1/2)$ is its unique
   stationary point and an equilibrium of the open-loop, PID-CMO, and PID-SPF systems.

## Main declarations

- `Papers.arxiv_2604_09252.jacobian`, `Papers.arxiv_2604_09252.toEuclideanLin_jacobian_apply`,
  `Papers.arxiv_2604_09252.inner_toEuclideanLin_transpose`,
  `Papers.arxiv_2604_09252.inner_toEuclideanLin_jacobian_transpose`,
  `Papers.arxiv_2604_09252.jacobian_affine`,
  `Papers.arxiv_2604_09252.hasGradientAt_inner_const_comp`,
  `Papers.arxiv_2604_09252.gradient_inner_const_comp`,
  `Papers.arxiv_2604_09252.hasGradientAt_half_norm_sq_comp`,
  `Papers.arxiv_2604_09252.gradient_half_norm_sq_comp`.
- `Papers.arxiv_2604_09252.EqConstrainedProblem`,
  `Papers.arxiv_2604_09252.EqConstrainedProblem.IsFeasible`,
  `Papers.arxiv_2604_09252.EqConstrainedProblem.feasibleSet`,
  `Papers.arxiv_2604_09252.EqConstrainedProblem.HasFeasiblePoint`,
  `Papers.arxiv_2604_09252.EqConstrainedProblem.lagrangian`,
  `Papers.arxiv_2604_09252.EqConstrainedProblem.IsStationaryPoint`.
- `Papers.arxiv_2604_09252.EqConstrainedProblem.openLoopPrimalRHS`,
  `Papers.arxiv_2604_09252.EqConstrainedProblem.openLoopOutput`,
  `Papers.arxiv_2604_09252.EqConstrainedProblem.IsOpenLoopTrajectory`,
  `Papers.arxiv_2604_09252.EqConstrainedProblem.IsOpenLoopEquilibrium`,
  `Papers.arxiv_2604_09252.EqConstrainedProblem.isStationaryPoint_iff_isOpenLoopEquilibrium`.
- `Papers.arxiv_2604_09252.pidController`,
  `Papers.arxiv_2604_09252.EqConstrainedProblem.IsPIDCMOTrajectory`,
  `Papers.arxiv_2604_09252.EqConstrainedProblem.IsPIDCMOEquilibrium`,
  `Papers.arxiv_2604_09252.pidMetric`, `Papers.arxiv_2604_09252.posDef_pidMetric`,
  `Papers.arxiv_2604_09252.one_le_pidMetric`,
  `Papers.arxiv_2604_09252.bijective_toEuclideanLin_pidMetric`,
  `Papers.arxiv_2604_09252.toEuclideanLin_pidMetric_eq_iff`,
  `Papers.arxiv_2604_09252.EqConstrainedProblem.augLagrangian`,
  `Papers.arxiv_2604_09252.EqConstrainedProblem.pidSPFPrimalForce`,
  `Papers.arxiv_2604_09252.EqConstrainedProblem.IsPIDSPFTrajectory`,
  `Papers.arxiv_2604_09252.EqConstrainedProblem.IsPIDSPFEquilibrium`,
  `Papers.arxiv_2604_09252.EqConstrainedProblem.riemannianSaddleVectorField`.
- `Papers.arxiv_2604_09252.quadraticBenchmark`,
  `Papers.arxiv_2604_09252.isStationaryPoint_quadraticBenchmark_iff`.

## Source correspondence

- `\label{eq:eq_constrained}`: `Papers.arxiv_2604_09252.EqConstrainedProblem`,
  `Papers.arxiv_2604_09252.EqConstrainedProblem.IsFeasible`,
  `Papers.arxiv_2604_09252.EqConstrainedProblem.feasibleSet`,
  `Papers.arxiv_2604_09252.EqConstrainedProblem.HasFeasiblePoint`.
- `\label{eq:condition_stationary_point}`: `EqConstrainedProblem.lagrangian`,
  `Papers.arxiv_2604_09252.EqConstrainedProblem.IsStationaryPoint`,
  `Papers.arxiv_2604_09252.EqConstrainedProblem.isStationaryPoint_iff_gradient_lagrangian`.
- `\label{eq:open_system}`: `Papers.arxiv_2604_09252.EqConstrainedProblem.openLoopPrimalRHS`,
  `Papers.arxiv_2604_09252.EqConstrainedProblem.openLoopOutput`,
  `Papers.arxiv_2604_09252.EqConstrainedProblem.IsOpenLoopTrajectory`,
  `Papers.arxiv_2604_09252.EqConstrainedProblem.IsOpenLoopEquilibrium`.
- `\label{lem:stat_points_equilibria}`:
  `Papers.arxiv_2604_09252.EqConstrainedProblem.isStationaryPoint_iff_isOpenLoopEquilibrium`.
- `\label{eq:pid_controller}`: `Papers.arxiv_2604_09252.pidController`.
- `\label{eq:pid_cmo}`: `Papers.arxiv_2604_09252.EqConstrainedProblem.IsPIDCMOTrajectory`,
  `Papers.arxiv_2604_09252.EqConstrainedProblem.IsPIDCMOEquilibrium`,
  `Papers.arxiv_2604_09252.EqConstrainedProblem.isPIDCMOEquilibrium_iff`.
- `\label{eq:closed_loop_metric}`: `Papers.arxiv_2604_09252.pidMetric`,
  `Papers.arxiv_2604_09252.posDef_pidMetric`,
  `Papers.arxiv_2604_09252.EqConstrainedProblem.augLagrangian`,
  `Papers.arxiv_2604_09252.EqConstrainedProblem.pidSPFPrimalForce`,
  `Papers.arxiv_2604_09252.EqConstrainedProblem.IsPIDSPFTrajectory`,
  `Papers.arxiv_2604_09252.EqConstrainedProblem.IsPIDSPFEquilibrium`,
  `Papers.arxiv_2604_09252.EqConstrainedProblem.isPIDSPFEquilibrium_iff`.
- `\label{eq:riemannian_saddle_explicit}`:
  `Papers.arxiv_2604_09252.EqConstrainedProblem.riemannianSaddleVectorField`.
-/

public section

noncomputable section

open InnerProductSpace Set
open scoped Gradient InnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2604_09252

/-! ### Jacobian Matrix and Euclidean-Matrix Coordinate Bridges -/

section Jacobian

variable {n m : ℕ}

/-- The $m \times n$ Jacobian matrix $J_h(x)$ of a map
`h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)` at `x`, whose $(i, j)$ entry is the $i$-th
coordinate of the Fréchet derivative of `h` at `x` applied to the $j$-th standard basis vector. -/
def jacobian (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ (fderiv ℝ h x (EuclideanSpace.single j 1)).ofLp i

/-- Definitional expansion of `Papers.arxiv_2604_09252.jacobian`. -/
lemma jacobian_def (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    jacobian h x =
      Matrix.of fun i j ↦ (fderiv ℝ h x (EuclideanSpace.single j 1)).ofLp i := by rfl

@[simp, grind =]
lemma jacobian_apply (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) (j : Fin n) :
    jacobian h x i j = (fderiv ℝ h x (EuclideanSpace.single j 1)).ofLp i := by rfl

/-- Applying the Euclidean linear map of `jacobian h x` to any vector `v` recovers the Fréchet
derivative `fderiv ℝ h x v`. -/
@[simp, grind =]
theorem toEuclideanLin_jacobian_apply
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x v : EuclideanSpace ℝ (Fin n)) :
    (jacobian h x).toEuclideanLin v = fderiv ℝ h x v := by
  have hv : v = ∑ j : Fin n, v.ofLp j • EuclideanSpace.single j (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  ext i
  conv_rhs => rw [hv]
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, map_sum, map_smul, mul_comm]

/-- The transpose of a real rectangular matrix represents the Euclidean adjoint with respect to the
standard inner products on `EuclideanSpace ℝ (Fin m)` and `EuclideanSpace ℝ (Fin n)`. -/
@[simp, grind =]
theorem inner_toEuclideanLin_transpose (M : Matrix (Fin m) (Fin n) ℝ)
    (lam : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin n)) :
    ⟪Mᵀ.toEuclideanLin lam, v⟫_ℝ = ⟪lam, M.toEuclideanLin v⟫_ℝ := by
  have hct : Mᵀ = Mᴴ := (Matrix.conjTranspose_eq_transpose_of_trivial M).symm
  rw [hct, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]

/-- Adjoint identity pairing the transposed Jacobian `J_h(x)ᵀ λ` with a tangent vector `v`. -/
@[grind =]
theorem inner_toEuclideanLin_jacobian_transpose
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x v : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) :
    ⟪(jacobian h x)ᵀ.toEuclideanLin lam, v⟫_ℝ = ⟪lam, fderiv ℝ h x v⟫_ℝ := by
  rw [inner_toEuclideanLin_transpose, toEuclideanLin_jacobian_apply]

/-- The Jacobian of an affine map `y ↦ A y - b` is everywhere equal to `A`. -/
@[simp]
theorem jacobian_affine (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    jacobian (fun y ↦ A.toEuclideanLin y - b) x = A := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    A.toEuclideanLin.toContinuousLinearMap
  have hderiv : HasFDerivAt (fun y ↦ A.toEuclideanLin y - b) L x :=
    L.hasFDerivAt.sub_const b
  ext i j
  rw [jacobian_apply, hderiv.fderiv]
  simp [L, Matrix.toLpLin_apply]

/-- If `h` is differentiable at `x`, the scalar inner-product pairing `y ↦ ⟪lam, h y⟫_ℝ` has
gradient `(jacobian h x)ᵀ.toEuclideanLin lam` at `x`. -/
theorem hasGradientAt_inner_const_comp
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (lam : EuclideanSpace ℝ (Fin m))
    (hh : DifferentiableAt ℝ h x) :
    HasGradientAt (fun y ↦ ⟪lam, h y⟫_ℝ) ((jacobian h x)ᵀ.toEuclideanLin lam) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine ((innerSL ℝ lam).hasFDerivAt.comp x hh.hasFDerivAt).congr_fderiv ?_
  ext v
  simp

/-- If `h` is differentiable at `x`, the gradient of `y ↦ ⟪lam, h y⟫_ℝ` at `x` is
`(jacobian h x)ᵀ.toEuclideanLin lam`. -/
theorem gradient_inner_const_comp
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (lam : EuclideanSpace ℝ (Fin m))
    (hh : DifferentiableAt ℝ h x) :
    gradient (fun y ↦ ⟪lam, h y⟫_ℝ) x = (jacobian h x)ᵀ.toEuclideanLin lam :=
  (hasGradientAt_inner_const_comp lam hh).gradient

/-- If `h` is differentiable at `x`, the penalized squared-norm map `y ↦ (kp / 2) * ‖h y‖ ^ 2` has
gradient `kp • (jacobian h x)ᵀ.toEuclideanLin (h x)` at `x`. -/
theorem hasGradientAt_half_norm_sq_comp
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (kp : ℝ) (hh : DifferentiableAt ℝ h x) :
    HasGradientAt (fun y ↦ (kp / 2) * ‖h y‖ ^ 2)
      (kp • (jacobian h x)ᵀ.toEuclideanLin (h x)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hquad : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin m) ↦ (kp / 2) * ‖u‖ ^ 2)
      (toDual ℝ (EuclideanSpace ℝ (Fin m)) (kp • h x)) (h x) := by
    simpa only [add_zero] using (TauCeti.hasGradientAt_mul_norm_sq_add kp 0 (h x)).hasFDerivAt
  refine (hquad.comp x hh.hasFDerivAt).congr_fderiv ?_
  ext v
  simp

/-- If `h` is differentiable at `x`, the gradient of `y ↦ (kp / 2) * ‖h y‖ ^ 2` at `x` is
`kp • (jacobian h x)ᵀ.toEuclideanLin (h x)`. -/
theorem gradient_half_norm_sq_comp
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (kp : ℝ) (hh : DifferentiableAt ℝ h x) :
    gradient (fun y ↦ (kp / 2) * ‖h y‖ ^ 2) x =
      kp • (jacobian h x)ᵀ.toEuclideanLin (h x) :=
  (hasGradientAt_half_norm_sq_comp kp hh).gradient

end Jacobian

/-! ### Equality-Constrained Optimization Problem, Lagrangian, and Stationary Points -/

/-- An equality-constrained optimization problem $\min_{x \in \mathbb{R}^n} f(x)$ subject to
$h(x) = 0_m$, with objective `f` on `EuclideanSpace ℝ (Fin n)` and constraint map `h` into
`EuclideanSpace ℝ (Fin m)`. -/
@[ext]
structure EqConstrainedProblem (n m : ℕ) where
  /-- Objective function $f : \mathbb{R}^n \to \mathbb{R}$. -/
  f : EuclideanSpace ℝ (Fin n) → ℝ
  /-- Equality-constraint map $h : \mathbb{R}^n \to \mathbb{R}^m$. -/
  h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)

namespace EqConstrainedProblem

section ProblemSetup

variable {n m : ℕ} (P : EqConstrainedProblem n m)

/-- A primal point `x` is feasible for `P` when the equality constraint `P.h x = 0` holds. -/
def IsFeasible (x : EuclideanSpace ℝ (Fin n)) : Prop := P.h x = 0

/-- Definitional expansion of `EqConstrainedProblem.IsFeasible`. -/
lemma isFeasible_def (x : EuclideanSpace ℝ (Fin n)) : P.IsFeasible x ↔ P.h x = 0 := by rfl

@[simp, grind =]
lemma isFeasible_iff (x : EuclideanSpace ℝ (Fin n)) : P.IsFeasible x ↔ P.h x = 0 := by rfl

/-- The feasible set $\{x \in \mathbb{R}^n \mid h(x) = 0_m\}$ of `P`. -/
def feasibleSet : Set (EuclideanSpace ℝ (Fin n)) := {x | P.IsFeasible x}

/-- Definitional expansion of `EqConstrainedProblem.feasibleSet`. -/
lemma feasibleSet_def : P.feasibleSet = {x | P.IsFeasible x} := by rfl

@[simp, grind =]
lemma mem_feasibleSet_iff (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ P.feasibleSet ↔ P.h x = 0 := by rfl

/-- Problem `P` admits at least one feasible point $\bar{x} \in \mathbb{R}^n$ with
$h(\bar{x}) = 0_m$. -/
def HasFeasiblePoint : Prop := ∃ x, P.IsFeasible x

/-- Definitional expansion of `EqConstrainedProblem.HasFeasiblePoint`. -/
lemma hasFeasiblePoint_def : P.HasFeasiblePoint ↔ ∃ x, P.IsFeasible x := by rfl

@[simp, grind =]
lemma hasFeasiblePoint_iff : P.HasFeasiblePoint ↔ ∃ x, P.h x = 0 := by rfl

/-- The Lagrangian $L(x, \lambda) = f(x) + \langle \lambda, h(x) \rangle$ associated with `P`. -/
def lagrangian (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) : ℝ :=
  P.f x + ⟪lam, P.h x⟫_ℝ

/-- Definitional expansion of `EqConstrainedProblem.lagrangian`. -/
lemma lagrangian_def : P.lagrangian = fun x lam ↦ P.f x + ⟪lam, P.h x⟫_ℝ := by rfl

@[simp, grind =]
lemma lagrangian_apply (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) :
    P.lagrangian x lam = P.f x + ⟪lam, P.h x⟫_ℝ := by rfl

/-- Primal partial gradient of the Lagrangian: when `P.f` and `P.h` are differentiable at `x`,
$\nabla_x L(x, \lambda) = \nabla f(x) + J_h(x)^\top \lambda$. -/
theorem gradient_lagrangian_fst {x : EuclideanSpace ℝ (Fin n)} (lam : EuclideanSpace ℝ (Fin m))
    (hf : DifferentiableAt ℝ P.f x) (hh : DifferentiableAt ℝ P.h x) :
    gradient (fun y ↦ P.lagrangian y lam) x =
      gradient P.f x + (jacobian P.h x)ᵀ.toEuclideanLin lam := by
  have hinner := hasGradientAt_inner_const_comp lam hh
  change gradient (P.f + fun y ↦ ⟪lam, P.h y⟫_ℝ) x = _
  rw [TauCeti.gradient_add hf hinner.differentiableAt, hinner.gradient]

/-- Primal partial gradient of the Lagrangian: when `P.f` and `P.h` are differentiable at `x`,
`y ↦ P.lagrangian y lam` has gradient `gradient P.f x + (jacobian P.h x)ᵀ.toEuclideanLin lam` at
`x`. -/
theorem hasGradientAt_lagrangian_fst {x : EuclideanSpace ℝ (Fin n)} (lam : EuclideanSpace ℝ (Fin m))
    (hf : DifferentiableAt ℝ P.f x) (hh : DifferentiableAt ℝ P.h x) :
    HasGradientAt (fun y ↦ P.lagrangian y lam)
      (gradient P.f x + (jacobian P.h x)ᵀ.toEuclideanLin lam) x := by
  have hdiff : DifferentiableAt ℝ (fun y ↦ P.lagrangian y lam) x :=
    hf.add (hasGradientAt_inner_const_comp lam hh).differentiableAt
  exact P.gradient_lagrangian_fst lam hf hh ▸ hdiff.hasGradientAt

/-- Dual partial gradient of the Lagrangian: for fixed `x`, the map `μ ↦ P.lagrangian x μ` has
gradient `P.h x` at every `lam`. -/
theorem hasGradientAt_lagrangian_snd (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin m)) :
    HasGradientAt (fun μ ↦ P.lagrangian x μ) (P.h x) lam := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hlin : HasFDerivAt (fun μ : EuclideanSpace ℝ (Fin m) ↦ ⟪P.h x, μ⟫_ℝ)
      (toDual ℝ (EuclideanSpace ℝ (Fin m)) (P.h x)) lam :=
    (toDual ℝ (EuclideanSpace ℝ (Fin m)) (P.h x)).hasFDerivAt
  refine ((hasFDerivAt_const (P.f x) lam).add ?_).congr_fderiv (zero_add _)
  exact hlin.congr_of_eventuallyEq (.of_forall fun μ ↦ real_inner_comm (P.h x) μ)

/-- Dual partial gradient of the Lagrangian: $\nabla_\lambda L(x, \lambda) = h(x)$. -/
@[grind =]
theorem gradient_lagrangian_snd (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin m)) :
    gradient (fun μ ↦ P.lagrangian x μ) lam = P.h x :=
  (P.hasGradientAt_lagrangian_snd x lam).gradient

/-- A primal-dual pair `(xStar, lamStar)` is a first-order stationary point of `P` if
$\nabla f(x^\star) + J_h(x^\star)^\top \lambda^\star = 0_n$ and $h(x^\star) = 0_m$. -/
def IsStationaryPoint (xStar : EuclideanSpace ℝ (Fin n))
    (lamStar : EuclideanSpace ℝ (Fin m)) : Prop :=
  gradient P.f xStar + (jacobian P.h xStar)ᵀ.toEuclideanLin lamStar = 0 ∧ P.h xStar = 0

/-- Definitional expansion of `EqConstrainedProblem.IsStationaryPoint`. -/
lemma isStationaryPoint_def (xStar : EuclideanSpace ℝ (Fin n))
    (lamStar : EuclideanSpace ℝ (Fin m)) :
    P.IsStationaryPoint xStar lamStar ↔
      gradient P.f xStar + (jacobian P.h xStar)ᵀ.toEuclideanLin lamStar = 0 ∧
        P.h xStar = 0 := by rfl

@[simp, grind =]
lemma isStationaryPoint_iff (xStar : EuclideanSpace ℝ (Fin n))
    (lamStar : EuclideanSpace ℝ (Fin m)) :
    P.IsStationaryPoint xStar lamStar ↔
      gradient P.f xStar + (jacobian P.h xStar)ᵀ.toEuclideanLin lamStar = 0 ∧
        P.h xStar = 0 := by rfl

/-- When `P.f` and `P.h` are differentiable at `xStar`, `(xStar, lamStar)` is a stationary point of
`P` if and only if both partial gradients of `P.lagrangian` vanish at `(xStar, lamStar)`. -/
theorem isStationaryPoint_iff_gradient_lagrangian {xStar : EuclideanSpace ℝ (Fin n)}
    (lamStar : EuclideanSpace ℝ (Fin m))
    (hf : DifferentiableAt ℝ P.f xStar) (hh : DifferentiableAt ℝ P.h xStar) :
    P.IsStationaryPoint xStar lamStar ↔
      gradient (fun y ↦ P.lagrangian y lamStar) xStar = 0 ∧
        gradient (fun μ ↦ P.lagrangian xStar μ) lamStar = 0 := by
  rw [isStationaryPoint_def, P.gradient_lagrangian_fst lamStar hf hh, P.gradient_lagrangian_snd]

/-! ### Open-Loop Input-Output System and Stationary-Equilibrium Equivalence -/

/-- Primal vector field $-\nabla f(x) - J_h(x)^\top \lambda$ of the open-loop input-output system
with state `x` and multiplier control input `lam`. -/
def openLoopPrimalRHS (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n) :=
  -gradient P.f x - (jacobian P.h x)ᵀ.toEuclideanLin lam

/-- Definitional expansion of `EqConstrainedProblem.openLoopPrimalRHS`. -/
lemma openLoopPrimalRHS_def :
    P.openLoopPrimalRHS =
      fun x lam ↦ -gradient P.f x - (jacobian P.h x)ᵀ.toEuclideanLin lam := by rfl

@[simp, grind =]
lemma openLoopPrimalRHS_apply (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin m)) :
    P.openLoopPrimalRHS x lam =
      -gradient P.f x - (jacobian P.h x)ᵀ.toEuclideanLin lam := by rfl

/-- When `P.f` and `P.h` are differentiable at `x`, the open-loop primal right-hand side equals
$-\nabla_x L(x, \lambda)$. -/
theorem openLoopPrimalRHS_eq_neg_gradient_lagrangian {x : EuclideanSpace ℝ (Fin n)}
    (lam : EuclideanSpace ℝ (Fin m))
    (hf : DifferentiableAt ℝ P.f x) (hh : DifferentiableAt ℝ P.h x) :
    P.openLoopPrimalRHS x lam = -gradient (fun y ↦ P.lagrangian y lam) x := by
  rw [openLoopPrimalRHS_apply, P.gradient_lagrangian_fst lam hf hh, neg_add_rev]
  abel

/-- Constraint-violation output map $y = h(x)$ of the open-loop system. -/
def openLoopOutput (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) := P.h x

/-- Definitional expansion of `EqConstrainedProblem.openLoopOutput`. -/
lemma openLoopOutput_def : P.openLoopOutput = P.h := by rfl

@[simp, grind =]
lemma openLoopOutput_apply (x : EuclideanSpace ℝ (Fin n)) : P.openLoopOutput x = P.h x := by rfl

/-- A triple `(x, lam, y)` is a trajectory of the open-loop input-output system if
$\dot{x}(t) = -\nabla f(x(t)) - J_h(x(t))^\top \lambda(t)$ and $y(t) = h(x(t))$ for all $t \in
\mathbb{R}$. -/
def IsOpenLoopTrajectory (x : ℝ → EuclideanSpace ℝ (Fin n))
    (lam y : ℝ → EuclideanSpace ℝ (Fin m)) : Prop :=
  (∀ t, HasDerivAt x (P.openLoopPrimalRHS (x t) (lam t)) t) ∧ (∀ t, y t = P.h (x t))

/-- Definitional expansion of `EqConstrainedProblem.IsOpenLoopTrajectory`. -/
lemma isOpenLoopTrajectory_def (x : ℝ → EuclideanSpace ℝ (Fin n))
    (lam y : ℝ → EuclideanSpace ℝ (Fin m)) :
    P.IsOpenLoopTrajectory x lam y ↔
      (∀ t, HasDerivAt x (P.openLoopPrimalRHS (x t) (lam t)) t) ∧
        (∀ t, y t = P.h (x t)) := by rfl

@[simp, grind =]
lemma isOpenLoopTrajectory_iff (x : ℝ → EuclideanSpace ℝ (Fin n))
    (lam y : ℝ → EuclideanSpace ℝ (Fin m)) :
    P.IsOpenLoopTrajectory x lam y ↔
      (∀ t, HasDerivAt x (P.openLoopPrimalRHS (x t) (lam t)) t) ∧
        (∀ t, y t = P.h (x t)) := by rfl

/-- A state `xStar` is an equilibrium of the open-loop primal system under constant control input
`lamStar` when `P.openLoopPrimalRHS xStar lamStar = 0`. -/
def IsOpenLoopEquilibrium (xStar : EuclideanSpace ℝ (Fin n))
    (lamStar : EuclideanSpace ℝ (Fin m)) : Prop :=
  P.openLoopPrimalRHS xStar lamStar = 0

/-- Definitional expansion of `EqConstrainedProblem.IsOpenLoopEquilibrium`. -/
lemma isOpenLoopEquilibrium_def (xStar : EuclideanSpace ℝ (Fin n))
    (lamStar : EuclideanSpace ℝ (Fin m)) :
    P.IsOpenLoopEquilibrium xStar lamStar ↔ P.openLoopPrimalRHS xStar lamStar = 0 := by rfl

@[simp, grind =]
lemma isOpenLoopEquilibrium_iff (xStar : EuclideanSpace ℝ (Fin n))
    (lamStar : EuclideanSpace ℝ (Fin m)) :
    P.IsOpenLoopEquilibrium xStar lamStar ↔
      -gradient P.f xStar - (jacobian P.h xStar)ᵀ.toEuclideanLin lamStar = 0 := by rfl

/-- Constant state, input, and output signals form an open-loop trajectory if and only if
`(xStar, lamStar)` is an open-loop equilibrium and `yStar = P.h xStar`. -/
theorem isOpenLoopTrajectory_const_iff (xStar : EuclideanSpace ℝ (Fin n))
    (lamStar yStar : EuclideanSpace ℝ (Fin m)) :
    P.IsOpenLoopTrajectory (fun _ ↦ xStar) (fun _ ↦ lamStar) (fun _ ↦ yStar) ↔
      P.IsOpenLoopEquilibrium xStar lamStar ∧ yStar = P.h xStar := by
  rw [isOpenLoopTrajectory_def, isOpenLoopEquilibrium_def]
  constructor
  · rintro ⟨hx, hy⟩
    exact ⟨((hasDerivAt_const (0 : ℝ) xStar).unique (hx 0)).symm, hy 0⟩
  · rintro ⟨hx, rfl⟩
    exact ⟨fun t ↦ hx ▸ hasDerivAt_const t xStar, fun _ ↦ rfl⟩

/-- A primal-dual pair `(xStar, lamStar)` is a stationary point of `P` if and only if it is an
equilibrium of the open-loop system under input `lamStar` satisfying `P.h xStar = 0`. -/
theorem isStationaryPoint_iff_isOpenLoopEquilibrium (xStar : EuclideanSpace ℝ (Fin n))
    (lamStar : EuclideanSpace ℝ (Fin m)) :
    P.IsStationaryPoint xStar lamStar ↔
      P.IsOpenLoopEquilibrium xStar lamStar ∧ P.h xStar = 0 := by
  rw [isStationaryPoint_def, isOpenLoopEquilibrium_def, openLoopPrimalRHS_apply]
  have hneg :
      -gradient P.f xStar - (jacobian P.h xStar)ᵀ.toEuclideanLin lamStar =
        -(gradient P.f xStar + (jacobian P.h xStar)ᵀ.toEuclideanLin lamStar) := by
    abel
  rw [hneg, neg_eq_zero]

end ProblemSetup

end EqConstrainedProblem

/-! ### PID Controller, PID-CMO, State-Dependent Metric, Augmented Lagrangian, and PID-SPF -/

section PIDFramework

variable {n m : ℕ}

/-- The proportional-integral-derivative (PID) multiplier feedback law
$\lambda(t) = k_i \int_0^t h(x(\tau))\,d\tau + k_p h(x(t)) + k_d J_h(x(t)) \dot{x}(t)$ associated
with constraint map `h`, gains `kp, ki, kd`, state trajectory `x`, and velocity signal `dx`. -/
def pidController (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (kp ki kd : ℝ) (x dx : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) : EuclideanSpace ℝ (Fin m) :=
  ki • (∫ τ in (0 : ℝ)..t, h (x τ)) + kp • h (x t) + kd • (jacobian h (x t)).toEuclideanLin (dx t)

/-- Definitional expansion of `Papers.arxiv_2604_09252.pidController`. -/
lemma pidController_def (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (kp ki kd : ℝ) (x dx : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    pidController h kp ki kd x dx t =
      ki • (∫ τ in (0 : ℝ)..t, h (x τ)) + kp • h (x t) +
        kd • (jacobian h (x t)).toEuclideanLin (dx t) := by rfl

@[simp, grind =]
lemma pidController_apply (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (kp ki kd : ℝ) (x dx : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    pidController h kp ki kd x dx t =
      ki • (∫ τ in (0 : ℝ)..t, h (x τ)) + kp • h (x t) +
        kd • (jacobian h (x t)).toEuclideanLin (dx t) := by rfl

/-- State-dependent primal Riemannian metric matrix
$M(x) = I_n + k_d J_h(x)^\top J_h(x) \in \mathbb{R}^{n \times n}$ induced by derivative gain `kd`
and constraint map `h`. -/
def pidMetric (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (kd : ℝ) (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  1 + kd • ((jacobian h x)ᵀ * jacobian h x)

/-- Definitional expansion of `Papers.arxiv_2604_09252.pidMetric`. -/
lemma pidMetric_def (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (kd : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    pidMetric h kd x = 1 + kd • ((jacobian h x)ᵀ * jacobian h x) := by rfl

@[simp, grind =]
lemma pidMetric_apply (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (kd : ℝ) (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    pidMetric h kd x i j =
      (1 : Matrix (Fin n) (Fin n) ℝ) i j +
        kd * ∑ k : Fin m, jacobian h x k i * jacobian h x k j := by
  simp [pidMetric_def, Matrix.mul_apply]

@[simp, grind =]
lemma pidMetric_zero_kd (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    pidMetric h 0 x = 1 := by
  simp [pidMetric_def]

/-- The state-dependent metric matrix `pidMetric h kd x` is symmetric for every `kd` and `x`. -/
theorem isSymm_pidMetric (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (kd : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (pidMetric h kd x).IsSymm := by
  rw [Matrix.IsSymm, pidMetric_def, Matrix.transpose_add, Matrix.transpose_one,
    Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- The Gram matrix `J_h(x)ᵀ J_h(x)` of the constraint Jacobian is positive semidefinite at every
point `x`. -/
theorem posSemidef_transpose_mul_self_jacobian
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    ((jacobian h x)ᵀ * jacobian h x).PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self (jacobian h x)

/-- For nonnegative derivative gain `0 ≤ kd`, the metric matrix `pidMetric h kd x` is symmetric
positive definite at every `x`. -/
theorem posDef_pidMetric (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) {kd : ℝ} (hkd : 0 ≤ kd) :
    (pidMetric h kd x).PosDef := by
  rw [pidMetric_def]
  exact Matrix.PosDef.one.add_posSemidef ((posSemidef_transpose_mul_self_jacobian h x).smul hkd)

/-- For nonnegative derivative gain `0 ≤ kd`, `pidMetric h kd x` dominates the identity matrix in
the Loewner order: `I_n ≤ M(x)`. -/
theorem one_le_pidMetric (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) {kd : ℝ} (hkd : 0 ≤ kd) :
    (1 : Matrix (Fin n) (Fin n) ℝ) ≤ pidMetric h kd x := by
  rw [Matrix.le_iff, pidMetric_def, add_sub_cancel_left]
  exact (posSemidef_transpose_mul_self_jacobian h x).smul hkd

/-- For nonnegative derivative gain `0 ≤ kd`, `pidMetric h kd x` is an invertible matrix unit. -/
theorem isUnit_pidMetric (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) {kd : ℝ} (hkd : 0 ≤ kd) :
    IsUnit (pidMetric h kd x) :=
  (posDef_pidMetric h x hkd).isUnit

/-- For nonnegative derivative gain `0 ≤ kd`, applying `(pidMetric h kd x)⁻¹.toEuclideanLin`
left-inverts `(pidMetric h kd x).toEuclideanLin`. -/
theorem toEuclideanLin_inv_pidMetric_apply
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x v : EuclideanSpace ℝ (Fin n)) {kd : ℝ} (hkd : 0 ≤ kd) :
    (pidMetric h kd x)⁻¹.toEuclideanLin ((pidMetric h kd x).toEuclideanLin v) = v := by
  have hdet : IsUnit (pidMetric h kd x).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_pidMetric h x hkd)
  ext i
  simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet]

/-- For nonnegative derivative gain `0 ≤ kd`, applying `(pidMetric h kd x).toEuclideanLin`
right-inverts `(pidMetric h kd x)⁻¹.toEuclideanLin`. -/
theorem toEuclideanLin_pidMetric_inv_apply
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x w : EuclideanSpace ℝ (Fin n)) {kd : ℝ} (hkd : 0 ≤ kd) :
    (pidMetric h kd x).toEuclideanLin ((pidMetric h kd x)⁻¹.toEuclideanLin w) = w := by
  have hdet : IsUnit (pidMetric h kd x).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_pidMetric h x hkd)
  ext i
  simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet]

/-- For nonnegative derivative gain `0 ≤ kd`, the linear operator
`(pidMetric h kd x).toEuclideanLin` on `EuclideanSpace ℝ (Fin n)` is bijective. -/
theorem bijective_toEuclideanLin_pidMetric
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) {kd : ℝ} (hkd : 0 ≤ kd) :
    Function.Bijective (pidMetric h kd x).toEuclideanLin := by
  refine ⟨fun u v huv ↦ ?_, fun w ↦ ⟨(pidMetric h kd x)⁻¹.toEuclideanLin w,
    toEuclideanLin_pidMetric_inv_apply h x w hkd⟩⟩
  rw [← toEuclideanLin_inv_pidMetric_apply h x u hkd, huv,
    toEuclideanLin_inv_pidMetric_apply h x v hkd]

/-- Solving the linear equation `M(x) v = w` for `0 ≤ kd`:
`(pidMetric h kd x).toEuclideanLin v = w ↔ v = (pidMetric h kd x)⁻¹.toEuclideanLin w`. -/
theorem toEuclideanLin_pidMetric_eq_iff
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x v w : EuclideanSpace ℝ (Fin n)) {kd : ℝ} (hkd : 0 ≤ kd) :
    (pidMetric h kd x).toEuclideanLin v = w ↔
      v = (pidMetric h kd x)⁻¹.toEuclideanLin w := by
  constructor
  · rintro rfl
    exact (toEuclideanLin_inv_pidMetric_apply h x v hkd).symm
  · rintro rfl
    exact toEuclideanLin_pidMetric_inv_apply h x w hkd

end PIDFramework

namespace EqConstrainedProblem

section ClosedLoop

variable {n m : ℕ} (P : EqConstrainedProblem n m)

/-- A primal-dual pair of curves `(x, lam)` is a trajectory of the PID-controlled multipliers
optimization (PID-CMO) system if
$\dot{x}(t) = -\nabla f(x(t)) - J_h(x(t))^\top \lambda(t)$ and
$\dot{\lambda}(t) = k_i h(x(t)) + k_p J_h(x(t)) \dot{x}(t) + k_d \frac{d}{dt}(J_h(x) \dot{x})(t)$
for all $t \in \mathbb{R}$. -/
def IsPIDCMOTrajectory (kp ki kd : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (lam : ℝ → EuclideanSpace ℝ (Fin m)) : Prop :=
  (∀ t, HasDerivAt x (P.openLoopPrimalRHS (x t) (lam t)) t) ∧
    (∀ t, HasDerivAt lam
      (ki • P.h (x t) + kp • (jacobian P.h (x t)).toEuclideanLin (deriv x t) +
        kd • deriv (fun s ↦ (jacobian P.h (x s)).toEuclideanLin (deriv x s)) t) t)

/-- Definitional expansion of `EqConstrainedProblem.IsPIDCMOTrajectory`. -/
lemma isPIDCMOTrajectory_def (kp ki kd : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (lam : ℝ → EuclideanSpace ℝ (Fin m)) :
    P.IsPIDCMOTrajectory kp ki kd x lam ↔
      (∀ t, HasDerivAt x (P.openLoopPrimalRHS (x t) (lam t)) t) ∧
        (∀ t, HasDerivAt lam
          (ki • P.h (x t) + kp • (jacobian P.h (x t)).toEuclideanLin (deriv x t) +
            kd • deriv (fun s ↦ (jacobian P.h (x s)).toEuclideanLin (deriv x s)) t) t) := by rfl

@[simp, grind =]
lemma isPIDCMOTrajectory_iff (kp ki kd : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (lam : ℝ → EuclideanSpace ℝ (Fin m)) :
    P.IsPIDCMOTrajectory kp ki kd x lam ↔
      (∀ t, HasDerivAt x (P.openLoopPrimalRHS (x t) (lam t)) t) ∧
        (∀ t, HasDerivAt lam
          (ki • P.h (x t) + kp • (jacobian P.h (x t)).toEuclideanLin (deriv x t) +
            kd • deriv (fun s ↦ (jacobian P.h (x s)).toEuclideanLin (deriv x s)) t) t) := by rfl

/-- A primal-dual point `(xStar, lamStar)` is an equilibrium of the PID-CMO system when the
constant curves `t ↦ xStar` and `t ↦ lamStar` form a PID-CMO trajectory. -/
def IsPIDCMOEquilibrium (kp ki kd : ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) (lamStar : EuclideanSpace ℝ (Fin m)) : Prop :=
  P.IsPIDCMOTrajectory kp ki kd (fun _ ↦ xStar) (fun _ ↦ lamStar)

/-- Definitional expansion of `EqConstrainedProblem.IsPIDCMOEquilibrium`. -/
lemma isPIDCMOEquilibrium_def (kp ki kd : ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) (lamStar : EuclideanSpace ℝ (Fin m)) :
    P.IsPIDCMOEquilibrium kp ki kd xStar lamStar ↔
      P.IsPIDCMOTrajectory kp ki kd (fun _ ↦ xStar) (fun _ ↦ lamStar) := by rfl

/-- Equilibrium characterization for PID-CMO: `(xStar, lamStar)` is an equilibrium of PID-CMO if
and only if `P.openLoopPrimalRHS xStar lamStar = 0` and `ki • P.h xStar = 0`. -/
@[simp, grind =]
theorem isPIDCMOEquilibrium_iff (kp ki kd : ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) (lamStar : EuclideanSpace ℝ (Fin m)) :
    P.IsPIDCMOEquilibrium kp ki kd xStar lamStar ↔
      P.openLoopPrimalRHS xStar lamStar = 0 ∧ ki • P.h xStar = 0 := by
  rw [isPIDCMOEquilibrium_def, isPIDCMOTrajectory_def]
  constructor
  · rintro ⟨hx, hlam⟩
    have hx0 := ((hasDerivAt_const (0 : ℝ) xStar).unique (hx 0)).symm
    have hlam0 := ((hasDerivAt_const (0 : ℝ) lamStar).unique (hlam 0)).symm
    simp only [deriv_const, map_zero, smul_zero, add_zero] at hlam0
    exact ⟨hx0, hlam0⟩
  · rintro ⟨hx0, hlam0⟩
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · rw [hx0]
      exact hasDerivAt_const t xStar
    · simp only [deriv_const, map_zero, smul_zero, add_zero, hlam0]
      exact hasDerivAt_const t lamStar

/-- Augmented Lagrangian
$L_{\mathrm{aug}}(x, \xi) = f(x) + \langle \xi, h(x) \rangle + \frac{k_p}{2} \|h(x)\|^2$ associated
with `P` and proportional penalty parameter `kp`. -/
def augLagrangian (kp : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (xi : EuclideanSpace ℝ (Fin m)) : ℝ :=
  P.f x + ⟪xi, P.h x⟫_ℝ + (kp / 2) * ‖P.h x‖ ^ 2

/-- Definitional expansion of `EqConstrainedProblem.augLagrangian`. -/
lemma augLagrangian_def (kp : ℝ) :
    P.augLagrangian kp = fun x xi ↦ P.f x + ⟪xi, P.h x⟫_ℝ + (kp / 2) * ‖P.h x‖ ^ 2 := by rfl

@[simp, grind =]
lemma augLagrangian_apply (kp : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (xi : EuclideanSpace ℝ (Fin m)) :
    P.augLagrangian kp x xi = P.f x + ⟪xi, P.h x⟫_ℝ + (kp / 2) * ‖P.h x‖ ^ 2 := by rfl

/-- At `kp = 0`, the augmented Lagrangian reduces to the classical Lagrangian `P.lagrangian`. -/
@[simp, grind =]
lemma augLagrangian_zero_kp : P.augLagrangian 0 = P.lagrangian := by
  ext x xi
  simp

/-- Primal partial gradient of the augmented Lagrangian: when `P.f` and `P.h` are differentiable at
`x`, $\nabla_x L_{\mathrm{aug}}(x, \xi) = \nabla f(x) + J_h(x)^\top \xi + k_p J_h(x)^\top h(x)$. -/
theorem gradient_augLagrangian_fst (kp : ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (xi : EuclideanSpace ℝ (Fin m))
    (hf : DifferentiableAt ℝ P.f x) (hh : DifferentiableAt ℝ P.h x) :
    gradient (fun y ↦ P.augLagrangian kp y xi) x =
      gradient P.f x + (jacobian P.h x)ᵀ.toEuclideanLin xi +
        kp • (jacobian P.h x)ᵀ.toEuclideanLin (P.h x) := by
  have hlag : DifferentiableAt ℝ (fun y ↦ P.lagrangian y xi) x :=
    hf.add (hasGradientAt_inner_const_comp xi hh).differentiableAt
  have hpen := hasGradientAt_half_norm_sq_comp kp hh
  change gradient ((fun y ↦ P.lagrangian y xi) + fun y ↦ (kp / 2) * ‖P.h y‖ ^ 2) x = _
  rw [TauCeti.gradient_add hlag hpen.differentiableAt, P.gradient_lagrangian_fst xi hf hh,
    hpen.gradient]

/-- Primal partial gradient of the augmented Lagrangian: when `P.f` and `P.h` are differentiable at
`x`, `y ↦ P.augLagrangian kp y xi` has gradient
`gradient P.f x + (jacobian P.h x)ᵀ.toEuclideanLin xi +
  kp • (jacobian P.h x)ᵀ.toEuclideanLin (P.h x)` at `x`. -/
theorem hasGradientAt_augLagrangian_fst (kp : ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (xi : EuclideanSpace ℝ (Fin m))
    (hf : DifferentiableAt ℝ P.f x) (hh : DifferentiableAt ℝ P.h x) :
    HasGradientAt (fun y ↦ P.augLagrangian kp y xi)
      (gradient P.f x + (jacobian P.h x)ᵀ.toEuclideanLin xi +
        kp • (jacobian P.h x)ᵀ.toEuclideanLin (P.h x)) x := by
  have hlag : DifferentiableAt ℝ (fun y ↦ P.lagrangian y xi) x :=
    hf.add (hasGradientAt_inner_const_comp xi hh).differentiableAt
  have hdiff : DifferentiableAt ℝ (fun y ↦ P.augLagrangian kp y xi) x :=
    hlag.add (hasGradientAt_half_norm_sq_comp kp hh).differentiableAt
  exact P.gradient_augLagrangian_fst kp xi hf hh ▸ hdiff.hasGradientAt

/-- Dual partial gradient of the augmented Lagrangian: for fixed `x`, `μ ↦ P.augLagrangian kp x μ`
has gradient `P.h x` at every `xi`. -/
theorem hasGradientAt_augLagrangian_snd (kp : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (xi : EuclideanSpace ℝ (Fin m)) :
    HasGradientAt (fun μ ↦ P.augLagrangian kp x μ) (P.h x) xi := by
  rw [hasGradientAt_iff_hasFDerivAt]
  simpa only [augLagrangian_apply, lagrangian_apply] using
    ((P.hasGradientAt_lagrangian_snd x xi).hasFDerivAt).add_const ((kp / 2) * ‖P.h x‖ ^ 2)

/-- Dual partial gradient of the augmented Lagrangian: $\nabla_\xi L_{\mathrm{aug}}(x, \xi) = h(x)$.
-/
@[grind =]
theorem gradient_augLagrangian_snd (kp : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (xi : EuclideanSpace ℝ (Fin m)) :
    gradient (fun μ ↦ P.augLagrangian kp x μ) xi = P.h x :=
  (P.hasGradientAt_augLagrangian_snd kp x xi).gradient

/-- Primal forcing vector $-\nabla f(x) - J_h(x)^\top \xi - k_p J_h(x)^\top h(x)$ on the right-hand
side of the closed-loop PID saddle-point flow. -/
def pidSPFPrimalForce (kp : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (xi : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n) :=
  -gradient P.f x - (jacobian P.h x)ᵀ.toEuclideanLin xi -
    kp • (jacobian P.h x)ᵀ.toEuclideanLin (P.h x)

/-- Definitional expansion of `EqConstrainedProblem.pidSPFPrimalForce`. -/
lemma pidSPFPrimalForce_def (kp : ℝ) :
    P.pidSPFPrimalForce kp = fun x xi ↦
      -gradient P.f x - (jacobian P.h x)ᵀ.toEuclideanLin xi -
        kp • (jacobian P.h x)ᵀ.toEuclideanLin (P.h x) := by rfl

@[simp, grind =]
lemma pidSPFPrimalForce_apply (kp : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (xi : EuclideanSpace ℝ (Fin m)) :
    P.pidSPFPrimalForce kp x xi =
      -gradient P.f x - (jacobian P.h x)ᵀ.toEuclideanLin xi -
        kp • (jacobian P.h x)ᵀ.toEuclideanLin (P.h x) := by rfl

/-- When `P.f` and `P.h` are differentiable at `x`, `pidSPFPrimalForce` equals the negative primal
gradient $-\nabla_x L_{\mathrm{aug}}(x, \xi)$ of the augmented Lagrangian. -/
theorem pidSPFPrimalForce_eq_neg_gradient_augLagrangian (kp : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (xi : EuclideanSpace ℝ (Fin m))
    (hf : DifferentiableAt ℝ P.f x) (hh : DifferentiableAt ℝ P.h x) :
    P.pidSPFPrimalForce kp x xi = -gradient (fun y ↦ P.augLagrangian kp y xi) x := by
  rw [pidSPFPrimalForce_apply, P.gradient_augLagrangian_fst kp xi hf hh]
  abel

/-- A triple `(x, xi, y)` is a trajectory of the closed-loop PID saddle-point flow (PID-SPF) if
$M(x(t)) \dot{x}(t) = -\nabla f(x(t)) - J_h(x(t))^\top \xi(t) - k_p J_h(x(t))^\top h(x(t))$,
$\dot{\xi}(t) = k_i h(x(t))$, and $y(t) = h(x(t))$ for all $t \in \mathbb{R}$. -/
def IsPIDSPFTrajectory (kp ki kd : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (xi y : ℝ → EuclideanSpace ℝ (Fin m)) : Prop :=
  (∀ t, ∃ v, HasDerivAt x v t ∧
      (pidMetric P.h kd (x t)).toEuclideanLin v = P.pidSPFPrimalForce kp (x t) (xi t)) ∧
    (∀ t, HasDerivAt xi (ki • P.h (x t)) t) ∧
    (∀ t, y t = P.h (x t))

/-- Definitional expansion of `EqConstrainedProblem.IsPIDSPFTrajectory`. -/
lemma isPIDSPFTrajectory_def (kp ki kd : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (xi y : ℝ → EuclideanSpace ℝ (Fin m)) :
    P.IsPIDSPFTrajectory kp ki kd x xi y ↔
      (∀ t, ∃ v, HasDerivAt x v t ∧
          (pidMetric P.h kd (x t)).toEuclideanLin v = P.pidSPFPrimalForce kp (x t) (xi t)) ∧
        (∀ t, HasDerivAt xi (ki • P.h (x t)) t) ∧ (∀ t, y t = P.h (x t)) := by rfl

@[simp, grind =]
lemma isPIDSPFTrajectory_iff (kp ki kd : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (xi y : ℝ → EuclideanSpace ℝ (Fin m)) :
    P.IsPIDSPFTrajectory kp ki kd x xi y ↔
      (∀ t, ∃ v, HasDerivAt x v t ∧
          (pidMetric P.h kd (x t)).toEuclideanLin v = P.pidSPFPrimalForce kp (x t) (xi t)) ∧
        (∀ t, HasDerivAt xi (ki • P.h (x t)) t) ∧ (∀ t, y t = P.h (x t)) := by rfl

/-- A primal-dual pair `(xStar, xiStar)` is an equilibrium of the closed-loop PID-SPF when the
constant curves `t ↦ xStar`, `t ↦ xiStar`, and `t ↦ P.h xStar` form a PID-SPF trajectory. -/
def IsPIDSPFEquilibrium (kp ki kd : ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) (xiStar : EuclideanSpace ℝ (Fin m)) : Prop :=
  P.IsPIDSPFTrajectory kp ki kd (fun _ ↦ xStar) (fun _ ↦ xiStar) (fun _ ↦ P.h xStar)

/-- Definitional expansion of `EqConstrainedProblem.IsPIDSPFEquilibrium`. -/
lemma isPIDSPFEquilibrium_def (kp ki kd : ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) (xiStar : EuclideanSpace ℝ (Fin m)) :
    P.IsPIDSPFEquilibrium kp ki kd xStar xiStar ↔
      P.IsPIDSPFTrajectory kp ki kd (fun _ ↦ xStar) (fun _ ↦ xiStar) (fun _ ↦ P.h xStar) := by rfl

/-- Equilibrium characterization for PID-SPF: `(xStar, xiStar)` is an equilibrium of PID-SPF if and
only if `P.pidSPFPrimalForce kp xStar xiStar = 0` and `ki • P.h xStar = 0`. -/
@[simp, grind =]
theorem isPIDSPFEquilibrium_iff (kp ki kd : ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) (xiStar : EuclideanSpace ℝ (Fin m)) :
    P.IsPIDSPFEquilibrium kp ki kd xStar xiStar ↔
      P.pidSPFPrimalForce kp xStar xiStar = 0 ∧ ki • P.h xStar = 0 := by
  rw [isPIDSPFEquilibrium_def, isPIDSPFTrajectory_def]
  constructor
  · rintro ⟨hx, hxi, -⟩
    obtain ⟨v, hv, hMv⟩ := hx 0
    obtain rfl : v = 0 := ((hasDerivAt_const (0 : ℝ) xStar).unique hv).symm
    rw [map_zero] at hMv
    exact ⟨hMv.symm, ((hasDerivAt_const (0 : ℝ) xiStar).unique (hxi 0)).symm⟩
  · rintro ⟨hx0, hxi0⟩
    refine ⟨fun t ↦ ⟨0, hasDerivAt_const t xStar, ?_⟩, fun t ↦ ?_, fun _ ↦ rfl⟩
    · rw [map_zero, hx0]
    · rw [hxi0]
      exact hasDerivAt_const t xiStar

/-- Explicit Riemannian saddle-point vector field
$(x, \xi) \mapsto (-M(x)^{-1} \nabla_x L_{\mathrm{aug}}(x, \xi),\,
k_i \nabla_\xi L_{\mathrm{aug}}(x, \xi))$ on the primal-dual product space. -/
def riemannianSaddleVectorField (kp ki kd : ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) :=
  (-(pidMetric P.h kd z.1)⁻¹.toEuclideanLin (gradient (fun x ↦ P.augLagrangian kp x z.2) z.1),
    ki • gradient (fun xi ↦ P.augLagrangian kp z.1 xi) z.2)

/-- Definitional expansion of `EqConstrainedProblem.riemannianSaddleVectorField`. -/
lemma riemannianSaddleVectorField_def (kp ki kd : ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    P.riemannianSaddleVectorField kp ki kd z =
      (-(pidMetric P.h kd z.1)⁻¹.toEuclideanLin (gradient (fun x ↦ P.augLagrangian kp x z.2) z.1),
        ki • gradient (fun xi ↦ P.augLagrangian kp z.1 xi) z.2) := by rfl

@[simp, grind =]
lemma riemannianSaddleVectorField_fst (kp ki kd : ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    (P.riemannianSaddleVectorField kp ki kd z).1 =
      -(pidMetric P.h kd z.1)⁻¹.toEuclideanLin
        (gradient (fun x ↦ P.augLagrangian kp x z.2) z.1) := by rfl

@[simp, grind =]
lemma riemannianSaddleVectorField_snd (kp ki kd : ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    (P.riemannianSaddleVectorField kp ki kd z).2 =
      ki • P.h z.1 := by
  rw [riemannianSaddleVectorField_def, P.gradient_augLagrangian_snd]

end ClosedLoop

end EqConstrainedProblem

/-! ### Non-Degenerate Two-Variable Quadratic Equality-Constrained Benchmark -/

section QuadraticBenchmark

/-- The $1 \times 2$ all-ones constraint matrix $[1\; 1]$ for $x_0 + x_1 - 1 = 0$. -/
def quadraticBenchmarkMatrix : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1

/-- Right-hand side vector $b = (1) \in \mathbb{R}^1$ for $x_0 + x_1 - 1 = 0$. -/
def quadraticBenchmarkRHS : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1

/-- Concrete two-variable equality-constrained quadratic benchmark
$\min_{x \in \mathbb{R}^2} \frac{1}{2}(x_0^2 + x_1^2)$ subject to $x_0 + x_1 - 1 = 0$. -/
def quadraticBenchmark : EqConstrainedProblem 2 1 where
  f x := (1 / 2 : ℝ) * (x 0 ^ 2 + x 1 ^ 2)
  h x := quadraticBenchmarkMatrix.toEuclideanLin x - quadraticBenchmarkRHS

/-- Unique primal minimizer $x^\star = (1/2, 1/2) \in \mathbb{R}^2$ of `quadraticBenchmark`. -/
def quadraticBenchmarkPrimalOpt : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ)

/-- Unique Lagrange multiplier $\lambda^\star = (-1/2) \in \mathbb{R}^1$ of `quadraticBenchmark`. -/
def quadraticBenchmarkDualOpt : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (-1 / 2 : ℝ)

@[simp, grind =]
lemma quadraticBenchmark_f_apply (x : EuclideanSpace ℝ (Fin 2)) :
    quadraticBenchmark.f x = (1 / 2 : ℝ) * (x 0 ^ 2 + x 1 ^ 2) := by rfl

/-- The objective of `quadraticBenchmark` coincides with $\frac{1}{2} \|x\|_2^2$. -/
lemma quadraticBenchmark_f_eq_half_norm_sq :
    quadraticBenchmark.f = fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 := by
  ext x
  rw [quadraticBenchmark_f_apply, EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

@[simp, grind =]
lemma quadraticBenchmark_h_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    (quadraticBenchmark.h x) 0 = x 0 + x 1 - 1 := by
  simp [quadraticBenchmark, quadraticBenchmarkMatrix, quadraticBenchmarkRHS,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

@[simp, grind =]
lemma gradient_quadraticBenchmark_f (x : EuclideanSpace ℝ (Fin 2)) :
    gradient quadraticBenchmark.f x = x := by
  rw [quadraticBenchmark_f_eq_half_norm_sq]
  simpa only [add_zero, one_smul] using TauCeti.gradient_mul_norm_sq_add (1 : ℝ) 0 x

@[simp, grind =]
lemma jacobian_quadraticBenchmark_h (x : EuclideanSpace ℝ (Fin 2)) :
    jacobian quadraticBenchmark.h x = quadraticBenchmarkMatrix :=
  jacobian_affine quadraticBenchmarkMatrix quadraticBenchmarkRHS x

@[simp, grind =]
lemma quadraticBenchmark_h_primalOpt :
    quadraticBenchmark.h quadraticBenchmarkPrimalOpt = 0 := by
  ext i; fin_cases i
  simp only [Fin.zero_eta, quadraticBenchmark_h_apply_zero, quadraticBenchmarkPrimalOpt,
    PiLp.zero_apply]
  norm_num

/-- The benchmark problem `quadraticBenchmark` admits a feasible point. -/
theorem hasFeasiblePoint_quadraticBenchmark : quadraticBenchmark.HasFeasiblePoint :=
  ⟨quadraticBenchmarkPrimalOpt, quadraticBenchmark_h_primalOpt⟩

/-- Complete characterization of stationary points of `quadraticBenchmark`: `(x, lam)` is a
stationary point if and only if `x = (1/2, 1/2)` and `lam = (-1/2)`. -/
theorem isStationaryPoint_quadraticBenchmark_iff
    (x : EuclideanSpace ℝ (Fin 2)) (lam : EuclideanSpace ℝ (Fin 1)) :
    quadraticBenchmark.IsStationaryPoint x lam ↔
      x = quadraticBenchmarkPrimalOpt ∧ lam = quadraticBenchmarkDualOpt := by
  rw [EqConstrainedProblem.isStationaryPoint_iff, gradient_quadraticBenchmark_f,
    jacobian_quadraticBenchmark_h]
  constructor
  · rintro ⟨hgrad, hfeas⟩
    have h0 : x 0 + lam 0 = 0 := by
      have := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hgrad
      simpa [quadraticBenchmarkMatrix, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] using this
    have h1 : x 1 + lam 0 = 0 := by
      have := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hgrad
      simpa [quadraticBenchmarkMatrix, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] using this
    have hf0 : x 0 + x 1 - 1 = 0 := by
      have := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hfeas
      simpa using this
    refine ⟨?_, ?_⟩
    · ext i; fin_cases i
      · simp only [Fin.zero_eta, quadraticBenchmarkPrimalOpt, WithLp.ofLp_toLp]; linarith
      · simp only [Fin.mk_one, quadraticBenchmarkPrimalOpt, WithLp.ofLp_toLp]; linarith
    · ext i; fin_cases i
      simp only [Fin.zero_eta, quadraticBenchmarkDualOpt, PiLp.ofLp_single, Pi.single_eq_same]
      linarith
  · rintro ⟨rfl, rfl⟩
    refine ⟨?_, quadraticBenchmark_h_primalOpt⟩
    ext i; fin_cases i <;>
      simp [quadraticBenchmarkPrimalOpt, quadraticBenchmarkDualOpt, quadraticBenchmarkMatrix,
        Matrix.toLpLin_apply]

/-- The point `((1/2, 1/2), -1/2)` is a stationary point of `quadraticBenchmark`. -/
theorem isStationaryPoint_quadraticBenchmark :
    quadraticBenchmark.IsStationaryPoint
      quadraticBenchmarkPrimalOpt quadraticBenchmarkDualOpt :=
  (isStationaryPoint_quadraticBenchmark_iff _ _).mpr ⟨rfl, rfl⟩

/-- The point `((1/2, 1/2), -1/2)` is an equilibrium of the open-loop system for
`quadraticBenchmark`. -/
theorem isOpenLoopEquilibrium_quadraticBenchmark :
    quadraticBenchmark.IsOpenLoopEquilibrium
      quadraticBenchmarkPrimalOpt quadraticBenchmarkDualOpt :=
  ((quadraticBenchmark.isStationaryPoint_iff_isOpenLoopEquilibrium _ _).mp
    isStationaryPoint_quadraticBenchmark).1

/-- For any gains `kp, ki, kd`, `((1/2, 1/2), -1/2)` is an equilibrium of the PID-CMO dynamics for
`quadraticBenchmark`. -/
theorem isPIDCMOEquilibrium_quadraticBenchmark (kp ki kd : ℝ) :
    quadraticBenchmark.IsPIDCMOEquilibrium kp ki kd
      quadraticBenchmarkPrimalOpt quadraticBenchmarkDualOpt := by
  obtain ⟨heq, hfeas⟩ := (quadraticBenchmark.isStationaryPoint_iff_isOpenLoopEquilibrium _ _).mp
    isStationaryPoint_quadraticBenchmark
  rw [quadraticBenchmark.isPIDCMOEquilibrium_iff]
  exact ⟨heq, by rw [hfeas, smul_zero]⟩

/-- For any gains `kp, ki, kd`, `((1/2, 1/2), -1/2)` is an equilibrium of the closed-loop PID-SPF
dynamics for `quadraticBenchmark`. -/
theorem isPIDSPFEquilibrium_quadraticBenchmark (kp ki kd : ℝ) :
    quadraticBenchmark.IsPIDSPFEquilibrium kp ki kd
      quadraticBenchmarkPrimalOpt quadraticBenchmarkDualOpt := by
  obtain ⟨heq, hfeas⟩ := (quadraticBenchmark.isStationaryPoint_iff_isOpenLoopEquilibrium _ _).mp
    isStationaryPoint_quadraticBenchmark
  rw [quadraticBenchmark.isPIDSPFEquilibrium_iff, EqConstrainedProblem.pidSPFPrimalForce_apply,
    hfeas, map_zero, smul_zero, sub_zero, ← EqConstrainedProblem.openLoopPrimalRHS_apply]
  exact ⟨heq, smul_zero ki⟩

end QuadraticBenchmark

end Papers.arxiv_2604_09252
