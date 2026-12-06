module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziqian Li, Enrique Zuazua, "Hamiltonian
   Interface Dynamics for Reduced-Order Optimization of Incompressible Mixing",
   arXiv:2605.04688, https://arxiv.org/abs/2605.04688. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.AlgebraicStability
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Determinant
public import Papers.arxiv_2605_04688.Defs

import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Implicit Midpoint Solver, Symplecticity, and Exact Discrete Adjoint

Discrete Hamiltonian velocity fields, contraction well-posedness and exact symplecticity of the
implicit midpoint time integrator, regularized polyline length and terminal adjoint sensitivity,
backward midpoint adjoint recursion, and exact Fréchet differentiability of the discrete objective.

## Main declarations

* `Papers.arxiv_2605_04688.discreteVelocity`, `Papers.arxiv_2605_04688.discreteVelJacobian`,
  `Papers.arxiv_2605_04688.hasFDerivAt_discreteVelocity`,
  `Papers.arxiv_2605_04688.discreteVelJacobian_eq_symplecticJ_comp_selfAdjoint`: discrete
  Hamiltonian velocity field, spatial Jacobian (`eq:Gmid_impl`), and Hamiltonian factorization.
* `Papers.arxiv_2605_04688.IsMidpointStep`, `Papers.arxiv_2605_04688.midpointStep`,
  `Papers.arxiv_2605_04688.existsUnique_isMidpointStep`,
  `Papers.arxiv_2605_04688.tendsto_iterate_midpointFixedPointMap`,
  `Papers.arxiv_2605_04688.isMidpointStep_iff_implicitMidpointTableau`: implicit midpoint one-step
  update (`eq:midpoint_def`, `eq:midpoint_marker`), contraction well-posedness, and RK equivalence.
* `Papers.arxiv_2605_04688.midpointStep_isSymplectic_algebraic`,
  `Papers.arxiv_2605_04688.det_eq_one_of_symplectic`,
  `Papers.arxiv_2605_04688.midpointStep_discreteVelocity_symplectic`: exact algebraic and
  nonlinear symplecticity ($\Phi^\top J \Phi = J$, $\det \Phi = 1$) of the midpoint Jacobian.
* `Papers.arxiv_2605_04688.polylineLength`, `Papers.arxiv_2605_04688.regUnitTangent`,
  `Papers.arxiv_2605_04688.terminalAdjoint`,
  `Papers.arxiv_2605_04688.hasFDerivAt_neg_polylineLength`: polyline length (`eq:polyline_length`)
  and exact terminal adjoint sensitivity.
* `Papers.arxiv_2605_04688.discreteCost`, `Papers.arxiv_2605_04688.IsDiscreteAdjoint`,
  `Papers.arxiv_2605_04688.discreteAdjoint`, `Papers.arxiv_2605_04688.discreteGrad`,
  `Papers.arxiv_2605_04688.adjoint_eq_iff_midpoint_adjoint`,
  `Papers.arxiv_2605_04688.hasFDerivAt_discreteCost`,
  `Papers.arxiv_2605_04688.hasFDerivAt_discreteCost_midpointTrajectory`: discrete objective
  (`eq:Jh_impl`), backward adjoint (`eq:adjoint_midpoint_impl`), discrete gradient (`eq:grad_impl`),
  and algebraic/analytic exactness (Remark `rem:discrete_exact`).

## Source correspondence

* `arXiv:2605.04688`, `main.tex`, Sections 4.1–4.3 (lines 634–764).

## Formalization Notes

See `Papers/arxiv_2605_04688/DiscreteOptimization.lean` for the Section 4.2 unscaled polyline
quadrature discrepancy and repair.
-/

public section

open Filter Set
open scoped ContDiff Matrix NNReal InnerProductSpace Topology

namespace Papers.arxiv_2605_04688

local notation "R2" => EuclideanSpace ℝ (Fin 2)

/-! ### Discrete Hamiltonian velocity field and spatial Jacobian -/

section DiscreteVelocity

/-- Discrete velocity field $\mathbf{v}_n(x) = \sum_{k=1}^N u_{k,n} J \nabla h_k(x)$. -/
@[nolint defsWithUnderscore]
noncomputable def discreteVelocity {N : ℕ} (h : Fin N → R2 → ℝ) (u : Fin N → ℝ) (x : R2) : R2 :=
  ∑ k : Fin N, u k • streamVelocity (h k) x

/-- Definitional unfolding of `discreteVelocity`. -/
lemma discreteVelocity_def {N : ℕ} (h : Fin N → R2 → ℝ) (u : Fin N → ℝ) (x : R2) :
    discreteVelocity h u x = ∑ k : Fin N, u k • streamVelocity (h k) x := by
  rw [discreteVelocity]

/-- Continuous linear map $u \mapsto \sum_{k=1}^N u_k \mathbf{v}_k(x)$ at fixed $x$. -/
@[nolint defsWithUnderscore]
noncomputable def discreteVelocityCLM {N : ℕ} (h : Fin N → R2 → ℝ) (x : R2) :
    (Fin N → ℝ) →L[ℝ] R2 :=
  ∑ k : Fin N, (ContinuousLinearMap.proj (R := ℝ) k).smulRight (streamVelocity (h k) x)

/-- Definitional unfolding of `discreteVelocityCLM`. -/
lemma discreteVelocityCLM_def {N : ℕ} (h : Fin N → R2 → ℝ) (x : R2) :
    discreteVelocityCLM h x =
      ∑ k : Fin N, (ContinuousLinearMap.proj (R := ℝ) k).smulRight (streamVelocity (h k) x) := by
  rw [discreteVelocityCLM]

/-- Evaluation of `discreteVelocityCLM` recovers `discreteVelocity`. -/
@[simp]
lemma discreteVelocityCLM_apply {N : ℕ} (h : Fin N → R2 → ℝ) (x : R2) (u : Fin N → ℝ) :
    discreteVelocityCLM h x u = discreteVelocity h u x := by
  rw [discreteVelocityCLM_def, discreteVelocity_def]; simp

/-- Spatial Jacobian $G_n(x) = \sum_{k=1}^N u_{k,n} J \nabla^2 h_k(x)$ (`eq:Gmid_impl`). -/
@[nolint defsWithUnderscore]
noncomputable def discreteVelJacobian {N : ℕ} (h : Fin N → R2 → ℝ) (u : Fin N → ℝ) (x : R2) :
    R2 →L[ℝ] R2 :=
  ∑ k : Fin N, u k • (symplecticJ.comp (fderiv ℝ (gradient (h k)) x))

/-- Definitional unfolding of `discreteVelJacobian`. -/
lemma discreteVelJacobian_def {N : ℕ} (h : Fin N → R2 → ℝ) (u : Fin N → ℝ) (x : R2) :
    discreteVelJacobian h u x =
      ∑ k : Fin N, u k • (symplecticJ.comp (fderiv ℝ (gradient (h k)) x)) := by
  rw [discreteVelJacobian]

private lemma differentiableAt_gradient_of_contDiffAt {ψ : R2 → ℝ} {x : R2}
    (hψ : ContDiffAt ℝ 2 ψ x) :
    DifferentiableAt ℝ (gradient ψ) x ∧
      ∀ u v : R2, ⟪fderiv ℝ (gradient ψ) x u, v⟫_ℝ = fderiv ℝ (fderiv ℝ ψ) x u v := by
  have hfd_c1 : ContDiffAt ℝ 1 (fderiv ℝ ψ) x := hψ.fderiv_right (by norm_num)
  have hgrad : HasFDerivAt (gradient ψ)
      (((InnerProductSpace.toDual ℝ R2).symm.toContinuousLinearMap).comp
        (fderiv ℝ (fderiv ℝ ψ) x)) x :=
    (InnerProductSpace.toDual ℝ _).symm.toContinuousLinearMap.hasFDerivAt.comp x
      (hfd_c1.differentiableAt (by norm_num)).hasFDerivAt
  refine ⟨hgrad.differentiableAt, fun u v ↦ ?_⟩
  rw [hgrad.fderiv]; simp [ContinuousLinearMap.comp_apply]

/-- For a $C^2$ stream function $\psi$, the Hessian operator $D(\nabla \psi)(x)$ is self-adjoint. -/
theorem adjoint_fderiv_gradient_eq_self {ψ : R2 → ℝ} {x : R2} (hψ : ContDiffAt ℝ 2 ψ x) :
    (fderiv ℝ (gradient ψ) x).adjoint = fderiv ℝ (gradient ψ) x := by
  have hfg := (differentiableAt_gradient_of_contDiffAt hψ).2
  apply ContinuousLinearMap.ext; intro u; refine ext_inner_right ℝ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, hfg u v,
    hψ.isSymmSndFDerivAt (by simp) u v, ← hfg v u, real_inner_comm]

/-- Spatial Fréchet derivative of `discreteVelocity`. -/
theorem hasFDerivAt_discreteVelocity {N : ℕ} {h : Fin N → R2 → ℝ} (u : Fin N → ℝ) {x : R2}
    (hh : ∀ k : Fin N, ContDiffAt ℝ 2 (h k) x) :
    HasFDerivAt (discreteVelocity h u) (discreteVelJacobian h u x) x := by
  have hterm : ∀ k : Fin N, HasFDerivAt (fun y ↦ u k • streamVelocity (h k) y)
      (u k • (symplecticJ.comp (fderiv ℝ (gradient (h k)) x))) x := fun k ↦ by
    have hg := (differentiableAt_gradient_of_contDiffAt (hh k)).1.hasFDerivAt
    exact ((symplecticJ.hasFDerivAt.comp x hg).const_smul (u k)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by simp)
  rw [show discreteVelocity h u = fun y ↦ ∑ k : Fin N, u k • streamVelocity (h k) y from
    funext (discreteVelocity_def h u), discreteVelJacobian_def]
  exact HasFDerivAt.fun_sum fun k _ ↦ hterm k

/-- Joint Fréchet derivative of $(x, u) \mapsto \text{discreteVelocity}\; h\; u\; x$. -/
theorem hasFDerivAt_discreteVelocity_prod {N : ℕ} {h : Fin N → R2 → ℝ} {x : R2} (u : Fin N → ℝ)
    (hh : ∀ k : Fin N, ContDiffAt ℝ 2 (h k) x) :
    HasFDerivAt (fun p : R2 × (Fin N → ℝ) ↦ discreteVelocity h p.2 p.1)
      ((discreteVelJacobian h u x).comp (ContinuousLinearMap.fst ℝ R2 (Fin N → ℝ)) +
        (discreteVelocityCLM h x).comp (ContinuousLinearMap.snd ℝ R2 (Fin N → ℝ))) (x, u) := by
  have hterm : ∀ k : Fin N,
      HasFDerivAt (fun p : R2 × (Fin N → ℝ) ↦ p.2 k • streamVelocity (h k) p.1)
      (u k • ((symplecticJ.comp (fderiv ℝ (gradient (h k)) x)).comp
          (ContinuousLinearMap.fst ℝ R2 (Fin N → ℝ))) +
        ((ContinuousLinearMap.proj (R := ℝ) k).comp
          (ContinuousLinearMap.snd ℝ R2 (Fin N → ℝ))).smulRight (streamVelocity (h k) x))
      (x, u) := fun k ↦ by
    have hc : HasFDerivAt (fun p : R2 × (Fin N → ℝ) ↦ p.2 k)
        ((ContinuousLinearMap.proj (R := ℝ) k).comp
          (ContinuousLinearMap.snd ℝ R2 (Fin N → ℝ))) (x, u) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) k).hasFDerivAt.comp (x, u)
        (ContinuousLinearMap.snd ℝ R2 (Fin N → ℝ)).hasFDerivAt
    have hv : HasFDerivAt (fun p : R2 × (Fin N → ℝ) ↦ streamVelocity (h k) p.1)
        ((symplecticJ.comp (fderiv ℝ (gradient (h k)) x)).comp
          (ContinuousLinearMap.fst ℝ R2 (Fin N → ℝ))) (x, u) := by
      have hg := (differentiableAt_gradient_of_contDiffAt (hh k)).1.hasFDerivAt
      exact ((symplecticJ.hasFDerivAt.comp x hg).comp (x, u)
        (ContinuousLinearMap.fst ℝ R2 (Fin N → ℝ)).hasFDerivAt).congr_of_eventuallyEq
        (Eventually.of_forall fun p ↦ by simp)
    exact hc.smul hv
  rw [show (fun p : R2 × (Fin N → ℝ) ↦ discreteVelocity h p.2 p.1) =
      fun p ↦ ∑ k : Fin N, p.2 k • streamVelocity (h k) p.1 from
    funext fun p ↦ discreteVelocity_def h p.2 p.1]
  refine (HasFDerivAt.fun_sum fun k _ ↦ hterm k).congr_fderiv ?_
  apply ContinuousLinearMap.ext; rintro ⟨δx, δu⟩
  simp [discreteVelJacobian_def, discreteVelocityCLM_def, Finset.sum_add_distrib]

/-- Hamiltonian factorization $G_n(x) = J H_n(x)$ with $H_n(x)$ self-adjoint. -/
theorem discreteVelJacobian_eq_symplecticJ_comp_selfAdjoint {N : ℕ} {h : Fin N → R2 → ℝ}
    (u : Fin N → ℝ) {x : R2} (hh : ∀ k : Fin N, ContDiffAt ℝ 2 (h k) x) :
    ∃ H : R2 →L[ℝ] R2, H.adjoint = H ∧ discreteVelJacobian h u x = symplecticJ.comp H := by
  refine ⟨∑ k : Fin N, u k • fderiv ℝ (gradient (h k)) x, ?_, ?_⟩
  · simp [map_sum, map_smul, adjoint_fderiv_gradient_eq_self (hh _)]
  · ext v; simp [discreteVelJacobian_def, map_sum, map_smul]

/-- Global Lipschitz bound for `discreteVelocity h u` from per-mode Lipschitz constants. -/
theorem lipschitz_discreteVelocity {N : ℕ} {h : Fin N → R2 → ℝ} {L : Fin N → ℝ}
    (hL : ∀ k : Fin N, ∀ x y : R2,
      ‖streamVelocity (h k) x - streamVelocity (h k) y‖ ≤ L k * ‖x - y‖)
    (u : Fin N → ℝ) (x y : R2) :
    ‖discreteVelocity h u x - discreteVelocity h u y‖ ≤ (∑ k : Fin N, |u k| * L k) * ‖x - y‖ := by
  rw [discreteVelocity_def, discreteVelocity_def, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hL k x y) (abs_nonneg _)

end DiscreteVelocity

/-! ### Implicit midpoint one-step map, contraction, and exact symplecticity -/

section ImplicitMidpoint

/-- Fixed-point operator $T_{f,\Delta t,x}(y) = x + \Delta t\, f(\frac{x+y}{2})$
(`eq:midpoint_def`). -/
@[nolint defsWithUnderscore]
noncomputable def midpointFixedPointMap {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → E) (Δt : ℝ) (x y : E) : E :=
  x + Δt • f ((1 / 2 : ℝ) • (x + y))

/-- Definitional unfolding of `midpointFixedPointMap`. -/
lemma midpointFixedPointMap_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → E) (Δt : ℝ) (x y : E) :
    midpointFixedPointMap f Δt x y = x + Δt • f ((1 / 2 : ℝ) • (x + y)) := by
  rw [midpointFixedPointMap]

/-- Implicit midpoint one-step relation $y = x + \Delta t\, f(\frac{x+y}{2})$
(`eq:midpoint_def`, `eq:midpoint_marker`). -/
@[nolint defsWithUnderscore]
def IsMidpointStep {E : Type*} [AddCommGroup E] [Module ℝ E] (f : E → E) (Δt : ℝ) (x y : E) :
    Prop :=
  y = x + Δt • f ((1 / 2 : ℝ) • (x + y))

/-- Definitional unfolding of `IsMidpointStep`. -/
lemma isMidpointStep_def {E : Type*} [AddCommGroup E] [Module ℝ E] (f : E → E) (Δt : ℝ) (x y : E) :
    IsMidpointStep f Δt x y = (y = x + Δt • f ((1 / 2 : ℝ) • (x + y))) := by
  rw [IsMidpointStep]

/-- Time-symmetry (self-adjointness) of the implicit midpoint rule. -/
theorem isMidpointStep_symm {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : E → E} {Δt : ℝ} {x y : E} :
    IsMidpointStep f Δt x y ↔ IsMidpointStep f (-Δt) y x := by
  simp only [isMidpointStep_def, add_comm y x, neg_smul]
  constructor <;> intro h
  · nth_rw 1 [h]; abel
  · nth_rw 1 [h]; abel

/-- Equivalence between `IsMidpointStep` and `implicitMidpointTableau` (order-2, $A$-stable,
and symplectic via `implicitMidpointTableau_isOrderTwo`, `implicitMidpointTableau_isAStable`, and
`implicitMidpointTableau_isSymplecticTableau`). -/
theorem isMidpointStep_iff_implicitMidpointTableau {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : E → E} {Δt : ℝ} {x y : E} :
    IsMidpointStep f Δt x y ↔
      ∃ Y : Fin 1 → E, implicitMidpointTableau.IsStageSolution f Δt x Y ∧
        y = implicitMidpointTableau.stageOut f Δt x Y := by
  constructor
  · intro h
    refine ⟨fun _ ↦ (1 / 2 : ℝ) • (x + y), ?_, ?_⟩
    · rw [ButcherTableau.isStageSolution_iff_forall]
      intro _
      simp only [Fin.sum_univ_one, implicitMidpointTableau_matrix_apply, smul_smul]
      rw [isMidpointStep_def] at h
      conv_rhs => rw [h]
      simp only [smul_add, smul_smul]; module
    · simp only [ButcherTableau.stageOut_apply, Fin.sum_univ_one,
        implicitMidpointTableau_weights_apply, one_smul]
      exact h
  · rintro ⟨Y, hstage, hout⟩
    have h0 := ButcherTableau.isStageSolution_iff_forall.mp hstage 0
    simp only [Fin.sum_univ_one, implicitMidpointTableau_matrix_apply, smul_smul] at h0
    simp only [ButcherTableau.stageOut_apply, Fin.sum_univ_one,
      implicitMidpointTableau_weights_apply, one_smul] at hout
    have hmid : (1 / 2 : ℝ) • (x + y) = Y 0 := by
      conv_lhs => rw [hout]
      conv_rhs => rw [← h0]
      simp only [smul_add, smul_smul]; module
    rw [isMidpointStep_def, hmid]; exact hout

/-- Contraction property of `midpointFixedPointMap` when $\frac{|\Delta t|}{2} L < 1$. -/
theorem contractingWith_midpointFixedPointMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {L Δt : ℝ} (hL : 0 ≤ L) (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖)
    (hsmall : |Δt| / 2 * L < 1) (x : E) :
    ContractingWith ⟨|Δt| / 2 * L, by positivity⟩ (midpointFixedPointMap f Δt x) := by
  refine ⟨by exact_mod_cast hsmall, LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_⟩
  simp only [dist_eq_norm, midpointFixedPointMap_def, add_sub_add_left_eq_sub, ← smul_sub,
    norm_smul, Real.norm_eq_abs]
  have harg : (1 / 2 : ℝ) • (x + y₁) - (1 / 2 : ℝ) • (x + y₂) = (1 / 2 : ℝ) • (y₁ - y₂) := by
    module
  calc |Δt| * ‖f ((1 / 2 : ℝ) • (x + y₁)) - f ((1 / 2 : ℝ) • (x + y₂))‖
    _ ≤ |Δt| * (L * ‖(1 / 2 : ℝ) • (x + y₁) - (1 / 2 : ℝ) • (x + y₂)‖) :=
      mul_le_mul_of_nonneg_left (hf _ _) (abs_nonneg _)
    _ = |Δt| / 2 * L * ‖y₁ - y₂‖ := by
      rw [harg, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; ring

/-- Existence and uniqueness of the implicit midpoint update via Banach contraction. -/
theorem existsUnique_isMidpointStep {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : E → E} {L Δt : ℝ} (hL : 0 ≤ L)
    (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖) (hsmall : |Δt| / 2 * L < 1) (x : E) :
    ∃! y : E, IsMidpointStep f Δt x y := by
  have hc := contractingWith_midpointFixedPointMap hL hf hsmall x
  exact ⟨hc.fixedPoint _, hc.fixedPoint_isFixedPt.symm, fun y hy ↦ hc.fixedPoint_unique hy.symm⟩

/-- Totalized implicit midpoint one-step map: returns the unique solution of `IsMidpointStep` when
it exists, and `x` otherwise. -/
@[nolint defsWithUnderscore]
noncomputable def midpointStep {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → E) (Δt : ℝ) (x : E) : E :=
  have := Classical.propDecidable (∃! y, IsMidpointStep f Δt x y)
  if h : ∃! y, IsMidpointStep f Δt x y then Classical.choose h.exists else x

/-- Definitional unfolding of `midpointStep`. -/
lemma midpointStep_def {E : Type*} [AddCommGroup E] [Module ℝ E] (f : E → E) (Δt : ℝ) (x : E) :
    midpointStep f Δt x =
      (have := Classical.propDecidable (∃! y, IsMidpointStep f Δt x y)
      if h : ∃! y, IsMidpointStep f Δt x y then Classical.choose h.exists else x) := by
  rw [midpointStep]

/-- Whenever `IsMidpointStep f Δt x` admits a unique solution, `midpointStep f Δt x` solves it. -/
theorem isMidpointStep_midpointStep {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : E → E} {Δt : ℝ} {x : E} (h : ∃! y, IsMidpointStep f Δt x y) :
    IsMidpointStep f Δt x (midpointStep f Δt x) := by
  classical
  rw [midpointStep_def, dite_eq_left h]; exact Classical.choose_spec h.exists

/-- Uniqueness characterization of `midpointStep`. -/
theorem eq_midpointStep_of_isMidpointStep {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : E → E} {Δt : ℝ} {x y : E} (h : ∃! z, IsMidpointStep f Δt x z)
    (hy : IsMidpointStep f Δt x y) :
    y = midpointStep f Δt x :=
  h.unique hy (isMidpointStep_midpointStep h)

/-- Convergence of fixed-point iterates (e.g. from the explicit Euler predictor) to
`midpointStep f Δt x`. -/
theorem tendsto_iterate_midpointFixedPointMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : E → E} {L Δt : ℝ} (hL : 0 ≤ L)
    (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖) (hsmall : |Δt| / 2 * L < 1) (x y₀ : E) :
    Tendsto (fun k ↦ (midpointFixedPointMap f Δt x)^[k] y₀) atTop (𝓝 (midpointStep f Δt x)) := by
  have hc := contractingWith_midpointFixedPointMap hL hf hsmall x
  have hfp : hc.fixedPoint _ = midpointStep f Δt x :=
    eq_midpointStep_of_isMidpointStep (existsUnique_isMidpointStep hL hf hsmall x)
      hc.fixedPoint_isFixedPt.symm
  rw [← hfp]; exact hc.tendsto_iterate_fixedPoint y₀

/-- Geometric a priori error bound for fixed-point iteration of the implicit midpoint step. -/
theorem norm_iterate_midpointFixedPointMap_sub_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : E → E} {L Δt : ℝ} (hL : 0 ≤ L)
    (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖) (hsmall : |Δt| / 2 * L < 1) (x y₀ : E) (k : ℕ) :
    ‖(midpointFixedPointMap f Δt x)^[k] y₀ - midpointStep f Δt x‖ ≤
      ‖y₀ - midpointFixedPointMap f Δt x y₀‖ * (|Δt| / 2 * L) ^ k / (1 - |Δt| / 2 * L) := by
  have hc := contractingWith_midpointFixedPointMap hL hf hsmall x
  have hfp : hc.fixedPoint _ = midpointStep f Δt x :=
    eq_midpointStep_of_isMidpointStep (existsUnique_isMidpointStep hL hf hsmall x)
      hc.fixedPoint_isFixedPt.symm
  rw [← hfp, ← dist_eq_norm, ← dist_eq_norm]
  exact hc.apriori_dist_iterate_fixedPoint_le y₀ k

private lemma adjoint_one_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] : (1 : E →L[ℝ] E).adjoint = 1 := by
  rw [ContinuousLinearMap.one_def, ContinuousLinearMap.adjoint_id]

private lemma adjoint_isUnit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {A : E →L[ℝ] E} (hA : IsUnit A) : IsUnit A.adjoint := by
  obtain ⟨u, rfl⟩ := hA
  refine ⟨⟨u.1.adjoint, (u⁻¹ : (E →L[ℝ] E)ˣ).1.adjoint, ?_, ?_⟩, rfl⟩
  · rw [ContinuousLinearMap.mul_def, ← ContinuousLinearMap.adjoint_comp,
      ← ContinuousLinearMap.mul_def, u.inv_mul, adjoint_one_eq]
  · rw [ContinuousLinearMap.mul_def, ← ContinuousLinearMap.adjoint_comp,
      ← ContinuousLinearMap.mul_def, u.mul_inv, adjoint_one_eq]

private lemma cayley_right_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G Φ : E →L[ℝ] E} {a : ℝ} (hunit : IsUnit (1 - a • G))
    (hΦ : (1 - a • G).comp Φ = 1 + a • G) :
    Φ * (1 - a • G) = 1 + a • G := by
  set A : E →L[ℝ] E := 1 - a • G
  set B : E →L[ℝ] E := 1 + a • G
  obtain ⟨u, hu⟩ := hunit
  have hcomm : A * B = B * A := by
    simp only [A, B, sub_mul, mul_add, add_mul, mul_sub, one_mul, mul_one]; abel
  have h1 : (u : E →L[ℝ] E) * Φ = B := by rw [hu, ContinuousLinearMap.mul_def]; exact hΦ
  have h2 : Φ = (u⁻¹ : _ˣ) * B := by rw [← h1, ← mul_assoc, Units.inv_mul, one_mul]
  have h3 : (u⁻¹ : _ˣ) * B = B * (u⁻¹ : _ˣ) := by
    calc (u⁻¹ : _ˣ) * B = (u⁻¹ : _ˣ) * (B * ((u : E →L[ℝ] E) * (u⁻¹ : _ˣ))) := by
          rw [Units.mul_inv, mul_one]
      _ = (u⁻¹ : _ˣ) * (((u : E →L[ℝ] E) * B) * (u⁻¹ : _ˣ)) := by
          rw [← mul_assoc B, hu, hcomm, ← hu]
      _ = B * (u⁻¹ : _ˣ) := by rw [← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul]
  rw [h2, h3, ← hu, mul_assoc, Units.inv_mul, mul_one]

private lemma opNorm_le_of_hasFDerivAt_lipschitz {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → E} {G : E →L[ℝ] E} {x : E} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖) (hG : HasFDerivAt f G x) :
    ‖G‖ ≤ L := by
  refine ContinuousLinearMap.opNorm_le_bound G hL fun v ↦ ?_
  have hline : HasDerivAt (fun t : ℝ ↦ f (x + t • v)) (G v) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    exact (by simpa using hG : HasFDerivAt f G (x + (0 : ℝ) • v)).comp_hasDerivAt 0 h1
  have htend : Tendsto (fun t : ℝ ↦ ‖t⁻¹ • (f (x + t • v) - f x)‖) (𝓝[>] (0 : ℝ)) (𝓝 ‖G v‖) :=
    continuous_norm.continuousAt.tendsto.comp
      (by simpa [slope_def_module] using hline.tendsto_slope_zero_right)
  refine le_of_tendsto htend ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
  calc t⁻¹ * ‖f (x + t • v) - f x‖
    _ ≤ t⁻¹ * (L * ‖(x + t • v) - x‖) := mul_le_mul_of_nonneg_left (hf _ _) (inv_nonneg.mpr ht.le)
    _ = L * ‖v‖ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht]; field_simp [ht.ne']

/-- Every planar symplectic linear operator $\Phi$ ($\Phi^\top J \Phi = J$) has determinant $1$. -/
theorem det_eq_one_of_symplectic {Φ : R2 →L[ℝ] R2}
    (hsymp : Φ.adjoint.comp (symplecticJ.comp Φ) = symplecticJ) :
    LinearMap.det Φ.toLinearMap = 1 := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let M : Matrix (Fin 2) (Fin 2) ℝ := LinearMap.toMatrix b b Φ.toLinearMap
  have hM : ∀ i j : Fin 2, M i j = Φ (EuclideanSpace.single j 1) i := fun i j ↦ by
    simp [M, b, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply]
  have hpair :
      ⟪symplecticJ (Φ (EuclideanSpace.single 0 1)), Φ (EuclideanSpace.single 1 1)⟫_ℝ = 1 := by
    have h1 := congrArg (fun w ↦ ⟪w, EuclideanSpace.single 1 1⟫_ℝ)
      (DFunLike.congr_fun hsymp (EuclideanSpace.single 0 1))
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left] at h1
    rw [h1, EuclideanSpace.inner_single_right, symplecticJ_apply_one]
    simp [EuclideanSpace.single]
  rw [← LinearMap.det_toMatrix b Φ.toLinearMap]
  change M.det = 1
  rw [Matrix.det_fin_two, hM 0 0, hM 1 1, hM 0 1, hM 1 0]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
    symplecticJ_apply_zero, symplecticJ_apply_one, star_trivial] at hpair
  linarith

/-- Exact algebraic symplecticity of the midpoint Cayley transform: if $G = J H$ with $H^\top = H$,
$I - \frac{\Delta t}{2} G$ is invertible, and
$(I - \frac{\Delta t}{2} G)\Phi = I + \frac{\Delta t}{2} G$,
then $\Phi^\top J \Phi = J$ and $\det \Phi = 1$. -/
theorem midpointStep_isSymplectic_algebraic {Δt : ℝ} {G H Φ : R2 →L[ℝ] R2}
    (hH : H.adjoint = H) (hG : G = symplecticJ.comp H)
    (hunit : IsUnit (1 - (Δt / 2) • G))
    (hΦ : (1 - (Δt / 2) • G).comp Φ = 1 + (Δt / 2) • G) :
    Φ.adjoint.comp (symplecticJ.comp Φ) = symplecticJ ∧ LinearMap.det Φ.toLinearMap = 1 := by
  set a : ℝ := Δt / 2
  set A : R2 →L[ℝ] R2 := 1 - a • G
  set B : R2 →L[ℝ] R2 := 1 + a • G
  have hinf : ∀ v : R2, G.adjoint (symplecticJ v) + symplecticJ (G v) = 0 := fun v ↦ by
    have h1 : G.adjoint.comp symplecticJ + symplecticJ.comp G = 0 := by
      rw [hG, ContinuousLinearMap.adjoint_comp, hH, adjoint_symplecticJ]
      ext w; simp [ContinuousLinearMap.comp_apply]
    exact DFunLike.congr_fun h1 v
  have hAB : A.adjoint * symplecticJ * A = B.adjoint * symplecticJ * B := by
    have hA : A.adjoint = 1 - a • G.adjoint := by simp [A, map_sub, map_smul, adjoint_one_eq]
    have hB : B.adjoint = 1 + a • G.adjoint := by simp [B, map_add, map_smul, adjoint_one_eq]
    ext v i
    have hi := congrArg (fun w : R2 ↦ w i) (hinf v)
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hA, hB, A, B,
      sub_apply, add_apply, smul_apply, one_apply_eq_self, map_sub, map_add, map_smul,
      PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at hi ⊢
    linear_combination -2 * a * hi
  have hΦA : Φ * A = B := cayley_right_mul hunit hΦ
  have hconj : A.adjoint * (Φ.adjoint * symplecticJ * Φ) * A = A.adjoint * symplecticJ * A := by
    have hΦA_adj : (Φ * A).adjoint = A.adjoint * Φ.adjoint := by
      rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp,
        ContinuousLinearMap.mul_def]
    calc A.adjoint * (Φ.adjoint * symplecticJ * Φ) * A
      _ = (Φ * A).adjoint * symplecticJ * (Φ * A) := by rw [hΦA_adj]; simp only [mul_assoc]
      _ = A.adjoint * symplecticJ * A := by rw [hΦA, hAB]
  obtain ⟨u, hu⟩ := hunit
  obtain ⟨v, hv⟩ := adjoint_isUnit ⟨u, hu⟩
  have hsymp : Φ.adjoint.comp (symplecticJ.comp Φ) = symplecticJ := by
    have h1 : (v : R2 →L[ℝ] R2) * (Φ.adjoint * symplecticJ * Φ) * u = v * symplecticJ * u := by
      simpa [hu, hv] using hconj
    have hcancel : ∀ X Y : R2 →L[ℝ] R2,
        (v : R2 →L[ℝ] R2) * X * u = (v : R2 →L[ℝ] R2) * Y * u → X = Y := fun X Y hXY ↦ by
      have hL : (v⁻¹ : _ˣ) * ((v : R2 →L[ℝ] R2) * X * u) * (u⁻¹ : _ˣ) =
          (v⁻¹ : _ˣ) * ((v : R2 →L[ℝ] R2) * Y * u) * (u⁻¹ : _ˣ) := by rw [hXY]
      have hsimp : ∀ Z : R2 →L[ℝ] R2,
          (v⁻¹ : _ˣ) * ((v : R2 →L[ℝ] R2) * Z * u) * (u⁻¹ : _ˣ) = Z := fun Z ↦ by
        rw [mul_assoc ((v⁻¹ : _ˣ) : R2 →L[ℝ] R2), mul_assoc ((v : R2 →L[ℝ] R2) * Z),
          Units.mul_inv, mul_one, ← mul_assoc ((v⁻¹ : _ˣ) : R2 →L[ℝ] R2), Units.inv_mul, one_mul]
      rwa [hsimp X, hsimp Y] at hL
    have h2 := hcancel _ _ h1
    simpa [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc] using h2
  exact ⟨hsymp, det_eq_one_of_symplectic hsymp⟩

/-- Fréchet differentiability of the parameter-dependent implicit midpoint one-step map
$(x, p) \mapsto \text{midpointStep}\;(F(\cdot, p))\;\Delta t\; x$. -/
theorem hasFDerivAt_midpointStep_prod {E P : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    {F : E → P → E} {Δt L : ℝ} {x₀ : E} {p₀ : P} {G : E →L[ℝ] E} {B : P →L[ℝ] E}
    (hL : 0 ≤ L) (hsmall : |Δt| / 2 * L < 1)
    (hLip : ∀ᶠ p in 𝓝 p₀, ∀ u v : E, ‖F u p - F v p‖ ≤ L * ‖u - v‖)
    (hF : HasFDerivAt (fun w : E × P ↦ F w.1 w.2)
      (G.comp (ContinuousLinearMap.fst ℝ E P) + B.comp (ContinuousLinearMap.snd ℝ E P))
      ((1 / 2 : ℝ) • (x₀ + midpointStep (fun y ↦ F y p₀) Δt x₀), p₀)) :
    let A : E →L[ℝ] E := 1 - (Δt / 2) • G
    IsUnit A ∧
      HasFDerivAt (fun z : E × P ↦ midpointStep (fun y ↦ F y z.2) Δt z.1)
        ((Ring.inverse A).comp
          ((1 + (Δt / 2) • G).comp (ContinuousLinearMap.fst ℝ E P) +
            (Δt • B).comp (ContinuousLinearMap.snd ℝ E P)))
        (x₀, p₀) := by
  set y₀ : E := midpointStep (fun y ↦ F y p₀) Δt x₀
  set m₀ : E := (1 / 2 : ℝ) • (x₀ + y₀)
  set S : E × P → E := fun z ↦ midpointStep (fun y ↦ F y z.2) Δt z.1
  set A : E →L[ℝ] E := 1 - (Δt / 2) • G
  have hF_x : HasFDerivAt (fun u : E ↦ F u p₀) G m₀ := by
    have h1 := hF.comp m₀ ((hasFDerivAt_id (𝕜 := ℝ) m₀).prodMk (hasFDerivAt_const p₀ m₀))
    exact h1.congr_fderiv (by ext v; simp)
  have hF_p : HasFDerivAt (fun p : P ↦ F m₀ p) B p₀ := by
    have h1 := hF.comp p₀ ((hasFDerivAt_const m₀ p₀).prodMk (hasFDerivAt_id (𝕜 := ℝ) p₀))
    exact h1.congr_fderiv (by ext v; simp)
  have hnorm_aG : ‖(Δt / 2) • G‖ < 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_two]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (opNorm_le_of_hasFDerivAt_lipschitz hL hLip.self_of_nhds hF_x) (by positivity)) hsmall
  have hA_unit : IsUnit A := isUnit_one_sub_of_norm_lt_one hnorm_aG
  refine ⟨hA_unit, ?_⟩
  set L_S : (E × P) →L[ℝ] E :=
    (Ring.inverse A).comp ((1 + (Δt / 2) • G).comp (ContinuousLinearMap.fst ℝ E P) +
      (Δt • B).comp (ContinuousLinearMap.snd ℝ E P))
  have hLip_ev : ∀ᶠ z : E × P in 𝓝 (x₀, p₀), ∀ u v : E, ‖F u z.2 - F v z.2‖ ≤ L * ‖u - v‖ :=
    (continuous_snd.continuousAt (x := (x₀, p₀))).eventually hLip
  have hS_step : ∀ᶠ z : E × P in 𝓝 (x₀, p₀), IsMidpointStep (fun y ↦ F y z.2) Δt z.1 (S z) :=
    hLip_ev.mono fun z hz ↦
      isMidpointStep_midpointStep (existsUnique_isMidpointStep hL hz hsmall z.1)
  have hS0_step : IsMidpointStep (fun y ↦ F y p₀) Δt x₀ y₀ := hS_step.self_of_nhds
  have hfst_O : (fun z : E × P ↦ z.1 - x₀) =O[𝓝 (x₀, p₀)] fun z ↦ z - (x₀, p₀) :=
    Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun z ↦ by
      rw [one_mul]; exact norm_fst_le (z - (x₀, p₀)))
  have hsnd_O : (fun z : E × P ↦ z.2 - p₀) =O[𝓝 (x₀, p₀)] fun z ↦ z - (x₀, p₀) :=
    Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun z ↦ by
      rw [one_mul]; exact norm_snd_le (z - (x₀, p₀)))
  obtain ⟨C, hC_ev⟩ := ((hF_p.isBigO_sub.comp_tendsto
    (continuous_snd.continuousAt (x := (x₀, p₀)))).trans hsnd_O).bound
  set q : ℝ := |Δt| / 2 * L
  have hS_bigO : (fun z : E × P ↦ S z - y₀) =O[𝓝 (x₀, p₀)] fun z ↦ z - (x₀, p₀) := by
    refine Asymptotics.IsBigO.of_bound ((1 + q + |Δt| * C) / (1 - q)) ?_
    filter_upwards [hS_step, hLip_ev, hC_ev] with z hzStep hzLip hzC
    set m : E := (1 / 2 : ℝ) • (z.1 + S z)
    have hdiff : S z - y₀ =
        (z.1 - x₀) + Δt • (F m z.2 - F m₀ z.2) + Δt • (F m₀ z.2 - F m₀ p₀) := by
      have h1 : S z = z.1 + Δt • F m z.2 := hzStep
      have h2 : y₀ = x₀ + Δt • F m₀ p₀ := hS0_step
      rw [h1, h2, smul_sub, smul_sub]; abel
    have hnorm_m : ‖m - m₀‖ ≤ (1 / 2 : ℝ) * (‖z.1 - x₀‖ + ‖S z - y₀‖) := by
      rw [show m - m₀ = (1 / 2 : ℝ) • ((z.1 - x₀) + (S z - y₀)) by simp only [m, m₀]; module,
        norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    have htri : ‖S z - y₀‖ ≤ ‖z.1 - x₀‖ + |Δt| * (L * ‖m - m₀‖) + |Δt| * (C * ‖z - (x₀, p₀)‖) := by
      rw [hdiff]
      calc ‖(z.1 - x₀) + Δt • (F m z.2 - F m₀ z.2) + Δt • (F m₀ z.2 - F m₀ p₀)‖
        _ ≤ ‖(z.1 - x₀) + Δt • (F m z.2 - F m₀ z.2)‖ + ‖Δt • (F m₀ z.2 - F m₀ p₀)‖ :=
          norm_add_le _ _
        _ ≤ ‖z.1 - x₀‖ + ‖Δt • (F m z.2 - F m₀ z.2)‖ + ‖Δt • (F m₀ z.2 - F m₀ p₀)‖ :=
          add_le_add (norm_add_le _ _) le_rfl
        _ ≤ _ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs]
          exact add_le_add
            (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hzLip m m₀) (abs_nonneg _)))
            (mul_le_mul_of_nonneg_left hzC (abs_nonneg _))
    have h1q : 0 < 1 - q := sub_pos.mpr hsmall
    have hterm : |Δt| * (L * ‖m - m₀‖) ≤ q * ‖z.1 - x₀‖ + q * ‖S z - y₀‖ := by
      have : |Δt| * (L * ((1 / 2 : ℝ) * (‖z.1 - x₀‖ + ‖S z - y₀‖))) =
          q * ‖z.1 - x₀‖ + q * ‖S z - y₀‖ := by simp only [q]; ring
      rw [← this]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm_m hL) (abs_nonneg _)
    have hq0 : 0 ≤ 1 + q := by positivity
    have hfst_mul : (1 + q) * ‖z.1 - x₀‖ ≤ (1 + q) * ‖z - (x₀, p₀)‖ :=
      mul_le_mul_of_nonneg_left (norm_fst_le (z - (x₀, p₀))) hq0
    have hlin : (1 - q) * ‖S z - y₀‖ ≤ (1 + q + |Δt| * C) * ‖z - (x₀, p₀)‖ := by
      have hre : (1 - q) * ‖S z - y₀‖ = ‖S z - y₀‖ - q * ‖S z - y₀‖ := by ring
      have hre2 : (1 + q + |Δt| * C) * ‖z - (x₀, p₀)‖ =
          (1 + q) * ‖z - (x₀, p₀)‖ + |Δt| * (C * ‖z - (x₀, p₀)‖) := by ring
      have hre3 : (1 + q) * ‖z.1 - x₀‖ = ‖z.1 - x₀‖ + q * ‖z.1 - x₀‖ := by ring
      linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ h1q]
    linarith
  set g : E × P → E × P := fun z ↦ ((1 / 2 : ℝ) • (z.1 + S z), z.2)
  have hg_bigO : (fun z : E × P ↦ g z - (m₀, p₀)) =O[𝓝 (x₀, p₀)] fun z ↦ z - (x₀, p₀) := by
    refine (((hfst_O.add hS_bigO).const_smul_left (1 / 2 : ℝ)).congr'
      (Eventually.of_forall fun z ↦ by dsimp only [Pi.smul_apply, m₀]; module)
      (Eventually.of_forall fun _ ↦ rfl)).prod_left hsnd_O
  have hg_tendsto : Tendsto g (𝓝 (x₀, p₀)) (𝓝 (m₀, p₀)) := by
    have hsub0 : Tendsto (fun z : E × P ↦ g z - (m₀, p₀)) (𝓝 (x₀, p₀)) (𝓝 0) :=
      hg_bigO.trans_tendsto (by
        simpa using (tendsto_id (x := 𝓝 (x₀, p₀))).sub (tendsto_const_nhds (x := (x₀, p₀))))
    simpa using hsub0.add_const (m₀, p₀)
  have hpost := ((Ring.inverse A).isBigO_comp _ _).trans_isLittleO
    (((hF.isLittleO.comp_tendsto hg_tendsto).trans_isBigO hg_bigO).const_smul_left Δt)
  refine hasFDerivAt_iff_isLittleO.mpr (hpost.congr' ?_ (Eventually.of_forall fun _ ↦ rfl))
  filter_upwards [hS_step] with z hzStep
  have hmul_left : ∀ v : E, Ring.inverse A (A v) = v :=
    fun v ↦ DFunLike.congr_fun (Ring.inverse_mul_cancel A hA_unit) v
  have hAL : A (L_S (z - (x₀, p₀))) =
      (1 + (Δt / 2) • G) (z.1 - x₀) + (Δt • B) (z.2 - p₀) := by
    simpa [L_S, ContinuousLinearMap.comp_apply] using DFunLike.congr_fun
      (Ring.mul_inverse_cancel A hA_unit)
      (((1 + (Δt / 2) • G).comp (ContinuousLinearMap.fst ℝ E P) +
        (Δt • B).comp (ContinuousLinearMap.snd ℝ E P)) (z - (x₀, p₀)))
  have hA_eq : A (S z - y₀ - L_S (z - (x₀, p₀))) =
      Δt • (F (g z).1 (g z).2 - F m₀ p₀ - (G ((g z).1 - m₀) + B (z.2 - p₀))) := by
    have hstep_sub : S z - y₀ - (z.1 - x₀) = Δt • (F (g z).1 (g z).2 - F m₀ p₀) := by
      have h1 : S z = z.1 + Δt • F (g z).1 (g z).2 := hzStep
      have h2 : y₀ = x₀ + Δt • F m₀ p₀ := hS0_step
      rw [h1, h2, smul_sub]; abel
    have hgm : (g z).1 - m₀ = (1 / 2 : ℝ) • (z.1 - x₀) + (1 / 2 : ℝ) • (S z - y₀) := by
      simp only [g, m₀]; module
    rw [map_sub, hAL, hgm, map_add, map_smul, map_smul, smul_sub, smul_add, smul_add,
      smul_smul, smul_smul, show Δt * (1 / 2 : ℝ) = Δt / 2 by ring, ← hstep_sub]
    simp only [A, sub_apply, add_apply, smul_apply, one_apply_eq_self]
    abel
  change Ring.inverse A (Δt • (F (g z).1 (g z).2 - F m₀ p₀ -
      (G ((g z).1 - m₀) + B (z.2 - p₀)))) = S z - y₀ - L_S (z - (x₀, p₀))
  rw [← hA_eq, hmul_left]

/-- Nonlinear symplecticity of the implicit midpoint marker update: the spatial Jacobian $\Phi$
of `midpointStep (discreteVelocity h u) Δt` satisfies $\Phi^\top J \Phi = J$ and $\det \Phi = 1$. -/
theorem midpointStep_discreteVelocity_symplectic {N : ℕ} {h : Fin N → R2 → ℝ} {L : Fin N → ℝ}
    {Δt : ℝ} (hh : ∀ k : Fin N, ContDiff ℝ 2 (h k)) (hL0 : ∀ k : Fin N, 0 ≤ L k)
    (hLip : ∀ k : Fin N, ∀ x y : R2,
      ‖streamVelocity (h k) x - streamVelocity (h k) y‖ ≤ L k * ‖x - y‖)
    (u : Fin N → ℝ) (hsmall : |Δt| / 2 * (∑ k : Fin N, |u k| * L k) < 1) (x : R2) :
    let Φ := fderiv ℝ (midpointStep (discreteVelocity h u) Δt) x
    Φ.adjoint.comp (symplecticJ.comp Φ) = symplecticJ ∧ LinearMap.det Φ.toLinearMap = 1 := by
  set Lu : ℝ := ∑ k : Fin N, |u k| * L k
  have hLu0 : 0 ≤ Lu := Finset.sum_nonneg fun k _ ↦ mul_nonneg (abs_nonneg _) (hL0 k)
  set m : R2 := (1 / 2 : ℝ) • (x + midpointStep (discreteVelocity h u) Δt x)
  set G := discreteVelJacobian h u m
  have hF : HasFDerivAt (fun w : R2 × Unit ↦ discreteVelocity h u w.1)
      (G.comp (ContinuousLinearMap.fst ℝ R2 Unit) +
        (0 : Unit →L[ℝ] R2).comp (ContinuousLinearMap.snd ℝ R2 Unit)) (m, ()) := by
    have h1 := (hasFDerivAt_discreteVelocity u (fun k ↦ (hh k).contDiffAt)).comp (m, ())
      (ContinuousLinearMap.fst ℝ R2 Unit).hasFDerivAt
    refine h1.congr_fderiv ?_
    apply ContinuousLinearMap.ext; rintro ⟨v, _⟩; simp [G]
  have hprod := hasFDerivAt_midpointStep_prod (E := R2) (P := Unit)
    (F := fun y _ ↦ discreteVelocity h u y) hLu0 hsmall
    (Eventually.of_forall fun _ ↦ lipschitz_discreteVelocity hLip u) hF
  have hderiv : HasFDerivAt (midpointStep (discreteVelocity h u) Δt)
      ((Ring.inverse (1 - (Δt / 2) • G)).comp (1 + (Δt / 2) • G)) x := by
    have h1 := hprod.2.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const () x))
    exact h1.congr_fderiv (by
      apply ContinuousLinearMap.ext; intro v; simp [ContinuousLinearMap.comp_apply])
  have hΦ_eq : (1 - (Δt / 2) • G).comp (fderiv ℝ (midpointStep (discreteVelocity h u) Δt) x) =
      1 + (Δt / 2) • G := by
    rw [hderiv.fderiv, ← ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.mul_def (1 - (Δt / 2) • G),
      Ring.mul_inverse_cancel _ hprod.1, ← ContinuousLinearMap.mul_def, one_mul]
  obtain ⟨H, hH_adj, hGH⟩ :=
    discreteVelJacobian_eq_symplecticJ_comp_selfAdjoint u (fun k ↦ (hh k).contDiffAt)
  exact midpointStep_isSymplectic_algebraic hH_adj hGH hprod.1 hΦ_eq

end ImplicitMidpoint

/-! ### Polyline length, terminal adjoint, and discrete cost exactness -/

section PolylineAndAdjoint

/-- Regularized terminal polyline length
$\mathcal{L}_{h,\varepsilon}(X) = \sum_{j=1}^{N_p-1} \ell_\varepsilon(X^{j+1} - X^j)$
(`eq:polyline_length`), for $N_p = m + 1$ markers. -/
@[nolint defsWithUnderscore]
noncomputable def polylineLength {m : ℕ} (ε : ℝ) (X : Fin (m + 1) → R2) : ℝ :=
  ∑ j : Fin m, regNorm ε (X j.succ - X j.castSucc)

/-- Definitional unfolding of `polylineLength`. -/
lemma polylineLength_def {m : ℕ} (ε : ℝ) (X : Fin (m + 1) → R2) :
    polylineLength ε X = ∑ j : Fin m, regNorm ε (X j.succ - X j.castSucc) := by
  rw [polylineLength]

/-- Regularized unit chord tangent $\tau_M^j = \nabla \ell_\varepsilon(X^{j+1} - X^j)$. -/
@[nolint defsWithUnderscore]
noncomputable def regUnitTangent {m : ℕ} (ε : ℝ) (X : Fin (m + 1) → R2) (j : Fin m) : R2 :=
  regNormGrad ε (X j.succ - X j.castSucc)

/-- Definitional unfolding of `regUnitTangent`. -/
lemma regUnitTangent_def {m : ℕ} (ε : ℝ) (X : Fin (m + 1) → R2) (j : Fin m) :
    regUnitTangent ε X j = regNormGrad ε (X j.succ - X j.castSucc) := by
  rw [regUnitTangent]

/-- Terminal discrete adjoint $p_M^j = -\partial_{X_M^j} \mathcal{L}_{h,\varepsilon}(X_M)$. -/
noncomputable def terminalAdjoint {m : ℕ} (ε : ℝ) (X : Fin (m + 1) → R2) (j : Fin (m + 1)) : R2 :=
  (if hj : j.val < m then regUnitTangent ε X ⟨j.val, hj⟩ else 0) -
    (if hj0 : 0 < j.val then regUnitTangent ε X ⟨j.val - 1, by omega⟩ else 0)

/-- Definitional unfolding of `terminalAdjoint`. -/
lemma terminalAdjoint_def {m : ℕ} (ε : ℝ) (X : Fin (m + 1) → R2) (j : Fin (m + 1)) :
    terminalAdjoint ε X j =
      (if hj : j.val < m then regUnitTangent ε X ⟨j.val, hj⟩ else 0) -
        (if hj0 : 0 < j.val then regUnitTangent ε X ⟨j.val - 1, by omega⟩ else 0) := by
  rw [terminalAdjoint]

/-- Boundary formula $p_M^1 = \tau_M^1$ (index `0`) when $m \ge 1$. -/
theorem terminalAdjoint_zero {m : ℕ} (hm : 0 < m) (ε : ℝ) (X : Fin (m + 1) → R2) :
    terminalAdjoint ε X 0 = regUnitTangent ε X ⟨0, hm⟩ := by
  simp [terminalAdjoint_def, hm]

/-- Boundary formula $p_M^{N_p} = -\tau_M^{N_p - 1}$ (index `Fin.last m`) when $m \ge 1$. -/
theorem terminalAdjoint_last {m : ℕ} (hm : 0 < m) (ε : ℝ) (X : Fin (m + 1) → R2) :
    terminalAdjoint ε X (Fin.last m) = -regUnitTangent ε X ⟨m - 1, by omega⟩ := by
  simp [terminalAdjoint_def, hm]

/-- Interior formula $p_M^j = \tau_M^j - \tau_M^{j-1}$ for $0 < j < m$. -/
theorem terminalAdjoint_interior {m : ℕ} (ε : ℝ) (X : Fin (m + 1) → R2) {j : Fin (m + 1)}
    (hj0 : 0 < j.val) (hjm : j.val < m) :
    terminalAdjoint ε X j =
      regUnitTangent ε X ⟨j.val, hjm⟩ - regUnitTangent ε X ⟨j.val - 1, by omega⟩ := by
  simp [terminalAdjoint_def, hj0, hjm]

/-- Exact Fréchet derivative of $-\mathcal{L}_{h,\varepsilon}(X)$:
$D(-\mathcal{L}_{h,\varepsilon})(X)[\delta X] = \sum_{j=0}^m \langle p_M^j, \delta X^j \rangle$. -/
theorem hasFDerivAt_neg_polylineLength {m : ℕ} {ε : ℝ} (hε : 0 < ε) (X : Fin (m + 1) → R2) :
    HasFDerivAt (fun Y ↦ -polylineLength ε Y)
      (∑ j : Fin (m + 1), (innerSL ℝ (terminalAdjoint ε X j)).comp
        (ContinuousLinearMap.proj (R := ℝ) j)) X := by
  have hterm : ∀ i : Fin m,
      HasFDerivAt (fun Y : Fin (m + 1) → R2 ↦ regNorm ε (Y i.succ - Y i.castSucc))
      ((innerSL ℝ (regUnitTangent ε X i)).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) ↦ R2) i.succ -
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) ↦ R2) i.castSucc)) X :=
    fun i ↦ (hasFDerivAt_regNorm hε (X i.succ - X i.castSucc)).comp X
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) ↦ R2) i.succ -
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) ↦ R2) i.castSucc).hasFDerivAt
  have hfun : (fun Y : Fin (m + 1) → R2 ↦ -polylineLength ε Y) =
      -(fun Y ↦ ∑ i : Fin m, regNorm ε (Y i.succ - Y i.castSucc)) :=
    funext fun Y ↦ by simp [polylineLength_def]
  rw [hfun]
  refine (HasFDerivAt.fun_sum fun i _ ↦ hterm i).neg.congr_fderiv ?_
  ext δX
  simp only [neg_apply, sum_apply, ContinuousLinearMap.comp_apply, sub_apply,
    ContinuousLinearMap.proj_apply, innerSL_apply_apply, terminalAdjoint_def, inner_sub_left]
  rw [Finset.sum_sub_distrib]
  have h1 : (∑ j : Fin (m + 1),
      ⟪if hj : j.val < m then regUnitTangent ε X ⟨j.val, hj⟩ else 0, δX j⟫_ℝ) =
      ∑ i : Fin m, ⟪regUnitTangent ε X i, δX i.castSucc⟫_ℝ := by
    rw [Fin.sum_univ_castSucc]; simp
  have h2 : (∑ j : Fin (m + 1),
      ⟪if hj0 : 0 < j.val then regUnitTangent ε X ⟨j.val - 1, by omega⟩ else 0, δX j⟫_ℝ) =
      ∑ i : Fin m, ⟪regUnitTangent ε X i, δX i.succ⟫_ℝ := by
    rw [Fin.sum_univ_succ]; simp
  rw [h1, h2, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ by rw [inner_sub_right]; ring

/-- Multi-step implicit midpoint trajectory of a single marker starting at `x₀`. -/
@[nolint defsWithUnderscore]
noncomputable def midpointTrajectory {N M : ℕ} (h : Fin N → R2 → ℝ) (Δt : ℝ)
    (u : Fin M → Fin N → ℝ) (x₀ : R2) : Fin (M + 1) → R2
  | ⟨0, _⟩ => x₀
  | ⟨n + 1, hn⟩ =>
      midpointStep (discreteVelocity h (u ⟨n, Nat.lt_of_succ_lt_succ hn⟩)) Δt
        (midpointTrajectory h Δt u x₀ ⟨n, Nat.lt_of_succ_lt hn⟩)

/-- Initial condition of `midpointTrajectory`. -/
@[simp]
lemma midpointTrajectory_zero {N M : ℕ} (h : Fin N → R2 → ℝ) (Δt : ℝ) (u : Fin M → Fin N → ℝ)
    (x₀ : R2) : midpointTrajectory h Δt u x₀ 0 = x₀ := by
  change midpointTrajectory h Δt u x₀ ⟨0, Nat.zero_lt_succ M⟩ = x₀
  rw [midpointTrajectory]

/-- Step recursion of `midpointTrajectory`. -/
lemma midpointTrajectory_succ {N M : ℕ} (h : Fin N → R2 → ℝ) (Δt : ℝ) (u : Fin M → Fin N → ℝ)
    (x₀ : R2) (n : Fin M) :
    midpointTrajectory h Δt u x₀ n.succ =
      midpointStep (discreteVelocity h (u n)) Δt (midpointTrajectory h Δt u x₀ n.castSucc) := by
  cases n with | mk k hk => simp only [Fin.succ_mk, Fin.castSucc_mk]; rw [midpointTrajectory]

/-- Multi-step implicit midpoint marker trajectory for all $N_p = m + 1$ markers. -/
@[nolint defsWithUnderscore]
noncomputable def midpointMarkerTrajectory {N M m : ℕ} (h : Fin N → R2 → ℝ) (Δt : ℝ)
    (u : Fin M → Fin N → ℝ) (X₀ : Fin (m + 1) → R2) (n : Fin (M + 1)) (j : Fin (m + 1)) : R2 :=
  midpointTrajectory h Δt u (X₀ j) n

/-- Definitional unfolding of `midpointMarkerTrajectory`. -/
lemma midpointMarkerTrajectory_def {N M m : ℕ} (h : Fin N → R2 → ℝ) (Δt : ℝ)
    (u : Fin M → Fin N → ℝ) (X₀ : Fin (m + 1) → R2) (n : Fin (M + 1)) (j : Fin (m + 1)) :
    midpointMarkerTrajectory h Δt u X₀ n j = midpointTrajectory h Δt u (X₀ j) n := by
  rw [midpointMarkerTrajectory]

/-- Coordinate projection $(u \mapsto u_{n,k})$ on discrete controls. -/
@[nolint defsWithUnderscore]
noncomputable def controlCoordProj {M N : ℕ} (n : Fin M) (k : Fin N) :
    (Fin M → Fin N → ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) k).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin M ↦ Fin N → ℝ) n)

/-- Definitional unfolding of `controlCoordProj`. -/
lemma controlCoordProj_def {M N : ℕ} (n : Fin M) (k : Fin N) :
    controlCoordProj n k =
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) k).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin M ↦ Fin N → ℝ) n) := by
  rw [controlCoordProj]

/-- Evaluation of `controlCoordProj n k` returns `u n k`. -/
@[simp]
lemma controlCoordProj_apply {M N : ℕ} (n : Fin M) (k : Fin N) (u : Fin M → Fin N → ℝ) :
    controlCoordProj n k u = u n k := by
  rw [controlCoordProj_def]; rfl

/-- Fully discrete objective functional (`eq:Jh_impl`):
$J_h(u) = -\mathcal{L}_{h,\varepsilon}(X_M) + \frac{\Delta t}{2} \sum_{n=0}^{M-1}
\sum_{k=1}^N \gamma_k u_{k,n}^2$. -/
@[nolint defsWithUnderscore]
noncomputable def discreteCost {N M m : ℕ} (Δt ε : ℝ) (γ : Fin N → ℝ)
    (X_M : Fin (m + 1) → R2) (u : Fin M → Fin N → ℝ) : ℝ :=
  -polylineLength ε X_M + (Δt / 2) * ∑ n : Fin M, ∑ k : Fin N, γ k * (u n k) ^ 2

/-- Definitional unfolding of `discreteCost`. -/
lemma discreteCost_def {N M m : ℕ} (Δt ε : ℝ) (γ : Fin N → ℝ)
    (X_M : Fin (m + 1) → R2) (u : Fin M → Fin N → ℝ) :
    discreteCost Δt ε γ X_M u =
      -polylineLength ε X_M + (Δt / 2) * ∑ n : Fin M, ∑ k : Fin N, γ k * (u n k) ^ 2 := by
  rw [discreteCost]

/-- One backward implicit-midpoint adjoint step. -/
@[nolint defsWithUnderscore]
noncomputable def adjointStep (G : R2 →L[ℝ] R2) (Δt : ℝ) (p_next : R2) : R2 :=
  Ring.inverse (1 - (Δt / 2) • G.adjoint) ((1 + (Δt / 2) • G.adjoint) p_next)

/-- Definitional unfolding of `adjointStep`. -/
lemma adjointStep_def (G : R2 →L[ℝ] R2) (Δt : ℝ) (p_next : R2) :
    adjointStep G Δt p_next =
      Ring.inverse (1 - (Δt / 2) • G.adjoint) ((1 + (Δt / 2) • G.adjoint) p_next) := by
  rw [adjointStep]

/-- Predicate characterizing a discrete adjoint trajectory solving the terminal condition and
backward midpoint recursion (`eq:adjoint_midpoint_impl`). -/
@[nolint defsWithUnderscore]
def IsDiscreteAdjoint {N M m : ℕ} (h : Fin N → R2 → ℝ) (Δt ε : ℝ)
    (X : Fin (M + 1) → Fin (m + 1) → R2) (u : Fin M → Fin N → ℝ)
    (p : Fin (M + 1) → Fin (m + 1) → R2) : Prop :=
  (∀ j : Fin (m + 1), p (Fin.last M) j = terminalAdjoint ε (X (Fin.last M)) j) ∧
    ∀ (n : Fin M) (j : Fin (m + 1)),
      p n.castSucc j = p n.succ j +
        Δt • (discreteVelJacobian h (u n) ((1 / 2 : ℝ) • (X n.castSucc j + X n.succ j))).adjoint
            ((1 / 2 : ℝ) • (p n.castSucc j + p n.succ j))

/-- Definitional unfolding of `IsDiscreteAdjoint`. -/
lemma isDiscreteAdjoint_def {N M m : ℕ} (h : Fin N → R2 → ℝ) (Δt ε : ℝ)
    (X : Fin (M + 1) → Fin (m + 1) → R2) (u : Fin M → Fin N → ℝ)
    (p : Fin (M + 1) → Fin (m + 1) → R2) :
    IsDiscreteAdjoint h Δt ε X u p =
      ((∀ j : Fin (m + 1), p (Fin.last M) j = terminalAdjoint ε (X (Fin.last M)) j) ∧
        ∀ (n : Fin M) (j : Fin (m + 1)),
          p n.castSucc j = p n.succ j +
            Δt • (discreteVelJacobian h (u n) ((1 / 2 : ℝ) • (X n.castSucc j + X n.succ j))).adjoint
                ((1 / 2 : ℝ) • (p n.castSucc j + p n.succ j))) := by
  rw [IsDiscreteAdjoint]

private noncomputable def discreteAdjointBack {N M m : ℕ} (h : Fin N → R2 → ℝ) (Δt ε : ℝ)
    (X : Fin (M + 1) → Fin (m + 1) → R2) (u : Fin M → Fin N → ℝ) :
    (k : ℕ) → k ≤ M → Fin (m + 1) → R2
  | 0, _, j => terminalAdjoint ε (X (Fin.last M)) j
  | k + 1, hk, j =>
      let n : Fin M := ⟨M - (k + 1), by omega⟩
      adjointStep (discreteVelJacobian h (u n) ((1 / 2 : ℝ) • (X n.castSucc j + X n.succ j))) Δt
        (discreteAdjointBack h Δt ε X u k (by omega) j)

/-- Explicit backward-recursive discrete adjoint trajectory (`eq:adjoint_midpoint_impl`). -/
@[nolint defsWithUnderscore]
noncomputable def discreteAdjoint {N M m : ℕ} (h : Fin N → R2 → ℝ) (Δt ε : ℝ)
    (X : Fin (M + 1) → Fin (m + 1) → R2) (u : Fin M → Fin N → ℝ)
    (n : Fin (M + 1)) (j : Fin (m + 1)) : R2 :=
  discreteAdjointBack h Δt ε X u (M - n.val) (Nat.sub_le M n.val) j

/-- Terminal value of `discreteAdjoint`. -/
@[simp]
lemma discreteAdjoint_last {N M m : ℕ} (h : Fin N → R2 → ℝ) (Δt ε : ℝ)
    (X : Fin (M + 1) → Fin (m + 1) → R2) (u : Fin M → Fin N → ℝ) (j : Fin (m + 1)) :
    discreteAdjoint h Δt ε X u (Fin.last M) j = terminalAdjoint ε (X (Fin.last M)) j := by
  simp [discreteAdjoint, discreteAdjointBack]

/-- One backward step of `discreteAdjoint`. -/
lemma discreteAdjoint_castSucc {N M m : ℕ} (h : Fin N → R2 → ℝ) (Δt ε : ℝ)
    (X : Fin (M + 1) → Fin (m + 1) → R2) (u : Fin M → Fin N → ℝ)
    (n : Fin M) (j : Fin (m + 1)) :
    discreteAdjoint h Δt ε X u n.castSucc j =
      adjointStep (discreteVelJacobian h (u n) ((1 / 2 : ℝ) • (X n.castSucc j + X n.succ j))) Δt
        (discreteAdjoint h Δt ε X u n.succ j) := by
  have hsub : M - n.castSucc.val = (M - n.succ.val) + 1 := by
    simp only [Fin.val_castSucc, Fin.val_succ]; omega
  have hback : ∀ (k₁ k₂ : ℕ) (hk₁ : k₁ ≤ M) (hk₂ : k₂ ≤ M), k₁ = k₂ →
      discreteAdjointBack h Δt ε X u k₁ hk₁ j = discreteAdjointBack h Δt ε X u k₂ hk₂ j := by
    rintro _ _ _ _ rfl; rfl
  rw [discreteAdjoint, discreteAdjoint,
    hback (M - n.castSucc.val) ((M - n.succ.val) + 1) (Nat.sub_le M _) (by omega) hsub]
  simp only [discreteAdjointBack]
  have hn_eq : (⟨M - (M - n.succ.val + 1), by omega⟩ : Fin M) = n := by
    ext; simp only [Fin.val_succ]; omega
  rw [hn_eq]

/-- When every backward operator $I - \frac{\Delta t}{2} (G_n^j)^\top$ is invertible,
`discreteAdjoint` satisfies `IsDiscreteAdjoint`. -/
theorem isDiscreteAdjoint_discreteAdjoint {N M m : ℕ} (h : Fin N → R2 → ℝ) (Δt ε : ℝ)
    (X : Fin (M + 1) → Fin (m + 1) → R2) (u : Fin M → Fin N → ℝ)
    (hunit : ∀ (n : Fin M) (j : Fin (m + 1)),
      IsUnit (1 - (Δt / 2) • (discreteVelJacobian h (u n)
        ((1 / 2 : ℝ) • (X n.castSucc j + X n.succ j))).adjoint)) :
    IsDiscreteAdjoint h Δt ε X u (discreteAdjoint h Δt ε X u) := by
  refine ⟨fun j ↦ discreteAdjoint_last h Δt ε X u j, fun n j ↦ ?_⟩
  rw [discreteAdjoint_castSucc]
  set G := discreteVelJacobian h (u n) ((1 / 2 : ℝ) • (X n.castSucc j + X n.succ j))
  set p' := discreteAdjoint h Δt ε X u n.succ j
  have hunit' : IsUnit (1 - (Δt / 2) • G.adjoint) := hunit n j
  have hmul : (1 - (Δt / 2) • G.adjoint) (adjointStep G Δt p') = (1 + (Δt / 2) • G.adjoint) p' := by
    rw [adjointStep_def]
    have h1 := DFunLike.congr_fun (Ring.mul_inverse_cancel (1 - (Δt / 2) • G.adjoint) hunit')
      ((1 + (Δt / 2) • G.adjoint) p')
    simpa [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] using h1
  simp only [sub_apply, add_apply, smul_apply, one_apply_eq_self] at hmul
  rw [map_smul, map_add, smul_smul, show Δt * (1 / 2 : ℝ) = Δt / 2 by ring, smul_add]
  rw [sub_eq_iff_eq_add] at hmul
  nth_rw 1 [hmul]; abel

/-- Discrete gradient component $\frac{\partial J_h}{\partial u_{k,n}}$ (`eq:grad_impl`). -/
@[nolint defsWithUnderscore]
noncomputable def discreteGrad {N M m : ℕ} (h : Fin N → R2 → ℝ) (Δt : ℝ) (γ : Fin N → ℝ)
    (X p : Fin (M + 1) → Fin (m + 1) → R2) (u : Fin M → Fin N → ℝ) (k : Fin N) (n : Fin M) : ℝ :=
  γ k * Δt * u n k +
    Δt * ∑ j : Fin (m + 1),
      ⟪(1 / 2 : ℝ) • (p n.castSucc j + p n.succ j),
        streamVelocity (h k) ((1 / 2 : ℝ) • (X n.castSucc j + X n.succ j))⟫_ℝ

/-- Definitional unfolding of `discreteGrad`. -/
lemma discreteGrad_def {N M m : ℕ} (h : Fin N → R2 → ℝ) (Δt : ℝ) (γ : Fin N → ℝ)
    (X p : Fin (M + 1) → Fin (m + 1) → R2) (u : Fin M → Fin N → ℝ) (k : Fin N) (n : Fin M) :
    discreteGrad h Δt γ X p u k n =
      γ k * Δt * u n k +
        Δt * ∑ j : Fin (m + 1),
          ⟪(1 / 2 : ℝ) • (p n.castSucc j + p n.succ j),
            streamVelocity (h k) ((1 / 2 : ℝ) • (X n.castSucc j + X n.succ j))⟫_ℝ := by
  rw [discreteGrad]

/-- Norm smallness $\left\|\frac{\Delta t}{2} G\right\| < 1$ implies invertibility of both
$I - \frac{\Delta t}{2} G$ and $I - \frac{\Delta t}{2} G^\top$. -/
theorem isUnit_one_sub_smul_adjoint {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {G : E →L[ℝ] E} {Δt : ℝ} (hnorm : ‖(Δt / 2) • G‖ < 1) :
    IsUnit (1 - (Δt / 2) • G) ∧ IsUnit (1 - (Δt / 2) • G.adjoint) := by
  refine ⟨isUnit_one_sub_of_norm_lt_one hnorm, isUnit_one_sub_of_norm_lt_one ?_⟩
  rwa [norm_smul, ContinuousLinearMap.adjoint.norm_map, ← norm_smul]

/-- Algebraic transpose equivalence of Remark `rem:discrete_exact`: when $I - \frac{\Delta t}{2} G$
is invertible and $(I - \frac{\Delta t}{2} G)\Phi = I + \frac{\Delta t}{2} G$,
$p_n = \Phi^\top p_{n+1}$ is equivalent to the backward midpoint adjoint step
`eq:adjoint_midpoint_impl`. -/
theorem adjoint_eq_iff_midpoint_adjoint {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {G Φ : E →L[ℝ] E} {Δt : ℝ} (hunit : IsUnit (1 - (Δt / 2) • G))
    (hΦ : (1 - (Δt / 2) • G).comp Φ = 1 + (Δt / 2) • G) (p_curr p_next : E) :
    (p_curr = Φ.adjoint p_next ↔
      (1 - (Δt / 2) • G.adjoint) p_curr = (1 + (Δt / 2) • G.adjoint) p_next) ∧
    ((1 - (Δt / 2) • G.adjoint) p_curr = (1 + (Δt / 2) • G.adjoint) p_next ↔
      p_curr = p_next + Δt • G.adjoint ((1 / 2 : ℝ) • (p_curr + p_next))) := by
  set a : ℝ := Δt / 2
  have hA_adj : (1 - a • G).adjoint = 1 - a • G.adjoint := by
    simp [map_sub, map_smul, adjoint_one_eq]
  have hB_adj : (1 + a • G).adjoint = 1 + a • G.adjoint := by
    simp [map_add, map_smul, adjoint_one_eq]
  have hA_adj_Φ : (1 - a • G.adjoint) * Φ.adjoint = 1 + a • G.adjoint := by
    rw [← hA_adj, ← hB_adj, ContinuousLinearMap.mul_def, ← ContinuousLinearMap.adjoint_comp,
      ← ContinuousLinearMap.mul_def, cayley_right_mul hunit hΦ]
  obtain ⟨v, hv⟩ := hA_adj ▸ adjoint_isUnit hunit
  constructor
  · constructor
    · intro hp; rw [hp]; exact DFunLike.congr_fun hA_adj_Φ p_next
    · intro hlin
      have hv_eq : (v : E →L[ℝ] E) p_curr = (v : E →L[ℝ] E) (Φ.adjoint p_next) := by
        rw [hv, hlin]; exact (DFunLike.congr_fun hA_adj_Φ p_next).symm
      calc p_curr = ((v⁻¹ : _ˣ) * v : E →L[ℝ] E) p_curr := by rw [Units.inv_mul]; rfl
        _ = (v⁻¹ : _ˣ).1 ((v : E →L[ℝ] E) p_curr) := rfl
        _ = (v⁻¹ : _ˣ).1 ((v : E →L[ℝ] E) (Φ.adjoint p_next)) := by rw [hv_eq]
        _ = Φ.adjoint p_next := by
          change ((v⁻¹ : _ˣ) * v : E →L[ℝ] E) _ = _; rw [Units.inv_mul]; rfl
  · simp only [sub_apply, add_apply, smul_apply, one_apply_eq_self, map_smul, map_add,
      smul_smul, show Δt * (1 / 2 : ℝ) = a by simp only [a]; ring, smul_add]
    constructor <;> intro h
    · rw [sub_eq_iff_eq_add] at h; nth_rw 1 [h]; abel
    · nth_rw 1 [h]; abel

/-- Analytic discrete gradient exactness (Remark `rem:discrete_exact`): for any differentiable
multi-step trajectory $u \mapsto X(u)$ solving `eq:midpoint_marker` near $u$ with fixed initial
markers and any discrete adjoint $p$ solving `IsDiscreteAdjoint`,
$D J_h(u)[\delta u] = \sum_{n,k} \frac{\partial J_h}{\partial u_{k,n}} \delta u_{n,k}$. -/
theorem hasFDerivAt_discreteCost {N M m : ℕ} {h : Fin N → R2 → ℝ} {Δt ε : ℝ} {γ : Fin N → ℝ}
    {X : (Fin M → Fin N → ℝ) → Fin (M + 1) → Fin (m + 1) → R2} {X₀ : Fin (m + 1) → R2}
    {u : Fin M → Fin N → ℝ} {p : Fin (M + 1) → Fin (m + 1) → R2} (hε : 0 < ε)
    (hh : ∀ (n : Fin M) (j : Fin (m + 1)) (k : Fin N),
      ContDiffAt ℝ 2 (h k) ((1 / 2 : ℝ) • (X u n.castSucc j + X u n.succ j)))
    (hX_diff : ∀ (n : Fin (M + 1)) (j : Fin (m + 1)), DifferentiableAt ℝ (fun u' ↦ X u' n j) u)
    (hX_init : ∀ᶠ u' in 𝓝 u, ∀ j : Fin (m + 1), X u' 0 j = X₀ j)
    (hX_step : ∀ᶠ u' in 𝓝 u, ∀ (n : Fin M) (j : Fin (m + 1)),
      IsMidpointStep (discreteVelocity h (u' n)) Δt (X u' n.castSucc j) (X u' n.succ j))
    (hp : IsDiscreteAdjoint h Δt ε (X u) u p) :
    HasFDerivAt (fun u' ↦ discreteCost Δt ε γ (X u' (Fin.last M)) u')
      (∑ n : Fin M, ∑ k : Fin N, discreteGrad h Δt γ (X u) p u k n • controlCoordProj n k) u := by
  have hlen : HasFDerivAt (fun u' ↦ -polylineLength ε (X u' (Fin.last M)))
      ((∑ j : Fin (m + 1), (innerSL ℝ (terminalAdjoint ε (X u (Fin.last M)) j)).comp
        (ContinuousLinearMap.proj (R := ℝ) j)).comp
        (ContinuousLinearMap.pi fun j ↦ fderiv ℝ (fun u' ↦ X u' (Fin.last M) j) u)) u := by
    have hX_last : HasFDerivAt (fun u' ↦ X u' (Fin.last M))
        (ContinuousLinearMap.pi fun j ↦ fderiv ℝ (fun u' ↦ X u' (Fin.last M) j) u) u :=
      hasFDerivAt_pi.mpr fun j ↦ (hX_diff (Fin.last M) j).hasFDerivAt
    exact (hasFDerivAt_neg_polylineLength hε (X u (Fin.last M))).comp u hX_last
  have hpen : HasFDerivAt
      (fun u' : Fin M → Fin N → ℝ ↦ (Δt / 2) * ∑ n : Fin M, ∑ k : Fin N, γ k * (u' n k) ^ 2)
      (∑ n : Fin M, ∑ k : Fin N, (γ k * Δt * u n k) • controlCoordProj n k) u := by
    have hterm : ∀ (n : Fin M) (k : Fin N),
        HasFDerivAt (fun u' : Fin M → Fin N → ℝ ↦ γ k * (u' n k) ^ 2)
          ((2 * γ k * u n k) • controlCoordProj n k) u := fun n k ↦ by
      have h1 := ((hasDerivAt_pow 2 (u n k)).comp_hasFDerivAt u
        (controlCoordProj n k).hasFDerivAt).const_mul (γ k)
      exact (h1.congr_fderiv (by ext δu; simp; ring)).congr_of_eventuallyEq
        (Eventually.of_forall fun u' ↦ by simp)
    refine ((HasFDerivAt.fun_sum fun n _ ↦
      HasFDerivAt.fun_sum fun k _ ↦ hterm n k).const_mul (Δt / 2)).congr_fderiv ?_
    ext δu
    simp only [smul_apply, sum_apply, controlCoordProj_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hfun : (fun u' ↦ discreteCost Δt ε γ (X u' (Fin.last M)) u') =
      fun u' ↦ -polylineLength ε (X u' (Fin.last M)) +
        (Δt / 2) * ∑ n : Fin M, ∑ k : Fin N, γ k * (u' n k) ^ 2 :=
    funext fun u' ↦ discreteCost_def Δt ε γ (X u' (Fin.last M)) u'
  rw [hfun]
  refine (hlen.add hpen).congr_fderiv ?_
  ext δu
  set δX : Fin (M + 1) → Fin (m + 1) → R2 := fun n j ↦ fderiv ℝ (fun u' ↦ X u' n j) u δu
  have hδX0 : ∀ j : Fin (m + 1), δX 0 j = 0 := by
    intro j
    have hd : HasFDerivAt (fun u' ↦ X u' 0 j) (0 : (Fin M → Fin N → ℝ) →L[ℝ] R2) u :=
      (hasFDerivAt_const (X₀ j) u).congr_of_eventuallyEq (hX_init.mono fun u' hu' ↦ hu' j)
    change fderiv ℝ (fun u' ↦ X u' 0 j) u δu = 0
    rw [hd.fderiv]; rfl
  have hδX_step : ∀ (n : Fin M) (j : Fin (m + 1)),
      δX n.succ j = δX n.castSucc j +
        Δt • (discreteVelJacobian h (u n) ((1 / 2 : ℝ) • (X u n.castSucc j + X u n.succ j))
            ((1 / 2 : ℝ) • (δX n.castSucc j + δX n.succ j)) +
          discreteVelocity h (δu n)
            ((1 / 2 : ℝ) • (X u n.castSucc j + X u n.succ j))) := fun n j ↦ by
    have hd1 := (hX_diff n.castSucc j).hasFDerivAt
    have hd2 := (hX_diff n.succ j).hasFDerivAt
    have hmid_d := ((hd1.add hd2).const_smul (1 / 2 : ℝ)).prodMk
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin M ↦ Fin N → ℝ) n).hasFDerivAt
    have hrhs_d := hd1.add
      (((hasFDerivAt_discreteVelocity_prod (u n) (hh n j)).comp u hmid_d).const_smul Δt)
    have hev : (fun u' ↦ X u' n.succ j) =ᶠ[𝓝 u] fun u' ↦ X u' n.castSucc j +
        Δt • discreteVelocity h (u' n) ((1 / 2 : ℝ) • (X u' n.castSucc j + X u' n.succ j)) :=
      hX_step.mono fun u' hu' ↦ hu' n j
    simpa [δX, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply] using
      DFunLike.congr_fun (hd2.unique (hrhs_d.congr_of_eventuallyEq hev)) δu
  have htelescope : ∀ j : Fin (m + 1),
      ⟪p (Fin.last M) j, δX (Fin.last M) j⟫_ℝ = ∑ n : Fin M, Δt * ∑ k : Fin N,
        ⟪(1 / 2 : ℝ) • (p n.castSucc j + p n.succ j),
          streamVelocity (h k) ((1 / 2 : ℝ) • (X u n.castSucc j + X u n.succ j))⟫_ℝ * δu n k := by
    intro j
    have hstep_inner : ∀ n : Fin M,
        ⟪p n.succ j, δX n.succ j⟫_ℝ - ⟪p n.castSucc j, δX n.castSucc j⟫_ℝ =
          Δt * ∑ k : Fin N, ⟪(1 / 2 : ℝ) • (p n.castSucc j + p n.succ j),
            streamVelocity (h k) ((1 / 2 : ℝ) • (X u n.castSucc j + X u n.succ j))⟫_ℝ * δu n k := by
      intro n
      set mnj := (1 / 2 : ℝ) • (X u n.castSucc j + X u n.succ j)
      set Gnj := discreteVelJacobian h (u n) mnj
      set pmid := (1 / 2 : ℝ) • (p n.castSucc j + p n.succ j)
      set dmid := (1 / 2 : ℝ) • (δX n.castSucc j + δX n.succ j)
      have hpol : ⟪p n.succ j, δX n.succ j⟫_ℝ - ⟪p n.castSucc j, δX n.castSucc j⟫_ℝ =
          ⟪pmid, δX n.succ j - δX n.castSucc j⟫_ℝ - ⟪p n.castSucc j - p n.succ j, dmid⟫_ℝ := by
        simp only [pmid, dmid, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
          inner_sub_left, inner_sub_right, RCLike.conj_to_real]; ring
      have h1 : ⟪pmid, Δt • (Gnj dmid + discreteVelocity h (δu n) mnj)⟫_ℝ =
          Δt * (⟪pmid, Gnj dmid⟫_ℝ + ⟪pmid, discreteVelocity h (δu n) mnj⟫_ℝ) := by
        rw [inner_smul_right, inner_add_right]
      have h2 : ⟪Δt • Gnj.adjoint pmid, dmid⟫_ℝ = Δt * ⟪pmid, Gnj dmid⟫_ℝ := by
        rw [inner_smul_left, RCLike.conj_to_real, ContinuousLinearMap.adjoint_inner_left]
      rw [hpol, show δX n.succ j - δX n.castSucc j = Δt • (Gnj dmid + discreteVelocity h (δu n) mnj)
          by rw [hδX_step n j]; abel,
        show p n.castSucc j - p n.succ j = Δt • Gnj.adjoint pmid by rw [hp.2 n j]; abel,
        h1, h2, mul_add, add_sub_cancel_left]
      congr 1; rw [discreteVelocity_def, inner_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [inner_smul_right, mul_comm]
    have hsum_tel :
        (∑ n : Fin M, (⟪p n.succ j, δX n.succ j⟫_ℝ - ⟪p n.castSucc j, δX n.castSucc j⟫_ℝ)) =
        ⟪p (Fin.last M) j, δX (Fin.last M) j⟫_ℝ - ⟪p 0 j, δX 0 j⟫_ℝ := by
      have haux : ∀ k (hk : k ≤ M),
          (∑ i : Fin k, (⟪p ⟨i.val + 1, by omega⟩ j, δX ⟨i.val + 1, by omega⟩ j⟫_ℝ -
            ⟪p ⟨i.val, by omega⟩ j, δX ⟨i.val, by omega⟩ j⟫_ℝ)) =
            ⟪p ⟨k, by omega⟩ j, δX ⟨k, by omega⟩ j⟫_ℝ - ⟪p 0 j, δX 0 j⟫_ℝ := by
        intro k; induction k with
        | zero => intro _; simp
        | succ r ih =>
          intro hr
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last]
          rw [ih (by omega)]; ring
      exact haux M le_rfl
    rw [← sub_zero ⟪p (Fin.last M) j, δX (Fin.last M) j⟫_ℝ, ← inner_zero_right (p 0 j),
      ← hδX0 j, ← hsum_tel]
    exact Finset.sum_congr rfl fun n _ ↦ hstep_inner n
  simp only [add_apply, ContinuousLinearMap.comp_apply, sum_apply, smul_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.pi_apply, innerSL_apply_apply,
    controlCoordProj_apply, smul_eq_mul, discreteGrad_def]
  have hterm_eq : (∑ j : Fin (m + 1), ⟪terminalAdjoint ε (X u (Fin.last M)) j,
      fderiv ℝ (fun u' ↦ X u' (Fin.last M) j) u δu⟫_ℝ) =
      ∑ n : Fin M, ∑ k : Fin N, (Δt * ∑ j : Fin (m + 1),
        ⟪(1 / 2 : ℝ) • (p n.castSucc j + p n.succ j),
          streamVelocity (h k) ((1 / 2 : ℝ) • (X u n.castSucc j + X u n.succ j))⟫_ℝ) * δu n k := by
    have h1 : (∑ j : Fin (m + 1), ⟪terminalAdjoint ε (X u (Fin.last M)) j,
        fderiv ℝ (fun u' ↦ X u' (Fin.last M) j) u δu⟫_ℝ) =
        ∑ j : Fin (m + 1), ∑ n : Fin M, Δt * ∑ k : Fin N,
          ⟪(1 / 2 : ℝ) • (p n.castSucc j + p n.succ j),
            streamVelocity (h k) ((1 / 2 : ℝ) • (X u n.castSucc j + X u n.succ j))⟫_ℝ * δu n k :=
      Finset.sum_congr rfl fun j _ ↦ by rw [← hp.1 j]; exact htelescope j
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hterm_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Differentiability of the contraction-defined multi-step implicit midpoint trajectory. -/
theorem hasFDerivAt_midpointTrajectory {N M : ℕ} {h : Fin N → R2 → ℝ} {L : Fin N → ℝ} {Δt : ℝ}
    (hh : ∀ k : Fin N, ContDiff ℝ 2 (h k)) (hL0 : ∀ k : Fin N, 0 ≤ L k)
    (hLip : ∀ k : Fin N, ∀ x y : R2,
      ‖streamVelocity (h k) x - streamVelocity (h k) y‖ ≤ L k * ‖x - y‖)
    {u : Fin M → Fin N → ℝ}
    (hsmall : ∀ n : Fin M, |Δt| / 2 * (∑ k : Fin N, |u n k| * L k) < 1)
    (x₀ : R2) (n : Fin (M + 1)) :
    DifferentiableAt ℝ (fun u' ↦ midpointTrajectory h Δt u' x₀ n) u := by
  by_cases hΔ : Δt = 0
  · subst hΔ
    have hconst : ∀ (u' : Fin M → Fin N → ℝ) (k : Fin (M + 1)),
        midpointTrajectory h 0 u' x₀ k = x₀ := by
      intro u' k; cases k with | mk r hr =>
        induction r with
        | zero => exact midpointTrajectory_zero h 0 u' x₀
        | succ r ih =>
          set n₀ : Fin M := ⟨r, Nat.lt_of_succ_lt_succ hr⟩
          rw [show (⟨r + 1, hr⟩ : Fin (M + 1)) = n₀.succ from rfl, midpointTrajectory_succ,
            show midpointTrajectory h 0 u' x₀ n₀.castSucc = x₀ from ih (Nat.lt_of_succ_lt hr)]
          have hu0 : ∃! y, IsMidpointStep (discreteVelocity h (u' n₀)) 0 x₀ y :=
            ⟨x₀, by simp [isMidpointStep_def], fun y hy ↦ by simpa [isMidpointStep_def] using hy⟩
          exact (eq_midpointStep_of_isMidpointStep hu0 (by simp [isMidpointStep_def])).symm
    rw [show (fun u' ↦ midpointTrajectory h 0 u' x₀ n) = fun _ ↦ x₀ from
      funext fun u' ↦ hconst u' n]
    exact differentiableAt_const x₀
  · have hΔpos : 0 < |Δt| / 2 := by positivity
    cases n with | mk r hr =>
      induction r with
      | zero =>
        rw [show (fun u' ↦ midpointTrajectory h Δt u' x₀ ⟨0, hr⟩) = fun _ ↦ x₀ from
          funext fun u' ↦ midpointTrajectory_zero h Δt u' x₀]
        exact differentiableAt_const x₀
      | succ r ih =>
        set n₀ : Fin M := ⟨r, Nat.lt_of_succ_lt_succ hr⟩
        have hprev : DifferentiableAt ℝ (fun u' ↦ midpointTrajectory h Δt u' x₀ n₀.castSucc) u :=
          ih (Nat.lt_of_succ_lt hr)
        have hLu0 : 0 ≤ ∑ k : Fin N, |u n₀ k| * L k :=
          Finset.sum_nonneg fun k _ ↦ mul_nonneg (abs_nonneg _) (hL0 k)
        set q : ℝ := (|Δt| / 2 * (∑ k : Fin N, |u n₀ k| * L k) + 1) / 2
        have hq_lt : q < 1 := by dsimp only [q]; linarith [hsmall n₀]
        have hLu_lt : |Δt| / 2 * (∑ k : Fin N, |u n₀ k| * L k) < q := by
          dsimp only [q]; linarith [hsmall n₀]
        have hq0 : 0 < q := by dsimp only [q]; positivity
        set L' : ℝ := q / (|Δt| / 2)
        have hsmall' : |Δt| / 2 * L' < 1 := by
          dsimp only [L']; rw [mul_div_cancel₀ _ hΔpos.ne']; exact hq_lt
        have hLip_ev : ∀ᶠ v : Fin N → ℝ in 𝓝 (u n₀),
            ∀ x y : R2, ‖discreteVelocity h v x - discreteVelocity h v y‖ ≤ L' * ‖x - y‖ := by
          have hcont : Continuous (fun v : Fin N → ℝ ↦ |Δt| / 2 * ∑ k : Fin N, |v k| * L k) := by
            fun_prop
          filter_upwards [(hcont.continuousAt (x := u n₀)).eventually (gt_mem_nhds hLu_lt)]
            with v hv x y
          have hle : ∑ k : Fin N, |v k| * L k ≤ L' := by
            dsimp only [L']; rw [le_div_iff₀ hΔpos]; linarith
          exact (lipschitz_discreteVelocity hLip v x y).trans
            (mul_le_mul_of_nonneg_right hle (norm_nonneg _))
        have hstep_d := (hasFDerivAt_midpointStep_prod
          (F := fun y v ↦ discreteVelocity h v y)
          (x₀ := midpointTrajectory h Δt u x₀ n₀.castSucc)
          (div_nonneg hq0.le hΔpos.le) hsmall' hLip_ev
          (hasFDerivAt_discreteVelocity_prod (u n₀) (fun k ↦ (hh k).contDiffAt))).2.differentiableAt
        have heq : (fun u' ↦ midpointTrajectory h Δt u' x₀ ⟨r + 1, hr⟩) =
            (fun z : R2 × (Fin N → ℝ) ↦ midpointStep (discreteVelocity h z.2) Δt z.1) ∘
            (fun u' ↦ (midpointTrajectory h Δt u' x₀ n₀.castSucc, u' n₀)) :=
          funext fun u' ↦ midpointTrajectory_succ h Δt u' x₀ n₀
        rw [heq]
        exact hstep_d.comp u (hprev.prodMk
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin M ↦ Fin N → ℝ) n₀).differentiableAt)

/-- Exact discrete gradient formula (Remark `rem:discrete_exact`) for the implicit midpoint
marker trajectory and backward recursive `discreteAdjoint` under global $C^2$ and Lipschitz basis
velocities and the step-size contraction bound. -/
theorem hasFDerivAt_discreteCost_midpointTrajectory {N M m : ℕ}
    {h : Fin N → R2 → ℝ} {L : Fin N → ℝ} {Δt ε : ℝ} {γ : Fin N → ℝ} (hε : 0 < ε)
    (hh : ∀ k : Fin N, ContDiff ℝ 2 (h k)) (hL0 : ∀ k : Fin N, 0 ≤ L k)
    (hLip : ∀ k : Fin N, ∀ x y : R2,
      ‖streamVelocity (h k) x - streamVelocity (h k) y‖ ≤ L k * ‖x - y‖)
    (X₀ : Fin (m + 1) → R2) {u : Fin M → Fin N → ℝ}
    (hsmall : ∀ n : Fin M, |Δt| / 2 * (∑ k : Fin N, |u n k| * L k) < 1) :
    let X := midpointMarkerTrajectory h Δt u X₀
    let p := discreteAdjoint h Δt ε X u
    HasFDerivAt
      (fun u' ↦ discreteCost Δt ε γ (midpointMarkerTrajectory h Δt u' X₀ (Fin.last M)) u')
      (∑ n : Fin M, ∑ k : Fin N, discreteGrad h Δt γ X p u k n • controlCoordProj n k) u := by
  have hstep_ev : ∀ᶠ u' in 𝓝 u, ∀ (n : Fin M) (j : Fin (m + 1)),
      IsMidpointStep (discreteVelocity h (u' n)) Δt
        (midpointMarkerTrajectory h Δt u' X₀ n.castSucc j)
        (midpointMarkerTrajectory h Δt u' X₀ n.succ j) := by
    have hall : ∀ᶠ u' in 𝓝 u, ∀ n : Fin M, |Δt| / 2 * (∑ k : Fin N, |u' n k| * L k) < 1 :=
      eventually_all.mpr fun n ↦ by
        have hcont : Continuous (fun u' : Fin M → Fin N → ℝ ↦
            |Δt| / 2 * ∑ k : Fin N, |u' n k| * L k) := by fun_prop
        exact (hcont.continuousAt (x := u)).eventually (gt_mem_nhds (hsmall n))
    filter_upwards [hall] with u' hu' n j
    rw [midpointMarkerTrajectory_def, midpointMarkerTrajectory_def, midpointTrajectory_succ]
    have hLu0 : 0 ≤ ∑ k : Fin N, |u' n k| * L k :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (abs_nonneg _) (hL0 k)
    exact isMidpointStep_midpointStep
      (existsUnique_isMidpointStep hLu0 (lipschitz_discreteVelocity hLip (u' n)) (hu' n) _)
  have hp : IsDiscreteAdjoint h Δt ε (midpointMarkerTrajectory h Δt u X₀) u
      (discreteAdjoint h Δt ε (midpointMarkerTrajectory h Δt u X₀) u) := by
    refine isDiscreteAdjoint_discreteAdjoint h Δt ε _ u fun n j ↦ ?_
    have hLu0 : 0 ≤ ∑ k : Fin N, |u n k| * L k :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (abs_nonneg _) (hL0 k)
    have hG_norm : ‖discreteVelJacobian h (u n)
        ((1 / 2 : ℝ) • (midpointMarkerTrajectory h Δt u X₀ n.castSucc j +
          midpointMarkerTrajectory h Δt u X₀ n.succ j))‖ ≤ ∑ k : Fin N, |u n k| * L k :=
      opNorm_le_of_hasFDerivAt_lipschitz hLu0 (lipschitz_discreteVelocity hLip (u n))
        (hasFDerivAt_discreteVelocity (u n) fun k ↦ (hh k).contDiffAt)
    have hnorm : ‖(Δt / 2) • discreteVelJacobian h (u n)
        ((1 / 2 : ℝ) • (midpointMarkerTrajectory h Δt u X₀ n.castSucc j +
          midpointMarkerTrajectory h Δt u X₀ n.succ j))‖ < 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_two]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hG_norm (by positivity)) (hsmall n)
    exact (isUnit_one_sub_smul_adjoint hnorm).2
  exact hasFDerivAt_discreteCost (X₀ := X₀) hε (fun _ _ k ↦ (hh k).contDiffAt)
    (fun n j ↦ hasFDerivAt_midpointTrajectory hh hL0 hLip hsmall (X₀ j) n)
    (Eventually.of_forall fun u' j ↦ midpointTrajectory_zero h Δt u' (X₀ j)) hstep_ev hp

end PolylineAndAdjoint

end Papers.arxiv_2605_04688
