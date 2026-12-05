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

public import Mathlib.Geometry.Manifold.Diffeomorph
public import Papers.arxiv_2604_09252.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Unified Control-Theoretic PID Saddle-Point Framework

This module formalizes the integral-state reduction, the unified PID saddle-point framework, the
proportional coordinate diffeomorphism (together with a concrete $C^2 \setminus C^3$ regularity
counterexample), the classical special-case vector fields, and the high-derivative-gain
singular-perturbation null-space projector limit from Section 4.1 of Veronica Centorrino, Rawan
Hoteit, Efe C. Balta, and John Lygeros, *"A Unified Control-Theoretic Framework for Saddle-Point
Dynamics in Constrained Optimization"* (`arXiv:2604.09252v2`).

Specifically, building on `Papers.arxiv_2604_09252.Defs`, we establish:

1. **Integral-state reduction**: introducing the internal integral state
   $\xi(t) = \xi_0 + k_i \int_0^t h(x(\tau))\,d\tau$ and PID multiplier law
   $\lambda(t) = \xi(t) + k_p h(x(t)) + k_d J_h(x(t)) \dot{x}(t)$ yields $\dot{\xi}(t) =
   k_i h(x(t))$ and transforms the open-loop primal-dual plant into the closed-loop PID
   saddle-point flow (PID-SPF) governed by the state-dependent metric
   $M(x) = I_n + k_d J_h(x)^\top J_h(x)$.
2. **Equilibrium coincidence**: for any $k_i \neq 0$, the equilibria of PID-CMO, the equilibria of
   PID-SPF, and the first-order stationary points of the equality-constrained problem coincide.
3. **Proportional coordinate diffeomorphism and PI conjugacy**: the transformation
   $T(x, \lambda) = (x, \lambda - k_p h(x))$ has nonsingular Fréchet derivative whenever $h$ is
   differentiable, upgrades to a global $C^r$ diffeomorphism for $h \in C^r$ (including $r = 1$,
   $r = 2$, and $r = \infty$), conjugates PI-CMO trajectories to PI-SPF trajectories at $k_d = 0$,
   and is sharp in regularity as witnessed by `Papers.arxiv_2604_09252.c2NonSmoothProblem`
   (refuting $C^3$ and $C^\infty$ regularity when $h \in C^2 \setminus C^3$).
4. **Riemannian saddle-point flow representation and metric regularity**: for $k_d \ge 0$ (and in
   particular $k_d > 0$), PID-SPF trajectories coincide with trajectories of the explicit
   Riemannian saddle-point vector field $(-M(x)^{-1} \nabla_x L_{\mathrm{aug}}(x, \xi),\,
   k_i \nabla_\xi L_{\mathrm{aug}}(x, \xi))$; moreover, $h \in C^2$ implies $M \in C^1$.
5. **Special-case flows and singular-perturbation projector limit**: specializing $(k_p, k_d)$
   recovers the Arrow–Hurwicz–Uzawa and augmented Lagrangian primal-dual vector fields, and for a
   full-row-rank matrix $A$ ($A A^\top \succ 0$), the Woodbury identity yields
   $(I_n + k_d A^\top A)^{-1} \to I_n - A^\top (A A^\top)^{-1} A$ as $k_d \to \infty$.

## Main declarations

- `EqConstrainedProblem.openLoopPrimalRHS_eq_iff_pidMetric_eq_pidSPFPrimalForce`,
  `Papers.arxiv_2604_09252.EqConstrainedProblem.hasDerivAt_integralState`,
  `Papers.arxiv_2604_09252.EqConstrainedProblem.forall_openLoopPrimalRHS_eq_iff_pidMetric_eq`,
  `Papers.arxiv_2604_09252.EqConstrainedProblem.isOpenLoopTrajectory_iff_isPIDSPFTrajectory`,
  `EqConstrainedProblem.isOpenLoopTrajectory_pidController_iff_isPIDSPFTrajectory`.
- `Papers.arxiv_2604_09252.EqConstrainedProblem.isPIDSPFEquilibrium_iff_isStationaryPoint`,
  `Papers.arxiv_2604_09252.EqConstrainedProblem.isPIDCMOEquilibrium_iff_isStationaryPoint`,
  `Papers.arxiv_2604_09252.EqConstrainedProblem.isPIDCMOEquilibrium_iff_isPIDSPFEquilibrium`.
- `Papers.arxiv_2604_09252.pidCoordTransform`, `Papers.arxiv_2604_09252.pidCoordEquiv`,
  `Papers.arxiv_2604_09252.hasFDerivAt_pidCoordTransform`,
  `Papers.arxiv_2604_09252.fderiv_pidCoordTransform_apply`,
  `Papers.arxiv_2604_09252.bijective_fderiv_pidCoordTransform`,
  `Papers.arxiv_2604_09252.pidCoordDiffeomorph`,
  `Papers.arxiv_2604_09252.pidCoordDiffeomorphTwo`,
  `Papers.arxiv_2604_09252.pidCoordDiffeomorphOne`,
  `Papers.arxiv_2604_09252.pidCoordDiffeomorphSmooth`,
  `Papers.arxiv_2604_09252.c2NonSmoothProblem`,
  `Papers.arxiv_2604_09252.c2NonSmoothProblem_counterexample`,
  `Papers.arxiv_2604_09252.EqConstrainedProblem.isPIDCMOTrajectory_zero_kd_iff_isPIDSPFTrajectory`.
- `Papers.arxiv_2604_09252.EqConstrainedProblem.isPIDSPFTrajectory_iff_riemannianSaddle`,
  `Papers.arxiv_2604_09252.EqConstrainedProblem.isPIDSPFTrajectory_iff_riemannianSaddle_of_pos`,
  `Papers.arxiv_2604_09252.contDiff_one_pidMetric`,
  `Papers.arxiv_2604_09252.EqConstrainedProblem.unified_pid_framework`.
- `Papers.arxiv_2604_09252.EqConstrainedProblem.riemannianSaddleVectorField_arrowHurwiczUzawa`,
  `Papers.arxiv_2604_09252.EqConstrainedProblem.riemannianSaddleVectorField_augLagrangian`,
  `Papers.arxiv_2604_09252.nullSpaceProjector`,
  `Papers.arxiv_2604_09252.isSymm_nullSpaceProjector`,
  `Papers.arxiv_2604_09252.nullSpaceProjector_mul_self`,
  `Papers.arxiv_2604_09252.mul_nullSpaceProjector`,
  `Papers.arxiv_2604_09252.posSemidef_nullSpaceProjector`,
  `Papers.arxiv_2604_09252.inv_one_add_smul_transpose_mul`,
  `Papers.arxiv_2604_09252.tendsto_inv_one_add_smul_transpose_mul_atTop`.

## Source correspondence

- `\label{eq:controller_general}`, `\label{eq:closed_loop_metric}`:
  `Papers.arxiv_2604_09252.EqConstrainedProblem.hasDerivAt_integralState`,
  `Papers.arxiv_2604_09252.EqConstrainedProblem.forall_openLoopPrimalRHS_eq_iff_pidMetric_eq`,
  `Papers.arxiv_2604_09252.EqConstrainedProblem.isOpenLoopTrajectory_iff_isPIDSPFTrajectory`,
  `EqConstrainedProblem.isOpenLoopTrajectory_pidController_iff_isPIDSPFTrajectory`.
- `\label{thm:unified_pid_framework}`:
  `Papers.arxiv_2604_09252.EqConstrainedProblem.unified_pid_framework`.
  - `\label{thm_unified:item1}`:
    `Papers.arxiv_2604_09252.EqConstrainedProblem.isPIDCMOEquilibrium_iff_isPIDSPFEquilibrium`,
    `Papers.arxiv_2604_09252.EqConstrainedProblem.isPIDSPFEquilibrium_iff_isStationaryPoint`,
    `Papers.arxiv_2604_09252.EqConstrainedProblem.isPIDCMOEquilibrium_iff_isStationaryPoint`.
  - `\label{thm_unified:item2}`, `\label{eq:diffeo}`:
    `Papers.arxiv_2604_09252.pidCoordTransform`, `Papers.arxiv_2604_09252.pidCoordEquiv`,
    `Papers.arxiv_2604_09252.bijective_fderiv_pidCoordTransform`,
    `Papers.arxiv_2604_09252.pidCoordDiffeomorph`,
    `Papers.arxiv_2604_09252.pidCoordDiffeomorphTwo`,
    `Papers.arxiv_2604_09252.pidCoordDiffeomorphOne`,
    `Papers.arxiv_2604_09252.pidCoordDiffeomorphSmooth`,
    `Papers.arxiv_2604_09252.c2NonSmoothProblem`,
    `Papers.arxiv_2604_09252.c2NonSmoothProblem_counterexample`,
    `EqConstrainedProblem.isPIDCMOTrajectory_zero_kd_iff_isPIDSPFTrajectory`.
  - `\label{thm_unified:item3}`, `\label{eq:riemannian_saddle_explicit}`:
    `Papers.arxiv_2604_09252.EqConstrainedProblem.isPIDSPFTrajectory_iff_riemannianSaddle`,
    `Papers.arxiv_2604_09252.EqConstrainedProblem.isPIDSPFTrajectory_iff_riemannianSaddle_of_pos`,
    `Papers.arxiv_2604_09252.contDiff_one_pidMetric`.
- `\label{tab:pid_special_cases}`:
  `Papers.arxiv_2604_09252.EqConstrainedProblem.riemannianSaddleVectorField_arrowHurwiczUzawa`,
  `Papers.arxiv_2604_09252.EqConstrainedProblem.riemannianSaddleVectorField_augLagrangian`,
  `Papers.arxiv_2604_09252.nullSpaceProjector`,
  `Papers.arxiv_2604_09252.inv_one_add_smul_transpose_mul`,
  `Papers.arxiv_2604_09252.tendsto_inv_one_add_smul_transpose_mul_atTop`.
-/

public section

noncomputable section

open Filter InnerProductSpace Set
open scoped ContDiff Gradient InnerProductSpace Manifold Matrix Matrix.Norms.Elementwise
  MatrixOrder Topology

namespace Papers.arxiv_2604_09252

/-! ### Integral-State Reduction from Open-Loop PID Control to PID-SPF -/

namespace EqConstrainedProblem

section IntegralStateReduction

variable {n m : ℕ} (P : EqConstrainedProblem n m)

/-- Pointwise algebraic equivalence between the open-loop primal equation under multiplier
$\lambda = \xi + k_p h(x) + k_d J_h(x) v$ and the metric-weighted PID-SPF primal equation
$M(x) v = -\nabla f(x) - J_h(x)^\top \xi - k_p J_h(x)^\top h(x)$. -/
theorem openLoopPrimalRHS_eq_iff_pidMetric_eq_pidSPFPrimalForce
    (kp kd : ℝ) (x v : EuclideanSpace ℝ (Fin n)) (xi : EuclideanSpace ℝ (Fin m)) :
    P.openLoopPrimalRHS x (xi + kp • P.h x + kd • (jacobian P.h x).toEuclideanLin v) = v ↔
      (pidMetric P.h kd x).toEuclideanLin v = P.pidSPFPrimalForce kp x xi := by
  have hM : (pidMetric P.h kd x).toEuclideanLin v =
      v + kd • (jacobian P.h x)ᵀ.toEuclideanLin ((jacobian P.h x).toEuclideanLin v) := by
    ext i; simp [pidMetric_def, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  rw [P.openLoopPrimalRHS_apply, P.pidSPFPrimalForce_apply, hM, map_add, map_add, map_smul,
    map_smul]
  constructor <;> intro h
  · calc
      v + kd • (jacobian P.h x)ᵀ.toEuclideanLin ((jacobian P.h x).toEuclideanLin v) =
          (-gradient P.f x - ((jacobian P.h x)ᵀ.toEuclideanLin xi +
            kp • (jacobian P.h x)ᵀ.toEuclideanLin (P.h x) +
            kd • (jacobian P.h x)ᵀ.toEuclideanLin ((jacobian P.h x).toEuclideanLin v))) +
          kd • (jacobian P.h x)ᵀ.toEuclideanLin ((jacobian P.h x).toEuclideanLin v) := by rw [h]
      _ = -gradient P.f x - (jacobian P.h x)ᵀ.toEuclideanLin xi -
            kp • (jacobian P.h x)ᵀ.toEuclideanLin (P.h x) := by abel
  · calc
      -gradient P.f x - ((jacobian P.h x)ᵀ.toEuclideanLin xi +
          kp • (jacobian P.h x)ᵀ.toEuclideanLin (P.h x) +
          kd • (jacobian P.h x)ᵀ.toEuclideanLin ((jacobian P.h x).toEuclideanLin v)) =
          (v + kd • (jacobian P.h x)ᵀ.toEuclideanLin ((jacobian P.h x).toEuclideanLin v)) -
            kd • (jacobian P.h x)ᵀ.toEuclideanLin ((jacobian P.h x).toEuclideanLin v) := by
        rw [h]; abel
      _ = v := add_sub_cancel_right _ _

/-- Fundamental theorem of calculus for the internal integral state
$\xi(t) = \xi_0 + k_i \int_0^t h(x(\tau))\,d\tau$: when $\tau \mapsto h(x(\tau))$ is continuous,
$\dot{\xi}(t) = k_i h(x(t))$ for all $t \in \mathbb{R}$. -/
theorem hasDerivAt_integralState {ki : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    {xi : ℝ → EuclideanSpace ℝ (Fin m)} {xi₀ : EuclideanSpace ℝ (Fin m)}
    (hc : Continuous (fun τ ↦ P.h (x τ)))
    (hxi : ∀ t, xi t = xi₀ + ki • ∫ τ in (0 : ℝ)..t, P.h (x τ)) :
    ∀ t, HasDerivAt xi (ki • P.h (x t)) t := by
  intro t
  have hint : HasDerivAt (fun s ↦ ∫ τ in (0 : ℝ)..s, P.h (x τ)) (P.h (x t)) t :=
    (hc.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hadd := (hasDerivAt_const t xi₀).add (hint.const_smul ki)
  rw [zero_add] at hadd
  exact hadd.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ hxi s)

/-- Trajectory-level equivalence between the open-loop primal ODE right-hand side and the
metric-weighted PID-SPF primal equation along any multiplier signal
$\lambda(t) = \xi(t) + k_p h(x(t)) + k_d J_h(x(t)) \dot{x}(t)$. -/
theorem forall_openLoopPrimalRHS_eq_iff_pidMetric_eq {kp kd : ℝ}
    {x dx : ℝ → EuclideanSpace ℝ (Fin n)} {xi lam : ℝ → EuclideanSpace ℝ (Fin m)}
    (hlam : ∀ t, lam t = xi t + kp • P.h (x t) + kd • (jacobian P.h (x t)).toEuclideanLin (dx t)) :
    (∀ t, P.openLoopPrimalRHS (x t) (lam t) = dx t) ↔
      (∀ t, (pidMetric P.h kd (x t)).toEuclideanLin (dx t) =
        P.pidSPFPrimalForce kp (x t) (xi t)) := by
  refine forall_congr' fun t ↦ ?_
  rw [hlam t, P.openLoopPrimalRHS_eq_iff_pidMetric_eq_pidSPFPrimalForce]

/-- Integral-state reduction from the open-loop input-output plant under PID multiplier feedback
$\lambda(t) = \xi(t) + k_p h(x(t)) + k_d J_h(x(t)) \dot{x}(t)$ with
$\xi(t) = \xi_0 + k_i \int_0^t h(x(\tau))\,d\tau$ to the closed-loop PID saddle-point flow. -/
theorem isOpenLoopTrajectory_iff_isPIDSPFTrajectory {kp ki kd : ℝ}
    {x dx : ℝ → EuclideanSpace ℝ (Fin n)} {xi lam y : ℝ → EuclideanSpace ℝ (Fin m)}
    {xi₀ : EuclideanSpace ℝ (Fin m)}
    (hx : ∀ t, HasDerivAt x (dx t) t)
    (hc : Continuous (fun τ ↦ P.h (x τ)))
    (hxi : ∀ t, xi t = xi₀ + ki • ∫ τ in (0 : ℝ)..t, P.h (x τ))
    (hlam : ∀ t, lam t = xi t + kp • P.h (x t) + kd • (jacobian P.h (x t)).toEuclideanLin (dx t)) :
    P.IsOpenLoopTrajectory x lam y ↔ P.IsPIDSPFTrajectory kp ki kd x xi y := by
  rw [P.isOpenLoopTrajectory_iff, P.isPIDSPFTrajectory_iff]
  have hdxi : ∀ t, HasDerivAt xi (ki • P.h (x t)) t := P.hasDerivAt_integralState hc hxi
  constructor
  · rintro ⟨hx_ol, hy⟩
    refine ⟨fun t ↦ ⟨dx t, hx t, ?_⟩, hdxi, hy⟩
    have hdx_eq : P.openLoopPrimalRHS (x t) (lam t) = dx t := (hx_ol t).unique (hx t)
    rwa [hlam t, P.openLoopPrimalRHS_eq_iff_pidMetric_eq_pidSPFPrimalForce] at hdx_eq
  · rintro ⟨hx_spf, -, hy⟩
    refine ⟨fun t ↦ ?_, hy⟩
    obtain ⟨v, hv, hMv⟩ := hx_spf t
    obtain rfl : v = dx t := hv.unique (hx t)
    have hdx_eq : P.openLoopPrimalRHS (x t) (lam t) = dx t := by
      rw [hlam t, P.openLoopPrimalRHS_eq_iff_pidMetric_eq_pidSPFPrimalForce]
      exact hMv
    exact hdx_eq.symm ▸ hx t

/-- Specialization of the integral-state reduction to zero initial integral state ($\xi_0 = 0$),
directly connecting `pidController` to `EqConstrainedProblem.IsPIDSPFTrajectory`. -/
theorem isOpenLoopTrajectory_pidController_iff_isPIDSPFTrajectory (kp ki kd : ℝ)
    {x dx : ℝ → EuclideanSpace ℝ (Fin n)} {y : ℝ → EuclideanSpace ℝ (Fin m)}
    (hx : ∀ t, HasDerivAt x (dx t) t)
    (hc : Continuous (fun τ ↦ P.h (x τ))) :
    P.IsOpenLoopTrajectory x (pidController P.h kp ki kd x dx) y ↔
      P.IsPIDSPFTrajectory kp ki kd x (fun t ↦ ki • ∫ τ in (0 : ℝ)..t, P.h (x τ)) y :=
  P.isOpenLoopTrajectory_iff_isPIDSPFTrajectory (xi₀ := 0) hx hc
    (fun _ ↦ (zero_add _).symm) (fun t ↦ pidController_apply P.h kp ki kd x dx t)

end IntegralStateReduction

/-! ### Equilibrium Coincidence Across PID-CMO, PID-SPF, and Stationary Points -/

section EquilibriumEquivalence

variable {n m : ℕ} (P : EqConstrainedProblem n m)

/-- For nonzero integral gain `ki ≠ 0`, a primal-dual pair `(xStar, xiStar)` is an equilibrium of
the PID saddle-point flow if and only if it is a first-order stationary point of `P`. -/
theorem isPIDSPFEquilibrium_iff_isStationaryPoint {kp ki kd : ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {xiStar : EuclideanSpace ℝ (Fin m)} (hki : ki ≠ 0) :
    P.IsPIDSPFEquilibrium kp ki kd xStar xiStar ↔ P.IsStationaryPoint xStar xiStar := by
  rw [P.isPIDSPFEquilibrium_iff, P.isStationaryPoint_iff_isOpenLoopEquilibrium,
    P.isOpenLoopEquilibrium_def, smul_eq_zero, or_iff_right hki]
  refine and_congr_left fun hh0 ↦ ?_
  rw [P.pidSPFPrimalForce_apply, hh0, map_zero, smul_zero, sub_zero, ← P.openLoopPrimalRHS_apply]

/-- For nonzero integral gain `ki ≠ 0`, a primal-dual pair `(xStar, lamStar)` is an equilibrium of
the PID-CMO dynamics if and only if it is a first-order stationary point of `P`. -/
theorem isPIDCMOEquilibrium_iff_isStationaryPoint {kp ki kd : ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {lamStar : EuclideanSpace ℝ (Fin m)} (hki : ki ≠ 0) :
    P.IsPIDCMOEquilibrium kp ki kd xStar lamStar ↔ P.IsStationaryPoint xStar lamStar := by
  rw [P.isPIDCMOEquilibrium_iff, P.isStationaryPoint_iff_isOpenLoopEquilibrium,
    P.isOpenLoopEquilibrium_def, smul_eq_zero, or_iff_right hki]

/-- For nonzero integral gain `ki ≠ 0`, the equilibria of the PID-CMO dynamics coincide with the
equilibria of the PID saddle-point flow. -/
theorem isPIDCMOEquilibrium_iff_isPIDSPFEquilibrium {kp ki kd : ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {lamStar : EuclideanSpace ℝ (Fin m)} (hki : ki ≠ 0) :
    P.IsPIDCMOEquilibrium kp ki kd xStar lamStar ↔
      P.IsPIDSPFEquilibrium kp ki kd xStar lamStar :=
  (P.isPIDCMOEquilibrium_iff_isStationaryPoint hki).trans
    (P.isPIDSPFEquilibrium_iff_isStationaryPoint hki).symm

end EquilibriumEquivalence

end EqConstrainedProblem

/-! ### Proportional Coordinate Transformation, Diffeomorphism, and Regularity Counterexample -/

section CoordTransform

variable {n m : ℕ}

/-- The proportional dual-shift coordinate transformation
$T(x, \lambda) = (x, \lambda - k_p h(x))$ mapping primal-multiplier pairs $(x, \lambda)$ to
primal-integral pairs $(x, \xi)$. -/
def pidCoordTransform (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (kp : ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) :=
  (z.1, z.2 - kp • h z.1)

/-- Definitional expansion of `Papers.arxiv_2604_09252.pidCoordTransform`. -/
lemma pidCoordTransform_def (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (kp : ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    pidCoordTransform h kp z = (z.1, z.2 - kp • h z.1) := by rfl

@[simp, grind =] lemma pidCoordTransform_apply
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (kp : ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    pidCoordTransform h kp z = (z.1, z.2 - kp • h z.1) := by rfl

/-- Primal component of `Papers.arxiv_2604_09252.pidCoordTransform`. -/
@[grind =] lemma pidCoordTransform_fst
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (kp : ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    (pidCoordTransform h kp z).1 = z.1 := by rfl

/-- Dual component of `Papers.arxiv_2604_09252.pidCoordTransform`. -/
@[grind =] lemma pidCoordTransform_snd
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (kp : ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    (pidCoordTransform h kp z).2 = z.2 - kp • h z.1 := by rfl

/-- Global bijection on $\mathbb{R}^n \times \mathbb{R}^m$ induced by
`pidCoordTransform`, with explicit inverse $(x, \xi) \mapsto (x, \xi + k_p h(x))$. -/
def pidCoordEquiv (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (kp : ℝ) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ≃
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) where
  toFun := pidCoordTransform h kp
  invFun z := (z.1, z.2 + kp • h z.1)
  left_inv z := by ext <;> simp
  right_inv z := by ext <;> simp

/-- Definitional characterization of `Papers.arxiv_2604_09252.pidCoordEquiv` on points. -/
lemma pidCoordEquiv_def (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (kp : ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    pidCoordEquiv h kp z = pidCoordTransform h kp z := by rfl

@[simp, grind =] lemma pidCoordEquiv_apply
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (kp : ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    pidCoordEquiv h kp z = (z.1, z.2 - kp • h z.1) := by rfl

@[simp, grind =] lemma pidCoordEquiv_symm_apply
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (kp : ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    (pidCoordEquiv h kp).symm z = (z.1, z.2 + kp • h z.1) := by rfl

/-- Fréchet derivative of `pidCoordTransform` at `z` whenever `h` is differentiable at
`z.1`. -/
theorem hasFDerivAt_pidCoordTransform
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (kp : ℝ)
    {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)}
    (hh : DifferentiableAt ℝ h z.1) :
    HasFDerivAt (pidCoordTransform h kp)
      ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))).prod
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m)) -
          kp • (fderiv ℝ h z.1).comp
            (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m)))))
      z := by
  have hcomp : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ h w.1)
      ((fderiv ℝ h z.1).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m)))) z :=
    hh.hasFDerivAt.comp z hasFDerivAt_fst
  exact hasFDerivAt_fst.prodMk (hasFDerivAt_snd.sub (hcomp.const_smul kp))

/-- Evaluation of the Fréchet derivative of `pidCoordTransform` at `z` on a tangent
pair `v`, expressed in terms of `Papers.arxiv_2604_09252.jacobian`. -/
theorem fderiv_pidCoordTransform_apply
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (kp : ℝ)
    {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)}
    (hh : DifferentiableAt ℝ h z.1)
    (v : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (pidCoordTransform h kp) z v =
      (v.1, v.2 - kp • (jacobian h z.1).toEuclideanLin v.1) := by
  rw [(hasFDerivAt_pidCoordTransform kp hh).fderiv]
  simp

/-- Nonsingularity of the Fréchet derivative of `pidCoordTransform` at `z` whenever
`h` is differentiable at `z.1`. -/
theorem bijective_fderiv_pidCoordTransform
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (kp : ℝ)
    {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)}
    (hh : DifferentiableAt ℝ h z.1) :
    Function.Bijective (fderiv ℝ (pidCoordTransform h kp) z) := by
  refine ⟨fun u v huv ↦ ?_, fun w ↦ ⟨(w.1, w.2 + kp • (jacobian h z.1).toEuclideanLin w.1), ?_⟩⟩
  · rw [fderiv_pidCoordTransform_apply kp hh, fderiv_pidCoordTransform_apply kp hh,
      Prod.mk.injEq] at huv
    obtain ⟨h1, h2⟩ := huv
    rw [h1] at h2
    exact Prod.ext h1 (sub_left_injective h2)
  · rw [fderiv_pidCoordTransform_apply kp hh, add_sub_cancel_right]

/-- If `h` is $C^r$, then `Papers.arxiv_2604_09252.pidCoordTransform h kp` is $C^r$. -/
theorem contDiff_pidCoordTransform
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (kp : ℝ) {r : ℕ∞ω}
    (hh : ContDiff ℝ r h) :
    ContDiff ℝ r (pidCoordTransform h kp) := by
  have hsmul : ContDiff ℝ r
      (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ kp • h z.1) :=
    (hh.comp contDiff_fst).const_smul kp
  exact contDiff_fst.prodMk (contDiff_snd.sub hsmul)

/-- If `h` is $C^r$, then the inverse map `(Papers.arxiv_2604_09252.pidCoordEquiv h kp).symm` is
$C^r$. -/
theorem contDiff_pidCoordEquiv_symm
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (kp : ℝ) {r : ℕ∞ω}
    (hh : ContDiff ℝ r h) :
    ContDiff ℝ r (pidCoordEquiv h kp).symm := by
  have hsmul : ContDiff ℝ r
      (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ kp • h z.1) :=
    (hh.comp contDiff_fst).const_smul kp
  exact contDiff_fst.prodMk (contDiff_snd.add hsmul)

/-- Global $C^r$ diffeomorphism on $\mathbb{R}^n \times \mathbb{R}^m$ induced by
`Papers.arxiv_2604_09252.pidCoordTransform` whenever `h` is $C^r$. -/
def pidCoordDiffeomorph (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (kp : ℝ)
    {r : ℕ∞ω} (hh : ContDiff ℝ r h) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))
      ≃ₘ^r⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)),
        𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))⟯
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) where
  toEquiv := pidCoordEquiv h kp
  contMDiff_toFun := (contDiff_pidCoordTransform kp hh).contMDiff
  contMDiff_invFun := (contDiff_pidCoordEquiv_symm kp hh).contMDiff

@[simp, grind =] lemma pidCoordDiffeomorph_apply
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (kp : ℝ) {r : ℕ∞ω}
    (hh : ContDiff ℝ r h) (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    pidCoordDiffeomorph h kp hh z = (z.1, z.2 - kp • h z.1) := by rfl

@[simp, grind =] lemma pidCoordDiffeomorph_symm_apply
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (kp : ℝ) {r : ℕ∞ω}
    (hh : ContDiff ℝ r h) (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    (pidCoordDiffeomorph h kp hh).symm z = (z.1, z.2 + kp • h z.1) := by rfl

/-- Global $C^2$ diffeomorphism specialization of `pidCoordDiffeomorph` for twice
continuously differentiable constraint maps `ContDiff ℝ 2 h`. -/
def pidCoordDiffeomorphTwo (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (kp : ℝ)
    (hh : ContDiff ℝ 2 h) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))
      ≃ₘ^2⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)),
        𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))⟯
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
  pidCoordDiffeomorph h kp hh

@[simp, grind =] lemma pidCoordDiffeomorphTwo_apply
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (kp : ℝ) (hh : ContDiff ℝ 2 h)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    pidCoordDiffeomorphTwo h kp hh z = (z.1, z.2 - kp • h z.1) := by rfl

@[simp, grind =] lemma pidCoordDiffeomorphTwo_symm_apply
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (kp : ℝ) (hh : ContDiff ℝ 2 h)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    (pidCoordDiffeomorphTwo h kp hh).symm z = (z.1, z.2 + kp • h z.1) := by rfl

/-- Global $C^1$ diffeomorphism specialization of `Papers.arxiv_2604_09252.pidCoordDiffeomorph` for
continuously differentiable constraint maps `ContDiff ℝ 1 h`. -/
def pidCoordDiffeomorphOne (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (kp : ℝ)
    (hh : ContDiff ℝ 1 h) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))
      ≃ₘ^1⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)),
        𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))⟯
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
  pidCoordDiffeomorph h kp hh

@[simp, grind =] lemma pidCoordDiffeomorphOne_apply
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (kp : ℝ) (hh : ContDiff ℝ 1 h)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    pidCoordDiffeomorphOne h kp hh z = (z.1, z.2 - kp • h z.1) := by rfl

@[simp, grind =] lemma pidCoordDiffeomorphOne_symm_apply
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (kp : ℝ) (hh : ContDiff ℝ 1 h)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    (pidCoordDiffeomorphOne h kp hh).symm z = (z.1, z.2 + kp • h z.1) := by rfl

/-- Global smooth ($C^\infty$) diffeomorphism specialization of `pidCoordDiffeomorph`
for smooth constraint maps `ContDiff ℝ ∞ h`. -/
def pidCoordDiffeomorphSmooth (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (kp : ℝ)
    (hh : ContDiff ℝ ∞ h) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ≃ₘ[ℝ]
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
  pidCoordDiffeomorph h kp hh

@[simp, grind =] lemma pidCoordDiffeomorphSmooth_apply
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (kp : ℝ) (hh : ContDiff ℝ ∞ h)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    pidCoordDiffeomorphSmooth h kp hh z = (z.1, z.2 - kp • h z.1) := by rfl

@[simp, grind =] lemma pidCoordDiffeomorphSmooth_symm_apply
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (kp : ℝ) (hh : ContDiff ℝ ∞ h)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    (pidCoordDiffeomorphSmooth h kp hh).symm z = (z.1, z.2 + kp • h z.1) := by rfl

end CoordTransform

/-! ### Regularity Sharpness Counterexample ($C^2$ Constraint Map with Non-$C^3$ Transform) -/

section Counterexample

private lemma hasDerivAt_mul_abs (s : ℝ) : HasDerivAt (fun t : ℝ ↦ t * |t|) (2 * |s|) s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have hd := (hasDerivAt_id' s).mul (hasDerivAt_abs_neg hs)
    have hval : (1 : ℝ) * |s| + s * (-1) = 2 * |s| := by
      rw [abs_of_neg hs]; ring
    rw [hval] at hd
    exact hd.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  · rw [abs_zero, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hsl : (fun t : ℝ ↦ t⁻¹ • ((0 + t) * |0 + t| - 0 * |0|)) = (abs : ℝ → ℝ) := by
      ext t
      by_cases ht : t = 0
      · subst ht; simp
      · simp [smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ ht]
    rw [hsl]
    have h0 : Tendsto (abs : ℝ → ℝ) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa only [abs_zero] using continuous_abs.tendsto (0 : ℝ)
    exact h0.mono_left nhdsWithin_le_nhds
  · have hd := (hasDerivAt_id' s).mul (hasDerivAt_abs_pos hs)
    have hval : (1 : ℝ) * |s| + s * 1 = 2 * |s| := by
      rw [abs_of_pos hs]; ring
    rw [hval] at hd
    exact hd.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)

private lemma contDiff_one_mul_abs : ContDiff ℝ 1 (fun s : ℝ ↦ s * |s|) := by
  rw [contDiff_one_iff_deriv]
  have hd : deriv (fun s : ℝ ↦ s * |s|) = fun s : ℝ ↦ 2 * |s| :=
    funext fun s ↦ (hasDerivAt_mul_abs s).deriv
  exact ⟨fun s ↦ (hasDerivAt_mul_abs s).differentiableAt, hd ▸ continuous_const.mul continuous_abs⟩

private lemma hasDerivAt_sq_mul_abs (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t ^ 2 * |t|) (3 * (s * |s|)) s := by
  have hd := (hasDerivAt_id' s).mul (hasDerivAt_mul_abs s)
  have hval : (1 : ℝ) * (s * |s|) + s * (2 * |s|) = 3 * (s * |s|) := by ring
  rw [hval] at hd
  exact hd.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by dsimp; ring)

private lemma contDiff_two_sq_mul_abs : ContDiff ℝ 2 (fun s : ℝ ↦ s ^ 2 * |s|) := by
  rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 from rfl, contDiff_succ_iff_deriv]
  have hd : deriv (fun s : ℝ ↦ s ^ 2 * |s|) = fun s : ℝ ↦ 3 * (s * |s|) :=
    funext fun s ↦ (hasDerivAt_sq_mul_abs s).deriv
  refine ⟨fun s ↦ (hasDerivAt_sq_mul_abs s).differentiableAt, by simp, ?_⟩
  rw [hd]
  exact contDiff_const.mul contDiff_one_mul_abs

private lemma not_contDiff_three_sq_mul_abs : ¬ ContDiff ℝ 3 (fun s : ℝ ↦ s ^ 2 * |s|) := by
  intro h3
  have h1 : ContDiff ℝ 1 (deriv^[2] (fun s : ℝ ↦ s ^ 2 * |s|)) :=
    ContDiff.iterate_deriv' 1 2 (by simpa using h3)
  have hd1 : deriv (fun s : ℝ ↦ s ^ 2 * |s|) = fun s : ℝ ↦ 3 * (s * |s|) :=
    funext fun s ↦ (hasDerivAt_sq_mul_abs s).deriv
  have hd2 : deriv^[2] (fun s : ℝ ↦ s ^ 2 * |s|) = fun s : ℝ ↦ 6 * |s| := by
    ext s
    change deriv (deriv (fun t : ℝ ↦ t ^ 2 * |t|)) s = 6 * |s|
    rw [hd1, ((hasDerivAt_mul_abs s).const_mul 3).deriv]
    ring
  rw [hd2, contDiff_one_iff_deriv] at h1
  have hdiff0 : DifferentiableAt ℝ (fun s : ℝ ↦ (6 : ℝ)⁻¹ * (6 * |s|)) 0 :=
    (h1.1 0).const_mul (6 : ℝ)⁻¹
  have habs : (fun s : ℝ ↦ (6 : ℝ)⁻¹ * (6 * |s|)) = abs := by
    ext s; ring
  rw [habs] at hdiff0
  exact not_differentiableAt_abs_zero hdiff0

/-- Concrete one-dimensional equality-constrained problem with objective $f(x) = \frac{1}{2}\|x\|^2$
and $C^2 \setminus C^3$ constraint $h(x)_0 = x_0^2 |x_0|$, demonstrating that $f \in C^1$ and
$h \in C^2$ guarantee `pidCoordTransform` is $C^2$ without being $C^3$ or $C^\infty$.
-/
def c2NonSmoothProblem : EqConstrainedProblem 1 1 where
  f x := (1 / 2 : ℝ) * ‖x‖ ^ 2
  h x := WithLp.toLp 2 (fun i ↦ (x.ofLp i) ^ 2 * |x.ofLp i|)

@[simp, grind =]
lemma c2NonSmoothProblem_f_apply (x : EuclideanSpace ℝ (Fin 1)) :
    c2NonSmoothProblem.f x = (1 / 2 : ℝ) * ‖x‖ ^ 2 := by rfl

@[simp, grind =]
lemma c2NonSmoothProblem_h_apply (x : EuclideanSpace ℝ (Fin 1)) (i : Fin 1) :
    (c2NonSmoothProblem.h x).ofLp i = (x.ofLp i) ^ 2 * |x.ofLp i| := by rfl

/-- The origin `0` is a feasible point of `Papers.arxiv_2604_09252.c2NonSmoothProblem`. -/
theorem hasFeasiblePoint_c2NonSmoothProblem : c2NonSmoothProblem.HasFeasiblePoint := by
  rw [c2NonSmoothProblem.hasFeasiblePoint_iff]
  exact ⟨0, by ext i; simp⟩

/-- The quadratic objective of `c2NonSmoothProblem` is $C^r$ for every `r : ℕ∞ω`
(in particular $C^1$, $C^\infty$, and $C^\omega$). -/
theorem contDiff_f_c2NonSmoothProblem {r : ℕ∞ω} : ContDiff ℝ r c2NonSmoothProblem.f := by
  let e₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  have hf : c2NonSmoothProblem.f = fun x ↦ (1 / 2 : ℝ) * (e₀ x) ^ 2 := by
    ext x; rw [c2NonSmoothProblem_f_apply, EuclideanSpace.norm_sq_eq]
    simp [e₀, Real.norm_eq_abs, sq_abs]
  exact hf ▸ contDiff_const.mul (e₀.contDiff.pow 2)

/-- The constraint map of `c2NonSmoothProblem` is twice continuously differentiable
(`ContDiff ℝ 2`). -/
theorem contDiff_two_h_c2NonSmoothProblem : ContDiff ℝ 2 c2NonSmoothProblem.h := by
  let e₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  let ι₀ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single (0 : Fin 1) 1)
  have hh : c2NonSmoothProblem.h = fun x ↦ ι₀ ((e₀ x) ^ 2 * |e₀ x|) := by
    ext x i; fin_cases i; simp [e₀, ι₀]
  exact hh ▸ ι₀.contDiff.comp (contDiff_two_sq_mul_abs.comp e₀.contDiff)

/-- The proportional coordinate transformation for `c2NonSmoothProblem` at `kp = 1`
is NOT three-times continuously differentiable (`¬ ContDiff ℝ 3`). -/
theorem not_contDiff_three_pidCoordTransform_c2NonSmoothProblem :
    ¬ ContDiff ℝ 3 (pidCoordTransform c2NonSmoothProblem.h 1) := by
  intro ht
  let e₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  let ι₀ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single (0 : Fin 1) 1)
  have hγ : ContDiff ℝ 3 (fun s : ℝ ↦ (ι₀ s, (0 : EuclideanSpace ℝ (Fin 1)))) :=
    ι₀.contDiff.prodMk contDiff_const
  have hπ : ContDiff ℝ 3
      (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ -e₀ z.2) :=
    (e₀.contDiff.comp contDiff_snd).neg
  have hcomp : ContDiff ℝ 3
      (fun s : ℝ ↦ -e₀ (pidCoordTransform c2NonSmoothProblem.h 1 (ι₀ s, 0)).2) :=
    hπ.comp (ht.comp hγ)
  have heq : (fun s : ℝ ↦ -e₀ (pidCoordTransform c2NonSmoothProblem.h 1 (ι₀ s, 0)).2) =
      fun s : ℝ ↦ s ^ 2 * |s| := by ext s; simp [e₀, ι₀]
  exact not_contDiff_three_sq_mul_abs (heq ▸ hcomp)

/-- Complete regularity counterexample package for `c2NonSmoothProblem` with gains
$(k_p, k_i, k_d) = (1, 1, 0)$: the problem is feasible with $f \in C^1$ and $h \in C^2$, both
`pidCoordTransform` and `(pidCoordEquiv ...).symm` are $C^2$, yet `pidCoordTransform` is neither
$C^3$, nor $C^\infty$, nor $C^\omega$. -/
theorem c2NonSmoothProblem_counterexample :
    c2NonSmoothProblem.HasFeasiblePoint ∧
      ContDiff ℝ 1 c2NonSmoothProblem.f ∧
      ContDiff ℝ 2 c2NonSmoothProblem.h ∧
      ((0 : ℝ) ≤ 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) = 0) ∧
      (ContDiff ℝ 2 (pidCoordTransform c2NonSmoothProblem.h 1) ∧
        ContDiff ℝ 2 (pidCoordEquiv c2NonSmoothProblem.h 1).symm) ∧
      (¬ ContDiff ℝ 3 (pidCoordTransform c2NonSmoothProblem.h 1) ∧
        ¬ ContDiff ℝ ∞ (pidCoordTransform c2NonSmoothProblem.h 1) ∧
        ¬ ContDiff ℝ (⊤ : ℕ∞ω) (pidCoordTransform c2NonSmoothProblem.h 1)) := by
  refine ⟨hasFeasiblePoint_c2NonSmoothProblem, contDiff_f_c2NonSmoothProblem,
    contDiff_two_h_c2NonSmoothProblem, ⟨zero_le_one, zero_lt_one, rfl⟩,
    ⟨contDiff_pidCoordTransform 1 contDiff_two_h_c2NonSmoothProblem,
      contDiff_pidCoordEquiv_symm 1 contDiff_two_h_c2NonSmoothProblem⟩,
    ⟨not_contDiff_three_pidCoordTransform_c2NonSmoothProblem,
      fun hinf ↦ not_contDiff_three_pidCoordTransform_c2NonSmoothProblem
        (hinf.of_le (by decide)),
      fun htop ↦ not_contDiff_three_pidCoordTransform_c2NonSmoothProblem
        (htop.of_le le_top)⟩⟩

end Counterexample

/-! ### PI-CMO to PI-SPF Trajectory Conjugacy and Riemannian Saddle-Point Flow -/

section MetricRegularity

variable {n m : ℕ}

/-- If the constraint map `h` is twice continuously differentiable (`ContDiff ℝ 2 h`), then the
induced primal Riemannian metric matrix `pidMetric h kd` is continuously differentiable
(`ContDiff ℝ 1`). -/
theorem contDiff_one_pidMetric
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (kd : ℝ) (hh : ContDiff ℝ 2 h) :
    ContDiff ℝ 1 (pidMetric h kd) := by
  have hfd : ContDiff ℝ 1 (fderiv ℝ h) :=
    hh.fderiv_right (show (1 : ℕ∞ω) + 1 ≤ 2 from le_rfl)
  have hjac : ∀ (k : Fin m) (i : Fin n), ContDiff ℝ 1 (fun x ↦ jacobian h x k i) := by
    intro k i
    let ev : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) →L[ℝ]
        EuclideanSpace ℝ (Fin m) :=
      ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace.single i 1)
    let pr : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := EuclideanSpace.proj k
    have heq : (fun x ↦ jacobian h x k i) = fun x ↦ pr (ev (fderiv ℝ h x)) := by
      ext x
      simp [jacobian_apply, pr, ev]
    rw [heq]
    exact pr.contDiff.comp (ev.contDiff.comp hfd)
  refine contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦ ?_
  have hentry : (fun x ↦ pidMetric h kd x i j) =
      fun x ↦ (1 : Matrix (Fin n) (Fin n) ℝ) i j +
        kd * ∑ k : Fin m, jacobian h x k i * jacobian h x k j :=
    funext fun x ↦ pidMetric_apply h kd x i j
  rw [hentry]
  exact contDiff_const.add
    (contDiff_const.mul (ContDiff.sum fun k _ ↦ (hjac k i).mul (hjac k j)))

end MetricRegularity

namespace EqConstrainedProblem

section TrajectoryAndRiemannian

variable {n m : ℕ} (P : EqConstrainedProblem n m)

/-- At `kd = 0`, whenever `P.h` is differentiable along `x`, `(x, lam)` is a trajectory of the
PI-CMO dynamics if and only if `(x, t ↦ (pidCoordTransform P.h kp (x t, lam t)).2, t ↦ P.h (x t))`
is a trajectory of the PI saddle-point flow. -/
theorem isPIDCMOTrajectory_zero_kd_iff_isPIDSPFTrajectory (kp ki : ℝ)
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {lam : ℝ → EuclideanSpace ℝ (Fin m)}
    (hh : ∀ t, DifferentiableAt ℝ P.h (x t)) :
    P.IsPIDCMOTrajectory kp ki 0 x lam ↔
      P.IsPIDSPFTrajectory kp ki 0 x
        (fun t ↦ (pidCoordTransform P.h kp (x t, lam t)).2) (fun t ↦ P.h (x t)) := by
  rw [P.isPIDCMOTrajectory_iff, P.isPIDSPFTrajectory_iff]
  have hforce : ∀ t, P.pidSPFPrimalForce kp (x t) (lam t - kp • P.h (x t)) =
      P.openLoopPrimalRHS (x t) (lam t) := by
    intro t
    rw [P.pidSPFPrimalForce_apply, P.openLoopPrimalRHS_apply, map_sub, map_smul]
    abel
  have hid : ∀ v : EuclideanSpace ℝ (Fin n),
      (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin v = v := by
    intro v; ext i; simp
  constructor
  · rintro ⟨hx, hlam⟩
    refine ⟨fun t ↦ ⟨P.openLoopPrimalRHS (x t) (lam t), hx t, ?_⟩, fun t ↦ ?_, fun _ ↦ rfl⟩
    · rw [pidMetric_zero_kd, hid, pidCoordTransform_apply, hforce]
    · have hxd : HasDerivAt x (deriv x t) t := (hx t).deriv ▸ hx t
      have hhx0 := ((hh t).hasFDerivAt.comp_hasDerivAt t hxd).const_smul kp
      rw [← toEuclideanLin_jacobian_apply] at hhx0
      have hhx : HasDerivAt (fun s ↦ kp • P.h (x s))
          (kp • (jacobian P.h (x t)).toEuclideanLin (deriv x t)) t :=
        hhx0.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
      have hlam' : HasDerivAt lam
          (ki • P.h (x t) + kp • (jacobian P.h (x t)).toEuclideanLin (deriv x t)) t := by
        simpa only [zero_smul, add_zero] using hlam t
      have hsub := hlam'.sub hhx
      rw [add_sub_cancel_right] at hsub
      exact hsub.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by simp)
  · rintro ⟨hx_spf, hxi, -⟩
    have hx : ∀ t, HasDerivAt x (P.openLoopPrimalRHS (x t) (lam t)) t := by
      intro t
      obtain ⟨v, hv, hMv⟩ := hx_spf t
      rw [pidMetric_zero_kd, hid, pidCoordTransform_apply, hforce] at hMv
      exact hMv ▸ hv
    refine ⟨hx, fun t ↦ ?_⟩
    have hxd : HasDerivAt x (deriv x t) t := (hx t).deriv ▸ hx t
    have hhx0 := ((hh t).hasFDerivAt.comp_hasDerivAt t hxd).const_smul kp
    rw [← toEuclideanLin_jacobian_apply] at hhx0
    have hhx : HasDerivAt (fun s ↦ kp • P.h (x s))
        (kp • (jacobian P.h (x t)).toEuclideanLin (deriv x t)) t :=
      hhx0.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have hsum := ((hxi t).add hhx).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ show lam s = _ by simp)
    simpa only [zero_smul, add_zero] using hsum

/-- For nonnegative proportional gain `0 ≤ kp`, the augmented Lagrangian dominates the classical
Lagrangian pointwise. -/
theorem lagrangian_le_augLagrangian {kp : ℝ} (hkp : 0 ≤ kp)
    (x : EuclideanSpace ℝ (Fin n)) (xi : EuclideanSpace ℝ (Fin m)) :
    P.lagrangian x xi ≤ P.augLagrangian kp x xi := by
  rw [P.lagrangian_apply, P.augLagrangian_apply, le_add_iff_nonneg_right]
  exact mul_nonneg (div_nonneg hkp zero_le_two) (sq_nonneg ‖P.h x‖)

/-- For nonnegative derivative gain `0 ≤ kd`, assuming `P.f` and `P.h` are differentiable along
`x`, `(x, xi, t ↦ P.h (x t))` is a PID-SPF trajectory if and only if `(x, xi)` satisfies the
explicit Riemannian saddle-point differential equations governed by
`EqConstrainedProblem.riemannianSaddleVectorField`. -/
theorem isPIDSPFTrajectory_iff_riemannianSaddle (kp ki : ℝ) {kd : ℝ} (hkd : 0 ≤ kd)
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {xi : ℝ → EuclideanSpace ℝ (Fin m)}
    (hf : ∀ t, DifferentiableAt ℝ P.f (x t))
    (hh : ∀ t, DifferentiableAt ℝ P.h (x t)) :
    P.IsPIDSPFTrajectory kp ki kd x xi (fun t ↦ P.h (x t)) ↔
      (∀ t, HasDerivAt x (P.riemannianSaddleVectorField kp ki kd (x t, xi t)).1 t) ∧
        (∀ t, HasDerivAt xi (P.riemannianSaddleVectorField kp ki kd (x t, xi t)).2 t) := by
  rw [P.isPIDSPFTrajectory_iff]
  have hrhs1 : ∀ t, (P.riemannianSaddleVectorField kp ki kd (x t, xi t)).1 =
      (pidMetric P.h kd (x t))⁻¹.toEuclideanLin (P.pidSPFPrimalForce kp (x t) (xi t)) := by
    intro t
    rw [P.riemannianSaddleVectorField_fst, ← map_neg,
      ← P.pidSPFPrimalForce_eq_neg_gradient_augLagrangian kp (xi t) (hf t) (hh t)]
  constructor
  · rintro ⟨hx, hxi, -⟩
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · obtain ⟨v, hv, hMv⟩ := hx t
      rw [toEuclideanLin_pidMetric_eq_iff P.h (x t) v _ hkd] at hMv
      rw [hrhs1 t, ← hMv]
      exact hv
    · rw [P.riemannianSaddleVectorField_snd]
      exact hxi t
  · rintro ⟨hx, hxi⟩
    refine ⟨fun t ↦ ⟨(P.riemannianSaddleVectorField kp ki kd (x t, xi t)).1, hx t, ?_⟩,
      fun t ↦ ?_, fun _ ↦ rfl⟩
    · rw [toEuclideanLin_pidMetric_eq_iff P.h (x t) _ _ hkd, hrhs1 t]
    · simpa only [P.riemannianSaddleVectorField_snd] using hxi t

/-- Specialization of `EqConstrainedProblem.isPIDSPFTrajectory_iff_riemannianSaddle` to strictly
positive derivative gain `0 < kd`. -/
theorem isPIDSPFTrajectory_iff_riemannianSaddle_of_pos (kp ki : ℝ) {kd : ℝ} (hkd : 0 < kd)
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {xi : ℝ → EuclideanSpace ℝ (Fin m)}
    (hf : ∀ t, DifferentiableAt ℝ P.f (x t))
    (hh : ∀ t, DifferentiableAt ℝ P.h (x t)) :
    P.IsPIDSPFTrajectory kp ki kd x xi (fun t ↦ P.h (x t)) ↔
      (∀ t, HasDerivAt x (P.riemannianSaddleVectorField kp ki kd (x t, xi t)).1 t) ∧
        (∀ t, HasDerivAt xi (P.riemannianSaddleVectorField kp ki kd (x t, xi t)).2 t) :=
  P.isPIDSPFTrajectory_iff_riemannianSaddle kp ki hkd.le hf hh

/-- Unified control-theoretic PID saddle-point framework for `ContDiff ℝ 1 P.f`,
`ContDiff ℝ 2 P.h`, `0 ≤ kp`, `0 < ki`, and `0 ≤ kd`:
1. The augmented Lagrangian dominates the classical Lagrangian (`L ≤ L_aug`), and the primal metric
   `pidMetric P.h kd` is everywhere positive definite and $C^1$;
2. Equilibria of PID-CMO, equilibria of PID-SPF, and stationary points of `P` coincide;
3. When `kd = 0`, `pidCoordEquiv P.h kp` and its inverse are $C^2$, and `pidCoordTransform`
   conjugates PI-CMO trajectories to PI-SPF trajectories;
4. When `0 < kd`, PID-SPF trajectories coincide with trajectories of the explicit Riemannian
   saddle-point vector field `P.riemannianSaddleVectorField kp ki kd`. -/
theorem unified_pid_framework (hf : ContDiff ℝ 1 P.f) (hh : ContDiff ℝ 2 P.h)
    {kp ki kd : ℝ} (hkp : 0 ≤ kp) (hki : 0 < ki) (hkd : 0 ≤ kd) :
    (∀ x xi, P.lagrangian x xi ≤ P.augLagrangian kp x xi) ∧
      ((∀ x, (pidMetric P.h kd x).PosDef) ∧ ContDiff ℝ 1 (pidMetric P.h kd)) ∧
      (∀ xStar lamStar,
        (P.IsPIDCMOEquilibrium kp ki kd xStar lamStar ↔
          P.IsPIDSPFEquilibrium kp ki kd xStar lamStar) ∧
        (P.IsPIDSPFEquilibrium kp ki kd xStar lamStar ↔
          P.IsStationaryPoint xStar lamStar)) ∧
      (kd = 0 →
        ContDiff ℝ 2 (pidCoordEquiv P.h kp) ∧
        ContDiff ℝ 2 (pidCoordEquiv P.h kp).symm ∧
        ∀ x lam, P.IsPIDCMOTrajectory kp ki kd x lam ↔
          P.IsPIDSPFTrajectory kp ki kd x
            (fun t ↦ (pidCoordTransform P.h kp (x t, lam t)).2) (fun t ↦ P.h (x t))) ∧
      (0 < kd →
        ∀ x xi, P.IsPIDSPFTrajectory kp ki kd x xi (fun t ↦ P.h (x t)) ↔
          (∀ t, HasDerivAt x (P.riemannianSaddleVectorField kp ki kd (x t, xi t)).1 t) ∧
            (∀ t, HasDerivAt xi (P.riemannianSaddleVectorField kp ki kd (x t, xi t)).2 t)) := by
  have hfd : Differentiable ℝ P.f := hf.differentiable one_ne_zero
  have hhd : Differentiable ℝ P.h := hh.differentiable (by decide)
  refine ⟨P.lagrangian_le_augLagrangian hkp,
    ⟨fun x ↦ posDef_pidMetric P.h x hkd, contDiff_one_pidMetric kd hh⟩,
    fun xStar lamStar ↦
      ⟨P.isPIDCMOEquilibrium_iff_isPIDSPFEquilibrium hki.ne',
        P.isPIDSPFEquilibrium_iff_isStationaryPoint hki.ne'⟩,
    ?_, fun hkd_pos x xi ↦
      P.isPIDSPFTrajectory_iff_riemannianSaddle_of_pos kp ki hkd_pos
        (fun t ↦ hfd (x t)) (fun t ↦ hhd (x t))⟩
  rintro rfl
  exact ⟨contDiff_pidCoordTransform kp hh, contDiff_pidCoordEquiv_symm kp hh,
    fun x lam ↦ P.isPIDCMOTrajectory_zero_kd_iff_isPIDSPFTrajectory kp ki (fun t ↦ hhd (x t))⟩

end TrajectoryAndRiemannian

/-! ### Special-Case Saddle-Point Vector Fields (I and PI Controllers) -/

section SpecialCases

variable {n m : ℕ} (P : EqConstrainedProblem n m)

/-- At `kd = 0` (PI controller), the Riemannian saddle-point vector field reduces to Euclidean
primal-dual augmented Lagrangian saddle-point dynamics
$(-\nabla_x L_{\mathrm{aug}}(x, \xi),\, k_i h(x))$. -/
theorem riemannianSaddleVectorField_augLagrangian (kp ki : ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    P.riemannianSaddleVectorField kp ki 0 z =
      (-gradient (fun x ↦ P.augLagrangian kp x z.2) z.1, ki • P.h z.1) := by
  ext1
  · rw [P.riemannianSaddleVectorField_fst, pidMetric_zero_kd, inv_one]
    ext i
    simp
  · exact P.riemannianSaddleVectorField_snd kp ki 0 z

/-- At `kp = 0` and `kd = 0` (pure integral controller), the Riemannian saddle-point vector field
reduces to the classical Arrow–Hurwicz–Uzawa saddle-point flow
$(-\nabla_x L(x, \xi),\, k_i h(x))$. -/
theorem riemannianSaddleVectorField_arrowHurwiczUzawa (ki : ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    P.riemannianSaddleVectorField 0 ki 0 z =
      (-gradient (fun x ↦ P.lagrangian x z.2) z.1, ki • P.h z.1) := by
  rw [P.riemannianSaddleVectorField_augLagrangian, P.augLagrangian_zero_kp]

end SpecialCases

end EqConstrainedProblem

/-! ### Null-Space Orthogonal Projector and Singular-Perturbation Limit ($k_d \to \infty$) -/

section NullSpaceProjector

variable {n m : ℕ}

/-- Orthogonal projector $I_n - A^\top (A A^\top)^{-1} A$ onto $\ker(A)$ for a full-row-rank
constraint matrix $A \in \mathbb{R}^{m \times n}$. -/
def nullSpaceProjector (A : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 - Aᵀ * (A * Aᵀ)⁻¹ * A

/-- Definitional expansion of `Papers.arxiv_2604_09252.nullSpaceProjector`. -/
lemma nullSpaceProjector_def (A : Matrix (Fin m) (Fin n) ℝ) :
    nullSpaceProjector A = 1 - Aᵀ * (A * Aᵀ)⁻¹ * A := by rfl

@[simp, grind =]
lemma nullSpaceProjector_zero :
    nullSpaceProjector (0 : Matrix (Fin m) (Fin n) ℝ) = 1 := by
  simp [nullSpaceProjector_def]

/-- The matrix `Papers.arxiv_2604_09252.nullSpaceProjector A` is symmetric for every `A`. -/
theorem isSymm_nullSpaceProjector (A : Matrix (Fin m) (Fin n) ℝ) :
    (nullSpaceProjector A).IsSymm := by
  rw [Matrix.IsSymm, nullSpaceProjector_def, Matrix.transpose_sub, Matrix.transpose_one,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mul_assoc]

/-- When `A * Aᵀ` is positive definite, `A` annihilates `nullSpaceProjector A` on the
left: `A * nullSpaceProjector A = 0`. -/
theorem mul_nullSpaceProjector {A : Matrix (Fin m) (Fin n) ℝ} (hAA : (A * Aᵀ).PosDef) :
    A * nullSpaceProjector A = 0 := by
  have hdet : IsUnit (A * Aᵀ).det := (Matrix.isUnit_iff_isUnit_det _).mp hAA.isUnit
  calc
    A * nullSpaceProjector A =
        A * (1 : Matrix (Fin n) (Fin n) ℝ) - ((A * Aᵀ) * (A * Aᵀ)⁻¹) * A := by
      rw [nullSpaceProjector_def, Matrix.mul_sub]
      simp only [Matrix.mul_assoc]
    _ = A - (1 : Matrix (Fin m) (Fin m) ℝ) * A := by
      rw [Matrix.mul_one, Matrix.mul_nonsing_inv _ hdet]
    _ = 0 := by rw [Matrix.one_mul, sub_self]

/-- When `A * Aᵀ` is positive definite, `nullSpaceProjector A` is idempotent:
`nullSpaceProjector A * nullSpaceProjector A = nullSpaceProjector A`. -/
theorem nullSpaceProjector_mul_self {A : Matrix (Fin m) (Fin n) ℝ} (hAA : (A * Aᵀ).PosDef) :
    nullSpaceProjector A * nullSpaceProjector A = nullSpaceProjector A := by
  calc
    nullSpaceProjector A * nullSpaceProjector A =
        (1 : Matrix (Fin n) (Fin n) ℝ) * nullSpaceProjector A -
          (Aᵀ * (A * Aᵀ)⁻¹) * (A * nullSpaceProjector A) := by
      nth_rw 1 [nullSpaceProjector_def]
      rw [Matrix.sub_mul, Matrix.mul_assoc]
    _ = nullSpaceProjector A := by
      rw [Matrix.one_mul, mul_nullSpaceProjector hAA, Matrix.mul_zero, sub_zero]

/-- When `A * Aᵀ` is positive definite, `Papers.arxiv_2604_09252.nullSpaceProjector A` is positive
semidefinite. -/
theorem posSemidef_nullSpaceProjector {A : Matrix (Fin m) (Fin n) ℝ} (hAA : (A * Aᵀ).PosDef) :
    (nullSpaceProjector A).PosSemidef := by
  have hfact : nullSpaceProjector A = (nullSpaceProjector A)ᴴ * nullSpaceProjector A := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, (isSymm_nullSpaceProjector A).eq,
      nullSpaceProjector_mul_self hAA]
  rw [hfact]
  exact Matrix.posSemidef_conjTranspose_mul_self (nullSpaceProjector A)

/-- Woodbury matrix identity for `(1 + kd • (Aᵀ * A))⁻¹` at nonnegative derivative gain `0 ≤ kd`:
$(I_n + k_d A^\top A)^{-1} = I_n - k_d A^\top (I_m + k_d A A^\top)^{-1} A$. -/
theorem inv_one_add_smul_transpose_mul (A : Matrix (Fin m) (Fin n) ℝ) {kd : ℝ} (hkd : 0 ≤ kd) :
    (1 + kd • (Aᵀ * A))⁻¹ = 1 - kd • (Aᵀ * (1 + kd • (A * Aᵀ))⁻¹ * A) := by
  have hpsd1 : (Aᵀ * A).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self A
  have hpsd2 : (A * Aᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
      Matrix.posSemidef_conjTranspose_mul_self Aᵀ
  let M : Matrix (Fin n) (Fin n) ℝ := 1 + kd • (Aᵀ * A)
  let N : Matrix (Fin m) (Fin m) ℝ := 1 + kd • (A * Aᵀ)
  have hMdet : IsUnit M.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.PosDef.one.add_posSemidef (hpsd1.smul hkd)).isUnit
  have hNdet : IsUnit N.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.PosDef.one.add_posSemidef (hpsd2.smul hkd)).isUnit
  have hmul : M * (1 - kd • (Aᵀ * N⁻¹ * A)) = 1 := by
    have hinner : M * (Aᵀ * N⁻¹ * A) = Aᵀ * A := by
      calc
        M * (Aᵀ * N⁻¹ * A) =
            (1 : Matrix (Fin n) (Fin n) ℝ) * (Aᵀ * N⁻¹ * A) +
              kd • ((Aᵀ * A) * (Aᵀ * N⁻¹ * A)) := by rw [Matrix.add_mul, Matrix.smul_mul]
        _ = Aᵀ * ((1 : Matrix (Fin m) (Fin m) ℝ) * (N⁻¹ * A)) +
              Aᵀ * ((kd • (A * Aᵀ)) * (N⁻¹ * A)) := by
          rw [Matrix.one_mul, Matrix.one_mul]
          simp only [Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_smul]
        _ = Aᵀ * ((N * N⁻¹) * A) := by rw [← Matrix.mul_add, ← Matrix.add_mul, Matrix.mul_assoc]
        _ = Aᵀ * A := by rw [Matrix.mul_nonsing_inv N hNdet, Matrix.one_mul]
    calc
      M * (1 - kd • (Aᵀ * N⁻¹ * A)) = M * 1 - kd • (M * (Aᵀ * N⁻¹ * A)) := by
        rw [Matrix.mul_sub, Matrix.mul_smul]
      _ = 1 := by rw [Matrix.mul_one, hinner, add_sub_cancel_right]
  calc
    M⁻¹ = M⁻¹ * (M * (1 - kd • (Aᵀ * N⁻¹ * A))) := by rw [hmul, Matrix.mul_one]
    _ = (M⁻¹ * M) * (1 - kd • (Aᵀ * N⁻¹ * A)) := (Matrix.mul_assoc _ _ _).symm
    _ = 1 - kd • (Aᵀ * N⁻¹ * A) := by rw [Matrix.nonsing_inv_mul M hMdet, Matrix.one_mul]

/-- Singular-perturbation limit of the inverse metric as the derivative gain $k_d \to \infty$:
when `A * Aᵀ` is positive definite, `(1 + kd • (Aᵀ * A))⁻¹` converges along `Filter.atTop` to
`Papers.arxiv_2604_09252.nullSpaceProjector A`. -/
theorem tendsto_inv_one_add_smul_transpose_mul_atTop {A : Matrix (Fin m) (Fin n) ℝ}
    (hAA : (A * Aᵀ).PosDef) :
    Tendsto (fun kd : ℝ ↦ (1 + kd • (Aᵀ * A))⁻¹) atTop (𝓝 (nullSpaceProjector A)) := by
  have hdetAA : (A * Aᵀ).det ≠ 0 :=
    IsUnit.ne_zero ((Matrix.isUnit_iff_isUnit_det _).mp hAA.isUnit)
  have hinv_cont : ContinuousAt Inv.inv (A * Aᵀ) :=
    continuousAt_matrix_inv (A * Aᵀ)
      (Ring.inverse_eq_inv' (G₀ := ℝ) ▸ continuousAt_inv₀ hdetAA)
  have haff : Continuous (fun s : ℝ ↦ s • (1 : Matrix (Fin m) (Fin m) ℝ) + A * Aᵀ) :=
    (continuous_id.smul continuous_const).add continuous_const
  have hQ0 := (haff.tendsto 0).comp tendsto_inv_atTop_zero
  rw [zero_smul, zero_add] at hQ0
  have hQ : Tendsto (fun kd : ℝ ↦ kd⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ) + A * Aᵀ)
      atTop (𝓝 (A * Aᵀ)) :=
    hQ0.congr fun _ ↦ rfl
  have hQinv : Tendsto (fun kd : ℝ ↦ (kd⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ) + A * Aᵀ)⁻¹)
      atTop (𝓝 (A * Aᵀ)⁻¹) :=
    hinv_cont.tendsto.comp hQ
  have hmap : Continuous
      (fun M : Matrix (Fin m) (Fin m) ℝ ↦ (1 : Matrix (Fin n) (Fin n) ℝ) - Aᵀ * M * A) :=
    continuous_const.sub ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const)
  have hlim : Tendsto
      (fun kd : ℝ ↦
        (1 : Matrix (Fin n) (Fin n) ℝ) -
          Aᵀ * (kd⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ) + A * Aᵀ)⁻¹ * A)
      atTop (𝓝 (nullSpaceProjector A)) := by
    rw [nullSpaceProjector_def]; exact (hmap.tendsto (A * Aᵀ)⁻¹).comp hQinv
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with kd hkd
  let N : Matrix (Fin m) (Fin m) ℝ := 1 + kd • (A * Aᵀ)
  let Q : Matrix (Fin m) (Fin m) ℝ := kd⁻¹ • 1 + A * Aᵀ
  have hNdet : IsUnit N.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.PosDef.one.add_posSemidef (hAA.posSemidef.smul hkd.le)).isUnit
  have hQdet : IsUnit Q.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      ((Matrix.PosDef.one.smul (inv_pos.mpr hkd)).add_posSemidef hAA.posSemidef).isUnit
  have hkdQ : kd • Q = N := by simp [Q, N, smul_add, smul_smul, mul_inv_cancel₀ hkd.ne']
  have hscale : kd • N⁻¹ = Q⁻¹ := by
    have hprod : (kd • N⁻¹) * Q = 1 := by
      rw [Matrix.smul_mul, ← Matrix.mul_smul, hkdQ, Matrix.nonsing_inv_mul N hNdet]
    calc
      kd • N⁻¹ = (kd • N⁻¹) * (Q * Q⁻¹) := by rw [Matrix.mul_nonsing_inv Q hQdet, Matrix.mul_one]
      _ = ((kd • N⁻¹) * Q) * Q⁻¹ := (Matrix.mul_assoc _ _ _).symm
      _ = Q⁻¹ := by rw [hprod, Matrix.one_mul]
  rw [inv_one_add_smul_transpose_mul A hkd.le]
  change 1 - Aᵀ * Q⁻¹ * A = 1 - kd • (Aᵀ * N⁻¹ * A)
  rw [← hscale, Matrix.mul_smul, Matrix.smul_mul]

end NullSpaceProjector

end Papers.arxiv_2604_09252
