module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunan Wang, Jizhou Yan, Chuxiong Hu, Zeyang
   Li, "Reachability-Augmented Dual Dynamic Programming for Optimal Path Parameterization",
   arXiv:2605.19089v2 (2026-10-30), https://arxiv.org/abs/2605.19089v2. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2605_19089.Problem
public import TauCeti.Analysis.Convex.Polyhedron.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Applicability of Optimal Path Parameterization: Kinematics, Dynamics, Friction & Objectives

Formalizes Appendix A (`app:applicability`) of `arXiv:2605.19089v2` (`2026-10-30`) under standard
Lean axioms:

1. **Coordinates (`eq:ocp_time_dynamics`, `eq:state_control_relation`)**: `speedSqHalf`,
   `sqrt_two_mul_speedSqHalf`, `paramRate_eq_timeAccel`, `paramJerkControl_eq_timeJerk_div`, and
   `paramStateControl_on_Ioo` (`\dot{s}(t) > 0` on `(0, t_\text{f})`).
2. **Example 1 — Manipulator dynamics & friction (`eq:robot_dynamics`, `eq:velocity`,
   `eq:acceleration`)**: `pathVelocity_eq`, `pathAcceleration_eq`, `manipulatorTorque`,
   `paramTorqueAffine`, `manipulatorTorque_eq_paramTorqueAffine`, `coulombFriction`,
   `viscousFriction`, `manipulatorTorqueWithFriction`, `paramTorqueWithFriction`,
   `manipulatorTorqueWithFriction_eq_paramTorque`, `paramTorqueWithCoulombAffine`,
   `isConvexPolyhedron_paramTorqueWithCoulomb_box`, `convex_paramTorqueWithCoulomb_box`, and
   `exists_viscousFriction_torque_box_not_convex`.
3. **Example 2 — Axial jerk & DC maps (`eq:jerk_constraint`)**: `pathJerk_eq`,
   `jerk_box_iff_div_sqrt`, `convexOn_inv_sqrt_two_mul`, `concaveOn_neg_div_sqrt_two_mul`,
   `regInvSqrt`, `jerkUpperDcFun`, `jerkLowerDcFun`.
4. **Example 3 — Objectives & convexity (`eq:objective_time`, `eq:objective_thermal`,
   `eq:objective_torque_variation`)**: `timeObjective_change_of_variables`,
   `timeObjective_change_of_variables_subinterval`, `thermalObjective_change_of_variables`,
   `torqueVariationObjective_change_of_variables`; convexity without viscous friction for thermal
   integrands (`convexOn_thermalIntegrand`, `convexOn_thermalIntegrand_add_const`,
   `convexOn_manipulatorThermalIntegrand_withCoulomb`) and torque variation
   (`convexOn_affine_torqueVariation`, `convexOn_paramTorqueWithCoulomb_variation`); and viscous
   non-convexity witnesses (`exists_viscousFriction_thermalIntegrand_not_convexOn`,
   `exists_viscousFriction_torqueVariation_not_convexOn`).
5. **Discretization summary (`document.tex:1094`)**: `discretized_leftLimit_mixCon_eq`,
   `discretized_leftLimit_mixCon_eq_of_pos`, `discretized_stage_integral_eq`.

## Source correspondence & errata

`document.tex` (`arXiv:2605.19089v2`, `2026-10-30`), Appendix A
(`\label{app:applicability}`, lines 996–1096). Source discrepancies: None.
-/

public section

noncomputable section

open Filter Set
open scoped Topology Affine

namespace Papers.arxiv_2605_19089

/-! ### 1. Time-to-Parameter Coordinate Transformation (Eq. 28) -/

section TimeToParameter

/-- Squared-speed coordinate `x_1 = (1 / 2) * sDot^2` mapping path rate `sDot` to the first
parameter-domain state coordinate. -/
def speedSqHalf (sDot : ℝ) : ℝ := (1 / 2 : ℝ) * sDot ^ 2

theorem speedSqHalf_def : speedSqHalf = fun sDot : ℝ ↦ (1 / 2 : ℝ) * sDot ^ 2 := by rfl

@[simp, grind =] theorem speedSqHalf_apply (sDot : ℝ) :
    speedSqHalf sDot = (1 / 2 : ℝ) * sDot ^ 2 := by rfl

theorem speedSqHalf_nonneg (sDot : ℝ) : 0 ≤ speedSqHalf sDot := by
  rw [speedSqHalf_apply]
  positivity

/-- Recovering nonnegative path rate `sDot` from `speedSqHalf sDot` via `\sqrt{2 x_1} = \dot{s}`. -/
theorem sqrt_two_mul_speedSqHalf {sDot : ℝ} (hsDot : 0 ≤ sDot) :
    Real.sqrt (2 * speedSqHalf sDot) = sDot := by
  have hsq : 2 * speedSqHalf sDot = sDot ^ 2 := by
    rw [speedSqHalf_apply]
    ring
  rw [hsq, Real.sqrt_sq hsDot]

/-- First parameter derivative `x_2(s(t)) = x_1'(s(t))` equals time acceleration `\ddot{s}(t)`
whenever `x_1(s(\tau)) = \frac{1}{2}\dot{s}(\tau)^2` and `\dot{s}(t) > 0`. -/
theorem paramRate_eq_timeAccel {s sDot sDDot x₁ x₂ : ℝ → ℝ} {t : ℝ}
    (hx₁ : ∀ τ, x₁ (s τ) = (1 / 2 : ℝ) * (sDot τ) ^ 2)
    (hs : HasDerivAt s (sDot t) t)
    (hsDot : HasDerivAt sDot (sDDot t) t)
    (hx₁' : HasDerivAt x₁ (x₂ (s t)) (s t))
    (hpos : 0 < sDot t) :
    x₂ (s t) = sDDot t := by
  have hL : HasDerivAt (fun τ ↦ x₁ (s τ)) (x₂ (s t) * sDot t) t := hx₁'.comp t hs
  have hR : HasDerivAt (fun τ ↦ (1 / 2 : ℝ) * (sDot τ) ^ 2)
      ((1 / 2 : ℝ) * (2 * sDot t ^ (2 - 1) * sDDot t)) t :=
    (hsDot.pow 2).const_mul (1 / 2 : ℝ)
  have hR' : HasDerivAt (fun τ ↦ x₁ (s τ)) ((1 / 2 : ℝ) * (2 * sDot t ^ (2 - 1) * sDDot t)) t := by
    simpa only [← hx₁] using hR
  have heq : x₂ (s t) * sDot t = (1 / 2 : ℝ) * (2 * sDot t ^ (2 - 1) * sDDot t) :=
    hL.unique hR'
  have hne : sDot t ≠ 0 := hpos.ne'
  apply mul_right_cancel₀ hne
  linarith

/-- Second parameter derivative `x_3(s(t)) = x_2'(s(t))` equals `\dddot{s}(t) / \dot{s}(t)`
along a strictly increasing time parameterization. -/
theorem paramJerkControl_eq_timeJerk_div {s sDot sDDot sDDDot x₁ x₂ x₃ : ℝ → ℝ} {t : ℝ}
    (hx₁ : ∀ τ, x₁ (s τ) = (1 / 2 : ℝ) * (sDot τ) ^ 2)
    (hs : ∀ τ, HasDerivAt s (sDot τ) τ)
    (hsDot : ∀ τ, HasDerivAt sDot (sDDot τ) τ)
    (hsDDot : HasDerivAt sDDot (sDDDot t) t)
    (hx₁' : ∀ τ, HasDerivAt x₁ (x₂ (s τ)) (s τ))
    (hx₂' : HasDerivAt x₂ (x₃ (s t)) (s t))
    (hpos : ∀ τ, 0 < sDot τ) :
    x₃ (s t) = sDDDot t / sDot t := by
  have hx₂_eq : ∀ τ, x₂ (s τ) = sDDot τ := fun τ ↦
    paramRate_eq_timeAccel hx₁ (hs τ) (hsDot τ) (hx₁' τ) (hpos τ)
  have hL : HasDerivAt (fun τ ↦ x₂ (s τ)) (x₃ (s t) * sDot t) t := hx₂'.comp t (hs t)
  have hfun : (fun τ ↦ x₂ (s τ)) = sDDot := funext hx₂_eq
  have hR : HasDerivAt (fun τ ↦ x₂ (s τ)) (sDDDot t) t := hfun ▸ hsDDot
  have heq : x₃ (s t) * sDot t = sDDDot t := hL.unique hR
  exact eq_div_of_mul_eq (hpos t).ne' heq

/-- Open-interval coordinate relations `x_2(s(t)) = \ddot{s}(t)` and
`x_3(s(t)) = \dddot{s}(t) / \dot{s}(t)` on `(0, t_f)`, matching the open-interval positivity
constraint `\dot{s}(t) > 0` for `t \in (0, t_f)` (`eq:ocp_time_dynamics`, `document.tex:1003,1009`)
and allowing stationary boundary rates at `t = 0` and `t = t_f`. -/
theorem paramStateControl_on_Ioo {s sDot sDDot sDDDot x₁ x₂ x₃ : ℝ → ℝ} {tf t : ℝ}
    (ht : t ∈ Ioo 0 tf)
    (hx₁ : ∀ τ ∈ Ioo 0 tf, x₁ (s τ) = (1 / 2 : ℝ) * (sDot τ) ^ 2)
    (hs : ∀ τ ∈ Ioo 0 tf, HasDerivAt s (sDot τ) τ)
    (hsDot : ∀ τ ∈ Ioo 0 tf, HasDerivAt sDot (sDDot τ) τ)
    (hsDDot : HasDerivAt sDDot (sDDDot t) t)
    (hx₁' : ∀ τ ∈ Ioo 0 tf, HasDerivAt x₁ (x₂ (s τ)) (s τ))
    (hx₂' : HasDerivAt x₂ (x₃ (s t)) (s t))
    (hpos : ∀ τ ∈ Ioo 0 tf, 0 < sDot τ) :
    x₂ (s t) = sDDot t ∧ x₃ (s t) = sDDDot t / sDot t := by
  have hnhds : Ioo 0 tf ∈ 𝓝 t := isOpen_Ioo.mem_nhds ht
  have hx₂_loc : ∀ τ ∈ Ioo 0 tf, x₂ (s τ) = sDDot τ := by
    intro τ hτ
    have hmem : Ioo 0 tf ∈ 𝓝 τ := isOpen_Ioo.mem_nhds hτ
    have hL : HasDerivAt (fun u ↦ x₁ (s u)) (x₂ (s τ) * sDot τ) τ := (hx₁' τ hτ).comp τ (hs τ hτ)
    have hR0 : HasDerivAt (fun u ↦ (1 / 2 : ℝ) * (sDot u) ^ 2)
        ((1 / 2 : ℝ) * (2 * sDot τ ^ (2 - 1) * sDDot τ)) τ :=
      ((hsDot τ hτ).pow 2).const_mul (1 / 2 : ℝ)
    have hR : HasDerivAt (fun u ↦ x₁ (s u))
        ((1 / 2 : ℝ) * (2 * sDot τ ^ (2 - 1) * sDDot τ)) τ :=
      hR0.congr_of_eventuallyEq (Filter.eventually_of_mem hmem fun u hu ↦ hx₁ u hu)
    have heq := hL.unique hR
    apply mul_right_cancel₀ (hpos τ hτ).ne'
    linarith
  refine ⟨hx₂_loc t ht, ?_⟩
  have hL : HasDerivAt (fun u ↦ x₂ (s u)) (x₃ (s t) * sDot t) t := hx₂'.comp t (hs t ht)
  have hR : HasDerivAt (fun u ↦ x₂ (s u)) (sDDDot t) t :=
    hsDDot.congr_of_eventuallyEq (Filter.eventually_of_mem hnhds fun u hu ↦ hx₂_loc u hu)
  exact eq_div_of_mul_eq (hpos t ht).ne' (hL.unique hR)

end TimeToParameter

/-! ### 2. Example 1: Velocity, Acceleration, and Manipulator Dynamics with Friction -/

section ManipulatorKinematicsAndTorque

/-- Axial velocity chain rule `\dot{q}(t) = \sqrt{2 x_1} \, q'(s(t))` along a configuration path
`q : ℝ → ℝ^n`. -/
theorem pathVelocity_eq {n : ℕ} {q q' : ℝ → EuclideanSpace ℝ (Fin n)} {s sDot : ℝ → ℝ}
    {t x₁ : ℝ}
    (hq : HasDerivAt q (q' (s t)) (s t))
    (hs : HasDerivAt s (sDot t) t)
    (hsDot_nonneg : 0 ≤ sDot t)
    (hx₁ : x₁ = (1 / 2 : ℝ) * (sDot t) ^ 2) :
    HasDerivAt (fun τ ↦ q (s τ)) (Real.sqrt (2 * x₁) • q' (s t)) t := by
  have hsqrt : Real.sqrt (2 * x₁) = sDot t := by
    rw [hx₁, show (2 : ℝ) * ((1 / 2 : ℝ) * (sDot t) ^ 2) = (sDot t) ^ 2 by ring,
      Real.sqrt_sq hsDot_nonneg]
  rw [hsqrt]
  exact hq.scomp t hs

/-- Axial acceleration chain rule `\ddot{q}(t) = 2 x_1 \, q''(s(t)) + x_2 \, q'(s(t))` along a
configuration path `q : ℝ → ℝ^n`. -/
theorem pathAcceleration_eq {n : ℕ} {q' q'' : ℝ → EuclideanSpace ℝ (Fin n)}
    {s sDot sDDot : ℝ → ℝ} {t x₁ x₂ : ℝ}
    (hq' : HasDerivAt q' (q'' (s t)) (s t))
    (hs : HasDerivAt s (sDot t) t)
    (hsDot : HasDerivAt sDot (sDDot t) t)
    (hx₁ : x₁ = (1 / 2 : ℝ) * (sDot t) ^ 2)
    (hx₂ : x₂ = sDDot t) :
    HasDerivAt (fun τ ↦ sDot τ • q' (s τ)) ((2 * x₁) • q'' (s t) + x₂ • q' (s t)) t := by
  have hcomp : HasDerivAt (fun τ ↦ q' (s τ)) (sDot t • q'' (s t)) t := hq'.scomp t hs
  have hprod := hsDot.smul hcomp
  convert hprod using 1
  rw [smul_smul, hx₁, hx₂]
  have hcoef : (2 : ℝ) * ((1 / 2 : ℝ) * (sDot t) ^ 2) = sDot t * sDot t := by ring
  rw [hcoef, add_comm]

/-- Time-domain rigid-body manipulator inverse-dynamics torque
`\tau = M(q)\ddot{q} + C(q, \dot{q})\dot{q} + g(q)`, where `C(q, \dot{q})` is linear in `\dot{q}`
and hence `(\dot{q}, \dot{q}) \mapsto C(q, \dot{q})\dot{q}` is bilinear in velocity. -/
def manipulatorTorque {n : ℕ}
    (M : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (C : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (g qVel qAcc : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  M qAcc + C qVel qVel + g

theorem manipulatorTorque_def {n : ℕ}
    (M : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (C : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n)) :
    manipulatorTorque M C g = fun qVel qAcc ↦ M qAcc + C qVel qVel + g := by rfl

@[simp, grind =] theorem manipulatorTorque_apply {n : ℕ}
    (M : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (C : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (g qVel qAcc : EuclideanSpace ℝ (Fin n)) :
    manipulatorTorque M C g qVel qAcc = M qAcc + C qVel qVel + g := by rfl

/-- Linear part `(x_1, x_2) \mapsto M(2 x_1 q'' + x_2 q') + 2 x_1 C(q, q') q'` of the
parameter-domain manipulator torque map. -/
private def paramTorqueLinear {n : ℕ}
    (M : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (C : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (q1 q2 : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x := M ((2 * x.ofLp 0) • q2 + x.ofLp 1 • q1) + (2 * x.ofLp 0) • C q1 q1
  map_add' x y := by
    change M ((2 * (x.ofLp 0 + y.ofLp 0)) • q2 + (x.ofLp 1 + y.ofLp 1) • q1) +
        (2 * (x.ofLp 0 + y.ofLp 0)) • C q1 q1 = _
    simp only [mul_add, add_smul, map_add]; abel
  map_smul' c x := by
    simp only [RingHom.id_apply]
    change M ((2 * (c * x.ofLp 0)) • q2 + (c * x.ofLp 1) • q1) +
        (2 * (c * x.ofLp 0)) • C q1 q1 = _
    rw [show (2 * (c * x.ofLp 0)) • q2 = c • ((2 * x.ofLp 0) • q2) by rw [smul_smul]; ring_nf,
      show (c * x.ofLp 1) • q1 = c • (x.ofLp 1 • q1) by rw [smul_smul],
      show (2 * (c * x.ofLp 0)) • C q1 q1 = c • ((2 * x.ofLp 0) • C q1 q1) by
        rw [smul_smul]; ring_nf,
      ← smul_add, map_smul, ← smul_add]

/-- Parameter-domain manipulator torque as an affine map of `x = (x_1, x_2) \in \mathbb{R}^2`:
`x \mapsto M(2 x_1 q'' + x_2 q') + 2 x_1 C(q, q') q' + g`. -/
def paramTorqueAffine {n : ℕ}
    (M : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (C : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (g q1 q2 : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x := M ((2 * x.ofLp 0) • q2 + x.ofLp 1 • q1) + (2 * x.ofLp 0) • C q1 q1 + g
  linear := paramTorqueLinear M C q1 q2
  map_vadd' p v := by
    change M ((2 * (v.ofLp 0 + p.ofLp 0)) • q2 + (v.ofLp 1 + p.ofLp 1) • q1) +
        (2 * (v.ofLp 0 + p.ofLp 0)) • C q1 q1 + g =
      (M ((2 * v.ofLp 0) • q2 + v.ofLp 1 • q1) + (2 * v.ofLp 0) • C q1 q1) +
        (M ((2 * p.ofLp 0) • q2 + p.ofLp 1 • q1) + (2 * p.ofLp 0) • C q1 q1 + g)
    simp only [mul_add, add_smul, map_add]; abel

theorem paramTorqueAffine_def {n : ℕ}
    (M : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (C : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (g q1 q2 : EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin 2)) :
    paramTorqueAffine M C g q1 q2 x =
      M ((2 * x.ofLp 0) • q2 + x.ofLp 1 • q1) + (2 * x.ofLp 0) • C q1 q1 + g := by rfl

@[simp, grind =] theorem paramTorqueAffine_apply {n : ℕ}
    (M : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (C : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (g q1 q2 : EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin 2)) :
    paramTorqueAffine M C g q1 q2 x =
      M ((2 * x.ofLp 0) • q2 + x.ofLp 1 • q1) + (2 * x.ofLp 0) • C q1 q1 + g := by rfl

/-- Equivalence of time-domain manipulator torque and the affine parameter-domain map
`paramTorqueAffine` whenever `x_1 \ge 0`, `\dot{q} = \sqrt{2 x_1} \, q'`, and
`\ddot{q} = 2 x_1 \, q'' + x_2 \, q'`. -/
theorem manipulatorTorque_eq_paramTorqueAffine {n : ℕ}
    (M : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (C : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (g q1 q2 qVel qAcc : EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin 2))
    (hx₀ : 0 ≤ x.ofLp 0)
    (hqVel : qVel = Real.sqrt (2 * x.ofLp 0) • q1)
    (hqAcc : qAcc = (2 * x.ofLp 0) • q2 + x.ofLp 1 • q1) :
    manipulatorTorque M C g qVel qAcc = paramTorqueAffine M C g q1 q2 x := by
  have hsq : Real.sqrt (2 * x.ofLp 0) * Real.sqrt (2 * x.ofLp 0) = 2 * x.ofLp 0 :=
    Real.mul_self_sqrt (by positivity)
  rw [manipulatorTorque_apply, paramTorqueAffine_apply, hqVel, hqAcc]
  simp only [map_smul, LinearMap.smul_apply, smul_smul, hsq]

/-- Symmetric box bounds `[-vMax, vMax]` on axial velocity `q'_i \sqrt{2 x_1}` are equivalent,
for `x_1 \ge 0` and `vMax \ge 0`, to the linear inequality `2 (q'_i)^2 x_1 \le vMax^2`. -/
theorem axialVelocity_box_iff_linear {q1_i x₁ vMax : ℝ} (hx₁ : 0 ≤ x₁) (hvMax : 0 ≤ vMax) :
    -vMax ≤ q1_i * Real.sqrt (2 * x₁) ∧ q1_i * Real.sqrt (2 * x₁) ≤ vMax ↔
      2 * q1_i ^ 2 * x₁ ≤ vMax ^ 2 := by
  rw [← abs_le, ← sq_le_sq₀ (abs_nonneg _) hvMax, sq_abs, mul_pow,
    Real.sq_sqrt (by positivity : 0 ≤ 2 * x₁)]
  ring_nf

/-- Box bounds `[aMin, aMax]` on axial acceleration `2 q''_i x_1 + q'_i x_2` are equivalent to a
pair of affine inequalities in `(x_1, x_2)`. -/
theorem axialAcceleration_box_iff_affine (q1_i q2_i x₁ x₂ aMin aMax : ℝ) :
    aMin ≤ 2 * q2_i * x₁ + q1_i * x₂ ∧ 2 * q2_i * x₁ + q1_i * x₂ ≤ aMax ↔
      2 * q2_i * x₁ + q1_i * x₂ - aMax ≤ 0 ∧ aMin - 2 * q2_i * x₁ - q1_i * x₂ ≤ 0 := by
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

private lemma smul_pos_sign_iff {n : ℕ} {c : ℝ} (hc : 0 < c)
    (qDot : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (0 < (c • qDot).ofLp i ↔ 0 < qDot.ofLp i) ∧
      ((c • qDot).ofLp i < 0 ↔ qDot.ofLp i < 0) := by
  change (0 < c * qDot.ofLp i ↔ 0 < qDot.ofLp i) ∧ (c * qDot.ofLp i < 0 ↔ qDot.ofLp i < 0)
  exact ⟨mul_pos_iff_of_pos_left hc, ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩⟩

/-- Componentwise directionally asymmetric Coulomb friction `\tau_{\mathrm{c}}(\dot{q})`:
`\tau_{c,i}^+` when `\dot{q}_i > 0`, `0` when `\dot{q}_i = 0`, and `-\tau_{c,i}^-` when
`\dot{q}_i < 0` (`document.tex:1037-1045`). -/
def coulombFriction {n : ℕ} (τCPos τCNeg : Fin n → ℝ)
    (qDot : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦
    if 0 < qDot.ofLp i then τCPos i else if qDot.ofLp i < 0 then -τCNeg i else 0

theorem coulombFriction_def {n : ℕ} (τCPos τCNeg : Fin n → ℝ)
    (qDot : EuclideanSpace ℝ (Fin n)) :
    coulombFriction τCPos τCNeg qDot =
      WithLp.toLp 2 fun i : Fin n ↦
        if 0 < qDot.ofLp i then τCPos i else if qDot.ofLp i < 0 then -τCNeg i else 0 := by rfl

@[simp, grind =] theorem coulombFriction_apply {n : ℕ} (τCPos τCNeg : Fin n → ℝ)
    (qDot : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (coulombFriction τCPos τCNeg qDot).ofLp i =
      if 0 < qDot.ofLp i then τCPos i else if qDot.ofLp i < 0 then -τCNeg i else 0 := by rfl

@[simp] theorem coulombFriction_zero_coeffs {n : ℕ} (qDot : EuclideanSpace ℝ (Fin n)) :
    coulombFriction (0 : Fin n → ℝ) (0 : Fin n → ℝ) qDot = 0 := by
  ext i; simp [coulombFriction_apply]

/-- Positive-scalar invariance of Coulomb friction: for `0 < c`,
`\tau_{\mathrm{c}}(c \dot{q}) = \tau_{\mathrm{c}}(\dot{q})`. -/
theorem coulombFriction_smul_pos {n : ℕ} (τCPos τCNeg : Fin n → ℝ)
    {c : ℝ} (hc : 0 < c) (qDot : EuclideanSpace ℝ (Fin n)) :
    coulombFriction τCPos τCNeg (c • qDot) = coulombFriction τCPos τCNeg qDot := by
  ext i
  obtain ⟨hpos, hneg⟩ := smul_pos_sign_iff hc qDot i
  simp only [coulombFriction_apply, hpos, hneg]

/-- Componentwise directionally asymmetric viscous friction `\tau_{\mathrm{v}}(\dot{q})`:
`F_{v,i}^+ \dot{q}_i` when `\dot{q}_i > 0`, `0` when `\dot{q}_i = 0`, and `F_{v,i}^- \dot{q}_i`
when `\dot{q}_i < 0` (`document.tex:1037-1045`). -/
def viscousFriction {n : ℕ} (fvPos fvNeg : Fin n → ℝ)
    (qDot : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦
    if 0 < qDot.ofLp i then fvPos i * qDot.ofLp i
    else if qDot.ofLp i < 0 then fvNeg i * qDot.ofLp i
    else 0

theorem viscousFriction_def {n : ℕ} (fvPos fvNeg : Fin n → ℝ)
    (qDot : EuclideanSpace ℝ (Fin n)) :
    viscousFriction fvPos fvNeg qDot =
      WithLp.toLp 2 fun i : Fin n ↦
        if 0 < qDot.ofLp i then fvPos i * qDot.ofLp i
        else if qDot.ofLp i < 0 then fvNeg i * qDot.ofLp i
        else 0 := by rfl

@[simp, grind =] theorem viscousFriction_apply {n : ℕ} (fvPos fvNeg : Fin n → ℝ)
    (qDot : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (viscousFriction fvPos fvNeg qDot).ofLp i =
      if 0 < qDot.ofLp i then fvPos i * qDot.ofLp i
      else if qDot.ofLp i < 0 then fvNeg i * qDot.ofLp i
      else 0 := by rfl

@[simp] theorem viscousFriction_zero_coeffs {n : ℕ} (qDot : EuclideanSpace ℝ (Fin n)) :
    viscousFriction (0 : Fin n → ℝ) (0 : Fin n → ℝ) qDot = 0 := by
  ext i; simp [viscousFriction_apply]

/-- Positive-homogeneity of viscous friction: for `0 < c`,
`\tau_{\mathrm{v}}(c \dot{q}) = c \tau_{\mathrm{v}}(\dot{q})`. -/
theorem viscousFriction_smul_pos {n : ℕ} (fvPos fvNeg : Fin n → ℝ)
    {c : ℝ} (hc : 0 < c) (qDot : EuclideanSpace ℝ (Fin n)) :
    viscousFriction fvPos fvNeg (c • qDot) = c • viscousFriction fvPos fvNeg qDot := by
  ext i
  obtain ⟨hpos, hneg⟩ := smul_pos_sign_iff hc qDot i
  change (viscousFriction fvPos fvNeg (c • qDot)).ofLp i =
    c * (viscousFriction fvPos fvNeg qDot).ofLp i
  simp only [viscousFriction_apply, hpos, hneg]
  change (if 0 < qDot.ofLp i then fvPos i * (c * qDot.ofLp i)
      else if qDot.ofLp i < 0 then fvNeg i * (c * qDot.ofLp i) else 0) =
    c * (if 0 < qDot.ofLp i then fvPos i * qDot.ofLp i
      else if qDot.ofLp i < 0 then fvNeg i * qDot.ofLp i else 0)
  split_ifs <;> ring

/-- Any box constraint `{ x | ∀ i, \tau_{\min,i} \le (\tau(x))_i \le \tau_{\max,i} }` for an
affine map `\tau : \mathbb{R}^d \to \mathbb{R}^n` is a convex polyhedron. -/
theorem isConvexPolyhedron_affine_box {d n : ℕ}
    (τ : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin n)) (τMin τMax : Fin n → ℝ) :
    TauCeti.IsConvexPolyhedron { x : EuclideanSpace ℝ (Fin d) |
      ∀ i, τMin i ≤ (τ x).ofLp i ∧ (τ x).ofLp i ≤ τMax i } := by
  let coord (i : Fin n) : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] ℝ :=
    ({ toFun := fun v ↦ v.ofLp i
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ).toAffineMap
  let half : Fin n ⊕ Fin n → EuclideanSpace ℝ (Fin d) →ᴬ[ℝ] ℝ
    | Sum.inl i =>
        let g := (coord i).comp τ - AffineMap.const ℝ _ (τMax i)
        { toAffineMap := g, cont := g.continuous_of_finiteDimensional }
    | Sum.inr i =>
        let g := AffineMap.const ℝ _ (τMin i) - (coord i).comp τ
        { toAffineMap := g, cont := g.continuous_of_finiteDimensional }
  have heq : { x : EuclideanSpace ℝ (Fin d) |
      ∀ i, τMin i ≤ (τ x).ofLp i ∧ (τ x).ofLp i ≤ τMax i } =
      { x : EuclideanSpace ℝ (Fin d) | ∀ k, half k x ≤ 0 } := by
    ext x
    simp only [Set.mem_ofPred_eq, Sum.forall, half]
    refine ⟨fun h ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩, fun ⟨hhi, hlo⟩ i ↦ ?_⟩
    · change (τ x).ofLp i - τMax i ≤ 0; linarith [(h i).2]
    · change τMin i - (τ x).ofLp i ≤ 0; linarith [(h i).1]
    · have h1 : (τ x).ofLp i - τMax i ≤ 0 := hhi i
      have h2 : τMin i - (τ x).ofLp i ≤ 0 := hlo i
      exact ⟨by linarith, by linarith⟩
  rw [heq]
  exact TauCeti.isConvexPolyhedron_setOf_forall half

section ManipulatorFriction
variable {n : ℕ}
  (M : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
  (C : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
  (g : EuclideanSpace ℝ (Fin n))

/-- Full rigid-body manipulator inverse-dynamics torque including directional Coulomb and viscous
friction (`eq:robot_dynamics`, `document.tex:1034`):
`\tau = M(q)\ddot{q} + C(q, \dot{q})\dot{q} + g(q) + \tau_{\mathrm{c}}(\dot{q}) +
\tau_{\mathrm{v}}(\dot{q})`. -/
def manipulatorTorqueWithFriction (τCPos τCNeg fvPos fvNeg : Fin n → ℝ)
    (qVel qAcc : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  manipulatorTorque M C g qVel qAcc + coulombFriction τCPos τCNeg qVel +
    viscousFriction fvPos fvNeg qVel

theorem manipulatorTorqueWithFriction_def (τCPos τCNeg fvPos fvNeg : Fin n → ℝ) :
    manipulatorTorqueWithFriction M C g τCPos τCNeg fvPos fvNeg = fun qVel qAcc ↦
      manipulatorTorque M C g qVel qAcc + coulombFriction τCPos τCNeg qVel +
        viscousFriction fvPos fvNeg qVel := by rfl

@[simp, grind =] theorem manipulatorTorqueWithFriction_apply
    (τCPos τCNeg fvPos fvNeg : Fin n → ℝ) (qVel qAcc : EuclideanSpace ℝ (Fin n)) :
    manipulatorTorqueWithFriction M C g τCPos τCNeg fvPos fvNeg qVel qAcc =
      manipulatorTorque M C g qVel qAcc + coulombFriction τCPos τCNeg qVel +
        viscousFriction fvPos fvNeg qVel := by rfl

theorem manipulatorTorqueWithFriction_zero_friction
    (qVel qAcc : EuclideanSpace ℝ (Fin n)) :
    manipulatorTorqueWithFriction M C g 0 0 0 0 qVel qAcc =
      manipulatorTorque M C g qVel qAcc := by simp

/-- Parameter-domain manipulator torque with directional Coulomb and viscous friction for
`\dot{s} > 0` (`document.tex:1053-1056`). -/
def paramTorqueWithFriction (q1 q2 : EuclideanSpace ℝ (Fin n))
    (τCPos τCNeg fvPos fvNeg : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin n) :=
  paramTorqueAffine M C g q1 q2 x + coulombFriction τCPos τCNeg q1 +
    Real.sqrt (2 * x.ofLp 0) • viscousFriction fvPos fvNeg q1

theorem paramTorqueWithFriction_def (q1 q2 : EuclideanSpace ℝ (Fin n))
    (τCPos τCNeg fvPos fvNeg : Fin n → ℝ) :
    paramTorqueWithFriction M C g q1 q2 τCPos τCNeg fvPos fvNeg = fun x ↦
      paramTorqueAffine M C g q1 q2 x + coulombFriction τCPos τCNeg q1 +
        Real.sqrt (2 * x.ofLp 0) • viscousFriction fvPos fvNeg q1 := by rfl

@[simp, grind =] theorem paramTorqueWithFriction_apply (q1 q2 : EuclideanSpace ℝ (Fin n))
    (τCPos τCNeg fvPos fvNeg : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    paramTorqueWithFriction M C g q1 q2 τCPos τCNeg fvPos fvNeg x =
      paramTorqueAffine M C g q1 q2 x + coulombFriction τCPos τCNeg q1 +
        Real.sqrt (2 * x.ofLp 0) • viscousFriction fvPos fvNeg q1 := by rfl

/-- Parameter-domain torque identity for `\dot{s} > 0` (`0 < x_1`), expressing full manipulator
dynamics with asymmetric Coulomb and viscous friction in terms of `(x_1, x_2)`
(`document.tex:1052-1056`). -/
theorem manipulatorTorqueWithFriction_eq_paramTorque (q1 q2 qVel qAcc : EuclideanSpace ℝ (Fin n))
    (τCPos τCNeg fvPos fvNeg : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (hx₀ : 0 < x.ofLp 0) (hqVel : qVel = Real.sqrt (2 * x.ofLp 0) • q1)
    (hqAcc : qAcc = (2 * x.ofLp 0) • q2 + x.ofLp 1 • q1) :
    manipulatorTorqueWithFriction M C g τCPos τCNeg fvPos fvNeg qVel qAcc =
      paramTorqueAffine M C g q1 q2 x + coulombFriction τCPos τCNeg q1 +
        Real.sqrt (2 * x.ofLp 0) • viscousFriction fvPos fvNeg q1 := by
  have hsqrt_pos : 0 < Real.sqrt (2 * x.ofLp 0) := Real.sqrt_pos.2 (by positivity)
  rw [manipulatorTorqueWithFriction_apply,
    manipulatorTorque_eq_paramTorqueAffine M C g q1 q2 qVel qAcc x hx₀.le hqVel hqAcc,
    hqVel, coulombFriction_smul_pos τCPos τCNeg hsqrt_pos q1,
    viscousFriction_smul_pos fvPos fvNeg hsqrt_pos q1]

/-- Affine parameter-domain torque map when viscous friction is omitted (`F_v^\pm = 0`),
retaining nonzero directionally asymmetric Coulomb friction `\tau_{\mathrm{c}}(q')`
(`document.tex:1057`). -/
def paramTorqueWithCoulombAffine (q1 q2 : EuclideanSpace ℝ (Fin n))
    (τCPos τCNeg : Fin n → ℝ) : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin n) :=
  paramTorqueAffine M C (g + coulombFriction τCPos τCNeg q1) q1 q2

theorem paramTorqueWithCoulombAffine_def (q1 q2 : EuclideanSpace ℝ (Fin n))
    (τCPos τCNeg : Fin n → ℝ) :
    paramTorqueWithCoulombAffine M C g q1 q2 τCPos τCNeg =
      paramTorqueAffine M C (g + coulombFriction τCPos τCNeg q1) q1 q2 := by rfl

@[simp, grind =] theorem paramTorqueWithCoulombAffine_apply (q1 q2 : EuclideanSpace ℝ (Fin n))
    (τCPos τCNeg : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    paramTorqueWithCoulombAffine M C g q1 q2 τCPos τCNeg x =
      paramTorqueAffine M C g q1 q2 x + coulombFriction τCPos τCNeg q1 := by
  simp only [paramTorqueWithCoulombAffine_def, paramTorqueAffine_apply, add_assoc]

theorem paramTorqueWithFriction_zero_viscous (q1 q2 : EuclideanSpace ℝ (Fin n))
    (τCPos τCNeg : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    paramTorqueWithFriction M C g q1 q2 τCPos τCNeg 0 0 x =
      paramTorqueWithCoulombAffine M C g q1 q2 τCPos τCNeg x := by simp

/-- Without viscous friction (`F_v^\pm = 0`), the full manipulator torque along `\dot{s} > 0`
equals the affine map `paramTorqueWithCoulombAffine` even with nonzero asymmetric Coulomb
friction. -/
theorem manipulatorTorqueWithFriction_eq_paramTorqueWithCoulombAffine
    (q1 q2 qVel qAcc : EuclideanSpace ℝ (Fin n)) (τCPos τCNeg : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (hx₀ : 0 < x.ofLp 0)
    (hqVel : qVel = Real.sqrt (2 * x.ofLp 0) • q1)
    (hqAcc : qAcc = (2 * x.ofLp 0) • q2 + x.ofLp 1 • q1) :
    manipulatorTorqueWithFriction M C g τCPos τCNeg 0 0 qVel qAcc =
      paramTorqueWithCoulombAffine M C g q1 q2 τCPos τCNeg x := by
  rw [manipulatorTorqueWithFriction_eq_paramTorque M C g q1 q2 qVel qAcc
      τCPos τCNeg 0 0 x hx₀ hqVel hqAcc, ← paramTorqueWithFriction_apply,
    paramTorqueWithFriction_zero_viscous]

/-- **Example 1 without viscous friction (`document.tex:1057`)**: even with nonzero asymmetric
Coulomb friction, the box torque constraint set is a convex polyhedron. -/
theorem isConvexPolyhedron_paramTorqueWithCoulomb_box (q1 q2 : EuclideanSpace ℝ (Fin n))
    (τCPos τCNeg τMin τMax : Fin n → ℝ) :
    TauCeti.IsConvexPolyhedron { x : EuclideanSpace ℝ (Fin 2) |
      ∀ i, τMin i ≤ (paramTorqueWithCoulombAffine M C g q1 q2 τCPos τCNeg x).ofLp i ∧
        (paramTorqueWithCoulombAffine M C g q1 q2 τCPos τCNeg x).ofLp i ≤ τMax i } :=
  isConvexPolyhedron_affine_box (paramTorqueWithCoulombAffine M C g q1 q2 τCPos τCNeg) τMin τMax

/-- **Example 1 without viscous friction (`document.tex:1057`)**: the box torque constraint set
with asymmetric Coulomb friction and no viscous friction is convex. -/
theorem convex_paramTorqueWithCoulomb_box (q1 q2 : EuclideanSpace ℝ (Fin n))
    (τCPos τCNeg τMin τMax : Fin n → ℝ) :
    Convex ℝ { x : EuclideanSpace ℝ (Fin 2) |
      ∀ i, τMin i ≤ (paramTorqueWithCoulombAffine M C g q1 q2 τCPos τCNeg x).ofLp i ∧
        (paramTorqueWithCoulombAffine M C g q1 q2 τCPos τCNeg x).ofLp i ≤ τMax i } :=
  (isConvexPolyhedron_paramTorqueWithCoulomb_box M C g q1 q2 τCPos τCNeg τMin τMax).convex

/-- Restriction of `convex_paramTorqueWithCoulomb_box` to `{ x | 0 < x_1 }` remains convex when
`F_v^\pm = 0`. -/
theorem convex_paramTorqueWithCoulomb_box_posSpeed (q1 q2 : EuclideanSpace ℝ (Fin n))
    (τCPos τCNeg τMin τMax : Fin n → ℝ) :
    Convex ℝ { x : EuclideanSpace ℝ (Fin 2) | 0 < x.ofLp 0 ∧
      ∀ i, τMin i ≤ (paramTorqueWithFriction M C g q1 q2 τCPos τCNeg 0 0 x).ofLp i ∧
        (paramTorqueWithFriction M C g q1 q2 τCPos τCNeg 0 0 x).ofLp i ≤ τMax i } := by
  let proj0 : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ x.ofLp 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have heq : { x : EuclideanSpace ℝ (Fin 2) | 0 < x.ofLp 0 ∧
      ∀ i, τMin i ≤ (paramTorqueWithFriction M C g q1 q2 τCPos τCNeg 0 0 x).ofLp i ∧
        (paramTorqueWithFriction M C g q1 q2 τCPos τCNeg 0 0 x).ofLp i ≤ τMax i } =
      { x : EuclideanSpace ℝ (Fin 2) | 0 < x.ofLp 0 } ∩
        { x : EuclideanSpace ℝ (Fin 2) |
          ∀ i, τMin i ≤ (paramTorqueWithCoulombAffine M C g q1 q2 τCPos τCNeg x).ofLp i ∧
            (paramTorqueWithCoulombAffine M C g q1 q2 τCPos τCNeg x).ofLp i ≤ τMax i } := by
    ext x; simp
  rw [heq]
  exact (convex_halfSpace_gt proj0.isLinear 0).inter
    (convex_paramTorqueWithCoulomb_box M C g q1 q2 τCPos τCNeg τMin τMax)

end ManipulatorFriction

private def viscousWitnessM : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1) :=
  LinearMap.id

private def viscousWitnessQ1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]

private lemma viscousWitnessM_posDef :
    ∀ v : EuclideanSpace ℝ (Fin 1), v ≠ 0 → 0 < inner ℝ v (viscousWitnessM v) := fun v hv ↦ by
  simpa [viscousWitnessM, real_inner_self_eq_norm_sq] using sq_pos_of_pos (norm_pos_iff.2 hv)

private lemma viscousWitnessQ1_ne_zero : viscousWitnessQ1 ≠ 0 := fun hq ↦ by
  simpa [viscousWitnessQ1] using congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) hq

private lemma viscousWitness_torque_ofLp (x : EuclideanSpace ℝ (Fin 2)) :
    (paramTorqueWithFriction viscousWitnessM 0 0 viscousWitnessQ1 0 0 0
      (fun _ ↦ 1) (fun _ ↦ 1) x).ofLp 0 = x.ofLp 1 + Real.sqrt (2 * x.ofLp 0) := by
  simp [viscousWitnessM, viscousWitnessQ1]

private lemma sqrt_five_gt_two : (2 : ℝ) < Real.sqrt (2 * (5 / 2 : ℝ)) :=
  Real.lt_sqrt_of_sq_lt (by norm_num)

/-- **Example 1 with viscous friction (`document.tex:1057`)**: non-degenerate counterexample
showing that nonzero viscous friction (`F_v^\pm > 0`) can make the parameterized box torque
constraint set non-convex on `{ x | 0 < x_1 }`. -/
theorem exists_viscousFriction_torque_box_not_convex :
    ∃ (M : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1))
      (C : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin 1))
      (g q1 q2 : EuclideanSpace ℝ (Fin 1)) (τCPos τCNeg fvPos fvNeg τMin τMax : Fin 1 → ℝ),
      (∀ v, v ≠ 0 → 0 < inner ℝ v (M v)) ∧ q1 ≠ 0 ∧
      (∀ i, 0 ≤ τCPos i ∧ 0 ≤ τCNeg i) ∧ (∀ i, 0 < fvPos i ∧ 0 < fvNeg i) ∧
      (∀ i, τMin i < τMax i) ∧
      ¬ Convex ℝ { x : EuclideanSpace ℝ (Fin 2) | 0 < x.ofLp 0 ∧
        ∀ i : Fin 1,
          τMin i ≤ (paramTorqueWithFriction M C g q1 q2 τCPos τCNeg fvPos fvNeg x).ofLp i ∧
            (paramTorqueWithFriction M C g q1 q2 τCPos τCNeg fvPos fvNeg x).ofLp i ≤ τMax i } := by
  let τMin : Fin 1 → ℝ := fun _ ↦ -10; let τMax : Fin 1 → ℝ := fun _ ↦ 2
  refine ⟨viscousWitnessM, 0, 0, viscousWitnessQ1, 0, 0, 0, fun _ ↦ 1, fun _ ↦ 1, τMin, τMax,
    viscousWitnessM_posDef, viscousWitnessQ1_ne_zero, fun _ ↦ ⟨le_rfl, le_rfl⟩,
    fun _ ↦ ⟨zero_lt_one, zero_lt_one⟩, fun _ ↦ by norm_num [τMin, τMax], ?_⟩
  intro hconv
  let xA : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1]
  let xB : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![9 / 2, -1]
  have hxA : xA ∈ { x : EuclideanSpace ℝ (Fin 2) | 0 < x.ofLp 0 ∧
      ∀ i : Fin 1, τMin i ≤ (paramTorqueWithFriction viscousWitnessM 0 0 viscousWitnessQ1 0 0 0
          (fun _ ↦ 1) (fun _ ↦ 1) x).ofLp i ∧
        (paramTorqueWithFriction viscousWitnessM 0 0 viscousWitnessQ1 0 0 0
          (fun _ ↦ 1) (fun _ ↦ 1) x).ofLp i ≤ τMax i } := by
    refine ⟨by norm_num [xA], Fin.forall_fin_one.2 ?_⟩
    rw [viscousWitness_torque_ofLp, show xA.ofLp 1 = 1 from rfl,
      show 2 * xA.ofLp 0 = (1 : ℝ) ^ 2 by norm_num [xA], Real.sqrt_sq (by norm_num)]
    norm_num [τMin, τMax]
  have hxB : xB ∈ { x : EuclideanSpace ℝ (Fin 2) | 0 < x.ofLp 0 ∧
      ∀ i : Fin 1, τMin i ≤ (paramTorqueWithFriction viscousWitnessM 0 0 viscousWitnessQ1 0 0 0
          (fun _ ↦ 1) (fun _ ↦ 1) x).ofLp i ∧
        (paramTorqueWithFriction viscousWitnessM 0 0 viscousWitnessQ1 0 0 0
          (fun _ ↦ 1) (fun _ ↦ 1) x).ofLp i ≤ τMax i } := by
    refine ⟨by norm_num [xB], Fin.forall_fin_one.2 ?_⟩
    rw [viscousWitness_torque_ofLp, show xB.ofLp 1 = -1 from rfl,
      show 2 * xB.ofLp 0 = (3 : ℝ) ^ 2 by norm_num [xB], Real.sqrt_sq (by norm_num)]
    norm_num [τMin, τMax]
  have hle := ((hconv hxA hxB (a := 1 / 2) (b := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)).2 0).2
  rw [viscousWitness_torque_ofLp,
    show ((1 / 2 : ℝ) • xA + (1 / 2 : ℝ) • xB).ofLp 0 = 5 / 2 by simp [xA, xB]; norm_num,
    show ((1 / 2 : ℝ) • xA + (1 / 2 : ℝ) • xB).ofLp 1 = 0 by simp [xA, xB], zero_add] at hle
  have hmax : τMax 0 = 2 := rfl
  linarith [sqrt_five_gt_two]

end ManipulatorKinematicsAndTorque

/-! ### 3. Example 2: Third-Order Axial Jerk & DC Decomposition (Eq. 32) -/

section AxialJerkAndDc

/-- Third-order axial jerk chain rule
`\dddot{q}(t) = \sqrt{2 x_1} (2 x_1 q'''(s(t)) + 3 x_2 q''(s(t)) + x_3 q'(s(t)))`. -/
theorem pathJerk_eq {n : ℕ} {q' q'' q''' : ℝ → EuclideanSpace ℝ (Fin n)}
    {s sDot sDDot sDDDot : ℝ → ℝ} {t x₁ x₂ x₃ : ℝ}
    (hq' : HasDerivAt q' (q'' (s t)) (s t)) (hq'' : HasDerivAt q'' (q''' (s t)) (s t))
    (hs : HasDerivAt s (sDot t) t) (hsDot : HasDerivAt sDot (sDDot t) t)
    (hsDDot : HasDerivAt sDDot (sDDDot t) t) (hsDot_pos : 0 < sDot t)
    (hx₁ : x₁ = (1 / 2 : ℝ) * (sDot t) ^ 2) (hx₂ : x₂ = sDDot t)
    (hx₃ : x₃ = sDDDot t / sDot t) :
    HasDerivAt (fun τ ↦ (sDot τ ^ 2) • q'' (s τ) + sDDot τ • q' (s τ))
      (Real.sqrt (2 * x₁) • ((2 * x₁) • q''' (s t) + (3 * x₂) • q'' (s t) + x₃ • q' (s t)))
      t := by
  have hsum := ((hsDot.pow 2).smul (hq''.scomp t hs)).add (hsDDot.smul (hq'.scomp t hs))
  convert hsum using 1
  · rfl
  have hsqrt : Real.sqrt (2 * x₁) = sDot t := by
    rw [hx₁, show (2 : ℝ) * ((1 / 2 : ℝ) * (sDot t) ^ 2) = (sDot t) ^ 2 by ring,
      Real.sqrt_sq hsDot_pos.le]
  have hmul : sDot t * x₃ = sDDDot t := by rw [hx₃, mul_div_cancel₀ _ hsDot_pos.ne']
  rw [hsqrt, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, smul_smul,
    hmul, hx₁, hx₂,
    show sDot t * (2 * ((1 / 2 : ℝ) * sDot t ^ 2)) = sDot t ^ 2 * sDot t by ring,
    show sDot t * (3 * sDDot t) = 2 * sDot t ^ (2 - 1) * sDDot t + sDDot t * sDot t by ring,
    add_smul]
  simp only [Pi.pow_apply, Function.comp_apply, Nat.cast_ofNat]
  abel

/-- Dividing the axial jerk box constraint by `\sqrt{2 x_1} > 0` yields the decoupled mixed
inequality `jMin / \sqrt{2 x_1} \le 2 q_3 x_1 + 3 q_2 x_2 + q_1 x_3 \le jMax / \sqrt{2 x_1}`. -/
theorem jerk_box_iff_div_sqrt {q1 q2 q3 x₁ x₂ x₃ jMin jMax : ℝ} (hx₁ : 0 < x₁) :
    jMin ≤ Real.sqrt (2 * x₁) * (2 * q3 * x₁ + 3 * q2 * x₂ + q1 * x₃) ∧
        Real.sqrt (2 * x₁) * (2 * q3 * x₁ + 3 * q2 * x₂ + q1 * x₃) ≤ jMax ↔
      jMin / Real.sqrt (2 * x₁) ≤ 2 * q3 * x₁ + 3 * q2 * x₂ + q1 * x₃ ∧
        2 * q3 * x₁ + 3 * q2 * x₂ + q1 * x₃ ≤ jMax / Real.sqrt (2 * x₁) := by
  have hpos : 0 < Real.sqrt (2 * x₁) := Real.sqrt_pos.2 (by positivity)
  rw [div_le_iff₀ hpos, le_div_iff₀ hpos, mul_comm (2 * q3 * x₁ + 3 * q2 * x₂ + q1 * x₃)]

/-- Derivative formula `\frac{d}{dt}(1 / \sqrt{2 t}) = -1 / (2 t \sqrt{2 t})` for `t > 0`. -/
private theorem hasDerivAt_inv_sqrt_two_mul {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ 1 / Real.sqrt (2 * s)) (-1 / (2 * t * Real.sqrt (2 * t))) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
  have hne : Real.sqrt (2 * t) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have hsqrt : HasDerivAt (fun s : ℝ ↦ Real.sqrt (2 * s)) (1 / Real.sqrt (2 * t)) t := by
    have hcomp := (Real.hasDerivAt_sqrt (by positivity : (2 : ℝ) * t ≠ 0)).comp t hlin
    exact (show 1 / (2 * Real.sqrt (2 * t)) * 2 = 1 / Real.sqrt (2 * t) by
      field_simp [hne]) ▸ hcomp
  convert hsqrt.inv hne using 1
  · ext s; exact one_div _
  · rw [Real.sq_sqrt (by positivity : 0 ≤ 2 * t)]; field_simp [hne, ht.ne']

/-- Strict convexity of `x_1 \mapsto 1 / \sqrt{2 x_1}` on `(0, \infty)`. -/
theorem strictConvexOn_inv_sqrt_two_mul :
    StrictConvexOn ℝ (Ioi (0 : ℝ)) (fun x₁ : ℝ ↦ 1 / Real.sqrt (2 * x₁)) := by
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ioi 0)
    (fun t ht ↦ (hasDerivAt_inv_sqrt_two_mul ht).continuousAt.continuousWithinAt) ?_
  rw [isOpen_Ioi.interior_eq]
  intro u hu v hv huv
  rw [(hasDerivAt_inv_sqrt_two_mul hu).deriv, (hasDerivAt_inv_sqrt_two_mul hv).deriv]
  have hu_pos : 0 < 2 * u * Real.sqrt (2 * u) :=
    mul_pos (by linarith [mem_Ioi.1 hu]) (Real.sqrt_pos.2 (by linarith [mem_Ioi.1 hu]))
  have hlt : 2 * u * Real.sqrt (2 * u) < 2 * v * Real.sqrt (2 * v) :=
    mul_lt_mul'' (by linarith) (Real.sqrt_lt_sqrt (by linarith [mem_Ioi.1 hu]) (by linarith))
      (by linarith [mem_Ioi.1 hu]) (Real.sqrt_nonneg _)
  have hdiv := one_div_lt_one_div_of_lt hu_pos hlt
  rw [neg_div, neg_div]; linarith

/-- Convexity of `x_1 \mapsto 1 / \sqrt{2 x_1}` on `(0, \infty)`. -/
theorem convexOn_inv_sqrt_two_mul :
    ConvexOn ℝ (Ioi (0 : ℝ)) (fun x₁ : ℝ ↦ 1 / Real.sqrt (2 * x₁)) :=
  strictConvexOn_inv_sqrt_two_mul.convexOn

/-- Concavity of `x_1 \mapsto -(jMax / \sqrt{2 x_1})` on `(0, \infty)` for `jMax \ge 0`. -/
theorem concaveOn_neg_div_sqrt_two_mul {jMax : ℝ} (hjMax : 0 ≤ jMax) :
    ConcaveOn ℝ (Ioi (0 : ℝ)) (fun x₁ : ℝ ↦ -(jMax / Real.sqrt (2 * x₁))) := by
  rw [show (fun x₁ : ℝ ↦ -(jMax / Real.sqrt (2 * x₁))) =
    fun x₁ : ℝ ↦ -(jMax • (1 / Real.sqrt (2 * x₁))) by ext; simp [smul_eq_mul, div_eq_mul_inv]]
  exact (convexOn_inv_sqrt_two_mul.smul hjMax).neg

/-- Strict concavity of `x_1 \mapsto -(jMax / \sqrt{2 x_1})` on `(0, \infty)` for `jMax > 0`,
witnessing the genuine non-convexity of the third-order jerk constraint. -/
theorem strictConcaveOn_neg_div_sqrt_two_mul {jMax : ℝ} (hjMax : 0 < jMax) :
    StrictConcaveOn ℝ (Ioi (0 : ℝ)) (fun x₁ : ℝ ↦ -(jMax / Real.sqrt (2 * x₁))) := by
  refine ⟨convex_Ioi 0, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hlt := strictConvexOn_inv_sqrt_two_mul.2 hx hy hxy ha hb hab
  simp only [smul_eq_mul] at hlt ⊢
  have hmul := mul_lt_mul_of_pos_left hlt hjMax
  have hdist : jMax * (a * (1 / Real.sqrt (2 * x)) + b * (1 / Real.sqrt (2 * y))) =
      a * (jMax / Real.sqrt (2 * x)) + b * (jMax / Real.sqrt (2 * y)) := by ring
  have hz : jMax * (1 / Real.sqrt (2 * (a * x + b * y))) =
      jMax / Real.sqrt (2 * (a * x + b * y)) := by ring
  linarith

/-- Smooth convex tangent-line regularization of `t \mapsto 1 / \sqrt{2 t}` across
`{t < \varepsilon}` for cutoff `\varepsilon > 0`, agreeing identically with `1 / \sqrt{2 t}`
for all `t \ge \varepsilon`. -/
def regInvSqrt (ε t : ℝ) : ℝ :=
  if ε ≤ t then 1 / Real.sqrt (2 * t)
  else 1 / Real.sqrt (2 * ε) - (t - ε) / (2 * ε * Real.sqrt (2 * ε))

theorem regInvSqrt_def (ε : ℝ) :
    regInvSqrt ε = fun t : ℝ ↦
      if ε ≤ t then 1 / Real.sqrt (2 * t)
      else 1 / Real.sqrt (2 * ε) - (t - ε) / (2 * ε * Real.sqrt (2 * ε)) := by rfl

@[simp, grind =] theorem regInvSqrt_apply (ε t : ℝ) :
    regInvSqrt ε t =
      if ε ≤ t then 1 / Real.sqrt (2 * t)
      else 1 / Real.sqrt (2 * ε) - (t - ε) / (2 * ε * Real.sqrt (2 * ε)) := by rfl

theorem regInvSqrt_of_ge {ε t : ℝ} (ht : ε ≤ t) :
    regInvSqrt ε t = 1 / Real.sqrt (2 * t) := by
  simp [regInvSqrt_apply, ht]

/-- Derivative formula for `regInvSqrt ε` across all of `ℝ` when `ε > 0`. -/
theorem hasDerivAt_regInvSqrt {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    HasDerivAt (regInvSqrt ε) (-1 / (2 * max ε t * Real.sqrt (2 * max ε t))) t := by
  have haff : ∀ s : ℝ, HasDerivAt
      (fun u : ℝ ↦ 1 / Real.sqrt (2 * ε) - (u - ε) / (2 * ε * Real.sqrt (2 * ε)))
      (-1 / (2 * ε * Real.sqrt (2 * ε))) s := by
    intro s
    have hsub : HasDerivAt (fun u : ℝ ↦ u - ε) 1 s := (hasDerivAt_id s).sub_const ε
    have hdiv : HasDerivAt (fun u : ℝ ↦ (u - ε) / (2 * ε * Real.sqrt (2 * ε)))
        (1 / (2 * ε * Real.sqrt (2 * ε))) s := hsub.div_const (2 * ε * Real.sqrt (2 * ε))
    convert (hasDerivAt_const s (1 / Real.sqrt (2 * ε))).sub hdiv using 1
    ring
  rcases lt_trichotomy t ε with hlt | hteq | hgt
  · have hmax : max ε t = ε := max_eq_left hlt.le
    rw [hmax]
    refine (haff t).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with s hs
    exact ite_eq_right_iff.2 fun hge ↦ (not_le_of_gt hs hge).elim
  · subst hteq
    rw [max_self]
    have hleft : HasDerivWithinAt (regInvSqrt t) (-1 / (2 * t * Real.sqrt (2 * t))) (Iic t) t := by
      refine ((haff t).hasDerivWithinAt (s := Iic t)).congr (fun s hs ↦ ?_) (by simp)
      rcases eq_or_lt_of_le hs with rfl | hslt
      · simp
      · exact ite_eq_right_iff.2 fun hge ↦ (not_le_of_gt hslt hge).elim
    have hright :
        HasDerivWithinAt (regInvSqrt t) (-1 / (2 * t * Real.sqrt (2 * t))) (Ici t) t := by
      refine ((hasDerivAt_inv_sqrt_two_mul hε).hasDerivWithinAt (s := Ici t)).congr
        (fun s hs ↦ regInvSqrt_of_ge hs) (regInvSqrt_of_ge le_rfl)
    have hunion : Iic t ∪ Ici t = univ := Iic_union_Ici
    exact hasDerivWithinAt_univ.1 (hunion ▸ hleft.union hright)
  · have hmax : max ε t = t := max_eq_right hgt.le
    rw [hmax]
    refine (hasDerivAt_inv_sqrt_two_mul (hε.trans hgt)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt] with s hs
    exact regInvSqrt_of_ge hs.le

/-- Global convexity of `regInvSqrt ε` on `ℝ` for `ε > 0`. -/
theorem convexOn_regInvSqrt {ε : ℝ} (hε : 0 < ε) :
    ConvexOn ℝ Set.univ (regInvSqrt ε) := by
  refine MonotoneOn.convexOn_of_deriv convex_univ
    (fun t _ ↦ (hasDerivAt_regInvSqrt hε t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hasDerivAt_regInvSqrt hε t).differentiableAt.differentiableWithinAt) ?_
  intro u _ v _ huv
  rw [(hasDerivAt_regInvSqrt hε u).deriv, (hasDerivAt_regInvSqrt hε v).deriv]
  have hmu : 0 < max ε u := lt_of_lt_of_le hε (le_max_left ε u)
  have hle : max ε u ≤ max ε v := max_le_max_left ε huv
  have hpos_u : 0 < 2 * max ε u * Real.sqrt (2 * max ε u) :=
    mul_pos (by positivity) (Real.sqrt_pos.2 (by positivity))
  have hprod_le : 2 * max ε u * Real.sqrt (2 * max ε u) ≤
      2 * max ε v * Real.sqrt (2 * max ε v) :=
    mul_le_mul (by linarith) (Real.sqrt_le_sqrt (by linarith))
      (Real.sqrt_nonneg _) (by positivity)
  have hdiv : 1 / (2 * max ε v * Real.sqrt (2 * max ε v)) ≤
      1 / (2 * max ε u * Real.sqrt (2 * max ε u)) :=
    one_div_le_one_div_of_le hpos_u hprod_le
  rw [neg_div, neg_div]
  linarith

/-- Continuity of the derivative of `regInvSqrt ε` on `ℝ` for `ε > 0`. -/
theorem continuous_deriv_regInvSqrt {ε : ℝ} (hε : 0 < ε) :
    Continuous (deriv (regInvSqrt ε)) := by
  have hderiv : deriv (regInvSqrt ε) =
      fun t : ℝ ↦ -1 / (2 * max ε t * Real.sqrt (2 * max ε t)) :=
    funext fun t ↦ (hasDerivAt_regInvSqrt hε t).deriv
  rw [hderiv]
  have hmax : Continuous (fun t : ℝ ↦ max ε t) := continuous_const.max continuous_id
  have hden : Continuous (fun t : ℝ ↦ 2 * max ε t * Real.sqrt (2 * max ε t)) :=
    (continuous_const.mul hmax).mul (Real.continuous_sqrt.comp (continuous_const.mul hmax))
  refine continuous_const.div hden fun t ↦ ?_
  have hm : 0 < max ε t := lt_of_lt_of_le hε (le_max_left ε t)
  exact (mul_pos (by positivity) (Real.sqrt_pos.2 (by positivity))).ne'

/-- Continuous linear functional extracting `x_1` from
`(x, u) \in \mathbb{R}^2 \times \mathbb{R}`. -/
private def opp3ProjX1 : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ z.ofLp.1.ofLp 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

/-- Continuous linear functional `(x, u) \mapsto 2 q_3 x_1 + 3 q_2 x_2 + q_1 u` representing the
linear part of the decoupled axial jerk expression. -/
private def opp3JerkLinearCLM (q1 q2 q3 : ℝ) :
    WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ 2 * q3 * z.ofLp.1.ofLp 0 + 3 * q2 * z.ofLp.1.ofLp 1 + q1 * z.ofLp.2
      map_add' := fun x y ↦ by
        change 2 * q3 * (x.ofLp.1.ofLp 0 + y.ofLp.1.ofLp 0) +
            3 * q2 * (x.ofLp.1.ofLp 1 + y.ofLp.1.ofLp 1) + q1 * (x.ofLp.2 + y.ofLp.2) = _
        ring
      map_smul' := fun c x ↦ by
        change 2 * q3 * (c * x.ofLp.1.ofLp 0) +
            3 * q2 * (c * x.ofLp.1.ofLp 1) + q1 * (c * x.ofLp.2) =
          c * (2 * q3 * x.ofLp.1.ofLp 0 + 3 * q2 * x.ofLp.1.ofLp 1 + q1 * x.ofLp.2)
        ring }

private theorem hasFDerivAt_const_mul_regInvSqrt_proj {ε : ℝ} (hε : 0 < ε) (c : ℝ)
    (z : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)) :
    HasFDerivAt
      (fun w : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ) ↦ c * regInvSqrt ε (w.ofLp.1.ofLp 0))
      ((c * deriv (regInvSqrt ε) (z.ofLp.1.ofLp 0)) • opp3ProjX1) z := by
  have h1 : HasDerivAt (fun t : ℝ ↦ c * regInvSqrt ε t)
      (c * deriv (regInvSqrt ε) (opp3ProjX1 z)) (opp3ProjX1 z) :=
    ((hasDerivAt_regInvSqrt hε (opp3ProjX1 z)).differentiableAt.hasDerivAt).const_mul c
  exact h1.comp_hasFDerivAt z opp3ProjX1.hasFDerivAt

/-- Internal helper building a `C^1` DC function `L(z) - c * regInvSqrt ε (x_1)` for any
continuous linear functional `L` and `c ≥ 0`. -/
private def linearMinusRegInvSqrtDcFun (ε : ℝ) (hε : 0 < ε)
    (L : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ) →L[ℝ] ℝ) (c : ℝ) (hc : 0 ≤ c) :
    DcFun (Set.univ : Set (WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ))) where
  f₁ z := L z
  f₂ z := c * regInvSqrt ε (z.ofLp.1.ofLp 0)
  f₁_convex := L.toLinearMap.convexOn convex_univ
  f₂_convex := ((convexOn_regInvSqrt hε).comp_linearMap opp3ProjX1.toLinearMap).smul hc
  f₁_diff z _ := L.differentiableAt
  f₂_diff z _ := (hasFDerivAt_const_mul_regInvSqrt_proj hε c z).differentiableAt
  f₁_fderiv_cont := by
    rw [show fderiv ℝ (fun z ↦ L z) = fun _ ↦ L from funext fun _ ↦ L.hasFDerivAt.fderiv]
    exact continuousOn_const
  f₂_fderiv_cont := by
    have hfderiv : fderiv ℝ
        (fun z : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ) ↦ c * regInvSqrt ε (z.ofLp.1.ofLp 0)) =
        fun z ↦ (c * deriv (regInvSqrt ε) (opp3ProjX1 z)) • opp3ProjX1 :=
      funext fun z ↦ (hasFDerivAt_const_mul_regInvSqrt_proj hε c z).fderiv
    rw [hfderiv]
    exact ((continuous_const.mul
      ((continuous_deriv_regInvSqrt hε).comp opp3ProjX1.continuous)).smul
        continuous_const).continuousOn

/-- Explicit `C^1` difference-of-convex decomposition of the upper axial jerk constraint
`(2 q_3 x_1 + 3 q_2 x_2 + q_1 u) - jMax / \sqrt{2 x_1} \le 0` on `\mathbb{R}^2 \times \mathbb{R}`,
regularized below `x_1 = \varepsilon > 0`. -/
def jerkUpperDcFun (ε : ℝ) (hε : 0 < ε) (q1 q2 q3 jMax : ℝ) (hjMax : 0 ≤ jMax) :
    DcFun (Set.univ : Set (WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ))) :=
  linearMinusRegInvSqrtDcFun ε hε (opp3JerkLinearCLM q1 q2 q3) jMax hjMax

/-- Explicit `C^1` difference-of-convex decomposition of the lower axial jerk constraint
`jMin / \sqrt{2 x_1} - (2 q_3 x_1 + 3 q_2 x_2 + q_1 u) \le 0` on `\mathbb{R}^2 \times \mathbb{R}`
for `jMin \le 0`, regularized below `x_1 = \varepsilon > 0`. -/
def jerkLowerDcFun (ε : ℝ) (hε : 0 < ε) (q1 q2 q3 jMin : ℝ) (hjMin : jMin ≤ 0) :
    DcFun (Set.univ : Set (WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ))) :=
  linearMinusRegInvSqrtDcFun ε hε (-(opp3JerkLinearCLM q1 q2 q3)) (-jMin) (neg_nonneg.2 hjMin)

theorem jerkUpperDcFun_f₁ (ε : ℝ) (hε : 0 < ε) (q1 q2 q3 jMax : ℝ) (hjMax : 0 ≤ jMax)
    (z : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)) :
    (jerkUpperDcFun ε hε q1 q2 q3 jMax hjMax).f₁ z =
      2 * q3 * z.ofLp.1.ofLp 0 + 3 * q2 * z.ofLp.1.ofLp 1 + q1 * z.ofLp.2 := by rfl

theorem jerkUpperDcFun_f₂ (ε : ℝ) (hε : 0 < ε) (q1 q2 q3 jMax : ℝ) (hjMax : 0 ≤ jMax) :
    (jerkUpperDcFun ε hε q1 q2 q3 jMax hjMax).f₂ =
      fun z ↦ jMax * regInvSqrt ε (z.ofLp.1.ofLp 0) := by rfl

theorem jerkLowerDcFun_f₁ (ε : ℝ) (hε : 0 < ε) (q1 q2 q3 jMin : ℝ) (hjMin : jMin ≤ 0)
    (z : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)) :
    (jerkLowerDcFun ε hε q1 q2 q3 jMin hjMin).f₁ z =
      -(2 * q3 * z.ofLp.1.ofLp 0 + 3 * q2 * z.ofLp.1.ofLp 1 + q1 * z.ofLp.2) := by rfl

theorem jerkLowerDcFun_f₂ (ε : ℝ) (hε : 0 < ε) (q1 q2 q3 jMin : ℝ) (hjMin : jMin ≤ 0) :
    (jerkLowerDcFun ε hε q1 q2 q3 jMin hjMin).f₂ =
      fun z ↦ (-jMin) * regInvSqrt ε (z.ofLp.1.ofLp 0) := by rfl

/-- On `{x_1 \ge \varepsilon}`, `jerkUpperDcFun` evaluates to the exact upper jerk residual
`(2 q_3 x_1 + 3 q_2 x_2 + q_1 x_3) - jMax / \sqrt{2 x_1}`. -/
theorem jerkUpperDcFun_val_of_ge {ε : ℝ} (hε : 0 < ε) (q1 q2 q3 jMax : ℝ) (hjMax : 0 ≤ jMax)
    {z : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)} (hz : ε ≤ z.ofLp.1.ofLp 0) :
    (jerkUpperDcFun ε hε q1 q2 q3 jMax hjMax).val z =
      (2 * q3 * z.ofLp.1.ofLp 0 + 3 * q2 * z.ofLp.1.ofLp 1 + q1 * z.ofLp.2) -
        jMax / Real.sqrt (2 * z.ofLp.1.ofLp 0) := by
  simp only [DcFun.val_apply, jerkUpperDcFun, linearMinusRegInvSqrtDcFun, opp3JerkLinearCLM,
    regInvSqrt_of_ge hz, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
  ring

/-- On `{x_1 \ge \varepsilon}`, `jerkLowerDcFun` evaluates to the exact lower jerk residual
`jMin / \sqrt{2 x_1} - (2 q_3 x_1 + 3 q_2 x_2 + q_1 x_3)`. -/
theorem jerkLowerDcFun_val_of_ge {ε : ℝ} (hε : 0 < ε) (q1 q2 q3 jMin : ℝ) (hjMin : jMin ≤ 0)
    {z : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)} (hz : ε ≤ z.ofLp.1.ofLp 0) :
    (jerkLowerDcFun ε hε q1 q2 q3 jMin hjMin).val z =
      jMin / Real.sqrt (2 * z.ofLp.1.ofLp 0) -
        (2 * q3 * z.ofLp.1.ofLp 0 + 3 * q2 * z.ofLp.1.ofLp 1 + q1 * z.ofLp.2) := by
  simp only [DcFun.val_apply, jerkLowerDcFun, linearMinusRegInvSqrtDcFun, opp3JerkLinearCLM,
    neg_apply, regInvSqrt_of_ge hz, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_mk, AddHom.coe_mk]
  ring

/-- On `{x_1 \ge \varepsilon}`, joint nonpositivity of `jerkLowerDcFun` and `jerkUpperDcFun` is
equivalent to the exact axial jerk box `[jMin, jMax]`. -/
theorem jerkDcFun_nonpos_iff_box {ε : ℝ} (hε : 0 < ε) (q1 q2 q3 jMin jMax : ℝ)
    (hjMin : jMin ≤ 0) (hjMax : 0 ≤ jMax)
    {z : WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)} (hz : ε ≤ z.ofLp.1.ofLp 0) :
    (jerkLowerDcFun ε hε q1 q2 q3 jMin hjMin).val z ≤ 0 ∧
        (jerkUpperDcFun ε hε q1 q2 q3 jMax hjMax).val z ≤ 0 ↔
      jMin ≤ Real.sqrt (2 * z.ofLp.1.ofLp 0) *
          (2 * q3 * z.ofLp.1.ofLp 0 + 3 * q2 * z.ofLp.1.ofLp 1 + q1 * z.ofLp.2) ∧
        Real.sqrt (2 * z.ofLp.1.ofLp 0) *
          (2 * q3 * z.ofLp.1.ofLp 0 + 3 * q2 * z.ofLp.1.ofLp 1 + q1 * z.ofLp.2) ≤ jMax := by
  rw [jerkLowerDcFun_val_of_ge hε q1 q2 q3 jMin hjMin hz,
    jerkUpperDcFun_val_of_ge hε q1 q2 q3 jMax hjMax hz,
    jerk_box_iff_div_sqrt (lt_of_lt_of_le hε hz)]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

end AxialJerkAndDc

/-! ### 4. Example 3: Time, Thermal Energy, and Torque-Variation Objectives (Eq. 33) -/

section ObjectivesAndThermalConvexity

/-- Monotonicity helper: a path parameterization `s` on `[a, b]` with `s(a) = fa`, `s(b) = fb`,
and nonnegative derivative maps `[a, b]` into `[fa, fb]`. -/
private theorem image_Icc_subset_of_deriv_nonneg {s s' : ℝ → ℝ} {a b fa fb : ℝ}
    (hab : a ≤ b) (hsa : s a = fa) (hsb : s b = fb)
    (hs_deriv : ∀ t ∈ Icc a b, HasDerivAt s (s' t) t)
    (hs'_nonneg : ∀ t ∈ Icc a b, 0 ≤ s' t) :
    s '' Icc a b ⊆ Icc fa fb := by
  have hmono : MonotoneOn s (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun t ht ↦ (hs_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hs_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have ht' : t ∈ Icc a b := interior_subset ht
    rw [(hs_deriv t ht').deriv]; exact hs'_nonneg t ht'
  rintro _ ⟨t, ht, rfl⟩
  exact ⟨hsa ▸ hmono ⟨le_rfl, hab⟩ ht ht.1, hsb ▸ hmono ht ⟨hab, le_rfl⟩ ht.2⟩

/-- Internal substitution helper transforming `\int_a^b F(s(t)) \, dt` into
`\int_{fa}^{fb} F(u) / \sqrt{2 x_1(u)} \, du` for continuous `F`. -/
private theorem rateDivObjective_change_of_variables {s s' x₁ F : ℝ → ℝ} {a b fa fb : ℝ}
    (hab : a ≤ b) (hsa : s a = fa) (hsb : s b = fb)
    (hs_deriv : ∀ t ∈ Icc a b, HasDerivAt s (s' t) t)
    (hs'_cont : ContinuousOn s' (Icc a b))
    (hs'_eq : ∀ t ∈ Icc a b, s' t = Real.sqrt (2 * x₁ (s t)))
    (hx₁_pos : ∀ t ∈ Icc a b, 0 < x₁ (s t))
    (hx₁_cont : ContinuousOn x₁ (Icc fa fb)) (hF_cont : ContinuousOn F (Icc fa fb)) :
    (∫ t in a..b, F (s t)) = ∫ u in fa..fb, F u / Real.sqrt (2 * x₁ u) := by
  have huIcc : uIcc a b = Icc a b := uIcc_of_le hab
  have hs'_nn : ∀ t ∈ Icc a b, 0 ≤ s' t := fun t ht ↦ by
    rw [hs'_eq t ht]; exact Real.sqrt_nonneg _
  have himg : s '' Icc a b ⊆ Icc fa fb :=
    image_Icc_subset_of_deriv_nonneg hab hsa hsb hs_deriv hs'_nn
  have hg_cont : ContinuousOn (fun u ↦ F u / Real.sqrt (2 * x₁ u)) (s '' uIcc a b) := by
    rw [huIcc]
    refine (hF_cont.mono himg).div
      (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.mul (hx₁_cont.mono himg))) ?_
    rintro _ ⟨t, ht, rfl⟩
    exact (Real.sqrt_pos.2 (mul_pos two_pos (hx₁_pos t ht))).ne'
  have hsub := intervalIntegral.integral_comp_mul_deriv'
    (a := a) (b := b) (f := s) (f' := s') (g := fun u ↦ F u / Real.sqrt (2 * x₁ u))
    (by simpa [huIcc] using hs_deriv) (by simpa [huIcc] using hs'_cont) hg_cont
  rw [hsa, hsb] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [huIcc] at ht
  have hne : Real.sqrt (2 * x₁ (s t)) ≠ 0 :=
    (Real.sqrt_pos.2 (mul_pos two_pos (hx₁_pos t ht))).ne'
  simp only [Function.comp_apply, hs'_eq t ht, div_mul_cancel₀ _ hne]

/-- Minimum-time objective transformation
`\int_0^{t_f} 1 \, dt = \int_0^{s_f} \frac{1}{\sqrt{2 x_1(s)}} \, ds` (`eq:objective_time`,
`document.tex:1080`) on intervals where `x_1(s(t)) > 0` up to the endpoints (`document.tex:311`);
see `timeObjective_change_of_variables_subinterval` for `[t_1, t_2] \subset (0, t_f)`. -/
theorem timeObjective_change_of_variables {s s' x₁ : ℝ → ℝ} {tf sf : ℝ}
    (htf : 0 ≤ tf) (hs0 : s 0 = 0) (hsf : s tf = sf)
    (hs_deriv : ∀ t ∈ Icc 0 tf, HasDerivAt s (s' t) t)
    (hs'_cont : ContinuousOn s' (Icc 0 tf))
    (hs'_eq : ∀ t ∈ Icc 0 tf, s' t = Real.sqrt (2 * x₁ (s t)))
    (hx₁_pos : ∀ t ∈ Icc 0 tf, 0 < x₁ (s t))
    (hx₁_cont : ContinuousOn x₁ (Icc 0 sf)) :
    (∫ _t in (0 : ℝ)..tf, (1 : ℝ)) = ∫ u in (0 : ℝ)..sf, 1 / Real.sqrt (2 * x₁ u) :=
  rateDivObjective_change_of_variables htf hs0 hsf hs_deriv hs'_cont hs'_eq hx₁_pos hx₁_cont
    continuousOn_const

/-- Subinterval minimum-time transformation under `\dot{s}(t) > 0` on `(0, t_f)`
(`eq:ocp_time_dynamics`, `document.tex:1003,1009`), allowing stationary boundary speeds. -/
theorem timeObjective_change_of_variables_subinterval {s sDot x₁ : ℝ → ℝ} {tf t₁ t₂ : ℝ}
    (ht₁ : 0 < t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ < tf)
    (hs_deriv : ∀ t ∈ Ioo 0 tf, HasDerivAt s (sDot t) t)
    (hsDot_cont : ContinuousOn sDot (Ioo 0 tf))
    (hx₁ : ∀ t ∈ Ioo 0 tf, x₁ (s t) = (1 / 2 : ℝ) * (sDot t) ^ 2)
    (hpos : ∀ t ∈ Ioo 0 tf, 0 < sDot t)
    (hx₁_cont : ContinuousOn x₁ (Icc (s t₁) (s t₂))) :
    (∫ _t in t₁..t₂, (1 : ℝ)) = ∫ u in s t₁..s t₂, 1 / Real.sqrt (2 * x₁ u) := by
  have hsub : Icc t₁ t₂ ⊆ Ioo 0 tf := fun _ ht ↦ ⟨lt_of_lt_of_le ht₁ ht.1, lt_of_le_of_lt ht.2 ht₂⟩
  exact rateDivObjective_change_of_variables ht₁₂ rfl rfl
    (fun t ht ↦ hs_deriv t (hsub ht)) (hsDot_cont.mono hsub)
    (fun t ht ↦ by
      rw [hx₁ t (hsub ht), show (2 : ℝ) * ((1 / 2 : ℝ) * sDot t ^ 2) = sDot t ^ 2 by ring,
        Real.sqrt_sq (hpos t (hsub ht)).le])
    (fun t ht ↦ by rw [hx₁ t (hsub ht)]; have := hpos t (hsub ht); positivity)
    hx₁_cont continuousOn_const

/-- Thermal-energy objective transformation
`\int_0^{t_f} \tau(s(t))^\top Q \tau(s(t)) \, dt =
 \int_0^{s_f} \frac{\tau(s)^\top Q \tau(s)}{\sqrt{2 x_1(s)}} \, ds` (`eq:objective_thermal`,
`document.tex:1084`). -/
theorem thermalObjective_change_of_variables {n : ℕ} {s s' x₁ : ℝ → ℝ}
    {τ : ℝ → Fin n → ℝ} (Q : Matrix (Fin n) (Fin n) ℝ) {tf sf : ℝ}
    (htf : 0 ≤ tf) (hs0 : s 0 = 0) (hsf : s tf = sf)
    (hs_deriv : ∀ t ∈ Icc 0 tf, HasDerivAt s (s' t) t)
    (hs'_cont : ContinuousOn s' (Icc 0 tf))
    (hs'_eq : ∀ t ∈ Icc 0 tf, s' t = Real.sqrt (2 * x₁ (s t)))
    (hx₁_pos : ∀ t ∈ Icc 0 tf, 0 < x₁ (s t))
    (hx₁_cont : ContinuousOn x₁ (Icc 0 sf)) (hτ : ContinuousOn τ (Icc 0 sf)) :
    (∫ t in (0 : ℝ)..tf, dotProduct (τ (s t)) (Q.mulVec (τ (s t)))) =
      ∫ u in (0 : ℝ)..sf,
        dotProduct (τ u) (Q.mulVec (τ u)) / Real.sqrt (2 * x₁ u) := by
  have hform : Continuous (fun v : Fin n → ℝ ↦ dotProduct v (Q.mulVec v)) := by
    simp only [dotProduct, Matrix.mulVec]; fun_prop
  exact rateDivObjective_change_of_variables htf hs0 hsf hs_deriv hs'_cont hs'_eq hx₁_pos
    hx₁_cont (hform.comp_continuousOn hτ)

/-- Torque total-variation objective transformation
`\int_0^{t_f} \|\dot{s}(t) \, \tau'(s(t))\| \, dt = \int_0^{s_f} \|\tau'(s)\| \, ds`
for `\dot{s}(t) \ge 0`. -/
theorem torqueVariationObjective_change_of_variables {n : ℕ} {s s' : ℝ → ℝ}
    {τ' : ℝ → EuclideanSpace ℝ (Fin n)} {tf sf : ℝ}
    (htf : 0 ≤ tf) (hs0 : s 0 = 0) (hsf : s tf = sf)
    (hs_deriv : ∀ t ∈ Icc 0 tf, HasDerivAt s (s' t) t)
    (hs'_cont : ContinuousOn s' (Icc 0 tf))
    (hs'_nonneg : ∀ t ∈ Icc 0 tf, 0 ≤ s' t) (hτ' : ContinuousOn τ' (Icc 0 sf)) :
    (∫ t in (0 : ℝ)..tf, ‖s' t • τ' (s t)‖) = ∫ u in (0 : ℝ)..sf, ‖τ' u‖ := by
  have huIcc : uIcc 0 tf = Icc 0 tf := uIcc_of_le htf
  have himg : s '' Icc 0 tf ⊆ Icc 0 sf :=
    image_Icc_subset_of_deriv_nonneg htf hs0 hsf hs_deriv hs'_nonneg
  have hg_cont : ContinuousOn (fun u ↦ ‖τ' u‖) (s '' uIcc 0 tf) := by
    rw [huIcc]; exact continuous_norm.comp_continuousOn (hτ'.mono himg)
  have hsub := intervalIntegral.integral_comp_mul_deriv'
    (a := 0) (b := tf) (f := s) (f' := s') (g := fun u ↦ ‖τ' u‖)
    (by simpa [huIcc] using hs_deriv) (by simpa [huIcc] using hs'_cont) hg_cont
  rw [hs0, hsf] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [huIcc] at ht
  rw [norm_smul, Real.norm_of_nonneg (hs'_nonneg t ht), Function.comp_apply, mul_comm]

private theorem dotProduct_mulVec_comm_of_posSemidef {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (u v : Fin n → ℝ) :
    dotProduct u (Q.mulVec v) = dotProduct v (Q.mulVec u) := by
  have hsymm : Q.transpose = Q := hQ.isHermitian.eq
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm, dotProduct_comm]

/-- Joint convexity of the parameter-domain thermal energy integrand
`x \mapsto (\tau(x)^\top Q \tau(x)) / \sqrt{2 x_1}` on `{x \in \mathbb{R}^{d+1} \mid x_1 > 0}`
for any positive semidefinite matrix `Q` and any affine map `\tau`. -/
theorem convexOn_thermalIntegrand {d n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef)
    (τAff : EuclideanSpace ℝ (Fin (d + 1)) →ᵃ[ℝ] (Fin n → ℝ)) :
    ConvexOn ℝ { x : EuclideanSpace ℝ (Fin (d + 1)) | 0 < x.ofLp 0 }
      (fun x ↦ dotProduct (τAff x) (Q.mulVec (τAff x)) / Real.sqrt (2 * x.ofLp 0)) := by
  have hcombo : ∀ {u v a b : ℝ}, 0 < u → 0 < v → 0 ≤ a → 0 ≤ b → a + b = 1 →
      0 < a * u + b * v := fun hu hv ha hb hab ↦ by
    rcases eq_or_lt_of_le ha with rfl | ha'
    · nlinarith
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hu) (mul_nonneg hb hv.le)
  refine ⟨fun x hx y hy a b ha hb hab ↦ ?_, fun x hx y hy a b ha hb hab ↦ ?_⟩
  · change 0 < (a • x + b • y).ofLp 0
    rw [show (a • x + b • y).ofLp 0 = a * x.ofLp 0 + b * y.ofLp 0 by simp [smul_eq_mul]]
    exact hcombo hx hy ha hb hab
  · change 0 < x.ofLp 0 at hx
    change 0 < y.ofLp 0 at hy
    have hz₀ : (a • x + b • y).ofLp 0 = a * x.ofLp 0 + b * y.ofLp 0 := by simp [smul_eq_mul]
    set p := Real.sqrt (2 * x.ofLp 0)
    set q := Real.sqrt (2 * y.ofLp 0)
    set r := Real.sqrt (2 * (a • x + b • y).ofLp 0)
    have hp_pos : 0 < p := Real.sqrt_pos.2 (by positivity)
    have hq_pos : 0 < q := Real.sqrt_pos.2 (by positivity)
    have hp_sq : p ^ 2 = 2 * x.ofLp 0 := Real.sq_sqrt (by positivity)
    have hq_sq : q ^ 2 = 2 * y.ofLp 0 := Real.sq_sqrt (by positivity)
    have hapbq_pos : 0 < a * p + b * q := hcombo hp_pos hq_pos ha hb hab
    have hapbq_le_r : a * p + b * q ≤ r := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [hz₀]
      have hid : 2 * (a * x.ofLp 0 + b * y.ofLp 0) - (a * p + b * q) ^ 2 =
          a * b * (p - q) ^ 2 := by
        calc 2 * (a * x.ofLp 0 + b * y.ofLp 0) - (a * p + b * q) ^ 2
            = (a + b) * (a * p ^ 2 + b * q ^ 2) - (a * p + b * q) ^ 2 := by
              rw [hab, one_mul, hp_sq, hq_sq]; ring
          _ = a * b * (p - q) ^ 2 := by ring
      nlinarith [sq_nonneg (p - q), mul_nonneg ha hb]
    have haff : τAff (a • x + b • y) = a • τAff x + b • τAff y := by
      have hb' : b = 1 - a := by linarith
      rw [show a • x + b • y = AffineMap.lineMap y x a by
        rw [AffineMap.lineMap_apply_module, hb']; exact add_comm _ _,
        τAff.apply_lineMap, AffineMap.lineMap_apply_module, hb']; exact add_comm _ _
    set u := τAff x; set v := τAff y; set w := a • u + b • v
    have hw_nn : 0 ≤ dotProduct w (Q.mulVec w) := by simpa using hQ.dotProduct_mulVec_nonneg w
    have hstep1 := div_le_div_of_nonneg_left hw_nn hapbq_pos hapbq_le_r
    have hstep2 : dotProduct w (Q.mulVec w) / (a * p + b * q) ≤
        a * (dotProduct u (Q.mulVec u) / p) + b * (dotProduct v (Q.mulVec v) / q) := by
      have hcomm := dotProduct_mulVec_comm_of_posSemidef hQ v u
      have hw_exp : dotProduct w (Q.mulVec w) =
          a ^ 2 * dotProduct u (Q.mulVec u) + 2 * a * b * dotProduct u (Q.mulVec v) +
            b ^ 2 * dotProduct v (Q.mulVec v) := by
        simp only [w, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
          smul_dotProduct, dotProduct_smul, smul_eq_mul, hcomm]; ring
      set δ := q • u - p • v
      have hδ_nn : 0 ≤ dotProduct δ (Q.mulVec δ) := by simpa using hQ.dotProduct_mulVec_nonneg δ
      have hδ_exp : dotProduct δ (Q.mulVec δ) =
          q ^ 2 * dotProduct u (Q.mulVec u) - 2 * p * q * dotProduct u (Q.mulVec v) +
            p ^ 2 * dotProduct v (Q.mulVec v) := by
        simp only [δ, sub_eq_add_neg, Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_smul,
          add_dotProduct, dotProduct_add, neg_dotProduct, dotProduct_neg, smul_dotProduct,
          dotProduct_smul, smul_eq_mul, hcomm]; ring
      have hrhs_eq : a * (dotProduct u (Q.mulVec u) / p) + b * (dotProduct v (Q.mulVec v) / q) =
          (a * dotProduct u (Q.mulVec u) * q + b * dotProduct v (Q.mulVec v) * p) / (p * q) := by
        field_simp [hp_pos.ne', hq_pos.ne']
      rw [hrhs_eq, div_le_div_iff₀ hapbq_pos (mul_pos hp_pos hq_pos)]
      have hpoly : (a * dotProduct u (Q.mulVec u) * q + b * dotProduct v (Q.mulVec v) * p) *
            (a * p + b * q) - dotProduct w (Q.mulVec w) * (p * q) =
          a * b * dotProduct δ (Q.mulVec δ) := by rw [hw_exp, hδ_exp]; ring
      nlinarith [mul_nonneg (mul_nonneg ha hb) hδ_nn]
    simpa only [smul_eq_mul, haff] using hstep1.trans hstep2

/-- Specialization of `convexOn_thermalIntegrand` to the rigid-body manipulator torque map
`paramTorqueAffine M C g q1 q2` on `{x \in \mathbb{R}^2 \mid x_1 > 0}`. -/
theorem convexOn_manipulatorThermalIntegrand {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef)
    (M : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (C : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (g q1 q2 : EuclideanSpace ℝ (Fin n)) :
    ConvexOn ℝ { x : EuclideanSpace ℝ (Fin 2) | 0 < x.ofLp 0 }
      (fun x ↦ dotProduct (paramTorqueAffine M C g q1 q2 x).ofLp
        (Q.mulVec (paramTorqueAffine M C g q1 q2 x).ofLp) / Real.sqrt (2 * x.ofLp 0)) := by
  let toRaw : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := WithLp.ofLp, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact convexOn_thermalIntegrand (d := 1) hQ
    (toRaw.toAffineMap.comp (paramTorqueAffine M C g q1 q2))

/-- Joint convexity of the thermal integrand with constant offset `\tau_c` (e.g., asymmetric
Coulomb friction without viscous friction, `document.tex:1091`) on `{x \mid x_1 > 0}`. -/
theorem convexOn_thermalIntegrand_add_const {d n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (τc : Fin n → ℝ)
    (τAff : EuclideanSpace ℝ (Fin (d + 1)) →ᵃ[ℝ] (Fin n → ℝ)) :
    ConvexOn ℝ { x : EuclideanSpace ℝ (Fin (d + 1)) | 0 < x.ofLp 0 }
      (fun x ↦ dotProduct (τc + τAff x) (Q.mulVec (τc + τAff x)) / Real.sqrt (2 * x.ofLp 0)) :=
  convexOn_thermalIntegrand (d := d) hQ
    { toFun := fun x ↦ τc + τAff x
      linear := τAff.linear
      map_vadd' := fun p v ↦ by
        change τc + τAff (v +ᵥ p) = τAff.linear v +ᵥ (τc + τAff p)
        rw [τAff.map_vadd]; simp only [vadd_eq_add, add_left_comm] }

/-- **Example 3 without viscous friction (`document.tex:1091`)**: joint convexity of the thermal
energy integrand for `paramTorqueWithCoulombAffine` on `{x \in \mathbb{R}^2 \mid x_1 > 0}`. -/
theorem convexOn_manipulatorThermalIntegrand_withCoulomb {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef)
    (M : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (C : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (g q1 q2 : EuclideanSpace ℝ (Fin n)) (τCPos τCNeg : Fin n → ℝ) :
    ConvexOn ℝ { x : EuclideanSpace ℝ (Fin 2) | 0 < x.ofLp 0 }
      (fun x ↦
        dotProduct (paramTorqueWithCoulombAffine M C g q1 q2 τCPos τCNeg x).ofLp
          (Q.mulVec (paramTorqueWithCoulombAffine M C g q1 q2 τCPos τCNeg x).ofLp) /
          Real.sqrt (2 * x.ofLp 0)) := by
  simpa [paramTorqueWithCoulombAffine_def] using
    convexOn_manipulatorThermalIntegrand hQ M C (g + coulombFriction τCPos τCNeg q1) q1 q2

/-- Joint convexity of `(x, x') \mapsto \|\tau_2(x') - \tau_1(x)\|` on `E \times E` for any
affine maps `\tau_1, \tau_2 : E \to^a F`. -/
theorem convexOn_affine_torqueVariation_pair {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (τ₁ τ₂ : E →ᵃ[ℝ] F) :
    ConvexOn ℝ Set.univ (fun p : E × E ↦ ‖τ₂ p.2 - τ₁ p.1‖) := by
  refine ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ ?_⟩
  have hb' : b = 1 - a := by linarith
  have hdiff : τ₂ (a • p.2 + b • q.2) - τ₁ (a • p.1 + b • q.1) =
      a • (τ₂ p.2 - τ₁ p.1) + b • (τ₂ q.2 - τ₁ q.1) := by
    rw [show a • p.2 + b • q.2 = AffineMap.lineMap q.2 p.2 a by
          rw [AffineMap.lineMap_apply_module, hb', add_comm],
      show a • p.1 + b • q.1 = AffineMap.lineMap q.1 p.1 a by
          rw [AffineMap.lineMap_apply_module, hb', add_comm],
      τ₂.apply_lineMap, τ₁.apply_lineMap, AffineMap.lineMap_apply_module,
      AffineMap.lineMap_apply_module, hb', smul_sub, smul_sub]
    abel
  change ‖τ₂ (a • p.2 + b • q.2) - τ₁ (a • p.1 + b • q.1)‖ ≤
    a • ‖τ₂ p.2 - τ₁ p.1‖ + b • ‖τ₂ q.2 - τ₁ q.1‖
  rw [hdiff]
  calc ‖a • (τ₂ p.2 - τ₁ p.1) + b • (τ₂ q.2 - τ₁ q.1)‖
      ≤ ‖a • (τ₂ p.2 - τ₁ p.1)‖ + ‖b • (τ₂ q.2 - τ₁ q.1)‖ := norm_add_le _ _
    _ = a • ‖τ₂ p.2 - τ₁ p.1‖ + b • ‖τ₂ q.2 - τ₁ q.1‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
          smul_eq_mul, smul_eq_mul]

/-- Joint convexity of `(x, x') \mapsto \|\tau(x') - \tau(x)\|` on `E \times E` for any affine
map `\tau : E \to^a F` (`document.tex:1091`). -/
theorem convexOn_affine_torqueVariation {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (τ : E →ᵃ[ℝ] F) :
    ConvexOn ℝ Set.univ (fun p : E × E ↦ ‖τ p.2 - τ p.1‖) :=
  convexOn_affine_torqueVariation_pair τ τ

/-- **Example 3 without viscous friction (`document.tex:1091`)**: joint convexity of
`\|\tau(x') - \tau(x)\|` for `paramTorqueWithCoulombAffine` on `\mathbb{R}^2 \times \mathbb{R}^2`.
-/
theorem convexOn_paramTorqueWithCoulomb_variation {n : ℕ}
    (M : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (C : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (g q1 q2 : EuclideanSpace ℝ (Fin n)) (τCPos τCNeg : Fin n → ℝ) :
    ConvexOn ℝ Set.univ (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      ‖paramTorqueWithCoulombAffine M C g q1 q2 τCPos τCNeg p.2 -
        paramTorqueWithCoulombAffine M C g q1 q2 τCPos τCNeg p.1‖) :=
  convexOn_affine_torqueVariation (paramTorqueWithCoulombAffine M C g q1 q2 τCPos τCNeg)

/-- **Example 3 with viscous friction (`document.tex:1091`)**: non-degenerate counterexample
showing that nonzero viscous friction can break convexity of the `J_{\text{thermal}}` integrand
on `{x \mid 0 < x_1}`. -/
theorem exists_viscousFriction_thermalIntegrand_not_convexOn :
    ∃ (Q : Matrix (Fin 1) (Fin 1) ℝ)
      (M : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1))
      (C : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin 1))
      (g q1 q2 : EuclideanSpace ℝ (Fin 1)) (τCPos τCNeg fvPos fvNeg : Fin 1 → ℝ),
      Q.PosDef ∧ (∀ v, v ≠ 0 → 0 < inner ℝ v (M v)) ∧ q1 ≠ 0 ∧
      (∀ i, 0 ≤ τCPos i ∧ 0 ≤ τCNeg i) ∧ (∀ i, 0 < fvPos i ∧ 0 < fvNeg i) ∧
      ¬ ConvexOn ℝ { x : EuclideanSpace ℝ (Fin 2) | 0 < x.ofLp 0 }
        (fun x ↦
          dotProduct (paramTorqueWithFriction M C g q1 q2 τCPos τCNeg fvPos fvNeg x).ofLp
            (Q.mulVec (paramTorqueWithFriction M C g q1 q2 τCPos τCNeg fvPos fvNeg x).ofLp) /
            Real.sqrt (2 * x.ofLp 0)) := by
  have hQ1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := by
    refine ⟨Matrix.isHermitian_one, fun v hv ↦ ?_⟩
    rw [Finsupp.sum_eq_single (0 : Fin 1) (fun i _ hi ↦ absurd (Fin.eq_zero i) hi) (by simp),
      Finsupp.sum_eq_single (0 : Fin 1) (fun j _ hj ↦ absurd (Fin.eq_zero j) hj) (by simp)]
    simp only [Matrix.one_apply_eq, star_trivial, mul_one]
    exact mul_self_pos.2 fun h0 ↦ hv (Finsupp.ext fun i ↦ by rw [Fin.eq_zero i]; exact h0)
  refine ⟨(1 : Matrix (Fin 1) (Fin 1) ℝ), viscousWitnessM, 0, 0, viscousWitnessQ1, 0, 0, 0,
    fun _ ↦ 1, fun _ ↦ 1, hQ1, viscousWitnessM_posDef, viscousWitnessQ1_ne_zero,
    fun _ ↦ ⟨le_rfl, le_rfl⟩, fun _ ↦ ⟨zero_lt_one, zero_lt_one⟩, ?_⟩
  intro hconv
  have hval : ∀ x : EuclideanSpace ℝ (Fin 2), 0 < x.ofLp 0 → x.ofLp 1 = 0 →
      dotProduct (paramTorqueWithFriction viscousWitnessM 0 0 viscousWitnessQ1 0 0 0
          (fun _ ↦ 1) (fun _ ↦ 1) x).ofLp
        ((1 : Matrix (Fin 1) (Fin 1) ℝ).mulVec (paramTorqueWithFriction viscousWitnessM 0 0
          viscousWitnessQ1 0 0 0 (fun _ ↦ 1) (fun _ ↦ 1) x).ofLp) /
        Real.sqrt (2 * x.ofLp 0) = Real.sqrt (2 * x.ofLp 0) := fun x hx0 hx1 ↦ by
    have hne : Real.sqrt (2 * x.ofLp 0) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    simp only [Matrix.one_mulVec, dotProduct, Fin.sum_univ_one]
    rw [viscousWitness_torque_ofLp, hx1, zero_add, mul_div_cancel_right₀ _ hne]
  let xA : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]
  let xB : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![9 / 2, 0]
  have hmid := hconv.2
  have hle := hmid (x := xA) (by norm_num [xA]) (y := xB) (by norm_num [xB])
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at hle
  have hm0 : ((1 / 2 : ℝ) • xA + (1 / 2 : ℝ) • xB).ofLp 0 = 5 / 2 := by simp [xA, xB]; norm_num
  have hm1 : ((1 / 2 : ℝ) • xA + (1 / 2 : ℝ) • xB).ofLp 1 = 0 := by simp [xA, xB]
  rw [hval _ (by rw [hm0]; norm_num) hm1, hm0, hval xA (by norm_num [xA]) rfl,
    hval xB (by norm_num [xB]) rfl, show 2 * xA.ofLp 0 = (1 : ℝ) ^ 2 by norm_num [xA],
    show 2 * xB.ofLp 0 = (3 : ℝ) ^ 2 by norm_num [xB],
    Real.sqrt_sq (by norm_num), Real.sqrt_sq (by norm_num)] at hle
  linarith [sqrt_five_gt_two]

/-- **Example 3 with viscous friction (`document.tex:1091`)**: non-degenerate counterexample
showing that nonzero viscous friction can break convexity of the `J_{\text{variation}}` stage
increment `\|\tau(x') - \tau(x)\|` on `{x \mid 0 < x_1}`. -/
theorem exists_viscousFriction_torqueVariation_not_convexOn :
    ∃ (M : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1))
      (C : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin 1))
      (g q1 q2 : EuclideanSpace ℝ (Fin 1)) (τCPos τCNeg fvPos fvNeg : Fin 1 → ℝ),
      (∀ v, v ≠ 0 → 0 < inner ℝ v (M v)) ∧ q1 ≠ 0 ∧
      (∀ i, 0 ≤ τCPos i ∧ 0 ≤ τCNeg i) ∧ (∀ i, 0 < fvPos i ∧ 0 < fvNeg i) ∧
      ¬ ConvexOn ℝ
        ({ x : EuclideanSpace ℝ (Fin 2) | 0 < x.ofLp 0 } ×ˢ
          { x : EuclideanSpace ℝ (Fin 2) | 0 < x.ofLp 0 })
        (fun p ↦ ‖paramTorqueWithFriction M C g q1 q2 τCPos τCNeg fvPos fvNeg p.2 -
          paramTorqueWithFriction M C g q1 q2 τCPos τCNeg fvPos fvNeg p.1‖) := by
  refine ⟨viscousWitnessM, 0, 0, viscousWitnessQ1, 0, 0, 0, fun _ ↦ 1, fun _ ↦ 1,
    viscousWitnessM_posDef, viscousWitnessQ1_ne_zero, fun _ ↦ ⟨le_rfl, le_rfl⟩,
    fun _ ↦ ⟨zero_lt_one, zero_lt_one⟩, ?_⟩
  intro hconv
  let τ := paramTorqueWithFriction viscousWitnessM 0 0 viscousWitnessQ1 0 0 0
    (fun _ ↦ 1) (fun _ ↦ 1)
  let x0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]
  let xB : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![9 / 2, -2]
  have hmid := hconv.2
  have hle := hmid (x := (x0, x0)) ⟨by norm_num [x0], by norm_num [x0]⟩
    (y := (x0, xB)) ⟨by norm_num [x0], by norm_num [xB]⟩
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have hτ0 : (τ x0).ofLp 0 = 1 := by
    rw [viscousWitness_torque_ofLp, show x0.ofLp 1 = 0 from rfl,
      show 2 * x0.ofLp 0 = (1 : ℝ) ^ 2 by norm_num [x0], Real.sqrt_sq (by norm_num)]; norm_num
  have hτB : τ xB - τ x0 = 0 := by
    ext i; rw [Fin.eq_zero i]
    change (τ xB).ofLp 0 - (τ x0).ofLp 0 = 0
    rw [hτ0, viscousWitness_torque_ofLp, show xB.ofLp 1 = -2 from rfl,
      show 2 * xB.ofLp 0 = (3 : ℝ) ^ 2 by norm_num [xB], Real.sqrt_sq (by norm_num)]; norm_num
  have hmid1 : ((1 / 2 : ℝ) • x0 + (1 / 2 : ℝ) • x0) = x0 := by rw [← add_smul]; norm_num
  have hm0 : ((1 / 2 : ℝ) • x0 + (1 / 2 : ℝ) • xB).ofLp 0 = 5 / 2 := by simp [x0, xB]; norm_num
  have hm1 : ((1 / 2 : ℝ) • x0 + (1 / 2 : ℝ) • xB).ofLp 1 = -1 := by simp [x0, xB]
  have hlow : Real.sqrt (2 * (5 / 2 : ℝ)) - 2 ≤
      ‖τ ((1 / 2 : ℝ) • x0 + (1 / 2 : ℝ) • xB) - τ x0‖ := by
    have hcomp : (τ ((1 / 2 : ℝ) • x0 + (1 / 2 : ℝ) • xB) - τ x0).ofLp 0 =
        Real.sqrt (2 * (5 / 2 : ℝ)) - 2 := by
      change (τ _).ofLp 0 - (τ x0).ofLp 0 = _
      rw [hτ0, viscousWitness_torque_ofLp, hm0, hm1]; ring
    exact hcomp ▸ (le_abs_self _).trans
      ((Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le _ 0))
  change ‖τ ((1 / 2 : ℝ) • x0 + (1 / 2 : ℝ) • xB) - τ ((1 / 2 : ℝ) • x0 + (1 / 2 : ℝ) • x0)‖ ≤
    (1 / 2 : ℝ) * ‖τ x0 - τ x0‖ + (1 / 2 : ℝ) * ‖τ xB - τ x0‖ at hle
  rw [hmid1, sub_self, norm_zero, hτB, norm_zero] at hle
  linarith [sqrt_five_gt_two]

end ObjectivesAndThermalConvexity

/-! ### 5. Discretization Summary (`document.tex:1094`) -/

section DiscretizationSummary

/-- Along any feasible trajectory `(x, u)` of `P`, the left-limit mixed constraint at stage `k + 1`
(`h(x_{k+1}, u_k; s_{k+1})`) equals `h(A_k x_k + b_k u_k, u_k; s_{k+1})`
(`document.tex:1094`). -/
theorem discretized_leftLimit_mixCon_eq {d N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    {P : OppProgram d N ιf ιh} {x : Fin (N + 1) → EuclideanSpace ℝ (Fin d)} {u : Fin N → ℝ}
    (hfeas : P.IsFeasibleTrajectory x u) (h : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (k : Fin N) :
    h (x k.succ) (u k) = h (P.dynMat k (x k.castSucc) + u k • P.dynVec k) (u k) := by
  rw [((P.isFeasibleTrajectory_iff x u).1 hfeas).1 k]

/-- Positive-stage (`k > 0`) form of `discretized_leftLimit_mixCon_eq`:
`h(x_k, u_{k-1}; s_k) = h(A_{k-1} x_{k-1} + b_{k-1} u_{k-1}, u_{k-1}; s_k)`
(`document.tex:1094`). -/
theorem discretized_leftLimit_mixCon_eq_of_pos {d N : ℕ} {ιf : Fin N → Type*}
    {ιh : Fin N → Type*} {P : OppProgram d N ιf ιh}
    {x : Fin (N + 1) → EuclideanSpace ℝ (Fin d)} {u : Fin N → ℝ}
    (hfeas : P.IsFeasibleTrajectory x u) (h : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    {k : Fin (N + 1)} (hk : 0 < (k : ℕ)) :
    let kPrev : Fin N := ⟨(k : ℕ) - 1, by omega⟩
    h (x k) (u kPrev) =
      h (P.dynMat kPrev (x kPrev.castSucc) + u kPrev • P.dynVec kPrev) (u kPrev) := by
  intro kPrev
  have hk_eq : kPrev.succ = k := Fin.ext (by simp [kPrev]; omega)
  rw [← hk_eq]
  exact discretized_leftLimit_mixCon_eq hfeas h kPrev

/-- Additive grid decomposition `\int_0^{s_f} L(u) \, du = \sum_{k=0}^{N-1} \int_{s_k}^{s_{k+1}}
L(u) \, du` over a monotone grid `0 = s_0 \le \dots \le s_N = s_f`, relating `(29a)` to the
stagewise numerical approximations `L_k` in `(1a)` (`document.tex:1094`). -/
theorem discretized_stage_integral_eq {N : ℕ} {s : Fin (N + 1) → ℝ} {sf : ℝ} {L : ℝ → ℝ}
    (hs0 : s 0 = 0) (hsN : s (Fin.last N) = sf) (hs_mono : Monotone s)
    (hL : ContinuousOn L (Icc 0 sf)) :
    (∑ k : Fin N, ∫ u in s k.castSucc..s k.succ, L u) = ∫ u in (0 : ℝ)..sf, L u := by
  let a : ℕ → ℝ := fun i ↦ if hi : i ≤ N then s ⟨i, Nat.lt_succ_of_le hi⟩ else sf
  have ha_step : ∀ k : Fin N, a k = s k.castSucc ∧ a (k + 1) = s k.succ := fun k ↦
    ⟨by simp [a, k.isLt.le]; rfl, by simp [a, k.isLt]; rfl⟩
  have hint : ∀ k < N, IntervalIntegrable L MeasureTheory.volume (a k) (a (k + 1)) := by
    intro k hk
    obtain ⟨h1, h2⟩ := ha_step ⟨k, hk⟩
    rw [h1, h2]
    refine (hL.mono ?_).intervalIntegrable
    rw [uIcc_of_le (hs_mono (Fin.castSucc_le_succ ⟨k, hk⟩))]
    exact Icc_subset_Icc (hs0 ▸ hs_mono (Fin.zero_le _)) (hsN ▸ hs_mono (Fin.le_last _))
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hint
  have ha0 : a 0 = 0 := by simp [a, hs0]
  have haN : a N = sf := by simp only [a, le_rfl, ↓reduceDIte]; exact hsN
  rw [ha0, haN] at hsum
  rw [← hsum, ← Fin.sum_univ_eq_sum_range (fun k ↦ ∫ u in a k..a (k + 1), L u) N]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [(ha_step k).1, (ha_step k).2]

end DiscretizationSummary

end Papers.arxiv_2605_19089
