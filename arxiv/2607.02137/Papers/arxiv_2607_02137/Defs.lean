/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yilie Huang, Wenpin Tang, Xun Yu Zhou,
   "Adaptive Reparametrized Time for Score-Based Diffusion Sampling", arXiv:2607.02137 (v1),
   https://arxiv.org/abs/2607.02137. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.StateRollout
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Adaptive Reparametrized Time (ART) and ART-RL: Core Definitions

Core mathematical definitions and basic Gaussian/trajectory API lemmas for the Adaptive
Reparameterized Time (ART) optimal control problem and its randomized Gaussian-policy counterpart
ART-RL from `arXiv:2607.02137v1`.

## Main declarations

- `probFlowField`, `IsBackwardPFODESolution`, `backwardEulerStep`, `backwardEulerRollout`:
  backward probability flow vector field, ODE, and explicit Euler scheme.
- `IsTimeReparam`, `budget_integral_eq_T`, `IsArtTrajectory`, `eulerErrorCoeff`,
  `artEulerResidual`, `artObjective`, `artValueFunction`: ART time-reparameterization dynamics,
  second-order Euler stiffness coefficient `Q`, and deterministic control value function.
- `gaussianPolicy`, `IsExploratoryTrajectory`, `artRlObjective`, `artRlValueFunction`:
  randomized Gaussian policy class, exploratory averaged dynamics, and ART-RL value function.
- `integral_id_gaussianPolicy`, `integral_sq_gaussianPolicy`,
  `integral_centered_cube_gaussianPolicy`, `gaussianPolicy_cost_integral`,
  `integral_exploratory_drift`, `artRlObjective_eq_mean_form`: Gaussian policy moment and
  exploratory-drift identities.

## Source correspondence

Formalizes Sections 2–4.1 of `main_v1.tex` (`arXiv:2607.02137v1`):
- `\eqref{eq:backward-pf}`, `\eqref{eq:euler}`: `IsBackwardPFODESolution`, `backwardEulerStep`,
  `backwardEulerRollout`.
- `\eqref{eq:F-def}`, `\eqref{eq_original_dynamics}`, `\eqref{eq:theta-budget}`: `probFlowField`,
  `IsTimeReparam`, `IsArtTrajectory`, `budget_integral_eq_T`.
- `\eqref{eq:ltesummary}`, `\eqref{eq:Qexplicit}`: `artEulerResidual`, `eulerErrorCoeff`.
- `\eqref{eq_original_objective}`, `\eqref{eq_original_value_function}`: `artObjective`,
  `artValueFunction`.
- `\eqref{eq:gaussian_policy}`, `\eqref{eq_auxiliary_dynamics}`,
  `\eqref{eq_auxiliary_objective}`, `\eqref{eq_auxiliary_value_function}`: `gaussianPolicy`,
  `IsExploratoryTrajectory`, `artRlObjective`, `artRlValueFunction`.

## Formalization Notes

In prose at `main_v1.tex:226`, `f` is written with signature `[0,T] × ℝ^d → ℝ^d`, whereas
equations `(1)`, `(2)`, `(3)`, `(5)`, and `(7)` treat `f` as a scalar function `[0,T] → ℝ`
acting by scalar multiplication; the scalar signature `f : ℝ → ℝ` is used throughout. At
`main_v1.tex:435`, `Q(t, x, ψ)` includes a spurious `t` argument omitted in `Q(x, ψ)`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2607_02137

/-! ### 1. Backward Probability Flow ODE and Explicit Euler Discretization -/

section ProbabilityFlow
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The **backward probability-flow vector field** `F(x, ψ)` evaluated at physical diffusion time
`T - ψ`: `F(x, ψ) = f(T - ψ) • x + (1/2) * g(T - ψ)^2 • Shat(T - ψ, x)`. -/
@[expose] noncomputable def probFlowField (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H)
    (x : H) (ψ : ℝ) : H :=
  f (T - ψ) • x + ((1 / 2 : ℝ) * g (T - ψ) ^ 2) • Shat (T - ψ) x

lemma probFlowField_def (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H) :
    probFlowField T f g Shat = fun x ψ ↦
      f (T - ψ) • x + ((1 / 2 : ℝ) * g (T - ψ) ^ 2) • Shat (T - ψ) x := rfl

lemma probFlowField_apply (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H) (x : H) (ψ : ℝ) :
    probFlowField T f g Shat x ψ =
      f (T - ψ) • x + ((1 / 2 : ℝ) * g (T - ψ) ^ 2) • Shat (T - ψ) x := rfl

/-- `xtilde : ℝ → H` solves the **backward probability flow ODE** on `[0, T]` when it is
continuous on `[0, T]` and satisfies `d xtilde(τ) / dτ = F(xtilde(τ), τ)` on `(0, T)`. -/
@[expose] def IsBackwardPFODESolution (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H)
    (xtilde : ℝ → H) : Prop :=
  ContinuousOn xtilde (Icc 0 T) ∧
    ∀ τ ∈ Ioo 0 T, HasDerivAt xtilde (probFlowField T f g Shat (xtilde τ) τ) τ

lemma isBackwardPFODESolution_def (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H)
    (xtilde : ℝ → H) :
    IsBackwardPFODESolution T f g Shat xtilde =
      (ContinuousOn xtilde (Icc 0 T) ∧
        ∀ τ ∈ Ioo 0 T, HasDerivAt xtilde (probFlowField T f g Shat (xtilde τ) τ) τ) := rfl

@[simp, grind =]
lemma isBackwardPFODESolution_iff {T : ℝ} {f g : ℝ → ℝ} {Shat : ℝ → H → H}
    {xtilde : ℝ → H} :
    IsBackwardPFODESolution T f g Shat xtilde ↔
      ContinuousOn xtilde (Icc 0 T) ∧
        ∀ τ ∈ Ioo 0 T, HasDerivAt xtilde (probFlowField T f g Shat (xtilde τ) τ) τ := Iff.rfl

/-- One explicit **Euler discretization step** of the backward probability flow ODE at physical
time `τ` with step size `h`. -/
@[expose] noncomputable def backwardEulerStep (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H)
    (τ h : ℝ) (x : H) : H :=
  x + h • probFlowField T f g Shat x τ

lemma backwardEulerStep_def (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H) :
    backwardEulerStep T f g Shat = fun τ h x ↦ x + h • probFlowField T f g Shat x τ := rfl

lemma backwardEulerStep_apply (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H) (τ h : ℝ) (x : H) :
    backwardEulerStep T f g Shat τ h x = x + h • probFlowField T f g Shat x τ := rfl

/-- Multi-step **Euler rollout** of the backward probability flow ODE along a grid `τ : ℕ → ℝ`
with step sizes `h k = τ (k + 1) - τ k`, implemented via `Dynamics.stateRollout`. -/
@[expose] noncomputable def backwardEulerRollout (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H)
    (τ : ℕ → ℝ) (x₀ : H) : ℕ → H :=
  PaperLib.Dynamics.stateRollout
    (fun k x _ ↦ backwardEulerStep T f g Shat (τ k) (τ (k + 1) - τ k) x) x₀ (fun _ ↦ ())

lemma backwardEulerRollout_def (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H) (τ : ℕ → ℝ) (x₀ : H) :
    backwardEulerRollout T f g Shat τ x₀ =
      PaperLib.Dynamics.stateRollout
        (fun k x _ ↦ backwardEulerStep T f g Shat (τ k) (τ (k + 1) - τ k) x) x₀ (fun _ ↦ ()) :=
  rfl

@[simp]
lemma backwardEulerRollout_zero (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H) (τ : ℕ → ℝ) (x₀ : H) :
    backwardEulerRollout T f g Shat τ x₀ 0 = x₀ := by
  simp [backwardEulerRollout_def]

@[simp]
lemma backwardEulerRollout_succ (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H)
    (τ : ℕ → ℝ) (x₀ : H) (k : ℕ) :
    backwardEulerRollout T f g Shat τ x₀ (k + 1) =
      backwardEulerStep T f g Shat (τ k) (τ (k + 1) - τ k)
        (backwardEulerRollout T f g Shat τ x₀ k) := by
  simp [backwardEulerRollout_def]

end ProbabilityFlow

/-! ### 2. Time Reparameterization, ART Dynamics, Stiffness Coefficient `Q`, and Objective -/

section TimeReparam
/-- `ψ : ℝ → ℝ` is an **admissible time reparameterization** on `[0, T]` with rate `θ : ℝ → ℝ`
if `ψ 0 = 0`, `ψ T = T`, `ψ` is continuous on `[0, T]`, `θ` is interval integrable on `[0, T]`,
and `dψ/dt = θ(t)` on `(0, T)`. -/
@[expose] def IsTimeReparam (T : ℝ) (ψ θ : ℝ → ℝ) : Prop :=
  ψ 0 = 0 ∧ ψ T = T ∧ ContinuousOn ψ (Icc 0 T) ∧
    IntervalIntegrable θ volume 0 T ∧ ∀ t ∈ Ioo 0 T, HasDerivAt ψ (θ t) t

lemma isTimeReparam_def (T : ℝ) (ψ θ : ℝ → ℝ) :
    IsTimeReparam T ψ θ =
      (ψ 0 = 0 ∧ ψ T = T ∧ ContinuousOn ψ (Icc 0 T) ∧
        IntervalIntegrable θ volume 0 T ∧ ∀ t ∈ Ioo 0 T, HasDerivAt ψ (θ t) t) := rfl

@[simp, grind =]
lemma isTimeReparam_iff {T : ℝ} {ψ θ : ℝ → ℝ} :
    IsTimeReparam T ψ θ ↔
      ψ 0 = 0 ∧ ψ T = T ∧ ContinuousOn ψ (Icc 0 T) ∧
        IntervalIntegrable θ volume 0 T ∧ ∀ t ∈ Ioo 0 T, HasDerivAt ψ (θ t) t := Iff.rfl

/-- **Time budget constraint**: any admissible time reparameterization `(ψ, θ)` on `[0, T]`
(`0 ≤ T`) satisfies `∫ t in 0..T, θ t = T`. -/
theorem budget_integral_eq_T {T : ℝ} (hT : 0 ≤ T) {ψ θ : ℝ → ℝ} (hψ : IsTimeReparam T ψ θ) :
    ∫ t in (0 : ℝ)..T, θ t = T := by
  obtain ⟨h0, hTval, hcont, hint, hderiv⟩ := hψ
  have hcont_u : ContinuousOn ψ (uIcc 0 T) := (uIcc_of_le hT).symm ▸ hcont
  have hderiv_u : ∀ t ∈ Ioo (min (0 : ℝ) T) (max (0 : ℝ) T), HasDerivAt ψ (θ t) t := by
    rw [min_eq_left hT, max_eq_right hT]
    exact hderiv
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hcont hderiv hint, hTval, h0,
    sub_zero]

end TimeReparam

section ArtDynamics
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- `(x, ψ)` is an **ART state trajectory** under deterministic rate control `θ : ℝ → ℝ` on
`[s, T]` if both components are continuous on `[s, T]`, the vector field and rate are interval
integrable on `[s, T]`, and `x'(t) = θ(t) • F(x(t), ψ(t))`, `ψ'(t) = θ(t)` on `(s, T)`. -/
@[expose] def IsArtTrajectory (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H) (s : ℝ)
    (θ : ℝ → ℝ) (x : ℝ → H) (ψ : ℝ → ℝ) : Prop :=
  ContinuousOn x (Icc s T) ∧ ContinuousOn ψ (Icc s T) ∧
    IntervalIntegrable (fun t ↦ θ t • probFlowField T f g Shat (x t) (ψ t)) volume s T ∧
    IntervalIntegrable θ volume s T ∧
    ∀ t ∈ Ioo s T,
      HasDerivAt x (θ t • probFlowField T f g Shat (x t) (ψ t)) t ∧ HasDerivAt ψ (θ t) t

lemma isArtTrajectory_def (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H) (s : ℝ)
    (θ : ℝ → ℝ) (x : ℝ → H) (ψ : ℝ → ℝ) :
    IsArtTrajectory T f g Shat s θ x ψ =
      (ContinuousOn x (Icc s T) ∧ ContinuousOn ψ (Icc s T) ∧
        IntervalIntegrable (fun t ↦ θ t • probFlowField T f g Shat (x t) (ψ t)) volume s T ∧
        IntervalIntegrable θ volume s T ∧
        ∀ t ∈ Ioo s T,
          HasDerivAt x (θ t • probFlowField T f g Shat (x t) (ψ t)) t ∧
            HasDerivAt ψ (θ t) t) := rfl

@[simp, grind =]
lemma isArtTrajectory_iff {T : ℝ} {f g : ℝ → ℝ} {Shat : ℝ → H → H} {s : ℝ}
    {θ : ℝ → ℝ} {x : ℝ → H} {ψ : ℝ → ℝ} :
    IsArtTrajectory T f g Shat s θ x ψ ↔
      ContinuousOn x (Icc s T) ∧ ContinuousOn ψ (Icc s T) ∧
        IntervalIntegrable (fun t ↦ θ t • probFlowField T f g Shat (x t) (ψ t)) volume s T ∧
        IntervalIntegrable θ volume s T ∧
        ∀ t ∈ Ioo s T,
          HasDerivAt x (θ t • probFlowField T f g Shat (x t) (ψ t)) t ∧
            HasDerivAt ψ (θ t) t := Iff.rfl

/-- The **second-order Euler error / stiffness coefficient** `Q(x, ψ)` governing the leading
`h^2` local truncation residual of the time-reparameterized Euler scheme. -/
@[expose] noncomputable def eulerErrorCoeff (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H)
    (x : H) (ψ : ℝ) : H :=
  (f (T - ψ) • ContinuousLinearMap.id ℝ H +
      ((1 / 2 : ℝ) * g (T - ψ) ^ 2) • fderiv ℝ (Shat (T - ψ)) x)
      (probFlowField T f g Shat x ψ) -
    deriv f (T - ψ) • x -
    (g (T - ψ) * deriv g (T - ψ)) • Shat (T - ψ) x -
    ((1 / 2 : ℝ) * g (T - ψ) ^ 2) • deriv (fun τ ↦ Shat τ x) (T - ψ)

lemma eulerErrorCoeff_def (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H) :
    eulerErrorCoeff T f g Shat = fun x ψ ↦
      (f (T - ψ) • ContinuousLinearMap.id ℝ H +
          ((1 / 2 : ℝ) * g (T - ψ) ^ 2) • fderiv ℝ (Shat (T - ψ)) x)
          (probFlowField T f g Shat x ψ) -
        deriv f (T - ψ) • x -
        (g (T - ψ) * deriv g (T - ψ)) • Shat (T - ψ) x -
        ((1 / 2 : ℝ) * g (T - ψ) ^ 2) • deriv (fun τ ↦ Shat τ x) (T - ψ) := rfl

lemma eulerErrorCoeff_apply (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H) (x : H) (ψ : ℝ) :
    eulerErrorCoeff T f g Shat x ψ =
      (f (T - ψ) • ContinuousLinearMap.id ℝ H +
          ((1 / 2 : ℝ) * g (T - ψ) ^ 2) • fderiv ℝ (Shat (T - ψ)) x)
          (probFlowField T f g Shat x ψ) -
        deriv f (T - ψ) • x -
        (g (T - ψ) * deriv g (T - ψ)) • Shat (T - ψ) x -
        ((1 / 2 : ℝ) * g (T - ψ) ^ 2) • deriv (fun τ ↦ Shat τ x) (T - ψ) := rfl

/-- The **one-step Euler residual** `E_i = x(t + h) - (x(t) + h θ_i F(x(t), ψ(t)))`. -/
@[expose] noncomputable def artEulerResidual (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H)
    (x : ℝ → H) (ψ : ℝ → ℝ) (t h θi : ℝ) : H :=
  x (t + h) - (x t + (h * θi) • probFlowField T f g Shat (x t) (ψ t))

lemma artEulerResidual_def (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H)
    (x : ℝ → H) (ψ : ℝ → ℝ) :
    artEulerResidual T f g Shat x ψ =
      fun t h θi ↦ x (t + h) - (x t + (h * θi) • probFlowField T f g Shat (x t) (ψ t)) := rfl

lemma artEulerResidual_apply (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H)
    (x : ℝ → H) (ψ : ℝ → ℝ) (t h θi : ℝ) :
    artEulerResidual T f g Shat x ψ t h θi =
      x (t + h) - (x t + (h * θi) • probFlowField T f g Shat (x t) (ψ t)) := rfl

/-- The **deterministic ART control objective** along a trajectory `(x, ψ)` driven by `θ` from
time `s` to horizon `T` with Lagrange multiplier `γ`. -/
@[expose] noncomputable def artObjective (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H) (γ : ℝ)
    (θ : ℝ → ℝ) (x : ℝ → H) (ψ : ℝ → ℝ) (s : ℝ) : ℝ :=
  (∫ t in s..T, (-‖eulerErrorCoeff T f g Shat (x t) (ψ t)‖ * θ t ^ 2 - γ * θ t)) + γ * T

lemma artObjective_def (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H) (γ : ℝ)
    (θ : ℝ → ℝ) (x : ℝ → H) (ψ : ℝ → ℝ) :
    artObjective T f g Shat γ θ x ψ = fun s ↦
      (∫ t in s..T, (-‖eulerErrorCoeff T f g Shat (x t) (ψ t)‖ * θ t ^ 2 - γ * θ t)) +
        γ * T := rfl

lemma artObjective_apply (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H) (γ : ℝ)
    (θ : ℝ → ℝ) (x : ℝ → H) (ψ : ℝ → ℝ) (s : ℝ) :
    artObjective T f g Shat γ θ x ψ s =
      (∫ t in s..T, (-‖eulerErrorCoeff T f g Shat (x t) (ψ t)‖ * θ t ^ 2 - γ * θ t)) +
        γ * T := rfl

/-- The **ART optimal value function** `V(s, y, φ)` as the supremum of `artObjective` over
admissible controls `θ` and trajectories `(x, ψ)` starting at `x s = y`, `ψ s = φ` with
interval-integrable running cost. -/
@[expose] noncomputable def artValueFunction (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H) (γ : ℝ)
    (s : ℝ) (y : H) (φ : ℝ) : ℝ :=
  sSup { v : ℝ | ∃ θ x ψ, x s = y ∧ ψ s = φ ∧ IsArtTrajectory T f g Shat s θ x ψ ∧
    IntervalIntegrable
      (fun t ↦ -‖eulerErrorCoeff T f g Shat (x t) (ψ t)‖ * θ t ^ 2 - γ * θ t) volume s T ∧
    v = artObjective T f g Shat γ θ x ψ s }

lemma artValueFunction_def (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H) (γ : ℝ) :
    artValueFunction T f g Shat γ = fun s y φ ↦
      sSup { v : ℝ | ∃ θ x ψ, x s = y ∧ ψ s = φ ∧ IsArtTrajectory T f g Shat s θ x ψ ∧
        IntervalIntegrable
          (fun t ↦ -‖eulerErrorCoeff T f g Shat (x t) (ψ t)‖ * θ t ^ 2 - γ * θ t)
          volume s T ∧
        v = artObjective T f g Shat γ θ x ψ s } := rfl

lemma artValueFunction_apply (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H) (γ : ℝ)
    (s : ℝ) (y : H) (φ : ℝ) :
    artValueFunction T f g Shat γ s y φ =
      sSup { v : ℝ | ∃ θ x ψ, x s = y ∧ ψ s = φ ∧ IsArtTrajectory T f g Shat s θ x ψ ∧
        IntervalIntegrable
          (fun t ↦ -‖eulerErrorCoeff T f g Shat (x t) (ψ t)‖ * θ t ^ 2 - γ * θ t)
          volume s T ∧
        v = artObjective T f g Shat γ θ x ψ s } := rfl

end ArtDynamics

/-! ### 3. ART-RL Gaussian Policies, Exploratory Dynamics, and Moments -/

section ArtRlDefs
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The **ART-RL Gaussian policy** `π^{(λ)}(· | t, x, ψ) = N(μ(t, x, ψ), λ / ‖Q(x, ψ)‖)`,
represented as `ProbabilityTheory.gaussianReal`. -/
@[expose] noncomputable def gaussianPolicy (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H)
    (μ : ℝ → H → ℝ → ℝ) (lam : ℝ) (t : ℝ) (x : H) (ψ : ℝ) : Measure ℝ :=
  gaussianReal (μ t x ψ) (lam / ‖eulerErrorCoeff T f g Shat x ψ‖).toNNReal

lemma gaussianPolicy_def (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H)
    (μ : ℝ → H → ℝ → ℝ) (lam : ℝ) :
    gaussianPolicy T f g Shat μ lam = fun t x ψ ↦
      gaussianReal (μ t x ψ) (lam / ‖eulerErrorCoeff T f g Shat x ψ‖).toNNReal := rfl

lemma gaussianPolicy_apply (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H)
    (μ : ℝ → H → ℝ → ℝ) (lam : ℝ) (t : ℝ) (x : H) (ψ : ℝ) :
    gaussianPolicy T f g Shat μ lam t x ψ =
      gaussianReal (μ t x ψ) (lam / ‖eulerErrorCoeff T f g Shat x ψ‖).toNNReal := rfl

/-- Every `gaussianPolicy` is a probability measure. -/
lemma gaussianPolicy_isProbabilityMeasure (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H)
    (μ : ℝ → H → ℝ → ℝ) (lam : ℝ) (t : ℝ) (x : H) (ψ : ℝ) :
    IsProbabilityMeasure (gaussianPolicy T f g Shat μ lam t x ψ) := by
  rw [gaussianPolicy_apply]; infer_instance

/-- `(x, ψ)` solves the **ART-RL exploratory dynamics** under Gaussian policy mean `μ` on `[s, T]`
when `x'(t) = ∫ θ, θ • F(x(t), ψ(t)) ∂π` and `ψ'(t) = ∫ θ, θ ∂π` on `(s, T)`. Since
`∫ θ, θ ∂gaussianReal m v = m`, this coincides with `IsArtTrajectory` at control
`t ↦ μ t (x t) (ψ t)`. -/
@[expose] def IsExploratoryTrajectory (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H)
    (μ : ℝ → H → ℝ → ℝ) (s : ℝ) (x : ℝ → H) (ψ : ℝ → ℝ) : Prop :=
  IsArtTrajectory T f g Shat s (fun t ↦ μ t (x t) (ψ t)) x ψ

lemma isExploratoryTrajectory_def (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H)
    (μ : ℝ → H → ℝ → ℝ) (s : ℝ) (x : ℝ → H) (ψ : ℝ → ℝ) :
    IsExploratoryTrajectory T f g Shat μ s x ψ =
      IsArtTrajectory T f g Shat s (fun t ↦ μ t (x t) (ψ t)) x ψ := rfl

@[simp, grind =]
lemma isExploratoryTrajectory_iff {T : ℝ} {f g : ℝ → ℝ} {Shat : ℝ → H → H}
    {μ : ℝ → H → ℝ → ℝ} {s : ℝ} {x : ℝ → H} {ψ : ℝ → ℝ} :
    IsExploratoryTrajectory T f g Shat μ s x ψ ↔
      IsArtTrajectory T f g Shat s (fun t ↦ μ t (x t) (ψ t)) x ψ := Iff.rfl

/-- The **ART-RL objective** `J^{π^{(λ)}}(s, y, φ)` along an exploratory trajectory `(x, ψ)`,
integrating the running cost `θ ↦ -‖Q(x(t), ψ(t))‖ θ^2 - γ θ` against the Gaussian policy
`π^{(λ)}(· | t, x(t), ψ(t))` and adding `(γ + λ) T`. -/
@[expose] noncomputable def artRlObjective (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H)
    (γ lam : ℝ) (μ : ℝ → H → ℝ → ℝ) (x : ℝ → H) (ψ : ℝ → ℝ) (s : ℝ) : ℝ :=
  (∫ t in s..T, ∫ θ : ℝ, (-‖eulerErrorCoeff T f g Shat (x t) (ψ t)‖ * θ ^ 2 - γ * θ)
      ∂(gaussianPolicy T f g Shat μ lam t (x t) (ψ t))) +
    (γ + lam) * T

lemma artRlObjective_def (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H)
    (γ lam : ℝ) (μ : ℝ → H → ℝ → ℝ) (x : ℝ → H) (ψ : ℝ → ℝ) :
    artRlObjective T f g Shat γ lam μ x ψ = fun s ↦
      (∫ t in s..T, ∫ θ : ℝ, (-‖eulerErrorCoeff T f g Shat (x t) (ψ t)‖ * θ ^ 2 - γ * θ)
          ∂(gaussianPolicy T f g Shat μ lam t (x t) (ψ t))) +
        (γ + lam) * T := rfl

lemma artRlObjective_apply (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H)
    (γ lam : ℝ) (μ : ℝ → H → ℝ → ℝ) (x : ℝ → H) (ψ : ℝ → ℝ) (s : ℝ) :
    artRlObjective T f g Shat γ lam μ x ψ s =
      (∫ t in s..T, ∫ θ : ℝ, (-‖eulerErrorCoeff T f g Shat (x t) (ψ t)‖ * θ ^ 2 - γ * θ)
          ∂(gaussianPolicy T f g Shat μ lam t (x t) (ψ t))) +
        (γ + lam) * T := rfl

/-- The **ART-RL optimal value function** `V^{(λ)}(s, y, φ)` as the supremum of
`artRlObjective` over Gaussian policy means `μ` admitting an exploratory trajectory from
`(s, y, φ)` with interval-integrable expected running cost. -/
@[expose] noncomputable def artRlValueFunction (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H)
    (γ lam : ℝ) (s : ℝ) (y : H) (φ : ℝ) : ℝ :=
  sSup { v : ℝ | ∃ μ x ψ, x s = y ∧ ψ s = φ ∧ IsExploratoryTrajectory T f g Shat μ s x ψ ∧
    IntervalIntegrable (fun t ↦
      ∫ θ : ℝ, (-‖eulerErrorCoeff T f g Shat (x t) (ψ t)‖ * θ ^ 2 - γ * θ)
        ∂(gaussianPolicy T f g Shat μ lam t (x t) (ψ t))) volume s T ∧
    v = artRlObjective T f g Shat γ lam μ x ψ s }

lemma artRlValueFunction_def (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H)
    (γ lam : ℝ) :
    artRlValueFunction T f g Shat γ lam = fun s y φ ↦
      sSup { v : ℝ | ∃ μ x ψ, x s = y ∧ ψ s = φ ∧ IsExploratoryTrajectory T f g Shat μ s x ψ ∧
        IntervalIntegrable (fun t ↦
          ∫ θ : ℝ, (-‖eulerErrorCoeff T f g Shat (x t) (ψ t)‖ * θ ^ 2 - γ * θ)
            ∂(gaussianPolicy T f g Shat μ lam t (x t) (ψ t))) volume s T ∧
        v = artRlObjective T f g Shat γ lam μ x ψ s } := rfl

lemma artRlValueFunction_apply (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H)
    (γ lam : ℝ) (s : ℝ) (y : H) (φ : ℝ) :
    artRlValueFunction T f g Shat γ lam s y φ =
      sSup { v : ℝ | ∃ μ x ψ, x s = y ∧ ψ s = φ ∧ IsExploratoryTrajectory T f g Shat μ s x ψ ∧
        IntervalIntegrable (fun t ↦
          ∫ θ : ℝ, (-‖eulerErrorCoeff T f g Shat (x t) (ψ t)‖ * θ ^ 2 - γ * θ)
            ∂(gaussianPolicy T f g Shat μ lam t (x t) (ψ t))) volume s T ∧
        v = artRlObjective T f g Shat γ lam μ x ψ s } := rfl

end ArtRlDefs

/-! ### 4. Gaussian Policy Moment and Exploratory Drift Identities -/

section GaussianMoments
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- First moment of the Gaussian policy: `∫ θ, θ ∂π^{(λ)}(· | t, x, ψ) = μ(t, x, ψ)`. -/
@[simp]
theorem integral_id_gaussianPolicy (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H)
    (μ : ℝ → H → ℝ → ℝ) (lam : ℝ) (t : ℝ) (x : H) (ψ : ℝ) :
    ∫ θ : ℝ, θ ∂(gaussianPolicy T f g Shat μ lam t x ψ) = μ t x ψ := by
  rw [gaussianPolicy_apply]
  exact integral_id_gaussianReal

/-- Second moment of the Gaussian policy when `0 ≤ λ`:
`∫ θ, θ^2 ∂π^{(λ)}(· | t, x, ψ) = μ(t, x, ψ)^2 + λ / ‖Q(x, ψ)‖`. -/
theorem integral_sq_gaussianPolicy (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H)
    (μ : ℝ → H → ℝ → ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (t : ℝ) (x : H) (ψ : ℝ) :
    ∫ θ : ℝ, θ ^ 2 ∂(gaussianPolicy T f g Shat μ lam t x ψ) =
      μ t x ψ ^ 2 + lam / ‖eulerErrorCoeff T f g Shat x ψ‖ := by
  rw [gaussianPolicy_apply, TauCeti.Probability.integral_sq_gaussianReal]
  have hnonneg : 0 ≤ lam / ‖eulerErrorCoeff T f g Shat x ψ‖ :=
    div_nonneg hlam (norm_nonneg _)
  rw [Real.coe_toNNReal _ hnonneg]
  ring

/-- Vanishing third centered moment of the Gaussian policy:
`∫ θ, (θ - μ(t, x, ψ))^3 ∂π^{(λ)}(· | t, x, ψ) = 0`. -/
@[simp]
theorem integral_centered_cube_gaussianPolicy (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H)
    (μ : ℝ → H → ℝ → ℝ) (lam : ℝ) (t : ℝ) (x : H) (ψ : ℝ) :
    ∫ θ : ℝ, (θ - μ t x ψ) ^ 3 ∂(gaussianPolicy T f g Shat μ lam t x ψ) = 0 := by
  rw [gaussianPolicy_apply]
  have h := TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal
    (μ t x ψ) (lam / ‖eulerErrorCoeff T f g Shat x ψ‖).toNNReal 1
  simpa [centralMoment, integral_id_gaussianReal] using h

/-- **Gaussian policy drift expectation**: averaging the vector field `θ • F(x, ψ)` over the
Gaussian policy yields `μ(t, x, ψ) • F(x, ψ)`. -/
theorem integral_exploratory_drift [CompleteSpace H] (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H)
    (μ : ℝ → H → ℝ → ℝ) (lam : ℝ) (t : ℝ) (x : H) (ψ : ℝ) :
    ∫ θ : ℝ, θ • probFlowField T f g Shat x ψ ∂(gaussianPolicy T f g Shat μ lam t x ψ) =
      μ t x ψ • probFlowField T f g Shat x ψ := by
  have hint : Integrable (fun θ : ℝ ↦ θ) (gaussianPolicy T f g Shat μ lam t x ψ) := by
    simpa [gaussianPolicy_apply] using
      TauCeti.integrable_pow_gaussianReal (μ t x ψ)
        (lam / ‖eulerErrorCoeff T f g Shat x ψ‖).toNNReal 1
  rw [integral_smul_const, integral_id_gaussianPolicy]

/-- Integral-dynamics equivalence for `IsExploratoryTrajectory`: averaging
`(θ • F(x(t), ψ(t)), θ)` under `gaussianPolicy T f g Shat μ lam t (x t) (ψ t)` recovers the
exploratory ODE drift `(μ(t, x(t), ψ(t)) • F(x(t), ψ(t)), μ(t, x(t), ψ(t)))`. -/
theorem isExploratoryTrajectory_iff_integral [CompleteSpace H]
    {T : ℝ} {f g : ℝ → ℝ} {Shat : ℝ → H → H} {μ : ℝ → H → ℝ → ℝ}
    (lam : ℝ) {s : ℝ} {x : ℝ → H} {ψ : ℝ → ℝ} :
    IsExploratoryTrajectory T f g Shat μ s x ψ ↔
      ContinuousOn x (Icc s T) ∧ ContinuousOn ψ (Icc s T) ∧
        IntervalIntegrable (fun t ↦ ∫ θ : ℝ, θ • probFlowField T f g Shat (x t) (ψ t)
          ∂(gaussianPolicy T f g Shat μ lam t (x t) (ψ t))) volume s T ∧
        IntervalIntegrable (fun t ↦ ∫ θ : ℝ, θ
          ∂(gaussianPolicy T f g Shat μ lam t (x t) (ψ t))) volume s T ∧
        ∀ t ∈ Ioo s T,
          HasDerivAt x (∫ θ : ℝ, θ • probFlowField T f g Shat (x t) (ψ t)
            ∂(gaussianPolicy T f g Shat μ lam t (x t) (ψ t))) t ∧
          HasDerivAt ψ (∫ θ : ℝ, θ
            ∂(gaussianPolicy T f g Shat μ lam t (x t) (ψ t))) t := by
  simp_rw [integral_exploratory_drift, integral_id_gaussianPolicy]
  exact isExploratoryTrajectory_iff.trans isArtTrajectory_iff

/-- **Gaussian policy running-cost identity**: when `0 ≤ λ` and `Q(x, ψ) ≠ 0`,
`∫ (-‖Q(x, ψ)‖ θ^2 - γ θ) ∂π^{(λ)} = -‖Q(x, ψ)‖ μ^2 - γ μ - λ`. -/
theorem gaussianPolicy_cost_integral (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H)
    (γ : ℝ) (μ : ℝ → H → ℝ → ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (t : ℝ) (x : H) (ψ : ℝ)
    (hQ : eulerErrorCoeff T f g Shat x ψ ≠ 0) :
    ∫ θ : ℝ, (-‖eulerErrorCoeff T f g Shat x ψ‖ * θ ^ 2 - γ * θ)
        ∂(gaussianPolicy T f g Shat μ lam t x ψ) =
      -‖eulerErrorCoeff T f g Shat x ψ‖ * μ t x ψ ^ 2 - γ * μ t x ψ - lam := by
  have h1 : Integrable (fun θ : ℝ ↦ θ) (gaussianPolicy T f g Shat μ lam t x ψ) := by
    simpa [gaussianPolicy_apply] using
      TauCeti.integrable_pow_gaussianReal (μ t x ψ)
        (lam / ‖eulerErrorCoeff T f g Shat x ψ‖).toNNReal 1
  have h2 : Integrable (fun θ : ℝ ↦ θ ^ 2) (gaussianPolicy T f g Shat μ lam t x ψ) := by
    simpa [gaussianPolicy_apply] using
      TauCeti.integrable_pow_gaussianReal (μ t x ψ)
        (lam / ‖eulerErrorCoeff T f g Shat x ψ‖).toNNReal 2
  have hsub :
      ∫ θ : ℝ, (-‖eulerErrorCoeff T f g Shat x ψ‖ * θ ^ 2 - γ * θ)
          ∂(gaussianPolicy T f g Shat μ lam t x ψ) =
        -‖eulerErrorCoeff T f g Shat x ψ‖ *
            (∫ θ : ℝ, θ ^ 2 ∂(gaussianPolicy T f g Shat μ lam t x ψ)) -
          γ * (∫ θ : ℝ, θ ∂(gaussianPolicy T f g Shat μ lam t x ψ)) := by
    rw [integral_sub (h2.const_mul _) (h1.const_mul _),
      integral_const_mul, integral_const_mul]
  rw [hsub, integral_sq_gaussianPolicy T f g Shat μ hlam t x ψ,
    integral_id_gaussianPolicy]
  have hQnorm : ‖eulerErrorCoeff T f g Shat x ψ‖ ≠ 0 := norm_ne_zero_iff.mpr hQ
  field_simp [hQnorm]
  ring

/-- **Simplified mean-control form of the ART-RL objective** when `0 ≤ λ` and `Q ≠ 0` along
`(x, ψ)` on `[s, T]`. -/
theorem artRlObjective_eq_mean_form (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H)
    (γ : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (μ : ℝ → H → ℝ → ℝ) (x : ℝ → H) (ψ : ℝ → ℝ)
    {s : ℝ} (hsT : s ≤ T)
    (hQ : ∀ t ∈ Icc s T, eulerErrorCoeff T f g Shat (x t) (ψ t) ≠ 0) :
    artRlObjective T f g Shat γ lam μ x ψ s =
      (∫ t in s..T,
          (-‖eulerErrorCoeff T f g Shat (x t) (ψ t)‖ * μ t (x t) (ψ t) ^ 2 -
            γ * μ t (x t) (ψ t) - lam)) +
        (γ + lam) * T := by
  rw [artRlObjective_apply]
  congr 1
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le hsT] at ht
  exact gaussianPolicy_cost_integral T f g Shat γ μ hlam t (x t) (ψ t) (hQ t ht)

/-- At `λ = 0`, the ART-RL objective reduces directly to the deterministic ART objective under the
mean control `t ↦ μ t (x t) (ψ t)`, without requiring `Q ≠ 0`. -/
theorem artRlObjective_zero_lam (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H)
    (γ : ℝ) (μ : ℝ → H → ℝ → ℝ) (x : ℝ → H) (ψ : ℝ → ℝ) (s : ℝ) :
    artRlObjective T f g Shat γ 0 μ x ψ s =
      artObjective T f g Shat γ (fun t ↦ μ t (x t) (ψ t)) x ψ s := by
  simp only [artRlObjective_apply, artObjective_apply, gaussianPolicy_apply, zero_div,
    Real.toNNReal_zero, gaussianReal_zero_var, add_zero]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp [integral_dirac]

end GaussianMoments

end Papers.arxiv_2607_02137

end
