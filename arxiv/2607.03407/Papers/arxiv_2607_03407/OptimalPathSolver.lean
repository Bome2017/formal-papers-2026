module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Valyou, Jeremy Brandman, Sanghyun
   Lee, "Optimal mean-time path planning for unmanned underwater vehicles: a Hamilton-Jacobi
   approach", arXiv:2607.03407 (v1), https://arxiv.org/abs/2607.03407v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import Papers.arxiv_2607_03407.MeanReachability

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Backward-in-Time Optimal Path ODE and Forward Euler Path Solver

Formalization of the backward-in-time optimal path ordinary differential equation under feedback
heading control, equivalence between terminal-value backward trajectories and initial-value
control-direction / UUV transport trajectories, time-reversal initial-value transformation,
Carathéodory backward ODE existence and uniqueness, the backward-in-time Forward Euler path
reconstruction scheme stated via `forwardEulerStep`, exactness on constant velocity fields,
first-order single-step consistency and multi-step global error bounds, and a concrete two-member
ensemble non-vacuity witness for Jonathan Valyou, Jeremy Brandman, and Sanghyun Lee,
*Optimal mean-time path planning for unmanned underwater vehicles: a Hamilton-Jacobi approach*
(`arXiv:2607.03407v1`), verified under standard Lean axioms.

## Main declarations

- **Optimal path velocity & backward ODE**: `optimalPathVelocity`, `IsBackwardOptimalPathOn`
  (`_def`, `_apply`, `_iff`, accessors, decomposition via `optPropulsion`, speed bounds, and
  `2π`-periodicity).
- **Forward–backward & time-reversal equivalences**:
  `isBackwardOptimalPathOn_and_initial_iff_isControlDirectionTrajOn`,
  `isUUVTransportOn_of_isBackwardOptimalPathOn`,
  `isBackwardOptimalPathOn_and_initial_iff_isUUVTransportOn_optPropulsion`, `timeReversedTraj`,
  `hasDerivAt_timeReversedTraj_iff`, `isBackwardOptimalPathOn_iff_timeReversed_ivp`.
- **Carathéodory backward existence & uniqueness**:
  `eq_sub_intervalIntegral_of_isBackwardOptimalPathOn`,
  `eqOn_backwardSol_of_isBackwardOptimalPathOn`, `eqOn_of_isBackwardOptimalPathOn`,
  `isCaratheodoryLipschitzOn_optimalPathVelocity_of_const_space`,
  `ensemble_backwardSol_optimalPath_spec`.
- **Backward-in-time Forward Euler path solver**: `backwardForwardEulerStep`,
  `backwardForwardEulerTraj`, `backwardForwardEulerTraj_const_step`,
  `backwardForwardEulerTraj_const_exact`, `backwardForwardEulerTraj_const_eq_initial`,
  `norm_backwardForwardEulerStep_sub_le`, `norm_backwardForwardEulerTraj_sub_le`.
- **Two-member ensemble witness**: `witness_backwardOptimalPath_and_euler`.

## Source correspondence

Anchored to `SpringerJournal/revision_v1_nocolor_nocomments.tex`
(`arXiv:2607.03407v1`):
- Section 2.6 (`\eqref{eqn:ODE}`, `\eqref{eqn:ode_governing}`–`\eqref{eqn:optimal_control_2}`):
  backward-in-time optimal path ODE with terminal reachability condition `y_i(T_i^*) = x_E`,
  `T_i^* = T_i(x_E, x_S, γ^*)`.
- Section 3.5 and Section 3.6:
  backward-in-time Forward Euler path reconstruction over `[0, T_i^*]` from `x_E` to `x_S`.

## Formalization Notes

None.
-/

public section

open InnerProductSpace ProbabilityTheory

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2607_03407

/-! ### 1. Backward-in-time optimal path ODE and forward–backward equivalences -/

section BackwardOptimalPath

/-- Feedback ground velocity field
`maxGroundSpeed (θ_star y t) (vc y t) sMax • polarUnitVec (θ_star y t)` governing the optimal path
trajectory at position `y` and time `t` under ocean current `vc`, maximum propulsion speed `sMax`,
and feedback heading control `θ_star`. -/
noncomputable def optimalPathVelocity
    (vc : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)) (sMax : ℝ)
    (θ_star : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) (y : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  maxGroundSpeed (θ_star y t) (vc y t) sMax • polarUnitVec (θ_star y t)

/-- Definitional unfolding of `Papers.arxiv_2607_03407.optimalPathVelocity`. -/
theorem optimalPathVelocity_def (vc : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2))
    (sMax : ℝ) (θ_star : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) :
    optimalPathVelocity vc sMax θ_star =
      fun y t ↦ maxGroundSpeed (θ_star y t) (vc y t) sMax • polarUnitVec (θ_star y t) := by rfl

/-- Evaluation formula for `Papers.arxiv_2607_03407.optimalPathVelocity`. -/
@[simp, grind =]
lemma optimalPathVelocity_apply (vc : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2))
    (sMax : ℝ) (θ_star : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) (y : EuclideanSpace ℝ (Fin 2))
    (t : ℝ) : optimalPathVelocity vc sMax θ_star y t =
      maxGroundSpeed (θ_star y t) (vc y t) sMax • polarUnitVec (θ_star y t) := by rfl

/-- Decomposition of `Papers.arxiv_2607_03407.optimalPathVelocity` as the sum of optimal water
propulsion `optPropulsion` and ocean current `vc`. -/
theorem optimalPathVelocity_eq_optPropulsion_add_current
    (vc : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)) (sMax : ℝ)
    (θ_star : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) (y : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    optimalPathVelocity vc sMax θ_star y t =
      optPropulsion (θ_star y t) (vc y t) sMax + vc y t :=
  (optPropulsion_add_current (θ_star y t) (vc y t) sMax).symm

/-- `Papers.arxiv_2607_03407.optimalPathVelocity` is `2π`-periodic in the feedback heading
field `θ_star`. -/
theorem optimalPathVelocity_add_two_pi
    (vc : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)) (sMax : ℝ)
    (θ_star : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) (y : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    optimalPathVelocity vc sMax (fun z s ↦ θ_star z s + 2 * Real.pi) y t =
      optimalPathVelocity vc sMax θ_star y t := by
  simp only [optimalPathVelocity_apply, maxGroundSpeed_add_two_pi, polarUnitVec_add_two_pi]

/-- Euclidean norm bounds on `Papers.arxiv_2607_03407.optimalPathVelocity` under subcritical
current `‖vc y t‖ < sMax`. -/
theorem norm_optimalPathVelocity_bounds
    {vc : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)} {sMax : ℝ}
    (θ_star : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) {y : EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hvc : ‖vc y t‖ < sMax) :
    sMax - ‖vc y t‖ ≤ ‖optimalPathVelocity vc sMax θ_star y t‖ ∧
      ‖optimalPathVelocity vc sMax θ_star y t‖ ≤ sMax + ‖vc y t‖ := by
  have hpos := (maxGroundSpeed_pos_of_norm_lt (θ_star y t) hvc).le
  rw [optimalPathVelocity_apply, norm_smul, Real.norm_of_nonneg hpos, norm_polarUnitVec, mul_one]
  exact maxGroundSpeed_bounds (θ_star y t) hvc

/-- Terminal-value backward optimal path predicate on `[0, T_star]`: `T_star` is positive, the
trajectory `y` terminates at `y T_star = xE`, is continuous on `[0, T_star]`, and solves
`y'(t) = optimalPathVelocity vc sMax θ_star (y t) t` on `(0, T_star)`. -/
def IsBackwardOptimalPathOn (vc : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2))
    (sMax : ℝ) (xE : EuclideanSpace ℝ (Fin 2)) (T_star : ℝ)
    (y : ℝ → EuclideanSpace ℝ (Fin 2)) (θ_star : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) : Prop :=
  0 < T_star ∧ y T_star = xE ∧ ContinuousOn y (Set.Icc 0 T_star) ∧
    ∀ t ∈ Set.Ioo 0 T_star, HasDerivAt y (optimalPathVelocity vc sMax θ_star (y t) t) t

/-- Definitional characterization of `Papers.arxiv_2607_03407.IsBackwardOptimalPathOn`. -/
theorem isBackwardOptimalPathOn_def
    (vc : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)) (sMax : ℝ)
    (xE : EuclideanSpace ℝ (Fin 2)) (T_star : ℝ) (y : ℝ → EuclideanSpace ℝ (Fin 2))
    (θ_star : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) :
    IsBackwardOptimalPathOn vc sMax xE T_star y θ_star =
      (0 < T_star ∧ y T_star = xE ∧ ContinuousOn y (Set.Icc 0 T_star) ∧
        ∀ t ∈ Set.Ioo 0 T_star,
          HasDerivAt y (optimalPathVelocity vc sMax θ_star (y t) t) t) := by rfl

/-- Characterization of `Papers.arxiv_2607_03407.IsBackwardOptimalPathOn`. -/
@[simp, grind =]
lemma isBackwardOptimalPathOn_iff {vc sMax xE T_star y θ_star} :
    IsBackwardOptimalPathOn vc sMax xE T_star y θ_star ↔
      0 < T_star ∧ y T_star = xE ∧ ContinuousOn y (Set.Icc 0 T_star) ∧
        ∀ t ∈ Set.Ioo 0 T_star,
          HasDerivAt y (optimalPathVelocity vc sMax θ_star (y t) t) t := Iff.rfl

/-- Positivity `0 < T_star` of the terminal reachability time of `IsBackwardOptimalPathOn`. -/
lemma IsBackwardOptimalPathOn.t_pos {vc sMax xE T_star y θ_star}
    (h : IsBackwardOptimalPathOn vc sMax xE T_star y θ_star) : 0 < T_star := h.1

/-- Terminal condition `y T_star = xE` of an `IsBackwardOptimalPathOn` trajectory. -/
lemma IsBackwardOptimalPathOn.terminal {vc sMax xE T_star y θ_star}
    (h : IsBackwardOptimalPathOn vc sMax xE T_star y θ_star) : y T_star = xE := h.2.1

/-- Continuity on `Set.Icc 0 T_star` of an `IsBackwardOptimalPathOn` trajectory. -/
lemma IsBackwardOptimalPathOn.continuousOn {vc sMax xE T_star y θ_star}
    (h : IsBackwardOptimalPathOn vc sMax xE T_star y θ_star) :
    ContinuousOn y (Set.Icc 0 T_star) := h.2.2.1

/-- Pointwise differential equation on `Set.Ioo 0 T_star` for `IsBackwardOptimalPathOn`. -/
lemma IsBackwardOptimalPathOn.hasDerivAt {vc sMax xE T_star y θ_star}
    (h : IsBackwardOptimalPathOn vc sMax xE T_star y θ_star) {t : ℝ} (ht : t ∈ Set.Ioo 0 T_star) :
    HasDerivAt y (optimalPathVelocity vc sMax θ_star (y t) t) t := h.2.2.2 t ht

/-- Equivalence between a backward terminal-value trajectory `IsBackwardOptimalPathOn` starting
at `y 0 = xS` and a forward control-direction trajectory `IsControlDirectionTrajOn` under the
induced open-loop heading `t ↦ θ_star (y t) t` terminating at `y T_star = xE`. -/
theorem isBackwardOptimalPathOn_and_initial_iff_isControlDirectionTrajOn
    {vc : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)} {sMax : ℝ}
    {xS xE : EuclideanSpace ℝ (Fin 2)} {T_star : ℝ} {y : ℝ → EuclideanSpace ℝ (Fin 2)}
    {θ_star : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ} :
    (IsBackwardOptimalPathOn vc sMax xE T_star y θ_star ∧ y 0 = xS) ↔
      (IsControlDirectionTrajOn vc sMax xS T_star y (fun t ↦ θ_star (y t) t) ∧
        y T_star = xE) := by
  simp only [isBackwardOptimalPathOn_iff, isControlDirectionTrajOn_iff, optimalPathVelocity_apply]
  tauto

/-- Bridge from `Papers.arxiv_2607_03407.IsBackwardOptimalPathOn` to
`Papers.arxiv_2607_03407.IsUUVTransportOn`: any backward optimal trajectory satisfying
`y 0 = xS` and `‖vc (y t) t‖ ≤ sMax` on `[0, T_star]` realizes a physical UUV transport
trajectory driven by `optPropulsion (θ_star (y t) t) (vc (y t) t) sMax` from `xS` to `xE`. -/
theorem isUUVTransportOn_of_isBackwardOptimalPathOn
    {vc : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)} {sMax : ℝ}
    {xS xE : EuclideanSpace ℝ (Fin 2)} {T_star : ℝ} {y : ℝ → EuclideanSpace ℝ (Fin 2)}
    {θ_star : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    (hbwd : IsBackwardOptimalPathOn vc sMax xE T_star y θ_star) (hy0 : y 0 = xS)
    (hvc : ∀ t ∈ Set.Icc 0 T_star, ‖vc (y t) t‖ ≤ sMax) :
    IsUUVTransportOn vc sMax xS T_star y
      (fun t ↦ optPropulsion (θ_star (y t) t) (vc (y t) t) sMax) ∧ y T_star = xE := by
  obtain ⟨hctrl, hyT⟩ :=
    isBackwardOptimalPathOn_and_initial_iff_isControlDirectionTrajOn.mp ⟨hbwd, hy0⟩
  exact ⟨isUUVTransportOn_optPropulsion_of_isControlDirectionTrajOn hctrl hvc, hyT⟩

/-- Full equivalence between `IsBackwardOptimalPathOn` with `y 0 = xS` and `IsUUVTransportOn`
under optimal propulsion `optPropulsion` with `y T_star = xE` when `‖vc (y t) t‖ ≤ sMax` along
the trajectory. -/
theorem isBackwardOptimalPathOn_and_initial_iff_isUUVTransportOn_optPropulsion
    {vc : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)} {sMax : ℝ}
    {xS xE : EuclideanSpace ℝ (Fin 2)} {T_star : ℝ} {y : ℝ → EuclideanSpace ℝ (Fin 2)}
    {θ_star : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    (hvc : ∀ t ∈ Set.Icc 0 T_star, ‖vc (y t) t‖ ≤ sMax) :
    (IsBackwardOptimalPathOn vc sMax xE T_star y θ_star ∧ y 0 = xS) ↔
      (IsUUVTransportOn vc sMax xS T_star y
        (fun t ↦ optPropulsion (θ_star (y t) t) (vc (y t) t) sMax) ∧ y T_star = xE) := by
  rw [isBackwardOptimalPathOn_and_initial_iff_isControlDirectionTrajOn,
    isControlDirectionTrajOn_iff_isUUVTransportOn_optPropulsion hvc]

/-! ### 2. Time-reversal initial-value transformation -/

/-- Time-reversed trajectory `z(τ) = y(T_star - τ)` converting a terminal-value problem at
`t = T_star` into a forward initial-value problem starting at `τ = 0`. -/
def timeReversedTraj (T_star : ℝ) (y : ℝ → EuclideanSpace ℝ (Fin 2)) (τ : ℝ) :
    EuclideanSpace ℝ (Fin 2) := y (T_star - τ)

/-- Definitional unfolding of `Papers.arxiv_2607_03407.timeReversedTraj`. -/
theorem timeReversedTraj_def (T_star : ℝ) (y : ℝ → EuclideanSpace ℝ (Fin 2)) :
    timeReversedTraj T_star y = fun τ ↦ y (T_star - τ) := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2607_03407.timeReversedTraj`. -/
@[simp, grind =]
lemma timeReversedTraj_apply (T_star : ℝ) (y : ℝ → EuclideanSpace ℝ (Fin 2)) (τ : ℝ) :
    timeReversedTraj T_star y τ = y (T_star - τ) := by rfl

/-- Initial value `timeReversedTraj T_star y 0 = y T_star`. -/
theorem timeReversedTraj_zero (T_star : ℝ) (y : ℝ → EuclideanSpace ℝ (Fin 2)) :
    timeReversedTraj T_star y 0 = y T_star := by simp

/-- Terminal value `timeReversedTraj T_star y T_star = y 0`. -/
theorem timeReversedTraj_at_T_star (T_star : ℝ) (y : ℝ → EuclideanSpace ℝ (Fin 2)) :
    timeReversedTraj T_star y T_star = y 0 := by simp

/-- Involution property `timeReversedTraj T_star (timeReversedTraj T_star y) = y`. -/
theorem timeReversedTraj_involutive (T_star : ℝ) (y : ℝ → EuclideanSpace ℝ (Fin 2)) :
    timeReversedTraj T_star (timeReversedTraj T_star y) = y := by ext τ; simp

/-- Time-reversal derivative equivalence: `timeReversedTraj T_star y` has derivative `-v` at `τ`
if and only if `y` has derivative `v` at `T_star - τ`. -/
theorem hasDerivAt_timeReversedTraj_iff {T_star τ : ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin 2)} {v : EuclideanSpace ℝ (Fin 2)} :
    HasDerivAt (timeReversedTraj T_star y) (-v) τ ↔ HasDerivAt y v (T_star - τ) := by
  constructor
  · intro hz
    have hsub : HasDerivAt (fun t : ℝ ↦ T_star - t) (-1) (T_star - τ) := by
      simpa only [zero_sub] using!
        (hasDerivAt_const (T_star - τ) T_star).fun_sub (hasDerivAt_id' (T_star - τ))
    have hz_at : HasDerivAt (timeReversedTraj T_star y) (-v) (T_star - (T_star - τ)) := by
      simpa only [sub_sub_cancel] using hz
    have hfn : (timeReversedTraj T_star y ∘ fun t : ℝ ↦ T_star - t) = y := by ext t; simp
    simpa only [hfn, neg_smul, one_smul, neg_neg] using! hz_at.scomp (T_star - τ) hsub
  · intro hy
    have hsub : HasDerivAt (fun s : ℝ ↦ T_star - s) (-1) τ := by
      simpa only [zero_sub] using! (hasDerivAt_const τ T_star).fun_sub (hasDerivAt_id' τ)
    simpa only [Function.comp_def, ← timeReversedTraj_def, neg_smul, one_smul] using!
      hy.scomp τ hsub

/-- Equivalence between `Papers.arxiv_2607_03407.IsBackwardOptimalPathOn` and the forward
initial-value problem for `z = timeReversedTraj T_star y` on `[0, T_star]` with initial value
`z 0 = xE` and velocity `-optimalPathVelocity vc sMax θ_star (z τ) (T_star - τ)`. -/
theorem isBackwardOptimalPathOn_iff_timeReversed_ivp
    {vc : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)} {sMax : ℝ}
    {xE : EuclideanSpace ℝ (Fin 2)} {T_star : ℝ} {y : ℝ → EuclideanSpace ℝ (Fin 2)}
    {θ_star : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ} :
    IsBackwardOptimalPathOn vc sMax xE T_star y θ_star ↔
      (0 < T_star ∧ timeReversedTraj T_star y 0 = xE ∧
        ContinuousOn (timeReversedTraj T_star y) (Set.Icc 0 T_star) ∧
        ∀ τ ∈ Set.Ioo 0 T_star,
          HasDerivAt (timeReversedTraj T_star y)
            (-optimalPathVelocity vc sMax θ_star
              (timeReversedTraj T_star y τ) (T_star - τ)) τ) := by
  have hmaps : MapsTo (fun s : ℝ ↦ T_star - s) (Set.Icc 0 T_star) (Set.Icc 0 T_star) :=
    fun s hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  constructor
  · rintro ⟨hT, hyT, hy_cont, hy_deriv⟩
    refine ⟨hT, by simpa [timeReversedTraj_zero] using hyT,
      hy_cont.comp (continuous_const.sub continuous_id).continuousOn hmaps, fun τ hτ ↦ ?_⟩
    rw [hasDerivAt_timeReversedTraj_iff, timeReversedTraj_apply]
    exact hy_deriv (T_star - τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  · rintro ⟨hT, hz0, hz_cont, hz_deriv⟩
    have hy_cont : ContinuousOn y (Set.Icc 0 T_star) := by
      rw [← timeReversedTraj_involutive T_star y]
      exact hz_cont.comp (continuous_const.sub continuous_id).continuousOn hmaps
    refine ⟨hT, by simpa [timeReversedTraj_zero] using hz0, hy_cont, fun t ht ↦ ?_⟩
    have hd := hasDerivAt_timeReversedTraj_iff.mp
      (hz_deriv (T_star - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    simpa only [timeReversedTraj_apply, sub_sub_cancel] using hd

/-! ### 3. Carathéodory backward ODE existence and uniqueness -/

/-- Every classical `IsBackwardOptimalPathOn` solution under an $L^1$-Carathéodory–Lipschitz
velocity field satisfies the backward integral equation
`y t = xE - ∫ s in t..T_star, optimalPathVelocity vc sMax θ_star (y s) s` on `[0, T_star]`. -/
theorem eq_sub_intervalIntegral_of_isBackwardOptimalPathOn
    {vc : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)} {sMax : ℝ}
    {xE : EuclideanSpace ℝ (Fin 2)} {T_star : ℝ} {y : ℝ → EuclideanSpace ℝ (Fin 2)}
    {θ_star : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ} {k : ℝ → ℝ}
    (hbwd : IsBackwardOptimalPathOn vc sMax xE T_star y θ_star)
    (hf : ODE.IsCaratheodoryLipschitzOn
      (fun t z ↦ optimalPathVelocity vc sMax θ_star z t) 0 T_star k) :
    ∀ t ∈ Set.Icc 0 T_star,
      y t = xE - ∫ s in t..T_star, optimalPathVelocity vc sMax θ_star (y s) s := by
  have hint_full := hf.integrableOn_comp hbwd.continuousOn
  intro t ht
  have hint_sub : IntervalIntegrable (fun s ↦ optimalPathVelocity vc sMax θ_star (y s) s)
      volume t T_star := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
    (hint_full.mono_set (Icc_subset_Icc_left ht.1))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.2
    (hbwd.continuousOn.mono (Icc_subset_Icc_left ht.1))
    (fun s hs ↦ hbwd.hasDerivAt ⟨lt_of_le_of_lt ht.1 hs.1, hs.2⟩) hint_sub
  rw [hbwd.terminal] at hftc
  exact eq_sub_of_add_eq (by rw [add_comm, ← sub_eq_iff_eq_add.mp hftc.symm])

/-- Carathéodory uniqueness for `Papers.arxiv_2607_03407.IsBackwardOptimalPathOn`: when the
feedback velocity field `(t, z) ↦ optimalPathVelocity vc sMax θ_star z t` is
$L^1$-Carathéodory–Lipschitz on `[0, T_star]`, every classical backward optimal path agrees on
`[0, T_star]` with the canonical Carathéodory solution `hf.backwardSol xE`. -/
theorem eqOn_backwardSol_of_isBackwardOptimalPathOn
    {vc : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)} {sMax : ℝ}
    {xE : EuclideanSpace ℝ (Fin 2)} {T_star : ℝ} {y : ℝ → EuclideanSpace ℝ (Fin 2)}
    {θ_star : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ} {k : ℝ → ℝ}
    (hbwd : IsBackwardOptimalPathOn vc sMax xE T_star y θ_star)
    (hf : ODE.IsCaratheodoryLipschitzOn
      (fun t z ↦ optimalPathVelocity vc sMax θ_star z t) 0 T_star k) :
    Set.EqOn y (hf.backwardSol xE) (Set.Icc 0 T_star) :=
  hf.eqOn_backwardSol_of_eq_sub_intervalIntegral hbwd.continuousOn
    (eq_sub_intervalIntegral_of_isBackwardOptimalPathOn hbwd hf)

/-- Any two classical `IsBackwardOptimalPathOn` trajectories with the same terminal target `xE`
and reachability time `T_star` coincide throughout `[0, T_star]` whenever the feedback velocity
field is $L^1$-Carathéodory–Lipschitz on `[0, T_star]`. -/
theorem eqOn_of_isBackwardOptimalPathOn
    {vc : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)} {sMax : ℝ}
    {xE : EuclideanSpace ℝ (Fin 2)} {T_star : ℝ} {y₁ y₂ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {θ_star : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ} {k : ℝ → ℝ}
    (hbwd₁ : IsBackwardOptimalPathOn vc sMax xE T_star y₁ θ_star)
    (hbwd₂ : IsBackwardOptimalPathOn vc sMax xE T_star y₂ θ_star)
    (hf : ODE.IsCaratheodoryLipschitzOn
      (fun t z ↦ optimalPathVelocity vc sMax θ_star z t) 0 T_star k) :
    Set.EqOn y₁ y₂ (Set.Icc 0 T_star) :=
  (eqOn_backwardSol_of_isBackwardOptimalPathOn hbwd₁ hf).trans
    (eqOn_backwardSol_of_isBackwardOptimalPathOn hbwd₂ hf).symm

/-- Spatially homogeneous optimal path velocity fields with continuous time dependence satisfy
`ODE.IsCaratheodoryLipschitzOn` on `[0, T_star]` with zero Lipschitz weight `fun _ ↦ 0`. -/
theorem isCaratheodoryLipschitzOn_optimalPathVelocity_of_const_space
    {vc : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)} {sMax T_star : ℝ}
    {θ_star : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ} {v : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hT : 0 ≤ T_star) (hv_cont : ContinuousOn v (Set.Icc 0 T_star))
    (hconst : ∀ y t, optimalPathVelocity vc sMax θ_star y t = v t) :
    ODE.IsCaratheodoryLipschitzOn
      (fun t z ↦ optimalPathVelocity vc sMax θ_star z t) 0 T_star (fun _ ↦ 0) := by
  have hv_int : IntegrableOn v (Set.Icc 0 T_star) := hv_cont.integrableOn_compact isCompact_Icc
  rw [ODE.isCaratheodoryLipschitzOn_iff]
  refine ⟨hT, integrableOn_zero, Filter.Eventually.of_forall fun _ ↦ le_rfl,
    fun _ ↦ by simpa only [hconst] using hv_int.aestronglyMeasurable,
    by simpa only [hconst] using hv_int,
    Filter.Eventually.of_forall fun _ _ _ ↦ by simp only [hconst, sub_self, norm_zero, zero_mul,
      le_rfl]⟩

/-- Ensemble Carathéodory existence and uniqueness package for the backward optimal path ODE
across `n` ocean-current models: for each member `i : Fin n`, `(hf i).backwardSol xE` is
continuous and absolutely continuous on `[0, T_star i]`, attains terminal state `xE` at
`T_star i`, solves the optimal-path ODE almost everywhere on `[0, T_star i]`, and is the unique
classical or integral solution on `[0, T_star i]`. -/
theorem ensemble_backwardSol_optimalPath_spec {n : ℕ}
    {vc : Fin n → EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)} {sMax : ℝ}
    {θ_star : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ} {T_star : Fin n → ℝ} {k : Fin n → ℝ → ℝ}
    (xE : EuclideanSpace ℝ (Fin 2))
    (hf : ∀ i : Fin n, ODE.IsCaratheodoryLipschitzOn
      (fun t z ↦ optimalPathVelocity (vc i) sMax θ_star z t) 0 (T_star i) (k i)) :
    ∀ i : Fin n,
      (hf i).backwardSol xE (T_star i) = xE ∧
      ContinuousOn ((hf i).backwardSol xE) (Set.Icc 0 (T_star i)) ∧
      AbsolutelyContinuousOnInterval ((hf i).backwardSol xE) 0 (T_star i) ∧
      (∀ᵐ t ∂volume.restrict (Set.Icc 0 (T_star i)),
        HasDerivAt ((hf i).backwardSol xE)
          (optimalPathVelocity (vc i) sMax θ_star ((hf i).backwardSol xE t) t) t) ∧
      (∀ y : ℝ → EuclideanSpace ℝ (Fin 2),
        IsBackwardOptimalPathOn (vc i) sMax xE (T_star i) y θ_star →
        Set.EqOn y ((hf i).backwardSol xE) (Set.Icc 0 (T_star i))) := fun i ↦
  ⟨(hf i).backwardSol_terminal xE, (hf i).continuousOn_backwardSol xE,
    (hf i).absolutelyContinuousOnInterval_backwardSol xE, (hf i).ae_hasDerivAt_backwardSol xE,
    fun _ hy ↦ eqOn_backwardSol_of_isBackwardOptimalPathOn hy (hf i)⟩

end BackwardOptimalPath

/-! ### 4. Backward-in-time Forward Euler optimal path solver -/

section BackwardEulerSolver

/-- Single backward-in-time Forward Euler update from time `t` to `t - dt` along the optimal
path velocity field, defined directly via canonical `forwardEulerStep` with step `-dt`. -/
noncomputable def backwardForwardEulerStep
    (vc : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)) (sMax : ℝ)
    (θ_star : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) (t dt : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  forwardEulerStep (fun z ↦ optimalPathVelocity vc sMax θ_star z t) (-dt) y

/-- Definitional unfolding of `Papers.arxiv_2607_03407.backwardForwardEulerStep` in terms of
canonical `forwardEulerStep`. -/
theorem backwardForwardEulerStep_def
    (vc : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)) (sMax : ℝ)
    (θ_star : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) (t dt : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    backwardForwardEulerStep vc sMax θ_star t dt y =
      forwardEulerStep (fun z ↦ optimalPathVelocity vc sMax θ_star z t) (-dt) y := by rfl

/-- Explicit subtraction formula for `Papers.arxiv_2607_03407.backwardForwardEulerStep`:
`y - dt • optimalPathVelocity vc sMax θ_star y t`. -/
@[simp, grind =]
lemma backwardForwardEulerStep_apply
    (vc : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)) (sMax : ℝ)
    (θ_star : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) (t dt : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    backwardForwardEulerStep vc sMax θ_star t dt y =
      y - dt • optimalPathVelocity vc sMax θ_star y t := by
  rw [backwardForwardEulerStep_def, forwardEulerStep_apply, neg_smul, ← sub_eq_add_neg]

/-- Zero-step identity for `Papers.arxiv_2607_03407.backwardForwardEulerStep`. -/
theorem backwardForwardEulerStep_zero_dt
    (vc : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)) (sMax : ℝ)
    (θ_star : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    backwardForwardEulerStep vc sMax θ_star t 0 y = y := by simp

/-- Multi-step backward-in-time Forward Euler trajectory iterating `N` uniform steps of size
`dt = T_star / N` backward from terminal state `xE` at time `T_star` down to `t = 0`. -/
noncomputable def backwardForwardEulerTraj
    (vc : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)) (sMax : ℝ)
    (θ_star : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) (xE : EuclideanSpace ℝ (Fin 2)) (T_star : ℝ)
    (N : ℕ) : ℕ → EuclideanSpace ℝ (Fin 2)
  | 0 => xE
  | k + 1 =>
      backwardForwardEulerStep vc sMax θ_star
        (T_star - (k : ℝ) * (T_star / (N : ℝ))) (T_star / (N : ℝ))
        (backwardForwardEulerTraj vc sMax θ_star xE T_star N k)

/-- Initial iterate `k = 0` of `Papers.arxiv_2607_03407.backwardForwardEulerTraj` equals
`xE`. -/
@[simp, grind =]
lemma backwardForwardEulerTraj_zero
    (vc : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)) (sMax : ℝ)
    (θ_star : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) (xE : EuclideanSpace ℝ (Fin 2)) (T_star : ℝ)
    (N : ℕ) : backwardForwardEulerTraj vc sMax θ_star xE T_star N 0 = xE := by
  rw [backwardForwardEulerTraj]

/-- Recursive step `k + 1` of `Papers.arxiv_2607_03407.backwardForwardEulerTraj`. -/
theorem backwardForwardEulerTraj_succ
    (vc : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)) (sMax : ℝ)
    (θ_star : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) (xE : EuclideanSpace ℝ (Fin 2)) (T_star : ℝ)
    (N k : ℕ) : backwardForwardEulerTraj vc sMax θ_star xE T_star N (k + 1) =
      backwardForwardEulerStep vc sMax θ_star
        (T_star - (k : ℝ) * (T_star / (N : ℝ))) (T_star / (N : ℝ))
        (backwardForwardEulerTraj vc sMax θ_star xE T_star N k) := by
  rw [backwardForwardEulerTraj]

/-- Stepwise closed-form formula for `Papers.arxiv_2607_03407.backwardForwardEulerTraj` under
a constant velocity field `optimalPathVelocity vc sMax θ_star y t = v₀`. -/
theorem backwardForwardEulerTraj_const_step
    {vc : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)} {sMax : ℝ}
    {θ_star : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ} {v₀ : EuclideanSpace ℝ (Fin 2)}
    (hconst : ∀ y t, optimalPathVelocity vc sMax θ_star y t = v₀)
    (xE : EuclideanSpace ℝ (Fin 2)) (T_star : ℝ) (N k : ℕ) :
    backwardForwardEulerTraj vc sMax θ_star xE T_star N k =
      xE - ((k : ℝ) * (T_star / (N : ℝ))) • v₀ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [backwardForwardEulerTraj_succ, backwardForwardEulerStep_apply, hconst, ih,
      Nat.cast_add_one, add_mul, one_mul, add_smul, sub_sub]

/-- Exactness of `Papers.arxiv_2607_03407.backwardForwardEulerTraj` on spatially and temporally
constant velocity fields: for every `0 < N`, all iterates `k ≤ N` match the exact affine
trajectory at `T_star - k * (T_star / N)`, and step `k = N` evaluates to `xE - T_star • v₀`. -/
theorem backwardForwardEulerTraj_const_exact
    {vc : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)} {sMax : ℝ}
    {θ_star : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ} {v₀ : EuclideanSpace ℝ (Fin 2)}
    (hconst : ∀ y t, optimalPathVelocity vc sMax θ_star y t = v₀)
    (xE : EuclideanSpace ℝ (Fin 2)) (T_star : ℝ) {N : ℕ} (hN : 0 < N) :
    (∀ k ≤ N, backwardForwardEulerTraj vc sMax θ_star xE T_star N k =
        xE - ((k : ℝ) * (T_star / (N : ℝ))) • v₀) ∧
      backwardForwardEulerTraj vc sMax θ_star xE T_star N N = xE - T_star • v₀ := by
  refine ⟨fun k _ ↦ backwardForwardEulerTraj_const_step hconst xE T_star N k, ?_⟩
  rw [backwardForwardEulerTraj_const_step hconst xE T_star N N,
    mul_div_cancel₀ T_star (Nat.cast_ne_zero.mpr hN.ne')]

/-- Exact initial-point recovery for `Papers.arxiv_2607_03407.backwardForwardEulerTraj` on
constant velocity fields: whenever `xE - xS = T_star • v₀` and `0 < N`, the `N`-step backward
Forward Euler trajectory recovers `xS` at step `N`. -/
theorem backwardForwardEulerTraj_const_eq_initial
    {vc : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)} {sMax : ℝ}
    {θ_star : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ} {v₀ xS xE : EuclideanSpace ℝ (Fin 2)}
    {T_star : ℝ} {N : ℕ} (hconst : ∀ y t, optimalPathVelocity vc sMax θ_star y t = v₀)
    (hN : 0 < N) (hdisp : xE - xS = T_star • v₀) :
    backwardForwardEulerTraj vc sMax θ_star xE T_star N N = xS := by
  rw [(backwardForwardEulerTraj_const_exact hconst xE T_star hN).2, ← hdisp, sub_sub_cancel]

/-- First-order single-step consistency (quadratic local truncation error bound) for
`Papers.arxiv_2607_03407.backwardForwardEulerStep`: if `y` is continuous on `[t - dt, t]`,
satisfies `y'(τ) = optimalPathVelocity vc sMax θ_star (y τ) τ` on `(t - dt, t)`, and its velocity
variation from `t` is bounded by `M * (t - τ)` on `[t - dt, t]`, then the single-step defect at
`t - dt` is at most `(M / 2) * dt ^ 2`. -/
theorem norm_backwardForwardEulerStep_sub_le
    {vc : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)} {sMax : ℝ}
    {θ_star : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ} {y : ℝ → EuclideanSpace ℝ (Fin 2)}
    {t dt M : ℝ} (hdt : 0 ≤ dt) (hy_cont : ContinuousOn y (Set.Icc (t - dt) t))
    (hy_deriv : ∀ τ ∈ Set.Ioo (t - dt) t,
      HasDerivAt y (optimalPathVelocity vc sMax θ_star (y τ) τ) τ)
    (hvar : ∀ τ ∈ Set.Icc (t - dt) t,
      ‖optimalPathVelocity vc sMax θ_star (y τ) τ -
        optimalPathVelocity vc sMax θ_star (y t) t‖ ≤ M * (t - τ)) :
    ‖backwardForwardEulerStep vc sMax θ_star t dt (y t) - y (t - dt)‖ ≤ (M / 2) * dt ^ 2 := by
  rcases hdt.eq_or_lt with rfl | hdt_pos
  · simp
  · have hab : t - dt ≤ t := by linarith
    let f' : ℝ → EuclideanSpace ℝ (Fin 2) := fun τ ↦ optimalPathVelocity vc sMax θ_star (y τ) τ
    let vt : EuclideanSpace ℝ (Fin 2) := f' t
    have hf'_ae : f' =ᵐ[volume.restrict (Set.Icc (t - dt) t)] deriv y := by
      have hne_l : ∀ᵐ τ : ℝ, τ ≠ t - dt := by simp [ae_iff, measure_singleton]
      have hne_r : ∀ᵐ τ : ℝ, τ ≠ t := by simp [ae_iff, measure_singleton]
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hne_l, hne_r] with τ hτl hτr hτ
      exact (hy_deriv τ ⟨hτ.1.lt_of_ne' hτl, hτ.2.lt_of_ne hτr⟩).deriv.symm
    have hf'_meas : AEStronglyMeasurable f' (volume.restrict (Set.Icc (t - dt) t)) :=
      (aestronglyMeasurable_deriv y _).congr hf'_ae.symm
    have hM0 : 0 ≤ M := by
      have h0 := (norm_nonneg _).trans (hvar (t - dt) ⟨le_rfl, hab⟩)
      rw [sub_sub_cancel] at h0; exact nonneg_of_mul_nonneg_left h0 hdt_pos
    have hf'_int : IntervalIntegrable f' volume (t - dt) t := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
      refine (integrableOn_const (C := M * dt + ‖vt‖) measure_Icc_lt_top.ne).mono' hf'_meas ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
      calc ‖f' τ‖ = ‖(f' τ - vt) + vt‖ := by abel_nf
        _ ≤ ‖f' τ - vt‖ + ‖vt‖ := norm_add_le _ _
        _ ≤ M * (t - τ) + ‖vt‖ := add_le_add (hvar τ hτ) le_rfl
        _ ≤ M * dt + ‖vt‖ := by gcongr; linarith [hτ.1]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hy_cont hy_deriv hf'_int
    have hconst_int : ∫ τ in (t - dt)..t, vt = dt • vt := by
      rw [intervalIntegral.integral_const, sub_sub_cancel]
    have herr_eq : backwardForwardEulerStep vc sMax θ_star t dt (y t) - y (t - dt) =
        ∫ τ in (t - dt)..t, (f' τ - vt) := by
      rw [backwardForwardEulerStep_apply, show optimalPathVelocity vc sMax θ_star (y t) t = vt
        from rfl, sub_right_comm, ← hftc, ← hconst_int,
        ← intervalIntegral.integral_sub hf'_int intervalIntegrable_const]
    have hlin_int : IntervalIntegrable (fun τ : ℝ ↦ M * (t - τ)) volume (t - dt) t :=
      (continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable _ _
    have hlin_eval : ∫ τ in (t - dt)..t, M * (t - τ) = (M / 2) * dt ^ 2 := by
      let G : ℝ → ℝ := fun τ ↦ -(M / 2) * (t - τ) ^ 2
      have hG : ∀ τ ∈ uIcc (t - dt) t, HasDerivAt G (M * (t - τ)) τ := fun τ _ ↦ by
        have hsub : HasDerivAt (fun s : ℝ ↦ t - s) (-1) τ := by
          simpa only [zero_sub] using! (hasDerivAt_const τ t).fun_sub (hasDerivAt_id' τ)
        exact (((hasDerivAt_pow 2 (t - τ)).comp τ hsub).const_mul (-(M / 2))).congr_deriv
          (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG hlin_int]
      simp only [G, sub_self, sub_sub_cancel]; ring
    rw [herr_eq, ← hlin_eval]
    exact intervalIntegral.norm_integral_le_of_norm_le hab
      (Filter.Eventually.of_forall fun τ hτ ↦ hvar τ (Set.Ioc_subset_Icc_self hτ)) hlin_int

/-- Global first-order discrete Grönwall error bound for
`Papers.arxiv_2607_03407.backwardForwardEulerTraj`: if `y` solves `IsBackwardOptimalPathOn` on
`[0, T_star]`, `optimalPathVelocity` is spatially `L`-Lipschitz (`0 ≤ L`), and the velocity along
`y` is `M`-Lipschitz in time (`0 ≤ M`), then for every `0 < N` and `k ≤ N`, step `k` approximates
`y (T_star - k * (T_star / N))` within `(M / 2) * (T_star / N) * (k * (T_star / N)) * exp (...)`,
yielding `O(1 / N)` global convergence at `k = N` (`y 0`). -/
theorem norm_backwardForwardEulerTraj_sub_le
    {vc : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)} {sMax : ℝ}
    {θ_star : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ} {xE : EuclideanSpace ℝ (Fin 2)} {T_star L M : ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin 2)} (hbwd : IsBackwardOptimalPathOn vc sMax xE T_star y θ_star)
    (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hlip : ∀ z₁ z₂ : EuclideanSpace ℝ (Fin 2), ∀ t ∈ Set.Icc 0 T_star,
      ‖optimalPathVelocity vc sMax θ_star z₁ t -
        optimalPathVelocity vc sMax θ_star z₂ t‖ ≤ L * ‖z₁ - z₂‖)
    (hvar : ∀ τ₁ ∈ Set.Icc 0 T_star, ∀ τ₂ ∈ Set.Icc 0 T_star,
      ‖optimalPathVelocity vc sMax θ_star (y τ₁) τ₁ -
        optimalPathVelocity vc sMax θ_star (y τ₂) τ₂‖ ≤ M * |τ₁ - τ₂|)
    {N : ℕ} (hN : 0 < N) :
    let dt : ℝ := T_star / (N : ℝ)
    (∀ k ≤ N, ‖backwardForwardEulerTraj vc sMax θ_star xE T_star N k -
        y (T_star - (k : ℝ) * dt)‖ ≤
        (M / 2) * dt * ((k : ℝ) * dt) * Real.exp (L * ((k : ℝ) * dt))) ∧
      ‖backwardForwardEulerTraj vc sMax θ_star xE T_star N N - y 0‖ ≤
        (M / 2) * T_star * Real.exp (L * T_star) * dt := by
  intro dt
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hdt : 0 ≤ dt := (div_pos hbwd.t_pos hN_pos).le
  have hNdt : (N : ℝ) * dt = T_star := mul_div_cancel₀ T_star hN_pos.ne'
  have hstep_all : ∀ k ≤ N,
      ‖backwardForwardEulerTraj vc sMax θ_star xE T_star N k - y (T_star - (k : ℝ) * dt)‖ ≤
        (M / 2) * dt * ((k : ℝ) * dt) * Real.exp (L * ((k : ℝ) * dt)) := by
    intro k hk
    induction k with
    | zero => simp [hbwd.terminal]
    | succ k ih =>
      have hk_real : (k : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hk
      let tk : ℝ := T_star - (k : ℝ) * dt
      have htk_sub_nonneg : 0 ≤ tk - dt := by
        dsimp [tk]; linarith [mul_le_mul_of_nonneg_right hk_real hdt]
      have htk_le : tk ≤ T_star := by dsimp [tk]; linarith [mul_nonneg (Nat.cast_nonneg k) hdt]
      have hsub_Icc : Set.Icc (tk - dt) tk ⊆ Set.Icc 0 T_star :=
        fun s hs ↦ ⟨htk_sub_nonneg.trans hs.1, hs.2.trans htk_le⟩
      have hsub_Ioo : Set.Ioo (tk - dt) tk ⊆ Set.Ioo 0 T_star :=
        fun s hs ↦ ⟨lt_of_le_of_lt htk_sub_nonneg hs.1, lt_of_lt_of_le hs.2 htk_le⟩
      have htk_mem : tk ∈ Set.Icc 0 T_star := hsub_Icc ⟨by linarith, le_rfl⟩
      let Yk := backwardForwardEulerTraj vc sMax θ_star xE T_star N k
      have hstab : ‖backwardForwardEulerStep vc sMax θ_star tk dt Yk -
          backwardForwardEulerStep vc sMax θ_star tk dt (y tk)‖ ≤ (1 + L * dt) * ‖Yk - y tk‖ := by
        calc ‖backwardForwardEulerStep vc sMax θ_star tk dt Yk -
              backwardForwardEulerStep vc sMax θ_star tk dt (y tk)‖
          _ = ‖(Yk - y tk) - dt • (optimalPathVelocity vc sMax θ_star Yk tk -
                optimalPathVelocity vc sMax θ_star (y tk) tk)‖ := by
              simp only [backwardForwardEulerStep_apply, smul_sub]; abel_nf
          _ ≤ ‖Yk - y tk‖ + ‖dt • (optimalPathVelocity vc sMax θ_star Yk tk -
                optimalPathVelocity vc sMax θ_star (y tk) tk)‖ := norm_sub_le _ _
          _ = ‖Yk - y tk‖ + dt * ‖optimalPathVelocity vc sMax θ_star Yk tk -
                optimalPathVelocity vc sMax θ_star (y tk) tk‖ := by
              rw [norm_smul, Real.norm_of_nonneg hdt]
          _ ≤ ‖Yk - y tk‖ + dt * (L * ‖Yk - y tk‖) :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left (hlip Yk (y tk) tk htk_mem) hdt)
          _ = (1 + L * dt) * ‖Yk - y tk‖ := by ring
      have hloc := norm_backwardForwardEulerStep_sub_le hdt (hbwd.continuousOn.mono hsub_Icc)
        (fun τ hτ ↦ hbwd.hasDerivAt (hsub_Ioo hτ)) fun τ hτ ↦ by
          have hv := hvar τ (hsub_Icc hτ) tk htk_mem
          rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hτ.2)] at hv
      rw [backwardForwardEulerTraj_succ,
        show T_star - ((k + 1 : ℕ) : ℝ) * dt = tk - dt by dsimp [tk]; push_cast; ring]
      have htri : ‖backwardForwardEulerStep vc sMax θ_star tk dt Yk - y (tk - dt)‖ ≤
          (1 + L * dt) * ‖Yk - y tk‖ + (M / 2) * dt ^ 2 := by
        refine (le_trans (by rw [show backwardForwardEulerStep vc sMax θ_star tk dt Yk -
            y (tk - dt) = (backwardForwardEulerStep vc sMax θ_star tk dt Yk -
              backwardForwardEulerStep vc sMax θ_star tk dt (y tk)) +
            (backwardForwardEulerStep vc sMax θ_star tk dt (y tk) - y (tk - dt)) by abel])
          (norm_add_le _ _)).trans (add_le_add hstab hloc)
      have hexp_step : 1 + L * dt ≤ Real.exp (L * dt) := by
        linarith [Real.add_one_le_exp (L * dt)]
      have hexp_ge_one : 1 ≤ Real.exp (L * (((k + 1 : ℕ) : ℝ) * dt)) :=
        Real.one_le_exp (mul_nonneg hL (mul_nonneg (Nat.cast_nonneg _) hdt))
      have hexp_mul : Real.exp (L * dt) * Real.exp (L * ((k : ℝ) * dt)) =
          Real.exp (L * (((k + 1 : ℕ) : ℝ) * dt)) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      calc ‖backwardForwardEulerStep vc sMax θ_star tk dt Yk - y (tk - dt)‖
        _ ≤ Real.exp (L * dt) * ((M / 2) * dt * ((k : ℝ) * dt) * Real.exp (L * ((k : ℝ) * dt))) +
            (M / 2) * dt ^ 2 * Real.exp (L * (((k + 1 : ℕ) : ℝ) * dt)) :=
          htri.trans (add_le_add
            (mul_le_mul hexp_step (ih (Nat.le_of_succ_le hk)) (norm_nonneg _) (by positivity))
            (le_mul_of_one_le_right (by positivity) hexp_ge_one))
        _ = (M / 2) * dt * ((k : ℝ) * dt) * (Real.exp (L * dt) * Real.exp (L * ((k : ℝ) * dt))) +
            (M / 2) * dt ^ 2 * Real.exp (L * (((k + 1 : ℕ) : ℝ) * dt)) := by ring
        _ = (M / 2) * dt * (((k + 1 : ℕ) : ℝ) * dt) *
            Real.exp (L * (((k + 1 : ℕ) : ℝ) * dt)) := by rw [hexp_mul]; push_cast; ring
  refine ⟨hstep_all, ?_⟩
  have hfinal := hstep_all N le_rfl
  rw [hNdt, sub_self] at hfinal; exact hfinal.trans_eq (by ring)

end BackwardEulerSolver

/-! ### 5. Non-vacuity witness: two-member ensemble trajectory and Euler path recovery -/

section Witness

/-- Intended-domain two-member ensemble non-vacuity witness (`n = 2`, weights `(1/2, 1/2)`,
`sMax = 2`, distinct non-zero orthogonal currents `vc 0 = (1, 0)` and `vc 1 = (0, 1)`, start
`xS = 0`, target `xE = (2, 0)`, optimal feedback heading `θ_star = 0`, and exact member
reachability times `T_star 0 = 2 / 3` and `T_star 1 = 2 / √3`): verifies ensemble regularity,
path-travel-time agreement `T_star i = timeDepTravelTime (vc i) sMax γ_star`,
`IsBackwardOptimalPathOn`, `y i 0 = xS`, `IsUUVTransportOn` via `optPropulsion`, Carathéodory
backward solution uniqueness, and exact backward Forward Euler path recovery of `xS` for every
step count `N ≥ 1`. -/
theorem witness_backwardOptimalPath_and_euler :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Set.univ
    let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let sMax : ℝ := 2
    let vc : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) :=
      ![fun _ _ ↦ WithLp.toLp 2 ![1, 0], fun _ _ ↦ WithLp.toLp 2 ![0, 1]]
    let xS : EuclideanSpace ℝ (Fin 2) := 0
    let xE : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    let θ_star : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun _ _ ↦ 0
    let T_star : Fin 2 → ℝ := ![2 / 3, 2 / Real.sqrt 3]
    let y : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 2) :=
      ![fun t ↦ (3 * t) • polarUnitVec 0, fun t ↦ (Real.sqrt 3 * t) • polarUnitVec 0]
    let γ_star : UnitSpeedPath Ω := UnitSpeedPath.straight xS xE (Set.subset_univ _)
    IsProbDist p ∧ IsEnsembleRegularOn Ω sMax 1 0 vc ∧
      vc 0 0 0 ≠ vc 1 0 0 ∧ (∀ i : Fin 2, vc i 0 0 ≠ 0) ∧
      minMeanReachabilityTime Ω p vc sMax xS xE = timeDepMeanReachabilityTime p vc sMax γ_star ∧
      ∀ i : Fin 2,
        T_star i = timeDepTravelTime (vc i) sMax γ_star ∧
        IsBackwardOptimalPathOn (vc i) sMax xE (T_star i) (y i) θ_star ∧
        y i 0 = xS ∧
        IsUUVTransportOn (vc i) sMax xS (T_star i) (y i)
          (fun t ↦ optPropulsion (θ_star (y i t) t) (vc i (y i t) t) sMax) ∧
        (∃ hcara : ODE.IsCaratheodoryLipschitzOn
            (fun t z ↦ optimalPathVelocity (vc i) sMax θ_star z t) 0 (T_star i) (fun _ ↦ 0),
          Set.EqOn (y i) (hcara.backwardSol xE) (Set.Icc 0 (T_star i))) ∧
        (∀ N : ℕ, 1 ≤ N →
          backwardForwardEulerTraj (vc i) sMax θ_star xE (T_star i) N N = xS) := by
  intro Ω p sMax vc xS xE θ_star T_star y γ_star
  have hp : IsProbDist p := isProbDist_iff.mpr
    ⟨fun i ↦ by fin_cases i <;> norm_num [p], by simp [p, Fin.sum_univ_two]; norm_num⟩
  have hv_const : ∀ (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ), vc i x t = vc i 0 0 :=
    fun i _ _ ↦ by fin_cases i <;> rfl
  have hv_norm : ∀ i : Fin 2, ‖vc i 0 0‖ = 1 := fun i ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, euclid2_norm_sq_eq]
    fin_cases i <;> simp only [vc] <;> norm_num
  have hreg : IsEnsembleRegularOn Ω sMax 1 0 vc := isEnsembleRegularOn_iff.mpr
    ⟨by norm_num [sMax], fun i ↦ isCurrentRegularOn_iff.mpr
      ⟨by norm_num [sMax], fun x _ t ↦ by rw [hv_const i x t, hv_norm i],
        fun t ↦ by
          rw [show (fun x ↦ vc i x t) = fun _ ↦ vc i 0 0 from funext fun x ↦ hv_const i x t]
          exact continuousOn_const,
        fun x _ t₁ t₂ ↦ by rw [hv_const i x t₁, hv_const i x t₂, sub_self, norm_zero, zero_mul]⟩⟩
  have hdistinct : vc 0 0 0 ≠ vc 1 0 0 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp only [vc, Matrix.cons_val_zero] at h0; norm_num at h0
  have hnz : ∀ i : Fin 2, vc i 0 0 ≠ 0 := fun i h ↦ by
    have hn := hv_norm i; rw [h, norm_zero] at hn; norm_num at hn
  have hxE_eq : xE = (2 : ℝ) • polarUnitVec 0 := by
    ext k; fin_cases k <;> simp [xE, polarUnitVec_apply]
  have hxE_norm : ‖xE - xS‖ = 2 := by
    rw [sub_zero, hxE_eq, norm_smul, Real.norm_of_nonneg (by norm_num), norm_polarUnitVec, mul_one]
  have hxE_ne : xE ≠ xS := fun h ↦ by
    rw [h, sub_self, norm_zero] at hxE_norm; norm_num at hxE_norm
  have hunit_angle : polarUnitVec (UnitSpeedPath.straightAngle xS xE) = polarUnitVec 0 := by
    rw [UnitSpeedPath.polarUnitVec_straightAngle hxE_ne, hxE_norm, sub_zero, hxE_eq, smul_smul]
    norm_num
  have hspd0 : maxGroundSpeed 0 (vc 0 0 0) sMax = 3 := by
    rw [maxGroundSpeed_apply, euclid2_inner_eq, euclid2_inner_eq]
    simp only [vc, polarUnitVec_apply, polarTanVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.cos_zero, Real.sin_zero, sMax]
    norm_num; rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  have hspd1 : maxGroundSpeed 0 (vc 1 0 0) sMax = Real.sqrt 3 := by
    rw [maxGroundSpeed_apply, euclid2_inner_eq, euclid2_inner_eq]
    simp only [vc, polarUnitVec_apply, polarTanVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.cos_zero, Real.sin_zero, sMax]
    norm_num
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hvc_eq : vc = fun i _ _ ↦ vc i 0 0 :=
    funext fun i ↦ funext fun x ↦ funext fun t ↦ hv_const i x t
  have hv₀_lt : ∀ i : Fin 2, ‖vc i 0 0‖ < sMax := fun i ↦ by
    linarith [hv_norm i, show (1 : ℝ) < sMax by norm_num [sMax]]
  have hv₀_le : ∀ i : Fin 2, ∀ z ∈ Ω, ‖vc i 0 0‖ ≤ 1 := fun i _ _ ↦ (hv_norm i).le
  have hmin_eq : minMeanReachabilityTime Ω p vc sMax xS xE =
      timeDepMeanReachabilityTime p vc sMax γ_star := by
    have h1 := minMeanReachabilityTime_eq_indep (Ω := Ω) (p := p) (vc₀ := fun i _ ↦ vc i 0 0)
      (sMax := sMax) (r := 1) (fun _ ↦ continuousOn_const) (by norm_num [sMax]) hv₀_le xS xE
    have h2 := timeDepMeanReachabilityTime_eq_indepMeanReachabilityTime (p := p)
      (vc₀ := fun i _ ↦ vc i 0 0) (sMax := sMax) (r := 1) γ_star (fun _ ↦ continuousOn_const)
      (by norm_num [sMax]) hv₀_le
    have h3 := minMeanReachabilityTimeIndep_constant_eq_straight (Ω := Ω) (v₀ := fun i ↦ vc i 0 0)
      (sMax := sMax) (xS := xS) (x := xE) hp hv₀_lt (Set.subset_univ _)
    rw [hvc_eq, h1, h2, h3]
  let spd : Fin 2 → ℝ := ![3, Real.sqrt 3]
  have hspd_pos : ∀ i : Fin 2, 0 < spd i := fun i ↦ by
    fin_cases i
    · norm_num [spd]
    · change 0 < Real.sqrt 3; exact hsqrt3_pos
  have hspd_eq : ∀ (i : Fin 2) (z : EuclideanSpace ℝ (Fin 2)) (t : ℝ),
      maxGroundSpeed 0 (vc i z t) sMax = spd i := fun i z t ↦ by
    rw [hv_const i z t]; fin_cases i
    · exact hspd0
    · exact hspd1
  have hvel_eq : ∀ (i : Fin 2) (z : EuclideanSpace ℝ (Fin 2)) (t : ℝ),
      optimalPathVelocity (vc i) sMax θ_star z t = spd i • polarUnitVec 0 := fun i z t ↦ by
    simp only [optimalPathVelocity_apply, θ_star, hspd_eq i z t]
  have hT_eq_div : ∀ i : Fin 2, T_star i = 2 / spd i := fun i ↦ by fin_cases i <;> rfl
  have hy_eq : ∀ (i : Fin 2) (t : ℝ), y i t = (spd i * t) • polarUnitVec 0 := fun i _ ↦ by
    fin_cases i <;> rfl
  refine ⟨hp, hreg, hdistinct, hnz, hmin_eq, fun i ↦ ?_⟩
  have hTi_pos : 0 < T_star i := by rw [hT_eq_div i]; exact div_pos (by norm_num) (hspd_pos i)
  have hTi_travel : T_star i = timeDepTravelTime (vc i) sMax γ_star := by
    have hvc_i : vc i = fun _ _ ↦ vc i 0 0 := funext fun x ↦ funext fun t ↦ hv_const i x t
    have ht_eq := timeDepTravelTime_eq_indepTravelTime (vc₀ := fun _ ↦ vc i 0 0) (sMax := sMax)
      (r := 1) γ_star continuousOn_const (by norm_num [sMax]) (hv₀_le i)
    rw [hvc_i, ht_eq, indepTravelTime_straight_eq, hxE_norm,
      maxGroundSpeed_eq_of_polarUnitVec_eq _ _ hunit_angle, hspd_eq i 0 0, hT_eq_div i]
  have hy_term : y i (T_star i) = xE := by
    rw [hy_eq i (T_star i), hT_eq_div i, mul_div_cancel₀ _ (hspd_pos i).ne', hxE_eq]
  have hy_zero : y i 0 = xS := by rw [hy_eq i 0, mul_zero, zero_smul]
  have hy_cont : ContinuousOn (y i) (Set.Icc 0 (T_star i)) := by
    rw [show y i = fun t ↦ (spd i * t) • polarUnitVec 0 from funext (hy_eq i)]
    exact ((continuous_const.mul continuous_id).smul continuous_const).continuousOn
  have hy_deriv : ∀ t ∈ Set.Ioo 0 (T_star i),
      HasDerivAt (y i) (optimalPathVelocity (vc i) sMax θ_star (y i t) t) t := fun t _ ↦ by
    rw [hvel_eq i (y i t) t, show y i = fun s ↦ (spd i * s) • polarUnitVec 0 from funext (hy_eq i)]
    simpa only [mul_one] using! ((hasDerivAt_id' t).const_mul (spd i)).smul_const (polarUnitVec 0)
  have hbwd : IsBackwardOptimalPathOn (vc i) sMax xE (T_star i) (y i) θ_star :=
    ⟨hTi_pos, hy_term, hy_cont, hy_deriv⟩
  have hvc_le : ∀ t ∈ Set.Icc 0 (T_star i), ‖vc i (y i t) t‖ ≤ sMax := fun t _ ↦
    ((hreg.member i).norm_le (Set.mem_univ _) t).trans hreg.lt.le
  have huuv := (isUUVTransportOn_of_isBackwardOptimalPathOn hbwd hy_zero hvc_le).1
  have hcara := isCaratheodoryLipschitzOn_optimalPathVelocity_of_const_space
    (v := fun _ ↦ spd i • polarUnitVec 0) hTi_pos.le continuousOn_const (hvel_eq i)
  refine ⟨hTi_travel, hbwd, hy_zero, huuv,
    ⟨hcara, eqOn_backwardSol_of_isBackwardOptimalPathOn hbwd hcara⟩, fun N hN ↦ ?_⟩
  refine backwardForwardEulerTraj_const_eq_initial (hvel_eq i) hN ?_
  rw [sub_zero, hxE_eq, hT_eq_div i, smul_smul, div_mul_cancel₀ _ (hspd_pos i).ne']

end Witness

end Papers.arxiv_2607_03407
