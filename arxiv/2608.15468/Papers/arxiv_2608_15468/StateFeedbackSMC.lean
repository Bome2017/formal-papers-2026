module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Santos, Kurios Iuri Pinheiro de
   Melo Queiroz, Samaherni Morais Dias, Tiago Roux Oliveira, "Multi-Observer Output Feedback
   Stabilization of a Class of Uncertain Nonminimum-Phase Systems", arXiv:2608.15468 (v1),
   https://arxiv.org/abs/2608.15468v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.FilippovSignum
public import PaperLib.Analysis.ODE.Observability
public import Papers.arxiv_2608_15468.NormalForm

import PaperLib.Analysis.ODE.HurwitzISS
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# State-Feedback Sliding Mode Control Design and Finite-Time Stabilization

Formalization of Section 3 (`Control Law Design`, equations `(8)`--`(12)`) of:

Roberto Santos, Kurios Iuri Pinheiro de Melo Queiroz, Samaherni Morais Dias, and
Tiago Roux Oliveira, *"Multi-Observer Output Feedback Stabilization of a Class of Uncertain
Nonminimum-Phase Systems"*, `arXiv:2608.15468v1` (2026), under standard Lean axioms.

## Main declarations

* `slidingVar`, `slidingVar_def`, `slidingVar_apply`, `HasDerivAt.slidingVar`,
  `hasDerivAt_slidingVar`: sliding surface `s = y - K η` and its time derivative along normal-form
  trajectories.
* `stateFeedbackControl`, `stateFeedbackControl_def`, `stateFeedbackControl_apply`,
  `stateFeedbackSetValuedControl`, `stateFeedbackSetValuedControl_def`,
  `mem_stateFeedbackSetValuedControl_iff`, `stateFeedbackControl_mem_stateFeedbackSetValuedControl`:
  discontinuous state-feedback sliding-mode control law and its Filippov set-valued regularization.
* `IsStateFeedbackModulation`, `isStateFeedbackModulation_def`, `isStateFeedbackModulation_iff`,
  `canonicalStateFeedbackModulation`, `canonicalStateFeedbackModulation_def`,
  `canonicalStateFeedbackModulation_apply`,
  `isStateFeedbackModulation_canonicalStateFeedbackModulation`: modulation gain inequality and its
  canonical realization.
* `hasDerivAt_half_sq_slidingVar`, `hasDerivAt_half_sq_slidingVar_le`,
  `filippov_sliding_dissipation_le`, `eq_zero_of_isAbsolutelyContinuousOn_mul_ae_deriv_le`:
  classical reaching-phase quadratic Lyapunov derivative bound, Filippov set-valued sliding
  dissipation inequality, and general finite-time reaching criterion for absolutely continuous
  curves.
* `IsStateFeedbackFilippovSol`, `isStateFeedbackFilippovSol_def`, `isStateFeedbackFilippovSol_iff`,
  `IsStateFeedbackFilippovSol.continuousOn`, `IsStateFeedbackFilippovSol.continuousOn_eta`,
  `IsStateFeedbackFilippovSol.continuousOn_y`,
  `IsStateFeedbackFilippovSol.isAbsolutelyContinuousOn`,
  `IsStateFeedbackFilippovSol.isAbsolutelyContinuousOn_eta`,
  `IsStateFeedbackFilippovSol.isAbsolutelyContinuousOn_y`,
  `exists_isStateFeedbackFilippovSol`, `stateFeedback_finite_time_reaching`,
  `stateFeedback_exponential_stabilization`: closed-loop Filippov trajectory predicate, global
  existence via radial cutoff and Grönwall bounds, finite-time sliding-surface reaching, and
  exponential stabilization when `A₀ + B₀ * K` is Hurwitz stable.
* `section5StateFeedbackGain`, `section5StateFeedbackGain_def`, `section5StateFeedbackGain_apply`,
  `section5StateFeedbackGain_isHurwitzStable`, `section5StateFeedback_nonvacuity`: Section 5
  benchmark Hurwitz gain `K = [3]` and joint closed-loop non-vacuity witness.

## Source correspondence

- Source file: `nonMinimum.tex` (`arXiv:2608.15468v1`).
- Section 3:
  - Equation `(8)`: `slidingVar`, `HasDerivAt.slidingVar`.
  - Equation `(9)`: `hasDerivAt_slidingVar`.
  - Equation `(10)`: `stateFeedbackControl`,
    `stateFeedbackSetValuedControl`.
  - Equation `(11)`: `IsStateFeedbackModulation`,
    `canonicalStateFeedbackModulation`, `hasDerivAt_half_sq_slidingVar_le`,
    `filippov_sliding_dissipation_le`, `stateFeedback_finite_time_reaching`.
  - Equation `(12)` and Hurwitz stabilization:
    `stateFeedback_exponential_stabilization`.
- Section 5 (`Simulation Results`): `section5StateFeedbackGain_isHurwitzStable`,
  `section5StateFeedback_nonvacuity`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_15468

open Filter MeasureTheory Set Topology
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace

/-! ### Section 3: Sliding Variable and Time Derivative (Equations (8)--(9)) -/

section SlidingVariable

/-- Sliding variable `s = y - K η` for state-feedback sliding mode control. -/
noncomputable def slidingVar {m : ℕ} (K : Matrix (Fin 1) (Fin m) ℝ)
    (η : EuclideanSpace ℝ (Fin m)) (y : ℝ) : ℝ :=
  y - (matCLM K η) 0

/-- Definitional unfolding of `slidingVar`. -/
theorem slidingVar_def {m : ℕ} (K : Matrix (Fin 1) (Fin m) ℝ)
    (η : EuclideanSpace ℝ (Fin m)) (y : ℝ) :
    slidingVar K η y = y - (matCLM K η) 0 := by unfold slidingVar; rfl

/-- Evaluation of `slidingVar`. -/
@[simp, grind =]
theorem slidingVar_apply {m : ℕ} (K : Matrix (Fin 1) (Fin m) ℝ)
    (η : EuclideanSpace ℝ (Fin m)) (y : ℝ) :
    slidingVar K η y = y - (matCLM K η) 0 := by unfold slidingVar; rfl

/-- Chain rule for `t ↦ slidingVar K (η t) (y t)` along differentiable curves `η` and `y`. -/
theorem HasDerivAt.slidingVar {m : ℕ} (K : Matrix (Fin 1) (Fin m) ℝ)
    {η : ℝ → EuclideanSpace ℝ (Fin m)} {η' : EuclideanSpace ℝ (Fin m)}
    {y : ℝ → ℝ} {y' t : ℝ} (hη : HasDerivAt η η' t) (hy : HasDerivAt y y' t) :
    HasDerivAt (fun τ ↦ Papers.arxiv_2608_15468.slidingVar K (η τ) (y τ))
      (y' - (Papers.arxiv_2608_15468.matCLM K η') 0) t := by
  convert hy.sub (HasDerivAt.euclidScalar (HasDerivAt.matCLM K hη)) using 1
  · ext τ; simp [Papers.arxiv_2608_15468.slidingVar_apply, euclidScalar_def]
  · simp [euclidScalar_def]

/-- Time derivative of `s = y - K η` along a relative-degree-one normal-form trajectory. -/
theorem hasDerivAt_slidingVar {m : ℕ}
    {A₀ : Matrix (Fin m) (Fin m) ℝ} {B₀ : Matrix (Fin m) (Fin 1) ℝ}
    {A₁ : Matrix (Fin 1) (Fin m) ℝ} {B₁ k_p : ℝ}
    (K : Matrix (Fin 1) (Fin m) ℝ)
    {u d : ℝ → ℝ} {t₀ : ℝ} {η : ℝ → EuclideanSpace ℝ (Fin m)} {y : ℝ → ℝ}
    (hnorm : IsNormalFormTrajectory A₀ B₀ A₁ B₁ k_p u d t₀ η y)
    {t : ℝ} (ht : t ≥ t₀) :
    HasDerivAt (fun τ ↦ slidingVar K (η τ) (y τ))
      ((matCLM A₁ (η t)) 0 + B₁ * y t + k_p * (u t + d t) -
        (matCLM (K * A₀) (η t)) 0 - (matCLM (K * B₀) (scalarToEuclid (y t))) 0) t := by
  rw [isNormalFormTrajectory_iff] at hnorm
  obtain ⟨hη, hy⟩ := hnorm t ht
  refine (HasDerivAt.slidingVar K hη hy).congr_deriv ?_
  rw [map_add, PiLp.add_apply, ← matCLM_mul_apply, ← matCLM_mul_apply]
  ring

end SlidingVariable

/-! ### Section 3: State-Feedback Control Law and Modulation Function (Equations (10)--(11)) -/

section ControlAndModulation

/-- Discontinuous state-feedback sliding mode control law `u = -sgn(k_p) ρ sgn(s)`. -/
noncomputable def stateFeedbackControl (k_p ρ s : ℝ) : ℝ :=
  -ODE.scalarSgn k_p * ρ * ODE.scalarSgn s

/-- Definitional unfolding of `stateFeedbackControl`. -/
theorem stateFeedbackControl_def (k_p ρ s : ℝ) :
    stateFeedbackControl k_p ρ s = -ODE.scalarSgn k_p * ρ * ODE.scalarSgn s := by
  unfold stateFeedbackControl; rfl

/-- Evaluation of `stateFeedbackControl`. -/
@[simp, grind =]
theorem stateFeedbackControl_apply (k_p ρ s : ℝ) :
    stateFeedbackControl k_p ρ s = -ODE.scalarSgn k_p * ρ * ODE.scalarSgn s := by
  unfold stateFeedbackControl; rfl

/-- Filippov set-valued regularization of `stateFeedbackControl`. -/
noncomputable def stateFeedbackSetValuedControl (k_p ρ s : ℝ) : Set ℝ :=
  {u | ∃ w ∈ ODE.setValuedSgn s, u = -ODE.scalarSgn k_p * ρ * w}

/-- Definitional unfolding of `stateFeedbackSetValuedControl`. -/
theorem stateFeedbackSetValuedControl_def (k_p ρ s : ℝ) :
    stateFeedbackSetValuedControl k_p ρ s =
      {u | ∃ w ∈ ODE.setValuedSgn s, u = -ODE.scalarSgn k_p * ρ * w} := by
  unfold stateFeedbackSetValuedControl; rfl

/-- Membership characterization for `stateFeedbackSetValuedControl`. -/
@[simp, grind =]
theorem mem_stateFeedbackSetValuedControl_iff {k_p ρ s u : ℝ} :
    u ∈ stateFeedbackSetValuedControl k_p ρ s ↔
      ∃ w ∈ ODE.setValuedSgn s, u = -ODE.scalarSgn k_p * ρ * w := by
  unfold stateFeedbackSetValuedControl; exact Iff.rfl

/-- The single-valued control `stateFeedbackControl k_p ρ s` is a canonical selection of
`stateFeedbackSetValuedControl k_p ρ s`. -/
theorem stateFeedbackControl_mem_stateFeedbackSetValuedControl (k_p ρ s : ℝ) :
    stateFeedbackControl k_p ρ s ∈ stateFeedbackSetValuedControl k_p ρ s :=
  ⟨ODE.scalarSgn s, ODE.scalarSgn_mem_setValuedSgn s, by simp⟩

/-- Modulation-function lower bound `IsStateFeedbackModulation` with gain lower bound `k_min`
and reaching margin `c`. -/
def IsStateFeedbackModulation {m : ℕ} (A₀ : Matrix (Fin m) (Fin m) ℝ)
    (B₀ : Matrix (Fin m) (Fin 1) ℝ) (A₁ : Matrix (Fin 1) (Fin m) ℝ)
    (K : Matrix (Fin 1) (Fin m) ℝ) (B₁ k_min c : ℝ) (d : ℝ → ℝ)
    (ρ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ → ℝ) : Prop :=
  ∀ t η y,
    ρ t η y ≥
      (‖A₁‖ * ‖η‖ + |B₁| * |y| + ‖K * A₀‖ * ‖η‖ + ‖K * B₀‖ * |y|) / k_min + |d t| + c

/-- Definitional unfolding of `IsStateFeedbackModulation`. -/
theorem isStateFeedbackModulation_def {m : ℕ} (A₀ : Matrix (Fin m) (Fin m) ℝ)
    (B₀ : Matrix (Fin m) (Fin 1) ℝ) (A₁ : Matrix (Fin 1) (Fin m) ℝ)
    (K : Matrix (Fin 1) (Fin m) ℝ) (B₁ k_min c : ℝ) (d : ℝ → ℝ)
    (ρ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ → ℝ) :
    IsStateFeedbackModulation A₀ B₀ A₁ K B₁ k_min c d ρ =
      (∀ t η y,
        ρ t η y ≥
          (‖A₁‖ * ‖η‖ + |B₁| * |y| + ‖K * A₀‖ * ‖η‖ + ‖K * B₀‖ * |y|) / k_min + |d t| + c) := by
  unfold IsStateFeedbackModulation; rfl

/-- Characterization of `IsStateFeedbackModulation`. -/
@[simp, grind =]
theorem isStateFeedbackModulation_iff {m : ℕ} {A₀ : Matrix (Fin m) (Fin m) ℝ}
    {B₀ : Matrix (Fin m) (Fin 1) ℝ} {A₁ : Matrix (Fin 1) (Fin m) ℝ}
    {K : Matrix (Fin 1) (Fin m) ℝ} {B₁ k_min c : ℝ} {d : ℝ → ℝ}
    {ρ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ → ℝ} :
    IsStateFeedbackModulation A₀ B₀ A₁ K B₁ k_min c d ρ ↔
      ∀ t η y,
        ρ t η y ≥
          (‖A₁‖ * ‖η‖ + |B₁| * |y| + ‖K * A₀‖ * ‖η‖ + ‖K * B₀‖ * |y|) / k_min + |d t| + c := by
  unfold IsStateFeedbackModulation; exact Iff.rfl

/-- Canonical state-feedback modulation function achieving equality in the lower bound. -/
noncomputable def canonicalStateFeedbackModulation {m : ℕ} (A₀ : Matrix (Fin m) (Fin m) ℝ)
    (B₀ : Matrix (Fin m) (Fin 1) ℝ) (A₁ : Matrix (Fin 1) (Fin m) ℝ)
    (K : Matrix (Fin 1) (Fin m) ℝ) (B₁ k_min c : ℝ) (d : ℝ → ℝ)
    (t : ℝ) (η : EuclideanSpace ℝ (Fin m)) (y : ℝ) : ℝ :=
  (‖A₁‖ * ‖η‖ + |B₁| * |y| + ‖K * A₀‖ * ‖η‖ + ‖K * B₀‖ * |y|) / k_min + |d t| + c

/-- Definitional unfolding of `canonicalStateFeedbackModulation`. -/
theorem canonicalStateFeedbackModulation_def {m : ℕ} (A₀ : Matrix (Fin m) (Fin m) ℝ)
    (B₀ : Matrix (Fin m) (Fin 1) ℝ) (A₁ : Matrix (Fin 1) (Fin m) ℝ)
    (K : Matrix (Fin 1) (Fin m) ℝ) (B₁ k_min c : ℝ) (d : ℝ → ℝ)
    (t : ℝ) (η : EuclideanSpace ℝ (Fin m)) (y : ℝ) :
    canonicalStateFeedbackModulation A₀ B₀ A₁ K B₁ k_min c d t η y =
      (‖A₁‖ * ‖η‖ + |B₁| * |y| + ‖K * A₀‖ * ‖η‖ + ‖K * B₀‖ * |y|) / k_min + |d t| + c := by
  unfold canonicalStateFeedbackModulation; rfl

/-- Evaluation of `canonicalStateFeedbackModulation`. -/
@[simp, grind =]
theorem canonicalStateFeedbackModulation_apply {m : ℕ} (A₀ : Matrix (Fin m) (Fin m) ℝ)
    (B₀ : Matrix (Fin m) (Fin 1) ℝ) (A₁ : Matrix (Fin 1) (Fin m) ℝ)
    (K : Matrix (Fin 1) (Fin m) ℝ) (B₁ k_min c : ℝ) (d : ℝ → ℝ)
    (t : ℝ) (η : EuclideanSpace ℝ (Fin m)) (y : ℝ) :
    canonicalStateFeedbackModulation A₀ B₀ A₁ K B₁ k_min c d t η y =
      (‖A₁‖ * ‖η‖ + |B₁| * |y| + ‖K * A₀‖ * ‖η‖ + ‖K * B₀‖ * |y|) / k_min + |d t| + c := by
  unfold canonicalStateFeedbackModulation; rfl

/-- `canonicalStateFeedbackModulation` satisfies `IsStateFeedbackModulation` whenever
`0 < k_min`. -/
theorem isStateFeedbackModulation_canonicalStateFeedbackModulation {m : ℕ}
    (A₀ : Matrix (Fin m) (Fin m) ℝ) (B₀ : Matrix (Fin m) (Fin 1) ℝ)
    (A₁ : Matrix (Fin 1) (Fin m) ℝ) (K : Matrix (Fin 1) (Fin m) ℝ)
    (B₁ k_min c : ℝ) (d : ℝ → ℝ) (_hk_min : 0 < k_min) :
    IsStateFeedbackModulation A₀ B₀ A₁ K B₁ k_min c d
      (canonicalStateFeedbackModulation A₀ B₀ A₁ K B₁ k_min c d) :=
  fun _ _ _ ↦ le_rfl

end ControlAndModulation

/-! ### Section 3: Lyapunov Reaching-Phase Inequalities and Finite-Time Reaching -/

section LyapunovReaching

/-- Filippov sliding-surface dissipation inequality valid for all states `(η, y)` (including
`slidingVar K η y = 0`) and all set-valued selections `w ∈ ODE.setValuedSgn (slidingVar K η y)`. -/
theorem filippov_sliding_dissipation_le {m : ℕ}
    {A₀ : Matrix (Fin m) (Fin m) ℝ} {B₀ : Matrix (Fin m) (Fin 1) ℝ}
    {A₁ : Matrix (Fin 1) (Fin m) ℝ} (K : Matrix (Fin 1) (Fin m) ℝ)
    {B₁ k_p k_min c : ℝ} {d : ℝ → ℝ} {ρ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ → ℝ}
    (hk_min : 0 < k_min) (hk_le : k_min ≤ |k_p|)
    (hρ : IsStateFeedbackModulation A₀ B₀ A₁ K B₁ k_min c d ρ)
    (t : ℝ) (η : EuclideanSpace ℝ (Fin m)) (y : ℝ)
    {w : ℝ} (hw : w ∈ ODE.setValuedSgn (slidingVar K η y)) :
    let u := -ODE.scalarSgn k_p * ρ t η y * w
    slidingVar K η y *
      ((matCLM A₁ η) 0 + B₁ * y + k_p * (u + d t) -
        (matCLM (K * A₀) η) 0 - (matCLM (K * B₀) (scalarToEuclid y)) 0) ≤
      -|k_p| * c * |slidingVar K η y| := by
  intro u
  set s : ℝ := slidingVar K η y
  obtain ⟨_, hsw⟩ := ODE.mem_setValuedSgn_iff.mp hw
  have hk_pos : 0 < |k_p| := hk_min.trans_le hk_le
  set N : ℝ := ‖A₁‖ * ‖η‖ + |B₁| * |y| + ‖K * A₀‖ * ‖η‖ + ‖K * B₀‖ * |y|
  set R : ℝ := (matCLM A₁ η) 0 + B₁ * y -
    (matCLM (K * A₀) η) 0 - (matCLM (K * B₀) (scalarToEuclid y)) 0
  have hR_le : |R| ≤ N := by
    have h1 := abs_rowMul_le A₁ η
    have h2 : |B₁ * y| = |B₁| * |y| := abs_mul B₁ y
    have h3 := abs_rowMul_le (K * A₀) η
    have h4 := abs_scalarMatMul_le (K * B₀) y
    calc |R|
        ≤ |(matCLM A₁ η) 0 + B₁ * y - (matCLM (K * A₀) η) 0| +
            |(matCLM (K * B₀) (scalarToEuclid y)) 0| := abs_sub _ _
      _ ≤ (|(matCLM A₁ η) 0 + B₁ * y| + |(matCLM (K * A₀) η) 0|) +
            |(matCLM (K * B₀) (scalarToEuclid y)) 0| := add_le_add (abs_sub _ _) le_rfl
      _ ≤ ((|(matCLM A₁ η) 0| + |B₁ * y|) + |(matCLM (K * A₀) η) 0|) +
            |(matCLM (K * B₀) (scalarToEuclid y)) 0| :=
          add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
      _ ≤ N := by dsimp only [N]; linarith
  have hdiv_le : N / |k_p| ≤ N / k_min := div_le_div_of_nonneg_left (by positivity) hk_min hk_le
  have hρ_kp : N / |k_p| + |d t| + c ≤ ρ t η y := by
    linarith [isStateFeedbackModulation_iff.1 hρ t η y]
  have hmul_kp : N + |k_p| * |d t| + |k_p| * c ≤ |k_p| * ρ t η y := by
    have h := mul_le_mul_of_nonneg_left hρ_kp hk_pos.le
    rwa [mul_add, mul_add, mul_div_cancel₀ _ hk_pos.ne'] at h
  have hctrl : s * (k_p * u) = -(|k_p| * ρ t η y) * |s| := by
    calc s * (k_p * (-ODE.scalarSgn k_p * ρ t η y * w))
        = -(k_p * ODE.scalarSgn k_p) * ρ t η y * (s * w) := by ring
      _ = -(|k_p| * ρ t η y) * |s| := by rw [ODE.mul_scalarSgn_eq_abs k_p, hsw]; ring
  have hsR : s * (R + k_p * d t) ≤ |s| * (N + |k_p| * |d t|) := by
    calc s * (R + k_p * d t)
        ≤ |s * (R + k_p * d t)| := le_abs_self _
      _ = |s| * |R + k_p * d t| := abs_mul _ _
      _ ≤ |s| * (|R| + |k_p * d t|) :=
          mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg s)
      _ = |s| * (|R| + |k_p| * |d t|) := by rw [abs_mul]
      _ ≤ |s| * (N + |k_p| * |d t|) :=
          mul_le_mul_of_nonneg_left (add_le_add hR_le le_rfl) (abs_nonneg s)
  have hsplit :
      s * ((matCLM A₁ η) 0 + B₁ * y + k_p * (u + d t) -
        (matCLM (K * A₀) η) 0 - (matCLM (K * B₀) (scalarToEuclid y)) 0) =
      s * (R + k_p * d t) + s * (k_p * u) := by
    dsimp only [R]; ring
  rw [hsplit, hctrl]
  have hmain : |s| * (N + |k_p| * |d t|) - (|k_p| * ρ t η y) * |s| ≤ -|k_p| * c * |s| := by
    have hdiff : N + |k_p| * |d t| - |k_p| * ρ t η y ≤ -|k_p| * c := by linarith
    nlinarith [abs_nonneg s]
  linarith

/-- Quadratic Lyapunov derivative along a normal-form trajectory. -/
theorem hasDerivAt_half_sq_slidingVar {m : ℕ}
    {A₀ : Matrix (Fin m) (Fin m) ℝ} {B₀ : Matrix (Fin m) (Fin 1) ℝ}
    {A₁ : Matrix (Fin 1) (Fin m) ℝ} (K : Matrix (Fin 1) (Fin m) ℝ)
    {B₁ k_p : ℝ} {u d : ℝ → ℝ} {t₀ : ℝ}
    {η : ℝ → EuclideanSpace ℝ (Fin m)} {y : ℝ → ℝ}
    (hnorm : IsNormalFormTrajectory A₀ B₀ A₁ B₁ k_p u d t₀ η y)
    {t : ℝ} (ht : t ≥ t₀) :
    HasDerivAt (fun τ ↦ slidingVar K (η τ) (y τ) ^ 2 / 2)
      (slidingVar K (η t) (y t) *
        ((matCLM A₁ (η t)) 0 + B₁ * y t + k_p * (u t + d t) -
          (matCLM (K * A₀) (η t)) 0 - (matCLM (K * B₀) (scalarToEuclid (y t))) 0)) t := by
  refine ((hasDerivAt_slidingVar K hnorm ht).pow 2).div_const 2 |>.congr_deriv ?_
  simp only [Nat.add_one_sub_one, pow_one]
  ring

/-- Classical reaching-phase Lyapunov derivative inequality `V'(t) ≤ -|k_p| c |s(t)|` for
`V(τ) = s(τ)^2 / 2` whenever `s(t) ≠ 0`. -/
theorem hasDerivAt_half_sq_slidingVar_le {m : ℕ}
    {A₀ : Matrix (Fin m) (Fin m) ℝ} {B₀ : Matrix (Fin m) (Fin 1) ℝ}
    {A₁ : Matrix (Fin 1) (Fin m) ℝ} (K : Matrix (Fin 1) (Fin m) ℝ)
    {B₁ k_p k_min c : ℝ} {u d : ℝ → ℝ} {t₀ : ℝ}
    {η : ℝ → EuclideanSpace ℝ (Fin m)} {y : ℝ → ℝ}
    {ρ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ → ℝ}
    (hk_min : 0 < k_min) (hk_le : k_min ≤ |k_p|) (hc : 0 < c)
    (hρ : IsStateFeedbackModulation A₀ B₀ A₁ K B₁ k_min c d ρ)
    (hnorm : IsNormalFormTrajectory A₀ B₀ A₁ B₁ k_p u d t₀ η y)
    {t : ℝ} (ht : t ≥ t₀)
    (hu : u t = stateFeedbackControl k_p (ρ t (η t) (y t)) (slidingVar K (η t) (y t)))
    (hs_ne : slidingVar K (η t) (y t) ≠ 0) :
    ∃ V' : ℝ,
      HasDerivAt (fun τ ↦ slidingVar K (η τ) (y τ) ^ 2 / 2) V' t ∧
      V' ≤ -|k_p| * c * |slidingVar K (η t) (y t)| := by
  refine ⟨_, hasDerivAt_half_sq_slidingVar K hnorm ht, ?_⟩
  have hk_pos : 0 < |k_p| := hk_min.trans_le hk_le
  have hkp_c : 0 < |k_p| * c := mul_pos hk_pos hc
  have hdiss := filippov_sliding_dissipation_le K hk_min hk_le hρ t (η t) (y t)
    (ODE.scalarSgn_mem_setValuedSgn (slidingVar K (η t) (y t)))
  rw [← stateFeedbackControl_apply, ← hu] at hdiss
  rw [show -|k_p| * c * |slidingVar K (η t) (y t)| =
      -|slidingVar K (η t) (y t)| * (|k_p| * c) by ring,
    ← div_le_iff₀ hkp_c]
  rcases lt_trichotomy (slidingVar K (η t) (y t)) 0 with _ | hzero | _
  · exact (div_le_iff₀ hkp_c).mpr (by linarith)
  · exact absurd hzero hs_ne
  · exact (div_le_iff₀ hkp_c).mpr (by linarith)

private lemma abs_antitoneOn_of_ac_mul_ae_deriv_le {s : ℝ → ℝ} {t₁ μ : ℝ}
    (hμ : 0 < μ)
    (hs_ac : ∀ T > t₁, ODE.IsAbsolutelyContinuousOn s t₁ T)
    (hderiv : ∀ T > t₁,
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc t₁ T)), s t * deriv s t ≤ -μ * |s t|) :
    AntitoneOn (fun t ↦ |s t|) (Set.Ici t₁) := by
  intro a ha b hb hab
  rcases hab.eq_or_lt with rfl | hab_lt
  · exact le_rfl
  set T : ℝ := b + 1
  have hT : t₁ < T := by linarith [mem_Ici.mp ha]
  obtain ⟨v, hv_int, hrep⟩ := hs_ac T hT
  have hae := ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hT.le hv_int hrep
  have hab_sub : Set.uIcc a b ⊆ Set.uIcc t₁ T := by
    rw [uIcc_of_le hab_lt.le, uIcc_of_le hT.le]
    exact Set.Icc_subset_Icc (mem_Ici.mp ha) (by linarith)
  have hsub_at₁ : Set.uIcc t₁ a ⊆ Set.uIcc t₁ T := by
    rw [uIcc_of_le (mem_Ici.mp ha), uIcc_of_le hT.le]
    exact Set.Icc_subset_Icc_right (by linarith)
  have hrep_ab : ∀ t ∈ Set.Icc a b, s t = s a + ∫ u in a..t, v u := fun t ht ↦ by
    have hsub_at : Set.uIcc a t ⊆ Set.uIcc t₁ T := by
      rw [uIcc_of_le ht.1, uIcc_of_le hT.le]
      exact Set.Icc_subset_Icc (mem_Ici.mp ha) (by linarith [ht.2])
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hv_int.mono_set hsub_at₁) (hv_int.mono_set hsub_at)
    rw [hrep t ⟨(mem_Ici.mp ha).trans ht.1, by linarith [ht.2]⟩,
      hrep a ⟨mem_Ici.mp ha, by linarith⟩, ← hadj, add_assoc]
  have hsq := (ODE.norm_sq_sub_eq_intervalIntegral hab_lt.le (hv_int.mono_set hab_sub) hrep_ab).2
  have hae_nonpos : ∀ᵐ u ∂(volume.restrict (Set.Icc a b)), inner ℝ (s u) (v u) ≤ 0 := by
    have hsub_icc : Set.Icc a b ⊆ Set.Icc t₁ T :=
      Set.Icc_subset_Icc (mem_Ici.mp ha) (by linarith)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_icc hae,
      ae_restrict_of_ae_restrict_of_subset hsub_icc (hderiv T hT)] with u hdu hineq
    rw [real_inner_eq_re_inner, RCLike.re_to_real, RCLike.inner_apply, conj_trivial, mul_comm,
      ← hdu.deriv]
    exact hineq.trans (by linarith [mul_nonneg hμ.le (abs_nonneg (s u))])
  have hint_nonpos : ∫ u in a..b, inner ℝ (s u) (v u) ≤ 0 := by
    have hint_ab : IntervalIntegrable (fun u ↦ inner ℝ (s u) (v u)) volume a b := by
      obtain ⟨w, hw, hrw⟩ :=
        (ODE.norm_sq_sub_eq_intervalIntegral hab_lt.le (hv_int.mono_set hab_sub) hrep_ab).1
      have hae_w : ∀ᵐ u ∂(volume.restrict (Set.Icc a b)), w u = inner ℝ (s u) (v u) := by
        have hsub_icc : Set.Icc a b ⊆ Set.Icc t₁ T :=
          Set.Icc_subset_Icc (mem_Ici.mp ha) (by linarith)
        filter_upwards [ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hab_lt.le hw hrw,
          ae_restrict_of_ae_restrict_of_subset hsub_icc hae] with u hdw hdu
        have hsq_d : HasDerivAt (fun r ↦ (1 / 2 : ℝ) * ‖s r‖ ^ 2) (inner ℝ (s u) (v u)) u := by
          convert ((hdu.pow 2).const_mul (1 / 2 : ℝ)).congr_deriv ?_ using 1
          · ext r; simp [Real.norm_eq_abs, sq_abs]
          · simp [mul_comm]; ring
        exact hdw.unique hsq_d
      exact hw.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr <| by
        filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hae_w] with u hu humem
        exact hu (Ioc_subset_Icc_self (uIoc_of_le hab_lt.le ▸ humem)))
    rw [← intervalIntegral.integral_zero (a := a) (b := b)]
    exact intervalIntegral.integral_mono_ae_restrict hab_lt.le hint_ab intervalIntegrable_const
      hae_nonpos
  simp only [Real.norm_eq_abs, sq_abs] at hsq
  have hsq_le : |s b| ^ 2 ≤ |s a| ^ 2 := by rw [sq_abs, sq_abs]; linarith
  exact (abs_le_of_sq_le_sq' hsq_le (abs_nonneg (s a))).2

/-- **General finite-time reaching lemma for absolutely continuous curves.**
If `s : ℝ → ℝ` is continuous on `[t₁, ∞)`, absolutely continuous on `[t₁, T]` for all `T > t₁`,
and obeys `s(t) * s'(t) ≤ -μ * |s(t)|` a.e. on `[t₁, T]` with `μ > 0`, then `s(t) = 0` for all
`t ≥ t₁ + |s(t₁)| / μ`. -/
theorem eq_zero_of_isAbsolutelyContinuousOn_mul_ae_deriv_le {s : ℝ → ℝ} {t₁ μ : ℝ}
    (hμ : 0 < μ) (hs_cont : ContinuousOn s (Set.Ici t₁))
    (hs_ac : ∀ T > t₁, ODE.IsAbsolutelyContinuousOn s t₁ T)
    (hderiv : ∀ T > t₁,
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc t₁ T)), s t * deriv s t ≤ -μ * |s t|) :
    ∀ t ≥ t₁ + |s t₁| / μ, s t = 0 := by
  have hant : AntitoneOn (fun t ↦ |s t|) (Set.Ici t₁) :=
    abs_antitoneOn_of_ac_mul_ae_deriv_le hμ hs_ac hderiv
  intro t ht
  have ht₁_le : t₁ ≤ t := by linarith [div_nonneg (abs_nonneg (s t₁)) hμ.le]
  by_contra hne
  have hst_pos : 0 < |s t| := abs_pos.mpr hne
  have ht₁_lt : t₁ < t := by
    refine lt_of_le_of_ne ht₁_le fun hEq ↦ ?_
    subst hEq
    have h0 : |s t₁| / μ ≤ 0 := by linarith
    have h1 : |s t₁| ≤ 0 := (div_nonpos_iff.mp h0).resolve_left
      (fun h ↦ hμ.not_ge h.2) |>.1
    linarith
  have hnonzero : ∀ u ∈ Set.Icc t₁ t, s u ≠ 0 := fun u hu hzero ↦ by
    have hle := hant hu.1 (mem_Ici.mpr ht₁_le) hu.2
    dsimp only at hle
    rw [hzero, abs_zero] at hle
    linarith
  obtain ⟨v, hv_int, hrep⟩ := hs_ac t ht₁_lt
  have hae_d := ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt ht₁_lt.le hv_int hrep
  have hsub_eq : s t - s t₁ = ∫ u in t₁..t, v u := by
    linarith [hrep t (right_mem_Icc.mpr ht₁_lt.le)]
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have hall_neg : ∀ u ∈ Set.Icc t₁ t, s u < 0 := fun u hu ↦ by
      by_contra hge
      push Not at hge
      have hpos_u : 0 < s u := lt_of_le_of_ne hge (hnonzero u hu).symm
      obtain ⟨c, hc, hsc⟩ := intermediate_value_Icc' hu.2
        (hs_cont.mono fun _ hx ↦ hu.1.trans hx.1) ⟨hneg.le, hpos_u.le⟩
      exact hnonzero c ⟨hu.1.trans hc.1, hc.2⟩ hsc
    have hae_ge : ∀ᵐ u ∂(volume.restrict (Set.Icc t₁ t)), μ ≤ v u := by
      filter_upwards [hae_d, hderiv t ht₁_lt, ae_restrict_mem measurableSet_Icc] with
        u hdu hineq humem
      have hsu : s u < 0 := hall_neg u humem
      rw [hdu.deriv, abs_of_neg hsu] at hineq
      nlinarith
    have hint_ge : μ * (t - t₁) ≤ ∫ u in t₁..t, v u := by
      have hconst : ∫ _u in t₁..t, μ = μ * (t - t₁) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      rw [← hconst]
      exact intervalIntegral.integral_mono_ae_restrict ht₁_lt.le intervalIntegrable_const
        hv_int hae_ge
    have hst₁_neg : s t₁ < 0 := hall_neg t₁ (left_mem_Icc.mpr ht₁_lt.le)
    rw [abs_of_neg hst₁_neg] at ht
    have hmul : -s t₁ ≤ μ * (t - t₁) := by
      have hdiv : -s t₁ / μ ≤ t - t₁ := by linarith
      exact (div_le_iff₀' hμ).mp hdiv
    linarith
  · have hall_pos : ∀ u ∈ Set.Icc t₁ t, 0 < s u := fun u hu ↦ by
      by_contra hle
      push Not at hle
      have hneg_u : s u < 0 := lt_of_le_of_ne hle (hnonzero u hu)
      obtain ⟨c, hc, hsc⟩ := intermediate_value_Icc hu.2
        (hs_cont.mono fun _ hx ↦ hu.1.trans hx.1) ⟨hneg_u.le, hpos.le⟩
      exact hnonzero c ⟨hu.1.trans hc.1, hc.2⟩ hsc
    have hae_le : ∀ᵐ u ∂(volume.restrict (Set.Icc t₁ t)), v u ≤ -μ := by
      filter_upwards [hae_d, hderiv t ht₁_lt, ae_restrict_mem measurableSet_Icc] with
        u hdu hineq humem
      have hsu : 0 < s u := hall_pos u humem
      rw [hdu.deriv, abs_of_pos hsu] at hineq
      nlinarith
    have hint_le : ∫ u in t₁..t, v u ≤ -μ * (t - t₁) := by
      have hconst : ∫ _u in t₁..t, -μ = -μ * (t - t₁) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      rw [← hconst]
      exact intervalIntegral.integral_mono_ae_restrict ht₁_lt.le hv_int
        intervalIntegrable_const hae_le
    have hst₁_pos : 0 < s t₁ := hall_pos t₁ (left_mem_Icc.mpr ht₁_lt.le)
    rw [abs_of_pos hst₁_pos] at ht
    have hmul : s t₁ ≤ μ * (t - t₁) := by
      have hdiv : s t₁ / μ ≤ t - t₁ := by linarith
      exact (div_le_iff₀' hμ).mp hdiv
    linarith

end LyapunovReaching

/-! ### Section 3: Closed-Loop Filippov Solutions, Reaching, and Exponential Stabilization -/

section ClosedLoopFilippov

/-- Closed-loop Filippov trajectory predicate on `[t₀, ∞)` for the normal-form plant under
set-valued state-feedback sliding mode control `stateFeedbackSetValuedControl`. -/
def IsStateFeedbackFilippovSol {m : ℕ} (A₀ : Matrix (Fin m) (Fin m) ℝ)
    (B₀ : Matrix (Fin m) (Fin 1) ℝ) (A₁ : Matrix (Fin 1) (Fin m) ℝ)
    (K : Matrix (Fin 1) (Fin m) ℝ) (B₁ k_p : ℝ)
    (ρ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ → ℝ) (d : ℝ → ℝ) (t₀ : ℝ)
    (η : ℝ → EuclideanSpace ℝ (Fin m)) (y : ℝ → ℝ) : Prop :=
  ODE.IsNonautDiffInclusionSolFrom
    (fun t (p : EuclideanSpace ℝ (Fin m) × ℝ) ↦
      {v | ∃ u ∈ stateFeedbackSetValuedControl k_p (ρ t p.1 p.2) (slidingVar K p.1 p.2),
        v = (matCLM A₀ p.1 + matCLM B₀ (scalarToEuclid p.2),
          (matCLM A₁ p.1) 0 + B₁ * p.2 + k_p * (u + d t))})
    t₀ (fun t ↦ (η t, y t))

/-- Definitional unfolding of `IsStateFeedbackFilippovSol`. -/
theorem isStateFeedbackFilippovSol_def {m : ℕ} (A₀ : Matrix (Fin m) (Fin m) ℝ)
    (B₀ : Matrix (Fin m) (Fin 1) ℝ) (A₁ : Matrix (Fin 1) (Fin m) ℝ)
    (K : Matrix (Fin 1) (Fin m) ℝ) (B₁ k_p : ℝ)
    (ρ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ → ℝ) (d : ℝ → ℝ) (t₀ : ℝ)
    (η : ℝ → EuclideanSpace ℝ (Fin m)) (y : ℝ → ℝ) :
    IsStateFeedbackFilippovSol A₀ B₀ A₁ K B₁ k_p ρ d t₀ η y =
      ODE.IsNonautDiffInclusionSolFrom
        (fun t (p : EuclideanSpace ℝ (Fin m) × ℝ) ↦
          {v | ∃ u ∈ stateFeedbackSetValuedControl k_p (ρ t p.1 p.2) (slidingVar K p.1 p.2),
            v = (matCLM A₀ p.1 + matCLM B₀ (scalarToEuclid p.2),
              (matCLM A₁ p.1) 0 + B₁ * p.2 + k_p * (u + d t))})
        t₀ (fun t ↦ (η t, y t)) := by
  unfold IsStateFeedbackFilippovSol; rfl

/-- Characterization of `IsStateFeedbackFilippovSol`. -/
@[simp, grind =]
theorem isStateFeedbackFilippovSol_iff {m : ℕ} {A₀ : Matrix (Fin m) (Fin m) ℝ}
    {B₀ : Matrix (Fin m) (Fin 1) ℝ} {A₁ : Matrix (Fin 1) (Fin m) ℝ}
    {K : Matrix (Fin 1) (Fin m) ℝ} {B₁ k_p : ℝ}
    {ρ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ → ℝ} {d : ℝ → ℝ} {t₀ : ℝ}
    {η : ℝ → EuclideanSpace ℝ (Fin m)} {y : ℝ → ℝ} :
    IsStateFeedbackFilippovSol A₀ B₀ A₁ K B₁ k_p ρ d t₀ η y ↔
      ODE.IsNonautDiffInclusionSolFrom
        (fun t (p : EuclideanSpace ℝ (Fin m) × ℝ) ↦
          {v | ∃ u ∈ stateFeedbackSetValuedControl k_p (ρ t p.1 p.2) (slidingVar K p.1 p.2),
            v = (matCLM A₀ p.1 + matCLM B₀ (scalarToEuclid p.2),
              (matCLM A₁ p.1) 0 + B₁ * p.2 + k_p * (u + d t))})
        t₀ (fun t ↦ (η t, y t)) := by
  unfold IsStateFeedbackFilippovSol; exact Iff.rfl

section FilippovAccessors

variable {m : ℕ} {A₀ : Matrix (Fin m) (Fin m) ℝ} {B₀ : Matrix (Fin m) (Fin 1) ℝ}
  {A₁ : Matrix (Fin 1) (Fin m) ℝ} {K : Matrix (Fin 1) (Fin m) ℝ} {B₁ k_p : ℝ}
  {ρ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ → ℝ} {d : ℝ → ℝ} {t₀ : ℝ}
  {η : ℝ → EuclideanSpace ℝ (Fin m)} {y : ℝ → ℝ}

/-- Joint continuity on `[t₀, ∞)` of a closed-loop Filippov trajectory. -/
theorem IsStateFeedbackFilippovSol.continuousOn
    (hsol : IsStateFeedbackFilippovSol A₀ B₀ A₁ K B₁ k_p ρ d t₀ η y) :
    ContinuousOn (fun t ↦ (η t, y t)) (Set.Ici t₀) :=
  hsol.1

/-- Continuity of the internal state `η` on `[t₀, ∞)` along a closed-loop Filippov trajectory. -/
theorem IsStateFeedbackFilippovSol.continuousOn_eta
    (hsol : IsStateFeedbackFilippovSol A₀ B₀ A₁ K B₁ k_p ρ d t₀ η y) :
    ContinuousOn η (Set.Ici t₀) :=
  continuous_fst.comp_continuousOn hsol.continuousOn

/-- Continuity of the output `y` on `[t₀, ∞)` along a closed-loop Filippov trajectory. -/
theorem IsStateFeedbackFilippovSol.continuousOn_y
    (hsol : IsStateFeedbackFilippovSol A₀ B₀ A₁ K B₁ k_p ρ d t₀ η y) :
    ContinuousOn y (Set.Ici t₀) :=
  continuous_snd.comp_continuousOn hsol.continuousOn

/-- Joint absolute continuity on `[t₀, T]` (`t₀ ≤ T`) of a closed-loop Filippov trajectory. -/
theorem IsStateFeedbackFilippovSol.isAbsolutelyContinuousOn
    (hsol : IsStateFeedbackFilippovSol A₀ B₀ A₁ K B₁ k_p ρ d t₀ η y)
    {T : ℝ} (hT : t₀ ≤ T) :
    ODE.IsAbsolutelyContinuousOn (fun t ↦ (η t, y t)) t₀ T := by
  rw [isStateFeedbackFilippovSol_iff] at hsol
  exact hsol.isAbsolutelyContinuousOn hT

private lemma intervalIntegrable_clm_comp {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {v : ℝ → E} {a b : ℝ} (hv : IntervalIntegrable v volume a b) :
    IntervalIntegrable (fun s ↦ L (v s)) volume a b :=
  ⟨L.integrable_comp hv.1, L.integrable_comp hv.2⟩

private lemma isAbsolutelyContinuousOn_clm_comp {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (L : E →L[ℝ] F) {γ : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hγ : ODE.IsAbsolutelyContinuousOn γ a b) :
    ODE.IsAbsolutelyContinuousOn (fun t ↦ L (γ t)) a b := by
  obtain ⟨v, hv, hrep⟩ := hγ
  refine ⟨fun s ↦ L (v s), intervalIntegrable_clm_comp L hv, fun t ht ↦ ?_⟩
  have hsub : Set.uIcc a t ⊆ Set.uIcc a b := by
    rw [uIcc_of_le ht.1, uIcc_of_le hab]
    exact Set.Icc_subset_Icc_right ht.2
  dsimp only
  rw [L.intervalIntegral_comp_comm (hv.mono_set hsub), ← map_add, hrep t ht]

private lemma isAbsolutelyContinuousOn_mono_sub {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {γ : ℝ → E} {a b c d : ℝ}
    (hγ : ODE.IsAbsolutelyContinuousOn γ a b) (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) :
    ODE.IsAbsolutelyContinuousOn γ c d := by
  obtain ⟨v, hv, hrep⟩ := hγ
  have hab : a ≤ b := hac.trans (hcd.trans hdb)
  have hcd_sub : Set.uIcc c d ⊆ Set.uIcc a b := by
    rw [uIcc_of_le hcd, uIcc_of_le hab]
    exact Set.Icc_subset_Icc hac hdb
  have hac_sub : Set.uIcc a c ⊆ Set.uIcc a b := by
    rw [uIcc_of_le hac, uIcc_of_le hab]
    exact Set.Icc_subset_Icc_right (hcd.trans hdb)
  have hac_int : IntervalIntegrable v volume a c := hv.mono_set hac_sub
  refine ⟨v, hv.mono_set hcd_sub, fun t ht ↦ ?_⟩
  have hct_sub : Set.uIcc c t ⊆ Set.uIcc a b := by
    rw [uIcc_of_le ht.1, uIcc_of_le hab]
    exact Set.Icc_subset_Icc hac (ht.2.trans hdb)
  have hct_int : IntervalIntegrable v volume c t := hv.mono_set hct_sub
  rw [hrep t ⟨hac.trans ht.1, ht.2.trans hdb⟩, hrep c ⟨hac, hcd.trans hdb⟩, add_assoc,
    intervalIntegral.integral_add_adjacent_intervals hac_int hct_int]

/-- Absolute continuity of `η` on `[t₀, T]` (`t₀ ≤ T`) along a closed-loop Filippov trajectory. -/
theorem IsStateFeedbackFilippovSol.isAbsolutelyContinuousOn_eta
    (hsol : IsStateFeedbackFilippovSol A₀ B₀ A₁ K B₁ k_p ρ d t₀ η y)
    {T : ℝ} (hT : t₀ ≤ T) :
    ODE.IsAbsolutelyContinuousOn η t₀ T :=
  isAbsolutelyContinuousOn_clm_comp
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin m)) ℝ) hT
    (hsol.isAbsolutelyContinuousOn hT)

/-- Absolute continuity of `y` on `[t₀, T]` (`t₀ ≤ T`) along a closed-loop Filippov trajectory. -/
theorem IsStateFeedbackFilippovSol.isAbsolutelyContinuousOn_y
    (hsol : IsStateFeedbackFilippovSol A₀ B₀ A₁ K B₁ k_p ρ d t₀ η y)
    {T : ℝ} (hT : t₀ ≤ T) :
    ODE.IsAbsolutelyContinuousOn y t₀ T :=
  isAbsolutelyContinuousOn_clm_comp
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin m)) ℝ) hT
    (hsol.isAbsolutelyContinuousOn hT)

end FilippovAccessors

private noncomputable def scalarToEuclidCLM : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun := scalarToEuclid
  map_add' := scalarToEuclid_add
  map_smul' := scalarToEuclid_smul
  cont := continuous_induced_rng.2 (continuous_pi fun _ ↦ continuous_id)

private noncomputable def euclidScalarCLM : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0

private noncomputable def plantStateCLM {m : ℕ} (A₀ : Matrix (Fin m) (Fin m) ℝ)
    (B₀ : Matrix (Fin m) (Fin 1) ℝ) (A₁ : Matrix (Fin 1) (Fin m) ℝ) (B₁ : ℝ) :
    (EuclideanSpace ℝ (Fin m) × ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin m) × ℝ) :=
  let fstCLM := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin m)) ℝ
  let sndCLM := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin m)) ℝ
  ((matCLM A₀).comp fstCLM + (matCLM B₀).comp (scalarToEuclidCLM.comp sndCLM)).prod
    (euclidScalarCLM.comp ((matCLM A₁).comp fstCLM) + sndCLM.smulRight B₁)

@[simp]
private lemma plantStateCLM_apply {m : ℕ} (A₀ : Matrix (Fin m) (Fin m) ℝ)
    (B₀ : Matrix (Fin m) (Fin 1) ℝ) (A₁ : Matrix (Fin 1) (Fin m) ℝ) (B₁ : ℝ)
    (p : EuclideanSpace ℝ (Fin m) × ℝ) :
    plantStateCLM A₀ B₀ A₁ B₁ p =
      (matCLM A₀ p.1 + matCLM B₀ (scalarToEuclid p.2), (matCLM A₁ p.1) 0 + B₁ * p.2) := by
  simp [plantStateCLM, scalarToEuclidCLM, euclidScalarCLM, mul_comm]

private noncomputable def slidingCLM {m : ℕ} (K : Matrix (Fin 1) (Fin m) ℝ) :
    (EuclideanSpace ℝ (Fin m) × ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin m)) ℝ -
    euclidScalarCLM.comp ((matCLM K).comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin m)) ℝ))

@[simp]
private lemma slidingCLM_apply {m : ℕ} (K : Matrix (Fin 1) (Fin m) ℝ)
    (p : EuclideanSpace ℝ (Fin m) × ℝ) :
    slidingCLM K p = slidingVar K p.1 p.2 := by
  simp [slidingCLM, euclidScalarCLM, slidingVar_apply]

private noncomputable def injSndCLM (m : ℕ) : ℝ →L[ℝ] (EuclideanSpace ℝ (Fin m) × ℝ) :=
  ContinuousLinearMap.prod 0 (ContinuousLinearMap.id ℝ ℝ)

@[simp]
private lemma injSndCLM_apply (m : ℕ) (r : ℝ) :
    injSndCLM m r = ((0 : EuclideanSpace ℝ (Fin m)), r) := rfl

private lemma norm_injSndCLM (m : ℕ) (r : ℝ) : ‖injSndCLM m r‖ = |r| := by
  simp [injSndCLM, Prod.norm_def]

private noncomputable def stateFeedbackSetMap {m : ℕ} (K : Matrix (Fin 1) (Fin m) ℝ)
    (α : (EuclideanSpace ℝ (Fin m) × ℝ) → ℝ) (p : EuclideanSpace ℝ (Fin m) × ℝ) :
    Set (EuclideanSpace ℝ (Fin m) × ℝ) :=
  {v | ∃ w ∈ ODE.setValuedSgn (slidingCLM K p), v = injSndCLM m (α p * w)}

private lemma isMarchaudMap_stateFeedbackSetMap {m : ℕ} (K : Matrix (Fin 1) (Fin m) ℝ)
    {α : (EuclideanSpace ℝ (Fin m) × ℝ) → ℝ} (hα : Continuous α) :
    ODE.IsMarchaudMap (stateFeedbackSetMap K α) := by
  refine ⟨fun p ↦ ⟨injSndCLM m (α p * ODE.scalarSgn (slidingCLM K p)),
      ODE.scalarSgn (slidingCLM K p), ODE.scalarSgn_mem_setValuedSgn _, rfl⟩,
    fun p ↦ ?_, ?_, ?_⟩
  · let L : ℝ →ₗ[ℝ] (EuclideanSpace ℝ (Fin m) × ℝ) :=
      (injSndCLM m).toLinearMap.comp (LinearMap.mul ℝ ℝ (α p))
    have himg : stateFeedbackSetMap K α p = L '' ODE.setValuedSgn (slidingCLM K p) := by
      ext v
      simp only [stateFeedbackSetMap, Set.mem_ofPred_eq, Set.mem_image, L, LinearMap.comp_apply,
        ContinuousLinearMap.coe_coe, LinearMap.mul_apply']
      exact ⟨fun ⟨w, hw, hv⟩ ↦ ⟨w, hw, hv.symm⟩, fun ⟨w, hw, hv⟩ ↦ ⟨w, hw, hv.symm⟩⟩
    rw [himg]
    exact (ODE.convex_setValuedSgn _).linear_image L
  · rw [ODE.hasClosedGraphSetValued_iff, ← isSeqClosed_iff_isClosed]
    intro seq ⟨p, v⟩ hmem hlim
    have hp_lim : Tendsto (fun n ↦ (seq n).1) atTop (𝓝 p) :=
      continuous_fst.continuousAt.tendsto.comp hlim
    have hv_lim : Tendsto (fun n ↦ (seq n).2) atTop (𝓝 v) :=
      continuous_snd.continuousAt.tendsto.comp hlim
    choose ws hws using hmem
    have hws_mem : ∀ n, ws n ∈ ODE.setValuedSgn (slidingCLM K (seq n).1) := fun n ↦ (hws n).1
    have hws_eq : ∀ n, (seq n).2 = injSndCLM m (α (seq n).1 * ws n) := fun n ↦ (hws n).2
    have hws_icc : ∀ n, ws n ∈ Set.Icc (-1 : ℝ) 1 := fun n ↦
      abs_le.mp (ODE.mem_setValuedSgn_iff.mp (hws_mem n)).1
    obtain ⟨w, _, φ, hφ_mono, hw_lim⟩ := isCompact_Icc.tendsto_subseq hws_icc
    have hw_mem : w ∈ ODE.setValuedSgn (slidingCLM K p) :=
      ODE.isMarchaudMap_setValuedSgn.hasClosedGraph.mem_of_tendsto
        ((slidingCLM K).continuous.continuousAt.tendsto.comp (hp_lim.comp hφ_mono.tendsto_atTop))
        hw_lim (fun n ↦ hws_mem (φ n))
    have hv_sub : Tendsto (fun n ↦ (seq (φ n)).2) atTop (𝓝 (injSndCLM m (α p * w))) := by
      have hcont : Continuous (fun q : (EuclideanSpace ℝ (Fin m) × ℝ) × ℝ ↦
          injSndCLM m (α q.1 * q.2)) :=
        (injSndCLM m).continuous.comp ((hα.comp continuous_fst).mul continuous_snd)
      refine (hcont.continuousAt.tendsto.comp
        ((hp_lim.comp hφ_mono.tendsto_atTop).prodMk_nhds hw_lim)).congr fun n ↦ ?_
      exact (hws_eq (φ n)).symm
    exact ⟨w, hw_mem, tendsto_nhds_unique (hv_lim.comp hφ_mono.tendsto_atTop) hv_sub⟩
  · intro p
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hα.continuousAt 1 zero_lt_one
    refine ⟨Metric.ball p δ, Metric.ball_mem_nhds p hδ, |α p| + 1, ?_⟩
    rintro q hq _ ⟨w, hw, rfl⟩
    rw [norm_injSndCLM, abs_mul]
    have hw1 : |w| ≤ 1 := (ODE.mem_setValuedSgn_iff.mp hw).1
    have hq1 : |α q| ≤ |α p| + 1 := by
      have hdist : dist (α q) (α p) < 1 := hball (Metric.mem_ball.mp hq)
      rw [Real.dist_eq] at hdist
      linarith [abs_sub_abs_le_abs_sub (α q) (α p)]
    calc |α q| * |w| ≤ (|α p| + 1) * 1 :=
          mul_le_mul hq1 hw1 (abs_nonneg w) (by positivity)
      _ = |α p| + 1 := mul_one _

private lemma gronwall_bound_truncated_on {m : ℕ}
    (A₀ : Matrix (Fin m) (Fin m) ℝ) (B₀ : Matrix (Fin m) (Fin 1) ℝ)
    (A₁ : Matrix (Fin 1) (Fin m) ℝ) (K : Matrix (Fin 1) (Fin m) ℝ)
    (B₁ k_p C₁ C₀ Mg M : ℝ) (hC₁ : 0 ≤ C₁) (hC₀ : 0 ≤ C₀) (hMg : 0 ≤ Mg)
    {ρ₀ : (EuclideanSpace ℝ (Fin m) × ℝ) → ℝ}
    (hρ₀_nn : ∀ p, 0 ≤ ρ₀ p) (hρ₀_le : ∀ p, ρ₀ p ≤ C₁ * ‖p‖ + C₀)
    {g : ℝ → EuclideanSpace ℝ (Fin m) × ℝ}
    {a b : ℝ} (hab : a < b)
    (hg_bdd : ∀ᵐ t ∂(volume.restrict (Set.Icc a b)), ‖g t‖ ≤ Mg)
    {γ : ℝ → EuclideanSpace ℝ (Fin m) × ℝ}
    (hsol : ODE.IsNonautDiffInclusionSolOn
      (fun t p ↦ {v | ∃ w ∈ stateFeedbackSetMap K
        (fun q ↦ -|k_p| * (max 0 (min 1 (M + 1 - ‖q‖)) * ρ₀ q)) p,
        v = plantStateCLM A₀ B₀ A₁ B₁ p + g t + w})
      a b γ) :
    let Kg := ‖plantStateCLM A₀ B₀ A₁ B₁‖ + |k_p| * C₁
    let Bg := Mg + |k_p| * C₀
    ∀ t ∈ Set.Icc a b,
      ‖γ t‖ ≤ Real.sqrt ((‖(γ a).1‖ ^ 2 + |(γ a).2| ^ 2 + 1) *
        Real.exp ((4 * Kg + 2 * Bg) * (b - a))) := by
  intro Kg Bg t ht
  obtain ⟨v, hv_int, hrep, hae_mem⟩ := hsol
  have hKg : 0 ≤ Kg := by positivity
  have hBg : 0 ≤ Bg := by positivity
  have hae_v : ∀ᵐ s ∂(volume.restrict (Set.Icc a b)), ‖v s‖ ≤ Kg * ‖γ s‖ + Bg := by
    filter_upwards [hae_mem, hg_bdd] with s hsmem hgs
    rcases hsmem with ⟨_, ⟨w, hw, rfl⟩, hveq⟩
    rw [hveq]
    set χ : ℝ := max 0 (min 1 (M + 1 - ‖γ s‖))
    have hχ_nn : 0 ≤ χ := le_max_left _ _
    have hχ_le1 : χ ≤ 1 := max_le zero_le_one (min_le_left _ _)
    have hχρ_le : χ * ρ₀ (γ s) ≤ C₁ * ‖γ s‖ + C₀ := by
      calc χ * ρ₀ (γ s)
          ≤ 1 * ρ₀ (γ s) := mul_le_mul_of_nonneg_right hχ_le1 (hρ₀_nn (γ s))
        _ = ρ₀ (γ s) := one_mul _
        _ ≤ C₁ * ‖γ s‖ + C₀ := hρ₀_le (γ s)
    have hw1 : |w| ≤ 1 := (ODE.mem_setValuedSgn_iff.mp hw).1
    have hinj : ‖injSndCLM m (-|k_p| * (χ * ρ₀ (γ s)) * w)‖ ≤ |k_p| * (C₁ * ‖γ s‖ + C₀) := by
      rw [norm_injSndCLM, abs_mul, abs_mul, abs_neg, abs_abs,
        abs_of_nonneg (mul_nonneg hχ_nn (hρ₀_nn (γ s)))]
      calc |k_p| * (χ * ρ₀ (γ s)) * |w|
          ≤ |k_p| * (C₁ * ‖γ s‖ + C₀) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hχρ_le (abs_nonneg k_p)) hw1 (abs_nonneg w)
              (by positivity)
        _ = |k_p| * (C₁ * ‖γ s‖ + C₀) := mul_one _
    have h1 := (plantStateCLM A₀ B₀ A₁ B₁).le_opNorm (γ s)
    calc ‖plantStateCLM A₀ B₀ A₁ B₁ (γ s) + g s +
            injSndCLM m (-|k_p| * (χ * ρ₀ (γ s)) * w)‖
        ≤ ‖plantStateCLM A₀ B₀ A₁ B₁ (γ s) + g s‖ +
            ‖injSndCLM m (-|k_p| * (χ * ρ₀ (γ s)) * w)‖ := norm_add_le _ _
      _ ≤ ‖plantStateCLM A₀ B₀ A₁ B₁ (γ s)‖ + ‖g s‖ +
            ‖injSndCLM m (-|k_p| * (χ * ρ₀ (γ s)) * w)‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ ≤ Kg * ‖γ s‖ + Bg := by dsimp only [Kg, Bg]; linarith
  let fstCLM := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin m)) ℝ
  let sndCLM := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin m)) ℝ
  have hv1_int : IntervalIntegrable (fun s ↦ (v s).1) volume a b :=
    intervalIntegrable_clm_comp fstCLM hv_int
  have hv2_int : IntervalIntegrable (fun s ↦ (v s).2) volume a b :=
    intervalIntegrable_clm_comp sndCLM hv_int
  have hrep1 : ∀ s ∈ Set.Icc a b, (γ s).1 = (γ a).1 + ∫ u in a..s, (v u).1 := fun s hs ↦ by
    have hsub : Set.uIcc a s ⊆ Set.uIcc a b :=
      Set.uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le hab.le])
    have hcomm := fstCLM.intervalIntegral_comp_comm (hv_int.mono_set hsub)
    have h1 := congrArg Prod.fst (hrep s hs)
    change (γ s).1 = (γ a).1 + fstCLM (∫ u in a..s, v u) at h1
    rwa [← hcomm] at h1
  have hrep2 : ∀ s ∈ Set.Icc a b, (γ s).2 = (γ a).2 + ∫ u in a..s, (v u).2 := fun s hs ↦ by
    have hsub : Set.uIcc a s ⊆ Set.uIcc a b :=
      Set.uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le hab.le])
    have hcomm := sndCLM.intervalIntegral_comp_comm (hv_int.mono_set hsub)
    have h2 := congrArg Prod.snd (hrep s hs)
    change (γ s).2 = (γ a).2 + sndCLM (∫ u in a..s, v u) at h2
    rwa [← hcomm] at h2
  obtain ⟨⟨w1, hw1_int, hrw1⟩, _⟩ := ODE.norm_sq_sub_eq_intervalIntegral hab.le hv1_int hrep1
  obtain ⟨⟨w2, hw2_int, hrw2⟩, _⟩ := ODE.norm_sq_sub_eq_intervalIntegral hab.le hv2_int hrep2
  let V : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * ‖(γ s).1‖ ^ 2 + (1 / 2 : ℝ) * ‖(γ s).2‖ ^ 2 + 1 / 2
  have hV_ac : ODE.IsAbsolutelyContinuousOn V a b := by
    refine ⟨fun s ↦ w1 s + w2 s, hw1_int.add hw2_int, fun s hs ↦ ?_⟩
    have hsub : Set.uIcc a s ⊆ Set.uIcc a b :=
      Set.uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le hab.le])
    rw [intervalIntegral.integral_add (hw1_int.mono_set hsub) (hw2_int.mono_set hsub)]
    dsimp only [V]
    linarith [hrw1 s hs, hrw2 s hs]
  have hae1 := ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hab.le hv1_int hrep1
  have hae2 := ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hab.le hv2_int hrep2
  have hV_deriv : ∀ᵐ s ∂(volume.restrict (Set.Icc a b)),
      deriv V s ≤ (4 * Kg + 2 * Bg) * V s := by
    filter_upwards [hae1, hae2, hae_v] with s hd1 hd2 hvs
    have hsq1 : HasDerivAt (fun r ↦ (1 / 2 : ℝ) * ‖(γ r).1‖ ^ 2)
        (inner ℝ (γ s).1 (v s).1) s := by
      convert ((hd1.norm_sq).const_mul (1 / 2 : ℝ)).congr_deriv ?_ using 1
      ring
    have hsq2 : HasDerivAt (fun r ↦ (1 / 2 : ℝ) * ‖(γ r).2‖ ^ 2)
        (inner ℝ (γ s).2 (v s).2) s := by
      convert ((hd2.pow 2).const_mul (1 / 2 : ℝ)).congr_deriv ?_ using 1
      · ext r; simp [Real.norm_eq_abs, sq_abs]
      · simp [mul_comm]; ring
    have hdV : HasDerivAt V (inner ℝ (γ s).1 (v s).1 + inner ℝ (γ s).2 (v s).2) s := by
      convert (hsq1.add hsq2).add_const (1 / 2 : ℝ) using 1
    rw [hdV.deriv]
    have hi1 : inner ℝ (γ s).1 (v s).1 ≤ ‖(γ s).1‖ * ‖(v s).1‖ := real_inner_le_norm _ _
    have hi2 : inner ℝ (γ s).2 (v s).2 ≤ ‖(γ s).2‖ * ‖(v s).2‖ := real_inner_le_norm _ _
    have hn1 : ‖(γ s).1‖ ≤ ‖γ s‖ := le_max_left _ _
    have hn2 : ‖(γ s).2‖ ≤ ‖γ s‖ := le_max_right _ _
    have hv1 : ‖(v s).1‖ ≤ ‖v s‖ := le_max_left _ _
    have hv2 : ‖(v s).2‖ ≤ ‖v s‖ := le_max_right _ _
    have hprod : inner ℝ (γ s).1 (v s).1 + inner ℝ (γ s).2 (v s).2 ≤ 2 * ‖γ s‖ * ‖v s‖ := by
      have hp1 : ‖(γ s).1‖ * ‖(v s).1‖ ≤ ‖γ s‖ * ‖v s‖ :=
        mul_le_mul hn1 hv1 (norm_nonneg _) (norm_nonneg _)
      have hp2 : ‖(γ s).2‖ * ‖(v s).2‖ ≤ ‖γ s‖ * ‖v s‖ :=
        mul_le_mul hn2 hv2 (norm_nonneg _) (norm_nonneg _)
      linarith
    have hnorm_sq : ‖γ s‖ ^ 2 ≤ 2 * V s - 1 := by
      dsimp only [V]
      have hmax : ‖γ s‖ ^ 2 ≤ ‖(γ s).1‖ ^ 2 + ‖(γ s).2‖ ^ 2 := by
        rw [Prod.norm_def]
        rcases le_total ‖(γ s).1‖ ‖(γ s).2‖ with h | h
        · rw [max_eq_right h]; linarith [sq_nonneg ‖(γ s).1‖]
        · rw [max_eq_left h]; linarith [sq_nonneg ‖(γ s).2‖]
      linarith
    have h2 : 2 * ‖γ s‖ ≤ ‖γ s‖ ^ 2 + 1 := by nlinarith [sq_nonneg (‖γ s‖ - 1)]
    have htwo_norm : 2 * ‖γ s‖ ≤ 2 * V s := by linarith
    have hquad : 2 * ‖γ s‖ * (Kg * ‖γ s‖ + Bg) = Kg * (2 * ‖γ s‖ ^ 2) + Bg * (2 * ‖γ s‖) := by
      ring
    calc inner ℝ (γ s).1 (v s).1 + inner ℝ (γ s).2 (v s).2
        ≤ 2 * ‖γ s‖ * ‖v s‖ := hprod
      _ ≤ 2 * ‖γ s‖ * (Kg * ‖γ s‖ + Bg) :=
          mul_le_mul_of_nonneg_left hvs (by positivity)
      _ = Kg * (2 * ‖γ s‖ ^ 2) + Bg * (2 * ‖γ s‖) := hquad
      _ ≤ Kg * (2 * (2 * V s)) + Bg * (2 * V s) :=
          add_le_add (mul_le_mul_of_nonneg_left (by linarith) hKg)
            (mul_le_mul_of_nonneg_left htwo_norm hBg)
      _ = (4 * Kg + 2 * Bg) * V s := by ring
  have hVt : V t ≤ V a * Real.exp ((4 * Kg + 2 * Bg) * (t - a)) := by
    rcases ht.1.eq_or_lt with rfl | hat
    · simp
    · have hsub_icc : Set.Icc a t ⊆ Set.Icc a b := Set.Icc_subset_Icc_right ht.2
      have hle := ODE.le_mul_exp_of_isAbsolutelyContinuousOn_Icc_ae_deriv_le
        (ρ := -(4 * Kg + 2 * Bg)) hat.le
        (isAbsolutelyContinuousOn_mono_sub hV_ac le_rfl hat.le ht.2)
        (by
          filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_icc hV_deriv] with s hs
          linarith)
      simpa only [neg_neg] using hle
  have hexp_le : Real.exp ((4 * Kg + 2 * Bg) * (t - a)) ≤
      Real.exp ((4 * Kg + 2 * Bg) * (b - a)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [ht.2]) (by positivity))
  have hVa_nn : 0 ≤ V a := by dsimp only [V]; positivity
  have hVt_bound : 2 * V t ≤ (‖(γ a).1‖ ^ 2 + |(γ a).2| ^ 2 + 1) *
      Real.exp ((4 * Kg + 2 * Bg) * (b - a)) := by
    have h2Va : 2 * V a = ‖(γ a).1‖ ^ 2 + |(γ a).2| ^ 2 + 1 := by
      dsimp only [V, Real.norm_eq_abs]; ring
    calc 2 * V t ≤ 2 * (V a * Real.exp ((4 * Kg + 2 * Bg) * (t - a))) := by linarith
      _ ≤ 2 * (V a * Real.exp ((4 * Kg + 2 * Bg) * (b - a))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_le hVa_nn) (by norm_num)
      _ = (‖(γ a).1‖ ^ 2 + |(γ a).2| ^ 2 + 1) * Real.exp ((4 * Kg + 2 * Bg) * (b - a)) := by
          rw [← h2Va]; ring
  have hnorm_le_2V : ‖γ t‖ ^ 2 ≤ 2 * V t := by
    dsimp only [V]
    rw [Prod.norm_def]
    rcases le_total ‖(γ t).1‖ ‖(γ t).2‖ with h | h
    · rw [max_eq_right h]; linarith [sq_nonneg ‖(γ t).1‖]
    · rw [max_eq_left h]; linarith [sq_nonneg ‖(γ t).2‖]
  exact Real.le_sqrt_of_sq_le (hnorm_le_2V.trans hVt_bound)

private lemma exists_on_interval_of_autonomous_modulation {m : ℕ}
    (A₀ : Matrix (Fin m) (Fin m) ℝ) (B₀ : Matrix (Fin m) (Fin 1) ℝ)
    (A₁ : Matrix (Fin 1) (Fin m) ℝ) (K : Matrix (Fin 1) (Fin m) ℝ)
    (B₁ k_p C₁ C₀ Mg : ℝ) (hC₁ : 0 ≤ C₁) (hC₀ : 0 ≤ C₀) (hMg : 0 ≤ Mg)
    {ρ₀ : (EuclideanSpace ℝ (Fin m) × ℝ) → ℝ} (hρ₀_cont : Continuous ρ₀)
    (hρ₀_nn : ∀ p, 0 ≤ ρ₀ p) (hρ₀_le : ∀ p, ρ₀ p ≤ C₁ * ‖p‖ + C₀)
    {g : ℝ → EuclideanSpace ℝ (Fin m) × ℝ}
    {a b : ℝ} (hab : a < b)
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Icc a b)))
    (hg_bdd : ∀ᵐ t ∂(volume.restrict (Set.Icc a b)), ‖g t‖ ≤ Mg)
    (x₀ : EuclideanSpace ℝ (Fin m) × ℝ) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin m) × ℝ, γ a = x₀ ∧
      ODE.IsNonautDiffInclusionSolOn
        (fun t p ↦ {v | ∃ w ∈ stateFeedbackSetMap K (fun q ↦ -|k_p| * ρ₀ q) p,
          v = plantStateCLM A₀ B₀ A₁ B₁ p + g t + w})
        a b γ := by
  let Kg : ℝ := ‖plantStateCLM A₀ B₀ A₁ B₁‖ + |k_p| * C₁
  let Bg : ℝ := Mg + |k_p| * C₀
  let M : ℝ := Real.sqrt ((‖x₀.1‖ ^ 2 + |x₀.2| ^ 2 + 1) *
    Real.exp ((4 * Kg + 2 * Bg) * (b - a)))
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  let α_M : (EuclideanSpace ℝ (Fin m) × ℝ) → ℝ :=
    fun q ↦ -|k_p| * (max 0 (min 1 (M + 1 - ‖q‖)) * ρ₀ q)
  have hα_cont : Continuous α_M := by fun_prop
  have hK_march : ODE.IsMarchaudMap (stateFeedbackSetMap K α_M) :=
    isMarchaudMap_stateFeedbackSetMap K hα_cont
  let R : ℝ := |k_p| * (C₁ * (M + 1) + C₀)
  have hR : 0 ≤ R := by positivity
  have hK_bdd : ∀ p, ∀ v ∈ stateFeedbackSetMap K α_M p, ‖v‖ ≤ R := by
    rintro p _ ⟨w, hw, rfl⟩
    rw [norm_injSndCLM]
    set χ : ℝ := max 0 (min 1 (M + 1 - ‖p‖))
    have hχ_nn : 0 ≤ χ := le_max_left _ _
    have hχ_le1 : χ ≤ 1 := max_le zero_le_one (min_le_left _ _)
    have hχρ_le : χ * ρ₀ p ≤ C₁ * (M + 1) + C₀ := by
      rcases le_total ‖p‖ (M + 1) with hp | hp
      · calc χ * ρ₀ p ≤ 1 * ρ₀ p := mul_le_mul_of_nonneg_right hχ_le1 (hρ₀_nn p)
          _ = ρ₀ p := one_mul _
          _ ≤ C₁ * ‖p‖ + C₀ := hρ₀_le p
          _ ≤ C₁ * (M + 1) + C₀ := by gcongr
      · have hχ0 : χ = 0 := max_eq_left (le_trans (min_le_right _ _) (by linarith))
        rw [hχ0, zero_mul]
        positivity
    have hw1 : |w| ≤ 1 := (ODE.mem_setValuedSgn_iff.mp hw).1
    dsimp only [α_M]
    rw [abs_mul, abs_mul, abs_neg, abs_abs, abs_of_nonneg (mul_nonneg hχ_nn (hρ₀_nn p))]
    calc |k_p| * (χ * ρ₀ p) * |w|
        ≤ |k_p| * (C₁ * (M + 1) + C₀) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hχρ_le (abs_nonneg k_p)) hw1 (abs_nonneg w)
            (by positivity)
      _ = R := mul_one _
  obtain ⟨γ, hγa, hsol⟩ := ODE.exists_isNonautDiffInclusionSolOn_affine_marchaud
    (plantStateCLM A₀ B₀ A₁ B₁) hK_march hR hK_bdd hab hg_meas hMg hg_bdd x₀
  have hgr : ∀ t ∈ Set.Icc a b, ‖γ t‖ ≤ M := by
    have h := gronwall_bound_truncated_on A₀ B₀ A₁ K B₁ k_p C₁ C₀ Mg M
      hC₁ hC₀ hMg hρ₀_nn hρ₀_le hab hg_bdd hsol
    simpa only [hγa] using h
  refine ⟨γ, hγa, ?_⟩
  obtain ⟨v, hv_int, hrep, hae⟩ := hsol
  refine ⟨v, hv_int, hrep, ?_⟩
  filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with t ht htmem
  rcases ht with ⟨w, hw, hveq⟩
  have hχ1 : max 0 (min 1 (M + 1 - ‖γ t‖)) = 1 := by
    have h1 : 1 ≤ M + 1 - ‖γ t‖ := by linarith [hgr t htmem]
    rw [min_eq_left h1, max_eq_right zero_le_one]
  rcases hw with ⟨u, hu, rfl⟩
  refine ⟨injSndCLM m ((-|k_p| * ρ₀ (γ t)) * u), ⟨u, hu, rfl⟩, ?_⟩
  rw [hveq]
  congr 2
  dsimp only [α_M]
  rw [hχ1, one_mul]

/-- **Global Filippov existence for state-feedback sliding mode control.**
From any initial condition `(η₀, y₀)` at `t₀`, whenever `0 < k_min ≤ |k_p|`, `0 ≤ c`, and `d` is
locally measurable and uniformly bounded on `[t₀, ∞)`, there exist a modulation function `ρ`
satisfying `IsStateFeedbackModulation` and a global Filippov solution `(η, y)` on `[t₀, ∞)`
with `η t₀ = η₀` and `y t₀ = y₀`. -/
theorem exists_isStateFeedbackFilippovSol {m : ℕ}
    (A₀ : Matrix (Fin m) (Fin m) ℝ) (B₀ : Matrix (Fin m) (Fin 1) ℝ)
    (A₁ : Matrix (Fin 1) (Fin m) ℝ) (K : Matrix (Fin 1) (Fin m) ℝ)
    {B₁ k_p k_min c : ℝ}
    (hk_min : 0 < k_min) (hk_le : k_min ≤ |k_p|) (hc : 0 ≤ c)
    {t₀ : ℝ} {d : ℝ → ℝ}
    (hd_meas : ∀ T > t₀, AEStronglyMeasurable d (volume.restrict (Set.Icc t₀ T)))
    (hd_bdd : IsUniformlyBoundedFrom t₀ d)
    (η₀ : EuclideanSpace ℝ (Fin m)) (y₀ : ℝ) :
    ∃ ρ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ → ℝ,
      IsStateFeedbackModulation A₀ B₀ A₁ K B₁ k_min c d ρ ∧
      ∃ (η : ℝ → EuclideanSpace ℝ (Fin m)) (y : ℝ → ℝ),
        η t₀ = η₀ ∧ y t₀ = y₀ ∧
        IsStateFeedbackFilippovSol A₀ B₀ A₁ K B₁ k_p ρ d t₀ η y := by
  classical
  rw [isUniformlyBoundedFrom_iff] at hd_bdd
  obtain ⟨Md, hMd, hd_le⟩ := hd_bdd
  have hk_pos : 0 < |k_p| := hk_min.trans_le hk_le
  let ρ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ → ℝ := fun t η y ↦
    (‖A₁‖ * ‖η‖ + |B₁| * |y| + ‖K * A₀‖ * ‖η‖ + ‖K * B₀‖ * |y|) / k_min +
      (if t < t₀ then |d t| else Md) + c
  have hρ_mod : IsStateFeedbackModulation A₀ B₀ A₁ K B₁ k_min c d ρ := by
    intro t η y
    dsimp only [ρ]
    split_ifs with ht
    · exact le_rfl
    · have hle : |d t| ≤ Md := hd_le t (not_lt.mp ht)
      linarith
  refine ⟨ρ, hρ_mod, ?_⟩
  let ρ₀ : (EuclideanSpace ℝ (Fin m) × ℝ) → ℝ := fun p ↦
    (‖A₁‖ * ‖p.1‖ + |B₁| * |p.2| + ‖K * A₀‖ * ‖p.1‖ + ‖K * B₀‖ * |p.2|) / k_min + Md + c
  have hρ₀_cont : Continuous ρ₀ := by fun_prop
  have hρ₀_nn : ∀ p, 0 ≤ ρ₀ p := fun p ↦ by dsimp only [ρ₀]; positivity
  let C₁ : ℝ := (‖A₁‖ + |B₁| + ‖K * A₀‖ + ‖K * B₀‖) / k_min
  let C₀ : ℝ := Md + c
  have hC₁ : 0 ≤ C₁ := by positivity
  have hC₀ : 0 ≤ C₀ := by positivity
  have hρ₀_le : ∀ p, ρ₀ p ≤ C₁ * ‖p‖ + C₀ := fun p ↦ by
    have h1 : ‖p.1‖ ≤ ‖p‖ := le_max_left _ _
    have h2 : |p.2| ≤ ‖p‖ := le_max_right _ _
    have hnum : ‖A₁‖ * ‖p.1‖ + |B₁| * |p.2| + ‖K * A₀‖ * ‖p.1‖ + ‖K * B₀‖ * |p.2| ≤
        (‖A₁‖ + |B₁| + ‖K * A₀‖ + ‖K * B₀‖) * ‖p‖ := by
      have ha1 : ‖A₁‖ * ‖p.1‖ ≤ ‖A₁‖ * ‖p‖ := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      have hb1 : |B₁| * |p.2| ≤ |B₁| * ‖p‖ := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      have hka : ‖K * A₀‖ * ‖p.1‖ ≤ ‖K * A₀‖ * ‖p‖ := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      have hkb : ‖K * B₀‖ * |p.2| ≤ ‖K * B₀‖ * ‖p‖ := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      linarith
    have hdiv : (‖A₁‖ * ‖p.1‖ + |B₁| * |p.2| + ‖K * A₀‖ * ‖p.1‖ + ‖K * B₀‖ * |p.2|) / k_min ≤
        C₁ * ‖p‖ := by
      dsimp only [C₁]
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hnum hk_min.le
    dsimp only [ρ₀, C₀]
    linarith
  let g : ℝ → EuclideanSpace ℝ (Fin m) × ℝ := fun t ↦ injSndCLM m (k_p * d t)
  let F₀ : ℝ → (EuclideanSpace ℝ (Fin m) × ℝ) → Set (EuclideanSpace ℝ (Fin m) × ℝ) :=
    fun t p ↦ {v | ∃ w ∈ stateFeedbackSetMap K (fun q ↦ -|k_p| * ρ₀ q) p,
      v = plantStateCLM A₀ B₀ A₁ B₁ p + g t + w}
  have hex_unit : ∀ (k : ℕ) (x : EuclideanSpace ℝ (Fin m) × ℝ),
      ∃ σ : ℝ → EuclideanSpace ℝ (Fin m) × ℝ,
        σ (t₀ + k) = x ∧ ODE.IsNonautDiffInclusionSolOn F₀ (t₀ + k) (t₀ + (k + 1 : ℕ)) σ := by
    intro k x
    have hT : t₀ < t₀ + (k + 1 : ℕ) := by push_cast; linarith
    have hab : t₀ + k < t₀ + (k + 1 : ℕ) := by push_cast; linarith
    have hsub : Set.Icc (t₀ + k) (t₀ + (k + 1 : ℕ)) ⊆ Set.Icc t₀ (t₀ + (k + 1 : ℕ)) :=
      Set.Icc_subset_Icc_left (by linarith)
    have hg_meas : AEStronglyMeasurable g
        (volume.restrict (Set.Icc (t₀ + k) (t₀ + (k + 1 : ℕ)))) :=
      (injSndCLM m).continuous.comp_aestronglyMeasurable
        (((hd_meas _ hT).mono_measure (Measure.restrict_mono hsub le_rfl)).const_mul k_p)
    have hg_bdd : ∀ᵐ t ∂(volume.restrict (Set.Icc (t₀ + k) (t₀ + (k + 1 : ℕ)))),
        ‖g t‖ ≤ |k_p| * Md := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      have ht₀ : t₀ ≤ t := le_trans (by linarith) ht.1
      simpa only [g, norm_injSndCLM, abs_mul] using
        mul_le_mul_of_nonneg_left (hd_le t ht₀) (abs_nonneg k_p)
    exact exists_on_interval_of_autonomous_modulation A₀ B₀ A₁ K B₁ k_p C₁ C₀ (|k_p| * Md)
      hC₁ hC₀ (by positivity) hρ₀_cont hρ₀_nn hρ₀_le hab hg_meas hg_bdd x
  let step : ℕ → ((EuclideanSpace ℝ (Fin m) × ℝ) × (ℝ → EuclideanSpace ℝ (Fin m) × ℝ)) :=
    Nat.rec ((η₀, y₀), (hex_unit 0 (η₀, y₀)).choose) fun k p ↦
      let yNext := p.2 (t₀ + (k + 1 : ℕ))
      (yNext, (hex_unit (k + 1) yNext).choose)
  let σ (k : ℕ) : ℝ → EuclideanSpace ℝ (Fin m) × ℝ := (step k).2
  have hσ_sol (k : ℕ) :
      ODE.IsNonautDiffInclusionSolOn F₀ (t₀ + k) (t₀ + (k + 1 : ℕ)) (σ k) := by
    cases k with
    | zero => exact (hex_unit 0 (η₀, y₀)).choose_spec.2
    | succ k => exact (hex_unit (k + 1) _).choose_spec.2
  have hσ_init_zero : σ 0 t₀ = (η₀, y₀) := by
    change (hex_unit 0 (η₀, y₀)).choose t₀ = (η₀, y₀)
    simpa only [Nat.cast_zero, add_zero] using (hex_unit 0 (η₀, y₀)).choose_spec.1
  have hσ_match (k : ℕ) : σ (k + 1) (t₀ + (k + 1 : ℕ)) = σ k (t₀ + (k + 1 : ℕ)) :=
    (hex_unit (k + 1) ((step k).2 (t₀ + (k + 1 : ℕ)))).choose_spec.1
  let γ : ℝ → EuclideanSpace ℝ (Fin m) × ℝ := fun t ↦
    if t ≤ t₀ then (η₀, y₀) else σ ⌊t - t₀⌋₊ t
  have hγ_t₀ : γ t₀ = (η₀, y₀) := ite_eq_left le_rfl
  have hγ_nat : ∀ k : ℕ, γ (t₀ + (k + 1 : ℕ)) = σ (k + 1) (t₀ + (k + 1 : ℕ)) := fun k ↦ by
    have hgt : t₀ < t₀ + (k + 1 : ℕ) := by push_cast; linarith
    dsimp only [γ]; rw [ite_eq_right (not_le_of_gt hgt), add_sub_cancel_left, Nat.floor_natCast]
  have hγ_on_cell : ∀ (k : ℕ) {t : ℝ},
      t ∈ Set.Icc (t₀ + k) (t₀ + (k + 1 : ℕ)) → γ t = σ k t := by
    intro k t ht
    rcases eq_or_lt_of_le ht.1 with rfl | hlt1
    · cases k with
      | zero => simp [γ, hσ_init_zero]
      | succ k => exact hγ_nat k
    · have hgt : t₀ < t := lt_of_le_of_lt (by linarith) hlt1
      rcases eq_or_lt_of_le ht.2 with rfl | hlt2
      · rw [hγ_nat k, hσ_match k]
      · have hfl : ⌊t - t₀⌋₊ = k := (Nat.floor_eq_iff (sub_nonneg.mpr hgt.le)).mpr
          ⟨by linarith, by push_cast at hlt2; linarith⟩
        dsimp only [γ]; rw [ite_eq_right (not_le_of_gt hgt), hfl]
  have hγ_N : ∀ N : ℕ, 0 < N → ODE.IsNonautDiffInclusionSolOn F₀ t₀ (t₀ + N) γ := by
    intro N hN
    induction N with
    | zero => exact absurd hN (lt_irrefl 0)
    | succ N ih =>
      cases N with
      | zero =>
        obtain ⟨v, hv, hrep, hae⟩ := hσ_sol 0
        simp only [Nat.cast_zero, add_zero, zero_add, Nat.cast_one] at hv hrep hae ⊢
        refine ⟨v, hv, fun t ht ↦ ?_, ?_⟩
        · rw [hγ_on_cell 0 (by simpa using ht), hγ_t₀, ← hσ_init_zero]; exact hrep t ht
        · filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with t ht htmem
          rwa [hγ_on_cell 0 (by simpa using htmem)]
      | succ N =>
        have hprev := ih (Nat.succ_pos N)
        have hnext :
            ODE.IsNonautDiffInclusionSolOn F₀ (t₀ + (N + 1 : ℕ)) (t₀ + (N + 2 : ℕ)) γ := by
          obtain ⟨v, hv, hrep, hae⟩ := hσ_sol (N + 1)
          refine ⟨v, hv, fun t ht ↦ ?_, ?_⟩
          · rw [hγ_on_cell (N + 1) ht,
              hγ_on_cell (N + 1) (left_mem_Icc.mpr (by push_cast; linarith))]
            exact hrep t ht
          · filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with t ht htmem
            rwa [hγ_on_cell (N + 1) htmem]
        simpa only [ite_self] using hprev.concat (by linarith) (by push_cast; linarith) hnext rfl
  have hsol_all : ∀ T > t₀, ODE.IsNonautDiffInclusionSolOn F₀ t₀ T γ := fun T hT ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt (T - t₀)
    have hNpos : 0 < N := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; simp at hN; linarith
    exact (hγ_N N hNpos).mono le_rfl hT.le (by linarith)
  have hcont : ContinuousOn γ (Set.Ici t₀) := fun t ht ↦ by
    obtain ⟨v, hv, hrep, _⟩ := hsol_all (t + 1) (by linarith [mem_Ici.mp ht])
    have hle : t₀ ≤ t + 1 := by linarith [mem_Ici.mp ht]
    have hv_on : IntegrableOn v (Set.uIcc t₀ (t + 1)) volume := by
      rw [uIcc_of_le hle]
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le hle).mp hv
    have hprim := intervalIntegral.continuousOn_primitive_interval hv_on
    rw [uIcc_of_le hle] at hprim
    have hseg : ContinuousOn γ (Set.Icc t₀ (t + 1)) :=
      (continuousOn_const.add hprim).congr fun s hs ↦ hrep s hs
    exact (hseg t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
      ⟨Set.Iio (t + 1), isOpen_Iio, by change t < t + 1; linarith,
        fun s ⟨hs1, hs2⟩ ↦ ⟨hs2, hs1.le⟩⟩)
  refine ⟨fun t ↦ (γ t).1, fun t ↦ (γ t).2, congrArg Prod.fst hγ_t₀, congrArg Prod.snd hγ_t₀,
    ?_⟩
  rw [isStateFeedbackFilippovSol_iff]
  refine ⟨by simpa only [Prod.mk.eta] using hcont, fun T hT ↦ ?_⟩
  obtain ⟨v, hv_int, hrep, hae⟩ := hsol_all T hT
  refine ⟨v, hv_int, fun t ht ↦ by simpa only [Prod.mk.eta] using hrep t ht, ?_⟩
  filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with t ht htmem
  have hnotlt : ¬ t < t₀ := not_lt.mpr htmem.1
  rcases ht with ⟨_, ⟨w, hw, rfl⟩, hveq⟩
  rw [slidingCLM_apply] at hw
  refine ⟨-ODE.scalarSgn k_p * ρ t (γ t).1 (γ t).2 * w, ⟨w, hw, rfl⟩, ?_⟩
  have hρ_eq : ρ t (γ t).1 (γ t).2 = ρ₀ (γ t) := by simp [ρ, ρ₀, hnotlt]
  rw [hveq, hρ_eq]
  ext
  · simp [g]
  · simp only [Prod.snd_add, plantStateCLM_apply, g, injSndCLM_apply]
    calc (matCLM A₁ (γ t).1) 0 + B₁ * (γ t).2 + k_p * d t + -|k_p| * ρ₀ (γ t) * w
        = (matCLM A₁ (γ t).1) 0 + B₁ * (γ t).2 +
            (k_p * (-ODE.scalarSgn k_p * ρ₀ (γ t) * w) + k_p * d t) := by
          rw [show k_p * (-ODE.scalarSgn k_p * ρ₀ (γ t) * w) =
            -(k_p * ODE.scalarSgn k_p) * ρ₀ (γ t) * w by ring,
            ODE.mul_scalarSgn_eq_abs k_p]
          ring
      _ = (matCLM A₁ (γ t).1) 0 + B₁ * (γ t).2 +
            k_p * (-ODE.scalarSgn k_p * ρ₀ (γ t) * w + d t) := by ring

/-- **Finite-time sliding-surface reaching under state-feedback SMC.**
Along any closed-loop Filippov trajectory `(η, y)` starting from `(η₀, y₀)` at `t₀` with
`0 < k_min ≤ |k_p|`, `c > 0`, and modulation function `ρ` satisfying `IsStateFeedbackModulation`,
the sliding variable vanishes for all `t ≥ t₀ + |slidingVar K η₀ y₀| / (|k_p| * c)`. -/
theorem stateFeedback_finite_time_reaching {m : ℕ}
    {A₀ : Matrix (Fin m) (Fin m) ℝ} {B₀ : Matrix (Fin m) (Fin 1) ℝ}
    {A₁ : Matrix (Fin 1) (Fin m) ℝ} (K : Matrix (Fin 1) (Fin m) ℝ)
    {B₁ k_p k_min c : ℝ}
    {ρ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ → ℝ} {d : ℝ → ℝ} {t₀ : ℝ}
    {η : ℝ → EuclideanSpace ℝ (Fin m)} {y : ℝ → ℝ}
    {η₀ : EuclideanSpace ℝ (Fin m)} {y₀ : ℝ}
    (hk_min : 0 < k_min) (hk_le : k_min ≤ |k_p|) (hc : 0 < c)
    (hρ : IsStateFeedbackModulation A₀ B₀ A₁ K B₁ k_min c d ρ)
    (hsol : IsStateFeedbackFilippovSol A₀ B₀ A₁ K B₁ k_p ρ d t₀ η y)
    (hη₀ : η t₀ = η₀) (hy₀ : y t₀ = y₀) :
    ∀ t ≥ t₀ + |slidingVar K η₀ y₀| / (|k_p| * c), slidingVar K (η t) (y t) = 0 := by
  have hk_pos : 0 < |k_p| := hk_min.trans_le hk_le
  have hμ : 0 < |k_p| * c := mul_pos hk_pos hc
  let s : ℝ → ℝ := fun t ↦ slidingVar K (η t) (y t)
  have hs_cont : ContinuousOn s (Set.Ici t₀) :=
    (slidingCLM K).continuous.comp_continuousOn hsol.continuousOn
  have hs_ac : ∀ T > t₀, ODE.IsAbsolutelyContinuousOn s t₀ T := fun T hT ↦
    isAbsolutelyContinuousOn_clm_comp (slidingCLM K) hT.le (hsol.isAbsolutelyContinuousOn hT.le)
  have hs_deriv : ∀ T > t₀,
      ∀ᵐ t ∂(volume.restrict (Set.Icc t₀ T)), s t * deriv s t ≤ -(|k_p| * c) * |s t| := by
    intro T hT
    rw [isStateFeedbackFilippovSol_iff] at hsol
    have hae := (hsol.2 T hT).ae_hasDerivAt_mem hT.le
    filter_upwards [hae] with t ⟨hdt, htmem⟩
    rcases htmem with ⟨u, ⟨w, hw, rfl⟩, hveq⟩
    have hdη : HasDerivAt η (matCLM A₀ (η t) + matCLM B₀ (scalarToEuclid (y t))) t := by
      let fstCLM := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin m)) ℝ
      convert fstCLM.hasFDerivAt.comp_hasDerivAt t hdt using 1
      · rfl
      · simp [fstCLM, hveq]
    have hdy : HasDerivAt y
        ((matCLM A₁ (η t)) 0 + B₁ * y t +
          k_p * (-ODE.scalarSgn k_p * ρ t (η t) (y t) * w + d t)) t := by
      let sndCLM := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin m)) ℝ
      convert sndCLM.hasFDerivAt.comp_hasDerivAt t hdt using 1
      · rfl
      · simp [sndCLM, hveq]
    have hds : HasDerivAt s
        ((matCLM A₁ (η t)) 0 + B₁ * y t +
          k_p * (-ODE.scalarSgn k_p * ρ t (η t) (y t) * w + d t) -
          (matCLM (K * A₀) (η t)) 0 - (matCLM (K * B₀) (scalarToEuclid (y t))) 0) t := by
      refine (HasDerivAt.slidingVar K hdη hdy).congr_deriv ?_
      rw [map_add, PiLp.add_apply, ← matCLM_mul_apply, ← matCLM_mul_apply]
      ring
    rw [hds.deriv]
    have hdiss := filippov_sliding_dissipation_le K hk_min hk_le hρ t (η t) (y t) hw
    dsimp only [s]
    linarith
  have hreach := eq_zero_of_isAbsolutelyContinuousOn_mul_ae_deriv_le hμ hs_cont hs_ac hs_deriv
  rw [← hη₀, ← hy₀]
  exact hreach

/-- **Exponential closed-loop stabilization under state-feedback SMC.**
When `Matrix.IsHurwitzStable (A₀ + B₀ * K)`, any closed-loop Filippov trajectory `(η, y)`
starting from `(η₀, y₀)` at `t₀` satisfies exponential decay bounds for both `η` and `y` on
`[t₁, ∞)` (where `t₁ = t₀ + |slidingVar K η₀ y₀| / (|k_p| * c)`), and consequently
`η(t) → 0` and `y(t) → 0` as `t → ∞`. -/
theorem stateFeedback_exponential_stabilization {m : ℕ}
    {A₀ : Matrix (Fin m) (Fin m) ℝ} {B₀ : Matrix (Fin m) (Fin 1) ℝ}
    {A₁ : Matrix (Fin 1) (Fin m) ℝ} (K : Matrix (Fin 1) (Fin m) ℝ)
    {B₁ k_p k_min c : ℝ}
    {ρ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ → ℝ} {d : ℝ → ℝ} {t₀ : ℝ}
    {η : ℝ → EuclideanSpace ℝ (Fin m)} {y : ℝ → ℝ}
    {η₀ : EuclideanSpace ℝ (Fin m)} {y₀ : ℝ}
    (hH : Matrix.IsHurwitzStable (A₀ + B₀ * K))
    (hk_min : 0 < k_min) (hk_le : k_min ≤ |k_p|) (hc : 0 < c)
    (hρ : IsStateFeedbackModulation A₀ B₀ A₁ K B₁ k_min c d ρ)
    (hsol : IsStateFeedbackFilippovSol A₀ B₀ A₁ K B₁ k_p ρ d t₀ η y)
    (hη₀ : η t₀ = η₀) (hy₀ : y t₀ = y₀) :
    let t₁ := t₀ + |slidingVar K η₀ y₀| / (|k_p| * c)
    (∃ M > 0, ∃ α > 0, ∀ t ≥ t₁,
      ‖η t‖ ≤ M * Real.exp (-α * (t - t₁)) ∧
      |y t| ≤ ‖K‖ * (M * Real.exp (-α * (t - t₁)))) ∧
    Filter.Tendsto η Filter.atTop (𝓝 0) ∧
    Filter.Tendsto y Filter.atTop (𝓝 0) := by
  intro t₁
  have hk_pos : 0 < |k_p| := hk_min.trans_le hk_le
  have hμ : 0 < |k_p| * c := mul_pos hk_pos hc
  have ht₀t₁ : t₀ ≤ t₁ := by
    dsimp only [t₁]
    linarith [div_nonneg (abs_nonneg (slidingVar K η₀ y₀)) hμ.le]
  have hreach : ∀ t ≥ t₁, slidingVar K (η t) (y t) = 0 :=
    stateFeedback_finite_time_reaching K hk_min hk_le hc hρ hsol hη₀ hy₀
  have hy_eq : ∀ t ≥ t₁, y t = (matCLM K (η t)) 0 := fun t ht ↦ by
    have h0 := hreach t ht
    rw [slidingVar_apply, sub_eq_zero] at h0
    exact h0
  have hlin : ODE.IsLinearCaratheodorySolFrom (matCLM (A₀ + B₀ * K)) 0 t₁ η := by
    rw [ODE.isLinearCaratheodorySolFrom_iff]
    refine ⟨hsol.continuousOn_eta.mono (Ici_subset_Ici.mpr ht₀t₁), fun T hT ↦
      ⟨intervalIntegrable_const, fun t ht ↦ ?_⟩⟩
    have ht₀T : t₀ ≤ T := ht₀t₁.trans hT.le
    obtain ⟨v, hv_int, hrep, hae⟩ := (isStateFeedbackFilippovSol_iff.1 hsol).2 T (ht₀t₁.trans_lt hT)
    let fstCLM := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin m)) ℝ
    have hv1_int : IntervalIntegrable (fun s ↦ (v s).1) volume t₀ T :=
      intervalIntegrable_clm_comp fstCLM hv_int
    have hrep1 : ∀ s ∈ Set.Icc t₀ T, η s = η t₀ + ∫ u in t₀..s, (v u).1 := fun s hs ↦ by
      have hsub : Set.uIcc t₀ s ⊆ Set.uIcc t₀ T :=
        Set.uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le ht₀T])
      have hcomm := fstCLM.intervalIntegral_comp_comm (hv_int.mono_set hsub)
      have h1 := congrArg Prod.fst (hrep s hs)
      change η s = η t₀ + fstCLM (∫ u in t₀..s, v u) at h1
      rwa [← hcomm] at h1
    have hsub_t₀t₁ : Set.uIcc t₀ t₁ ⊆ Set.uIcc t₀ T := by
      rw [uIcc_of_le ht₀t₁, uIcc_of_le ht₀T]
      exact Set.Icc_subset_Icc_right hT.le
    have hsub_t₁t : Set.uIcc t₁ t ⊆ Set.uIcc t₀ T := by
      rw [uIcc_of_le ht.1, uIcc_of_le ht₀T]
      exact Set.Icc_subset_Icc ht₀t₁ ht.2
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hv1_int.mono_set hsub_t₀t₁) (hv1_int.mono_set hsub_t₁t)
    have hdiff : η t = η t₁ + ∫ s in t₁..t, (v s).1 := by
      rw [hrep1 t ⟨ht₀t₁.trans ht.1, ht.2⟩, hrep1 t₁ ⟨ht₀t₁, hT.le⟩, ← hadj, add_assoc]
    have hae_eq : ∀ᵐ s ∂volume, s ∈ Set.uIoc t₁ t →
        (v s).1 = matCLM (A₀ + B₀ * K) (η s) + (0 : ℝ → EuclideanSpace ℝ (Fin m)) s := by
      have hsub_icc : Set.Icc t₁ t ⊆ Set.Icc t₀ T := Set.Icc_subset_Icc ht₀t₁ ht.2
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp
        (ae_restrict_of_ae_restrict_of_subset hsub_icc hae)] with s hs hsmem
      have hmem_icc : s ∈ Set.Icc t₁ t := Ioc_subset_Icc_self (uIoc_of_le ht.1 ▸ hsmem)
      rcases hs hmem_icc with ⟨u, _, hveq⟩
      have hv1 : (v s).1 = matCLM A₀ (η s) + matCLM B₀ (scalarToEuclid (y s)) := by
        simpa using congrArg Prod.fst hveq
      rw [hv1, hy_eq s hmem_icc.1, ← euclidScalar_def, scalarToEuclid_euclidScalar,
        ← matCLM_mul_apply, matCLM_add, add_apply, Pi.zero_apply, add_zero]
    rw [hdiff, intervalIntegral.integral_congr_ae hae_eq]
  have hCLM : (matCLM (A₀ + B₀ * K)).IsHurwitzStable :=
    (Matrix.isHurwitzStable_toEuclideanCLM_iff (A₀ + B₀ * K)).mpr hH
  obtain ⟨Kexp, α, hKexp, hα, hiss⟩ := ODE.exists_iss_bound_Ici_of_isHurwitzStable hCLM
  let M : ℝ := Kexp * (‖η t₁‖ + 1)
  have hM : 0 < M := by positivity
  have hη_bound : ∀ t ≥ t₁, ‖η t‖ ≤ M * Real.exp (-α * (t - t₁)) := fun t ht ↦ by
    have h1 := hiss η 0 t₁ 0 hlin le_rfl (ae_of_all _ fun _ ↦ by simp) t ht
    simp only [mul_zero, add_zero] at h1
    have h2 : Kexp * Real.exp (-α * (t - t₁)) * ‖η t₁‖ ≤ M * Real.exp (-α * (t - t₁)) := by
      have hexp_nn : 0 ≤ Real.exp (-α * (t - t₁)) := (Real.exp_pos _).le
      have hle_M : Kexp * ‖η t₁‖ ≤ M := by
        dsimp only [M]
        nlinarith [hKexp.le]
      calc Kexp * Real.exp (-α * (t - t₁)) * ‖η t₁‖
          = (Kexp * ‖η t₁‖) * Real.exp (-α * (t - t₁)) := by ring
        _ ≤ M * Real.exp (-α * (t - t₁)) := mul_le_mul_of_nonneg_right hle_M hexp_nn
    exact h1.trans h2
  have hy_bound : ∀ t ≥ t₁, |y t| ≤ ‖K‖ * (M * Real.exp (-α * (t - t₁))) := fun t ht ↦ by
    rw [hy_eq t ht]
    exact (abs_rowMul_le K (η t)).trans (mul_le_mul_of_nonneg_left (hη_bound t ht) (norm_nonneg K))
  have hη_tend : Tendsto η atTop (𝓝 0) :=
    ODE.tendsto_zero_of_isLinearCaratheodorySolFrom_of_ae_vanishing hCLM hlin
      fun ε hε ↦ ⟨t₁, le_rfl, ae_of_all _ fun _ ↦ by simp [hε.le]⟩
  have hy_tend : Tendsto y atTop (𝓝 0) := by
    have hCLM_tend : Tendsto (fun t ↦ (matCLM K (η t)) 0) atTop (𝓝 0) := by
      have h0 : (matCLM K (0 : EuclideanSpace ℝ (Fin m))) 0 = 0 := by simp
      rw [← h0]
      exact (euclidScalarCLM.comp (matCLM K)).continuous.continuousAt.tendsto.comp hη_tend
    exact hCLM_tend.congr' ((eventually_ge_atTop t₁).mono fun t ht ↦ (hy_eq t ht).symm)
  exact ⟨⟨M, hM, α, hα, fun t ht ↦ ⟨hη_bound t ht, hy_bound t ht⟩⟩, hη_tend, hy_tend⟩

end ClosedLoopFilippov

/-! ### Section 5: Benchmark State-Feedback Gain and Non-Vacuity Witness -/

section Section5Witness

/-- Benchmark state-feedback gain `K = [3]`. -/
def section5StateFeedbackGain : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 3

/-- Definitional unfolding of `section5StateFeedbackGain`. -/
theorem section5StateFeedbackGain_def :
    section5StateFeedbackGain = Matrix.of fun (_ _ : Fin 1) ↦ (3 : ℝ) := by
  unfold section5StateFeedbackGain; rfl

/-- Entrywise evaluation of `section5StateFeedbackGain`. -/
@[simp, grind =]
theorem section5StateFeedbackGain_apply (i j : Fin 1) :
    section5StateFeedbackGain i j = 3 := by
  unfold section5StateFeedbackGain; rfl

/-- Active Hurwitz witness for the benchmark sliding-surface dynamics: with `A₀ = [1]`,
`B₀ = [-1]`, and `K = [3]`, the closed-loop matrix `section5A₀ + section5B₀ * K = [-2]` is
Hurwitz stable. -/
theorem section5StateFeedbackGain_isHurwitzStable :
    Matrix.IsHurwitzStable
      (section5A₀ + section5B₀ * Matrix.of fun (_ _ : Fin 1) ↦ (3 : ℝ)) := by
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
  intro z v hv hmv
  have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (funext fun i ↦ by fin_cases i; exact h0)
  have hrow := congrFun hmv 0
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.map_apply,
    Complex.coe_algebraMap, Pi.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.mul_apply,
    section5A₀_apply, section5B₀_apply, Matrix.of_apply] at hrow
  push_cast at hrow
  have hz : z = (-2 : ℂ) := mul_right_cancel₀ hv0 (by linear_combination -hrow)
  rw [hz]; norm_num

/-- Joint closed-loop non-vacuity witness on the benchmark plant (`A₀ = [1]`, `B₀ = [-1]`,
`A₁ = [2]`, `B₁ = 3 / 2`, `k_p = 1`, `d(t) = 2 sin(10 t)`, `K = [3]`) starting from `η₀ = [3]`,
`y₀ = 3` at `t₀ = 0`: there exist a modulation function `ρ` satisfying `IsStateFeedbackModulation`
and a global Filippov solution `(η, y)` that reaches the sliding surface `s = 0` for all
`t ≥ 6` and converges exponentially to `(0, 0)`. -/
theorem section5StateFeedback_nonvacuity :
    ∃ ρ : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ → ℝ,
      IsStateFeedbackModulation section5A₀ section5B₀ section5A₁ section5StateFeedbackGain
        section5B₁ 1 1 section5Disturbance ρ ∧
      ∃ (η : ℝ → EuclideanSpace ℝ (Fin 1)) (y : ℝ → ℝ),
        η 0 = scalarToEuclid 3 ∧ y 0 = 3 ∧
        IsStateFeedbackFilippovSol section5A₀ section5B₀ section5A₁ section5StateFeedbackGain
          section5B₁ section5Kp ρ section5Disturbance 0 η y ∧
        (∀ t ≥ (6 : ℝ), slidingVar section5StateFeedbackGain (η t) (y t) = 0) ∧
        Filter.Tendsto η Filter.atTop (𝓝 0) ∧
        Filter.Tendsto y Filter.atTop (𝓝 0) := by
  have hd_cont : Continuous section5Disturbance := by
    have hfun : section5Disturbance = fun t ↦ 2 * Real.sin (10 * t) :=
      funext section5Disturbance_def
    rw [hfun]; fun_prop
  have hd_meas : ∀ T > (0 : ℝ),
      AEStronglyMeasurable section5Disturbance (volume.restrict (Set.Icc 0 T)) :=
    fun _ _ ↦ hd_cont.aestronglyMeasurable
  have hd_bdd : IsUniformlyBoundedFrom 0 section5Disturbance :=
    (section5Plant_satisfies_assumptions 0).2.1
  have hkp : (1 : ℝ) ≤ |section5Kp| := by simp [section5Kp_def]
  obtain ⟨ρ, hρ, η, y, hη0, hy0, hsol⟩ := exists_isStateFeedbackFilippovSol
    section5A₀ section5B₀ section5A₁ section5StateFeedbackGain (B₁ := section5B₁)
    (k_p := section5Kp) zero_lt_one hkp zero_le_one hd_meas hd_bdd (scalarToEuclid 3) 3
  have hs0 : 0 + |slidingVar section5StateFeedbackGain (scalarToEuclid 3) 3| /
      (|section5Kp| * 1) = 6 := by
    simp only [slidingVar_apply, matCLM_apply, Fin.sum_univ_one, section5StateFeedbackGain_apply,
      scalarToEuclid_apply, section5Kp_def, abs_one, mul_one, div_one, zero_add]
    norm_num
  have hreach := stateFeedback_finite_time_reaching section5StateFeedbackGain
    zero_lt_one hkp zero_lt_one hρ hsol hη0 hy0
  rw [hs0] at hreach
  have hH : Matrix.IsHurwitzStable (section5A₀ + section5B₀ * section5StateFeedbackGain) := by
    simpa only [section5StateFeedbackGain_def] using section5StateFeedbackGain_isHurwitzStable
  obtain ⟨_, hη_tend, hy_tend⟩ := stateFeedback_exponential_stabilization
    section5StateFeedbackGain hH zero_lt_one hkp zero_lt_one hρ hsol hη0 hy0
  exact ⟨ρ, hρ, η, y, hη0, hy0, hsol, hreach, hη_tend, hy_tend⟩

end Section5Witness

end Papers.arxiv_2608_15468

