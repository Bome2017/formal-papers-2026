module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Medvedev and Anton V.
   Proskurnikov, "Output Corridor Impulsive Control of First-order Continuous System with
   Non-local Attractivity Analysis", arXiv:2604.01959v1 (2026-04-02),
   https://arxiv.org/abs/2604.01959v1. Copyright (c) 2026 Alexander Medvedev and Anton V.
   Proskurnikov, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (Section 5 of CC BY 4.0; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Topology.EMetricSpace.Lipschitz

/-!
# Scalar Impulsive Feedback Plant, Return Map, and Hybrid Closed-Loop Solutions

Foundational definitions and calculus properties for the single-compartment scalar kinetic plant
$\dot{x}(t) = a x(t)$ under state-dependent pulse-modulated feedback with frequency modulation
function $\Phi : \mathbb{R} \to \mathbb{R}$ and amplitude modulation function
$F : \mathbb{R} \to \mathbb{R}$.

## Main declarations

* `ImpulsiveCorridor.openLoopSol`: open-loop plant trajectory $t \mapsto \mathrm{e}^{a t} x(0)$
  together with positivity, derivative, strict antitonicity, and decay at $+\infty$.
* `ImpulsiveCorridor.returnMap`: discrete pre-impulse return map
  $Q(x) = \mathrm{e}^{a \Phi(x)} (x + F(x))$, together with positivity, nonnegativity,
  continuity, local Lipschitz regularity (`ImpulsiveCorridor.locallyLipschitzOn_returnMap`), and
  interval absolute continuity (`ImpulsiveCorridor.absolutelyContinuousOnInterval_returnMap`).
* `ImpulsiveCorridor.initialPreState`, `ImpulsiveCorridor.preStateSeq`,
  `ImpulsiveCorridor.postStateSeq`, `ImpulsiveCorridor.firingTime`: sampled pre-impulse states
  $x_n = x(t_n^-)$, post-impulse states $x(t_n^+) = x_n + F(x_n)$, and impulse firing instants
  $t_{n+1} = t_n + \Phi(x_n)$, together with fixed-point periodicity, strict monotonicity,
  divergence $t_n \to +\infty$, and unique interval partitioning of $[t_0, \infty)$.
* `ImpulsiveCorridor.closedLoopSol`: piecewise-exponential continuous-time closed-loop trajectory,
  with clean evaluation on $(-\infty, t_0)$ and $[t_n, t_{n+1})$, inter-impulse exponential
  representations, sharp two-sided bounds, derivative formulas, and one-sided limits at impulse
  times.
* `ImpulsiveCorridor.IsImpulsiveFeedbackSolution`: genuine hybrid ordinary differential equation
  and jump-feedback predicate, paired with existence
  (`ImpulsiveCorridor.isImpulsiveFeedbackSolution_closedLoopSol`) and uniqueness
  (`ImpulsiveCorridor.IsImpulsiveFeedbackSolution.eq_closedLoopSol`).

## Source correspondence

* `root.tex`, Section II (`\label{sec.igo}`, lines 123–162):
  - Open-loop kinetic model `\eqref{eq:1}` (line 127): `openLoopSol`, `hasDerivAt_openLoopSol`,
    `openLoopSol_pos`, `strictAnti_openLoopSol`, `tendsto_openLoopSol_atTop_zero`.
  - Pulse-modulated feedback law `\eqref{eq:2}` (lines 130–135) and initial interval $(0, t_0)$
    (line 150): `initialPreState`, `preStateSeq`, `postStateSeq`, `firingTime`, `closedLoopSol`,
    `IsImpulsiveFeedbackSolution`, `isImpulsiveFeedbackSolution_closedLoopSol`,
    `IsImpulsiveFeedbackSolution.eq_closedLoopSol`.
  - Local Lipschitz and absolute continuity regularity (line 146):
    `locallyLipschitzOn_returnMap`, `continuousOn_returnMap`,
    `absolutelyContinuousOnInterval_returnMap`.
* `root.tex`, Section III (lines 163–223):
  - Inter-impulse formula and two-sided bounds `\eqref{eq:x-via-xn}` (lines 168–172):
    `closedLoopSol_eq_exp_mul_succ_preState`, `preStateSeq_succ_lt_closedLoopSol`,
    `closedLoopSol_lt_exp_neg_mul_succ_preState`, `strictAntiOn_closedLoopSol_Ico`.
  - Divergence of firing times $t_n \to \infty$ (line 188): `tendsto_firingTime_atTop`,
    `existsUnique_mem_Ico_firingTime`.
  - Discrete recursion `\eqref{eq:discrete}` and return map `\eqref{eq:Q}` (lines 195–215):
    `returnMap`, `preStateSeq_succ`, `preStateSeq_eq_of_fixedPt`,
    `firingTime_eq_add_mul_of_fixedPt`.
-/

public section

open Filter Set
open scoped Topology NNReal

namespace Papers.arxiv_2604_01959.ImpulsiveCorridor

/-! ### 1. Open-loop single-compartment kinetic plant -/

/-- Open-loop trajectory $t \mapsto \mathrm{e}^{a t} x_{\mathrm{init}}$ of the scalar linear
compartmental plant $\dot{x}(t) = a x(t)$ starting at $x(0) = x_{\mathrm{init}}$. -/
noncomputable def openLoopSol (a x_init t : ℝ) : ℝ :=
  Real.exp (a * t) * x_init

/-- Definitional unfolding of `openLoopSol`. -/
theorem openLoopSol_def (a x_init t : ℝ) :
    openLoopSol a x_init t = Real.exp (a * t) * x_init :=
  (rfl)

@[simp, grind =]
theorem openLoopSol_zero (a x_init : ℝ) :
    openLoopSol a x_init 0 = x_init := by
  simp [openLoopSol]

/-- If the initial state $x_{\mathrm{init}}$ is positive, the open-loop plant state remains
strictly positive at all times $t$. -/
theorem openLoopSol_pos {a x_init : ℝ} (hx : 0 < x_init) (t : ℝ) :
    0 < openLoopSol a x_init t :=
  mul_pos (Real.exp_pos _) hx

/-- The open-loop trajectory satisfies $\frac{\mathrm{d}}{\mathrm{d}t} x(t) = a x(t)$ at every
time $t \in \mathbb{R}$. -/
theorem hasDerivAt_openLoopSol (a x_init t : ℝ) :
    HasDerivAt (openLoopSol a x_init) (a * openLoopSol a x_init t) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ a * s) a t := by
    simpa [mul_one] using (hasDerivAt_id t).const_mul a
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (a * s)) (Real.exp (a * t) * a) t :=
    hlin.exp
  have hmul : HasDerivAt (openLoopSol a x_init) ((Real.exp (a * t) * a) * x_init) t :=
    hexp.mul_const x_init
  convert hmul using 1
  simp [openLoopSol, mul_assoc, mul_left_comm]

@[simp, grind =]
theorem deriv_openLoopSol (a x_init t : ℝ) :
    deriv (openLoopSol a x_init) t = a * openLoopSol a x_init t :=
  (hasDerivAt_openLoopSol a x_init t).deriv

/-- For a Hurwitz-stable rate $a < 0$ and positive initial condition $x_{\mathrm{init}} > 0$,
`openLoopSol a x_init` is strictly decreasing on $\mathbb{R}$. -/
theorem strictAnti_openLoopSol {a x_init : ℝ} (ha : a < 0) (hx : 0 < x_init) :
    StrictAnti (openLoopSol a x_init) := by
  intro t₁ t₂ ht
  dsimp [openLoopSol]
  exact mul_lt_mul_of_pos_right
    (Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left ht ha)) hx

/-- For a Hurwitz-stable rate $a < 0$, the open-loop trajectory converges to $0$ as
$t \to +\infty$. -/
theorem tendsto_openLoopSol_atTop_zero {a : ℝ} (ha : a < 0) (x_init : ℝ) :
    Tendsto (openLoopSol a x_init) atTop (𝓝 0) := by
  unfold openLoopSol
  have hlin : Tendsto (fun t : ℝ ↦ a * t) atTop atBot :=
    Filter.tendsto_id.const_mul_atTop_of_neg ha
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (a * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hlin
  simpa only [zero_mul] using hexp.mul_const x_init

/-! ### 2. Return map, sampled pre- and post-impulse sequences, and firing times -/

/-- Discrete pre-impulse return map $Q(x) = \mathrm{e}^{a \Phi(x)} (x + F(x))$ governing the
sampled sequence $x_{n+1} = Q(x_n)$ under pulse-modulated feedback. -/
noncomputable def returnMap (a : ℝ) (Φ F : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.exp (a * Φ x) * (x + F x)

/-- Definitional unfolding of `returnMap`. -/
theorem returnMap_def (a : ℝ) (Φ F : ℝ → ℝ) (x : ℝ) :
    returnMap a Φ F x = Real.exp (a * Φ x) * (x + F x) :=
  (rfl)

/-- `returnMap` is strictly positive at any $x \ge 0$ where $F(x) > 0$. -/
theorem returnMap_pos {a : ℝ} {Φ F : ℝ → ℝ} {x : ℝ} (hx : 0 ≤ x) (hF : 0 < F x) :
    0 < returnMap a Φ F x :=
  mul_pos (Real.exp_pos _) (add_pos_of_nonneg_of_pos hx hF)

/-- `returnMap` is nonnegative at any $x \ge 0$ where $F(x) \ge 0$. -/
theorem returnMap_nonneg {a : ℝ} {Φ F : ℝ → ℝ} {x : ℝ} (hx : 0 ≤ x) (hF : 0 ≤ F x) :
    0 ≤ returnMap a Φ F x :=
  mul_nonneg (Real.exp_pos _).le (add_nonneg hx hF)

/-- Pre-impulse plant state $x(t_0^-) = \mathrm{e}^{a t_0} x_{\mathrm{init}}$ immediately before
the first impulse at time $t_0$. -/
noncomputable def initialPreState (a x_init t₀ : ℝ) : ℝ :=
  Real.exp (a * t₀) * x_init

/-- Definitional unfolding of `initialPreState`. -/
theorem initialPreState_def (a x_init t₀ : ℝ) :
    initialPreState a x_init t₀ = Real.exp (a * t₀) * x_init :=
  (rfl)

@[simp, grind =]
theorem initialPreState_zero_right (a x_init : ℝ) :
    initialPreState a x_init 0 = x_init := by
  simp [initialPreState]

/-- `initialPreState` coincides with the open-loop trajectory evaluated at $t_0$. -/
theorem initialPreState_eq_openLoopSol (a x_init t₀ : ℝ) :
    initialPreState a x_init t₀ = openLoopSol a x_init t₀ :=
  (rfl)

/-- If $x_{\mathrm{init}} > 0$, then `initialPreState a x_init t₀ > 0`. -/
theorem initialPreState_pos {a x_init : ℝ} (hx : 0 < x_init) (t₀ : ℝ) :
    0 < initialPreState a x_init t₀ :=
  mul_pos (Real.exp_pos _) hx

/-- If $x_{\mathrm{init}} \ge 0$, then `initialPreState a x_init t₀ ≥ 0`. -/
theorem initialPreState_nonneg {a x_init : ℝ} (hx : 0 ≤ x_init) (t₀ : ℝ) :
    0 ≤ initialPreState a x_init t₀ :=
  mul_nonneg (Real.exp_pos _).le hx

/-- Sampled pre-impulse state sequence $x_n = Q^n(x_0)$ generated by iterating `returnMap`. -/
noncomputable def preStateSeq (a : ℝ) (Φ F : ℝ → ℝ) (x₀ : ℝ) (n : ℕ) : ℝ :=
  (returnMap a Φ F)^[n] x₀

/-- Definitional unfolding of `preStateSeq`. -/
theorem preStateSeq_def (a : ℝ) (Φ F : ℝ → ℝ) (x₀ : ℝ) (n : ℕ) :
    preStateSeq a Φ F x₀ n = (returnMap a Φ F)^[n] x₀ :=
  (rfl)

@[simp, grind =]
theorem preStateSeq_zero (a : ℝ) (Φ F : ℝ → ℝ) (x₀ : ℝ) :
    preStateSeq a Φ F x₀ 0 = x₀ :=
  (rfl)

@[simp, grind =]
theorem preStateSeq_succ (a : ℝ) (Φ F : ℝ → ℝ) (x₀ : ℝ) (n : ℕ) :
    preStateSeq a Φ F x₀ (n + 1) = returnMap a Φ F (preStateSeq a Φ F x₀ n) :=
  Function.iterate_succ_apply' (returnMap a Φ F) n x₀

/-- Under positive impulse amplitudes on $[0, \infty)$ and $x_0 > 0$, every pre-impulse state
$x_n$ is strictly positive. -/
theorem preStateSeq_pos {a : ℝ} {Φ F : ℝ → ℝ} {x₀ : ℝ}
    (hF : ∀ x ≥ 0, 0 < F x) (hx₀ : 0 < x₀) :
    ∀ n, 0 < preStateSeq a Φ F x₀ n
  | 0 => hx₀
  | n + 1 => by
      rw [preStateSeq_succ]
      have hn : 0 < preStateSeq a Φ F x₀ n := preStateSeq_pos hF hx₀ n
      exact returnMap_pos hn.le (hF _ hn.le)

/-- Under positive impulse amplitudes on $[0, \infty)$ and $x_0 \ge 0$, every pre-impulse state
$x_n$ is nonnegative. -/
theorem preStateSeq_nonneg {a : ℝ} {Φ F : ℝ → ℝ} {x₀ : ℝ}
    (hF : ∀ x ≥ 0, 0 < F x) (hx₀ : 0 ≤ x₀) :
    ∀ n, 0 ≤ preStateSeq a Φ F x₀ n
  | 0 => hx₀
  | n + 1 => by
      rw [preStateSeq_succ]
      have hn : 0 ≤ preStateSeq a Φ F x₀ n := preStateSeq_nonneg hF hx₀ n
      exact (returnMap_pos hn (hF _ hn)).le

/-- Under positive impulse amplitudes on $[0, \infty)$ and $x_0 \ge 0$, every post-initial
sampled pre-impulse state $x_{n+1}$ is strictly positive. -/
theorem preStateSeq_succ_pos {a : ℝ} {Φ F : ℝ → ℝ} {x₀ : ℝ}
    (hF : ∀ x ≥ 0, 0 < F x) (hx₀ : 0 ≤ x₀) (n : ℕ) :
    0 < preStateSeq a Φ F x₀ (n + 1) := by
  rw [preStateSeq_succ]
  have hn : 0 ≤ preStateSeq a Φ F x₀ n := preStateSeq_nonneg hF hx₀ n
  exact returnMap_pos hn (hF _ hn)

/-- Starting at a fixed point $x_*$ of `returnMap` yields the constant pre-impulse sequence
$x_n = x_*$. -/
theorem preStateSeq_eq_of_fixedPt {a : ℝ} {Φ F : ℝ → ℝ} {xStar : ℝ}
    (hfp : returnMap a Φ F xStar = xStar) :
    ∀ n, preStateSeq a Φ F xStar n = xStar
  | 0 => rfl
  | n + 1 => by rw [preStateSeq_succ, preStateSeq_eq_of_fixedPt hfp n, hfp]

/-- Sampled post-impulse state sequence $x(t_n^+) = x_n + F(x_n)$. -/
noncomputable def postStateSeq (a : ℝ) (Φ F : ℝ → ℝ) (x₀ : ℝ) (n : ℕ) : ℝ :=
  preStateSeq a Φ F x₀ n + F (preStateSeq a Φ F x₀ n)

/-- Definitional unfolding of `postStateSeq`. -/
theorem postStateSeq_def (a : ℝ) (Φ F : ℝ → ℝ) (x₀ : ℝ) (n : ℕ) :
    postStateSeq a Φ F x₀ n = preStateSeq a Φ F x₀ n + F (preStateSeq a Φ F x₀ n) :=
  (rfl)

/-- Under positive impulse amplitudes on $[0, \infty)$ and $x_0 \ge 0$, every post-impulse state
$x(t_n^+)$ is strictly positive. -/
theorem postStateSeq_pos {a : ℝ} {Φ F : ℝ → ℝ} {x₀ : ℝ}
    (hF : ∀ x ≥ 0, 0 < F x) (hx₀ : 0 ≤ x₀) (n : ℕ) :
    0 < postStateSeq a Φ F x₀ n := by
  have hn : 0 ≤ preStateSeq a Φ F x₀ n := preStateSeq_nonneg hF hx₀ n
  exact add_pos_of_nonneg_of_pos hn (hF _ hn)

/-- Relation $x_{n+1} = \mathrm{e}^{a \Phi(x_n)} x(t_n^+)$ connecting consecutive pre- and
post-impulse states. -/
theorem preStateSeq_succ_eq_exp_mul_postStateSeq (a : ℝ) (Φ F : ℝ → ℝ) (x₀ : ℝ) (n : ℕ) :
    preStateSeq a Φ F x₀ (n + 1) =
      Real.exp (a * Φ (preStateSeq a Φ F x₀ n)) * postStateSeq a Φ F x₀ n := by
  rw [preStateSeq_succ, returnMap_def, postStateSeq_def]

/-- Inverse relation $x(t_n^+) = \mathrm{e}^{-a \Phi(x_n)} x_{n+1}$ expressing the $n$-th
post-impulse state in terms of the $(n+1)$-th pre-impulse state. -/
theorem postStateSeq_eq_exp_neg_mul_succ (a : ℝ) (Φ F : ℝ → ℝ) (x₀ : ℝ) (n : ℕ) :
    postStateSeq a Φ F x₀ n =
      Real.exp (-a * Φ (preStateSeq a Φ F x₀ n)) * preStateSeq a Φ F x₀ (n + 1) := by
  rw [preStateSeq_succ_eq_exp_mul_postStateSeq, ← mul_assoc, ← Real.exp_add]
  have hzero : -a * Φ (preStateSeq a Φ F x₀ n) + a * Φ (preStateSeq a Φ F x₀ n) = 0 := by ring
  rw [hzero, Real.exp_zero, one_mul]

/-- Sequence of impulse firing times $t_0, t_1, \dots$ defined recursively by
$t_{n+1} = t_n + \Phi(x_n)$. -/
noncomputable def firingTime (a : ℝ) (Φ F : ℝ → ℝ) (t₀ x₀ : ℝ) : ℕ → ℝ
  | 0 => t₀
  | n + 1 => firingTime a Φ F t₀ x₀ n + Φ (preStateSeq a Φ F x₀ n)

@[simp, grind =]
theorem firingTime_zero (a : ℝ) (Φ F : ℝ → ℝ) (t₀ x₀ : ℝ) :
    firingTime a Φ F t₀ x₀ 0 = t₀ :=
  (rfl)

@[simp, grind =]
theorem firingTime_succ (a : ℝ) (Φ F : ℝ → ℝ) (t₀ x₀ : ℝ) (n : ℕ) :
    firingTime a Φ F t₀ x₀ (n + 1) =
      firingTime a Φ F t₀ x₀ n + Φ (preStateSeq a Φ F x₀ n) :=
  (rfl)

/-- The $n$-th inter-impulse interval $t_{n+1} - t_n$ equals $\Phi(x_n)$. -/
theorem firingTime_sub_eq (a : ℝ) (Φ F : ℝ → ℝ) (t₀ x₀ : ℝ) (n : ℕ) :
    firingTime a Φ F t₀ x₀ (n + 1) - firingTime a Φ F t₀ x₀ n = Φ (preStateSeq a Φ F x₀ n) := by
  rw [firingTime_succ, add_sub_cancel_left]

/-- At a fixed point $x_*$ of `returnMap`, the firing times are uniformly spaced with period
$\Phi(x_*)$: $t_n = t_0 + n \Phi(x_*)$. -/
theorem firingTime_eq_add_mul_of_fixedPt {a : ℝ} {Φ F : ℝ → ℝ} {t₀ xStar : ℝ}
    (hfp : returnMap a Φ F xStar = xStar) :
    ∀ n : ℕ, firingTime a Φ F t₀ xStar n = t₀ + n * Φ xStar
  | 0 => by simp
  | n + 1 => by
      rw [firingTime_succ, firingTime_eq_add_mul_of_fixedPt hfp n,
        preStateSeq_eq_of_fixedPt hfp n]
      push_cast
      ring

/-- Under positive modulation functions on $[0, \infty)$ and $x_0 \ge 0$, consecutive firing
times satisfy $t_n < t_{n+1}$. -/
theorem firingTime_lt_succ {a : ℝ} {Φ F : ℝ → ℝ} {t₀ x₀ : ℝ}
    (hΦ : ∀ x ≥ 0, 0 < Φ x) (hF : ∀ x ≥ 0, 0 < F x) (hx₀ : 0 ≤ x₀) (n : ℕ) :
    firingTime a Φ F t₀ x₀ n < firingTime a Φ F t₀ x₀ (n + 1) := by
  rw [firingTime_succ, lt_add_iff_pos_right]
  exact hΦ _ (preStateSeq_nonneg hF hx₀ n)

/-- Under positive modulation functions on $[0, \infty)$ and $x_0 \ge 0$, `firingTime` is
strictly increasing. -/
theorem strictMono_firingTime {a : ℝ} {Φ F : ℝ → ℝ} {t₀ x₀ : ℝ}
    (hΦ : ∀ x ≥ 0, 0 < Φ x) (hF : ∀ x ≥ 0, 0 < F x) (hx₀ : 0 ≤ x₀) :
    StrictMono (firingTime a Φ F t₀ x₀) :=
  strictMono_nat_of_lt_succ (firingTime_lt_succ hΦ hF hx₀)

/-- Lower linear growth bound $t_0 + n \Phi_1 \le t_n$ when $\Phi(x) \ge \Phi_1$ on
$[0, \infty)$. -/
theorem firingTime_ge_add_mul {a : ℝ} {Φ F : ℝ → ℝ} {t₀ x₀ Φ₁ : ℝ}
    (hΦ : ∀ x ≥ 0, Φ₁ ≤ Φ x) (hF : ∀ x ≥ 0, 0 < F x) (hx₀ : 0 ≤ x₀) :
    ∀ n : ℕ, t₀ + n * Φ₁ ≤ firingTime a Φ F t₀ x₀ n
  | 0 => by simp
  | n + 1 => by
      rw [firingTime_succ]
      have hrec := firingTime_ge_add_mul (a := a) (t₀ := t₀) hΦ hF hx₀ n
      have hstep := hΦ _ (preStateSeq_nonneg (a := a) (Φ := Φ) hF hx₀ n)
      push_cast
      linarith

/-- When $\Phi$ is bounded below by $\Phi_1 > 0$ on $[0, \infty)$, the firing times diverge to
$+\infty$ (absence of Zeno behavior). -/
theorem tendsto_firingTime_atTop {a : ℝ} {Φ F : ℝ → ℝ} {t₀ x₀ Φ₁ : ℝ}
    (hΦ₁ : 0 < Φ₁) (hΦ : ∀ x ≥ 0, Φ₁ ≤ Φ x) (hF : ∀ x ≥ 0, 0 < F x) (hx₀ : 0 ≤ x₀) :
    Tendsto (firingTime a Φ F t₀ x₀) atTop atTop := by
  refine tendsto_atTop_mono (firingTime_ge_add_mul hΦ hF hx₀) ?_
  exact tendsto_atTop_add_const_left atTop t₀
    (tendsto_natCast_atTop_atTop.atTop_mul_const hΦ₁)

/-- General partitioning lemma for a strictly increasing divergent sequence: every $t \ge s_0$
belongs to a unique half-open interval $[s_n, s_{n+1})$. -/
private lemma existsUnique_mem_Ico_of_strictMono_tendsto {s : ℕ → ℝ} {t : ℝ}
    (hmono : StrictMono s) (htend : Tendsto s atTop atTop) (ht : s 0 ≤ t) :
    ∃! n : ℕ, t ∈ Set.Ico (s n) (s (n + 1)) := by
  classical
  have hex : ∃ n : ℕ, t < s (n + 1) := by
    obtain ⟨N, hN⟩ := (tendsto_atTop.mp htend (t + 1)).exists
    refine ⟨N, ?_⟩
    have hlt : s N < s (N + 1) := hmono (Nat.lt_succ_self N)
    linarith
  let n := Nat.find hex
  have hn_lt : t < s (n + 1) := Nat.find_spec hex
  have hn_ge : s n ≤ t := by
    cases h : n with
    | zero => exact ht
    | succ m =>
      have hm_lt : m < Nat.find hex := by
        change m < n
        rw [h]
        exact Nat.lt_succ_self m
      exact not_lt.mp (Nat.find_min hex hm_lt)
  refine ⟨n, ⟨hn_ge, hn_lt⟩, fun k hk ↦ ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : s (k + 1) ≤ s n := hmono.monotone (Nat.succ_le_of_lt hlt)
    linarith [hk.2]
  · have hle : s (n + 1) ≤ s k := hmono.monotone (Nat.succ_le_of_lt hgt)
    linarith [hk.1]

/-- Under $\Phi(x) \ge \Phi_1 > 0$ and $F(x) > 0$ on $[0, \infty)$ with $x_0 \ge 0$, every time
$t \ge t_0$ lies in a unique inter-impulse interval $[t_n, t_{n+1})$. -/
theorem existsUnique_mem_Ico_firingTime {a : ℝ} {Φ F : ℝ → ℝ} {t₀ x₀ Φ₁ t : ℝ}
    (hΦ₁ : 0 < Φ₁) (hΦ : ∀ x ≥ 0, Φ₁ ≤ Φ x) (hF : ∀ x ≥ 0, 0 < F x)
    (hx₀ : 0 ≤ x₀) (ht : t₀ ≤ t) :
    ∃! n : ℕ, t ∈ Set.Ico (firingTime a Φ F t₀ x₀ n) (firingTime a Φ F t₀ x₀ (n + 1)) := by
  have hΦpos : ∀ x ≥ 0, 0 < Φ x := fun x hx ↦ lt_of_lt_of_le hΦ₁ (hΦ x hx)
  exact existsUnique_mem_Ico_of_strictMono_tendsto
    (strictMono_firingTime hΦpos hF hx₀)
    (tendsto_firingTime_atTop hΦ₁ hΦ hF hx₀)
    (by simpa using ht)

/-! ### 3. Continuous-time closed-loop trajectory and hybrid ODE characterization -/

/-- Piecewise-exponential continuous-time trajectory $x(t)$ of the closed-loop impulsive feedback
system: on $(-\infty, t_0)$ it follows the open-loop evolution $\mathrm{e}^{a t} x_{\mathrm{init}}$,
and on $[t_n, t_{n+1})$ it follows $\mathrm{e}^{a(t - t_n)} x(t_n^+)$ (using right-continuous
values $x(t_n) = x(t_n^+)$ at impulse instants). -/
noncomputable def closedLoopSol (a : ℝ) (Φ F : ℝ → ℝ) (x_init t₀ t : ℝ) : ℝ := by
  classical
  exact
    let x₀ := initialPreState a x_init t₀
    if t < t₀ then openLoopSol a x_init t
    else if h : ∃ n, t < firingTime a Φ F t₀ x₀ (n + 1) then
      let n := Nat.find h
      Real.exp (a * (t - firingTime a Φ F t₀ x₀ n)) * postStateSeq a Φ F x₀ n
    else 0

/-- Before the first impulse time $t_0$, `closedLoopSol` coincides with `openLoopSol`. -/
theorem closedLoopSol_of_lt_initTime {a : ℝ} {Φ F : ℝ → ℝ} {x_init t₀ t : ℝ}
    (ht : t < t₀) :
    closedLoopSol a Φ F x_init t₀ t = openLoopSol a x_init t := by
  dsimp [closedLoopSol]
  split_ifs
  rfl

/-- On the $n$-th inter-impulse interval $[t_n, t_{n+1})$ (when `firingTime` is strictly
monotone), `closedLoopSol` evaluates to $\mathrm{e}^{a(t - t_n)} x(t_n^+)$. -/
theorem closedLoopSol_of_mem_Ico {a : ℝ} {Φ F : ℝ → ℝ} {x_init t₀ t : ℝ} {n : ℕ}
    (hmono : StrictMono (firingTime a Φ F t₀ (initialPreState a x_init t₀)))
    (ht : t ∈ Set.Ico (firingTime a Φ F t₀ (initialPreState a x_init t₀) n)
      (firingTime a Φ F t₀ (initialPreState a x_init t₀) (n + 1))) :
    closedLoopSol a Φ F x_init t₀ t =
      Real.exp (a * (t - firingTime a Φ F t₀ (initialPreState a x_init t₀) n)) *
        postStateSeq a Φ F (initialPreState a x_init t₀) n := by
  classical
  set x₀ := initialPreState a x_init t₀
  have ht₀_le : t₀ ≤ t := by
    have h0n : firingTime a Φ F t₀ x₀ 0 ≤ firingTime a Φ F t₀ x₀ n :=
      hmono.monotone (Nat.zero_le n)
    rw [firingTime_zero] at h0n
    exact h0n.trans ht.1
  have hnot_lt : ¬ t < t₀ := not_lt.mpr ht₀_le
  have hex : ∃ k, t < firingTime a Φ F t₀ x₀ (k + 1) := ⟨n, ht.2⟩
  dsimp [closedLoopSol]
  split_ifs
  have hfind : Nat.find hex = n := by
    refine (Nat.find_eq_iff hex).mpr ⟨ht.2, fun k hk hlt' ↦ ?_⟩
    have hle : firingTime a Φ F t₀ x₀ (k + 1) ≤ firingTime a Φ F t₀ x₀ n :=
      hmono.monotone (Nat.succ_le_of_lt hk)
    linarith [ht.1]
  rw [hfind]

/-- At the $n$-th firing instant $t_n$, `closedLoopSol` takes the post-impulse value $x(t_n^+)$. -/
theorem closedLoopSol_firingTime {a : ℝ} {Φ F : ℝ → ℝ} {x_init t₀ : ℝ}
    (hmono : StrictMono (firingTime a Φ F t₀ (initialPreState a x_init t₀))) (n : ℕ) :
    closedLoopSol a Φ F x_init t₀ (firingTime a Φ F t₀ (initialPreState a x_init t₀) n) =
      postStateSeq a Φ F (initialPreState a x_init t₀) n := by
  have hmem : firingTime a Φ F t₀ (initialPreState a x_init t₀) n ∈
      Set.Ico (firingTime a Φ F t₀ (initialPreState a x_init t₀) n)
        (firingTime a Φ F t₀ (initialPreState a x_init t₀) (n + 1)) :=
    ⟨le_rfl, hmono (Nat.lt_succ_self n)⟩
  rw [closedLoopSol_of_mem_Ico hmono hmem, sub_self, mul_zero, Real.exp_zero, one_mul]

/-- Representation $x(t) = \mathrm{e}^{a(t - t_{n+1})} x_{n+1}$ of the closed-loop state on
$[t_n, t_{n+1})$ in terms of the terminal pre-impulse state $x_{n+1}$. -/
theorem closedLoopSol_eq_exp_mul_succ_preState {a : ℝ} {Φ F : ℝ → ℝ} {x_init t₀ t : ℝ} {n : ℕ}
    (hmono : StrictMono (firingTime a Φ F t₀ (initialPreState a x_init t₀)))
    (ht : t ∈ Set.Ico (firingTime a Φ F t₀ (initialPreState a x_init t₀) n)
      (firingTime a Φ F t₀ (initialPreState a x_init t₀) (n + 1))) :
    closedLoopSol a Φ F x_init t₀ t =
      Real.exp (a * (t - firingTime a Φ F t₀ (initialPreState a x_init t₀) (n + 1))) *
        preStateSeq a Φ F (initialPreState a x_init t₀) (n + 1) := by
  set x₀ := initialPreState a x_init t₀
  rw [closedLoopSol_of_mem_Ico hmono ht, postStateSeq_eq_exp_neg_mul_succ, ← mul_assoc,
    ← Real.exp_add]
  congr 2
  rw [firingTime_succ]
  ring

/-- On the half-open inter-impulse interval $[t_n, t_{n+1})$ with $a < 0$ and
$x_{\mathrm{init}} > 0$, the closed-loop state strictly exceeds its terminal pre-impulse value
$x_{n+1}$. -/
theorem preStateSeq_succ_lt_closedLoopSol_of_mem_Ico {a : ℝ} {Φ F : ℝ → ℝ} {x_init t₀ t : ℝ}
    {n : ℕ} (ha : a < 0) (hx : 0 < x_init)
    (hΦ : ∀ x ≥ 0, 0 < Φ x) (hF : ∀ x ≥ 0, 0 < F x)
    (ht : t ∈ Set.Ico (firingTime a Φ F t₀ (initialPreState a x_init t₀) n)
      (firingTime a Φ F t₀ (initialPreState a x_init t₀) (n + 1))) :
    preStateSeq a Φ F (initialPreState a x_init t₀) (n + 1) <
      closedLoopSol a Φ F x_init t₀ t := by
  set x₀ := initialPreState a x_init t₀
  have hx₀ : 0 ≤ x₀ := (initialPreState_pos hx t₀).le
  have hmono := strictMono_firingTime (a := a) (t₀ := t₀) hΦ hF hx₀
  rw [closedLoopSol_eq_exp_mul_succ_preState hmono ht]
  have hxpos : 0 < preStateSeq a Φ F x₀ (n + 1) := preStateSeq_succ_pos hF hx₀ n
  have hsub : t - firingTime a Φ F t₀ x₀ (n + 1) < 0 := sub_neg.mpr ht.2
  have hexp : 1 < Real.exp (a * (t - firingTime a Φ F t₀ x₀ (n + 1))) := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (mul_pos_of_neg_of_neg ha hsub)
  simpa [one_mul] using mul_lt_mul_of_pos_right hexp hxpos

/-- Strict lower inter-impulse bound $x_{n+1} < x(t)$ for $t \in (t_n, t_{n+1})$. -/
theorem preStateSeq_succ_lt_closedLoopSol {a : ℝ} {Φ F : ℝ → ℝ} {x_init t₀ t : ℝ}
    {n : ℕ} (ha : a < 0) (hx : 0 < x_init)
    (hΦ : ∀ x ≥ 0, 0 < Φ x) (hF : ∀ x ≥ 0, 0 < F x)
    (ht : t ∈ Set.Ioo (firingTime a Φ F t₀ (initialPreState a x_init t₀) n)
      (firingTime a Φ F t₀ (initialPreState a x_init t₀) (n + 1))) :
    preStateSeq a Φ F (initialPreState a x_init t₀) (n + 1) <
      closedLoopSol a Φ F x_init t₀ t :=
  preStateSeq_succ_lt_closedLoopSol_of_mem_Ico ha hx hΦ hF ⟨ht.1.le, ht.2⟩

/-- Strict upper inter-impulse bound $x(t) < \mathrm{e}^{-a \Phi(x_n)} x_{n+1}$ for
$t \in (t_n, t_{n+1})$. -/
theorem closedLoopSol_lt_exp_neg_mul_succ_preState {a : ℝ} {Φ F : ℝ → ℝ} {x_init t₀ t : ℝ}
    {n : ℕ} (ha : a < 0) (hx : 0 < x_init)
    (hΦ : ∀ x ≥ 0, 0 < Φ x) (hF : ∀ x ≥ 0, 0 < F x)
    (ht : t ∈ Set.Ioo (firingTime a Φ F t₀ (initialPreState a x_init t₀) n)
      (firingTime a Φ F t₀ (initialPreState a x_init t₀) (n + 1))) :
    closedLoopSol a Φ F x_init t₀ t <
      Real.exp (-a * Φ (preStateSeq a Φ F (initialPreState a x_init t₀) n)) *
        preStateSeq a Φ F (initialPreState a x_init t₀) (n + 1) := by
  set x₀ := initialPreState a x_init t₀
  have hx₀ : 0 ≤ x₀ := (initialPreState_pos hx t₀).le
  have hmono := strictMono_firingTime (a := a) (t₀ := t₀) hΦ hF hx₀
  rw [closedLoopSol_eq_exp_mul_succ_preState hmono ⟨ht.1.le, ht.2⟩]
  have hxpos : 0 < preStateSeq a Φ F x₀ (n + 1) := preStateSeq_succ_pos hF hx₀ n
  refine mul_lt_mul_of_pos_right (Real.exp_lt_exp.mpr ?_) hxpos
  have hdiff : -Φ (preStateSeq a Φ F x₀ n) < t - firingTime a Φ F t₀ x₀ (n + 1) := by
    rw [firingTime_succ]
    linarith [ht.1]
  have hmul := mul_lt_mul_of_neg_left hdiff ha
  simpa [mul_neg, neg_mul] using hmul

/-- On the half-open inter-impulse interval $[t_n, t_{n+1})$ with $a < 0$ and
$x_{\mathrm{init}} > 0$, `closedLoopSol` is bounded above by the initial post-impulse state
$x(t_n^+)$. -/
theorem closedLoopSol_le_postStateSeq_of_mem_Ico {a : ℝ} {Φ F : ℝ → ℝ} {x_init t₀ t : ℝ}
    {n : ℕ} (ha : a < 0) (hx : 0 < x_init)
    (hΦ : ∀ x ≥ 0, 0 < Φ x) (hF : ∀ x ≥ 0, 0 < F x)
    (ht : t ∈ Set.Ico (firingTime a Φ F t₀ (initialPreState a x_init t₀) n)
      (firingTime a Φ F t₀ (initialPreState a x_init t₀) (n + 1))) :
    closedLoopSol a Φ F x_init t₀ t ≤
      postStateSeq a Φ F (initialPreState a x_init t₀) n := by
  set x₀ := initialPreState a x_init t₀
  have hx₀ : 0 ≤ x₀ := (initialPreState_pos hx t₀).le
  have hmono := strictMono_firingTime (a := a) (t₀ := t₀) hΦ hF hx₀
  rw [closedLoopSol_of_mem_Ico hmono ht]
  have hpost : 0 < postStateSeq a Φ F x₀ n := postStateSeq_pos hF hx₀ n
  have hexp : Real.exp (a * (t - firingTime a Φ F t₀ x₀ n)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg ha.le (sub_nonneg.mpr ht.1)
  simpa [one_mul] using mul_le_mul_of_nonneg_right hexp hpost.le

/-- `closedLoopSol` is strictly decreasing on each inter-impulse interval $[t_n, t_{n+1})$. -/
theorem strictAntiOn_closedLoopSol_Ico {a : ℝ} {Φ F : ℝ → ℝ} {x_init t₀ : ℝ}
    (ha : a < 0) (hx : 0 < x_init)
    (hΦ : ∀ x ≥ 0, 0 < Φ x) (hF : ∀ x ≥ 0, 0 < F x) (n : ℕ) :
    StrictAntiOn (closedLoopSol a Φ F x_init t₀)
      (Set.Ico (firingTime a Φ F t₀ (initialPreState a x_init t₀) n)
        (firingTime a Φ F t₀ (initialPreState a x_init t₀) (n + 1))) := by
  set x₀ := initialPreState a x_init t₀
  have hx₀ : 0 ≤ x₀ := (initialPreState_pos hx t₀).le
  have hmono := strictMono_firingTime (a := a) (t₀ := t₀) hΦ hF hx₀
  have hpost : 0 < postStateSeq a Φ F x₀ n := postStateSeq_pos hF hx₀ n
  intro t₁ ht₁ t₂ ht₂ hlt
  rw [closedLoopSol_of_mem_Ico hmono ht₁, closedLoopSol_of_mem_Ico hmono ht₂]
  refine mul_lt_mul_of_pos_right (Real.exp_lt_exp.mpr ?_) hpost
  exact mul_lt_mul_of_neg_left (sub_lt_sub_right hlt _) ha

/-- Under $\Phi(x) \ge \Phi_1 > 0$, $F(x) > 0$ on $[0, \infty)$, and $x_{\mathrm{init}} > 0$,
the closed-loop state $x(t)$ is strictly positive for all $t \in \mathbb{R}$. -/
theorem closedLoopSol_pos {a : ℝ} {Φ F : ℝ → ℝ} {x_init t₀ Φ₁ : ℝ}
    (hΦ₁ : 0 < Φ₁) (hΦ : ∀ x ≥ 0, Φ₁ ≤ Φ x) (hF : ∀ x ≥ 0, 0 < F x) (hx : 0 < x_init)
    (t : ℝ) :
    0 < closedLoopSol a Φ F x_init t₀ t := by
  set x₀ := initialPreState a x_init t₀
  have hx₀ : 0 ≤ x₀ := (initialPreState_pos hx t₀).le
  by_cases ht : t < t₀
  · rw [closedLoopSol_of_lt_initTime ht]
    exact openLoopSol_pos hx t
  · have ht₀ : t₀ ≤ t := not_lt.mp ht
    have hΦpos : ∀ x ≥ 0, 0 < Φ x := fun x hx' ↦ lt_of_lt_of_le hΦ₁ (hΦ x hx')
    have hmono := strictMono_firingTime (a := a) (t₀ := t₀) hΦpos hF hx₀
    obtain ⟨n, hn, -⟩ := existsUnique_mem_Ico_firingTime (a := a) (t₀ := t₀) hΦ₁ hΦ hF hx₀ ht₀
    rw [closedLoopSol_of_mem_Ico hmono hn]
    exact mul_pos (Real.exp_pos _) (postStateSeq_pos hF hx₀ n)

/-- On $(-\infty, t_0)$, `closedLoopSol` satisfies $\dot{x}(t) = a x(t)$. -/
theorem hasDerivAt_closedLoopSol_of_lt_initTime {a : ℝ} {Φ F : ℝ → ℝ} {x_init t₀ t : ℝ}
    (ht : t < t₀) :
    HasDerivAt (closedLoopSol a Φ F x_init t₀) (a * closedLoopSol a Φ F x_init t₀ t) t := by
  have heq : closedLoopSol a Φ F x_init t₀ =ᶠ[𝓝 t] openLoopSol a x_init := by
    filter_upwards [gt_mem_nhds ht] with s hs
    exact closedLoopSol_of_lt_initTime hs
  rw [closedLoopSol_of_lt_initTime ht]
  exact (hasDerivAt_openLoopSol a x_init t).congr_of_eventuallyEq heq

/-- On each open inter-impulse interval $(t_n, t_{n+1})$, `closedLoopSol` satisfies
$\dot{x}(t) = a x(t)$. -/
theorem hasDerivAt_closedLoopSol_of_mem_Ioo {a : ℝ} {Φ F : ℝ → ℝ} {x_init t₀ t : ℝ} {n : ℕ}
    (hmono : StrictMono (firingTime a Φ F t₀ (initialPreState a x_init t₀)))
    (ht : t ∈ Set.Ioo (firingTime a Φ F t₀ (initialPreState a x_init t₀) n)
      (firingTime a Φ F t₀ (initialPreState a x_init t₀) (n + 1))) :
    HasDerivAt (closedLoopSol a Φ F x_init t₀) (a * closedLoopSol a Φ F x_init t₀ t) t := by
  set x₀ := initialPreState a x_init t₀
  set tn := firingTime a Φ F t₀ x₀ n
  set c := postStateSeq a Φ F x₀ n
  let g : ℝ → ℝ := fun s ↦ Real.exp (a * (s - tn)) * c
  have heq : closedLoopSol a Φ F x_init t₀ =ᶠ[𝓝 t] g := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact closedLoopSol_of_mem_Ico hmono ⟨hs.1.le, hs.2⟩
  have hlin : HasDerivAt (fun s : ℝ ↦ a * (s - tn)) a t := by
    simpa [mul_one] using ((hasDerivAt_id t).sub_const tn).const_mul a
  have hg : HasDerivAt g (a * g t) t := by
    convert (hlin.exp).mul_const c using 1
    simp [g, mul_assoc, mul_left_comm]
  have hval : closedLoopSol a Φ F x_init t₀ t = g t :=
    closedLoopSol_of_mem_Ico hmono ⟨ht.1.le, ht.2⟩
  rw [hval]
  exact hg.congr_of_eventuallyEq heq

/-- Left-hand limit $\lim_{t \to t_0^-} x(t) = x_0$ of `closedLoopSol` at the first impulse
time $t_0$. -/
theorem tendsto_closedLoopSol_left_initTime (a : ℝ) (Φ F : ℝ → ℝ) (x_init t₀ : ℝ) :
    Tendsto (closedLoopSol a Φ F x_init t₀) (𝓝[<] t₀) (𝓝 (initialPreState a x_init t₀)) := by
  have heq : closedLoopSol a Φ F x_init t₀ =ᶠ[𝓝[<] t₀] openLoopSol a x_init := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact closedLoopSol_of_lt_initTime hs
  have hcont : Continuous (openLoopSol a x_init) := by
    unfold openLoopSol
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_const
  have htend : Tendsto (openLoopSol a x_init) (𝓝[<] t₀) (𝓝 (initialPreState a x_init t₀)) := by
    rw [initialPreState_eq_openLoopSol]
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact htend.congr' heq.symm

/-- Left-hand limit $\lim_{t \to t_{n+1}^-} x(t) = x_{n+1}$ of `closedLoopSol` at the $(n+1)$-th
firing instant. -/
theorem tendsto_closedLoopSol_left_firingTime_succ {a : ℝ} {Φ F : ℝ → ℝ} {x_init t₀ : ℝ}
    (hmono : StrictMono (firingTime a Φ F t₀ (initialPreState a x_init t₀))) (n : ℕ) :
    Tendsto (closedLoopSol a Φ F x_init t₀)
      (𝓝[<] (firingTime a Φ F t₀ (initialPreState a x_init t₀) (n + 1)))
      (𝓝 (preStateSeq a Φ F (initialPreState a x_init t₀) (n + 1))) := by
  set x₀ := initialPreState a x_init t₀
  set tn1 := firingTime a Φ F t₀ x₀ (n + 1)
  let g : ℝ → ℝ := fun s ↦ Real.exp (a * (s - tn1)) * preStateSeq a Φ F x₀ (n + 1)
  have hlt : firingTime a Φ F t₀ x₀ n < tn1 := hmono (Nat.lt_succ_self n)
  have heq : closedLoopSol a Φ F x_init t₀ =ᶠ[𝓝[<] tn1] g := by
    filter_upwards [Ioo_mem_nhdsLT hlt] with s hs
    exact closedLoopSol_eq_exp_mul_succ_preState hmono ⟨hs.1.le, hs.2⟩
  have hcont : Continuous g :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))).mul
      continuous_const
  have hg_val : g tn1 = preStateSeq a Φ F x₀ (n + 1) := by
    simp [g]
  have htend : Tendsto g (𝓝[<] tn1) (𝓝 (preStateSeq a Φ F x₀ (n + 1))) := by
    rw [← hg_val]
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact htend.congr' heq.symm

/-- Right-hand limit $\lim_{t \to t_n^+} x(t) = x(t_n^+)$ of `closedLoopSol` at the $n$-th
firing instant. -/
theorem tendsto_closedLoopSol_right_firingTime {a : ℝ} {Φ F : ℝ → ℝ} {x_init t₀ : ℝ}
    (hmono : StrictMono (firingTime a Φ F t₀ (initialPreState a x_init t₀))) (n : ℕ) :
    Tendsto (closedLoopSol a Φ F x_init t₀)
      (𝓝[>] (firingTime a Φ F t₀ (initialPreState a x_init t₀) n))
      (𝓝 (postStateSeq a Φ F (initialPreState a x_init t₀) n)) := by
  set x₀ := initialPreState a x_init t₀
  set tn := firingTime a Φ F t₀ x₀ n
  let g : ℝ → ℝ := fun s ↦ Real.exp (a * (s - tn)) * postStateSeq a Φ F x₀ n
  have hlt : tn < firingTime a Φ F t₀ x₀ (n + 1) := hmono (Nat.lt_succ_self n)
  have heq : closedLoopSol a Φ F x_init t₀ =ᶠ[𝓝[>] tn] g := by
    filter_upwards [Ioo_mem_nhdsGT hlt] with s hs
    exact closedLoopSol_of_mem_Ico hmono ⟨hs.1.le, hs.2⟩
  have hcont : Continuous g :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))).mul
      continuous_const
  have hg_val : g tn = postStateSeq a Φ F x₀ n := by
    simp [g]
  have htend : Tendsto g (𝓝[>] tn) (𝓝 (postStateSeq a Φ F x₀ n)) := by
    rw [← hg_val]
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact htend.congr' heq.symm

/-- Genuine hybrid ODE solution predicate for the scalar compartmental plant $\dot{x}(t) = a x(t)$
under state-dependent pulse-modulated feedback on $[0, \infty)$:
* on $(0, t_0)$ (when $t_0 > 0$), $x$ satisfies $\dot{x}(t) = a x(t)$ with
  $x(0) = x_{\mathrm{init}}$ and right-continuity at $0$, and has left-hand limit $x_0^-$ at
  $t_0$ (with $x_0^- = x_{\mathrm{init}}$ when $t_0 = 0$);
* firing instants satisfy $t_0 < t_1 < \dots$ with $t_{n+1} = t_n + \Phi(x_n^-)$ and
  $t_n \to +\infty$;
* at each $t_n$, $x$ jumps to the right-continuous post-impulse value $x_n^- + F(x_n^-)$,
  evolves according to $\dot{x}(t) = a x(t)$ on $(t_n, t_{n+1})$, and approaches $x_{n+1}^-$
  from the left at $t_{n+1}$. -/
structure IsImpulsiveFeedbackSolution (a : ℝ) (Φ F : ℝ → ℝ) (x_init t₀ : ℝ)
    (x : ℝ → ℝ) (tSeq xMinus : ℕ → ℝ) : Prop where
  /-- Open-loop differential equation $\dot{x}(t) = a x(t)$ on $(0, t_0)$. -/
  ode_before : ∀ t ∈ Set.Ioo 0 t₀, HasDerivAt x (a * x t) t
  /-- Initial state and right-hand limit at $t = 0$ when $t_0 > 0$. -/
  init_val : 0 < t₀ → x 0 = x_init ∧ Tendsto x (𝓝[>] 0) (𝓝 x_init)
  /-- Initial impulse time $t_0$. -/
  firing_zero : tSeq 0 = t₀
  /-- Pre-impulse convention $x(0^-) = x_{\mathrm{init}}$ when $t_0 = 0$. -/
  pre_zero_zero : t₀ = 0 → xMinus 0 = x_init
  /-- Left-hand limit $x(t_0^-) = x_0^-$ when $t_0 > 0$. -/
  left_lim_zero : 0 < t₀ → Tendsto x (𝓝[<] t₀) (𝓝 (xMinus 0))
  /-- First-order difference equation $t_{n+1} = t_n + \Phi(x_n^-)$ for firing times. -/
  firing_succ : ∀ n, tSeq (n + 1) = tSeq n + Φ (xMinus n)
  /-- Positivity of inter-impulse intervals $t_n < t_{n+1}$. -/
  firing_lt_succ : ∀ n, tSeq n < tSeq (n + 1)
  /-- Absence of Zeno accumulation: $t_n \to +\infty$. -/
  firing_tendsto : Tendsto tSeq atTop atTop
  /-- Left-hand limit $x(t_{n+1}^-) = x_{n+1}^-$ at the end of the $n$-th inter-impulse interval. -/
  left_lim_succ : ∀ n, Tendsto x (𝓝[<] (tSeq (n + 1))) (𝓝 (xMinus (n + 1)))
  /-- Right-hand limit $x(t_n^+) = x_n^- + F(x_n^-)$ immediately after the $n$-th impulse. -/
  right_lim : ∀ n, Tendsto x (𝓝[>] (tSeq n)) (𝓝 (xMinus n + F (xMinus n)))
  /-- Right-continuous value $x(t_n) = x_n^- + F(x_n^-)$ at each firing time. -/
  right_val : ∀ n, x (tSeq n) = xMinus n + F (xMinus n)
  /-- Continuous-time plant ODE $\dot{x}(t) = a x(t)$ on each open interval $(t_n, t_{n+1})$. -/
  ode_inter : ∀ n, ∀ t ∈ Set.Ioo (tSeq n) (tSeq (n + 1)), HasDerivAt x (a * x t) t

/-- Existence theorem: under $\Phi(x) \ge \Phi_1 > 0$, $F(x) > 0$ on $[0, \infty)$, and
$x_{\mathrm{init}} > 0$, the triple `(closedLoopSol, firingTime, preStateSeq)` is a genuine
hybrid solution satisfying `IsImpulsiveFeedbackSolution`. -/
theorem isImpulsiveFeedbackSolution_closedLoopSol {a : ℝ} {Φ F : ℝ → ℝ}
    {x_init t₀ Φ₁ : ℝ} (hΦ₁ : 0 < Φ₁) (hΦ : ∀ x ≥ 0, Φ₁ ≤ Φ x)
    (hF : ∀ x ≥ 0, 0 < F x) (hx : 0 < x_init) :
    IsImpulsiveFeedbackSolution a Φ F x_init t₀
      (closedLoopSol a Φ F x_init t₀)
      (firingTime a Φ F t₀ (initialPreState a x_init t₀))
      (preStateSeq a Φ F (initialPreState a x_init t₀)) := by
  set x₀ := initialPreState a x_init t₀
  have hx₀ : 0 ≤ x₀ := (initialPreState_pos hx t₀).le
  have hΦpos : ∀ x ≥ 0, 0 < Φ x := fun x hx' ↦ lt_of_lt_of_le hΦ₁ (hΦ x hx')
  have hmono := strictMono_firingTime (a := a) (t₀ := t₀) hΦpos hF hx₀
  refine
    { ode_before := fun t ht ↦ hasDerivAt_closedLoopSol_of_lt_initTime ht.2
      init_val := fun ht₀_pos ↦ ?_
      firing_zero := rfl
      pre_zero_zero := fun ht₀_zero ↦ by simp [x₀, ht₀_zero]
      left_lim_zero := fun _ ↦ tendsto_closedLoopSol_left_initTime a Φ F x_init t₀
      firing_succ := firingTime_succ a Φ F t₀ x₀
      firing_lt_succ := firingTime_lt_succ hΦpos hF hx₀
      firing_tendsto := tendsto_firingTime_atTop hΦ₁ hΦ hF hx₀
      left_lim_succ := tendsto_closedLoopSol_left_firingTime_succ hmono
      right_lim := tendsto_closedLoopSol_right_firingTime hmono
      right_val := closedLoopSol_firingTime hmono
      ode_inter := fun n t ht ↦ hasDerivAt_closedLoopSol_of_mem_Ioo hmono ht }
  refine ⟨?_, ?_⟩
  · rw [closedLoopSol_of_lt_initTime ht₀_pos, openLoopSol_zero]
  · have heq : closedLoopSol a Φ F x_init t₀ =ᶠ[𝓝[>] 0] openLoopSol a x_init := by
      filter_upwards [Ioo_mem_nhdsGT ht₀_pos] with s hs
      exact closedLoopSol_of_lt_initTime hs.2
    have hcont : Continuous (openLoopSol a x_init) := by
      unfold openLoopSol
      exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_const
    have htend : Tendsto (openLoopSol a x_init) (𝓝[>] 0) (𝓝 x_init) := by
      simpa only [openLoopSol_zero] using
        (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    exact htend.congr' heq.symm

/-- Scalar linear ODE uniqueness helper on an open interval $(u, v)$ given a right-hand limit
$c$ at the left endpoint $u$. -/
private lemma eq_exp_mul_of_hasDerivAt_Ioo {a u v c : ℝ} {x : ℝ → ℝ} (huv : u < v)
    (hode : ∀ t ∈ Set.Ioo u v, HasDerivAt x (a * x t) t)
    (hright : Tendsto x (𝓝[>] u) (𝓝 c)) :
    ∀ t ∈ Set.Ioo u v, x t = Real.exp (a * (t - u)) * c := by
  let g : ℝ → ℝ := fun t ↦ Real.exp (-a * (t - u)) * x t
  have hg_deriv : ∀ t ∈ Set.Ioo u v, HasDerivAt g 0 t := by
    intro t ht
    have hlin : HasDerivAt (fun s : ℝ ↦ -a * (s - u)) (-a) t := by
      simpa [mul_one] using ((hasDerivAt_id t).sub_const u).const_mul (-a)
    have hprod := (hlin.exp).mul (hode t ht)
    convert hprod using 1
    ring
  have hg_diff : DifferentiableOn ℝ g (Set.Ioo u v) := fun t ht ↦
    (hg_deriv t ht).differentiableAt.differentiableWithinAt
  have hg_const : ∀ t₁ ∈ Set.Ioo u v, ∀ t₂ ∈ Set.Ioo u v, g t₁ = g t₂ := by
    intro t₁ ht₁ t₂ ht₂
    refine isOpen_Ioo.is_const_of_fderiv_eq_zero isPreconnected_Ioo hg_diff (fun s hs ↦ ?_) ht₁ ht₂
    ext1
    simp [(hg_deriv s hs).deriv]
  have hg_lim : Tendsto g (𝓝[>] u) (𝓝 c) := by
    have hexp_cont : Continuous (fun s : ℝ ↦ Real.exp (-a * (s - u))) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))
    have hexp_lim : Tendsto (fun s : ℝ ↦ Real.exp (-a * (s - u))) (𝓝[>] u) (𝓝 1) := by
      simpa only [sub_self, mul_zero, Real.exp_zero] using
        (hexp_cont.continuousAt (x := u)).tendsto.mono_left nhdsWithin_le_nhds
    simpa [g, one_mul] using hexp_lim.mul hright
  intro t ht
  have hconst_ev : (fun _ : ℝ ↦ g t) =ᶠ[𝓝[>] u] g := by
    filter_upwards [Ioo_mem_nhdsGT huv] with s hs
    exact hg_const t ht s hs
  have hgt_eq : g t = c :=
    tendsto_nhds_unique tendsto_const_nhds (hg_lim.congr' hconst_ev.symm)
  have hmul : Real.exp (a * (t - u)) * g t = x t := by
    dsimp [g]
    rw [← mul_assoc, ← Real.exp_add]
    have hzero : a * (t - u) + -a * (t - u) = 0 := by ring
    rw [hzero, Real.exp_zero, one_mul]
  rw [← hmul, hgt_eq]

/-- Uniqueness theorem: any hybrid trajectory `(x, tSeq, xMinus)` satisfying
`IsImpulsiveFeedbackSolution a Φ F x_init t₀` with $t_0 \ge 0$ has pre-impulse states
`preStateSeq`, firing times `firingTime`, and state trajectory `closedLoopSol` everywhere on
$[0, \infty)$. -/
theorem IsImpulsiveFeedbackSolution.eq_closedLoopSol {a : ℝ} {Φ F : ℝ → ℝ}
    {x_init t₀ : ℝ} {x : ℝ → ℝ} {tSeq xMinus : ℕ → ℝ}
    (hsol : IsImpulsiveFeedbackSolution a Φ F x_init t₀ x tSeq xMinus) (ht₀ : 0 ≤ t₀) :
    xMinus = preStateSeq a Φ F (initialPreState a x_init t₀) ∧
      tSeq = firingTime a Φ F t₀ (initialPreState a x_init t₀) ∧
      ∀ t ≥ 0, x t = closedLoopSol a Φ F x_init t₀ t := by
  set x₀ := initialPreState a x_init t₀
  have hbefore : ∀ t ∈ Set.Ioo 0 t₀, x t = openLoopSol a x_init t := by
    intro t ht
    have ht₀_pos : 0 < t₀ := ht.1.trans ht.2
    have hformula := eq_exp_mul_of_hasDerivAt_Ioo ht₀_pos hsol.ode_before
      (hsol.init_val ht₀_pos).2 t ht
    simpa [openLoopSol] using hformula
  have hx0 : xMinus 0 = x₀ := by
    rcases ht₀.eq_or_lt with rfl | ht₀_pos
    · simpa [x₀] using hsol.pre_zero_zero rfl
    · have heq : x =ᶠ[𝓝[<] t₀] openLoopSol a x_init := by
        filter_upwards [Ioo_mem_nhdsLT ht₀_pos] with s hs
        exact hbefore s hs
      have hcont : Continuous (openLoopSol a x_init) := by
        unfold openLoopSol
        exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_const
      have hlim2 : Tendsto (openLoopSol a x_init) (𝓝[<] t₀) (𝓝 x₀) := by
        rw [show x₀ = openLoopSol a x_init t₀ from rfl]
        exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      exact tendsto_nhds_unique (hsol.left_lim_zero ht₀_pos) (hlim2.congr' heq.symm)
  have hinter : ∀ n, ∀ t ∈ Set.Ioo (tSeq n) (tSeq (n + 1)),
      x t = Real.exp (a * (t - tSeq n)) * (xMinus n + F (xMinus n)) := fun n t ht ↦
    eq_exp_mul_of_hasDerivAt_Ioo (hsol.firing_lt_succ n) (hsol.ode_inter n) (hsol.right_lim n) t ht
  have hx_step : ∀ n, xMinus (n + 1) = returnMap a Φ F (xMinus n) := by
    intro n
    let g : ℝ → ℝ := fun s ↦ Real.exp (a * (s - tSeq n)) * (xMinus n + F (xMinus n))
    have heq : x =ᶠ[𝓝[<] (tSeq (n + 1))] g := by
      filter_upwards [Ioo_mem_nhdsLT (hsol.firing_lt_succ n)] with s hs
      exact hinter n s hs
    have hcont : Continuous g :=
      (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))).mul
        continuous_const
    have hg_lim : Tendsto g (𝓝[<] (tSeq (n + 1))) (𝓝 (g (tSeq (n + 1)))) :=
      hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hg_eq : g (tSeq (n + 1)) = returnMap a Φ F (xMinus n) := by
      dsimp [g, returnMap]
      rw [hsol.firing_succ n, add_sub_cancel_left]
    rw [hg_eq] at hg_lim
    exact tendsto_nhds_unique (hsol.left_lim_succ n) (hg_lim.congr' heq.symm)
  have hxMinus_eq : ∀ n, xMinus n = preStateSeq a Φ F x₀ n := by
    intro n
    induction n with
    | zero => exact hx0
    | succ n ih => rw [hx_step n, ih, preStateSeq_succ]
  have htSeq_eq : ∀ n, tSeq n = firingTime a Φ F t₀ x₀ n := by
    intro n
    induction n with
    | zero => exact hsol.firing_zero
    | succ n ih => rw [hsol.firing_succ n, ih, hxMinus_eq n, firingTime_succ]
  have hmono_tSeq : StrictMono tSeq := strictMono_nat_of_lt_succ hsol.firing_lt_succ
  have hmono : StrictMono (firingTime a Φ F t₀ x₀) := by
    simpa [funext htSeq_eq] using hmono_tSeq
  refine ⟨funext hxMinus_eq, funext htSeq_eq, fun t ht_nonneg ↦ ?_⟩
  by_cases ht_lt : t < t₀
  · rw [closedLoopSol_of_lt_initTime ht_lt]
    rcases ht_nonneg.eq_or_lt with rfl | ht_pos
    · rw [(hsol.init_val ht_lt).1, openLoopSol_zero]
    · exact hbefore t ⟨ht_pos, ht_lt⟩
  · have ht₀_le : t₀ ≤ t := not_lt.mp ht_lt
    have ht0_eq : tSeq 0 ≤ t := by rwa [hsol.firing_zero]
    obtain ⟨n, hn, -⟩ :=
      existsUnique_mem_Ico_of_strictMono_tendsto hmono_tSeq hsol.firing_tendsto ht0_eq
    have hn_ft : t ∈ Set.Ico (firingTime a Φ F t₀ x₀ n) (firingTime a Φ F t₀ x₀ (n + 1)) := by
      simpa [htSeq_eq n, htSeq_eq (n + 1)] using hn
    rw [closedLoopSol_of_mem_Ico hmono hn_ft]
    rcases hn.1.eq_or_lt with rfl | ht_gt
    · rw [hsol.right_val n, htSeq_eq n, sub_self, mul_zero, Real.exp_zero, one_mul,
        postStateSeq_def, hxMinus_eq n]
    · rw [hinter n t ⟨ht_gt, hn.2⟩, htSeq_eq n, postStateSeq_def, hxMinus_eq n]

/-! ### 4. Local Lipschitz and absolute continuity regularity of `returnMap` -/

/-- If both modulation functions $\Phi$ and $F$ are continuous on $s$, then `returnMap a Φ F`
is continuous on $s$. -/
theorem continuousOn_returnMap {a : ℝ} {Φ F : ℝ → ℝ} {s : Set ℝ}
    (hΦ : ContinuousOn Φ s) (hF : ContinuousOn F s) :
    ContinuousOn (returnMap a Φ F) s := by
  unfold returnMap
  exact (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hΦ)).mul
    (continuousOn_id.add hF)

/-- Local Lipschitz product helper for real-valued functions on $s \subseteq \mathbb{R}$. -/
private lemma locallyLipschitzOn_mul_real {f g : ℝ → ℝ} {s : Set ℝ}
    (hf : LocallyLipschitzOn s f) (hg : LocallyLipschitzOn s g) :
    LocallyLipschitzOn s (fun x ↦ f x * g x) := by
  have hpair : LocallyLipschitzOn s (fun x ↦ (f x, g x)) := fun x hx ↦ by
    obtain ⟨Kf, tf, htf, hLf⟩ := hf hx
    obtain ⟨Kg, tg, htg, hLg⟩ := hg hx
    refine ⟨max Kf Kg, tf ∩ tg, Filter.inter_mem htf htg, ?_⟩
    exact (hLf.mono Set.inter_subset_left).prodMk (hLg.mono Set.inter_subset_right)
  have hcd : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ p.1 * p.2) := contDiff_fst.mul contDiff_snd
  exact hcd.locallyLipschitz.comp_locallyLipschitzOn hpair

/-- If $\Phi$ and $F$ are locally Lipschitz on $s \subseteq \mathbb{R}$, then `returnMap a Φ F`
is locally Lipschitz on $s$. -/
theorem locallyLipschitzOn_returnMap {a : ℝ} {Φ F : ℝ → ℝ} {s : Set ℝ}
    (hΦ : LocallyLipschitzOn s Φ) (hF : LocallyLipschitzOn s F) :
    LocallyLipschitzOn s (returnMap a Φ F) := by
  have hcd_exp : ContDiff ℝ 1 (fun y : ℝ ↦ Real.exp (a * y)) :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  have h1 : LocallyLipschitzOn s (fun x ↦ Real.exp (a * Φ x)) :=
    hcd_exp.locallyLipschitz.comp_locallyLipschitzOn hΦ
  have hid : LocallyLipschitzOn s (fun x : ℝ ↦ x) :=
    LocallyLipschitz.id.locallyLipschitzOn
  have h2 : LocallyLipschitzOn s (fun x ↦ x + F x) := hid.add hF
  exact locallyLipschitzOn_mul_real h1 h2

/-- If `returnMap a Φ F` is locally Lipschitz on $s$ and the compact interval $[u, v]$ (in either
orientation) is contained in $s$, then `returnMap a Φ F` is absolutely continuous on `u..v`. -/
theorem absolutelyContinuousOnInterval_returnMap {a : ℝ} {Φ F : ℝ → ℝ} {s : Set ℝ} {u v : ℝ}
    (hLip : LocallyLipschitzOn s (returnMap a Φ F)) (hsub : Set.uIcc u v ⊆ s) :
    AbsolutelyContinuousOnInterval (returnMap a Φ F) u v := by
  obtain ⟨K, hK⟩ := (hLip.mono hsub).exists_lipschitzOnWith_of_compact isCompact_uIcc
  exact hK.absolutelyContinuousOnInterval

end Papers.arxiv_2604_01959.ImpulsiveCorridor
