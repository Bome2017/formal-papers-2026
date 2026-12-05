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

public import Papers.arxiv_2604_01959.OneCycle

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Global and Local Stability of Corridor-Spanning 1-Cycles

Discrete-to-continuous attraction criteria, Lebesgue fundamental theorem of calculus contraction
estimates, global Banach-contraction exponential convergence, local exponential and quadratic
(super-exponential) convergence, and event-triggered deadbeat initiation for $1$-cycles of the
scalar impulsive feedback system $\dot{x}(t) = a x(t)$.

## Main declarations

* `ImpulsiveCorridor.IsAttractedToOneCycle`: convergence of the closed-loop trajectory to the
  $1$-cycle associated with $x_*$ (convergence of post-impulse states $x(t_n^+) \to x_* + F(x_*)$,
  inter-impulse intervals $t_{n+1} - t_n \to \Phi(x_*)$, and inter-impulse samples
  $x(t_n + \tau) \to \mathrm{e}^{a \tau} (x_* + F(x_*))$ for $\tau \in (0, \Phi(x_*))$).
* `ImpulsiveCorridor.tendsto_postStateSeq_of_tendsto_preStateSeq`,
  `ImpulsiveCorridor.tendsto_firingInterval_of_tendsto_preStateSeq`,
  `ImpulsiveCorridor.eventually_lt_next_firingTime_of_tendsto_preStateSeq`,
  `ImpulsiveCorridor.tendsto_closedLoopSol_add_of_tendsto_preStateSeq`,
  `ImpulsiveCorridor.isAttractedToOneCycle_of_tendsto_preStateSeq`,
  `ImpulsiveCorridor.liminf_limsup_closedLoopSol_of_tendsto_corridorSpanning`,
  `ImpulsiveCorridor.satisfiesSteadyStateCorridor_of_tendsto_corridorSpanning`: discrete-state
  convergence $x_n \to x_*$ implies continuous-time attraction to the $1$-cycle and steady-state
  output corridor satisfaction when the $1$-cycle is corridor-spanning.
* `ImpulsiveCorridor.abs_returnMap_sub_le_of_locallyLipschitzOn_ae_abs_deriv_le`,
  `ImpulsiveCorridor.lipschitzOnWith_returnMap_of_locallyLipschitzOn_ae_abs_deriv_le`: Lebesgue
  fundamental theorem of calculus contraction bridge from an almost-everywhere derivative bound
  $|Q'(x)| \le q$ on a convex set to a $q$-Lipschitz estimate on `returnMap`.
* `ImpulsiveCorridor.existsUnique_fixedPt_returnMap_of_ae_abs_deriv_le`,
  `ImpulsiveCorridor.existsUnique_pos_fixedPt_returnMap_of_ae_abs_deriv_le`,
  `ImpulsiveCorridor.abs_preStateSeq_sub_le_pow_mul`,
  `ImpulsiveCorridor.isBigO_preStateSeq_sub_pow`,
  `ImpulsiveCorridor.tendsto_preStateSeq_of_ae_abs_deriv_le`,
  `ImpulsiveCorridor.isAttractedToOneCycle_of_ae_abs_deriv_le`: global uniqueness of the $1$-cycle
  and global exponential convergence $|x_n - x_*| = O(q^n)$ under $|Q'(x)| \le q < 1$ a.e. on
  $[0, \infty)$.
* `ImpulsiveCorridor.mapsTo_returnMap_Icc_of_local_contraction`,
  `ImpulsiveCorridor.preStateSeq_mem_Icc_of_local_contraction`,
  `ImpulsiveCorridor.abs_preStateSeq_sub_le_pow_of_mem_Icc`,
  `ImpulsiveCorridor.isBigO_preStateSeq_sub_of_mem_Icc`,
  `ImpulsiveCorridor.tendsto_preStateSeq_of_mem_Icc`,
  `ImpulsiveCorridor.isAttractedToOneCycle_of_mem_Icc`,
  `ImpulsiveCorridor.exists_local_contraction_of_contDiffAt_abs_deriv_lt_one`: forward invariance
  and local exponential convergence on $[x_* - \delta, x_* + \delta]$, together with existence of
  such a contracting neighborhood whenever $\Phi, F$ are $C^1$ at $x_*$ and $|Q'(x_*)| < 1$.
* `ImpulsiveCorridor.abs_returnMap_sub_le_half_mul_sq`,
  `ImpulsiveCorridor.abs_returnMap_sub_le_half_sSup_sq`,
  `ImpulsiveCorridor.exists_sq_bound_of_contDiffAt_two_deriv_zero`,
  `ImpulsiveCorridor.hasDerivAt_returnMap_zero_of_sq_bound`,
  `ImpulsiveCorridor.deriv_returnMap_eq_zero_of_sq_bound`,
  `ImpulsiveCorridor.mapsTo_returnMap_Icc_of_sq_bound`,
  `ImpulsiveCorridor.abs_preStateSeq_sub_le_superExp`,
  `ImpulsiveCorridor.tendsto_preStateSeq_of_sq_bound`,
  `ImpulsiveCorridor.isAttractedToOneCycle_of_sq_bound`: $C^2$ Taylor remainder bounds when
  $Q'(x_*) = 0$, automatic flatness from quadratic bounds, and local super-exponential
  (quadratic) convergence $|x_n - x_*| \le \alpha^{-1} (\alpha |x_0 - x_*|)^{2^n}$.
* `ImpulsiveCorridor.eventTriggerInitTime`,
  `ImpulsiveCorridor.eventTriggerInitTime_nonneg`,
  `ImpulsiveCorridor.initialPreState_eventTriggerInitTime`,
  `ImpulsiveCorridor.preStateSeq_eventTriggerInitTime_eq`,
  `ImpulsiveCorridor.isAttractedToOneCycle_eventTriggerInitTime`,
  `ImpulsiveCorridor.closedLoopSol_mem_Ioc_of_ge_eventTriggerInitTime`,
  `ImpulsiveCorridor.closedLoopSol_mem_Ioc_corridor_of_ge_eventTriggerInitTime`: event-triggered
  initial impulse time $t_0 = (\ln x_* - \ln x(0)) / a$ achieving finite-time (deadbeat) entry into
  the $1$-cycle and exact corridor confinement on $[t_0, \infty)$.

## Source correspondence

* `root.tex`, Section IV (`\label{sec.stab}`, lines 249–345):
  - Proposition 3 (`\label{prop:converge}`, lines 252–269) and definition of attraction to the
    $1$-cycle (line 269): `IsAttractedToOneCycle`, `returnMap_eq_self_of_tendsto_preStateSeq`,
    `tendsto_postStateSeq_of_tendsto_preStateSeq`, `tendsto_firingInterval_of_tendsto_preStateSeq`,
    `eventually_lt_next_firingTime_of_tendsto_preStateSeq`,
    `tendsto_closedLoopSol_add_of_tendsto_preStateSeq`,
    `isAttractedToOneCycle_of_tendsto_preStateSeq`,
    `liminf_limsup_closedLoopSol_of_tendsto_preStateSeq`,
    `liminf_limsup_closedLoopSol_of_tendsto_corridorSpanning`,
    `satisfiesSteadyStateCorridor_of_tendsto_corridorSpanning`.
  - Lemma 1 (`\label{lem:glob}`, `\eqref{eq:contraction}`, lines 274–289):
    `abs_returnMap_sub_le_of_locallyLipschitzOn_ae_abs_deriv_le`,
    `lipschitzOnWith_returnMap_of_locallyLipschitzOn_ae_abs_deriv_le`,
    `existsUnique_fixedPt_returnMap_of_ae_abs_deriv_le`,
    `existsUnique_pos_fixedPt_returnMap_of_ae_abs_deriv_le`,
    `abs_preStateSeq_sub_le_pow_mul`, `isBigO_preStateSeq_sub_pow`,
    `tendsto_preStateSeq_of_ae_abs_deriv_le`, `isAttractedToOneCycle_of_ae_abs_deriv_le`,
    `existsUnique_fixedPt_and_attracted_of_ae_abs_deriv_le`.
  - Proposition 4 (`\label{prop:local-exp}`, lines 294–306):
    `mapsTo_returnMap_Icc_of_local_contraction`, `preStateSeq_mem_Icc_of_local_contraction`,
    `abs_preStateSeq_sub_le_pow_of_mem_Icc`, `isBigO_preStateSeq_sub_of_mem_Icc`,
    `tendsto_preStateSeq_of_mem_Icc`, `isAttractedToOneCycle_of_mem_Icc`,
    `exists_local_contraction_of_contDiffAt_abs_deriv_lt_one`.
  - Taylor $C^2$ bound (lines 307–310) and Proposition 5 (`\label{prop:super-exp}`,
    `\eqref{eq.super-exp}`, lines 313–331):
    `abs_returnMap_sub_le_half_mul_sq`, `abs_returnMap_sub_le_half_sSup_sq`,
    `exists_sq_bound_of_contDiffAt_two_deriv_zero`, `hasDerivAt_returnMap_zero_of_sq_bound`,
    `deriv_returnMap_eq_zero_of_sq_bound`, `mapsTo_returnMap_Icc_of_sq_bound`,
    `preStateSeq_mem_Icc_of_sq_bound`, `abs_preStateSeq_sub_le_superExp`,
    `tendsto_preStateSeq_of_sq_bound`, `isAttractedToOneCycle_of_sq_bound`.
  - Choice of initial impulse time and deadbeat convergence (lines 333–345 & 660):
    `eventTriggerInitTime`, `eventTriggerInitTime_nonneg`, `eventTriggerInitTime_pos`,
    `eventTriggerInitTime_le_iff`, `initialPreState_eventTriggerInitTime`,
    `openLoopSol_eventTriggerInitTime`, `preStateSeq_eventTriggerInitTime_eq`,
    `isAttractedToOneCycle_eventTriggerInitTime`,
    `closedLoopSol_mem_Ioc_of_ge_eventTriggerInitTime`,
    `closedLoopSol_mem_Ioc_corridor_of_ge_eventTriggerInitTime`.
-/

public section

open Asymptotics Filter Set
open scoped ContDiff Topology NNReal

namespace Papers.arxiv_2604_01959.ImpulsiveCorridor

/-! ### 1. Attraction to a 1-cycle and discrete-to-continuous convergence -/

/-- Attraction (convergence) of the closed-loop trajectory starting from initial state
$x_{\mathrm{init}}$ with first impulse at $t_0$ to the $1$-cycle associated with $x_*$:
* the post-impulse state sequence $x(t_n^+)$ converges to $x_* + F(x_*)$;
* the inter-impulse intervals $t_{n+1} - t_n$ converge to $\Phi(x_*)$;
* for every intermediate offset $\tau \in (0, \Phi(x_*))$, $x(t_n + \tau)$ converges to
  $\mathrm{e}^{a \tau} (x_* + F(x_*))$. -/
def IsAttractedToOneCycle (a : ℝ) (Φ F : ℝ → ℝ) (x_init t₀ xStar : ℝ) : Prop :=
  let x₀ := initialPreState a x_init t₀
  let tSeq := firingTime a Φ F t₀ x₀
  Tendsto (postStateSeq a Φ F x₀) atTop (𝓝 (xStar + F xStar)) ∧
    Tendsto (fun n ↦ tSeq (n + 1) - tSeq n) atTop (𝓝 (Φ xStar)) ∧
    ∀ τ ∈ Set.Ioo 0 (Φ xStar),
      Tendsto (fun n ↦ closedLoopSol a Φ F x_init t₀ (tSeq n + τ)) atTop
        (𝓝 (Real.exp (a * τ) * (xStar + F xStar)))

/-- Definitional unfolding of `IsAttractedToOneCycle`. -/
theorem isAttractedToOneCycle_def (a : ℝ) (Φ F : ℝ → ℝ) (x_init t₀ xStar : ℝ) :
    IsAttractedToOneCycle a Φ F x_init t₀ xStar =
      (Tendsto (postStateSeq a Φ F (initialPreState a x_init t₀)) atTop (𝓝 (xStar + F xStar)) ∧
        Tendsto (fun n ↦ firingTime a Φ F t₀ (initialPreState a x_init t₀) (n + 1) -
          firingTime a Φ F t₀ (initialPreState a x_init t₀) n) atTop (𝓝 (Φ xStar)) ∧
        ∀ τ ∈ Set.Ioo 0 (Φ xStar),
          Tendsto (fun n ↦ closedLoopSol a Φ F x_init t₀
            (firingTime a Φ F t₀ (initialPreState a x_init t₀) n + τ)) atTop
            (𝓝 (Real.exp (a * τ) * (xStar + F xStar)))) :=
  (rfl)

@[simp, grind =]
theorem isAttractedToOneCycle_iff {a : ℝ} {Φ F : ℝ → ℝ} {x_init t₀ xStar : ℝ} :
    IsAttractedToOneCycle a Φ F x_init t₀ xStar ↔
      Tendsto (postStateSeq a Φ F (initialPreState a x_init t₀)) atTop (𝓝 (xStar + F xStar)) ∧
        Tendsto (fun n ↦ firingTime a Φ F t₀ (initialPreState a x_init t₀) (n + 1) -
          firingTime a Φ F t₀ (initialPreState a x_init t₀) n) atTop (𝓝 (Φ xStar)) ∧
        ∀ τ ∈ Set.Ioo 0 (Φ xStar),
          Tendsto (fun n ↦ closedLoopSol a Φ F x_init t₀
            (firingTime a Φ F t₀ (initialPreState a x_init t₀) n + τ)) atTop
            (𝓝 (Real.exp (a * τ) * (xStar + F xStar))) :=
  Iff.rfl

/-- If both modulation functions $\Phi$ and $F$ are continuous at $x$, then `returnMap a Φ F` is
continuous at $x$. -/
theorem continuousAt_returnMap {a : ℝ} {Φ F : ℝ → ℝ} {x : ℝ}
    (hΦ : ContinuousAt Φ x) (hF : ContinuousAt F x) :
    ContinuousAt (returnMap a Φ F) x := by
  have heq : returnMap a Φ F = fun y ↦ Real.exp (a * Φ y) * (y + F y) :=
    funext (returnMap_def a Φ F)
  rw [heq]
  exact ((Real.continuous_exp.continuousAt.comp (continuousAt_const.mul hΦ))).mul
    (continuousAt_id.add hF)

/-- Any limit $x_*$ of `preStateSeq` at which $\Phi$ and $F$ are continuous is automatically a
fixed point of `returnMap`. -/
theorem returnMap_eq_self_of_tendsto_preStateSeq {a : ℝ} {Φ F : ℝ → ℝ} {x₀ xStar : ℝ}
    (hΦ_cont : ContinuousAt Φ xStar) (hF_cont : ContinuousAt F xStar)
    (htend : Tendsto (preStateSeq a Φ F x₀) atTop (𝓝 xStar)) :
    returnMap a Φ F xStar = xStar := by
  have h1 : Tendsto (fun n ↦ preStateSeq a Φ F x₀ (n + 1)) atTop (𝓝 xStar) :=
    (tendsto_add_atTop_iff_nat 1).mpr htend
  have h2 : Tendsto (fun n ↦ preStateSeq a Φ F x₀ (n + 1)) atTop
      (𝓝 (returnMap a Φ F xStar)) := by
    simpa only [preStateSeq_succ, Function.comp_def] using
      (continuousAt_returnMap hΦ_cont hF_cont).tendsto.comp htend
  exact tendsto_nhds_unique h2 h1

/-- If the pre-impulse sequence $x_n$ converges to $x_*$ and $F$ is continuous at $x_*$, then the
post-impulse sequence $x(t_n^+) = x_n + F(x_n)$ converges to $x_* + F(x_*)$. -/
theorem tendsto_postStateSeq_of_tendsto_preStateSeq {a : ℝ} {Φ F : ℝ → ℝ} {x₀ xStar : ℝ}
    (hF_cont : ContinuousAt F xStar)
    (htend : Tendsto (preStateSeq a Φ F x₀) atTop (𝓝 xStar)) :
    Tendsto (postStateSeq a Φ F x₀) atTop (𝓝 (xStar + F xStar)) := by
  have heq : postStateSeq a Φ F x₀ = fun n ↦ preStateSeq a Φ F x₀ n + F (preStateSeq a Φ F x₀ n) :=
    funext (postStateSeq_def a Φ F x₀)
  rw [heq]
  exact htend.add (hF_cont.tendsto.comp htend)

/-- If the pre-impulse sequence $x_n$ converges to $x_*$ and $\Phi$ is continuous at $x_*$, then
the inter-impulse intervals $t_{n+1} - t_n$ converge to $\Phi(x_*)$. -/
theorem tendsto_firingInterval_of_tendsto_preStateSeq {a : ℝ} {Φ F : ℝ → ℝ} {t₀ x₀ xStar : ℝ}
    (hΦ_cont : ContinuousAt Φ xStar)
    (htend : Tendsto (preStateSeq a Φ F x₀) atTop (𝓝 xStar)) :
    Tendsto (fun n ↦ firingTime a Φ F t₀ x₀ (n + 1) - firingTime a Φ F t₀ x₀ n)
      atTop (𝓝 (Φ xStar)) := by
  simpa only [firingTime_sub_eq, Function.comp_def] using hΦ_cont.tendsto.comp htend

/-- If $x_n \to x_*$ and $\Phi$ is continuous at $x_*$, then for every offset $\tau < \Phi(x_*)$
one eventually has $t_n + \tau < t_{n+1}$. -/
theorem eventually_lt_next_firingTime_of_tendsto_preStateSeq {a : ℝ} {Φ F : ℝ → ℝ}
    {t₀ x₀ xStar τ : ℝ} (hΦ_cont : ContinuousAt Φ xStar)
    (htend : Tendsto (preStateSeq a Φ F x₀) atTop (𝓝 xStar)) (hτ : τ < Φ xStar) :
    ∀ᶠ n in atTop, firingTime a Φ F t₀ x₀ n + τ < firingTime a Φ F t₀ x₀ (n + 1) := by
  have hlim := tendsto_firingInterval_of_tendsto_preStateSeq (t₀ := t₀) hΦ_cont htend
  filter_upwards [(tendsto_order.mp hlim).1 τ hτ] with n hn
  linarith

/-- Under positive modulation functions on $[0, \infty)$, $x_0 \ge 0$, continuity of $\Phi$ at
$x_*$, and $x_n \to x_*$, the firing times diverge to $+\infty$ without requiring global uniform
bounds on $\Phi$. -/
theorem tendsto_firingTime_atTop_of_tendsto_preStateSeq {a : ℝ} {Φ F : ℝ → ℝ} {t₀ x₀ xStar : ℝ}
    (hx₀ : 0 ≤ x₀) (hΦ : ∀ x ≥ 0, 0 < Φ x) (hF : ∀ x ≥ 0, 0 < F x)
    (hΦ_cont : ContinuousAt Φ xStar)
    (htend : Tendsto (preStateSeq a Φ F x₀) atTop (𝓝 xStar)) :
    Tendsto (firingTime a Φ F t₀ x₀) atTop atTop := by
  have hxStar : 0 ≤ xStar := ge_of_tendsto' htend (preStateSeq_nonneg hF hx₀)
  have hT : 0 < Φ xStar := hΦ xStar hxStar
  have half_pos : 0 < Φ xStar / 2 := half_pos hT
  have hev : ∀ᶠ n in atTop, Φ xStar / 2 < Φ (preStateSeq a Φ F x₀ n) :=
    (tendsto_order.mp (hΦ_cont.tendsto.comp htend)).1 (Φ xStar / 2) (half_lt_self hT)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  have hgrow : ∀ k : ℕ,
      firingTime a Φ F t₀ x₀ N + k * (Φ xStar / 2) ≤ firingTime a Φ F t₀ x₀ (k + N) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_add, firingTime_succ]
      have hstep : Φ xStar / 2 ≤ Φ (preStateSeq a Φ F x₀ (k + N)) :=
        (hN (k + N) (Nat.le_add_left N k)).le
      push_cast
      linarith
  have hshift : Tendsto (fun k ↦ firingTime a Φ F t₀ x₀ (k + N)) atTop atTop := by
    refine tendsto_atTop_mono hgrow ?_
    exact tendsto_atTop_add_const_left atTop _
      (tendsto_natCast_atTop_atTop.atTop_mul_const half_pos)
  exact (tendsto_add_atTop_iff_nat N).mp hshift

/-- If $x_n \to x_*$ with $x_{\mathrm{init}} > 0$, positive modulation functions on $[0, \infty)$,
and continuity of $\Phi, F$ at $x_*$, then for every $\tau \in (0, \Phi(x_*))$ one has
$x(t_n + \tau) \to \mathrm{e}^{a \tau} (x_* + F(x_*))$. -/
theorem tendsto_closedLoopSol_add_of_tendsto_preStateSeq {a : ℝ} {Φ F : ℝ → ℝ}
    {x_init t₀ xStar τ : ℝ} (hx : 0 < x_init)
    (hΦ : ∀ x ≥ 0, 0 < Φ x) (hF : ∀ x ≥ 0, 0 < F x)
    (hΦ_cont : ContinuousAt Φ xStar) (hF_cont : ContinuousAt F xStar)
    (htend : Tendsto (preStateSeq a Φ F (initialPreState a x_init t₀)) atTop (𝓝 xStar))
    (hτ : τ ∈ Set.Ioo 0 (Φ xStar)) :
    Tendsto (fun n ↦ closedLoopSol a Φ F x_init t₀
      (firingTime a Φ F t₀ (initialPreState a x_init t₀) n + τ)) atTop
      (𝓝 (Real.exp (a * τ) * (xStar + F xStar))) := by
  set x₀ := initialPreState a x_init t₀
  have hx₀ : 0 ≤ x₀ := (initialPreState_pos hx t₀).le
  have hmono := strictMono_firingTime (a := a) (t₀ := t₀) hΦ hF hx₀
  have hev := eventually_lt_next_firingTime_of_tendsto_preStateSeq (t₀ := t₀) hΦ_cont htend hτ.2
  have heq : (fun n ↦ closedLoopSol a Φ F x_init t₀ (firingTime a Φ F t₀ x₀ n + τ)) =ᶠ[atTop]
      fun n ↦ Real.exp (a * τ) * postStateSeq a Φ F x₀ n := by
    filter_upwards [hev] with n hn
    have hmem : firingTime a Φ F t₀ x₀ n + τ ∈
        Set.Ico (firingTime a Φ F t₀ x₀ n) (firingTime a Φ F t₀ x₀ (n + 1)) :=
      ⟨by linarith [hτ.1], hn⟩
    rw [closedLoopSol_of_mem_Ico hmono hmem, add_sub_cancel_left]
  exact ((tendsto_postStateSeq_of_tendsto_preStateSeq hF_cont htend).const_mul
    (Real.exp (a * τ))).congr' heq.symm

/-- Convergence $x_n \to x_*$ of the sampled pre-impulse sequence implies continuous-time
attraction `IsAttractedToOneCycle` to the $1$-cycle associated with $x_*$. -/
theorem isAttractedToOneCycle_of_tendsto_preStateSeq {a : ℝ} {Φ F : ℝ → ℝ}
    {x_init t₀ xStar : ℝ} (hx : 0 < x_init)
    (hΦ : ∀ x ≥ 0, 0 < Φ x) (hF : ∀ x ≥ 0, 0 < F x)
    (hΦ_cont : ContinuousAt Φ xStar) (hF_cont : ContinuousAt F xStar)
    (htend : Tendsto (preStateSeq a Φ F (initialPreState a x_init t₀)) atTop (𝓝 xStar)) :
    IsAttractedToOneCycle a Φ F x_init t₀ xStar :=
  ⟨tendsto_postStateSeq_of_tendsto_preStateSeq hF_cont htend,
    tendsto_firingInterval_of_tendsto_preStateSeq hΦ_cont htend,
    fun _ hτ ↦ tendsto_closedLoopSol_add_of_tendsto_preStateSeq hx hΦ hF hΦ_cont hF_cont htend hτ⟩

/-- Partitioning helper for a strictly increasing divergent sequence of firing times: every
$t \ge t_N$ lies in $[t_n, t_{n+1})$ for some $n \ge N$. -/
private lemma exists_mem_Ico_of_strictMono_tendsto_ge {s : ℕ → ℝ} {t : ℝ} {N : ℕ}
    (hmono : StrictMono s) (htend : Tendsto s atTop atTop) (ht : s N ≤ t) :
    ∃ n : ℕ, N ≤ n ∧ t ∈ Set.Ico (s n) (s (n + 1)) := by
  classical
  have hex : ∃ n : ℕ, t < s (n + 1) := by
    obtain ⟨M, hM⟩ := (tendsto_atTop.mp htend (t + 1)).exists
    refine ⟨M, ?_⟩
    have hlt : s M < s (M + 1) := hmono (Nat.lt_succ_self M)
    linarith
  let n := Nat.find hex
  have hn_lt : t < s (n + 1) := Nat.find_spec hex
  have hn_ge : s n ≤ t := by
    cases h : n with
    | zero =>
      have h0 : s 0 ≤ s N := hmono.monotone (Nat.zero_le N)
      exact h0.trans ht
    | succ m =>
      have hm_lt : m < Nat.find hex := by
        change m < n
        rw [h]
        exact Nat.lt_succ_self m
      exact not_lt.mp (Nat.find_min hex hm_lt)
  exact ⟨n, Nat.lt_succ_iff.mp (hmono.lt_iff_lt.mp (ht.trans_lt hn_lt)), hn_ge, hn_lt⟩

/-- When $a < 0$ and the sampled pre-impulse sequence $x_n$ converges to $x_*$ (with $\Phi, F$
positive on $[0, \infty)$ and continuous at $x_*$), the continuous-time trajectory satisfies
$\liminf_{t \to \infty} x(t) = x_*$ and $\limsup_{t \to \infty} x(t) = x_* + F(x_*)$. -/
theorem liminf_limsup_closedLoopSol_of_tendsto_preStateSeq {a : ℝ} {Φ F : ℝ → ℝ}
    {x_init t₀ xStar : ℝ} (ha : a < 0) (hx : 0 < x_init)
    (hΦ : ∀ x ≥ 0, 0 < Φ x) (hF : ∀ x ≥ 0, 0 < F x)
    (hΦ_cont : ContinuousAt Φ xStar) (hF_cont : ContinuousAt F xStar)
    (htend : Tendsto (preStateSeq a Φ F (initialPreState a x_init t₀)) atTop (𝓝 xStar)) :
    Filter.liminf (closedLoopSol a Φ F x_init t₀) atTop = xStar ∧
      Filter.limsup (closedLoopSol a Φ F x_init t₀) atTop = xStar + F xStar := by
  set x₀ := initialPreState a x_init t₀
  have hx₀ : 0 ≤ x₀ := (initialPreState_pos hx t₀).le
  have hmono := strictMono_firingTime (a := a) (t₀ := t₀) hΦ hF hx₀
  have htend_ft := tendsto_firingTime_atTop_of_tendsto_preStateSeq (t₀ := t₀) hx₀ hΦ hF hΦ_cont
    htend
  have htend_post := tendsto_postStateSeq_of_tendsto_preStateSeq hF_cont htend
  obtain ⟨N_up, hN_up⟩ := eventually_atTop.mp
    ((tendsto_order.mp htend_post).2 (xStar + F xStar + 1) (lt_add_one _))
  have hev_ge0 : ∀ᶠ t in atTop, 0 ≤ closedLoopSol a Φ F x_init t₀ t := by
    filter_upwards [eventually_ge_atTop (firingTime a Φ F t₀ x₀ 0)] with t ht
    obtain ⟨n, -, hn⟩ := exists_mem_Ico_of_strictMono_tendsto_ge hmono htend_ft ht
    exact ((preStateSeq_succ_pos hF hx₀ n).trans
      (preStateSeq_succ_lt_closedLoopSol_of_mem_Ico ha hx hΦ hF hn)).le
  have hev_leB : ∀ᶠ t in atTop, closedLoopSol a Φ F x_init t₀ t ≤ xStar + F xStar + 1 := by
    filter_upwards [eventually_ge_atTop (firingTime a Φ F t₀ x₀ N_up)] with t ht
    obtain ⟨n, hN_le, hn⟩ := exists_mem_Ico_of_strictMono_tendsto_ge hmono htend_ft ht
    exact (closedLoopSol_le_postStateSeq_of_mem_Ico ha hx hΦ hF hn).trans (hN_up n hN_le).le
  have hbdd_ge : IsBoundedUnder (· ≥ ·) atTop (closedLoopSol a Φ F x_init t₀) := by
    rw [IsBoundedUnder, IsBounded]
    exact ⟨0, by rw [eventually_map]; exact hev_ge0⟩
  have hbdd_le : IsBoundedUnder (· ≤ ·) atTop (closedLoopSol a Φ F x_init t₀) := by
    rw [IsBoundedUnder, IsBounded]
    exact ⟨xStar + F xStar + 1, by rw [eventually_map]; exact hev_leB⟩
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · by_contra! hlt
    set m := (xStar + Filter.liminf (closedLoopSol a Φ F x_init t₀) atTop) / 2
    have hm1 : xStar < m := by dsimp only [m]; linarith
    have hm2 : m < Filter.liminf (closedLoopSol a Φ F x_init t₀) atTop := by
      dsimp only [m]; linarith
    obtain ⟨Tm, hTm⟩ := eventually_atTop.mp (eventually_lt_of_lt_liminf hm2 hbdd_ge)
    obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp (tendsto_atTop.mp htend_ft Tm)
    obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp ((tendsto_order.mp htend).2 m hm1)
    let k := max M₁ M₂
    have hk_T : Tm ≤ firingTime a Φ F t₀ x₀ k := hM₁ k (le_max_left _ _)
    have hk_lt : preStateSeq a Φ F x₀ (k + 1) < m :=
      hM₂ (k + 1) (Nat.le_succ_of_le (le_max_right _ _))
    have hlt_ft : firingTime a Φ F t₀ x₀ k < firingTime a Φ F t₀ x₀ (k + 1) :=
      hmono (Nat.lt_succ_self k)
    have hlim := tendsto_closedLoopSol_left_firingTime_succ (F := F) hmono k
    have hmem := Filter.inter_mem (Ioo_mem_nhdsLT hlt_ft) (hlim.eventually (gt_mem_nhds hk_lt))
    have : (𝓝[<] (firingTime a Φ F t₀ x₀ (k + 1))).NeBot := nhdsLT_neBot _
    obtain ⟨s, hsIoo, hs_lt⟩ := Filter.nonempty_of_mem hmem
    change closedLoopSol a Φ F x_init t₀ s < m at hs_lt
    linarith [hTm s (hk_T.trans hsIoo.1.le)]
  · by_contra! hlt
    set m := (Filter.liminf (closedLoopSol a Φ F x_init t₀) atTop + xStar) / 2
    have hm1 : m < xStar := by dsimp only [m]; linarith
    obtain ⟨M, hM⟩ := eventually_atTop.mp ((tendsto_order.mp htend).1 m hm1)
    have hm_le : m ≤ Filter.liminf (closedLoopSol a Φ F x_init t₀) atTop := by
      refine le_liminf_of_le hbdd_le.isCobounded_ge ?_
      filter_upwards [eventually_ge_atTop (firingTime a Φ F t₀ x₀ M)] with t ht
      obtain ⟨n, hM_le, hn⟩ := exists_mem_Ico_of_strictMono_tendsto_ge hmono htend_ft ht
      have hmn : m < preStateSeq a Φ F x₀ (n + 1) := hM (n + 1) (Nat.le_succ_of_le hM_le)
      exact (hmn.trans (preStateSeq_succ_lt_closedLoopSol_of_mem_Ico ha hx hΦ hF hn)).le
    dsimp only [m] at hm_le
    linarith
  · by_contra! hlt
    set m := (xStar + F xStar + Filter.limsup (closedLoopSol a Φ F x_init t₀) atTop) / 2
    have hm1 : xStar + F xStar < m := by dsimp only [m]; linarith
    obtain ⟨M, hM⟩ := eventually_atTop.mp ((tendsto_order.mp htend_post).2 m hm1)
    have hm_ge : Filter.limsup (closedLoopSol a Φ F x_init t₀) atTop ≤ m := by
      refine limsup_le_of_le hbdd_ge.isCobounded_le ?_
      filter_upwards [eventually_ge_atTop (firingTime a Φ F t₀ x₀ M)] with t ht
      obtain ⟨n, hM_le, hn⟩ := exists_mem_Ico_of_strictMono_tendsto_ge hmono htend_ft ht
      exact (closedLoopSol_le_postStateSeq_of_mem_Ico ha hx hΦ hF hn).trans (hM n hM_le).le
    dsimp only [m] at hm_ge
    linarith
  · by_contra! hlt
    set m := (Filter.limsup (closedLoopSol a Φ F x_init t₀) atTop + (xStar + F xStar)) / 2
    have hm1 : m < xStar + F xStar := by dsimp only [m]; linarith
    obtain ⟨M, hM⟩ := eventually_atTop.mp ((tendsto_order.mp htend_post).1 m hm1)
    have hm_le : m ≤ Filter.limsup (closedLoopSol a Φ F x_init t₀) atTop := by
      refine le_limsup_of_frequently_le ?_ hbdd_le
      rw [Filter.frequently_atTop]
      intro T
      obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_atTop.mp htend_ft T)
      let k := max M N
      refine ⟨firingTime a Φ F t₀ x₀ k, hN k (le_max_right _ _), ?_⟩
      rw [closedLoopSol_firingTime hmono k]
      exact (hM k (le_max_left _ _)).le
    dsimp only [m] at hm_le
    linarith

/-- If $a < 0$, $x_n \to x_*$, and the $1$-cycle parameters $(\Phi(x_*), F(x_*))$ span the target
corridor $[x_{\min}^*, x_{\max}^*]$, then $\liminf_{t \to \infty} x(t) = x_{\min}^*$ and
$\limsup_{t \to \infty} x(t) = x_{\max}^*$. -/
theorem liminf_limsup_closedLoopSol_of_tendsto_corridorSpanning {a xMin xMax : ℝ}
    {Φ F : ℝ → ℝ} {x_init t₀ xStar : ℝ} (ha : a < 0) (hx : 0 < x_init)
    (hΦ : ∀ x ≥ 0, 0 < Φ x) (hF : ∀ x ≥ 0, 0 < F x)
    (hΦ_cont : ContinuousAt Φ xStar) (hF_cont : ContinuousAt F xStar)
    (htend : Tendsto (preStateSeq a Φ F (initialPreState a x_init t₀)) atTop (𝓝 xStar))
    (hspan : IsCorridorSpanning a xMin xMax (Φ xStar) (F xStar)) :
    Filter.liminf (closedLoopSol a Φ F x_init t₀) atTop = xMin ∧
      Filter.limsup (closedLoopSol a Φ F x_init t₀) atTop = xMax := by
  have hx₀ : 0 ≤ initialPreState a x_init t₀ := (initialPreState_pos hx t₀).le
  have hxStar : 0 ≤ xStar := ge_of_tendsto' htend (preStateSeq_nonneg hF hx₀)
  have hT : 0 < Φ xStar := hΦ xStar hxStar
  have hfp : returnMap a Φ F xStar = xStar :=
    returnMap_eq_self_of_tendsto_preStateSeq hΦ_cont hF_cont htend
  have hfp_eq : xStar = oneCycleFixedPt a (Φ xStar) (F xStar) :=
    (fixedPt_returnMap_iff_eq_oneCycleFixedPt ha hT).mp hfp
  obtain ⟨hMin, hMax⟩ := isCorridorSpanning_iff.mp hspan
  rw [← oneCycleFixedPt_def] at hMin
  have hxStar_eq : xStar = xMin := hfp_eq.trans hMin.symm
  have hpost_eq : xStar + F xStar = xMax := by
    nth_rw 1 [hfp_eq]
    rw [oneCycleFixedPt_add_eq ha hT, ← hMax]
  have hlim := liminf_limsup_closedLoopSol_of_tendsto_preStateSeq ha hx hΦ hF hΦ_cont hF_cont htend
  exact ⟨hlim.1.trans hxStar_eq, hlim.2.trans hpost_eq⟩

/-- Any closed-loop trajectory whose sampled pre-impulse states converge to a corridor-spanning
$1$-cycle fixed point $x_*$ satisfies the steady-state corridor condition
`SatisfiesSteadyStateCorridor xMin xMax`. -/
theorem satisfiesSteadyStateCorridor_of_tendsto_corridorSpanning {a xMin xMax : ℝ}
    {Φ F : ℝ → ℝ} {x_init t₀ xStar : ℝ} (ha : a < 0) (hx : 0 < x_init)
    (hΦ : ∀ x ≥ 0, 0 < Φ x) (hF : ∀ x ≥ 0, 0 < F x)
    (hΦ_cont : ContinuousAt Φ xStar) (hF_cont : ContinuousAt F xStar)
    (htend : Tendsto (preStateSeq a Φ F (initialPreState a x_init t₀)) atTop (𝓝 xStar))
    (hspan : IsCorridorSpanning a xMin xMax (Φ xStar) (F xStar)) :
    SatisfiesSteadyStateCorridor xMin xMax (closedLoopSol a Φ F x_init t₀) := by
  have hlim := liminf_limsup_closedLoopSol_of_tendsto_corridorSpanning ha hx hΦ hF hΦ_cont hF_cont
    htend hspan
  exact satisfiesSteadyStateCorridor_iff.mpr ⟨hlim.1.ge, hlim.2.le⟩

/-! ### 2. Lebesgue FTC contraction bridge and global exponential convergence -/

/-- Lebesgue fundamental theorem of calculus estimate for `returnMap`: if $\Phi$ and $F$ are
locally Lipschitz on a convex set $s \subseteq \mathbb{R}$ and $|Q'(x)| \le q$ for almost every
$x \in s$, then $|Q(x_2) - Q(x_1)| \le q |x_2 - x_1|$ for all $x_1, x_2 \in s$. -/
theorem abs_returnMap_sub_le_of_locallyLipschitzOn_ae_abs_deriv_le {a q : ℝ} {Φ F : ℝ → ℝ}
    {s : Set ℝ} (hs : Convex ℝ s) (hΦ : LocallyLipschitzOn s Φ) (hF : LocallyLipschitzOn s F)
    (hderiv : ∀ᵐ x ∂MeasureTheory.volume, x ∈ s → |deriv (returnMap a Φ F) x| ≤ q)
    {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ s) (hx₂ : x₂ ∈ s) :
    |returnMap a Φ F x₂ - returnMap a Φ F x₁| ≤ q * |x₂ - x₁| := by
  have hsub : Set.uIcc x₁ x₂ ⊆ s := hs.ordConnected.uIcc_subset hx₁ hx₂
  have hac :=
    absolutelyContinuousOnInterval_returnMap (locallyLipschitzOn_returnMap (a := a) hΦ hF) hsub
  rw [← hac.integral_deriv_eq_sub, ← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le_const_ae ?_
  filter_upwards [hderiv] with x hx hx_mem
  rw [Real.norm_eq_abs]
  exact hx (hsub (Set.uIoc_subset_uIcc hx_mem))

/-- If $\Phi$ and $F$ are locally Lipschitz on a convex set $s \subseteq \mathbb{R}$ and
$|Q'(x)| \le q$ for almost every $x \in s$, then `returnMap a Φ F` is Lipschitz on $s$ with
constant `Real.toNNReal q`. -/
theorem lipschitzOnWith_returnMap_of_locallyLipschitzOn_ae_abs_deriv_le {a q : ℝ} {Φ F : ℝ → ℝ}
    {s : Set ℝ} (hs : Convex ℝ s) (hΦ : LocallyLipschitzOn s Φ) (hF : LocallyLipschitzOn s F)
    (hderiv : ∀ᵐ x ∂MeasureTheory.volume, x ∈ s → |deriv (returnMap a Φ F) x| ≤ q) :
    LipschitzOnWith (Real.toNNReal q) (returnMap a Φ F) s := by
  refine LipschitzOnWith.of_dist_le_mul fun x₁ hx₁ x₂ hx₂ ↦ ?_
  simp only [Real.dist_eq]
  calc
    |returnMap a Φ F x₁ - returnMap a Φ F x₂| ≤ q * |x₁ - x₂| :=
      abs_returnMap_sub_le_of_locallyLipschitzOn_ae_abs_deriv_le hs hΦ hF hderiv hx₂ hx₁
    _ ≤ (Real.toNNReal q : ℝ) * |x₁ - x₂| :=
      mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal q) (abs_nonneg _)

/-- Nonnegativity of the almost-everywhere derivative bound $q$ on any convex set containing two
distinct points. -/
private lemma nonneg_of_locallyLipschitzOn_ae_abs_deriv_le {a q : ℝ} {Φ F : ℝ → ℝ} {s : Set ℝ}
    {x₁ x₂ : ℝ} (hs : Convex ℝ s) (hΦ : LocallyLipschitzOn s Φ) (hF : LocallyLipschitzOn s F)
    (hderiv : ∀ᵐ x ∂MeasureTheory.volume, x ∈ s → |deriv (returnMap a Φ F) x| ≤ q)
    (hx₁ : x₁ ∈ s) (hx₂ : x₂ ∈ s) (hlt : x₁ < x₂) :
    0 ≤ q := by
  have hle := abs_returnMap_sub_le_of_locallyLipschitzOn_ae_abs_deriv_le hs hΦ hF hderiv hx₁ hx₂
  have hpos : 0 < |x₂ - x₁| := abs_pos.mpr (sub_ne_zero.mpr hlt.ne')
  exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hle) hpos

/-- Global Banach contraction fixed-point theorem for `returnMap` on $[0, \infty)$: if $F > 0$ on
$[0, \infty)$, $\Phi$ and $F$ are locally Lipschitz on $[0, \infty)$, and $|Q'(x)| \le q < 1$ for
almost all $x \ge 0$, then `returnMap a Φ F` has a unique fixed point on $[0, \infty)$. -/
theorem existsUnique_fixedPt_returnMap_of_ae_abs_deriv_le {a q : ℝ} {Φ F : ℝ → ℝ}
    (hF_pos : ∀ x ≥ 0, 0 < F x)
    (hΦ_lip : LocallyLipschitzOn (Set.Ici 0) Φ)
    (hF_lip : LocallyLipschitzOn (Set.Ici 0) F)
    (hq1 : q < 1)
    (hderiv : ∀ᵐ x ∂MeasureTheory.volume, 0 ≤ x → |deriv (returnMap a Φ F) x| ≤ q) :
    ∃! xStar : ℝ, 0 ≤ xStar ∧ returnMap a Φ F xStar = xStar := by
  have hmaps : Set.MapsTo (returnMap a Φ F) (Set.Ici 0) (Set.Ici 0) :=
    fun x hx ↦ (returnMap_pos hx (hF_pos x hx)).le
  have hlip := lipschitzOnWith_returnMap_of_locallyLipschitzOn_ae_abs_deriv_le (convex_Ici 0)
    hΦ_lip hF_lip hderiv
  have hK : Real.toNNReal q < 1 := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_one, Real.coe_toNNReal']
    exact max_lt hq1 zero_lt_one
  have hcontr : ContractingWith (Real.toNNReal q)
      (hmaps.restrict (returnMap a Φ F) (Set.Ici 0) (Set.Ici 0)) := by
    refine ⟨hK, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    simpa only [Subtype.dist_eq, MapsTo.val_restrict_apply] using hlip.dist_le_mul x.1 x.2 y.1 y.2
  obtain ⟨xStar, hxStar, hfp, -, -⟩ :=
    hcontr.exists_fixedPoint' isClosed_Ici.isComplete hmaps (le_rfl : (0 : ℝ) ∈ Set.Ici 0)
      (edist_ne_top _ _)
  refine ⟨xStar, ⟨hxStar, hfp⟩, fun y ⟨hy0, hyfp⟩ ↦ ?_⟩
  have hsub := abs_returnMap_sub_le_of_locallyLipschitzOn_ae_abs_deriv_le (convex_Ici 0)
    hΦ_lip hF_lip hderiv hxStar hy0
  rw [hfp, hyfp] at hsub
  by_contra hne
  have hpos : 0 < |y - xStar| := abs_pos.mpr (sub_ne_zero.mpr hne)
  linarith [mul_lt_mul_of_pos_right hq1 hpos]

/-- Under the global contraction hypotheses on $[0, \infty)$, the unique nonnegative fixed point of
`returnMap` is strictly positive, so `returnMap` has a unique positive fixed point. -/
theorem existsUnique_pos_fixedPt_returnMap_of_ae_abs_deriv_le {a q : ℝ} {Φ F : ℝ → ℝ}
    (hF_pos : ∀ x ≥ 0, 0 < F x)
    (hΦ_lip : LocallyLipschitzOn (Set.Ici 0) Φ)
    (hF_lip : LocallyLipschitzOn (Set.Ici 0) F)
    (hq1 : q < 1)
    (hderiv : ∀ᵐ x ∂MeasureTheory.volume, 0 ≤ x → |deriv (returnMap a Φ F) x| ≤ q) :
    ∃! xStar : ℝ, 0 < xStar ∧ returnMap a Φ F xStar = xStar := by
  obtain ⟨xStar, ⟨hx0, hfp⟩, huniq⟩ :=
    existsUnique_fixedPt_returnMap_of_ae_abs_deriv_le hF_pos hΦ_lip hF_lip hq1 hderiv
  have hxpos : 0 < xStar := by
    rw [← hfp]
    exact returnMap_pos hx0 (hF_pos xStar hx0)
  exact ⟨xStar, ⟨hxpos, hfp⟩, fun y ⟨hypos, hyfp⟩ ↦ huniq y ⟨hypos.le, hyfp⟩⟩

/-- Global geometric error bound $|x_n - x_*| \le q^n |x_0 - x_*|$ for `preStateSeq` under an
almost-everywhere derivative bound $|Q'(x)| \le q$ on $[0, \infty)$. -/
theorem abs_preStateSeq_sub_le_pow_mul {a q : ℝ} {Φ F : ℝ → ℝ}
    (hF_pos : ∀ x ≥ 0, 0 < F x)
    (hΦ_lip : LocallyLipschitzOn (Set.Ici 0) Φ)
    (hF_lip : LocallyLipschitzOn (Set.Ici 0) F)
    (hderiv : ∀ᵐ x ∂MeasureTheory.volume, 0 ≤ x → |deriv (returnMap a Φ F) x| ≤ q)
    {xStar : ℝ} (hxStar : 0 ≤ xStar) (hfp : returnMap a Φ F xStar = xStar)
    {x₀ : ℝ} (hx₀ : 0 ≤ x₀) :
    ∀ n : ℕ, |preStateSeq a Φ F x₀ n - xStar| ≤ q ^ n * |x₀ - xStar| := by
  have hq0 : 0 ≤ q :=
    nonneg_of_locallyLipschitzOn_ae_abs_deriv_le (convex_Ici 0) hΦ_lip hF_lip hderiv
      (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ( zero_le_one : (1 : ℝ) ∈ Set.Ici 0) zero_lt_one
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [preStateSeq_succ]
    nth_rw 1 [← hfp]
    have hxn : 0 ≤ preStateSeq a Φ F x₀ n := preStateSeq_nonneg hF_pos hx₀ n
    calc
      |returnMap a Φ F (preStateSeq a Φ F x₀ n) - returnMap a Φ F xStar| ≤
          q * |preStateSeq a Φ F x₀ n - xStar| :=
        abs_returnMap_sub_le_of_locallyLipschitzOn_ae_abs_deriv_le (convex_Ici 0)
          hΦ_lip hF_lip hderiv hxStar hxn
      _ ≤ q * (q ^ n * |x₀ - xStar|) := mul_le_mul_of_nonneg_left ih hq0
      _ = q ^ (n + 1) * |x₀ - xStar| := by rw [pow_succ', mul_assoc]

/-- Asymptotic exponential rate $(x_n - x_*) = O(q^n)$ along `atTop` under an almost-everywhere
derivative bound $|Q'(x)| \le q$ on $[0, \infty)$. -/
theorem isBigO_preStateSeq_sub_pow {a q : ℝ} {Φ F : ℝ → ℝ}
    (hF_pos : ∀ x ≥ 0, 0 < F x)
    (hΦ_lip : LocallyLipschitzOn (Set.Ici 0) Φ)
    (hF_lip : LocallyLipschitzOn (Set.Ici 0) F)
    (hderiv : ∀ᵐ x ∂MeasureTheory.volume, 0 ≤ x → |deriv (returnMap a Φ F) x| ≤ q)
    {xStar : ℝ} (hxStar : 0 ≤ xStar) (hfp : returnMap a Φ F xStar = xStar)
    {x₀ : ℝ} (hx₀ : 0 ≤ x₀) :
    (fun n ↦ preStateSeq a Φ F x₀ n - xStar) =O[atTop] (fun n ↦ q ^ n) := by
  have hq0 : 0 ≤ q :=
    nonneg_of_locallyLipschitzOn_ae_abs_deriv_le (convex_Ici 0) hΦ_lip hF_lip hderiv
      (le_rfl : (0 : ℝ) ∈ Set.Ici 0) (zero_le_one : (1 : ℝ) ∈ Set.Ici 0) zero_lt_one
  refine IsBigO.of_bound |x₀ - xStar| (Filter.Eventually.of_forall fun n ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hq0 n), mul_comm]
  exact abs_preStateSeq_sub_le_pow_mul hF_pos hΦ_lip hF_lip hderiv hxStar hfp hx₀ n

/-- Global convergence $x_n \to x_*$ from every $x_0 \ge 0$ when $|Q'(x)| \le q < 1$ a.e. on
$[0, \infty)$. -/
theorem tendsto_preStateSeq_of_ae_abs_deriv_le {a q : ℝ} {Φ F : ℝ → ℝ}
    (hF_pos : ∀ x ≥ 0, 0 < F x)
    (hΦ_lip : LocallyLipschitzOn (Set.Ici 0) Φ)
    (hF_lip : LocallyLipschitzOn (Set.Ici 0) F)
    (hq1 : q < 1)
    (hderiv : ∀ᵐ x ∂MeasureTheory.volume, 0 ≤ x → |deriv (returnMap a Φ F) x| ≤ q)
    {xStar : ℝ} (hxStar : 0 ≤ xStar) (hfp : returnMap a Φ F xStar = xStar)
    {x₀ : ℝ} (hx₀ : 0 ≤ x₀) :
    Tendsto (preStateSeq a Φ F x₀) atTop (𝓝 xStar) := by
  have hq0 : 0 ≤ q :=
    nonneg_of_locallyLipschitzOn_ae_abs_deriv_le (convex_Ici 0) hΦ_lip hF_lip hderiv
      (le_rfl : (0 : ℝ) ∈ Set.Ici 0) (zero_le_one : (1 : ℝ) ∈ Set.Ici 0) zero_lt_one
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g := fun n ↦ q ^ n * |x₀ - xStar|) (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ?_
  · rw [Real.norm_eq_abs]
    exact abs_preStateSeq_sub_le_pow_mul hF_pos hΦ_lip hF_lip hderiv hxStar hfp hx₀ n
  · simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const |x₀ - xStar|

/-- Global attraction of every admissible closed-loop trajectory ($x_{\mathrm{init}} > 0$) to the
$1$-cycle associated with $x_*$ when $|Q'(x)| \le q < 1$ a.e. on $[0, \infty)$. -/
theorem isAttractedToOneCycle_of_ae_abs_deriv_le {a q : ℝ} {Φ F : ℝ → ℝ}
    (hΦ_pos : ∀ x ≥ 0, 0 < Φ x)
    (hF_pos : ∀ x ≥ 0, 0 < F x)
    (hΦ_lip : LocallyLipschitzOn (Set.Ici 0) Φ)
    (hF_lip : LocallyLipschitzOn (Set.Ici 0) F)
    (hq1 : q < 1)
    (hderiv : ∀ᵐ x ∂MeasureTheory.volume, 0 ≤ x → |deriv (returnMap a Φ F) x| ≤ q)
    {xStar : ℝ} (hxStar : 0 ≤ xStar) (hfp : returnMap a Φ F xStar = xStar)
    {x_init : ℝ} (hx : 0 < x_init) (t₀ : ℝ) :
    IsAttractedToOneCycle a Φ F x_init t₀ xStar := by
  have hxStar_pos : 0 < xStar := by
    rw [← hfp]
    exact returnMap_pos hxStar (hF_pos xStar hxStar)
  have hnhds : Set.Ici 0 ∈ 𝓝 xStar := Ici_mem_nhds hxStar_pos
  have hΦ_cont : ContinuousAt Φ xStar := hΦ_lip.continuousOn.continuousAt hnhds
  have hF_cont : ContinuousAt F xStar := hF_lip.continuousOn.continuousAt hnhds
  exact isAttractedToOneCycle_of_tendsto_preStateSeq hx hΦ_pos hF_pos hΦ_cont hF_cont
    (tendsto_preStateSeq_of_ae_abs_deriv_le hF_pos hΦ_lip hF_lip hq1 hderiv hxStar hfp
      (initialPreState_pos hx t₀).le)

/-- Combined global stability theorem under $|Q'(x)| \le q < 1$ a.e. on $[0, \infty)$: `returnMap`
has a unique nonnegative fixed point $x_*$ (which is strictly positive), and every admissible
closed-loop trajectory converges to the $1$-cycle associated with $x_*$ at exponential rate
$O(q^n)$. -/
theorem existsUnique_fixedPt_and_attracted_of_ae_abs_deriv_le {a q : ℝ} {Φ F : ℝ → ℝ}
    (hΦ_pos : ∀ x ≥ 0, 0 < Φ x)
    (hF_pos : ∀ x ≥ 0, 0 < F x)
    (hΦ_lip : LocallyLipschitzOn (Set.Ici 0) Φ)
    (hF_lip : LocallyLipschitzOn (Set.Ici 0) F)
    (hq1 : q < 1)
    (hderiv : ∀ᵐ x ∂MeasureTheory.volume, 0 ≤ x → |deriv (returnMap a Φ F) x| ≤ q) :
    ∃! xStar : ℝ, 0 ≤ xStar ∧ returnMap a Φ F xStar = xStar ∧
      0 < xStar ∧
      ∀ x_init > 0, ∀ t₀ : ℝ,
        IsAttractedToOneCycle a Φ F x_init t₀ xStar ∧
          (fun n ↦ preStateSeq a Φ F (initialPreState a x_init t₀) n - xStar) =O[atTop]
            (fun n ↦ q ^ n) := by
  obtain ⟨xStar, ⟨hx0, hfp⟩, huniq⟩ :=
    existsUnique_fixedPt_returnMap_of_ae_abs_deriv_le hF_pos hΦ_lip hF_lip hq1 hderiv
  have hxpos : 0 < xStar := by
    rw [← hfp]
    exact returnMap_pos hx0 (hF_pos xStar hx0)
  refine ⟨xStar, ⟨hx0, hfp, hxpos, fun x_init hx t₀ ↦
    ⟨isAttractedToOneCycle_of_ae_abs_deriv_le hΦ_pos hF_pos hΦ_lip hF_lip hq1 hderiv hx0 hfp hx t₀,
      isBigO_preStateSeq_sub_pow hF_pos hΦ_lip hF_lip hderiv hx0 hfp
        (initialPreState_pos hx t₀).le⟩⟩,
    fun y ⟨hy0, hyfp, _, _⟩ ↦ huniq y ⟨hy0, hyfp⟩⟩

/-! ### 3. Local exponential convergence via contraction on $[x_* - \delta, x_* + \delta]$ -/

/-- Interval membership characterization
$x \in [x_* - r, x_* + r] \leftrightarrow |x - x_*| \le r$. -/
private lemma mem_Icc_sub_add_iff_abs_sub_le {x xStar r : ℝ} :
    x ∈ Set.Icc (xStar - r) (xStar + r) ↔ |x - xStar| ≤ r := by
  rw [Set.mem_Icc, abs_sub_le_iff]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Forward invariance of $I = [x_* - \delta, x_* + \delta]$ under `returnMap` when $x_*$ is a
fixed point and $|Q'(x)| \le q < 1$ a.e. on $I$. -/
theorem mapsTo_returnMap_Icc_of_local_contraction {a q xStar δ : ℝ} {Φ F : ℝ → ℝ}
    (hfp : returnMap a Φ F xStar = xStar) (hδ : 0 < δ)
    (hΦ_lip : LocallyLipschitzOn (Set.Icc (xStar - δ) (xStar + δ)) Φ)
    (hF_lip : LocallyLipschitzOn (Set.Icc (xStar - δ) (xStar + δ)) F)
    (hq1 : q < 1)
    (hderiv : ∀ᵐ x ∂MeasureTheory.volume,
      x ∈ Set.Icc (xStar - δ) (xStar + δ) → |deriv (returnMap a Φ F) x| ≤ q) :
    Set.MapsTo (returnMap a Φ F)
      (Set.Icc (xStar - δ) (xStar + δ)) (Set.Icc (xStar - δ) (xStar + δ)) := by
  intro x hx
  rw [mem_Icc_sub_add_iff_abs_sub_le] at hx ⊢
  have hxStar_mem : xStar ∈ Set.Icc (xStar - δ) (xStar + δ) := ⟨by linarith, by linarith⟩
  rw [← hfp]
  calc
    |returnMap a Φ F x - returnMap a Φ F xStar| ≤ q * |x - xStar| :=
      abs_returnMap_sub_le_of_locallyLipschitzOn_ae_abs_deriv_le (convex_Icc _ _)
        hΦ_lip hF_lip hderiv hxStar_mem (mem_Icc_sub_add_iff_abs_sub_le.mpr hx)
    _ ≤ 1 * |x - xStar| := mul_le_mul_of_nonneg_right hq1.le (abs_nonneg _)
    _ ≤ δ := by linarith

/-- Every iterate $x_n$ starting in $I = [x_* - \delta, x_* + \delta]$ remains in $I$ under the
local contraction hypothesis. -/
theorem preStateSeq_mem_Icc_of_local_contraction {a q xStar δ : ℝ} {Φ F : ℝ → ℝ}
    (hfp : returnMap a Φ F xStar = xStar) (hδ : 0 < δ)
    (hΦ_lip : LocallyLipschitzOn (Set.Icc (xStar - δ) (xStar + δ)) Φ)
    (hF_lip : LocallyLipschitzOn (Set.Icc (xStar - δ) (xStar + δ)) F)
    (hq1 : q < 1)
    (hderiv : ∀ᵐ x ∂MeasureTheory.volume,
      x ∈ Set.Icc (xStar - δ) (xStar + δ) → |deriv (returnMap a Φ F) x| ≤ q)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc (xStar - δ) (xStar + δ)) :
    ∀ n : ℕ, preStateSeq a Φ F x₀ n ∈ Set.Icc (xStar - δ) (xStar + δ)
  | 0 => by rwa [preStateSeq_zero]
  | n + 1 => by
      rw [preStateSeq_succ]
      exact mapsTo_returnMap_Icc_of_local_contraction hfp hδ hΦ_lip hF_lip hq1 hderiv
        (preStateSeq_mem_Icc_of_local_contraction hfp hδ hΦ_lip hF_lip hq1 hderiv hx₀ n)

/-- Local geometric error bound $|x_n - x_*| \le q^n |x_0 - x_*|$ for initial pre-impulse states
$x_0 \in [x_* - \delta, x_* + \delta]$. -/
theorem abs_preStateSeq_sub_le_pow_of_mem_Icc {a q xStar δ : ℝ} {Φ F : ℝ → ℝ}
    (hfp : returnMap a Φ F xStar = xStar) (hδ : 0 < δ)
    (hΦ_lip : LocallyLipschitzOn (Set.Icc (xStar - δ) (xStar + δ)) Φ)
    (hF_lip : LocallyLipschitzOn (Set.Icc (xStar - δ) (xStar + δ)) F)
    (hq1 : q < 1)
    (hderiv : ∀ᵐ x ∂MeasureTheory.volume,
      x ∈ Set.Icc (xStar - δ) (xStar + δ) → |deriv (returnMap a Φ F) x| ≤ q)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc (xStar - δ) (xStar + δ)) :
    ∀ n : ℕ, |preStateSeq a Φ F x₀ n - xStar| ≤ q ^ n * |x₀ - xStar| := by
  have hxStar_mem : xStar ∈ Set.Icc (xStar - δ) (xStar + δ) := ⟨by linarith, by linarith⟩
  have hq0 : 0 ≤ q :=
    nonneg_of_locallyLipschitzOn_ae_abs_deriv_le (convex_Icc _ _) hΦ_lip hF_lip hderiv
      ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [preStateSeq_succ]
    nth_rw 1 [← hfp]
    have hxn := preStateSeq_mem_Icc_of_local_contraction hfp hδ hΦ_lip hF_lip hq1 hderiv hx₀ n
    calc
      |returnMap a Φ F (preStateSeq a Φ F x₀ n) - returnMap a Φ F xStar| ≤
          q * |preStateSeq a Φ F x₀ n - xStar| :=
        abs_returnMap_sub_le_of_locallyLipschitzOn_ae_abs_deriv_le (convex_Icc _ _)
          hΦ_lip hF_lip hderiv hxStar_mem hxn
      _ ≤ q * (q ^ n * |x₀ - xStar|) := mul_le_mul_of_nonneg_left ih hq0
      _ = q ^ (n + 1) * |x₀ - xStar| := by rw [pow_succ', mul_assoc]

/-- Local asymptotic exponential rate $(x_n - x_*) = O(q^n)$ for
$x_0 \in [x_* - \delta, x_* + \delta]$. -/
theorem isBigO_preStateSeq_sub_of_mem_Icc {a q xStar δ : ℝ} {Φ F : ℝ → ℝ}
    (hfp : returnMap a Φ F xStar = xStar) (hδ : 0 < δ)
    (hΦ_lip : LocallyLipschitzOn (Set.Icc (xStar - δ) (xStar + δ)) Φ)
    (hF_lip : LocallyLipschitzOn (Set.Icc (xStar - δ) (xStar + δ)) F)
    (hq1 : q < 1)
    (hderiv : ∀ᵐ x ∂MeasureTheory.volume,
      x ∈ Set.Icc (xStar - δ) (xStar + δ) → |deriv (returnMap a Φ F) x| ≤ q)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc (xStar - δ) (xStar + δ)) :
    (fun n ↦ preStateSeq a Φ F x₀ n - xStar) =O[atTop] (fun n ↦ q ^ n) := by
  have hq0 : 0 ≤ q :=
    nonneg_of_locallyLipschitzOn_ae_abs_deriv_le (convex_Icc _ _) hΦ_lip hF_lip hderiv
      ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  refine IsBigO.of_bound |x₀ - xStar| (Filter.Eventually.of_forall fun n ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hq0 n), mul_comm]
  exact abs_preStateSeq_sub_le_pow_of_mem_Icc hfp hδ hΦ_lip hF_lip hq1 hderiv hx₀ n

/-- Local convergence $x_n \to x_*$ for every $x_0 \in [x_* - \delta, x_* + \delta]$ under
$|Q'(x)| \le q < 1$ a.e. on $[x_* - \delta, x_* + \delta]$. -/
theorem tendsto_preStateSeq_of_mem_Icc {a q xStar δ : ℝ} {Φ F : ℝ → ℝ}
    (hfp : returnMap a Φ F xStar = xStar) (hδ : 0 < δ)
    (hΦ_lip : LocallyLipschitzOn (Set.Icc (xStar - δ) (xStar + δ)) Φ)
    (hF_lip : LocallyLipschitzOn (Set.Icc (xStar - δ) (xStar + δ)) F)
    (hq1 : q < 1)
    (hderiv : ∀ᵐ x ∂MeasureTheory.volume,
      x ∈ Set.Icc (xStar - δ) (xStar + δ) → |deriv (returnMap a Φ F) x| ≤ q)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc (xStar - δ) (xStar + δ)) :
    Tendsto (preStateSeq a Φ F x₀) atTop (𝓝 xStar) := by
  have hq0 : 0 ≤ q :=
    nonneg_of_locallyLipschitzOn_ae_abs_deriv_le (convex_Icc _ _) hΦ_lip hF_lip hderiv
      ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g := fun n ↦ q ^ n * |x₀ - xStar|) (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ?_
  · rw [Real.norm_eq_abs]
    exact abs_preStateSeq_sub_le_pow_of_mem_Icc hfp hδ hΦ_lip hF_lip hq1 hderiv hx₀ n
  · simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const |x₀ - xStar|

/-- Local attraction to the $1$-cycle for any closed-loop trajectory whose initial pre-impulse
state $x_0 = \mathrm{initialPreState}\; a\; x_{\mathrm{init}}\; t_0$ lies in
$[x_* - \delta, x_* + \delta]$. -/
theorem isAttractedToOneCycle_of_mem_Icc {a q xStar δ : ℝ} {Φ F : ℝ → ℝ}
    (hfp : returnMap a Φ F xStar = xStar) (hδ : 0 < δ)
    (hΦ_lip : LocallyLipschitzOn (Set.Icc (xStar - δ) (xStar + δ)) Φ)
    (hF_lip : LocallyLipschitzOn (Set.Icc (xStar - δ) (xStar + δ)) F)
    (hq1 : q < 1)
    (hderiv : ∀ᵐ x ∂MeasureTheory.volume,
      x ∈ Set.Icc (xStar - δ) (xStar + δ) → |deriv (returnMap a Φ F) x| ≤ q)
    {x_init t₀ : ℝ} (hx : 0 < x_init)
    (hΦ_pos : ∀ x ≥ 0, 0 < Φ x) (hF_pos : ∀ x ≥ 0, 0 < F x)
    (hx₀ : initialPreState a x_init t₀ ∈ Set.Icc (xStar - δ) (xStar + δ)) :
    IsAttractedToOneCycle a Φ F x_init t₀ xStar := by
  have hnhds : Set.Icc (xStar - δ) (xStar + δ) ∈ 𝓝 xStar :=
    Icc_mem_nhds (by linarith) (by linarith)
  have hΦ_cont : ContinuousAt Φ xStar := hΦ_lip.continuousOn.continuousAt hnhds
  have hF_cont : ContinuousAt F xStar := hF_lip.continuousOn.continuousAt hnhds
  exact isAttractedToOneCycle_of_tendsto_preStateSeq hx hΦ_pos hF_pos hΦ_cont hF_cont
    (tendsto_preStateSeq_of_mem_Icc hfp hδ hΦ_lip hF_lip hq1 hderiv hx₀)

/-- If $\Phi$ and $F$ are $C^n$ at $x$, then `returnMap a Φ F` is $C^n$ at $x$. -/
theorem contDiffAt_returnMap {a : ℝ} {Φ F : ℝ → ℝ} {n : ℕ∞ω} {x : ℝ}
    (hΦ : ContDiffAt ℝ n Φ x) (hF : ContDiffAt ℝ n F x) :
    ContDiffAt ℝ n (returnMap a Φ F) x := by
  have heq : returnMap a Φ F = fun y ↦ Real.exp (a * Φ y) * (y + F y) :=
    funext (returnMap_def a Φ F)
  rw [heq]
  exact (Real.contDiff_exp.contDiffAt.comp x (contDiffAt_const.mul hΦ)).mul
    (contDiffAt_id.add hF)

/-- If $\Phi$ and $F$ are $C^n$ on $s$, then `returnMap a Φ F` is $C^n$ on $s$. -/
theorem contDiffOn_returnMap {a : ℝ} {Φ F : ℝ → ℝ} {n : ℕ∞ω} {s : Set ℝ}
    (hΦ : ContDiffOn ℝ n Φ s) (hF : ContDiffOn ℝ n F s) :
    ContDiffOn ℝ n (returnMap a Φ F) s := by
  have heq : returnMap a Φ F = fun y ↦ Real.exp (a * Φ y) * (y + F y) :=
    funext (returnMap_def a Φ F)
  rw [heq]
  exact (Real.contDiff_exp.comp_contDiffOn (contDiffOn_const.mul hΦ)).mul
    (contDiffOn_id.add hF)

/-- If $\Phi$ and $F$ are $C^1$ at $x_*$ and $|Q'(x_*)| < 1$, then there exist $\delta > 0$ and
$q \in [0, 1)$ such that $\Phi$ and $F$ are locally Lipschitz on $[x_* - \delta, x_* + \delta]$
and $|Q'(x)| \le q$ everywhere on $[x_* - \delta, x_* + \delta]$. -/
theorem exists_local_contraction_of_contDiffAt_abs_deriv_lt_one {a xStar : ℝ} {Φ F : ℝ → ℝ}
    (hΦ : ContDiffAt ℝ 1 Φ xStar) (hF : ContDiffAt ℝ 1 F xStar)
    (hderiv : |deriv (returnMap a Φ F) xStar| < 1) :
    ∃ δ > 0, ∃ q ∈ Set.Ico (0 : ℝ) 1,
      LocallyLipschitzOn (Set.Icc (xStar - δ) (xStar + δ)) Φ ∧
        LocallyLipschitzOn (Set.Icc (xStar - δ) (xStar + δ)) F ∧
        ∀ x ∈ Set.Icc (xStar - δ) (xStar + δ), |deriv (returnMap a Φ F) x| ≤ q := by
  obtain ⟨K₁, t₁, ht₁, hL₁⟩ := hΦ.exists_lipschitzOnWith
  obtain ⟨K₂, t₂, ht₂, hL₂⟩ := hF.exists_lipschitzOnWith
  have hQ : ContDiffAt ℝ 1 (returnMap a Φ F) xStar := contDiffAt_returnMap hΦ hF
  have hd_cont : ContinuousAt (deriv (returnMap a Φ F)) xStar :=
    (hQ.derivWithin (m := 0) (by norm_num)).continuousAt
  let q : ℝ := (|deriv (returnMap a Φ F) xStar| + 1) / 2
  have hq0 : 0 ≤ q := by
    dsimp only [q]
    linarith [abs_nonneg (deriv (returnMap a Φ F) xStar)]
  have hq1 : q < 1 := by dsimp only [q]; linarith
  have hlt_q : |deriv (returnMap a Φ F) xStar| < q := by dsimp only [q]; linarith
  have hev_q : {x | |deriv (returnMap a Φ F) x| < q} ∈ 𝓝 xStar :=
    (continuous_abs.continuousAt.comp hd_cont).eventually (gt_mem_nhds hlt_q)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (Filter.inter_mem ht₁ ht₂)
    hev_q)
  let δ := r / 2
  have hδ_pos : 0 < δ := half_pos hr_pos
  have hIcc_ball : Set.Icc (xStar - δ) (xStar + δ) ⊆ Metric.ball xStar r := by
    intro x hx
    rw [Metric.mem_ball, Real.dist_eq]
    have habs : |x - xStar| ≤ δ := mem_Icc_sub_add_iff_abs_sub_le.mp hx
    dsimp only [δ] at habs
    linarith
  have hsub₁ : Set.Icc (xStar - δ) (xStar + δ) ⊆ t₁ :=
    fun x hx ↦ ((hr_sub (hIcc_ball hx)).1).1
  have hsub₂ : Set.Icc (xStar - δ) (xStar + δ) ⊆ t₂ :=
    fun x hx ↦ ((hr_sub (hIcc_ball hx)).1).2
  refine ⟨δ, hδ_pos, q, ⟨hq0, hq1⟩,
    fun _ _ ↦ ⟨K₁, _, self_mem_nhdsWithin, hL₁.mono hsub₁⟩,
    fun _ _ ↦ ⟨K₂, _, self_mem_nhdsWithin, hL₂.mono hsub₂⟩,
    fun x hx ↦ ((hr_sub (hIcc_ball hx)).2).le⟩

/-! ### 4. Quadratic Taylor remainder, automatic flatness, and super-exponential convergence -/

/-- Quantitative $C^2$ Lagrange Taylor remainder bound: if $\Phi$ and $F$ are $C^2$ on
$I = [x_* - \delta, x_* + \delta]$ ($\delta > 0$), $Q(x_*) = x_*$, $Q'(x_*) = 0$, and
$|Q''(\xi)| \le M$ for every interior point $\xi \in (x_* - \delta, x_* + \delta)$, then
$|Q(x) - x_*| \le \frac{1}{2} M (x - x_*)^2$ for all $x \in I$. -/
theorem abs_returnMap_sub_le_half_mul_sq {a xStar δ M : ℝ} {Φ F : ℝ → ℝ}
    (hfp : returnMap a Φ F xStar = xStar)
    (hflat : deriv (returnMap a Φ F) xStar = 0)
    (hδ : 0 < δ)
    (hΦ : ContDiffOn ℝ 2 Φ (Set.Icc (xStar - δ) (xStar + δ)))
    (hF : ContDiffOn ℝ 2 F (Set.Icc (xStar - δ) (xStar + δ)))
    (hM : ∀ ξ ∈ Set.Ioo (xStar - δ) (xStar + δ), |deriv (deriv (returnMap a Φ F)) ξ| ≤ M)
    {x : ℝ} (hx : x ∈ Set.Icc (xStar - δ) (xStar + δ)) :
    |returnMap a Φ F x - xStar| ≤ 1 / 2 * M * (x - xStar) ^ 2 := by
  by_cases hne : xStar = x
  · subst hne
    rw [hfp, sub_self, abs_zero, sq, mul_zero, mul_zero]
  · set Q := returnMap a Φ F
    have hxStar_Ioo : xStar ∈ Set.Ioo (xStar - δ) (xStar + δ) := ⟨by linarith, by linarith⟩
    have hsub : Set.uIcc xStar x ⊆ Set.Icc (xStar - δ) (xStar + δ) :=
      (convex_Icc _ _).ordConnected.uIcc_subset ⟨hxStar_Ioo.1.le, hxStar_Ioo.2.le⟩ hx
    have hQ : ContDiffOn ℝ 2 Q (Set.uIcc xStar x) := (contDiffOn_returnMap hΦ hF).mono hsub
    obtain ⟨ξ, hξ_uIoo, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) hne hQ
    have hQ_at : ContDiffAt ℝ 2 Q xStar :=
      (contDiffOn_returnMap hΦ hF).contDiffAt (Icc_mem_nhds hxStar_Ioo.1 hxStar_Ioo.2)
    have hQ_diff : DifferentiableAt ℝ Q xStar :=
      (hQ_at.of_le (by norm_num)).differentiableAt one_ne_zero
    have hderiv_within : derivWithin Q (Set.uIcc xStar x) xStar = 0 := by
      rw [hQ_diff.derivWithin (uniqueDiffOn_uIcc hne xStar Set.left_mem_uIcc)]
      exact hflat
    have htaylor : taylorWithinEval Q 1 (Set.uIcc xStar x) xStar x = xStar := by
      rw [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_one, hderiv_within,
        smul_zero, add_zero, hfp]
    have hiter2 : iteratedDeriv 2 Q ξ = deriv (deriv Q) ξ := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    have hξ_Ioo : ξ ∈ Set.Ioo (xStar - δ) (xStar + δ) := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [Set.uIoo_of_lt hlt] at hξ_uIoo
        exact ⟨hxStar_Ioo.1.trans hξ_uIoo.1, hξ_uIoo.2.trans_le hx.2⟩
      · rw [Set.uIoo_of_gt hgt] at hξ_uIoo
        exact ⟨hx.1.trans_lt hξ_uIoo.1, hξ_uIoo.2.trans hxStar_Ioo.2⟩
    have hrem' : Q x - xStar = deriv (deriv Q) ξ * (x - xStar) ^ 2 / 2 := by
      rw [htaylor] at hrem
      simpa only [show 1 + 1 = 2 from rfl, hiter2, Nat.factorial_two, Nat.cast_ofNat] using hrem
    rw [hrem']
    have hsq_nonneg : 0 ≤ (x - xStar) ^ 2 := sq_nonneg _
    calc
      |deriv (deriv Q) ξ * (x - xStar) ^ 2 / 2| =
          1 / 2 * |deriv (deriv Q) ξ| * (x - xStar) ^ 2 := by
        rw [abs_div, abs_mul, abs_of_nonneg hsq_nonneg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        ring
      _ ≤ 1 / 2 * M * (x - xStar) ^ 2 := by
        have h1 : 1 / 2 * |deriv (deriv Q) ξ| ≤ 1 / 2 * M :=
          mul_le_mul_of_nonneg_left (hM ξ hξ_Ioo) (by norm_num)
        exact mul_le_mul_of_nonneg_right h1 hsq_nonneg

/-- Nonemptiness guard for the image of $|Q''|$ on $[x_* - \delta, x_* + \delta]$
($\delta \ge 0$). -/
theorem nonempty_image_abs_deriv_deriv_returnMap_Icc {a xStar δ : ℝ} (Φ F : ℝ → ℝ) (hδ : 0 ≤ δ) :
    ((fun ξ ↦ |deriv (deriv (returnMap a Φ F)) ξ|) ''
      Set.Icc (xStar - δ) (xStar + δ)).Nonempty :=
  (Set.nonempty_Icc.mpr (by linarith)).image _

/-- Upper boundedness guard for the image of $|Q''|$ on $[x_* - \delta, x_* + \delta]$ when $\Phi$
and $F$ are $C^2$ on an open neighborhood $u \supseteq [x_* - \delta, x_* + \delta]$. -/
theorem bddAbove_image_abs_deriv_deriv_returnMap_Icc {a xStar δ : ℝ} {Φ F : ℝ → ℝ} {u : Set ℝ}
    (hu : IsOpen u) (hsub : Set.Icc (xStar - δ) (xStar + δ) ⊆ u)
    (hΦ : ContDiffOn ℝ 2 Φ u) (hF : ContDiffOn ℝ 2 F u) :
    BddAbove ((fun ξ ↦ |deriv (deriv (returnMap a Φ F)) ξ|) ''
      Set.Icc (xStar - δ) (xStar + δ)) := by
  have hQ : ContDiffOn ℝ 2 (returnMap a Φ F) u := contDiffOn_returnMap hΦ hF
  have hd1 : ContDiffOn ℝ 1 (deriv (returnMap a Φ F)) u :=
    hQ.deriv_of_isOpen hu (by norm_num)
  have hd2 : ContinuousOn (deriv (deriv (returnMap a Φ F))) u :=
    hd1.continuousOn_deriv_of_isOpen hu le_rfl
  have hcont : ContinuousOn (fun ξ ↦ |deriv (deriv (returnMap a Φ F)) ξ|)
      (Set.Icc (xStar - δ) (xStar + δ)) :=
    continuous_abs.comp_continuousOn (hd2.mono hsub)
  exact (isCompact_Icc.image_of_continuousOn hcont).bddAbove

/-- Explicit supremum Taylor remainder bound
$|Q(x) - x_*| \le \frac{1}{2} (\sup_{\xi \in I} |Q''(\xi)|) (x - x_*)^2$ on
$I = [x_* - \delta, x_* + \delta]$ when $\Phi$ and $F$ are $C^2$ on an open set containing $I$,
$Q(x_*) = x_*$, and $Q'(x_*) = 0$. -/
theorem abs_returnMap_sub_le_half_sSup_sq {a xStar δ : ℝ} {Φ F : ℝ → ℝ} {u : Set ℝ}
    (hfp : returnMap a Φ F xStar = xStar)
    (hflat : deriv (returnMap a Φ F) xStar = 0)
    (hδ : 0 < δ) (hu : IsOpen u) (hsub : Set.Icc (xStar - δ) (xStar + δ) ⊆ u)
    (hΦ : ContDiffOn ℝ 2 Φ u) (hF : ContDiffOn ℝ 2 F u)
    {x : ℝ} (hx : x ∈ Set.Icc (xStar - δ) (xStar + δ)) :
    |returnMap a Φ F x - xStar| ≤
      1 / 2 *
        sSup ((fun ξ ↦ |deriv (deriv (returnMap a Φ F)) ξ|) '' Set.Icc (xStar - δ) (xStar + δ)) *
        (x - xStar) ^ 2 := by
  have hbdd := bddAbove_image_abs_deriv_deriv_returnMap_Icc (a := a) hu hsub hΦ hF
  refine abs_returnMap_sub_le_half_mul_sq hfp hflat hδ (hΦ.mono hsub) (hF.mono hsub)
    (fun ξ hξ ↦ ?_) hx
  exact le_csSup hbdd ⟨ξ, ⟨hξ.1.le, hξ.2.le⟩, rfl⟩

/-- If $\Phi$ and $F$ are $C^2$ at $x_*$ and $Q'(x_*) = 0$, then there exist $\delta > 0$ and
$\alpha > 0$ such that $|Q(x) - Q(x_*)| \le \alpha (x - x_*)^2$ for all
$x \in [x_* - \delta, x_* + \delta]$. -/
theorem exists_sq_bound_of_contDiffAt_two_deriv_zero {a xStar : ℝ} {Φ F : ℝ → ℝ}
    (hflat : deriv (returnMap a Φ F) xStar = 0)
    (hΦ : ContDiffAt ℝ 2 Φ xStar) (hF : ContDiffAt ℝ 2 F xStar) :
    ∃ δ > 0, ∃ α > 0, ∀ x ∈ Set.Icc (xStar - δ) (xStar + δ),
      |returnMap a Φ F x - returnMap a Φ F xStar| ≤ α * (x - xStar) ^ 2 := by
  obtain ⟨u₁, hu₁_open, hx₁, hΦ_on⟩ := hΦ.contDiffOn' (m := (2 : ℕ)) le_rfl (by simp)
  obtain ⟨u₂, hu₂_open, hx₂, hF_on⟩ := hF.contDiffOn' (m := (2 : ℕ)) le_rfl (by simp)
  have hu_open : IsOpen (u₁ ∩ u₂) := hu₁_open.inter hu₂_open
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hu_open xStar ⟨hx₁, hx₂⟩
  let δ := r / 2
  have hδ_pos : 0 < δ := half_pos hr_pos
  have hIcc_u : Set.Icc (xStar - δ) (xStar + δ) ⊆ u₁ ∩ u₂ := by
    intro x hx
    apply hr_sub
    rw [Metric.mem_ball, Real.dist_eq]
    have habs : |x - xStar| ≤ δ := mem_Icc_sub_add_iff_abs_sub_le.mp hx
    dsimp only [δ] at habs
    linarith
  set Q := returnMap a Φ F
  have hQ_u : ContDiffOn ℝ 2 Q (u₁ ∩ u₂) :=
    contDiffOn_returnMap
      (hΦ_on.mono fun _ hx ↦ ⟨Set.mem_insert_of_mem _ (Set.mem_univ _), hx.1⟩)
      (hF_on.mono fun _ hx ↦ ⟨Set.mem_insert_of_mem _ (Set.mem_univ _), hx.2⟩)
  have hd2_cont : ContinuousOn (deriv (deriv Q)) (u₁ ∩ u₂) :=
    (hQ_u.deriv_of_isOpen hu_open (by norm_num)).continuousOn_deriv_of_isOpen hu_open le_rfl
  have hbdd : BddAbove ((fun ξ ↦ |deriv (deriv Q) ξ|) '' Set.Icc (xStar - δ) (xStar + δ)) :=
    (isCompact_Icc.image_of_continuousOn
      (continuous_abs.comp_continuousOn (hd2_cont.mono hIcc_u))).bddAbove
  obtain ⟨B, hB⟩ := hbdd
  have hB_nonneg : 0 ≤ B :=
    (abs_nonneg (deriv (deriv Q) xStar)).trans
      (hB ⟨xStar, ⟨by linarith, by linarith⟩, rfl⟩)
  let α := 1 / 2 * B + 1
  have hα_pos : 0 < α := by dsimp only [α]; linarith
  refine ⟨δ, hδ_pos, α, hα_pos, fun x hx ↦ ?_⟩
  by_cases hne : xStar = x
  · subst hne
    simp
  · have hxStar_Ioo : xStar ∈ Set.Ioo (xStar - δ) (xStar + δ) := ⟨by linarith, by linarith⟩
    have hsub_uIcc : Set.uIcc xStar x ⊆ Set.Icc (xStar - δ) (xStar + δ) :=
      (convex_Icc _ _).ordConnected.uIcc_subset ⟨hxStar_Ioo.1.le, hxStar_Ioo.2.le⟩ hx
    obtain ⟨ξ, hξ_uIoo, hrem⟩ :=
      taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) hne ((hQ_u.mono hIcc_u).mono hsub_uIcc)
    have hQ_at : ContDiffAt ℝ 2 Q xStar :=
      hQ_u.contDiffAt (hu_open.mem_nhds ⟨hx₁, hx₂⟩)
    have hQ_diff : DifferentiableAt ℝ Q xStar :=
      (hQ_at.of_le (by norm_num)).differentiableAt one_ne_zero
    have htaylor : taylorWithinEval Q 1 (Set.uIcc xStar x) xStar x = Q xStar := by
      rw [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_one,
        hQ_diff.derivWithin (uniqueDiffOn_uIcc hne xStar Set.left_mem_uIcc), hflat,
        smul_zero, add_zero]
    have hiter2 : iteratedDeriv 2 Q ξ = deriv (deriv Q) ξ := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    have hξ_Icc : ξ ∈ Set.Icc (xStar - δ) (xStar + δ) :=
      hsub_uIcc (Set.Ioo_subset_Icc_self hξ_uIoo)
    have hrem' : Q x - Q xStar = deriv (deriv Q) ξ * (x - xStar) ^ 2 / 2 := by
      rw [htaylor] at hrem
      simpa only [show 1 + 1 = 2 from rfl, hiter2, Nat.factorial_two, Nat.cast_ofNat] using hrem
    rw [hrem']
    have hsq_nonneg : 0 ≤ (x - xStar) ^ 2 := sq_nonneg _
    have hξ_le : |deriv (deriv Q) ξ| ≤ B := hB ⟨ξ, hξ_Icc, rfl⟩
    calc
      |deriv (deriv Q) ξ * (x - xStar) ^ 2 / 2| =
          1 / 2 * |deriv (deriv Q) ξ| * (x - xStar) ^ 2 := by
        rw [abs_div, abs_mul, abs_of_nonneg hsq_nonneg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        ring
      _ ≤ α * (x - xStar) ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ hsq_nonneg
        dsimp only [α]
        linarith

/-- Any local quadratic bound $|Q(x) - Q(x_*)| \le \alpha (x - x_*)^2$ on
$[x_* - \delta, x_* + \delta]$ ($\delta > 0$) automatically forces
`HasDerivAt (returnMap a Φ F) 0 xStar`. -/
theorem hasDerivAt_returnMap_zero_of_sq_bound {a xStar δ α : ℝ} {Φ F : ℝ → ℝ}
    (hδ : 0 < δ)
    (hsq : ∀ x ∈ Set.Icc (xStar - δ) (xStar + δ),
      |returnMap a Φ F x - returnMap a Φ F xStar| ≤ α * (x - xStar) ^ 2) :
    HasDerivAt (returnMap a Φ F) 0 xStar := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hmem_Icc : Set.Icc (xStar - δ) (xStar + δ) ∈ 𝓝 xStar :=
    Icc_mem_nhds (by linarith) (by linarith)
  let r := c / (|α| + 1)
  have hr_pos : 0 < r := div_pos hc (by positivity)
  filter_upwards [hmem_Icc, Metric.ball_mem_nhds xStar hr_pos] with x hxIcc hxBall
  rw [Metric.mem_ball, Real.dist_eq] at hxBall
  simp only [smul_zero, sub_zero, Real.norm_eq_abs]
  calc
    |returnMap a Φ F x - returnMap a Φ F xStar| ≤ α * (x - xStar) ^ 2 := hsq x hxIcc
    _ ≤ |α| * |x - xStar| ^ 2 := by
      rw [sq_abs]
      exact mul_le_mul_of_nonneg_right (le_abs_self α) (sq_nonneg _)
    _ = (|α| * |x - xStar|) * |x - xStar| := by ring
    _ ≤ ((|α| + 1) * r) * |x - xStar| := by
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      calc
        |α| * |x - xStar| ≤ (|α| + 1) * |x - xStar| :=
          mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        _ ≤ (|α| + 1) * r := mul_le_mul_of_nonneg_left hxBall.le (by positivity)
    _ = c * |x - xStar| := by
      dsimp only [r]
      rw [mul_div_cancel₀ _ (by positivity)]

/-- Any local quadratic bound $|Q(x) - Q(x_*)| \le \alpha (x - x_*)^2$ on
$[x_* - \delta, x_* + \delta]$ ($\delta > 0$) automatically implies flatness $Q'(x_*) = 0$. -/
theorem deriv_returnMap_eq_zero_of_sq_bound {a xStar δ α : ℝ} {Φ F : ℝ → ℝ}
    (hδ : 0 < δ)
    (hsq : ∀ x ∈ Set.Icc (xStar - δ) (xStar + δ),
      |returnMap a Φ F x - returnMap a Φ F xStar| ≤ α * (x - xStar) ^ 2) :
    deriv (returnMap a Φ F) xStar = 0 :=
  (hasDerivAt_returnMap_zero_of_sq_bound hδ hsq).deriv

/-- Forward invariance of $I_0 = [x_* - r, x_* + r]$ under `returnMap` for every
$r \le \min(\delta, \alpha^{-1})$ when $Q(x_*) = x_*$, $\alpha > 0$, and
$|Q(x) - Q(x_*)| \le \alpha (x - x_*)^2$ on $[x_* - \delta, x_* + \delta]$. -/
theorem mapsTo_returnMap_Icc_of_sq_bound {a xStar δ α r : ℝ} {Φ F : ℝ → ℝ}
    (hfp : returnMap a Φ F xStar = xStar) (hα : 0 < α)
    (hsq : ∀ x ∈ Set.Icc (xStar - δ) (xStar + δ),
      |returnMap a Φ F x - returnMap a Φ F xStar| ≤ α * (x - xStar) ^ 2)
    (hr : r ≤ min δ α⁻¹) :
    Set.MapsTo (returnMap a Φ F)
      (Set.Icc (xStar - r) (xStar + r)) (Set.Icc (xStar - r) (xStar + r)) := by
  intro x hx
  have hr0 : 0 ≤ r := by linarith [hx.1, hx.2]
  obtain ⟨hr_δ, hr_α⟩ := le_min_iff.mp hr
  have hx_δ : x ∈ Set.Icc (xStar - δ) (xStar + δ) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have habs : |x - xStar| ≤ r := mem_Icc_sub_add_iff_abs_sub_le.mp hx
  have hαr : α * r ≤ 1 := by
    calc
      α * r ≤ α * α⁻¹ := mul_le_mul_of_nonneg_left hr_α hα.le
      _ = 1 := mul_inv_cancel₀ hα.ne'
  rw [mem_Icc_sub_add_iff_abs_sub_le, ← hfp]
  calc
    |returnMap a Φ F x - returnMap a Φ F xStar| ≤ α * (x - xStar) ^ 2 := hsq x hx_δ
    _ = α * |x - xStar| ^ 2 := by rw [sq_abs]
    _ ≤ α * r ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) habs 2) hα.le
    _ = (α * r) * r := by ring
    _ ≤ 1 * r := mul_le_mul_of_nonneg_right hαr hr0
    _ = r := one_mul r

/-- Every iterate $x_n$ starting in $I_0 = [x_* - r, x_* + r]$ ($r \le \min(\delta, \alpha^{-1})$)
remains in $I_0$ under the quadratic bound hypothesis. -/
theorem preStateSeq_mem_Icc_of_sq_bound {a xStar δ α r : ℝ} {Φ F : ℝ → ℝ}
    (hfp : returnMap a Φ F xStar = xStar) (hα : 0 < α)
    (hsq : ∀ x ∈ Set.Icc (xStar - δ) (xStar + δ),
      |returnMap a Φ F x - returnMap a Φ F xStar| ≤ α * (x - xStar) ^ 2)
    (hr : r ≤ min δ α⁻¹) {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc (xStar - r) (xStar + r)) :
    ∀ n : ℕ, preStateSeq a Φ F x₀ n ∈ Set.Icc (xStar - r) (xStar + r)
  | 0 => by rwa [preStateSeq_zero]
  | n + 1 => by
      rw [preStateSeq_succ]
      exact mapsTo_returnMap_Icc_of_sq_bound hfp hα hsq hr
        (preStateSeq_mem_Icc_of_sq_bound hfp hα hsq hr hx₀ n)

/-- Super-exponential (quadratic) convergence bound
$|x_n - x_*| \le \alpha^{-1} (\alpha |x_0 - x_*|)^{2^n}$ for every
$x_0 \in [x_* - r, x_* + r]$ with $r \le \min(\delta, \alpha^{-1})$. -/
theorem abs_preStateSeq_sub_le_superExp {a xStar δ α r : ℝ} {Φ F : ℝ → ℝ}
    (hfp : returnMap a Φ F xStar = xStar) (hα : 0 < α)
    (hsq : ∀ x ∈ Set.Icc (xStar - δ) (xStar + δ),
      |returnMap a Φ F x - returnMap a Φ F xStar| ≤ α * (x - xStar) ^ 2)
    (hr : r ≤ min δ α⁻¹) {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc (xStar - r) (xStar + r)) :
    ∀ n : ℕ, |preStateSeq a Φ F x₀ n - xStar| ≤ α⁻¹ * (α * |x₀ - xStar|) ^ (2 ^ n) := by
  obtain ⟨hr_δ, _⟩ := le_min_iff.mp hr
  intro n
  induction n with
  | zero =>
    simp only [preStateSeq_zero, pow_zero, pow_one, ← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul,
      le_rfl]
  | succ n ih =>
    rw [preStateSeq_succ]
    nth_rw 1 [← hfp]
    have hxn_r := preStateSeq_mem_Icc_of_sq_bound hfp hα hsq hr hx₀ n
    have hxn_δ : preStateSeq a Φ F x₀ n ∈ Set.Icc (xStar - δ) (xStar + δ) :=
      ⟨by linarith [hxn_r.1], by linarith [hxn_r.2]⟩
    calc
      |returnMap a Φ F (preStateSeq a Φ F x₀ n) - returnMap a Φ F xStar| ≤
          α * (preStateSeq a Φ F x₀ n - xStar) ^ 2 := hsq _ hxn_δ
      _ = α * |preStateSeq a Φ F x₀ n - xStar| ^ 2 := by rw [sq_abs]
      _ ≤ α * (α⁻¹ * (α * |x₀ - xStar|) ^ (2 ^ n)) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ih 2) hα.le
      _ = (α * α⁻¹) * α⁻¹ * ((α * |x₀ - xStar|) ^ (2 ^ n)) ^ 2 := by ring
      _ = α⁻¹ * (α * |x₀ - xStar|) ^ (2 ^ (n + 1)) := by
        rw [mul_inv_cancel₀ hα.ne', one_mul, ← pow_mul, pow_succ]

/-- Local convergence $x_n \to x_*$ from every $x_0 \in [x_* - r, x_* + r]$ when $r \le \delta$
and $r < \alpha^{-1}$ under the quadratic bound $|Q(x) - Q(x_*)| \le \alpha (x - x_*)^2$. -/
theorem tendsto_preStateSeq_of_sq_bound {a xStar δ α r : ℝ} {Φ F : ℝ → ℝ}
    (hfp : returnMap a Φ F xStar = xStar) (hα : 0 < α)
    (hsq : ∀ x ∈ Set.Icc (xStar - δ) (xStar + δ),
      |returnMap a Φ F x - returnMap a Φ F xStar| ≤ α * (x - xStar) ^ 2)
    (hr_δ : r ≤ δ) (hr_α : r < α⁻¹)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc (xStar - r) (xStar + r)) :
    Tendsto (preStateSeq a Φ F x₀) atTop (𝓝 xStar) := by
  have habs : |x₀ - xStar| ≤ r := mem_Icc_sub_add_iff_abs_sub_le.mp hx₀
  set q := α * |x₀ - xStar|
  have hq0 : 0 ≤ q := mul_nonneg hα.le (abs_nonneg _)
  have hq1 : q < 1 := by
    calc
      q ≤ α * r := mul_le_mul_of_nonneg_left habs hα.le
      _ < α * α⁻¹ := mul_lt_mul_of_pos_left hr_α hα
      _ = 1 := mul_inv_cancel₀ hα.ne'
  have hpow : Tendsto (fun n : ℕ ↦ q ^ (2 ^ n)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).comp
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g := fun n ↦ α⁻¹ * q ^ (2 ^ n)) (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ?_
  · rw [Real.norm_eq_abs]
    exact abs_preStateSeq_sub_le_superExp hfp hα hsq (le_min hr_δ hr_α.le) hx₀ n
  · simpa only [mul_zero] using hpow.const_mul α⁻¹

/-- Local super-exponential attraction to the $1$-cycle for any closed-loop trajectory whose
initial pre-impulse state lies in $[x_* - r, x_* + r]$ ($r \le \delta$, $r < \alpha^{-1}$). -/
theorem isAttractedToOneCycle_of_sq_bound {a xStar δ α r : ℝ} {Φ F : ℝ → ℝ}
    (hfp : returnMap a Φ F xStar = xStar) (hα : 0 < α)
    (hsq : ∀ x ∈ Set.Icc (xStar - δ) (xStar + δ),
      |returnMap a Φ F x - returnMap a Φ F xStar| ≤ α * (x - xStar) ^ 2)
    (hr_δ : r ≤ δ) (hr_α : r < α⁻¹)
    {x_init t₀ : ℝ} (hx : 0 < x_init)
    (hΦ_pos : ∀ x ≥ 0, 0 < Φ x) (hF_pos : ∀ x ≥ 0, 0 < F x)
    (hΦ_cont : ContinuousAt Φ xStar) (hF_cont : ContinuousAt F xStar)
    (hx₀ : initialPreState a x_init t₀ ∈ Set.Icc (xStar - r) (xStar + r)) :
    IsAttractedToOneCycle a Φ F x_init t₀ xStar :=
  isAttractedToOneCycle_of_tendsto_preStateSeq hx hΦ_pos hF_pos hΦ_cont hF_cont
    (tendsto_preStateSeq_of_sq_bound hfp hα hsq hr_δ hr_α hx₀)

/-! ### 5. Event-triggered initial impulse time and deadbeat 1-cycle initiation -/

/-- Event-triggered initial impulse time
$t_0 = \frac{\ln x_* - \ln x_{\mathrm{init}}}{a}$ at which the open-loop plant trajectory
$\mathrm{e}^{a t} x_{\mathrm{init}}$ ($a < 0$, $x_{\mathrm{init}} \ge x_* > 0$) reaches $x_*$. -/
noncomputable def eventTriggerInitTime (a x_init xStar : ℝ) : ℝ :=
  (Real.log xStar - Real.log x_init) / a

/-- Definitional unfolding of `eventTriggerInitTime`. -/
theorem eventTriggerInitTime_def (a x_init xStar : ℝ) :
    eventTriggerInitTime a x_init xStar = (Real.log xStar - Real.log x_init) / a :=
  (rfl)

@[simp, grind =]
theorem eventTriggerInitTime_self (a x : ℝ) :
    eventTriggerInitTime a x x = 0 := by
  simp [eventTriggerInitTime]

/-- For $a < 0$ and $0 < x_* \le x_{\mathrm{init}}$, the event-triggered initial impulse time is
nonnegative. -/
theorem eventTriggerInitTime_nonneg {a x_init xStar : ℝ}
    (ha : a < 0) (hxStar : 0 < xStar) (hx : xStar ≤ x_init) :
    0 ≤ eventTriggerInitTime a x_init xStar := by
  rw [eventTriggerInitTime_def]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (Real.log_le_log hxStar hx)) ha.le

/-- For $a < 0$ and $0 < x_* < x_{\mathrm{init}}$, the event-triggered initial impulse time is
strictly positive. -/
theorem eventTriggerInitTime_pos {a x_init xStar : ℝ}
    (ha : a < 0) (hxStar : 0 < xStar) (hx : xStar < x_init) :
    0 < eventTriggerInitTime a x_init xStar := by
  rw [eventTriggerInitTime_def]
  exact div_pos_of_neg_of_neg (sub_neg.mpr (Real.log_lt_log hxStar hx)) ha

/-- Maximum-interval feasibility characterization: for $a < 0$, $x_* > 0$, and
$x_{\mathrm{init}} > 0$, the event-triggered waiting time satisfies $t_0 \le \Phi_2$ if and only
if $x_{\mathrm{init}} \le \mathrm{e}^{-a \Phi_2} x_*$. -/
theorem eventTriggerInitTime_le_iff {a x_init xStar Φ₂ : ℝ}
    (ha : a < 0) (hxStar : 0 < xStar) (hx : 0 < x_init) :
    eventTriggerInitTime a x_init xStar ≤ Φ₂ ↔ x_init ≤ Real.exp (-a * Φ₂) * xStar := by
  rw [eventTriggerInitTime_def, div_le_iff_of_neg ha]
  have hrhs_pos : 0 < Real.exp (-a * Φ₂) * xStar := mul_pos (Real.exp_pos _) hxStar
  rw [← Real.log_le_log_iff hx hrhs_pos, Real.log_mul (Real.exp_pos _).ne' hxStar.ne',
    Real.log_exp]
  constructor <;> intro h <;> linarith

/-- Selecting $t_0 = \mathrm{eventTriggerInitTime}\; a\; x_{\mathrm{init}}\; x_*$ ($a < 0$,
$0 < x_* \le x_{\mathrm{init}}$) places the initial pre-impulse state $x(t_0^-)$ exactly at
$x_*$. -/
theorem initialPreState_eventTriggerInitTime {a x_init xStar : ℝ}
    (ha : a < 0) (hxStar : 0 < xStar) (hx : xStar ≤ x_init) :
    initialPreState a x_init (eventTriggerInitTime a x_init xStar) = xStar := by
  have hx_init : 0 < x_init := hxStar.trans_le hx
  rw [initialPreState_def, eventTriggerInitTime_def, mul_div_cancel₀ _ ha.ne,
    ← Real.log_div hxStar.ne' hx_init.ne', Real.exp_log (div_pos hxStar hx_init),
    div_mul_cancel₀ _ hx_init.ne']

/-- Evaluating `openLoopSol` at `eventTriggerInitTime` recovers the target state $x_*$. -/
theorem openLoopSol_eventTriggerInitTime {a x_init xStar : ℝ}
    (ha : a < 0) (hxStar : 0 < xStar) (hx : xStar ≤ x_init) :
    openLoopSol a x_init (eventTriggerInitTime a x_init xStar) = xStar := by
  rw [← initialPreState_eq_openLoopSol]
  exact initialPreState_eventTriggerInitTime ha hxStar hx

/-- Deadbeat discrete-time convergence: when $x_*$ is a fixed point of `returnMap` and
$t_0 = \mathrm{eventTriggerInitTime}\; a\; x_{\mathrm{init}}\; x_*$ ($a < 0$,
$0 < x_* \le x_{\mathrm{init}}$), every sampled pre-impulse state $x_n$ equals $x_*$. -/
theorem preStateSeq_eventTriggerInitTime_eq {a x_init xStar : ℝ} {Φ F : ℝ → ℝ}
    (ha : a < 0) (hxStar : 0 < xStar) (hx : xStar ≤ x_init)
    (hfp : returnMap a Φ F xStar = xStar) (n : ℕ) :
    preStateSeq a Φ F (initialPreState a x_init (eventTriggerInitTime a x_init xStar)) n =
      xStar := by
  rw [initialPreState_eventTriggerInitTime ha hxStar hx, preStateSeq_eq_of_fixedPt hfp]

/-- Deadbeat attraction to the $1$-cycle when initiating feedback at `eventTriggerInitTime`. -/
theorem isAttractedToOneCycle_eventTriggerInitTime {a x_init xStar : ℝ} {Φ F : ℝ → ℝ}
    (ha : a < 0) (hxStar : 0 < xStar) (hx : xStar ≤ x_init)
    (hfp : returnMap a Φ F xStar = xStar) :
    IsAttractedToOneCycle a Φ F x_init (eventTriggerInitTime a x_init xStar) xStar := by
  set t₀ := eventTriggerInitTime a x_init xStar
  have hx₀ : initialPreState a x_init t₀ = xStar :=
    initialPreState_eventTriggerInitTime ha hxStar hx
  rw [isAttractedToOneCycle_iff]
  have hpost : postStateSeq a Φ F (initialPreState a x_init t₀) = fun _ ↦ xStar + F xStar := by
    ext n
    rw [postStateSeq_def, hx₀, preStateSeq_eq_of_fixedPt hfp]
  have hdiff : (fun n ↦ firingTime a Φ F t₀ (initialPreState a x_init t₀) (n + 1) -
      firingTime a Φ F t₀ (initialPreState a x_init t₀) n) = fun _ ↦ Φ xStar := by
    ext n
    rw [firingTime_sub_eq, hx₀, preStateSeq_eq_of_fixedPt hfp]
  refine ⟨by rw [hpost]; exact tendsto_const_nhds, by rw [hdiff]; exact tendsto_const_nhds, ?_⟩
  intro τ hτ
  have hT : 0 < Φ xStar := hτ.1.trans hτ.2
  have hmono : StrictMono (firingTime a Φ F t₀ (initialPreState a x_init t₀)) := by
    rw [hx₀]
    intro m n hmn
    rw [firingTime_eq_add_mul_of_fixedPt hfp m, firingTime_eq_add_mul_of_fixedPt hfp n]
    have hlt : (m : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hmn
    linarith [mul_lt_mul_of_pos_right hlt hT]
  have hsol : (fun n ↦ closedLoopSol a Φ F x_init t₀
      (firingTime a Φ F t₀ (initialPreState a x_init t₀) n + τ)) =
      fun _ ↦ Real.exp (a * τ) * (xStar + F xStar) := by
    ext n
    have hmem : firingTime a Φ F t₀ (initialPreState a x_init t₀) n + τ ∈
        Set.Ico (firingTime a Φ F t₀ (initialPreState a x_init t₀) n)
          (firingTime a Φ F t₀ (initialPreState a x_init t₀) (n + 1)) := by
      refine ⟨by linarith [hτ.1], ?_⟩
      rw [firingTime_succ, hx₀, preStateSeq_eq_of_fixedPt hfp]
      linarith [hτ.2]
    rw [closedLoopSol_of_mem_Ico hmono hmem, add_sub_cancel_left, postStateSeq_def, hx₀,
      preStateSeq_eq_of_fixedPt hfp]
  rw [hsol]
  exact tendsto_const_nhds

/-- Exact finite-time $1$-cycle confinement: for $t_0 = \mathrm{eventTriggerInitTime}\; a\;
x_{\mathrm{init}}\; x_*$ ($a < 0$, $0 < x_* \le x_{\mathrm{init}}$, $Q(x_*) = x_*$), the
closed-loop trajectory satisfies $x(t) \in (x_*, x_* + F(x_*)]$ for all $t \ge t_0$. -/
theorem closedLoopSol_mem_Ioc_of_ge_eventTriggerInitTime {a x_init xStar t : ℝ} {Φ F : ℝ → ℝ}
    (ha : a < 0) (hxStar : 0 < xStar) (hx : xStar ≤ x_init)
    (hΦ : ∀ x ≥ 0, 0 < Φ x) (hF : ∀ x ≥ 0, 0 < F x)
    (hfp : returnMap a Φ F xStar = xStar)
    (ht : eventTriggerInitTime a x_init xStar ≤ t) :
    closedLoopSol a Φ F x_init (eventTriggerInitTime a x_init xStar) t ∈
      Set.Ioc xStar (xStar + F xStar) := by
  set t₀ := eventTriggerInitTime a x_init xStar
  have hx_init : 0 < x_init := hxStar.trans_le hx
  have hx₀ : initialPreState a x_init t₀ = xStar :=
    initialPreState_eventTriggerInitTime ha hxStar hx
  have hT : 0 < Φ xStar := hΦ xStar hxStar.le
  let n : ℕ := ⌊(t - t₀) / Φ xStar⌋₊
  have hn : t ∈ Set.Ico (firingTime a Φ F t₀ (initialPreState a x_init t₀) n)
      (firingTime a Φ F t₀ (initialPreState a x_init t₀) (n + 1)) := by
    rw [hx₀, firingTime_eq_add_mul_of_fixedPt hfp n,
      firingTime_eq_add_mul_of_fixedPt hfp (n + 1)]
    have hdiv_nonneg : 0 ≤ (t - t₀) / Φ xStar := div_nonneg (sub_nonneg.mpr ht) hT.le
    have hle := (le_div_iff₀ hT).mp (Nat.floor_le hdiv_nonneg)
    have hlt := (div_lt_iff₀ hT).mp (Nat.lt_floor_add_one ((t - t₀) / Φ xStar))
    push_cast
    exact ⟨by linarith, by linarith⟩
  have hlo := preStateSeq_succ_lt_closedLoopSol_of_mem_Ico ha hx_init hΦ hF hn
  rw [hx₀, preStateSeq_eq_of_fixedPt hfp (n + 1)] at hlo
  have hhi := closedLoopSol_le_postStateSeq_of_mem_Ico ha hx_init hΦ hF hn
  rw [postStateSeq_def, hx₀, preStateSeq_eq_of_fixedPt hfp n] at hhi
  exact ⟨hlo, hhi⟩

/-- Deadbeat corridor confinement: if $x_*$ is a fixed point of `returnMap` whose $1$-cycle
parameters $(\Phi(x_*), F(x_*))$ span $[x_{\min}^*, x_{\max}^*]$, then initiating feedback at
$t_0 = \mathrm{eventTriggerInitTime}\; a\; x_{\mathrm{init}}\; x_*$ keeps $x(t) \in
(x_{\min}^*, x_{\max}^*]$ for all $t \ge t_0$. -/
theorem closedLoopSol_mem_Ioc_corridor_of_ge_eventTriggerInitTime
    {a xMin xMax x_init xStar t : ℝ} {Φ F : ℝ → ℝ}
    (ha : a < 0) (hxStar : 0 < xStar) (hx : xStar ≤ x_init)
    (hΦ : ∀ x ≥ 0, 0 < Φ x) (hF : ∀ x ≥ 0, 0 < F x)
    (hfp : returnMap a Φ F xStar = xStar)
    (hspan : IsCorridorSpanning a xMin xMax (Φ xStar) (F xStar))
    (ht : eventTriggerInitTime a x_init xStar ≤ t) :
    closedLoopSol a Φ F x_init (eventTriggerInitTime a x_init xStar) t ∈
      Set.Ioc xMin xMax := by
  have hT : 0 < Φ xStar := hΦ xStar hxStar.le
  have hfp_eq : xStar = oneCycleFixedPt a (Φ xStar) (F xStar) :=
    (fixedPt_returnMap_iff_eq_oneCycleFixedPt ha hT).mp hfp
  obtain ⟨hMin, hMax⟩ := isCorridorSpanning_iff.mp hspan
  rw [← oneCycleFixedPt_def] at hMin
  have hxStar_eq : xStar = xMin := hfp_eq.trans hMin.symm
  have hpost_eq : xStar + F xStar = xMax := by
    nth_rw 1 [hfp_eq]
    rw [oneCycleFixedPt_add_eq ha hT, ← hMax]
  rw [← hxStar_eq, ← hpost_eq]
  exact closedLoopSol_mem_Ioc_of_ge_eventTriggerInitTime ha hxStar hx hΦ hF hfp ht

end Papers.arxiv_2604_01959.ImpulsiveCorridor
