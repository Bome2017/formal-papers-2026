module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oswin So, Eric Yu, Chuchu Fan, "LEAP-CBF: A
   Safety Filter for Uncertain Systems with Least-Effort Adversarial Potentials",
   arXiv:2609.28364 (v1), https://arxiv.org/abs/2609.28364. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_28364.BudgetQP

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Concrete Continuous-Time Intended-Domain Instantiations

Provides non-degenerate continuous-time disturbed dynamical system instantiations proving exact
closed-form LEAP values directly from the integral definition (Eq. 5) and verifying joint
non-vacuity of Definition 1, Theorems 1–4, Corollary 1, and the post-Theorem-4 quadratic-effort
QP reduction:

1. **Globally $C^1$ quadratic-effort disturbed system** ($\mathcal{X} = \mathbb{R}$,
   $\mathcal{U} = \mathbb{R}$, $\mathcal{D} = \mathbb{R}$, $\mathcal{F} = (-\infty, 0]$,
   $f(x, u, d) = u - d$, $\pi_{\mathrm{fb}}(x) = x$, $\ell(d) = \frac{1}{2} d^2$):
   - Exact closed-form LEAP value from Eq. (5): $J^{\pi_{\mathrm{fb}}}(x_0) = (\max(x_0, 0))^2$
     (`quad_leapValueENNReal_eq`, `quad_leapValue_eq`).
   - Globally $C^1$ on all of $\mathbb{R}$ (`quad_leapValue_contDiff`), concretely instantiating
     **Definition 1** (`IsCBF`), **Theorem 1** (`quad_shifted_leapValue_isCBF` via
     `shifted_leapValue_isCBF`), **Theorem 2** (`quad_fallback_disturbanceBudgetSafe`),
     **Theorem 3** (`quad_switchingFilter_disturbanceBudgetSafe`), **Corollary 1**
     (`quad_switchingQPFilter_disturbanceBudgetSafe`), the **non-forward-invariance counterexample**
     for $\pi_{\mathrm{sw}}$ (`quad_switchingFilter_not_forward_invariant`, Section IV, line 401),
     **Theorem 4 Part 1** (`quad_budgetQP_nonempty` via `leapValue_budgetQPFeasibleSet_nonempty`,
     zero abstract HJB binder), **Theorem 4 Part 2** (`quad_budgetQP_preserves_safety` via
     `leapValue_budgetQP_preserves_barrier_and_safety`), **Theorem 4 closed-loop safety** with
     explicit closed-form QP filter `quadBudgetQPFilter` (`quad_budgetQP_closedLoop_safe` via
     `leapValue_budgetQP_disturbanceBudgetSafe`), and the **quadratic-effort QP reduction**
     (`quad_budgetQPFeasibleSet_linear_iff`).
2. **1D absolute-effort disturbed integrator** ($\mathcal{X} = \mathbb{R}$,
   $\mathcal{U} = \mathbb{R}$, $\mathcal{D} = [0, \infty)$, $\mathcal{F} = (-\infty, 0]$,
   $f(x, u, d) = u - d$, $\pi_{\mathrm{fb}}(x) = 0$, $\ell(d) = |d|$):
   - Exact closed-form LEAP value from Eq. (5): $J^{\pi_{\mathrm{fb}}}(x_0) = \max(x_0, 0)$
     (`integrator_leapValueENNReal_eq`, `integrator_leapValue_eq`), illustrating that Theorems 2–4
     and Corollary 1 hold even when $J^{\pi_{\mathrm{fb}}}$ is only $C^1$ on $\{J > 0\}$.

## Main declarations

* `Papers.«arxiv-2609.28364».quadDynamics`, `Papers.«arxiv-2609.28364».quadFallback`,
  `Papers.«arxiv-2609.28364».quadCost`, `Papers.«arxiv-2609.28364».quadFailureSet`,
  `Papers.«arxiv-2609.28364».quadBudgetQPFilter`
* `Papers.«arxiv-2609.28364».quad_leapValueENNReal_eq`,
  `Papers.«arxiv-2609.28364».quad_leapValue_eq`,
  `Papers.«arxiv-2609.28364».quad_leapValue_contDiff`
* `Papers.«arxiv-2609.28364».quad_shifted_leapValue_isCBF`,
  `Papers.«arxiv-2609.28364».quad_fallback_disturbanceBudgetSafe`,
  `Papers.«arxiv-2609.28364».quad_switchingFilter_disturbanceBudgetSafe`,
  `Papers.«arxiv-2609.28364».quad_switchingQPFilter_disturbanceBudgetSafe`,
  `Papers.«arxiv-2609.28364».quad_switchingFilter_not_forward_invariant`,
  `Papers.«arxiv-2609.28364».quad_budgetQP_nonempty`,
  `Papers.«arxiv-2609.28364».quad_budgetQP_preserves_safety`,
  `Papers.«arxiv-2609.28364».quad_budgetQPFeasibleSet_linear_iff`,
  `Papers.«arxiv-2609.28364».quad_budgetQP_closedLoop_safe`
* `Papers.«arxiv-2609.28364».integrator_leapValueENNReal_eq`,
  `Papers.«arxiv-2609.28364».integrator_leapValue_eq`,
  `Papers.«arxiv-2609.28364».integrator_fallback_disturbanceBudgetSafe`,
  `Papers.«arxiv-2609.28364».integrator_switchingFilter_disturbanceBudgetSafe`,
  `Papers.«arxiv-2609.28364».integrator_switchingQPFilter_disturbanceBudgetSafe`,
  `Papers.«arxiv-2609.28364».integrator_budgetQP_nonempty`,
  `Papers.«arxiv-2609.28364».integrator_budgetQP_preserves_safety`
-/

public section

namespace Papers.arxiv_2609_28364

open Set Filter Topology MeasureTheory intervalIntegral
open scoped ENNReal

/-! ## 1. Globally $C^1$ Quadratic-Effort Disturbed System: $J^{\pi_{\mathrm{fb}}}(x) =
(\max(x, 0))^2$ -/

/-- Control-affine additive-disturbance 1D dynamics $f(x, u, d) = u - d$ on $\mathbb{R}$. -/
def quadDynamics (_x u d : ℝ) : ℝ := u - d

/-- Stabilizing linear fallback policy $\pi_{\mathrm{fb}}(x) = x$ driving positive states away
from $\mathcal{F} = (-\infty, 0]$. -/
def quadFallback (x : ℝ) : ℝ := x

/-- Quadratic disturbance effort rate $\ell(d) = \frac{1}{2} d^2$ on $\mathcal{D} = \mathbb{R}$. -/
noncomputable def quadCost (d : ℝ) : ℝ := (1 / 2 : ℝ) * d ^ 2

/-- Failure set $\mathcal{F} = (-\infty, 0]$. -/
def quadFailureSet : Set ℝ := Iic 0

private theorem integral_exp_neg_two (T : ℝ) :
    (∫ t in (0 : ℝ)..T, Real.exp (-2 * t)) = (1 - Real.exp (-2 * T)) / 2 := by
  have hexp2_int : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-2 * t)) volume 0 T :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 T
  have hderiv_e : ∀ t ∈ uIcc (0 : ℝ) T,
      HasDerivAt (fun s : ℝ ↦ -(1 / 2 : ℝ) * Real.exp (-2 * s)) (Real.exp (-2 * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ -2 * s) (-2) t := by
      simpa using (hasDerivAt_id' t).const_mul (-2 : ℝ)
    have h2 := h1.exp.const_mul (-(1 / 2 : ℝ))
    convert h2 using 1
    ring
  rw [integral_eq_sub_of_hasDerivAt hderiv_e hexp2_int, mul_zero, Real.exp_zero]
  ring

/-- Along any feasible failure trajectory of `quadDynamics` under `quadFallback` from $x_0 > 0$,
the cumulative quadratic disturbance effort is at least $x_0^2$. -/
theorem quad_effort_ge_sq_of_feasible
    {x₀ T : ℝ} {x d : ℝ → ℝ} (hx₀_pos : 0 < x₀)
    (hfeas : IsFeasibleFailureTrajectory quadDynamics univ univ
      quadFailureSet quadFallback quadCost x₀ T x d) :
    x₀ ^ 2 ≤ ∫ t in (0 : ℝ)..T, quadCost (d t) := by
  rcases isFeasibleFailureTrajectory_iff.mp hfeas with ⟨hx₀, htraj, _, hd_int, hxT⟩
  have hT : 0 ≤ T := htraj.nonneg
  have hT_pos : 0 < T := lt_of_le_of_ne hT fun h0 ↦ by
    have hxT_le : x T ≤ 0 := hxT
    rw [← h0, hx₀] at hxT_le
    linarith
  -- Step 1: d is a.e. strongly measurable on (0, T] as a pointwise limit of difference quotients
  let xExt : ℝ → ℝ := fun t ↦ x (max 0 (min t T))
  have hxExt_cont : Continuous xExt :=
    htraj.continuousOn.comp_continuous
      (continuous_const.max (continuous_id.min continuous_const))
      fun t ↦ ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩
  let g : ℕ → ℝ → ℝ := fun n t ↦
    xExt t - ((n : ℝ) + 1) * (xExt (t + ((n : ℝ) + 1)⁻¹) - xExt t)
  have hg_meas : ∀ n, AEStronglyMeasurable (g n) (volume.restrict (Ioc 0 T)) := fun n ↦
    (hxExt_cont.sub (continuous_const.mul
      ((hxExt_cont.comp (continuous_id.add continuous_const)).sub hxExt_cont))).aestronglyMeasurable
  have hg_lim : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), Tendsto (fun n ↦ g n t) atTop (𝓝 (d t)) := by
    have hne : ∀ᵐ t ∂volume, t ≠ T := by rw [ae_iff]; simp
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne] with t ht hneT
    have ht_Ioo : t ∈ Ioo 0 T := ⟨ht.1, lt_of_le_of_ne ht.2 hneT⟩
    have hxExt_ev : xExt =ᶠ[𝓝 t] x := by
      filter_upwards [Ioo_mem_nhds ht_Ioo.1 ht_Ioo.2] with s hs
      simp [xExt, min_eq_left hs.2.le, max_eq_right hs.1.le]
    have hxExt_t : xExt t = x t := by
      simp [xExt, min_eq_left ht_Ioo.2.le, max_eq_right ht_Ioo.1.le]
    have hderiv_ext : HasDerivWithinAt xExt (x t - d t) (Ici t) t := by
      have h1 := htraj.hasDerivWithinAt_Ici ⟨ht_Ioo.1.le, ht_Ioo.2⟩
      simpa [quadDynamics, quadFallback] using
        h1.congr_of_eventuallyEq (hxExt_ev.filter_mono nhdsWithin_le_nhds) hxExt_t
    have hslope := (hasDerivWithinAt_iff_tendsto_slope.mp hderiv_ext).mono_left
      (nhdsWithin_mono t (fun s (hs : s ∈ Ioi t) ↦ ⟨hs.le, ne_of_gt hs⟩))
    have hinv_pos : ∀ n : ℕ, 0 < ((n : ℝ) + 1)⁻¹ := fun n ↦ inv_pos.mpr (by positivity)
    have hseq_gt : Tendsto (fun n : ℕ ↦ t + ((n : ℝ) + 1)⁻¹) atTop (𝓝[Ioi t] t) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun n ↦ lt_add_of_pos_right t (hinv_pos n)⟩
      have hzero : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
        simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa using tendsto_const_nhds.add hzero
    have hq : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * (xExt (t + ((n : ℝ) + 1)⁻¹) - xExt t))
        atTop (𝓝 (x t - d t)) := by
      have hcomp := hslope.comp hseq_gt
      refine hcomp.congr fun n ↦ ?_
      simp [slope_def_field, add_sub_cancel_left, div_inv_eq_mul, mul_comm]
    have hsub := (tendsto_const_nhds (x := xExt t)).sub hq
    simpa [g, hxExt_t] using hsub
  have hd_meas : AEStronglyMeasurable d (volume.restrict (Ioc 0 T)) :=
    aestronglyMeasurable_of_tendsto_ae atTop hg_meas hg_lim
  -- Step 2: t ↦ exp (-t) * d t is interval-integrable on [0, T]
  have hexp_d_int : IntervalIntegrable (fun t ↦ Real.exp (-t) * d t) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    have hdom_int : IntegrableOn (fun t ↦ (1 / 2 : ℝ) * Real.exp (-2 * t) + quadCost (d t))
        (Ioc 0 T) volume := by
      have h1 : IntegrableOn (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.exp (-2 * t)) (Ioc 0 T) volume :=
        (continuous_const.mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_id))).integrableOn_Ioc
      have h2 : IntegrableOn (fun t ↦ quadCost (d t)) (Ioc 0 T) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp hd_int
      exact h1.add h2
    have hmeas_prod : AEStronglyMeasurable (fun t ↦ Real.exp (-t) * d t)
        (volume.restrict (Ioc 0 T)) :=
      (Real.continuous_exp.comp continuous_neg).aestronglyMeasurable.mul hd_meas
    refine hdom_int.mono' hmeas_prod (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos (-t))]
    have hsq : 0 ≤ (Real.exp (-t) - |d t|) ^ 2 := sq_nonneg _
    have hexp2 : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hd2 : |d t| ^ 2 = (d t) ^ 2 := sq_abs (d t)
    dsimp [quadCost]
    nlinarith
  -- Step 3: Integrating factor y(t) = exp (-t) * x(t) yields x₀ ≤ ∫₀ᵀ exp (-t) * d(t) dt
  have hy_cont : ContinuousOn (fun t ↦ Real.exp (-t) * x t) (uIcc 0 T) := by
    rw [uIcc_of_le hT]
    exact (Real.continuous_exp.comp continuous_neg).continuousOn.mul htraj.continuousOn
  have hy_deriv : ∀ t ∈ Ioo (min (0 : ℝ) T) (max (0 : ℝ) T),
      HasDerivWithinAt (fun s ↦ Real.exp (-s) * x s) (-Real.exp (-t) * d t) (Ioi t) t := by
    rw [min_eq_left hT, max_eq_right hT]
    intro t ht
    have h1 : HasDerivWithinAt (fun s ↦ Real.exp (-s)) (-Real.exp (-t)) (Ioi t) t := by
      simpa using ((hasDerivAt_id' t).neg.exp).hasDerivWithinAt
    have h2 : HasDerivWithinAt x (x t - d t) (Ioi t) t := by
      have hx_d := htraj.hasDerivWithinAt_Ici ⟨ht.1.le, ht.2⟩
      simpa [quadDynamics, quadFallback] using hx_d.mono Ioi_subset_Ici_self
    convert h1.mul h2 using 1
    ring
  have hexp_d_neg_int : IntervalIntegrable (fun t ↦ -Real.exp (-t) * d t) volume 0 T := by
    convert hexp_d_int.neg using 1
    ext t
    simp only [Pi.neg_apply]
    ring
  have hftc := integral_eq_sub_of_hasDeriv_right hy_cont hy_deriv hexp_d_neg_int
  have hftc_neg : -(∫ t in (0 : ℝ)..T, Real.exp (-t) * d t) =
      Real.exp (-T) * x T - x₀ := by
    have h1 : (fun t ↦ -Real.exp (-t) * d t) = fun t ↦ -(Real.exp (-t) * d t) := by
      ext t; ring
    rw [h1, intervalIntegral.integral_neg, neg_zero, Real.exp_zero, one_mul, hx₀] at hftc
    exact hftc
  have hxT_le : x T ≤ 0 := hxT
  have hprod_nonpos : Real.exp (-T) * x T ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (-T)).le hxT_le
  have hint_ge_x₀ : x₀ ≤ ∫ t in (0 : ℝ)..T, Real.exp (-t) * d t := by linarith
  -- Step 4: Pointwise completion of squares ∫₀ᵀ (1/2) (d(t) - 2 x₀ e^{-t})² dt ≥ 0
  have hexp2_int : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-2 * t)) volume 0 T :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 T
  have hexp2_val : (∫ t in (0 : ℝ)..T, Real.exp (-2 * t)) = (1 - Real.exp (-2 * T)) / 2 :=
    integral_exp_neg_two T
  have hsq_eq : (fun t ↦ (1 / 2 : ℝ) * (d t - 2 * x₀ * Real.exp (-t)) ^ 2) =
      fun t ↦ (quadCost (d t) - 2 * x₀ * (Real.exp (-t) * d t)) +
        (2 * x₀ ^ 2) * Real.exp (-2 * t) := by
    ext t
    have hexp2 : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    dsimp [quadCost]
    nlinarith
  have hsq_nonneg : 0 ≤ ∫ t in (0 : ℝ)..T, (1 / 2 : ℝ) * (d t - 2 * x₀ * Real.exp (-t)) ^ 2 :=
    intervalIntegral.integral_nonneg hT fun t _ ↦ by positivity
  rw [hsq_eq,
    intervalIntegral.integral_add (hd_int.sub (hexp_d_int.const_mul (2 * x₀)))
      (hexp2_int.const_mul (2 * x₀ ^ 2)),
    intervalIntegral.integral_sub hd_int (hexp_d_int.const_mul (2 * x₀)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    hexp2_val] at hsq_nonneg
  have hexp_pos : 0 < Real.exp (-2 * T) := Real.exp_pos _
  nlinarith

/-- Explicit finite-horizon failure trajectory for `quadDynamics` from $x_0 > 0$ hitting $0$ at
time $T > 0$ with cost $x_0^2 / (1 - e^{-2T})$. -/
theorem quad_feasibleFailureTrajectory_of_pos {x₀ T : ℝ} (hx₀ : 0 < x₀) (hT : 0 < T) :
    let c := 1 - Real.exp (-2 * T)
    let xT := fun t : ℝ ↦ (x₀ / c) * (Real.exp (-t) - Real.exp (t - 2 * T))
    let dT := fun t : ℝ ↦ (2 * x₀ / c) * Real.exp (-t)
    IsFeasibleFailureTrajectory quadDynamics univ univ quadFailureSet quadFallback quadCost
        x₀ T xT dT ∧
      (∫ t in (0 : ℝ)..T, quadCost (dT t)) = x₀ ^ 2 / c := by
  intro c xT dT
  have hc_pos : 0 < c := by
    dsimp [c]
    have : Real.exp (-2 * T) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have hc_ne : c ≠ 0 := hc_pos.ne'
  have hfeas : IsFeasibleFailureTrajectory quadDynamics univ univ
      quadFailureSet quadFallback quadCost x₀ T xT dT := by
    refine isFeasibleFailureTrajectory_iff.mpr ⟨?_,
      isDisturbedTrajectoryOn_iff.mpr ⟨hT.le, ?_, fun _ _ ↦ mem_univ _, ?_⟩,
      fun _ _ ↦ mem_univ _, ?_, ?_⟩
    · dsimp [xT, c]
      rw [neg_zero, zero_sub, Real.exp_zero]
      have harg : -(2 * T) = -2 * T := by ring
      rw [harg]
      exact div_mul_cancel₀ x₀ hc_ne
    · exact (continuous_const.mul
        ((Real.continuous_exp.comp continuous_neg).sub
          (Real.continuous_exp.comp (continuous_id.sub continuous_const)))).continuousOn
    · intro t _
      have hd1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
        simpa using (hasDerivAt_id' t).neg.exp
      have hd2 : HasDerivAt (fun s : ℝ ↦ Real.exp (s - 2 * T)) (Real.exp (t - 2 * T)) t := by
        simpa using ((hasDerivAt_id' t).sub_const (2 * T)).exp
      have hd_all : HasDerivAt xT (quadDynamics (xT t) (quadFallback (xT t)) (dT t)) t := by
        convert (hd1.sub hd2).const_mul (x₀ / c) using 1
        dsimp [quadDynamics, quadFallback, xT, dT]
        ring
      exact hd_all.hasDerivWithinAt
    · exact (continuous_const.mul ((continuous_const.mul
        (Real.continuous_exp.comp continuous_neg)).pow 2)).intervalIntegrable 0 T
    · change xT T ≤ 0
      dsimp [xT]
      have harg : T - 2 * T = -T := by ring
      rw [harg, sub_self, mul_zero]
  refine ⟨hfeas, ?_⟩
  have hfun_eq : (fun t ↦ quadCost (dT t)) =
      fun t ↦ (2 * x₀ ^ 2 / c ^ 2) * Real.exp (-2 * t) := by
    ext t
    have hexp2 : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    dsimp [quadCost, dT]
    rw [mul_pow, hexp2]
    field_simp [hc_ne]
  rw [hfun_eq, intervalIntegral.integral_const_mul, integral_exp_neg_two T]
  dsimp [c]
  field_simp [hc_ne]

/-- **Exact closed-form LEAP value in `ℝ≥0∞`** for the quadratic-effort system from Eq. (5):
$$J_{\mathrm{ENNReal}}^{\pi_{\mathrm{fb}}}(x_0) = \mathrm{ENNReal.ofReal}((\max(x_0, 0))^2).$$ -/
theorem quad_leapValueENNReal_eq (x₀ : ℝ) :
    leapValueENNReal quadDynamics univ univ quadFailureSet quadFallback quadCost x₀ =
      ENNReal.ofReal ((max x₀ 0) ^ 2) := by
  by_cases hx₀ : x₀ ≤ 0
  · rw [max_eq_right hx₀, sq, mul_zero, ENNReal.ofReal_zero]
    exact leapValueENNReal_eq_zero_of_mem_failureSet (mem_univ (0 : ℝ)) (mem_univ x₀) hx₀
  · have hx₀_pos : 0 < x₀ := not_le.mp hx₀
    rw [max_eq_left hx₀_pos.le]
    refine le_antisymm ?_ ?_
    · have hle_T : ∀ T > 0, leapValueENNReal quadDynamics univ univ
          quadFailureSet quadFallback quadCost x₀ ≤
            ENNReal.ofReal (x₀ ^ 2 / (1 - Real.exp (-2 * T))) := fun T hT ↦ by
        obtain ⟨hfeas, hint⟩ := quad_feasibleFailureTrajectory_of_pos hx₀_pos hT
        simpa only [hint] using leapValueENNReal_le_of_feasible hfeas
      have htend_exp : Tendsto (fun T : ℝ ↦ Real.exp (-2 * T)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0))
      have htend_den : Tendsto (fun T : ℝ ↦ 1 - Real.exp (-2 * T)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub htend_exp
      rw [sub_zero] at htend_den
      have htend_quot : Tendsto (fun T : ℝ ↦ x₀ ^ 2 / (1 - Real.exp (-2 * T))) atTop
          (𝓝 (x₀ ^ 2 / 1)) :=
        tendsto_const_nhds.div htend_den one_ne_zero
      rw [div_one] at htend_quot
      have htend_enn : Tendsto
          (fun T : ℝ ↦ ENNReal.ofReal (x₀ ^ 2 / (1 - Real.exp (-2 * T)))) atTop
          (𝓝 (ENNReal.ofReal (x₀ ^ 2))) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend_quot
      exact ge_of_tendsto htend_enn (eventually_atTop.mpr ⟨1, fun T hT ↦ hle_T T (by linarith)⟩)
    · rw [leapValueENNReal_def]
      refine le_iInf fun T ↦ le_iInf fun x ↦ le_iInf fun d ↦ le_iInf fun hfeas ↦ ?_
      exact ENNReal.ofReal_le_ofReal (quad_effort_ge_sq_of_feasible hx₀_pos hfeas)

/-- **Exact closed-form real-valued LEAP value** for the quadratic-effort system from Eq. (5):
$$J^{\pi_{\mathrm{fb}}}(x_0) = (\max(x_0, 0))^2.$$ -/
theorem quad_leapValue_eq (x₀ : ℝ) :
    leapValue quadDynamics univ univ quadFailureSet quadFallback quadCost x₀ = (max x₀ 0) ^ 2 := by
  rw [leapValue_def, quad_leapValueENNReal_eq, ENNReal.toReal_ofReal (sq_nonneg _)]

/-- Global $C^1$ regularity of $J^{\pi_{\mathrm{fb}}}(x) = (\max(x, 0))^2$ on all of $\mathbb{R}$,
with exact derivative $2 \max(x, 0)$ everywhere. -/
theorem quad_leapValue_hasDerivAt (x : ℝ) :
    HasDerivAt (leapValue quadDynamics univ univ quadFailureSet quadFallback quadCost)
      (2 * max x 0) x := by
  have hfun : leapValue quadDynamics univ univ quadFailureSet quadFallback quadCost =
      fun z ↦ (max z 0) ^ 2 := funext quad_leapValue_eq
  rw [hfun]
  rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
  · rw [max_eq_right hx_neg.le, mul_zero]
    have hev : (fun z : ℝ ↦ (max z 0) ^ 2) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [gt_mem_nhds hx_neg] with z hz
      simp [max_eq_right hz.le]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [max_self, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    refine squeeze_zero_norm (a := fun t : ℝ ↦ |t|) ?_ ?_
    · intro t
      rw [smul_eq_mul, zero_add, max_self, zero_pow two_ne_zero, sub_zero, Real.norm_eq_abs,
        abs_mul, abs_inv, abs_pow]
      by_cases ht : 0 ≤ t
      · rw [max_eq_left ht, abs_of_nonneg ht]
        by_cases ht0 : t = 0
        · simp [ht0]
        · field_simp [ht0]; exact le_rfl
      · rw [max_eq_right (le_of_not_ge ht), abs_zero, zero_pow two_ne_zero, mul_zero]
        exact abs_nonneg t
    · simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  · rw [max_eq_left hx_pos.le]
    have hev : (fun z : ℝ ↦ (max z 0) ^ 2) =ᶠ[𝓝 x] fun z ↦ z ^ 2 := by
      filter_upwards [lt_mem_nhds hx_pos] with z hz
      rw [max_eq_left hz.le]
    simpa using ((hasDerivAt_pow 2 x).congr_of_eventuallyEq hev)

/-- $J^{\pi_{\mathrm{fb}}}(x) = (\max(x, 0))^2$ is globally $C^1$ on all of $\mathbb{R}$. -/
theorem quad_leapValue_contDiff :
    ContDiff ℝ 1 (leapValue quadDynamics univ univ quadFailureSet quadFallback quadCost) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (quad_leapValue_hasDerivAt x).differentiableAt, ?_⟩
  have hderiv : deriv (leapValue quadDynamics univ univ quadFailureSet quadFallback quadCost) =
      fun x ↦ 2 * max x 0 := funext fun x ↦ (quad_leapValue_hasDerivAt x).deriv
  rw [hderiv]
  exact continuous_const.mul (continuous_id.max continuous_const)

private theorem quad_local_trajectory_on {δ : ℝ} (hδ : 0 < δ) (x d : ℝ) :
    ∃ x₁ : ℝ → ℝ, x₁ 0 = x ∧
      IsDisturbedTrajectoryOn quadDynamics univ δ x₁ (fun t ↦ quadFallback (x₁ t)) (fun _ ↦ d) := by
  refine ⟨fun t ↦ (x - d) * Real.exp t + d, by simp, ?_⟩
  refine isDisturbedTrajectoryOn_iff.mpr ⟨hδ.le,
    ((continuous_const.mul Real.continuous_exp).add continuous_const).continuousOn,
    fun _ _ ↦ mem_univ _, fun t _ ↦ ?_⟩
  have hd : HasDerivAt (fun s : ℝ ↦ (x - d) * Real.exp s + d)
      (quadDynamics ((x - d) * Real.exp t + d) (quadFallback ((x - d) * Real.exp t + d)) d) t := by
    convert ((Real.hasDerivAt_exp t).const_mul (x - d)).add_const d using 1
    dsimp [quadDynamics, quadFallback]
    ring
  exact hd.hasDerivWithinAt

/-- **Concrete instantiation of exact Definition 1 and Theorem 1 (`shifted_leapValue_isCBF`)**
on the globally-$C^1$ quadratic-effort system: for any $D > 0$, $J_D^{\pi_{\mathrm{fb}}}$ is a
genuine $C^1$ Control Barrier Function on all of $\mathbb{R}$ (with zero abstract HJB binder),
satisfying Eq. (9) for every extended class-$\mathcal{K}$ function $\alpha$, and
$\mathcal{S}_D \subseteq \mathcal{F}^\complement$. -/
theorem quad_shifted_leapValue_isCBF {D : ℝ} (hD : 0 < D) :
    IsCBF quadDynamics univ univ quadFailureSet
        (shiftedLEAP (leapValue quadDynamics univ univ quadFailureSet quadFallback quadCost) D) ∧
      leapSafeSet univ (leapValue quadDynamics univ univ quadFailureSet quadFallback quadCost) D ⊆
        quadFailureSetᶜ := by
  have h := shifted_leapValue_isCBF (f := quadDynamics) (X := univ) (U := univ) (D_set := univ)
    (F := quadFailureSet) (π_fb := quadFallback) (ℓ := quadCost)
    hD (subset_univ _) (mem_univ (0 : ℝ)) (fun w _ ↦ by dsimp [quadCost]; positivity)
    (by simp [quadCost])
    (fun z _ ↦ by rw [quad_leapValueENNReal_eq]; exact ENNReal.ofReal_ne_top)
    (fun x _ ↦ quad_leapValue_contDiff.contDiffAt)
    (fun _ _ ↦ mem_univ _)
    (fun x _ ↦ ⟨1, zero_lt_one, quad_local_trajectory_on zero_lt_one x 0⟩)
  exact ⟨h.1, h.2.1⟩

/-- **Concrete instantiation of Theorem 2** on the quadratic-effort system. -/
theorem quad_fallback_disturbanceBudgetSafe {D x₀ : ℝ}
    (hx₀ : x₀ ∈ leapSafeSet univ
      (leapValue quadDynamics univ univ quadFailureSet quadFallback quadCost) D) :
    IsDisturbanceBudgetSafe quadDynamics univ univ quadFailureSet quadCost D quadFallback x₀ :=
  leapSafeSet_disturbanceBudgetSafe (fun w _ ↦ by dsimp [quadCost]; positivity) hx₀

/-- **Concrete instantiation of Theorem 3** on the quadratic-effort system. -/
theorem quad_switchingFilter_disturbanceBudgetSafe {D x₀ : ℝ} (π_nom : ℝ → ℝ)
    (hx₀ : x₀ ∈ leapSafeSet univ
      (leapValue quadDynamics univ univ quadFailureSet quadFallback quadCost) D) :
    IsDisturbanceBudgetSafe quadDynamics univ univ quadFailureSet quadCost D
      (switchingFilter (leapValue quadDynamics univ univ quadFailureSet quadFallback quadCost)
        D π_nom quadFallback) x₀ :=
  switchingFilter_disturbanceBudgetSafe (fun w _ ↦ by dsimp [quadCost]; positivity)
    quad_leapValue_contDiff.continuous.continuousOn hx₀

/-- **Concrete instantiation of Corollary 1** on the quadratic-effort system. -/
theorem quad_switchingQPFilter_disturbanceBudgetSafe {D x₀ : ℝ} (α π_QP : ℝ → ℝ)
    (hx₀ : x₀ ∈ leapSafeSet univ
      (leapValue quadDynamics univ univ quadFailureSet quadFallback quadCost) D) :
    IsDisturbanceBudgetSafe quadDynamics univ univ quadFailureSet quadCost D
      (switchingQPFilter quadDynamics univ
        (leapValue quadDynamics univ univ quadFailureSet quadFallback quadCost)
        D α π_QP quadFallback) x₀ :=
  switchingQPFilter_disturbanceBudgetSafe (fun w _ ↦ by dsimp [quadCost]; positivity)
    quad_leapValue_contDiff.continuous.continuousOn hx₀

/-- **Counterexample to forward invariance of $\mathcal{S}_D$ under the switching filter
$\pi_{\mathrm{sw}}$** (Section IV, line 401):
Unlike the CBF-QP, $\mathcal{S}_D$ is *not* forward invariant under $\pi_{\mathrm{sw}}$.
For the quadratic-effort system with $D = 1$, $x_0 = 1 \in \mathcal{S}_1$, nominal policy
$\pi_{\mathrm{nom}} = \pi_{\mathrm{fb}}$, and pulse disturbance $d_t = 2\,\mathbf{1}_{t < 1/4}$
(which satisfies $A_t \leq 1/2 < 1$ for all $t \geq 0$), the closed-loop trajectory exits
$\mathcal{S}_1$ at $t = 1/4$ ($x(1/4) = 2 - e^{1/4} \in (0, 1)$, so $J(x(1/4)) < 1$) while
remaining outside $\mathcal{F} = (-\infty, 0]$ for all $t \geq 0$ in accordance with Theorem 3. -/
theorem quad_switchingFilter_not_forward_invariant :
    let J := leapValue quadDynamics univ univ quadFailureSet quadFallback quadCost
    let d : ℝ → ℝ := fun t ↦ if t < (1 / 4 : ℝ) then 2 else 0
    let x : ℝ → ℝ := fun t ↦
      if t ≤ (1 / 4 : ℝ) then 2 - Real.exp t else (2 - Real.exp (1 / 4)) * Real.exp (t - 1 / 4)
    (1 : ℝ) ∈ leapSafeSet univ J 1 ∧
      d ∈ admissibleDisturbances univ quadCost 1 ∧
      IsGlobalDisturbedTrajectory quadDynamics univ 1 x
        (fun t ↦ switchingFilter J 1 quadFallback quadFallback (x t)) d ∧
      x (1 / 4) ∉ leapSafeSet univ J 1 ∧
      ∀ t ≥ 0, x t ∉ quadFailureSet := by
  intro J d x
  have hx₀_safe : (1 : ℝ) ∈ leapSafeSet univ J 1 := by
    rw [mem_leapSafeSet_iff]
    refine ⟨mem_univ _, ?_⟩
    dsimp only [J]
    rw [quad_leapValue_eq]
    norm_num
  have hexp_gt_one : 1 < Real.exp (1 / 4 : ℝ) := Real.one_lt_exp_iff.mpr (by norm_num)
  have hexp_lt_two : Real.exp (1 / 4 : ℝ) < 2 := by
    have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2 : ℝ) := by
      linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
    have h2 : Real.exp (-1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = 1 := by
      rw [← Real.exp_add]
      norm_num
    have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hsq : (Real.exp (1 / 4 : ℝ)) ^ 2 = Real.exp (1 / 2 : ℝ) := by
      rw [← Real.exp_nat_mul]
      norm_num
    nlinarith [Real.exp_pos (1 / 4 : ℝ)]
  have hcost_eq : ∀ s : ℝ, quadCost (d s) = if s < (1 / 4 : ℝ) then 2 else 0 := by
    intro s
    dsimp only [d, quadCost]
    split_ifs <;> norm_num
  have hne_quarter : ∀ᵐ s ∂volume, s ≠ (1 / 4 : ℝ) := by
    rw [ae_iff]
    simp
  have hint_prefix : ∀ b : ℝ, 0 ≤ b → b ≤ (1 / 4 : ℝ) →
      IntervalIntegrable (fun s ↦ quadCost (d s)) volume 0 b ∧
        (∫ s in (0 : ℝ)..b, quadCost (d s)) = 2 * b := by
    intro b hb0 hb_le
    have hae : (fun s ↦ quadCost (d s)) =ᶠ[ae (volume.restrict (uIoc 0 b))] fun _ ↦ (2 : ℝ) := by
      rw [uIoc_of_le hb0]
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae hne_quarter] with s hs hne
      rw [hcost_eq, ite_eq_left (lt_of_le_of_ne (hs.2.trans hb_le) hne)]
    refine ⟨intervalIntegrable_const.congr_ae hae.symm, ?_⟩
    rw [integral_congr_ae_restrict hae, intervalIntegral.integral_const, smul_eq_mul,
      sub_zero]
    ring
  have hd_adm : d ∈ admissibleDisturbances univ quadCost 1 := by
    refine mem_admissibleDisturbances_iff.mpr ⟨fun _ _ ↦ mem_univ _, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · by_cases ht_le : t ≤ (1 / 4 : ℝ)
      · exact (hint_prefix t ht ht_le).1
      · have ht_gt : (1 / 4 : ℝ) < t := not_le.mp ht_le
        have h1 := (hint_prefix (1 / 4 : ℝ) (by norm_num) le_rfl).1
        have hOn : EqOn (fun s ↦ quadCost (d s)) (fun _ ↦ (0 : ℝ)) (uIoc (1 / 4 : ℝ) t) := by
          rw [uIoc_of_le ht_gt.le]
          intro s hs
          dsimp only
          rw [hcost_eq, ite_eq_right (not_lt.mpr hs.1.le)]
        exact h1.trans (intervalIntegrable_const.congr hOn.symm)
    · rw [disturbanceBudget_apply]
      by_cases ht_le : t ≤ (1 / 4 : ℝ)
      · rw [(hint_prefix t ht ht_le).2]
        linarith
      · have ht_gt : (1 / 4 : ℝ) < t := not_le.mp ht_le
        have h1 := hint_prefix (1 / 4 : ℝ) (by norm_num) le_rfl
        have hOn : EqOn (fun s ↦ quadCost (d s)) (fun _ ↦ (0 : ℝ)) (uIcc (1 / 4 : ℝ) t) := by
          rw [uIcc_of_le ht_gt.le]
          intro s hs
          dsimp only
          rw [hcost_eq, ite_eq_right (not_lt.mpr hs.1)]
        have h2 : IntervalIntegrable (fun s ↦ quadCost (d s)) volume (1 / 4 : ℝ) t :=
          intervalIntegrable_const.congr (hOn.symm.mono uIoc_subset_uIcc)
        rw [← intervalIntegral.integral_add_adjacent_intervals h1.1 h2, h1.2,
          intervalIntegral.integral_congr hOn, intervalIntegral.integral_zero]
        norm_num
  have hx_traj : IsGlobalDisturbedTrajectory quadDynamics univ 1 x
      (fun t ↦ switchingFilter J 1 quadFallback quadFallback (x t)) d := by
    refine isGlobalDisturbedTrajectory_iff.mpr ⟨?_, ?_, fun _ _ ↦ mem_univ _, fun t _ ↦ ?_⟩
    · dsimp only [x]
      rw [ite_eq_left (by norm_num), Real.exp_zero]
      norm_num
    · have hf1 : Continuous (fun s : ℝ ↦ 2 - Real.exp s) :=
        continuous_const.sub Real.continuous_exp
      have hf2 : Continuous (fun s : ℝ ↦ (2 - Real.exp (1 / 4 : ℝ)) * Real.exp (s - 1 / 4)) :=
        continuous_const.mul (Real.continuous_exp.comp (continuous_id.sub continuous_const))
      have hx_cont : Continuous x := hf1.if_le hf2 continuous_id continuous_const fun s hs ↦ by
        simp [hs]
      exact hx_cont.continuousOn
    · have hsw : switchingFilter J 1 quadFallback quadFallback (x t) = quadFallback (x t) := by
        rw [switchingFilter_def]
        split_ifs <;> rfl
      rw [hsw]
      rcases lt_trichotomy t (1 / 4 : ℝ) with ht_lt | rfl | ht_gt
      · have hev : x =ᶠ[𝓝 t] fun s : ℝ ↦ 2 - Real.exp s := by
          filter_upwards [Iio_mem_nhds ht_lt] with s hs
          exact ite_eq_left (le_of_lt hs)
        have hd1 : HasDerivAt (fun s : ℝ ↦ 2 - Real.exp s) (-Real.exp t) t := by
          convert (hasDerivAt_const t (2 : ℝ)).sub (Real.hasDerivAt_exp t) using 1
          ring
        have hd2 : HasDerivAt x (quadDynamics (x t) (quadFallback (x t)) (d t)) t := by
          convert hd1.congr_of_eventuallyEq hev using 1
          dsimp only [quadDynamics, quadFallback, x, d]
          rw [ite_eq_left ht_lt.le, ite_eq_left ht_lt]
          ring
        exact hd2.hasDerivWithinAt
      · have hOn : EqOn x (fun s : ℝ ↦ (2 - Real.exp (1 / 4 : ℝ)) * Real.exp (s - 1 / 4))
            (Ici (1 / 4 : ℝ)) := by
          intro s hs
          dsimp only [x]
          rcases hs.eq_or_lt with h_eq | h_gt
          · rw [← h_eq, ite_eq_left le_rfl, sub_self, Real.exp_zero, mul_one]
          · rw [ite_eq_right (not_le.mpr h_gt)]
        have hd1 : HasDerivAt (fun s : ℝ ↦ (2 - Real.exp (1 / 4 : ℝ)) * Real.exp (s - 1 / 4))
            (2 - Real.exp (1 / 4 : ℝ)) (1 / 4 : ℝ) := by
          have h := (((hasDerivAt_id' (1 / 4 : ℝ)).sub_const (1 / 4 : ℝ)).exp).const_mul
            (2 - Real.exp (1 / 4 : ℝ))
          simpa using h
        have hd2 : HasDerivWithinAt x
            (quadDynamics (x (1 / 4)) (quadFallback (x (1 / 4))) (d (1 / 4)))
            (Ici (1 / 4 : ℝ)) (1 / 4 : ℝ) := by
          convert hd1.hasDerivWithinAt.congr hOn (hOn le_rfl) using 1
          dsimp only [quadDynamics, quadFallback, x, d]
          rw [ite_eq_left le_rfl, ite_eq_right (lt_irrefl _)]
          ring
        exact hd2
      · have hev : x =ᶠ[𝓝 t] fun s : ℝ ↦ (2 - Real.exp (1 / 4 : ℝ)) * Real.exp (s - 1 / 4) := by
          filter_upwards [Ioi_mem_nhds ht_gt] with s hs
          exact ite_eq_right (not_le.mpr hs)
        have hd1 : HasDerivAt (fun s : ℝ ↦ (2 - Real.exp (1 / 4 : ℝ)) * Real.exp (s - 1 / 4))
            ((2 - Real.exp (1 / 4 : ℝ)) * Real.exp (t - 1 / 4)) t := by
          have h := (((hasDerivAt_id' t).sub_const (1 / 4 : ℝ)).exp).const_mul
            (2 - Real.exp (1 / 4 : ℝ))
          simpa using h
        have hd2 : HasDerivAt x (quadDynamics (x t) (quadFallback (x t)) (d t)) t := by
          convert hd1.congr_of_eventuallyEq hev using 1
          dsimp only [quadDynamics, quadFallback, x, d]
          rw [ite_eq_right (not_le.mpr ht_gt), ite_eq_right (not_lt.mpr ht_gt.le)]
          ring
        exact hd2.hasDerivWithinAt
  have hx_quarter_eq : x (1 / 4 : ℝ) = 2 - Real.exp (1 / 4 : ℝ) := by
    dsimp only [x]
    exact ite_eq_left le_rfl
  have hx_not_safe : x (1 / 4 : ℝ) ∉ leapSafeSet univ J 1 := by
    rw [mem_leapSafeSet_iff, not_and_or]
    right
    rw [not_le]
    dsimp only [J]
    rw [quad_leapValue_eq, hx_quarter_eq, max_eq_left (by linarith)]
    nlinarith
  have hx_not_fail : ∀ t ≥ 0, x t ∉ quadFailureSet := by
    intro t _
    rw [quadFailureSet, mem_Iic, not_le]
    dsimp only [x]
    split_ifs with ht
    · have hexp_le : Real.exp t ≤ Real.exp (1 / 4 : ℝ) := Real.exp_le_exp.mpr ht
      linarith
    · exact mul_pos (by linarith) (Real.exp_pos _)
  exact ⟨hx₀_safe, hd_adm, hx_traj, hx_not_safe, hx_not_fail⟩

/-- **Concrete instantiation of Theorem 4, Part 1 (`leapValue_budgetQPFeasibleSet_nonempty`)**
on the quadratic-effort system (zero abstract HJB binder). -/
theorem quad_budgetQP_nonempty {D κ x A_t : ℝ} (hD : 0 < D) (hκ : 0 < κ) (hA : A_t < D)
    (hH : 0 ≤ budgetBarrier
      (leapValue quadDynamics univ univ quadFailureSet quadFallback quadCost) D x A_t) :
    (budgetQPFeasibleSet quadDynamics univ univ quadCost
      (leapValue quadDynamics univ univ quadFailureSet quadFallback quadCost) D κ x A_t).Nonempty :=
  leapValue_budgetQPFeasibleSet_nonempty (X := univ) (F := quadFailureSet) (π_fb := quadFallback)
    hκ (mem_univ x) (mem_univ _) (fun w _ ↦ by dsimp [quadCost]; positivity)
    (fun z _ ↦ by rw [quad_leapValueENNReal_eq]; exact ENNReal.ofReal_ne_top)
    (fun z _ _ ↦ (quad_leapValue_hasDerivAt z).differentiableAt)
    (fun z _ _ d _ ↦ ⟨D, hD, quad_local_trajectory_on hD z d⟩) hH hA

/-- **Concrete instantiation of Theorem 4, Part 2
(`leapValue_budgetQP_preserves_barrier_and_safety`)** on the quadratic-effort system. -/
theorem quad_budgetQP_preserves_safety {D κ T x₀ : ℝ} {x u d : ℝ → ℝ}
    (hx₀_safe : x₀ ∈ leapSafeSet univ
      (leapValue quadDynamics univ univ quadFailureSet quadFallback quadCost) D)
    (hx₀_init : x 0 = x₀)
    (hx : IsDisturbedTrajectoryOn quadDynamics univ T x u d)
    (hℓ_cont : ContinuousOn (fun t ↦ quadCost (d t)) (Icc 0 T))
    (hA_lt : ∀ t ∈ Icc 0 T, disturbanceBudget quadCost d t < D)
    (hu_qp : ∀ t ∈ Ico 0 T,
      0 < leapValue quadDynamics univ univ quadFailureSet quadFallback quadCost (x t) →
      u t ∈ budgetQPFeasibleSet quadDynamics univ univ quadCost
        (leapValue quadDynamics univ univ quadFailureSet quadFallback quadCost)
        D κ (x t) (disturbanceBudget quadCost d t)) :
    ∀ t ∈ Icc 0 T,
      0 ≤ budgetBarrier
        (leapValue quadDynamics univ univ quadFailureSet quadFallback quadCost)
        D (x t) (disturbanceBudget quadCost d t) ∧
      x t ∉ quadFailureSet := by
  intro t ht
  have h := leapValue_budgetQP_preserves_barrier_and_safety
    quad_leapValue_contDiff.continuous.continuousOn
    (fun z _ _ ↦ (quad_leapValue_hasDerivAt z).differentiableAt)
    hx₀_safe hx₀_init hx (fun _ _ ↦ mem_univ _) hℓ_cont hA_lt hu_qp t ht
  exact ⟨h.2.1, h.2.2.2.2⟩

/-- **Concrete instantiation of the post-Theorem-4 quadratic-effort QP reduction**:
for the quadratic-effort system, `budgetQPFeasibleSet` reduces explicitly to the linear inequality
$2 x^2 - \kappa H(x, A) \leq 2 x u$ in $u$ for all $x > 0$. -/
theorem quad_budgetQPFeasibleSet_linear_iff {D κ x A u : ℝ} (hx : 0 < x) :
    u ∈ budgetQPFeasibleSet quadDynamics univ univ quadCost
        (leapValue quadDynamics univ univ quadFailureSet quadFallback quadCost) D κ x A ↔
      -κ * budgetBarrier (leapValue quadDynamics univ univ quadFailureSet quadFallback quadCost)
          D x A + 2 * x ^ 2 ≤ 2 * x * u := by
  let J := leapValue quadDynamics univ univ quadFailureSet quadFallback quadCost
  have hf_eq : quadDynamics =
      fun (_ : ℝ) u' d' ↦ (0 : ℝ) + ContinuousLinearMap.id ℝ ℝ u' +
        (-ContinuousLinearMap.id ℝ ℝ) d' := by
    ext _ u' d'; simp [quadDynamics, sub_eq_add_neg]
  have hℓ_eq : quadCost =
      fun d' : ℝ ↦ (1 / 2 : ℝ) * inner ℝ d' (ContinuousLinearEquiv.refl ℝ ℝ d') := by
    ext d'; simp [quadCost, sq]
  have hmem := mem_budgetQPFeasibleSet_controlAffine_quadraticEffort_iff J (fun _ ↦ (0 : ℝ))
    (fun _ ↦ ContinuousLinearMap.id ℝ ℝ) (fun _ ↦ -ContinuousLinearMap.id ℝ ℝ)
    (ContinuousLinearEquiv.refl ℝ ℝ) (fun w₁ w₂ ↦ by simp [mul_comm])
    (fun w ↦ by simpa [sq] using mul_self_nonneg w) univ D κ x A u
  dsimp only at hmem
  rw [← hf_eq, ← hℓ_eq] at hmem
  rw [hmem]
  have hderiv : fderiv ℝ J x = (2 * x) • ContinuousLinearMap.id ℝ ℝ := by
    have hd := quad_leapValue_hasDerivAt x
    rw [max_eq_left hx.le] at hd
    ext
    simpa [smul_eq_mul] using congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) hd.hasFDerivAt.fderiv
  have hv : disturbanceGradient J (fun _ ↦ -ContinuousLinearMap.id ℝ ℝ) x = -(2 * x) := by
    have h1 := inner_disturbanceGradient J (fun _ ↦ -ContinuousLinearMap.id ℝ ℝ) x (1 : ℝ)
    simp only [RCLike.inner_apply, conj_trivial, one_mul, hderiv,
      neg_apply, ContinuousLinearMap.id_apply, smul_apply,
      smul_eq_mul, mul_neg, mul_one] at h1
    exact h1
  simp only [mem_univ, true_and, map_zero, sub_zero, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, hderiv, smul_apply, smul_eq_mul, hv,
    ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.refl_apply, RCLike.inner_apply,
    conj_trivial]
  constructor <;> intro h <;> linarith

/-- Explicit closed-form disturbance-budget CBF-QP safety filter
$\pi_{\mathrm{D\text{-}safe\ qp}}(z, A)$ for the quadratic-effort system with
$\mathcal{U} = \mathbb{R}$ and $\pi_{\mathrm{nom}}(z) = 0$: returns
$\max\bigl(0,\, z - \frac{\kappa H(z, A)}{2 z}\bigr)$ when $H(z, A) \geq 0$ and $z \neq 0$
(and $0$ when $H(z, A) \geq 0$ and $z = 0$), reverting to the fallback policy
$\pi_{\mathrm{fb}}(z) = z$ when $H(z, A) < 0$. -/
noncomputable def quadBudgetQPFilter (D κ z A : ℝ) : ℝ :=
  if 0 ≤ budgetBarrier
      (leapValue quadDynamics univ univ quadFailureSet quadFallback quadCost) D z A then
    if z = 0 then 0
    else max 0 (z - κ * budgetBarrier
      (leapValue quadDynamics univ univ quadFailureSet quadFallback quadCost) D z A / (2 * z))
  else
    quadFallback z

theorem quadBudgetQPFilter_def (D κ z A : ℝ) :
    quadBudgetQPFilter D κ z A =
      if 0 ≤ budgetBarrier
          (leapValue quadDynamics univ univ quadFailureSet quadFallback quadCost) D z A then
        if z = 0 then 0
        else max 0 (z - κ * budgetBarrier
          (leapValue quadDynamics univ univ quadFailureSet quadFallback quadCost) D z A / (2 * z))
      else
        quadFallback z := by rfl

/-- **Concrete instantiation of Theorem 4 closed-loop disturbance-budget safety
(`leapValue_budgetQP_disturbanceBudgetSafe`)** on the quadratic-effort system with
$\mathcal{U} = \mathbb{R}$, $\pi_{\mathrm{nom}}(z) = 0$, $D > 0$, $\kappa > 0$, and the explicit
closed-form QP filter `quadBudgetQPFilter D κ`. -/
theorem quad_budgetQP_closedLoop_safe {D κ x₀ : ℝ} (hD : 0 < D) (hκ : 0 < κ)
    (hx₀_safe : x₀ ∈ leapSafeSet univ
      (leapValue quadDynamics univ univ quadFailureSet quadFallback quadCost) D) :
    ∀ d ∈ admissibleDisturbances univ quadCost D, ∀ T ≥ 0,
      ContinuousOn (fun t ↦ quadCost (d t)) (Icc 0 T) →
      ∀ x : ℝ → ℝ, x 0 = x₀ →
        IsDisturbedTrajectoryOn quadDynamics univ T x
          (fun t ↦ quadBudgetQPFilter D κ (x t) (disturbanceBudget quadCost d t)) d →
        ∀ t ∈ Icc 0 T,
          budgetBarrier (leapValue quadDynamics univ univ quadFailureSet quadFallback quadCost)
              D x₀ 0 * Real.exp (-κ * t) ≤
            budgetBarrier (leapValue quadDynamics univ univ quadFailureSet quadFallback quadCost)
              D (x t) (disturbanceBudget quadCost d t) ∧
          0 ≤ budgetBarrier (leapValue quadDynamics univ univ quadFailureSet quadFallback quadCost)
            D (x t) (disturbanceBudget quadCost d t) ∧
          D - disturbanceBudget quadCost d t ≤
            leapValue quadDynamics univ univ quadFailureSet quadFallback quadCost (x t) ∧
          0 < leapValue quadDynamics univ univ quadFailureSet quadFallback quadCost (x t) ∧
          x t ∉ quadFailureSet ∧
          quadBudgetQPFilter D κ (x t) (disturbanceBudget quadCost d t) ≤ quadFallback (x t) := by
  let J := leapValue quadDynamics univ univ quadFailureSet quadFallback quadCost
  have hmain : ∀ d ∈ admissibleDisturbances univ quadCost D, ∀ T ≥ 0,
      ContinuousOn (fun t ↦ quadCost (d t)) (Icc 0 T) →
      ∀ x : ℝ → ℝ, x 0 = x₀ →
        IsDisturbedTrajectoryOn quadDynamics univ T x
          (fun t ↦ quadBudgetQPFilter D κ (x t) (disturbanceBudget quadCost d t)) d →
        ∀ t ∈ Icc 0 T,
          budgetBarrier J D x₀ 0 * Real.exp (-κ * t) ≤
            budgetBarrier J D (x t) (disturbanceBudget quadCost d t) ∧
          0 ≤ budgetBarrier J D (x t) (disturbanceBudget quadCost d t) ∧
          D - disturbanceBudget quadCost d t ≤ J (x t) ∧
          0 < J (x t) ∧
          x t ∉ quadFailureSet := by
    refine leapValue_budgetQP_disturbanceBudgetSafe (U := univ) (π_nom := fun _ ↦ (0 : ℝ))
      (fun w _ ↦ by dsimp [quadCost]; positivity)
      (fun z _ ↦ by rw [quad_leapValueENNReal_eq]; exact ENNReal.ofReal_ne_top)
      quad_leapValue_contDiff.continuous.continuousOn
      (fun z _ _ ↦ (quad_leapValue_hasDerivAt z).differentiableAt)
      (fun z _ _ d _ ↦ ⟨D, hD, quad_local_trajectory_on hD z d⟩)
      (fun z _ A hA hH ↦ ?_)
      (fun z _ A _ hH_neg _ ↦ ?_)
      hx₀_safe
    · have hJ_pos : 0 < J z := (pos_of_budgetBarrier_nonneg_of_lt hH hA).2.2
      have hz_pos : 0 < z := by
        by_contra hle
        have hJ0 : J z = 0 := by
          dsimp only [J]
          rw [quad_leapValue_eq, max_eq_right (not_lt.mp hle)]
          norm_num
        linarith
      have hz_ne : z ≠ 0 := hz_pos.ne'
      have h2z_pos : 0 < 2 * z := by linarith
      let H := budgetBarrier J D z A
      let uMin := z - κ * H / (2 * z)
      have hu_eq : quadBudgetQPFilter D κ z A = max 0 uMin := by
        dsimp only [quadBudgetQPFilter, uMin, H, J]
        rw [ite_eq_left hH, ite_eq_right hz_ne]
      have hlin_iff : ∀ u : ℝ,
          u ∈ budgetQPFeasibleSet quadDynamics univ univ quadCost J D κ z A ↔ uMin ≤ u := by
        intro u
        rw [quad_budgetQPFeasibleSet_linear_iff hz_pos]
        dsimp only [uMin, H, J]
        constructor
        · intro h
          have hdiv : (-κ * budgetBarrier J D z A + 2 * z ^ 2) / (2 * z) ≤ u :=
            (div_le_iff₀ h2z_pos).mpr (by linarith)
          have heq : (-κ * budgetBarrier J D z A + 2 * z ^ 2) / (2 * z) =
              z - κ * budgetBarrier J D z A / (2 * z) := by
            field_simp [hz_ne]
            ring
          linarith
        · intro h
          have hmul : (z - κ * budgetBarrier J D z A / (2 * z)) * (2 * z) ≤ u * (2 * z) :=
            mul_le_mul_of_nonneg_right h h2z_pos.le
          have heq : (z - κ * budgetBarrier J D z A / (2 * z)) * (2 * z) =
              2 * z ^ 2 - κ * budgetBarrier J D z A := by
            field_simp [hz_ne]
          linarith
      rw [isBudgetQPMinimizer_def]
      refine ⟨(hlin_iff (quadBudgetQPFilter D κ z A)).mpr ?_, fun u hu ↦ ?_⟩
      · rw [hu_eq]
        exact le_max_right 0 uMin
      · have hu_ge : uMin ≤ u := (hlin_iff u).mp hu
        rw [hu_eq]
        simp only [cbfQPObjective_apply, sub_zero, Real.norm_eq_abs, sq_abs]
        by_cases hmin : uMin ≤ 0
        · rw [max_eq_left hmin]
          have hsq : 0 ≤ u ^ 2 := sq_nonneg u
          linarith
        · have hmin_pos : 0 < uMin := not_le.mp hmin
          rw [max_eq_right hmin_pos.le]
          nlinarith
    · dsimp only [quadBudgetQPFilter, J]
      exact ite_eq_right (not_le.mpr hH_neg)
  intro d hd T hT hℓ_cont x hx₀_init hx t ht
  obtain ⟨h1, h2, h3, h4, h5⟩ := hmain d hd T hT hℓ_cont x hx₀_init hx t ht
  refine ⟨h1, h2, h3, h4, h5, ?_⟩
  have hxt_pos : 0 < x t := not_le.mp h5
  have hxt_ne : x t ≠ 0 := hxt_pos.ne'
  dsimp only [quadBudgetQPFilter, quadFallback]
  rw [ite_eq_left h2, ite_eq_right hxt_ne]
  have hdiv_nonneg : 0 ≤ κ * budgetBarrier J D (x t) (disturbanceBudget quadCost d t) / (2 * x t) :=
    div_nonneg (mul_nonneg hκ.le h2) (by linarith)
  exact max_le hxt_pos.le (by linarith)

/-! ## 2. 1D Absolute-Effort Disturbed Integrator: $J^{\pi_{\mathrm{fb}}}(x) = \max(x, 0)$ -/

/-- Disturbed 1D integrator dynamics $f(x, u, d) = u - d$ on $\mathbb{R}$. -/
def integratorDynamics (_x u d : ℝ) : ℝ := u - d

/-- Fallback policy $\pi_{\mathrm{fb}}(x) = 0$ for the disturbed integrator. -/
def integratorFallback (_x : ℝ) : ℝ := 0

/-- Disturbance effort rate $\ell(d) = |d|$ for the disturbed integrator. -/
def integratorCost (d : ℝ) : ℝ := |d|

/-- Failure set $\mathcal{F} = (-\infty, 0]$ for the disturbed integrator. -/
def integratorFailureSet : Set ℝ := Iic 0

/-- Admissible disturbance set $\mathcal{D} = [0, \infty)$ for the disturbed integrator. -/
def integratorDisturbanceSet : Set ℝ := Ici 0

/-- Along any feasible failure trajectory of `integratorDynamics` starting at $x_0$ under
`integratorFallback` and disturbances in `integratorDisturbanceSet`, the cumulative disturbance
effort is at least $x_0$. -/
theorem integrator_effort_ge_initial_of_feasible
    {x₀ T : ℝ} {x d : ℝ → ℝ}
    (hfeas : IsFeasibleFailureTrajectory integratorDynamics univ integratorDisturbanceSet
      integratorFailureSet integratorFallback integratorCost x₀ T x d) :
    x₀ ≤ ∫ t in (0 : ℝ)..T, integratorCost (d t) := by
  rcases isFeasibleFailureTrajectory_iff.mp hfeas with ⟨hx₀, htraj, hd_mem, hd_int, hxT⟩
  have hT : 0 ≤ T := htraj.nonneg
  have hneg_eq : ∀ t ∈ Icc (0 : ℝ) T,
      integratorDynamics (x t) (integratorFallback (x t)) (d t) = -integratorCost (d t) := by
    intro t ht
    have hdt : 0 ≤ d t := hd_mem t ht
    simp [integratorDynamics, integratorFallback, integratorCost, abs_of_nonneg hdt]
  have hcont_uIcc : ContinuousOn x (uIcc 0 T) := by
    rw [uIcc_of_le hT]
    exact htraj.continuousOn
  have hderiv : ∀ t ∈ Ioo (min (0 : ℝ) T) (max (0 : ℝ) T),
      HasDerivWithinAt x (-integratorCost (d t)) (Ioi t) t := by
    rw [min_eq_left hT, max_eq_right hT]
    intro t ht
    have h1 := htraj.hasDerivWithinAt_Ici ⟨ht.1.le, ht.2⟩
    rw [hneg_eq t (Ioo_subset_Icc_self ht)] at h1
    exact h1.mono Ioi_subset_Ici_self
  have hint_neg : IntervalIntegrable (fun t ↦ -integratorCost (d t)) volume 0 T :=
    hd_int.neg
  have hftc := integral_eq_sub_of_hasDeriv_right hcont_uIcc hderiv hint_neg
  rw [intervalIntegral.integral_neg, hx₀] at hftc
  have hxT_nonpos : x T ≤ 0 := hxT
  linarith

/-- Explicit constant-disturbance failure trajectory for `integratorDynamics` from $x_0 > 0$:
setting $T = 1$, $d(t) = x_0$, and $x(t) = x_0 (1 - t)$ reaches $x(1) = 0 \in \mathcal{F}$ with
total effort $\int_0^1 |x_0| \, dt = x_0$. -/
theorem integrator_feasibleFailureTrajectory_of_pos {x₀ : ℝ} (hx₀ : 0 < x₀) :
    IsFeasibleFailureTrajectory integratorDynamics univ integratorDisturbanceSet
      integratorFailureSet integratorFallback integratorCost
      x₀ 1 (fun t ↦ x₀ * (1 - t)) (fun _ ↦ x₀) := by
  refine isFeasibleFailureTrajectory_iff.mpr
    ⟨by ring, isDisturbedTrajectoryOn_iff.mpr ⟨zero_le_one, ?_, fun _ _ ↦ mem_univ _, ?_⟩,
      fun _ _ ↦ le_of_lt hx₀, intervalIntegrable_const, ?_⟩
  · exact (continuous_const.mul (continuous_const.sub continuous_id)).continuousOn
  · intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ x₀ * (1 - s)) (-x₀) t := by
      simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).const_mul x₀
    have h2 : -x₀ = integratorDynamics (x₀ * (1 - t))
        (integratorFallback (x₀ * (1 - t))) x₀ := by
      simp [integratorDynamics, integratorFallback]
    rw [h2] at h1
    exact h1.hasDerivWithinAt
  · simp [integratorFailureSet]

/-- **Exact closed-form LEAP value in `ℝ≥0∞`** for the continuous-time disturbed integrator from
Eq. (5): $J_{\mathrm{ENNReal}}^{\pi_{\mathrm{fb}}}(x_0) = \mathrm{ENNReal.ofReal}(\max(x_0, 0))$. -/
theorem integrator_leapValueENNReal_eq (x₀ : ℝ) :
    leapValueENNReal integratorDynamics univ integratorDisturbanceSet
      integratorFailureSet integratorFallback integratorCost x₀ =
      ENNReal.ofReal (max x₀ 0) := by
  by_cases hx₀ : x₀ ≤ 0
  · rw [max_eq_right hx₀, ENNReal.ofReal_zero]
    exact leapValueENNReal_eq_zero_of_mem_failureSet
      (le_rfl : (0 : ℝ) ∈ integratorDisturbanceSet) (mem_univ x₀) hx₀
  · have hx₀_pos : 0 < x₀ := not_le.mp hx₀
    rw [max_eq_left (le_of_lt hx₀_pos)]
    refine le_antisymm ?_ ?_
    · have hfeas := integrator_feasibleFailureTrajectory_of_pos hx₀_pos
      have hle := leapValueENNReal_le_of_feasible hfeas
      have hint : ∫ t in (0 : ℝ)..1, integratorCost x₀ = x₀ := by
        simp [integratorCost, abs_of_pos hx₀_pos]
      rwa [hint] at hle
    · rw [leapValueENNReal_def]
      refine le_iInf fun T ↦ le_iInf fun x ↦ le_iInf fun d ↦ le_iInf fun hfeas ↦ ?_
      exact ENNReal.ofReal_le_ofReal (integrator_effort_ge_initial_of_feasible hfeas)

/-- **Exact closed-form real-valued LEAP value** for the continuous-time disturbed integrator
from Eq. (5): $J^{\pi_{\mathrm{fb}}}(x_0) = \max(x_0, 0)$. -/
theorem integrator_leapValue_eq (x₀ : ℝ) :
    leapValue integratorDynamics univ integratorDisturbanceSet
      integratorFailureSet integratorFallback integratorCost x₀ = max x₀ 0 := by
  rw [leapValue_def, integrator_leapValueENNReal_eq, ENNReal.toReal_ofReal (le_max_right x₀ 0)]

/-- The integrator LEAP value $J^{\pi_{\mathrm{fb}}}(x) = \max(x, 0)$ is continuous on $\mathbb{R}$
and has Fréchet derivative $\mathrm{id}$ at every $x > 0$ (illustrating Theorem 4's weakened
differentiability hypothesis on $\{J > 0\}$). -/
theorem integrator_leapValue_regularity :
    ContinuousOn (leapValue integratorDynamics univ integratorDisturbanceSet
      integratorFailureSet integratorFallback integratorCost) univ ∧
    ∀ x > 0, HasFDerivAt (leapValue integratorDynamics univ integratorDisturbanceSet
      integratorFailureSet integratorFallback integratorCost) (ContinuousLinearMap.id ℝ ℝ) x := by
  have hfun : leapValue integratorDynamics univ integratorDisturbanceSet
      integratorFailureSet integratorFallback integratorCost = fun x ↦ max x 0 :=
    funext integrator_leapValue_eq
  rw [hfun]
  refine ⟨(continuous_id.max continuous_const).continuousOn, fun x hx ↦ ?_⟩
  have h_ev : (fun y : ℝ ↦ max y 0) =ᶠ[𝓝 x] id := by
    filter_upwards [lt_mem_nhds hx] with y hy
    exact max_eq_left (le_of_lt hy)
  exact (hasFDerivAt_id x).congr_of_eventuallyEq h_ev

/-- **Concrete instantiation of Theorem 2** on the absolute-effort integrator. -/
theorem integrator_fallback_disturbanceBudgetSafe {D x₀ : ℝ}
    (hx₀ : x₀ ∈ leapSafeSet univ (leapValue integratorDynamics univ integratorDisturbanceSet
      integratorFailureSet integratorFallback integratorCost) D) :
    IsDisturbanceBudgetSafe integratorDynamics univ integratorDisturbanceSet
      integratorFailureSet integratorCost D integratorFallback x₀ :=
  leapSafeSet_disturbanceBudgetSafe (fun w _ ↦ abs_nonneg w) hx₀

/-- **Concrete instantiation of Theorem 3** on the absolute-effort integrator. -/
theorem integrator_switchingFilter_disturbanceBudgetSafe {D x₀ : ℝ} (π_nom : ℝ → ℝ)
    (hx₀ : x₀ ∈ leapSafeSet univ (leapValue integratorDynamics univ integratorDisturbanceSet
      integratorFailureSet integratorFallback integratorCost) D) :
    IsDisturbanceBudgetSafe integratorDynamics univ integratorDisturbanceSet
      integratorFailureSet integratorCost D
      (switchingFilter (leapValue integratorDynamics univ integratorDisturbanceSet
        integratorFailureSet integratorFallback integratorCost) D π_nom integratorFallback) x₀ :=
  switchingFilter_disturbanceBudgetSafe (fun w _ ↦ abs_nonneg w)
    integrator_leapValue_regularity.1 hx₀

/-- **Concrete instantiation of Corollary 1** on the absolute-effort integrator. -/
theorem integrator_switchingQPFilter_disturbanceBudgetSafe {D x₀ : ℝ} (α π_QP : ℝ → ℝ)
    (hx₀ : x₀ ∈ leapSafeSet univ (leapValue integratorDynamics univ integratorDisturbanceSet
      integratorFailureSet integratorFallback integratorCost) D) :
    IsDisturbanceBudgetSafe integratorDynamics univ integratorDisturbanceSet
      integratorFailureSet integratorCost D
      (switchingQPFilter integratorDynamics univ
        (leapValue integratorDynamics univ integratorDisturbanceSet
          integratorFailureSet integratorFallback integratorCost) D α π_QP
        integratorFallback) x₀ :=
  switchingQPFilter_disturbanceBudgetSafe (fun w _ ↦ abs_nonneg w)
    integrator_leapValue_regularity.1 hx₀

/-- **Concrete instantiation of Theorem 4, Part 1** on the absolute-effort integrator (where
$J(x) = \max(x, 0)$ is only $C^1$ on $\{J > 0\}$). -/
theorem integrator_budgetQP_nonempty {D κ x A_t : ℝ} (hD : 0 < D) (hκ : 0 < κ) (hA : A_t < D)
    (hH : 0 ≤ budgetBarrier (leapValue integratorDynamics univ integratorDisturbanceSet
      integratorFailureSet integratorFallback integratorCost) D x A_t) :
    (budgetQPFeasibleSet integratorDynamics univ integratorDisturbanceSet integratorCost
      (leapValue integratorDynamics univ integratorDisturbanceSet
        integratorFailureSet integratorFallback integratorCost) D κ x A_t).Nonempty := by
  refine leapValue_budgetQPFeasibleSet_nonempty (X := univ) (F := integratorFailureSet)
    (π_fb := integratorFallback) hκ (mem_univ x) (mem_univ _) (fun w _ ↦ abs_nonneg w)
    (fun z _ ↦ by rw [integrator_leapValueENNReal_eq]; exact ENNReal.ofReal_ne_top)
    (fun z _ hJz ↦ ?_) (fun z _ _ d _ ↦ ?_) hH hA
  · have hz_pos : 0 < z := by
      rw [integrator_leapValue_eq] at hJz
      rcases lt_max_iff.mp hJz with h | h
      · exact h
      · exact False.elim (lt_irrefl 0 h)
    exact (integrator_leapValue_regularity.2 z hz_pos).differentiableAt
  · refine ⟨D, hD, fun t ↦ z - d * t, by ring,
      isDisturbedTrajectoryOn_iff.mpr ⟨hD.le,
        (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn,
        fun _ _ ↦ mem_univ _, fun t _ ↦ ?_⟩⟩
    have hd : HasDerivAt (fun s : ℝ ↦ z - d * s)
        (integratorDynamics (z - d * t) (integratorFallback (z - d * t)) d) t := by
      convert (hasDerivAt_const t z).sub ((hasDerivAt_id' t).const_mul d) using 1
      dsimp [integratorDynamics, integratorFallback]
      ring
    exact hd.hasDerivWithinAt

/-- **Concrete instantiation of Theorem 4, Part 2** on the absolute-effort integrator. -/
theorem integrator_budgetQP_preserves_safety {D κ T x₀ : ℝ} {x u d : ℝ → ℝ}
    (hx₀_safe : x₀ ∈ leapSafeSet univ (leapValue integratorDynamics univ integratorDisturbanceSet
      integratorFailureSet integratorFallback integratorCost) D)
    (hx₀_init : x 0 = x₀)
    (hx : IsDisturbedTrajectoryOn integratorDynamics univ T x u d)
    (hd_mem : ∀ t ∈ Icc 0 T, d t ∈ integratorDisturbanceSet)
    (hℓ_cont : ContinuousOn (fun t ↦ integratorCost (d t)) (Icc 0 T))
    (hA_lt : ∀ t ∈ Icc 0 T, disturbanceBudget integratorCost d t < D)
    (hu_qp : ∀ t ∈ Ico 0 T,
      0 < leapValue integratorDynamics univ integratorDisturbanceSet
        integratorFailureSet integratorFallback integratorCost (x t) →
      u t ∈ budgetQPFeasibleSet integratorDynamics univ integratorDisturbanceSet integratorCost
        (leapValue integratorDynamics univ integratorDisturbanceSet
          integratorFailureSet integratorFallback integratorCost) D κ (x t)
        (disturbanceBudget integratorCost d t)) :
    ∀ t ∈ Icc 0 T,
      0 ≤ budgetBarrier (leapValue integratorDynamics univ integratorDisturbanceSet
        integratorFailureSet integratorFallback integratorCost) D (x t)
        (disturbanceBudget integratorCost d t) ∧
      x t ∉ integratorFailureSet := by
  intro t ht
  have h := leapValue_budgetQP_preserves_barrier_and_safety
    integrator_leapValue_regularity.1
    (fun z _ hJz ↦ by
      have hz_pos : 0 < z := by
        rw [integrator_leapValue_eq] at hJz
        rcases lt_max_iff.mp hJz with h | h
        · exact h
        · exact False.elim (lt_irrefl 0 h)
      exact (integrator_leapValue_regularity.2 z hz_pos).differentiableAt)
    hx₀_safe hx₀_init hx hd_mem hℓ_cont hA_lt hu_qp t ht
  exact ⟨h.2.1, h.2.2.2.2⟩

end Papers.arxiv_2609_28364
