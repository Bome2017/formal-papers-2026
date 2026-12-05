module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ligia Liani Barz, José Rafael Santos Furlanetto, and Fernando Deeke Sasse, "Compartmental
Epidemiological Models: Discussing Fundamental Elements via the SIR Model", arXiv:2609.21904,
https://arxiv.org/abs/2609.21904 (Letters in Biomathematics 13(3), 224-242 (2026)).
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# General Kermack–McKendrick SIR Model with Cumulative Force of Infection

This module formalizes Section 7.1 (`\label{subsec_sir_cum}`) of Barz, Furlanetto, and Sasse,
*Compartmental Epidemiological Models: Discussing Fundamental Elements via the SIR Model*
(`arXiv:2609.21904`, Letters in Biomathematics 13(3), 224–242, 2026), covering the survival and
renewal formulation of the general Kermack–McKendrick SIR model:

1. **Cumulative force of infection and exact survival integration**
   (`\label{eq-km1}`–`\label{eq-km3}`):
   Defines the unit-step cumulative force of infection
   $\Lambda(t) = \int_t^{t+1} \lambda(\tau)\,d\tau$ (`cumulativeForceOfInfection`), proves the exact
   one-step survival relation $S(t + 1) = \mathrm{e}^{-\Lambda(t)} S(t)$ from the differential
   equation $S'(s) = -\lambda(s) S(s)$ (`susceptible_step_eq_exp_neg_cumulativeForce`), and
   derives preservation of nonnegativity, strict positivity, and monotonicity.
2. **Small-$\Lambda$ linearization** (`\label{eq-km4}`):
   Quantifies the first-order approximation $\mathrm{e}^{-\Lambda} \approx 1 - \Lambda$ with sharp
   two-sided bounds $0 \le \mathrm{e}^{-\Lambda} - (1 - \Lambda) \le \Lambda^2 / 2$ for
   $\Lambda \ge 0$ (`exp_neg_sub_one_sub_bounds`), the corresponding susceptible-step error bounds
   (`susceptible_exp_sub_linear_bounds`), and the asymptotic estimate
   $\mathrm{e}^{-\Lambda} - (1 - \Lambda) = O(\Lambda^2)$ as $\Lambda \to 0$
   (`exp_neg_sub_one_sub_isBigO`).
3. **Continuous Kermack–McKendrick renewal integral identity** (`\label{eq-km5}`, `\label{eq-km6}`):
   Under the differential equation $S'(u) = -\lambda(u) S(u)$, the renewal equation
   $\lambda(u) = \int_0^\infty A(\tau)\lambda(u - \tau) S(u - \tau)\,d\tau$, and joint
   integrability on $(t, t + 1] \times (0, \infty)$, applies Fubini's theorem and the fundamental
   theorem of calculus to derive
   $\Lambda(t) = \int_0^\infty A(\tau)\,[S(t - \tau) - S(t + 1 - \tau)]\,d\tau$
   (`cumulativeForceOfInfection_eq_integral_kernel_diff`).
4. **Discrete Kermack–McKendrick incidence and renewal sum** (`\label{eq-km7}`):
   Defines the discrete unit-step incidence $C(t) = S(t) - S(t + 1)$ (`discreteIncidence`) and
   discrete cumulative force $\Lambda(t) = \sum_{j=1}^\infty A_j\,C(t - j)$
   (`discreteCumulativeForce`), proves its expansion in susceptible differences
   (`discreteCumulativeForce_eq_tsum_diff`), and proves summability and reduction to a finite sum
   when $S$ is constant in the distant past (`discreteCumulativeForce_eq_sum_of_const_past`).
5. **Non-degenerate continuous witness**:
   Constructs the explicit logistic SI epidemic $S(u) = (1 + \mathrm{e}^u)^{-1}$,
   $\lambda(u) = \mathrm{e}^u (1 + \mathrm{e}^u)^{-1}$ with constant infectivity kernel
   $A(\tau) = 1$, proving it satisfies the differential equation (`hasDerivAt_logisticS`), the
   renewal equation (`logisticLam_renewal`), joint integrability (`logistic_integrableOn`), and
   both sides of the renewal integral identity equal
   $\log((1 + \mathrm{e}^{t+1})/(1 + \mathrm{e}^t)) > 0$ (`logistic_cumulativeForce_eq`).

## Main declarations

* `Papers.arxiv_2609_21904.cumulativeForceOfInfection`,
  `Papers.arxiv_2609_21904.cumulativeForceOfInfection_def`
* `Papers.arxiv_2609_21904.susceptible_step_eq_exp_neg_cumulativeForce`,
  `Papers.arxiv_2609_21904.susceptible_step_nonneg`,
  `Papers.arxiv_2609_21904.susceptible_step_pos`,
  `Papers.arxiv_2609_21904.susceptible_step_le`
* `Papers.arxiv_2609_21904.exp_neg_sub_one_sub_bounds`,
  `Papers.arxiv_2609_21904.susceptible_exp_sub_linear_bounds`,
  `Papers.arxiv_2609_21904.exp_neg_sub_one_sub_isBigO`
* `Papers.arxiv_2609_21904.cumulativeForceOfInfection_eq_integral_kernel_diff`
* `Papers.arxiv_2609_21904.discreteIncidence`, `Papers.arxiv_2609_21904.discreteIncidence_def`,
  `discreteCumulativeForce`, `discreteCumulativeForce_def`,
  `Papers.arxiv_2609_21904.discreteCumulativeForce_eq_tsum_diff`,
  `Papers.arxiv_2609_21904.summable_discreteCumulativeForce_of_const_past`,
  `Papers.arxiv_2609_21904.discreteCumulativeForce_eq_sum_of_const_past`
* `Papers.arxiv_2609_21904.logisticS`, `Papers.arxiv_2609_21904.logisticLam`,
  `Papers.arxiv_2609_21904.hasDerivAt_logisticS`, `Papers.arxiv_2609_21904.logisticLam_renewal`,
  `logistic_integrableOn`, `logistic_cumulativeForce_eq`

## Source correspondence

* `main.tex` (`\label{subsec_sir_cum}`):
  * `\label{eq-km1}`–`\label{eq-km3}`: `Papers.arxiv_2609_21904.cumulativeForceOfInfection`,
    `Papers.arxiv_2609_21904.susceptible_step_eq_exp_neg_cumulativeForce`,
    `Papers.arxiv_2609_21904.susceptible_step_nonneg`,
    `Papers.arxiv_2609_21904.susceptible_step_pos`,
    `Papers.arxiv_2609_21904.susceptible_step_le`
  * `\label{eq-km4}`: `Papers.arxiv_2609_21904.exp_neg_sub_one_sub_bounds`,
    `Papers.arxiv_2609_21904.susceptible_exp_sub_linear_bounds`,
    `Papers.arxiv_2609_21904.exp_neg_sub_one_sub_isBigO`
  * `\label{eq-km5}`, `\label{eq-km6}`:
    `Papers.arxiv_2609_21904.cumulativeForceOfInfection_eq_integral_kernel_diff`,
    `Papers.arxiv_2609_21904.hasDerivAt_logisticS`, `Papers.arxiv_2609_21904.logisticLam_renewal`,
    `logistic_integrableOn`, `logistic_cumulativeForce_eq`
  * `\label{eq-km7}`: `Papers.arxiv_2609_21904.discreteIncidence`,
    `Papers.arxiv_2609_21904.discreteCumulativeForce`,
    `Papers.arxiv_2609_21904.discreteCumulativeForce_eq_tsum_diff`,
    `Papers.arxiv_2609_21904.summable_discreteCumulativeForce_of_const_past`,
    `Papers.arxiv_2609_21904.discreteCumulativeForce_eq_sum_of_const_past`
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace Papers.arxiv_2609_21904

/-! ### 1. Cumulative Force of Infection and Exact Survival Integration -/

/-- The unit-step cumulative force of infection $\Lambda(t) = \int_t^{t+1} \lambda(\tau)\,d\tau$
on the interval $(t, t + 1]$. -/
noncomputable def cumulativeForceOfInfection (lam : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ τ in t..(t + 1), lam τ

/-- Definitional unfolding of `cumulativeForceOfInfection`. -/
theorem cumulativeForceOfInfection_def (lam : ℝ → ℝ) (t : ℝ) :
    cumulativeForceOfInfection lam t = ∫ τ in t..(t + 1), lam τ :=
  rfl

/-- Exact one-step survival integration: if $S$ and $\lambda$ are continuous on $[t, t+1]$ and
$S'(s) = -\lambda(s) S(s)$ on $(t, t+1)$, then
$S(t + 1) = \mathrm{e}^{-\Lambda(t)} S(t)$. -/
theorem susceptible_step_eq_exp_neg_cumulativeForce {S lam : ℝ → ℝ} {t : ℝ}
    (hS_cont : ContinuousOn S (Icc t (t + 1)))
    (hlam_cont : ContinuousOn lam (Icc t (t + 1)))
    (hS_deriv : ∀ s ∈ Ioo t (t + 1), HasDerivAt S (-lam s * S s) s) :
    S (t + 1) = Real.exp (-cumulativeForceOfInfection lam t) * S t := by
  let F : ℝ → ℝ := fun s ↦ ∫ τ in t..s, lam τ
  let g : ℝ → ℝ := fun s ↦ S s * Real.exp (F s)
  have hlam_int : IntervalIntegrable lam volume t (t + 1) :=
    hlam_cont.intervalIntegrable_of_Icc (by linarith)
  have hF_cont : ContinuousOn F (Icc t (t + 1)) := by
    have hcont := intervalIntegral.continuousOn_primitive_interval' hlam_int left_mem_uIcc
    simpa [F, Set.uIcc_of_le (show t ≤ t + 1 by linarith)] using hcont
  have hg_cont : ContinuousOn g (Icc t (t + 1)) :=
    hS_cont.mul (Real.continuous_exp.comp_continuousOn hF_cont)
  have hg_deriv : ∀ s ∈ Ioo t (t + 1), HasDerivAt g 0 s := by
    intro s hs
    have hlam_int_s : IntervalIntegrable lam volume t s :=
      hlam_int.mono_set (by
        rw [Set.uIcc_of_le hs.1.le, Set.uIcc_of_le (show t ≤ t + 1 by linarith)]
        exact Icc_subset_Icc_right hs.2.le)
    have hlam_cont_s : ContinuousAt lam s :=
      hlam_cont.continuousAt (Icc_mem_nhds hs.1 hs.2)
    have hlam_meas : StronglyMeasurableAtFilter lam (𝓝 s) volume :=
      (hlam_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs
    have hF_deriv : HasDerivAt F (lam s) s :=
      intervalIntegral.integral_hasDerivAt_right hlam_int_s hlam_meas hlam_cont_s
    have h_exp : HasDerivAt (fun x ↦ Real.exp (F x)) (Real.exp (F s) * lam s) s :=
      hF_deriv.exp
    have hmul := (hS_deriv s hs).mul h_exp
    convert hmul using 1
    ring
  have hg_const : g (t + 1) = g t := by
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) (by linarith) hg_cont
      (fun s hs ↦ hg_deriv s hs)
    have hne : (t + 1) - t ≠ 0 := by norm_num
    have hsub : g (t + 1) - g t = 0 := by
      have h0 : (g (t + 1) - g t) / ((t + 1) - t) = 0 := hslope.symm
      exact (div_eq_zero_iff.mp h0).resolve_right hne
    linarith
  have hgt : g t = S t := by
    simp [g, F]
  have hg1 : S (t + 1) * Real.exp (cumulativeForceOfInfection lam t) = S t := by
    simpa [g, F, cumulativeForceOfInfection_def, hgt] using hg_const
  calc
    S (t + 1) = S (t + 1) * Real.exp (cumulativeForceOfInfection lam t) *
        Real.exp (-cumulativeForceOfInfection lam t) := by
          rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ = S t * Real.exp (-cumulativeForceOfInfection lam t) := by rw [hg1]
    _ = Real.exp (-cumulativeForceOfInfection lam t) * S t := mul_comm _ _

/-- Under the survival ODE $S'(s) = -\lambda(s) S(s)$ on $(t, t+1)$, nonnegativity of $S$ is
preserved across a unit time step. -/
theorem susceptible_step_nonneg {S lam : ℝ → ℝ} {t : ℝ}
    (hS_cont : ContinuousOn S (Icc t (t + 1)))
    (hlam_cont : ContinuousOn lam (Icc t (t + 1)))
    (hS_deriv : ∀ s ∈ Ioo t (t + 1), HasDerivAt S (-lam s * S s) s)
    (hSt : 0 ≤ S t) :
    0 ≤ S (t + 1) := by
  rw [susceptible_step_eq_exp_neg_cumulativeForce hS_cont hlam_cont hS_deriv]
  exact mul_nonneg (Real.exp_nonneg _) hSt

/-- Under the survival ODE $S'(s) = -\lambda(s) S(s)$ on $(t, t+1)$, strict positivity of $S$ is
preserved across a unit time step. -/
theorem susceptible_step_pos {S lam : ℝ → ℝ} {t : ℝ}
    (hS_cont : ContinuousOn S (Icc t (t + 1)))
    (hlam_cont : ContinuousOn lam (Icc t (t + 1)))
    (hS_deriv : ∀ s ∈ Ioo t (t + 1), HasDerivAt S (-lam s * S s) s)
    (hSt : 0 < S t) :
    0 < S (t + 1) := by
  rw [susceptible_step_eq_exp_neg_cumulativeForce hS_cont hlam_cont hS_deriv]
  exact mul_pos (Real.exp_pos _) hSt

/-- Under the survival ODE $S'(s) = -\lambda(s) S(s)$ on $(t, t+1)$, if $S(t) \ge 0$ and
$\lambda \ge 0$ on $[t, t+1]$, then $S(t + 1) \le S(t)$. -/
theorem susceptible_step_le {S lam : ℝ → ℝ} {t : ℝ}
    (hS_cont : ContinuousOn S (Icc t (t + 1)))
    (hlam_cont : ContinuousOn lam (Icc t (t + 1)))
    (hS_deriv : ∀ s ∈ Ioo t (t + 1), HasDerivAt S (-lam s * S s) s)
    (hSt : 0 ≤ S t)
    (hlam_nonneg : ∀ s ∈ Icc t (t + 1), 0 ≤ lam s) :
    S (t + 1) ≤ S t := by
  rw [susceptible_step_eq_exp_neg_cumulativeForce hS_cont hlam_cont hS_deriv]
  have hΛ_nonneg : 0 ≤ cumulativeForceOfInfection lam t := by
    rw [cumulativeForceOfInfection_def]
    exact intervalIntegral.integral_nonneg (by linarith) hlam_nonneg
  have hexp_le : Real.exp (-cumulativeForceOfInfection lam t) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    linarith
  calc
    Real.exp (-cumulativeForceOfInfection lam t) * S t ≤ 1 * S t :=
      mul_le_mul_of_nonneg_right hexp_le hSt
    _ = S t := one_mul _

/-! ### 2. Small-$\Lambda$ Linearization Bounds and Asymptotics -/

/-- Two-sided quadratic error bounds for the linear approximation $\mathrm{e}^{-\Lambda} \approx
1 - \Lambda$ when $\Lambda \ge 0$:
$0 \le \mathrm{e}^{-\Lambda} - (1 - \Lambda) \le \Lambda^2 / 2$. -/
theorem exp_neg_sub_one_sub_bounds {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    0 ≤ Real.exp (-Λ) - (1 - Λ) ∧ Real.exp (-Λ) - (1 - Λ) ≤ Λ ^ 2 / 2 := by
  constructor
  · linarith [Real.one_sub_le_exp_neg Λ]
  · let h : ℝ → ℝ := fun x ↦ 1 - x + x ^ 2 / 2 - Real.exp (-x)
    have hh_deriv : ∀ x : ℝ, HasDerivAt h (x - 1 + Real.exp (-x)) x := by
      intro x
      have h1 : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
      have h2 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x := by
        have hp : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
          simpa using (hasDerivAt_pow 2 x)
        convert hp.div_const 2 using 1
        ring
      have h3 : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (-Real.exp (-x)) x := by
        simpa using (hasDerivAt_id x).neg.exp
      convert (h1.add h2).sub h3 using 1
      ring
    have hh_mono : MonotoneOn h (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun x _ ↦ (hh_deriv x).continuousAt.continuousWithinAt)
        (fun x _ ↦ (hh_deriv x).differentiableAt.differentiableWithinAt) ?_
      intro x _
      rw [(hh_deriv x).deriv]
      linarith [Real.one_sub_le_exp_neg x]
    have hh0 : h 0 = 0 := by
      simp [h]
    have hhΛ : 0 ≤ h Λ := by
      rw [← hh0]
      exact hh_mono le_rfl hΛ hΛ
    dsimp only [h] at hhΛ
    linarith

/-- Two-sided error bounds for the linearized susceptible update
$S(t + 1) = \mathrm{e}^{-\Lambda} S_0 \approx (1 - \Lambda) S_0$ when $S_0 \ge 0$ and
$\Lambda \ge 0$. -/
theorem susceptible_exp_sub_linear_bounds {S₀ Λ : ℝ} (hS₀ : 0 ≤ S₀) (hΛ : 0 ≤ Λ) :
    0 ≤ Real.exp (-Λ) * S₀ - (1 - Λ) * S₀ ∧
      Real.exp (-Λ) * S₀ - (1 - Λ) * S₀ ≤ Λ ^ 2 * S₀ / 2 := by
  rcases exp_neg_sub_one_sub_bounds hΛ with ⟨hlo, hhi⟩
  constructor
  · have : 0 ≤ (Real.exp (-Λ) - (1 - Λ)) * S₀ := mul_nonneg hlo hS₀
    linarith
  · have : (Real.exp (-Λ) - (1 - Λ)) * S₀ ≤ (Λ ^ 2 / 2) * S₀ :=
      mul_le_mul_of_nonneg_right hhi hS₀
    linarith

/-- Asymptotic quadratic error estimate for the small-$\Lambda$ escape-probability approximation:
$\mathrm{e}^{-\Lambda} - (1 - \Lambda) = O(\Lambda^2)$ as $\Lambda \to 0$. -/
theorem exp_neg_sub_one_sub_isBigO :
    (fun Λ : ℝ ↦ Real.exp (-Λ) - (1 - Λ)) =O[𝓝 (0 : ℝ)] (fun Λ : ℝ ↦ Λ ^ 2) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with Λ hΛ
  have hΛ_abs : |Λ| < 1 := by
    simpa [Metric.mem_ball, Real.dist_eq] using hΛ
  have hbound := Real.exp_bound (x := -Λ) (n := 2) (by simpa [abs_neg] using hΛ_abs.le)
    (by decide)
  have hsum : (∑ m ∈ Finset.range 2, (-Λ) ^ m / (m.factorial : ℝ)) = 1 - Λ := by
    simp [Finset.sum_range_succ]
    ring
  rw [hsum] at hbound
  have hcoeff : ((2 : ℕ).succ : ℝ) / ((2 : ℕ).factorial * (2 : ℕ) : ℝ) = (3 : ℝ) / 4 := by
    norm_num [Nat.factorial]
  rw [hcoeff, abs_neg, sq_abs] at hbound
  have hnonneg : 0 ≤ Λ ^ 2 := sq_nonneg Λ
  have hle : |Real.exp (-Λ) - (1 - Λ)| ≤ 1 * |Λ ^ 2| := by
    rw [abs_of_nonneg hnonneg]
    linarith
  simpa [Real.norm_eq_abs] using hle

/-! ### 3. Continuous Kermack–McKendrick Renewal Integral Identity -/

/-- Continuous Kermack–McKendrick renewal integral identity: if $S'(u) = -\lambda(u) S(u)$ on
$\mathbb{R}$, $\lambda(u) = \int_0^\infty A(\tau)\lambda(u-\tau)S(u-\tau)\,d\tau$ for
$u \in (t, t+1]$, the product integrand is jointly integrable on $(t, t+1] \times (0, \infty)$,
and $u \mapsto \lambda(u-\tau) S(u-\tau)$ is interval integrable on $[t, t+1]$ for each
$\tau > 0$, then
$\Lambda(t) = \int_0^\infty A(\tau)\,[S(t - \tau) - S(t + 1 - \tau)]\,d\tau$. -/
theorem cumulativeForceOfInfection_eq_integral_kernel_diff {A S lam : ℝ → ℝ} {t : ℝ}
    (hS : ∀ u : ℝ, HasDerivAt S (-lam u * S u) u)
    (hS_int : ∀ τ ∈ Ioi (0 : ℝ),
      IntervalIntegrable (fun u ↦ lam (u - τ) * S (u - τ)) volume t (t + 1))
    (hrenew : ∀ u ∈ Ioc t (t + 1),
      lam u = ∫ τ in Ioi (0 : ℝ), A τ * (lam (u - τ) * S (u - τ)))
    (hint : IntegrableOn
      (fun p : ℝ × ℝ ↦ A p.2 * (lam (p.1 - p.2) * S (p.1 - p.2)))
      (Ioc t (t + 1) ×ˢ Ioi (0 : ℝ)) (volume.prod volume)) :
    cumulativeForceOfInfection lam t =
      ∫ τ in Ioi (0 : ℝ), A τ * (S (t - τ) - S (t + 1 - τ)) := by
  have hle : t ≤ t + 1 := by linarith
  have hstep1 : cumulativeForceOfInfection lam t =
      ∫ u in Ioc t (t + 1),
        ∫ τ in Ioi (0 : ℝ), A τ * (lam (u - τ) * S (u - τ)) := by
    rw [cumulativeForceOfInfection_def, intervalIntegral.integral_of_le hle]
    exact setIntegral_congr_fun measurableSet_Ioc hrenew
  have hprod : Integrable
      (Function.uncurry fun u τ : ℝ ↦ A τ * (lam (u - τ) * S (u - τ)))
      ((volume.restrict (Ioc t (t + 1))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    rw [Measure.prod_restrict]
    exact hint
  have hstep2 :
      (∫ u in Ioc t (t + 1),
        ∫ τ in Ioi (0 : ℝ), A τ * (lam (u - τ) * S (u - τ))) =
      ∫ τ in Ioi (0 : ℝ),
        ∫ u in Ioc t (t + 1), A τ * (lam (u - τ) * S (u - τ)) :=
    integral_integral_swap hprod
  rw [hstep1, hstep2]
  refine setIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦ ?_
  rw [integral_const_mul, ← intervalIntegral.integral_of_le hle]
  have hderiv : ∀ u ∈ uIcc t (t + 1),
      HasDerivAt (fun x ↦ -S (x - τ)) (lam (u - τ) * S (u - τ)) u := by
    intro u _
    have hsub : HasDerivAt (fun x : ℝ ↦ x - τ) 1 u :=
      (hasDerivAt_id u).sub_const τ
    have hcomp := ((hS (u - τ)).comp u hsub).neg
    have hval : -(-lam (u - τ) * S (u - τ) * 1) = lam (u - τ) * S (u - τ) := by ring
    rw [← hval]
    exact hcomp
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hS_int τ hτ)
  rw [hftc]
  ring

/-! ### 4. Discrete Kermack–McKendrick Incidence and Renewal Sum -/

/-- Discrete unit-step incidence $C(t) = S(t) - S(t + 1)$ over $(t, t + 1]$. -/
def discreteIncidence (S : ℤ → ℝ) (t : ℤ) : ℝ :=
  S t - S (t + 1)

/-- Definitional unfolding of `discreteIncidence`. -/
@[simp, grind =]
theorem discreteIncidence_def (S : ℤ → ℝ) (t : ℤ) :
    discreteIncidence S t = S t - S (t + 1) :=
  rfl

/-- Discrete Kermack–McKendrick cumulative force of infection
$\Lambda(t) = \sum_{j=1}^\infty A_j\,C(t - j)$, indexed by `j : ℕ` via `j + 1`. -/
noncomputable def discreteCumulativeForce (A : ℕ → ℝ) (S : ℤ → ℝ) (t : ℤ) : ℝ :=
  ∑' j : ℕ, A (j + 1) * discreteIncidence S (t - (j + 1))

/-- Definitional unfolding of `discreteCumulativeForce`. -/
theorem discreteCumulativeForce_def (A : ℕ → ℝ) (S : ℤ → ℝ) (t : ℤ) :
    discreteCumulativeForce A S t =
      ∑' j : ℕ, A (j + 1) * discreteIncidence S (t - (j + 1)) :=
  rfl

/-- Expansion of the discrete cumulative force of infection directly in terms of susceptible
differences $S(t - j) - S(t + 1 - j)$ for $j \ge 1$. -/
theorem discreteCumulativeForce_eq_tsum_diff (A : ℕ → ℝ) (S : ℤ → ℝ) (t : ℤ) :
    discreteCumulativeForce A S t =
      ∑' j : ℕ, A (j + 1) * (S (t - (j + 1)) - S (t + 1 - (j + 1))) := by
  rw [discreteCumulativeForce_def]
  congr 1
  ext j
  simp only [discreteIncidence_def]
  have harg : t - ((j : ℤ) + 1) + 1 = t + 1 - ((j : ℤ) + 1) := by ring
  rw [harg]

private lemma discreteIncidence_eq_zero_of_const_past {S : ℤ → ℝ} {t₀ s : ℤ}
    (hconst : ∀ u < t₀, S u = S t₀) (hs : s < t₀) :
    discreteIncidence S s = 0 := by
  have hS1 : S s = S t₀ := hconst s hs
  have hle : s + 1 ≤ t₀ := by omega
  have hS2 : S (s + 1) = S t₀ := by
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hconst (s + 1) hlt
    · rw [heq]
  simp [discreteIncidence_def, hS1, hS2]

/-- If $S$ is constant strictly before $t_0$ (equivalently $S(s) = S(t_0)$ for all $s < t_0$),
then the discrete cumulative force series has finite support and is unconditionally summable. -/
theorem summable_discreteCumulativeForce_of_const_past (A : ℕ → ℝ) {S : ℤ → ℝ} {t₀ : ℤ}
    (hconst : ∀ s < t₀, S s = S t₀) (t : ℤ) :
    Summable (fun j : ℕ ↦ A (j + 1) * discreteIncidence S (t - (j + 1))) := by
  let n : ℕ := Int.toNat (max (t - t₀ + 1) 0)
  refine summable_of_ne_finset_zero (s := Finset.range n) fun j hj ↦ ?_
  have hjn : n ≤ j := by simpa [Finset.mem_range] using hj
  have hlt : t - ((j : ℤ) + 1) < t₀ := by omega
  rw [discreteIncidence_eq_zero_of_const_past hconst hlt, mul_zero]

/-- If $S$ is constant before $t_0$ ($S(s) = S(t_0)$ for all $s < t_0$), then for every $n \in
\mathbb{N}$ with $t - n < t_0$ the infinite discrete renewal series collapses to the finite sum
over $j \in \{0, \dots, n - 1\}$. -/
theorem discreteCumulativeForce_eq_sum_of_const_past (A : ℕ → ℝ) {S : ℤ → ℝ} {t₀ : ℤ}
    (hconst : ∀ s < t₀, S s = S t₀) {t : ℤ} {n : ℕ} (hn : t - n < t₀) :
    discreteCumulativeForce A S t =
      ∑ j ∈ Finset.range n, A (j + 1) * discreteIncidence S (t - (j + 1)) := by
  rw [discreteCumulativeForce_def]
  refine tsum_eq_sum fun j hj ↦ ?_
  have hjn : n ≤ j := by simpa [Finset.mem_range] using hj
  have hlt : t - ((j : ℤ) + 1) < t₀ := by omega
  rw [discreteIncidence_eq_zero_of_const_past hconst hlt, mul_zero]

/-! ### 5. Non-Degenerate Witness: Logistic SI Epidemic -/

/-- Susceptible fraction $S(u) = (1 + \mathrm{e}^u)^{-1}$ of the logistic SI epidemic. -/
noncomputable def logisticS (u : ℝ) : ℝ :=
  (1 + Real.exp u)⁻¹

/-- Definitional unfolding of `logisticS`. -/
theorem logisticS_def (u : ℝ) : logisticS u = (1 + Real.exp u)⁻¹ :=
  rfl

/-- Force of infection $\lambda(u) = \mathrm{e}^u (1 + \mathrm{e}^u)^{-1}$ of the logistic SI
epidemic. -/
noncomputable def logisticLam (u : ℝ) : ℝ :=
  Real.exp u * (1 + Real.exp u)⁻¹

/-- Definitional unfolding of `logisticLam`. -/
theorem logisticLam_def (u : ℝ) : logisticLam u = Real.exp u * (1 + Real.exp u)⁻¹ :=
  rfl

private lemma one_add_exp_pos (u : ℝ) : 0 < 1 + Real.exp u := by
  linarith [Real.exp_pos u]

private lemma one_add_exp_ne_zero (u : ℝ) : 1 + Real.exp u ≠ 0 :=
  (one_add_exp_pos u).ne'

/-- The logistic SI susceptible curve satisfies the survival ODE
$S'(u) = -\lambda(u) S(u)$ for every $u \in \mathbb{R}$. -/
theorem hasDerivAt_logisticS (u : ℝ) :
    HasDerivAt logisticS (-logisticLam u * logisticS u) u := by
  have hden : HasDerivAt (fun x : ℝ ↦ 1 + Real.exp x) (Real.exp u) u := by
    simpa using (Real.hasDerivAt_exp u).const_add (1 : ℝ)
  have hinv : HasDerivAt (fun x : ℝ ↦ (1 + Real.exp x)⁻¹)
      (-Real.exp u / (1 + Real.exp u) ^ 2) u :=
    hden.inv (one_add_exp_ne_zero u)
  have hval : -Real.exp u / (1 + Real.exp u) ^ 2 = -logisticLam u * logisticS u := by
    simp only [logisticLam_def, logisticS_def]
    field_simp [one_add_exp_ne_zero u]
  rw [← hval]
  exact hinv

private lemma hasDerivAt_logisticS_sub (u τ : ℝ) :
    HasDerivAt (fun x ↦ logisticS (u - x))
      (logisticLam (u - τ) * logisticS (u - τ)) τ := by
  have hsub : HasDerivAt (fun x : ℝ ↦ u - x) (-1) τ := by
    simpa using (hasDerivAt_id τ).const_sub u
  have hcomp := (hasDerivAt_logisticS (u - τ)).comp τ hsub
  have hval : (-logisticLam (u - τ) * logisticS (u - τ)) * (-1) =
      logisticLam (u - τ) * logisticS (u - τ) := by
    ring
  rw [← hval]
  exact hcomp

private lemma tendsto_logisticS_sub_atTop (u : ℝ) :
    Tendsto (fun τ : ℝ ↦ logisticS (u - τ)) atTop (𝓝 1) := by
  have hsub : Tendsto (fun τ : ℝ ↦ u - τ) atTop atBot := by
    simpa [sub_eq_add_neg] using
      tendsto_atBot_add_const_left atTop u tendsto_neg_atTop_atBot
  have hexp : Tendsto (fun τ : ℝ ↦ Real.exp (u - τ)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hsub
  have hadd : Tendsto (fun τ : ℝ ↦ 1 + Real.exp (u - τ)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add hexp
  simpa [logisticS_def] using hadd.inv₀ (by norm_num)

/-- The logistic SI epidemic satisfies the Kermack–McKendrick renewal equation with unit
infectivity kernel $A(\tau) = 1$:
$\lambda(u) = \int_0^\infty 1 \cdot \lambda(u - \tau) S(u - \tau)\,d\tau$. -/
theorem logisticLam_renewal (u : ℝ) :
    logisticLam u =
      ∫ τ in Ioi (0 : ℝ), (1 : ℝ) * (logisticLam (u - τ) * logisticS (u - τ)) := by
  have hnonneg : ∀ τ ∈ Ioi (0 : ℝ), 0 ≤ logisticLam (u - τ) * logisticS (u - τ) := by
    intro τ _
    have hpos : 0 < 1 + Real.exp (u - τ) := one_add_exp_pos (u - τ)
    simp only [logisticLam_def, logisticS_def]
    positivity
  have hftc := integral_Ioi_of_hasDerivAt_of_nonneg'
    (g := fun τ ↦ logisticS (u - τ))
    (g' := fun τ ↦ logisticLam (u - τ) * logisticS (u - τ))
    (a := (0 : ℝ)) (l := (1 : ℝ))
    (fun τ _ ↦ hasDerivAt_logisticS_sub u τ)
    hnonneg
    (tendsto_logisticS_sub_atTop u)
  simp only [one_mul, sub_zero] at hftc ⊢
  rw [hftc]
  simp only [logisticLam_def, logisticS_def]
  field_simp [one_add_exp_ne_zero u]
  ring

/-- Joint integrability of the logistic SI renewal integrand on $(t, t + 1] \times (0, \infty)$
for every $t \in \mathbb{R}$. -/
theorem logistic_integrableOn (t : ℝ) :
    IntegrableOn
      (fun p : ℝ × ℝ ↦ (1 : ℝ) * (logisticLam (p.1 - p.2) * logisticS (p.1 - p.2)))
      (Ioc t (t + 1) ×ˢ Ioi (0 : ℝ)) (volume.prod volume) := by
  have hcont : Continuous
      (fun p : ℝ × ℝ ↦ (1 : ℝ) * (logisticLam (p.1 - p.2) * logisticS (p.1 - p.2))) := by
    have hsub : Continuous (fun p : ℝ × ℝ ↦ p.1 - p.2) := continuous_fst.sub continuous_snd
    have hexp : Continuous (fun p : ℝ × ℝ ↦ Real.exp (p.1 - p.2)) :=
      Real.continuous_exp.comp hsub
    have hden : Continuous (fun p : ℝ × ℝ ↦ (1 + Real.exp (p.1 - p.2))⁻¹) :=
      (continuous_const.add hexp).inv₀ (fun p ↦ one_add_exp_ne_zero (p.1 - p.2))
    have hfun : (fun p : ℝ × ℝ ↦ (1 : ℝ) * (logisticLam (p.1 - p.2) * logisticS (p.1 - p.2))) =
        fun p : ℝ × ℝ ↦ (1 : ℝ) * ((Real.exp (p.1 - p.2) * (1 + Real.exp (p.1 - p.2))⁻¹) *
          (1 + Real.exp (p.1 - p.2))⁻¹) := by
      funext p
      simp [logisticLam_def, logisticS_def]
    rw [hfun]
    exact continuous_const.mul ((hexp.mul hden).mul hden)
  have hdom : IntegrableOn (fun p : ℝ × ℝ ↦ Real.exp (t + 1) * Real.exp (-p.2))
      (Ioc t (t + 1) ×ˢ Ioi (0 : ℝ)) (volume.prod volume) := by
    have h1 : IntegrableOn (fun _ : ℝ ↦ Real.exp (t + 1)) (Ioc t (t + 1)) volume :=
      integrableOn_const (by simp)
    have h2 : IntegrableOn (fun τ : ℝ ↦ Real.exp (-τ)) (Ioi (0 : ℝ)) volume :=
      integrableOn_exp_neg_Ioi 0
    have hprod := h1.mul_prod h2
    rwa [Measure.prod_restrict] at hprod
  refine hdom.mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioi)] with p hp
  have hu : p.1 ≤ t + 1 := hp.1.2
  have hpos : 0 < 1 + Real.exp (p.1 - p.2) := one_add_exp_pos (p.1 - p.2)
  have hge1 : 1 ≤ 1 + Real.exp (p.1 - p.2) := by linarith [Real.exp_pos (p.1 - p.2)]
  have hinv_le : (1 + Real.exp (p.1 - p.2))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hge1
  have hnonneg : 0 ≤ (1 : ℝ) * (logisticLam (p.1 - p.2) * logisticS (p.1 - p.2)) := by
    simp only [logisticLam_def, logisticS_def]
    positivity
  rw [Real.norm_of_nonneg hnonneg, one_mul]
  simp only [logisticLam_def, logisticS_def]
  have hprod_le :
      Real.exp (p.1 - p.2) * (1 + Real.exp (p.1 - p.2))⁻¹ * (1 + Real.exp (p.1 - p.2))⁻¹ ≤
        Real.exp (p.1 - p.2) := by
    have h1 : (1 + Real.exp (p.1 - p.2))⁻¹ * (1 + Real.exp (p.1 - p.2))⁻¹ ≤ 1 := by
      nlinarith [inv_nonneg.mpr hpos.le]
    calc
      Real.exp (p.1 - p.2) * (1 + Real.exp (p.1 - p.2))⁻¹ * (1 + Real.exp (p.1 - p.2))⁻¹
          = Real.exp (p.1 - p.2) *
              ((1 + Real.exp (p.1 - p.2))⁻¹ * (1 + Real.exp (p.1 - p.2))⁻¹) := by ring
      _ ≤ Real.exp (p.1 - p.2) * 1 := mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _)
      _ = Real.exp (p.1 - p.2) := mul_one _
  calc
    Real.exp (p.1 - p.2) * (1 + Real.exp (p.1 - p.2))⁻¹ * (1 + Real.exp (p.1 - p.2))⁻¹
        ≤ Real.exp (p.1 - p.2) := hprod_le
    _ = Real.exp p.1 * Real.exp (-p.2) := by rw [sub_eq_add_neg, Real.exp_add]
    _ ≤ Real.exp (t + 1) * Real.exp (-p.2) :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hu) (Real.exp_nonneg _)

/-- Non-degenerate verification of the renewal integral identity on the logistic SI epidemic:
both sides equal $\log((1 + \mathrm{e}^{t+1})/(1 + \mathrm{e}^t)) > 0$. -/
theorem logistic_cumulativeForce_eq (t : ℝ) :
    cumulativeForceOfInfection logisticLam t =
        Real.log ((1 + Real.exp (t + 1)) / (1 + Real.exp t)) ∧
      (∫ τ in Ioi (0 : ℝ), (1 : ℝ) * (logisticS (t - τ) - logisticS (t + 1 - τ))) =
        Real.log ((1 + Real.exp (t + 1)) / (1 + Real.exp t)) ∧
      0 < Real.log ((1 + Real.exp (t + 1)) / (1 + Real.exp t)) := by
  have hcont_S : Continuous logisticS := by
    have hfun : logisticS = fun u : ℝ ↦ (1 + Real.exp u)⁻¹ := funext logisticS_def
    rw [hfun]
    exact (continuous_const.add Real.continuous_exp).inv₀ one_add_exp_ne_zero
  have hcont_lam : Continuous logisticLam := by
    have hfun : logisticLam = fun u : ℝ ↦ Real.exp u * logisticS u := by
      funext u
      simp [logisticLam_def, logisticS_def]
    rw [hfun]
    exact Real.continuous_exp.mul hcont_S
  have hS_int : ∀ τ ∈ Ioi (0 : ℝ),
      IntervalIntegrable (fun u ↦ logisticLam (u - τ) * logisticS (u - τ)) volume t (t + 1) := by
    intro τ _
    have hcont : Continuous (fun u : ℝ ↦ logisticLam (u - τ) * logisticS (u - τ)) :=
      (hcont_lam.comp (continuous_id.sub continuous_const)).mul
        (hcont_S.comp (continuous_id.sub continuous_const))
    exact hcont.intervalIntegrable t (t + 1)
  have hrenewal_eq := cumulativeForceOfInfection_eq_integral_kernel_diff
    hasDerivAt_logisticS hS_int (fun u _ ↦ logisticLam_renewal u) (logistic_integrableOn t)
  have hftc_lam :
      cumulativeForceOfInfection logisticLam t =
        Real.log ((1 + Real.exp (t + 1)) / (1 + Real.exp t)) := by
    rw [cumulativeForceOfInfection_def]
    have hderiv : ∀ u ∈ uIcc t (t + 1),
        HasDerivAt (fun x ↦ Real.log (1 + Real.exp x)) (logisticLam u) u := by
      intro u _
      have hden : HasDerivAt (fun x : ℝ ↦ 1 + Real.exp x) (Real.exp u) u := by
        simpa using (Real.hasDerivAt_exp u).const_add (1 : ℝ)
      have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (1 + Real.exp x))
          (Real.exp u / (1 + Real.exp u)) u :=
        hden.log (one_add_exp_ne_zero u)
      have hval : Real.exp u / (1 + Real.exp u) = logisticLam u := by
        simp [logisticLam_def, div_eq_mul_inv]
      rw [← hval]
      exact hlog
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont_lam.intervalIntegrable t (t + 1))]
    rw [← Real.log_div (one_add_exp_ne_zero (t + 1)) (one_add_exp_ne_zero t)]
  have hpos : 0 < Real.log ((1 + Real.exp (t + 1)) / (1 + Real.exp t)) := by
    apply Real.log_pos
    rw [one_lt_div (one_add_exp_pos t)]
    have hexp_lt : Real.exp t < Real.exp (t + 1) :=
      Real.exp_lt_exp.mpr (by linarith)
    linarith
  exact ⟨hftc_lam, hrenewal_eq.symm.trans hftc_lam, hpos⟩

end Papers.arxiv_2609_21904
