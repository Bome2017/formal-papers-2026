module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Idil Gözel, "Learning Suffers More Than the Policy Class Under Partial Observability: A
Closed-Form Analysis", arXiv:2608.07228 (v1), https://arxiv.org/abs/2608.07228. Original paper
copyright (c) 2026 Idil Gözel, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2608_07228.Model
public import Papers.arxiv_2608_07228.CoupledDynamics
public import Papers.arxiv_2608_07228.DeployedCost

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Tactic

/-!
# Formalization Notes, Concrete Counterexamples, and Repaired Statements

This module records four statement discrepancies identified during the Lean 4 formalization of
Idil Gözel, *"Learning Suffers More Than the Policy Class Under Partial Observability: A
Closed-Form Analysis"* (`arXiv:2608.07228v1`). For each item, we construct a concrete
counterexample on a model or autocovariance specification satisfying all standing hypotheses
and prove the sharp repaired statement, using only standard Lean axioms.

## Mathematical overview

1. **Finite-`h` kernel-averaging remainder in Lemma 2 (`\label{lem:unitroot}`,
   `\eqref{eq:unitroot}`, `report.tex:316–320` vs. Appendix A.1 `report.tex:1166–1170` and
   Appendix B.1 `report.tex:1352, 1369`)**:
   In Lemma 2, `\eqref{eq:unitroot}` states that the stationary observed mean reversion
   `m₂ - x = (ν h / 2) (1 - κ / 2)⁻¹` holds for the coupled 2D SDE `\eqref{eq:sde}` at every
   sampling step `h > 0`. Directly on the coupled 2D ZOH discretization `\eqref{eq:sde}` at
   feedback gain `k = 0` and deployment (`s_e = 0`, where `κ = 0`, `ν = 0`, and
   `meanReversionRHS 0 p.h 0 = 0`), the positive-semidefinite equilibrium covariance
   `S = !![p.Θ, 0; 0, p.Θ * p.c]` solves the exact discrete-time ZOH Lyapunov equation
   `zohLyapunovResidual F S G 0 Sigma_d = 0`, while the integral representation of `Sigma_d 0 0`
   together with `(d/dt)|_{t=0} exp(t A) 0 1 = A 0 1 = 1 > 0` implies `Sigma_d 0 0 > 0`, forcing
   `(F 0 0)² < 1` and `S 0 0 - (F * S) 0 0 = p.Θ * (1 - F 0 0) > 0`
   (`coupledZOH_unitroot_finite_step_counterexample_of_isPositive`,
   `coupledZOH_unitroot_finite_step_counterexample`). Independently, for the exact sampled
   recursion `v' = (1 - κ) v + h z̄ + h η`, the stationary second-moment balance
   (`stationary_recursion_mean_reversion_decomp`) yields an additional finite-step
   kernel-averaging term `(h / (2 - κ)) (h cov_zz - κ cov_vz)`. We prove that `\eqref{eq:unitroot}`
   holds if and only if `κ cov_vz = h cov_zz` (`meanReversion_eq_unitroot_iff_cov_balance`), which
   is satisfied in the continuous-time scaling limit `h → 0⁺` (`\eqref{eq:MX}`). At finite `h > 0`
   for the exogenous exponentially correlated OU disturbance `C(τ) = C₀ e^{-γ |τ|}`, we prove the
   strict inequality `expIntervalCovPos C₀ γ h 1 < expIntervalVarZero C₀ γ h` for all `C₀, γ, h > 0`
   (`expIntervalVarZero_gt_expIntervalCovPos_one`), showing that at `κ = 1 ∈ (0, 2)` on the default
   model (`defaultModel` and its deployment specialization `deployedDefaultModel` with `se = 0`),
   `m₂ - x` strictly exceeds `meanReversionRHS (explorationIntensity p.h p.se) p.h 1`
   (`unitroot_finite_step_counterexample`).

2. **Discount-rate threshold for continuous-time roots in Proposition 2 (`\label{prop:update}`,
   `report.tex:399–404, 1214–1218`)**:
   In Proposition 2, passing to `h → 0⁺` at fixed feedback gain `k` reduces the stationarity
   condition `\hat{g} = 0` to `r k = (q + r k²) m₂ / (ν + ρ m₂)` (and to `r k = (q + r k²) / ρ`
   when `ν = h s_e → 0`), which is stated to have no solution for any `k > 0` without a bound on
   the discount rate `ρ`. On `largeDiscountModel` (`defaultModel` with `ρ = 3`, satisfying
   `IsPositiveModel` and `0 < se`), we prove that `r k = (q + r k²) / ρ` has two distinct
   strictly positive roots `k₁ = (3 - √5) / 2` and `k₂ = (3 + √5) / 2` across which the drift
   difference changes sign (`prop_update_continuousTime_counterexample`), and that the positive-`ν`
   equation with `ν = explorationIntensity p.h p.se > 0` and `m₂ = 1` also admits a strictly
   positive root `k > 0` (`prop_update_continuousTime_posNu_counterexample`). We also prove the
   sharp necessary and sufficient characterization: the continuous-time stationarity equation has
   no positive root `k > 0` if and only if `ρ + ν / m₂ < 2 √(q / r)`
   (`continuousTime_stationarity_no_pos_solution_iff`).

3. **Prefactor `κ / (2 - κ)` on the `-γ h / 3` term in `\eqref{eq:Jcorrection}`
   (`report.tex:613–617` vs. `\eqref{eq:m2closed}`, `report.tex:1352–1366`)**:
   The first-order `γ h` expansion `\eqref{eq:Jcorrection}` of the closed-form exponential-kernel
   deployed cost `\eqref{eq:m2closed}` is printed with slope
   `paperPrintedCostSlope κ = -2(1 - κ) / (κ(2 - κ)) - 1 / 3`, whereas the exact first-order slope
   of `\eqref{eq:m2closed}` is `exactExpCostSlope κ = -2(1 - κ) / (κ(2 - κ)) - κ / (3(2 - κ))`.
   We prove that the two slopes coincide on `(0, 2)` if and only if `κ = 1`
   (`exactExpCostSlope_eq_paperPrintedCostSlope_iff`), and that at the paper's benchmark
   `κ = 6 / 5` (`1.2 ∈ (0, 2)`, `report.tex:1365`) on `defaultModel`,
   `exactExpCostSlope (6 / 5) = -1 / 12 < 0` while `paperPrintedCostSlope (6 / 5) = 1 / 12 > 0`,
   so the printed expression has the opposite sign to the true first-order derivative and the exact
   cost satisfies `J < r C(0)` for all sufficiently small `h > 0`
   (`jCorrection_slope_counterexample_at_benchmark`).

4. **Lipschitz regularity at `0` for the `O(h)` rate in Corollary 2 (`\label{cor:cost-at-fp}`,
   `report.tex:601–605`)**:
   Under `IsMSContinuousAutocov` alone, `J(k_eq h) → r C(0)` holds unconditionally
   (`tendsto_deployedCost_at_fixedPoint`), whereas the quantitative `O(h)` rate requires Lipschitz
   regularity of `C` at `0` (`exists_abs_deployedCost_at_fixedPoint_sub_le_mul`). For the
   mean-square-continuous stretched-exponential autocovariance `sqrtExpAutocov τ = exp(-√|τ|)`
   (`isMSContinuousAutocov_sqrtExpAutocov`) and the constant loop-gain sequence `k_eq h = 1 / h`
   (`k_eq h * h = 1 → 1 ∈ (0, 2)`), `|deployedCost C 1 1 (k_eq h * h) h - C 0|` is bounded below
   by a positive multiple of `√h` for small `h > 0`, refuting any `O(h)` bound
   (`cor_cost_at_fp_nonLipschitz_counterexample`).

## Main declarations

- `Papers.«arxiv-2608.07228».meanReversion_eq_unitroot_iff_cov_balance`: necessary and sufficient
  covariance-balance condition `κ cov_vz = h cov_zz` for `\eqref{eq:unitroot}` at finite `h ≠ 0`.
- `Papers.«arxiv-2608.07228».expIntervalVarZero_gt_expIntervalCovPos_one`: strict inequality
  `\bar{R}(1) < \bar{R}(0)` for the exponential autocovariance at every `C₀, γ, h > 0`.
- `Papers.«arxiv-2608.07228».unitroot_finite_step_counterexample_of_isPositive` and
  `Papers.«arxiv-2608.07228».unitroot_finite_step_counterexample`: finite-step counterexample to
  `\eqref{eq:unitroot}` on the exogenous-OU variant at `κ = 1` under `IsPositiveModel`.
- `Papers.«arxiv-2608.07228».coupledZOH_unitroot_finite_step_counterexample_of_isPositive` and
  `Papers.«arxiv-2608.07228».coupledZOH_unitroot_finite_step_counterexample`: direct finite-step
  counterexample to `\eqref{eq:unitroot}` on the coupled 2D ZOH SDE `\eqref{eq:sde}` at `k = 0`,
  `s_e = 0` for every `IsPositiveModel` and on `deployedDefaultModel`.
- `Papers.«arxiv-2608.07228».largeDiscountModel`,
  `Papers.«arxiv-2608.07228».prop_update_continuousTime_counterexample`,
  `Papers.«arxiv-2608.07228».prop_update_continuousTime_posNu_counterexample`, and
  `Papers.«arxiv-2608.07228».continuousTime_stationarity_no_pos_solution_iff`: positive roots of
  the continuous-time stationarity equation for `ρ = 3` (both at `ν = 0` and at `ν = h s_e > 0`)
  and the sharp threshold `ρ + ν / m₂ < 2 √(q / r)`.
- `Papers.«arxiv-2608.07228».paperPrintedCostSlope`, `Papers.«arxiv-2608.07228».exactExpCostSlope`,
  `Papers.«arxiv-2608.07228».exactExpCostSlope_eq_paperPrintedCostSlope_iff`, and
  `Papers.«arxiv-2608.07228».jCorrection_slope_counterexample_at_benchmark`: comparison of the
  printed and exact first-order `γ h` cost slopes and sign reversal at the benchmark `κ = 6 / 5`.
- `Papers.«arxiv-2608.07228».sqrtExpAutocov`,
  `Papers.«arxiv-2608.07228».isMSContinuousAutocov_sqrtExpAutocov`, and
  `Papers.«arxiv-2608.07228».cor_cost_at_fp_nonLipschitz_counterexample`: stretched-exponential
  autocovariance refuting the un-repaired `O(h)` rate in Corollary 2 without Lipschitz regularity
  at the origin.
-/

public section

namespace Papers.arxiv_2608_07228

open Filter Set
open scoped Topology

/-! ### 1. Finite-`h` Kernel-Averaging Remainder in Lemma 2 (`\eqref{eq:unitroot}`) -/

/-- **Repaired necessary and sufficient condition for `\eqref{eq:unitroot}` at finite `h`**:
Under the stationary second-moment balance of the exact sampled recursion
`v' = (1 - κ) v + h z̄ + h η` with `h ≠ 0` and `κ ≠ 2`, the observed mean-reversion formula
`m₂ - x = (ν h / 2) (1 - κ / 2)⁻¹` holds if and only if the `(v, z̄)` covariance balance
`κ * cov_vz = h * cov_zz` holds. -/
theorem meanReversion_eq_unitroot_iff_cov_balance {m₂ x cov_vz cov_zz h s_e κ : ℝ}
    (hx : x = (1 - κ) * m₂ + h * cov_vz)
    (hm₂ : m₂ = (1 - κ) ^ 2 * m₂ + 2 * (1 - κ) * h * cov_vz + h ^ 2 * cov_zz + h ^ 2 * s_e)
    (hh : h ≠ 0) (hκ : κ ≠ 2) :
    m₂ - x = meanReversionRHS (explorationIntensity h s_e) h κ ↔ κ * cov_vz = h * cov_zz := by
  rw [stationary_recursion_mean_reversion_decomp hx hm₂ hκ]
  have h2κ : 2 - κ ≠ 0 := sub_ne_zero.mpr (Ne.symm hκ)
  have hfac : h / (2 - κ) ≠ 0 := div_ne_zero hh h2κ
  constructor
  · intro h_eq
    have h_prod : h / (2 - κ) * (h * cov_zz - κ * cov_vz) = 0 := by linarith
    have h_sub : h * cov_zz - κ * cov_vz = 0 :=
      (mul_eq_zero.mp h_prod).resolve_left hfac
    linarith
  · intro h_bal
    have h_sub : h * cov_zz - κ * cov_vz = 0 := by linarith
    rw [h_sub, mul_zero, add_zero]

private lemma hasDerivAt_exp_kernel_gap (t : ℝ) :
    HasDerivAt
      (fun u : ℝ ↦ 2 * (u - 1 + Real.exp (-u)) - (1 - Real.exp (-u)) ^ 2)
      (2 * (1 - Real.exp (-t)) ^ 2) t := by
  have h_neg : HasDerivAt (fun u : ℝ ↦ -u) (-1) t := hasDerivAt_neg t
  have h_exp : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (Real.exp (-t) * (-1)) t := h_neg.exp
  have h_term1 :
      HasDerivAt (fun u : ℝ ↦ 2 * (u - 1 + Real.exp (-u)))
        (2 * (1 - 0 + Real.exp (-t) * (-1))) t :=
    (((hasDerivAt_id t).sub (hasDerivAt_const t (1 : ℝ))).add h_exp).const_mul 2
  have h_one_sub :
      HasDerivAt (fun u : ℝ ↦ 1 - Real.exp (-u)) (0 - Real.exp (-t) * (-1)) t :=
    (hasDerivAt_const t (1 : ℝ)).sub h_exp
  have h_term2 :
      HasDerivAt (fun u : ℝ ↦ (1 - Real.exp (-u)) ^ 2)
        ((0 - Real.exp (-t) * (-1)) * (1 - Real.exp (-t)) +
          (1 - Real.exp (-t)) * (0 - Real.exp (-t) * (-1))) t := by
    have h_sq_eq :
        (fun u : ℝ ↦ (1 - Real.exp (-u)) ^ 2) =
          (fun u : ℝ ↦ (1 - Real.exp (-u)) * (1 - Real.exp (-u))) := by
      ext u
      ring
    rw [h_sq_eq]
    exact h_one_sub.mul h_one_sub
  convert h_term1.sub h_term2 using 1
  ring

private lemma sq_one_sub_exp_neg_lt_two_mul_sub_one_add_exp_neg {u : ℝ} (hu : 0 < u) :
    (1 - Real.exp (-u)) ^ 2 < 2 * (u - 1 + Real.exp (-u)) := by
  let g : ℝ → ℝ := fun t ↦ 2 * (t - 1 + Real.exp (-t)) - (1 - Real.exp (-t)) ^ 2
  let g' : ℝ → ℝ := fun t ↦ 2 * (1 - Real.exp (-t)) ^ 2
  have hg_cont : Continuous g :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_exp_kernel_gap t).continuousAt
  obtain ⟨c, hc_mem, hc_eq⟩ :=
    exists_hasDerivAt_eq_slope g g' hu hg_cont.continuousOn
      (fun t _ ↦ hasDerivAt_exp_kernel_gap t)
  have hc_pos : 0 < c := hc_mem.1
  have hexp_lt : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1_pos : 0 < 1 - Real.exp (-c) := by linarith
  have hg'_pos : 0 < g' c := by
    dsimp [g']
    positivity
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0, sub_zero, sub_zero, eq_div_iff hu.ne'] at hc_eq
  have hgu_pos : 0 < g u := by
    rw [← hc_eq]
    exact mul_pos hg'_pos hu
  dsimp [g] at hgu_pos
  linarith

private lemma two_mul_cosh_sub_two_mul_exp_neg (u : ℝ) :
    (2 * Real.cosh u - 2) * Real.exp (-u) = (1 - Real.exp (-u)) ^ 2 := by
  rw [Real.cosh_eq]
  have h_prod : Real.exp u * Real.exp (-u) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc
    (2 * ((Real.exp u + Real.exp (-u)) / 2) - 2) * Real.exp (-u)
      = Real.exp u * Real.exp (-u) - 2 * Real.exp (-u) + (Real.exp (-u)) ^ 2 := by ring
    _ = 1 - 2 * Real.exp (-u) + (Real.exp (-u)) ^ 2 := by rw [h_prod]
    _ = (1 - Real.exp (-u)) ^ 2 := by ring

/-- For any zero-lag variance `C₀ > 0`, decay rate `γ > 0`, and sampling step `h > 0`, the lag-`1`
interval-average autocovariance `\bar{R}_h(1)` of the exponentially correlated disturbance
`C(τ) = C₀ e^{-γ |τ|}` is strictly smaller than the zero-lag interval-average variance
`\bar{R}_h(0)`. -/
theorem expIntervalVarZero_gt_expIntervalCovPos_one {C₀ γ h : ℝ}
    (hC₀ : 0 < C₀) (hγ : 0 < γ) (hh : 0 < h) :
    expIntervalCovPos C₀ γ h 1 < expIntervalVarZero C₀ γ h := by
  rw [expIntervalCovPos_def, expPhiFactor_def, expIntervalVarZero_def, pow_one]
  set u : ℝ := γ * h
  have hu : 0 < u := mul_pos hγ hh
  have h_neg_u : -γ * h = -u := by ring
  rw [h_neg_u]
  have h_num : (2 * Real.cosh u - 2) * Real.exp (-u) < 2 * (u - 1 + Real.exp (-u)) := by
    rw [two_mul_cosh_sub_two_mul_exp_neg]
    exact sq_one_sub_exp_neg_lt_two_mul_sub_one_add_exp_neg hu
  have h_lhs :
      C₀ * ((2 * Real.cosh u - 2) / u ^ 2) * Real.exp (-u) =
        C₀ * ((2 * Real.cosh u - 2) * Real.exp (-u)) / u ^ 2 := by
    ring
  rw [h_lhs]
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left h_num hC₀) (pow_pos hu 2)

/-- At loop gain `κ = 1`, the autoregressive coefficient `1 - κ` vanishes, so the closed-form
stationary second moment `expClosedSecondMoment C₀ γ 1 h` reduces to
`h² * expIntervalVarZero C₀ γ h`. -/
theorem expClosedSecondMoment_loopGain_one (C₀ γ h : ℝ) :
    expClosedSecondMoment C₀ γ 1 h = h ^ 2 * expIntervalVarZero C₀ γ h := by
  rw [expClosedSecondMoment_def]
  ring

/-- **Concrete finite-step counterexample to `\eqref{eq:unitroot}` on the exogenous-OU disturbance
variant under `IsPositiveModel`**:
For any model `p : LinearQuadraticModel` satisfying `IsPositiveModel p` (including both
`defaultModel` with `se = 9 / 100 > 0` and `deployedDefaultModel` with `se = 0`) and loop
gain `κ = 1 ∈ (0, 2)` (where `v_{n+1} = h z̄_n + h η_n`), the exact stationary moments of the
exogenous exponentially correlated OU disturbance (matching the double-integral interval averages
`intervalAvgAutocov_expAutocov_eq`) satisfy the second-moment recursion hypotheses of
`stationary_recursion_mean_reversion_decomp`, yet
`meanReversionRHS (explorationIntensity p.h p.se) p.h 1 < m₂ - x`, so `\eqref{eq:unitroot}` does
not hold at finite sampling step `p.h > 0`. For a direct finite-step counterexample on the coupled
2D ZOH SDE `\eqref{eq:sde}` itself, see
`coupledZOH_unitroot_finite_step_counterexample_of_isPositive`. -/
theorem unitroot_finite_step_counterexample_of_isPositive {p : LinearQuadraticModel}
    (hp : IsPositiveModel p) :
    let C₀ := singleModeStationaryVar p.Θ p.c
    let cov_zz := expIntervalVarZero C₀ p.γ p.h
    let cov_vz := p.h * expIntervalCovPos C₀ p.γ p.h 1
    let m₂ := expClosedSecondMoment C₀ p.γ 1 p.h + p.h ^ 2 * p.se
    let x := p.h * cov_vz
    (1 : ℝ) ∈ Set.Ioo 0 2 ∧
    x = (1 - 1) * m₂ + p.h * cov_vz ∧
    m₂ = (1 - 1) ^ 2 * m₂ + 2 * (1 - 1) * p.h * cov_vz + p.h ^ 2 * cov_zz + p.h ^ 2 * p.se ∧
    meanReversionRHS (explorationIntensity p.h p.se) p.h 1 < m₂ - x ∧
    m₂ - x ≠ meanReversionRHS (explorationIntensity p.h p.se) p.h 1 := by
  intro C₀ cov_zz cov_vz m₂ x
  have hC₀ : 0 < C₀ := singleModeStationaryVar_pos hp.Θ_pos hp.c_pos
  have h_cov_lt : expIntervalCovPos C₀ p.γ p.h 1 < cov_zz :=
    expIntervalVarZero_gt_expIntervalCovPos_one hC₀ hp.γ_pos hp.h_pos
  have hm₂_eq : m₂ = p.h ^ 2 * cov_zz + p.h ^ 2 * p.se := by
    dsimp [m₂, cov_zz]
    rw [expClosedSecondMoment_loopGain_one]
  have hx_rec : x = (1 - 1) * m₂ + p.h * cov_vz := by
    dsimp [x]
    ring
  have hm₂_rec :
      m₂ = (1 - 1) ^ 2 * m₂ + 2 * (1 - 1) * p.h * cov_vz + p.h ^ 2 * cov_zz + p.h ^ 2 * p.se := by
    rw [hm₂_eq]
    ring
  have h_rhs : meanReversionRHS (explorationIntensity p.h p.se) p.h 1 = p.h ^ 2 * p.se := by
    rw [meanReversionRHS_explorationIntensity]
    ring
  have h_diff :
      m₂ - x - meanReversionRHS (explorationIntensity p.h p.se) p.h 1 =
        p.h ^ 2 * (cov_zz - expIntervalCovPos C₀ p.γ p.h 1) := by
    rw [hm₂_eq, h_rhs]
    dsimp [x, cov_vz]
    ring
  have h_diff_pos : 0 < m₂ - x - meanReversionRHS (explorationIntensity p.h p.se) p.h 1 := by
    rw [h_diff]
    exact mul_pos (pow_pos hp.h_pos 2) (sub_pos.mpr h_cov_lt)
  have h_lt : meanReversionRHS (explorationIntensity p.h p.se) p.h 1 < m₂ - x :=
    sub_pos.mp h_diff_pos
  refine ⟨by norm_num, hx_rec, hm₂_rec, h_lt, ne_of_gt h_lt⟩

/-- Concrete instantiation of the exogenous-OU finite-step Lemma 2 counterexample at `κ = 1` on the
deployment benchmark model `{ defaultModel with se := 0 }` (`se = 0`, where `\eqref{eq:unitroot}`
predicts `m₂ - x = 0` while `m₂ - x > 0`). For the direct coupled 2D ZOH SDE `\eqref{eq:sde}`
counterexample on `deployedDefaultModel`, see `coupledZOH_unitroot_finite_step_counterexample`. -/
theorem unitroot_finite_step_counterexample :
    ∃ p : LinearQuadraticModel, IsPositiveModel p ∧ p.se = 0 ∧
      let C₀ := singleModeStationaryVar p.Θ p.c
      let cov_zz := expIntervalVarZero C₀ p.γ p.h
      let cov_vz := p.h * expIntervalCovPos C₀ p.γ p.h 1
      let m₂ := expClosedSecondMoment C₀ p.γ 1 p.h + p.h ^ 2 * p.se
      let x := p.h * cov_vz
      (1 : ℝ) ∈ Set.Ioo 0 2 ∧
      x = (1 - 1) * m₂ + p.h * cov_vz ∧
      m₂ = (1 - 1) ^ 2 * m₂ + 2 * (1 - 1) * p.h * cov_vz + p.h ^ 2 * cov_zz + p.h ^ 2 * p.se ∧
      meanReversionRHS (explorationIntensity p.h p.se) p.h 1 = 0 ∧
      0 < m₂ - x ∧
      m₂ - x ≠ meanReversionRHS (explorationIntensity p.h p.se) p.h 1 := by
  let p : LinearQuadraticModel := { defaultModel with se := 0 }
  have hp : IsPositiveModel p :=
    ⟨isPositiveModel_defaultModel.c_pos, isPositiveModel_defaultModel.γ_pos,
      isPositiveModel_defaultModel.Θ_pos, isPositiveModel_defaultModel.q_pos,
      isPositiveModel_defaultModel.r_pos, isPositiveModel_defaultModel.h_pos,
      isPositiveModel_defaultModel.ρ_pos, le_rfl⟩
  refine ⟨p, hp, rfl, ?_⟩
  have hmain := unitroot_finite_step_counterexample_of_isPositive hp
  dsimp at hmain ⊢
  rcases hmain with ⟨hκ, hx, hm₂, hlt, hne⟩
  have hrhs0 :
      meanReversionRHS (explorationIntensity p.h p.se) p.h 1 = 0 := by
    rw [meanReversionRHS_explorationIntensity, show p.se = 0 from rfl]
    ring
  refine ⟨hκ, hx, hm₂, hrhs0, ?_, hne⟩
  linarith

private lemma posSemidef_diag_fin_two {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (!![a, 0; 0, b] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> rfl, fun v ↦ ?_⟩
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial, zero_mul, add_zero, zero_add]
  nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]

private lemma zohNoiseCov_zero_zero_pos {Θ γ c h : ℝ}
    (hΘ : 0 < Θ) (hγ : 0 < γ) (hc : 0 < c) (hh : 0 < h) :
    0 < zohNoiseCov Θ γ c h 0 0 := by
  open scoped Matrix Matrix.Norms.L2Operator in
  let A := openLoopMatrix c γ
  let B := processNoiseCol Θ γ c
  let : NormedAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℝ) := .restrictScalars ℚ ℝ _
  let ev01 : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ :=
    (Matrix.entryLinearMap ℝ ℝ (0 : Fin 2) (1 : Fin 2)).toContinuousLinearMap
  let g : ℝ → ℝ := fun s ↦ NormedSpace.exp (s • A) 0 1
  have hnoise_pos : 0 < matchedNoiseVar Θ γ c := matchedNoiseVar_pos hΘ hγ hc
  have hg_cont : Continuous g :=
    ev01.continuous.comp (NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const))
  have hg_deriv : HasDerivAt g 1 0 := by
    have hd := ev01.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_exp_smul_const' A 0)
    refine hd.congr_deriv ?_
    simp [ev01, A, zero_smul, NormedSpace.exp_zero]
  have hg0 : g 0 = 0 := by
    simp [g, zero_smul, NormedSpace.exp_zero]
  have hex : ∃ s ∈ Set.Icc (0 : ℝ) h, g s ≠ 0 := by
    by_contra h_all
    push Not at h_all
    have hev : g =ᶠ[𝓝[>] (0 : ℝ)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ioo_mem_nhdsGT hh] with s hs
      exact h_all s ⟨hs.1.le, hs.2.le⟩
    have hd0 : HasDerivWithinAt g 0 (Set.Ioi (0 : ℝ)) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Set.Ioi (0 : ℝ)) (0 : ℝ)).congr_of_eventuallyEq hev hg0
    have h10 : (1 : ℝ) = 0 := by
      rw [← (hg_deriv.hasDerivWithinAt (s := Set.Ioi (0 : ℝ))).derivWithin
        (uniqueDiffWithinAt_Ioi (0 : ℝ)), hd0.derivWithin (uniqueDiffWithinAt_Ioi (0 : ℝ))]
    norm_num at h10
  obtain ⟨s₀, hs₀_mem, hs₀_ne⟩ := hex
  have hintegrand : ∀ s : ℝ,
      (NormedSpace.exp (s • A) * (B * Bᵀ) * NormedSpace.exp (s • Aᵀ)) 0 0 =
        matchedNoiseVar Θ γ c * g s ^ 2 := fun s ↦ by
    have hexpT : NormedSpace.exp (s • Aᵀ) = (NormedSpace.exp (s • A))ᵀ := by
      rw [← Matrix.transpose_smul, Matrix.exp_transpose]
    rw [processNoiseCol_mul_transpose hnoise_pos.le, hexpT]
    simp only [g, processNoiseMatrix_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [zohNoiseCov_apply]
  rw [intervalIntegral.integral_congr fun s _ ↦ hintegrand s]
  have hcont_f : Continuous fun s : ℝ ↦ matchedNoiseVar Θ γ c * g s ^ 2 :=
    continuous_const.mul (hg_cont.pow 2)
  have hlt :
      (∫ _ in (0 : ℝ)..h, (0 : ℝ)) < ∫ s in (0 : ℝ)..h, matchedNoiseVar Θ γ c * g s ^ 2 :=
    intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hh
      continuousOn_const hcont_f.continuousOn (fun s _ ↦ mul_nonneg hnoise_pos.le (sq_nonneg _))
      ⟨s₀, hs₀_mem, mul_pos hnoise_pos (sq_pos_of_ne_zero hs₀_ne)⟩
  simpa using hlt

private lemma zohLyapunovResidual_openLoop_stationary {Θ γ c h : ℝ}
    (hΘ : 0 < Θ) (hγ : 0 < γ) (hc : 0 < c) :
    zohLyapunovResidual (zohTransitionMatrix c γ 0 h) !![Θ, 0; 0, Θ * c]
      (zohControlVector c γ h) 0 (zohNoiseCov Θ γ c h) = 0 := by
  open scoped Matrix Matrix.Norms.L2Operator in
  let A := openLoopMatrix c γ
  let B := processNoiseCol Θ γ c
  let S : Matrix (Fin 2) (Fin 2) ℝ := !![Θ, 0; 0, Θ * c]
  have hnoise : 0 ≤ matchedNoiseVar Θ γ c := le_of_lt (matchedNoiseVar_pos hΘ hγ hc)
  have hlyap : A * S + S * Aᵀ = -(B * Bᵀ) := by
    rw [processNoiseCol_mul_transpose hnoise, ← Matrix.ext_iff]
    refine Fin.forall_fin_two.mpr
      ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩ <;>
      (simp only [A, S, openLoopMatrix_apply, processNoiseMatrix_apply, matchedNoiseVar_def,
        Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.neg_apply,
        Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]; ring)
  let : NormedAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℝ) := .restrictScalars ℚ ℝ _
  have hcontA : Continuous fun s : ℝ ↦ NormedSpace.exp (s • A) :=
    NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
  have hcontAT : Continuous fun s : ℝ ↦ NormedSpace.exp (s • Aᵀ) :=
    NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
  have hcont :
      Continuous fun s : ℝ ↦ -(NormedSpace.exp (s • A) * (B * Bᵀ) * NormedSpace.exp (s • Aᵀ)) :=
    ((hcontA.mul continuous_const).mul hcontAT).neg
  have hderiv : ∀ t ∈ Set.uIcc 0 h,
      HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A) * S * NormedSpace.exp (s • Aᵀ))
        (-(NormedSpace.exp (t • A) * (B * Bᵀ) * NormedSpace.exp (t • Aᵀ))) t := fun t _ ↦ by
    refine (hasDerivAt_exp_smul_mul_exp_smul_transpose A S t).congr_deriv ?_
    rw [hlyap, Matrix.mul_neg, Matrix.neg_mul]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 h)
  rw [intervalIntegral.integral_neg, zero_smul, zero_smul, NormedSpace.exp_zero, Matrix.one_mul,
    Matrix.mul_one] at hftc
  have hexpT : NormedSpace.exp (h • Aᵀ) = (NormedSpace.exp (h • A))ᵀ := by
    rw [← Matrix.transpose_smul, Matrix.exp_transpose]
  have hF : zohTransitionMatrix c γ 0 h = NormedSpace.exp (h • A) := by
    simp [zohTransitionMatrix_def, zohOpenLoopTransition_def, A]
  have hSigma : zohNoiseCov Θ γ c h =
      ∫ s in (0 : ℝ)..h, NormedSpace.exp (s • A) * (B * Bᵀ) * NormedSpace.exp (s • Aᵀ) := rfl
  rw [zohLyapunovResidual_def, zero_smul, sub_zero, hF, hSigma, ← hexpT]
  have hSigma_eq :
      (∫ s in (0 : ℝ)..h, NormedSpace.exp (s • A) * (B * Bᵀ) * NormedSpace.exp (s • Aᵀ)) =
        S - NormedSpace.exp (h • A) * S * NormedSpace.exp (h • Aᵀ) := by
    calc
      (∫ s in (0 : ℝ)..h, NormedSpace.exp (s • A) * (B * Bᵀ) * NormedSpace.exp (s • Aᵀ))
        = -(-(∫ s in (0 : ℝ)..h,
            NormedSpace.exp (s • A) * (B * Bᵀ) * NormedSpace.exp (s • Aᵀ))) := (neg_neg _).symm
      _ = -(NormedSpace.exp (h • A) * S * NormedSpace.exp (h • Aᵀ) - S) := by rw [hftc]
      _ = S - NormedSpace.exp (h • A) * S * NormedSpace.exp (h • Aᵀ) := neg_sub _ _
  rw [hSigma_eq, sub_self]

/-- **Direct finite-step counterexample to `\eqref{eq:unitroot}` on the coupled 2D ZOH SDE
`\eqref{eq:sde}` under `IsPositiveModel`**:
For any model `p : LinearQuadraticModel` satisfying `IsPositiveModel p`, evaluated directly on the
coupled 2D ZOH discretization `\eqref{eq:sde}` at feedback gain `k = 0` and deployment (`s_e = 0`,
so `κ = loopGain 0 p.h = 0`, `ν = explorationIntensity p.h 0 = 0`, and
`meanReversionRHS ν p.h κ = 0`), the equilibrium covariance `S = !![p.Θ, 0; 0, p.Θ * p.c]` is
positive semidefinite and solves the exact discrete-time coupled ZOH Lyapunov equation
`zohLyapunovResidual F S G 0 Sigma_d = 0` with `F = zohTransitionMatrix p.c p.γ 0 p.h`,
`G = zohControlVector p.c p.γ p.h`, and `Sigma_d = zohNoiseCov p.Θ p.γ p.c p.h`. Because
`0 < Sigma_d 0 0`, the `(0, 0)` Lyapunov balance forces `(F 0 0)² < 1` and hence `F 0 0 < 1`, so the
stationary observed mean reversion `S 0 0 - (F * S) 0 0 = p.Θ * (1 - F 0 0)` is strictly positive
and disagrees with `meanReversionRHS (explorationIntensity p.h 0) p.h (loopGain 0 p.h) = 0` at
every finite sampling step `p.h > 0`. -/
theorem coupledZOH_unitroot_finite_step_counterexample_of_isPositive
    {p : LinearQuadraticModel} (hp : IsPositiveModel p) :
    let S : Matrix (Fin 2) (Fin 2) ℝ := !![p.Θ, 0; 0, p.Θ * p.c]
    let F : Matrix (Fin 2) (Fin 2) ℝ := zohTransitionMatrix p.c p.γ 0 p.h
    let G : Fin 2 → ℝ := zohControlVector p.c p.γ p.h
    let Sigma_d : Matrix (Fin 2) (Fin 2) ℝ := zohNoiseCov p.Θ p.γ p.c p.h
    S.PosSemidef ∧
    zohLyapunovResidual F S G 0 Sigma_d = 0 ∧
    0 < Sigma_d 0 0 ∧
    meanReversionRHS (explorationIntensity p.h 0) p.h (loopGain 0 p.h) = 0 ∧
    0 < S 0 0 - (F * S) 0 0 ∧
    S 0 0 - (F * S) 0 0 ≠
      meanReversionRHS (explorationIntensity p.h 0) p.h (loopGain 0 p.h) := by
  open scoped Matrix in
  intro S F G Sigma_d
  have hS_psd : S.PosSemidef :=
    posSemidef_diag_fin_two hp.Θ_pos.le (mul_nonneg hp.Θ_pos.le hp.c_pos.le)
  have hlyap : zohLyapunovResidual F S G 0 Sigma_d = 0 :=
    zohLyapunovResidual_openLoop_stationary hp.Θ_pos hp.γ_pos hp.c_pos
  have hSigma00 : 0 < Sigma_d 0 0 :=
    zohNoiseCov_zero_zero_pos hp.Θ_pos hp.γ_pos hp.c_pos hp.h_pos
  have hrhs0 : meanReversionRHS (explorationIntensity p.h 0) p.h (loopGain 0 p.h) = 0 := by
    rw [meanReversionRHS_explorationIntensity, loopGain_def]
    ring
  have h00_eq : S 0 0 = (F * S * Fᵀ) 0 0 + Sigma_d 0 0 := by
    have hres00 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hlyap
    simp only [zohLyapunovResidual_def, zero_smul, sub_zero, Matrix.sub_apply,
      Matrix.zero_apply] at hres00
    linarith
  have hFSFT : (F * S * Fᵀ) 0 0 = F 0 0 ^ 2 * p.Θ + F 0 1 ^ 2 * (p.Θ * p.c) := by
    simp only [S, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hS00 : S 0 0 = p.Θ := rfl
  have hFS00 : (F * S) 0 0 = F 0 0 * p.Θ := by
    simp only [S, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hF00_sq_lt : F 0 0 ^ 2 < 1 := by
    have hnonneg : 0 ≤ F 0 1 ^ 2 * (p.Θ * p.c) :=
      mul_nonneg (sq_nonneg _) (mul_nonneg hp.Θ_pos.le hp.c_pos.le)
    have hmul : F 0 0 ^ 2 * p.Θ < 1 * p.Θ := by linarith
    exact lt_of_mul_lt_mul_right hmul hp.Θ_pos.le
  have hF00_lt : F 0 0 < 1 := by
    nlinarith [sq_nonneg (F 0 0 - 1)]
  have hgap_pos : 0 < S 0 0 - (F * S) 0 0 := by
    rw [hS00, hFS00]
    nlinarith [hp.Θ_pos]
  exact ⟨hS_psd, hlyap, hSigma00, hrhs0, hgap_pos, by linarith⟩

/-- Concrete instantiation of the direct coupled 2D ZOH SDE `\eqref{eq:sde}` finite-step Lemma 2
counterexample at `k = 0`, `s_e = 0` on `deployedDefaultModel` (where `\eqref{eq:unitroot}`
predicts `m₂ - x = 0` while `S 0 0 - (F * S) 0 0 > 0`). -/
theorem coupledZOH_unitroot_finite_step_counterexample :
    let p : LinearQuadraticModel := deployedDefaultModel
    let S : Matrix (Fin 2) (Fin 2) ℝ := !![p.Θ, 0; 0, p.Θ * p.c]
    let F : Matrix (Fin 2) (Fin 2) ℝ := zohTransitionMatrix p.c p.γ 0 p.h
    let G : Fin 2 → ℝ := zohControlVector p.c p.γ p.h
    let Sigma_d : Matrix (Fin 2) (Fin 2) ℝ := zohNoiseCov p.Θ p.γ p.c p.h
    IsPositiveModel p ∧
    S.PosSemidef ∧
    zohLyapunovResidual F S G 0 Sigma_d = 0 ∧
    0 < Sigma_d 0 0 ∧
    meanReversionRHS (explorationIntensity p.h 0) p.h (loopGain 0 p.h) = 0 ∧
    0 < S 0 0 - (F * S) 0 0 ∧
    S 0 0 - (F * S) 0 0 ≠
      meanReversionRHS (explorationIntensity p.h 0) p.h (loopGain 0 p.h) :=
  ⟨isPositiveModel_deployedDefaultModel,
    coupledZOH_unitroot_finite_step_counterexample_of_isPositive
      isPositiveModel_deployedDefaultModel⟩

/-! ### 2. Discount-Rate Condition for Continuous-Time Roots in Proposition 2 -/

/-- Model obtained from `defaultModel` by setting the continuous-time discount rate to `ρ = 3`
(so that `ρ > 2 √(q / r) = 2`). -/
noncomputable def largeDiscountModel : LinearQuadraticModel :=
  { defaultModel with ρ := 3 }

@[simp]
theorem largeDiscountModel_q : largeDiscountModel.q = 1 := by
  simp [largeDiscountModel]

@[simp]
theorem largeDiscountModel_r : largeDiscountModel.r = 1 := by
  simp [largeDiscountModel]

@[simp]
theorem largeDiscountModel_ρ : largeDiscountModel.ρ = 3 := by rfl

@[simp]
theorem largeDiscountModel_se : largeDiscountModel.se = 9 / 100 := by
  simp [largeDiscountModel]

/-- The model `largeDiscountModel` satisfies all positivity hypotheses of `IsPositiveModel`. -/
theorem isPositiveModel_largeDiscountModel :
    IsPositiveModel largeDiscountModel := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [largeDiscountModel]
  · simp [largeDiscountModel]
  · simp [largeDiscountModel]
  · simp [largeDiscountModel]
  · simp [largeDiscountModel]
  · simp [largeDiscountModel]
  · simp [largeDiscountModel]
  · rw [largeDiscountModel_se]
    norm_num

/-- In `largeDiscountModel`, the exploration variance `se = 9 / 100` is strictly positive. -/
theorem largeDiscountModel_se_pos : 0 < largeDiscountModel.se := by
  rw [largeDiscountModel_se]
  norm_num

/-- **Concrete counterexample to unconditional non-existence of positive continuous-time roots in
Proposition 2 (`\label{prop:update}`, `report.tex:399–404`)**:
On `p = largeDiscountModel` (satisfying `IsPositiveModel p` and `0 < p.se`), the continuous-time
stationarity equation `p.r * k = effectiveCostWeight p.q p.r k / p.ρ` has two distinct strictly
positive roots `k₁ = (3 - √5) / 2` and `k₂ = (3 + √5) / 2`, and the continuous-time drift residual
`p.r * k - effectiveCostWeight p.q p.r k / p.ρ` changes sign across them on `(0, ∞)` (negative at
`k = 1 / 4`, strictly positive at `k = 1`, negative at `k = 3`). -/
theorem prop_update_continuousTime_counterexample :
    let p := largeDiscountModel
    let k₁ := (3 - Real.sqrt 5) / 2
    let k₂ := (3 + Real.sqrt 5) / 2
    IsPositiveModel p ∧
    0 < p.se ∧
    0 < k₁ ∧
    0 < k₂ ∧
    k₁ < k₂ ∧
    p.r * k₁ = effectiveCostWeight p.q p.r k₁ / p.ρ ∧
    p.r * k₂ = effectiveCostWeight p.q p.r k₂ / p.ρ ∧
    p.r * (1 / 4 : ℝ) - effectiveCostWeight p.q p.r (1 / 4 : ℝ) / p.ρ < 0 ∧
    0 < p.r * (1 : ℝ) - effectiveCostWeight p.q p.r (1 : ℝ) / p.ρ ∧
    p.r * (3 : ℝ) - effectiveCostWeight p.q p.r (3 : ℝ) / p.ρ < 0 := by
  intro p k₁ k₂
  have hsqrt5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt5_lt_three : Real.sqrt 5 < 3 := by
    have hlt : Real.sqrt 5 < Real.sqrt 9 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h9 : Real.sqrt 9 = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hk₁_pos : 0 < k₁ := by
    dsimp [k₁]
    linarith
  have hk₂_pos : 0 < k₂ := by
    dsimp [k₂]
    linarith
  have hk₁_lt_k₂ : k₁ < k₂ := by
    dsimp [k₁, k₂]
    linarith
  have hk₁_root : p.r * k₁ = effectiveCostWeight p.q p.r k₁ / p.ρ := by
    simp only [p, largeDiscountModel_q, largeDiscountModel_r, largeDiscountModel_ρ,
      effectiveCostWeight_def]
    dsimp [k₁]
    linear_combination -hsq5 / 12
  have hk₂_root : p.r * k₂ = effectiveCostWeight p.q p.r k₂ / p.ρ := by
    simp only [p, largeDiscountModel_q, largeDiscountModel_r, largeDiscountModel_ρ,
      effectiveCostWeight_def]
    dsimp [k₂]
    linear_combination -hsq5 / 12
  refine ⟨isPositiveModel_largeDiscountModel, largeDiscountModel_se_pos,
    hk₁_pos, hk₂_pos, hk₁_lt_k₂, hk₁_root, hk₂_root, ?_, ?_, ?_⟩ <;>
    norm_num [p, effectiveCostWeight_def]

/-- **Repaired necessary and sufficient condition for Proposition 2 (`\label{prop:update}`)**:
For `0 < q`, `0 < r`, `0 < m₂`, `0 ≤ ν`, and `0 < ρ`, the continuous-time stationarity equation
`r * k = (q + r * k²) * m₂ / (ν + ρ * m₂)` has no positive solution `k > 0` if and only if the
effective discount rate satisfies `ρ + ν / m₂ < 2 * √(q / r)`. -/
theorem continuousTime_stationarity_no_pos_solution_iff {q r m₂ ν ρ : ℝ}
    (hq : 0 < q) (hr : 0 < r) (hm₂ : 0 < m₂) (hν : 0 ≤ ν) (hρ : 0 < ρ) :
    (∀ k > 0, r * k ≠ effectiveCostWeight q r k * m₂ / (ν + ρ * m₂)) ↔
      ρ + ν / m₂ < 2 * Real.sqrt (q / r) := by
  set ρ_eff : ℝ := ρ + ν / m₂
  set k₀ : ℝ := Real.sqrt (q / r)
  have hden_pos : 0 < ν + ρ * m₂ := by positivity
  have hden_ne : ν + ρ * m₂ ≠ 0 := hden_pos.ne'
  have hm₂_ne : m₂ ≠ 0 := hm₂.ne'
  have hr_ne : r ≠ 0 := hr.ne'
  have hqr_pos : 0 < q / r := div_pos hq hr
  have hk₀_pos : 0 < k₀ := Real.sqrt_pos.mpr hqr_pos
  have hk₀_sq : r * k₀ ^ 2 = q := by
    dsimp [k₀]
    rw [Real.sq_sqrt (le_of_lt hqr_pos), mul_div_cancel₀ q hr_ne]
  have hρ_eff_eq : (ν + ρ * m₂) / m₂ = ρ_eff := by
    dsimp [ρ_eff]
    field_simp [hm₂_ne]
    ring
  have h_quad_id : ∀ k : ℝ,
      q + r * k ^ 2 - r * k * ρ_eff = r * ((k - k₀) ^ 2 + k * (2 * k₀ - ρ_eff)) := by
    intro k
    calc
      q + r * k ^ 2 - r * k * ρ_eff
        = r * k₀ ^ 2 + r * k ^ 2 - r * k * ρ_eff := by rw [hk₀_sq]
      _ = r * ((k - k₀) ^ 2 + k * (2 * k₀ - ρ_eff)) := by ring
  have h_eq_iff : ∀ k : ℝ,
      r * k = effectiveCostWeight q r k * m₂ / (ν + ρ * m₂) ↔
        q + r * k ^ 2 - r * k * ρ_eff = 0 := by
    intro k
    rw [effectiveCostWeight_def, eq_div_iff hden_ne]
    constructor
    · intro h
      have h1 : (q + r * k ^ 2) - r * k * ((ν + ρ * m₂) / m₂) = 0 := by
        apply mul_right_cancel₀ hm₂_ne
        calc
          ((q + r * k ^ 2) - r * k * ((ν + ρ * m₂) / m₂)) * m₂
            = (q + r * k ^ 2) * m₂ - r * k * (ν + ρ * m₂) := by
                field_simp [hm₂_ne]
          _ = 0 * m₂ := by
                rw [zero_mul]
                linarith
      rwa [hρ_eff_eq] at h1
    · intro h
      rw [← hρ_eff_eq] at h
      have h1 : ((q + r * k ^ 2) - r * k * ((ν + ρ * m₂) / m₂)) * m₂ = 0 := by
        rw [h, zero_mul]
      have h2 : (q + r * k ^ 2) * m₂ - r * k * (ν + ρ * m₂) = 0 := by
        calc
          (q + r * k ^ 2) * m₂ - r * k * (ν + ρ * m₂)
            = ((q + r * k ^ 2) - r * k * ((ν + ρ * m₂) / m₂)) * m₂ := by
                field_simp [hm₂_ne]
          _ = 0 := h1
      linarith
  constructor
  · intro h_no_sol
    by_contra h_not_lt
    have h_le : 2 * k₀ ≤ ρ_eff := not_lt.mp h_not_lt
    have h_disc_nonneg : 0 ≤ ρ_eff ^ 2 - 4 * k₀ ^ 2 := by
      nlinarith [hk₀_pos, h_le]
    let s : ℝ := Real.sqrt (ρ_eff ^ 2 - 4 * k₀ ^ 2)
    let k_root : ℝ := (ρ_eff + s) / 2
    have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
    have hs_sq : s ^ 2 = ρ_eff ^ 2 - 4 * k₀ ^ 2 := Real.sq_sqrt h_disc_nonneg
    have hρ_eff_pos : 0 < ρ_eff := by linarith [hk₀_pos, h_le]
    have hk_root_pos : 0 < k_root := by
      dsimp [k_root]
      linarith
    have hk_root_sol : q + r * k_root ^ 2 - r * k_root * ρ_eff = 0 := by
      rw [h_quad_id k_root]
      have h_inner : (k_root - k₀) ^ 2 + k_root * (2 * k₀ - ρ_eff) = 0 := by
        dsimp [k_root]
        linear_combination hs_sq / 4
      rw [h_inner, mul_zero]
    exact h_no_sol k_root hk_root_pos ((h_eq_iff k_root).mpr hk_root_sol)
  · intro h_lt k hk_pos h_sol
    have h_zero := (h_eq_iff k).mp h_sol
    rw [h_quad_id k] at h_zero
    have h_pos_inner : 0 < (k - k₀) ^ 2 + k * (2 * k₀ - ρ_eff) :=
      add_pos_of_nonneg_of_pos (sq_nonneg (k - k₀)) (mul_pos hk_pos (sub_pos.mpr h_lt))
    have h_pos : 0 < r * ((k - k₀) ^ 2 + k * (2 * k₀ - ρ_eff)) :=
      mul_pos hr h_pos_inner
    linarith

/-- **Positive-exploration companion counterexample to unconditional non-existence of positive
continuous-time roots**:
On `p = largeDiscountModel` (satisfying `IsPositiveModel p` and `0 < p.se`) with strictly positive
exploration intensity `ν = explorationIntensity p.h p.se = 9 / 2000 > 0` and `m₂ = 1 > 0`, the
effective discount rate satisfies `p.ρ + ν / m₂ = 3 + 9 / 2000 > 2 = 2 * √(p.q / p.r)`, so the
positive-`ν` continuous-time stationarity equation
`p.r * k = (p.q + p.r * k ^ 2) * m₂ / (ν + p.ρ * m₂)` admits a strictly positive solution
`k > 0`. -/
theorem prop_update_continuousTime_posNu_counterexample :
    let p := largeDiscountModel
    let ν := explorationIntensity p.h p.se
    let m₂ : ℝ := 1
    IsPositiveModel p ∧
    0 < p.se ∧
    0 < ν ∧
    0 < m₂ ∧
    2 * Real.sqrt (p.q / p.r) < p.ρ + ν / m₂ ∧
    ∃ k > 0, p.r * k = (p.q + p.r * k ^ 2) * m₂ / (ν + p.ρ * m₂) := by
  intro p ν m₂
  have hp : IsPositiveModel p := isPositiveModel_largeDiscountModel
  have hse_pos : 0 < p.se := largeDiscountModel_se_pos
  have hν_pos : 0 < ν := by
    dsimp [ν]
    rw [explorationIntensity_def]
    exact mul_pos hp.h_pos hse_pos
  have hm₂_pos : 0 < m₂ := by
    dsimp [m₂]
    norm_num
  have hν_val : ν = 9 / 2000 := by
    dsimp [ν, p]
    rw [explorationIntensity_def]
    norm_num [largeDiscountModel]
  have h_gt : 2 * Real.sqrt (p.q / p.r) < p.ρ + ν / m₂ := by
    rw [hν_val]
    simp only [p, m₂, largeDiscountModel_q, largeDiscountModel_r, largeDiscountModel_ρ]
    norm_num
  have h_ex : ∃ k > 0, p.r * k = (p.q + p.r * k ^ 2) * m₂ / (ν + p.ρ * m₂) := by
    have h_not_all :
        ¬ ∀ k > 0, p.r * k ≠ effectiveCostWeight p.q p.r k * m₂ / (ν + p.ρ * m₂) := by
      rw [continuousTime_stationarity_no_pos_solution_iff hp.q_pos hp.r_pos hm₂_pos hν_pos.le
        hp.ρ_pos]
      exact not_lt.mpr h_gt.le
    push Not at h_not_all
    rcases h_not_all with ⟨k, hk_pos, hk_eq⟩
    exact ⟨k, hk_pos, by simpa [effectiveCostWeight_def] using hk_eq⟩
  exact ⟨hp, hse_pos, hν_pos, hm₂_pos, h_gt, h_ex⟩

/-! ### 3. Prefactor `κ / (2 - κ)` on the `-γ h / 3` Term in `\eqref{eq:Jcorrection}` -/

/-- The first-order `γ h` cost-correction slope
`-(2 * (1 - κ) / (κ * (2 - κ))) - 1 / 3` as printed in `\eqref{eq:Jcorrection}`
(`report.tex:613–617`). -/
noncomputable def paperPrintedCostSlope (κ : ℝ) : ℝ :=
  -(2 * (1 - κ) / (κ * (2 - κ))) - 1 / 3

theorem paperPrintedCostSlope_def (κ : ℝ) :
    paperPrintedCostSlope κ = -(2 * (1 - κ) / (κ * (2 - κ))) - 1 / 3 := by
  rfl

/-- The exact first-order `γ h` cost-correction slope
`-(2 * (1 - κ) / (κ * (2 - κ))) - κ / (3 * (2 - κ))` of the closed-form exponential-autocovariance
deployed cost `\eqref{eq:m2closed}` (`report.tex:1352–1366`), retaining the prefactor
`κ² / (1 - (1 - κ)²) = κ / (2 - κ)` on the zero-lag variance expansion
`\bar{R}(0) = C(0)(1 - γ h / 3 + O((γ h)²))`. -/
noncomputable def exactExpCostSlope (κ : ℝ) : ℝ :=
  -(2 * (1 - κ) / (κ * (2 - κ))) - κ / (3 * (2 - κ))

theorem exactExpCostSlope_def (κ : ℝ) :
    exactExpCostSlope κ = -(2 * (1 - κ) / (κ * (2 - κ))) - κ / (3 * (2 - κ)) := by
  rfl

/-- Restated in terms of `exactExpCostSlope`, the normalized finite-`h` exponential-kernel cost
`(expClosedCost C₀ γ q r κ h / (r * C₀) - 1) / (γ * h)` converges to `exactExpCostSlope κ` as
`h → 0⁺` for every `κ ∈ (0, 2)`. -/
theorem tendsto_expClosedCost_firstOrder_exactExpCostSlope {C₀ γ r : ℝ}
    (hC₀ : 0 < C₀) (hγ : 0 < γ) (hr : 0 < r) (q : ℝ) {κ : ℝ} (hκ : κ ∈ Set.Ioo 0 2) :
    Tendsto (fun h ↦ (expClosedCost C₀ γ q r κ h / (r * C₀) - 1) / (γ * h)) (𝓝[>] 0)
      (𝓝 (exactExpCostSlope κ)) := by
  rw [exactExpCostSlope_def]
  exact tendsto_expClosedCost_firstOrder_correction hC₀ hγ hr q hκ

/-- For `κ ≠ 2`, the difference between the exact first-order slope `exactExpCostSlope κ` and the
printed expression `paperPrintedCostSlope κ` is `2 * (1 - κ) / (3 * (2 - κ))`. -/
theorem exactExpCostSlope_sub_paperPrintedCostSlope {κ : ℝ} (hκ : κ ≠ 2) :
    exactExpCostSlope κ - paperPrintedCostSlope κ = 2 * (1 - κ) / (3 * (2 - κ)) := by
  have h_cancel :
      exactExpCostSlope κ - paperPrintedCostSlope κ = 1 / 3 - κ / (3 * (2 - κ)) := by
    rw [exactExpCostSlope_def, paperPrintedCostSlope_def]
    ring
  rw [h_cancel]
  have h2κ : 2 - κ ≠ 0 := sub_ne_zero.mpr (Ne.symm hκ)
  field_simp [h2κ]
  ring

/-- On the stability interval `κ ∈ (0, 2)`, the exact first-order `γ h` cost slope
`exactExpCostSlope κ` coincides with the printed slope `paperPrintedCostSlope κ` in
`\eqref{eq:Jcorrection}` if and only if `κ = 1`. -/
theorem exactExpCostSlope_eq_paperPrintedCostSlope_iff {κ : ℝ} (hκ : κ ∈ Set.Ioo 0 2) :
    exactExpCostSlope κ = paperPrintedCostSlope κ ↔ κ = 1 := by
  rw [exactExpCostSlope_def, paperPrintedCostSlope_def]
  exact expClosedCost_firstOrder_coeff_eq_paper_iff hκ

/-- **Concrete counterexample at the paper's benchmark `κ = 6 / 5` (`1.2 ∈ (0, 2)`,
Appendix B.1 `report.tex:1365`) on `defaultModel`**:
At `κ = 6 / 5` on `p = defaultModel` (satisfying `IsPositiveModel p`), the exact first-order
`γ h` slope of `\eqref{eq:m2closed}` is `exactExpCostSlope (6 / 5) = -1 / 12 < 0` whereas the
formula printed in `\eqref{eq:Jcorrection}` evaluates to
`paperPrintedCostSlope (6 / 5) = 1 / 12 > 0` (opposite sign). Consequently, for all sufficiently
small sampling steps `h > 0`, the exact closed-form deployed cost satisfies
`expClosedCost C₀ p.γ p.q p.r (6 / 5) h < p.r * C₀`, consistent with the author's numerical report
`J < r C(0)` at `κ = 1.2` in `report.tex:1365–1366`. -/
theorem jCorrection_slope_counterexample_at_benchmark :
    let p := defaultModel
    let C₀ := singleModeStationaryVar p.Θ p.c
    let κ : ℝ := 6 / 5
    IsPositiveModel p ∧
    κ ∈ Set.Ioo 0 2 ∧
    exactExpCostSlope κ = -1 / 12 ∧
    paperPrintedCostSlope κ = 1 / 12 ∧
    exactExpCostSlope κ < 0 ∧
    0 < paperPrintedCostSlope κ ∧
    exactExpCostSlope κ ≠ paperPrintedCostSlope κ ∧
    Tendsto (fun h ↦ (expClosedCost C₀ p.γ p.q p.r κ h / (p.r * C₀) - 1) / (p.γ * h))
      (𝓝[>] 0) (𝓝 (-1 / 12)) ∧
    (∀ᶠ h in 𝓝[>] (0 : ℝ), expClosedCost C₀ p.γ p.q p.r κ h < p.r * C₀) := by
  intro p C₀ κ
  have hp : IsPositiveModel p := isPositiveModel_defaultModel
  have hC₀ : 0 < C₀ := singleModeStationaryVar_pos hp.Θ_pos hp.c_pos
  have hκ : κ ∈ Set.Ioo 0 2 := by
    dsimp [κ]
    norm_num
  have hexact : exactExpCostSlope κ = -1 / 12 := by
    rw [exactExpCostSlope_def]
    dsimp [κ]
    norm_num
  have hpaper : paperPrintedCostSlope κ = 1 / 12 := by
    rw [paperPrintedCostSlope_def]
    dsimp [κ]
    norm_num
  have htendsto :
      Tendsto (fun h ↦ (expClosedCost C₀ p.γ p.q p.r κ h / (p.r * C₀) - 1) / (p.γ * h))
        (𝓝[>] 0) (𝓝 (-1 / 12)) := by
    rw [← hexact]
    exact tendsto_expClosedCost_firstOrder_exactExpCostSlope hC₀ hp.γ_pos hp.r_pos p.q hκ
  have hev_neg :
      ∀ᶠ h in 𝓝[>] (0 : ℝ),
        (expClosedCost C₀ p.γ p.q p.r κ h / (p.r * C₀) - 1) / (p.γ * h) < 0 :=
    htendsto.eventually (Iio_mem_nhds (by norm_num : (-1 / 12 : ℝ) < 0))
  have hev_cost : ∀ᶠ h in 𝓝[>] (0 : ℝ), expClosedCost C₀ p.γ p.q p.r κ h < p.r * C₀ := by
    filter_upwards [self_mem_nhdsWithin, hev_neg] with h hh hslope
    have hγh_pos : 0 < p.γ * h := mul_pos hp.γ_pos hh
    have hrC₀_pos : 0 < p.r * C₀ := mul_pos hp.r_pos hC₀
    rw [div_lt_iff₀ hγh_pos, zero_mul, sub_lt_zero, div_lt_one hrC₀_pos] at hslope
    exact hslope
  refine ⟨hp, hκ, hexact, hpaper, ?_, ?_, ?_, htendsto, hev_cost⟩
  · linarith
  · linarith
  · linarith

/-! ### 4. Lipschitz Regularity Requirement for the `O(h)` Rate in Corollary 2 -/

/-- Stretched-exponential autocovariance `C(τ) = exp(-√|τ|)`, which is stationary, even,
continuous, bounded by `C 0 = 1`, and completely monotone on `[0, ∞)`, yet fails to be Lipschitz
at the origin `0`. -/
noncomputable def sqrtExpAutocov (τ : ℝ) : ℝ :=
  Real.exp (-Real.sqrt |τ|)

theorem sqrtExpAutocov_def (τ : ℝ) : sqrtExpAutocov τ = Real.exp (-Real.sqrt |τ|) := by rfl

@[simp]
theorem sqrtExpAutocov_zero : sqrtExpAutocov 0 = 1 := by
  simp [sqrtExpAutocov_def]

@[simp]
theorem sqrtExpAutocov_neg (τ : ℝ) : sqrtExpAutocov (-τ) = sqrtExpAutocov τ := by
  simp [sqrtExpAutocov_def]

/-- The stretched-exponential autocovariance `sqrtExpAutocov` satisfies every condition of
`IsMSContinuousAutocov`. -/
theorem isMSContinuousAutocov_sqrtExpAutocov : IsMSContinuousAutocov sqrtExpAutocov where
  nonneg_zero := by simp
  even := sqrtExpAutocov_neg
  abs_le_zero τ := by
    rw [sqrtExpAutocov_zero, sqrtExpAutocov_def, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    linarith [Real.sqrt_nonneg |τ|]
  continuous_autocov :=
    Real.continuous_exp.comp (Real.continuous_sqrt.comp continuous_abs).neg

private lemma intervalIntegral_subinterval_le {g : ℝ → ℝ} (hg : Continuous g)
    (hg_nonneg : ∀ x : ℝ, 0 ≤ g x) {a b h : ℝ} (ha : 0 ≤ a) (hbh : b ≤ h) :
    (∫ x in a..b, g x) ≤ ∫ x in (0 : ℝ)..h, g x := by
  have h0a : 0 ≤ ∫ x in (0 : ℝ)..a, g x :=
    intervalIntegral.integral_nonneg ha fun x _ ↦ hg_nonneg x
  have hbh_int : 0 ≤ ∫ x in b..h, g x :=
    intervalIntegral.integral_nonneg hbh fun x _ ↦ hg_nonneg x
  have hsplit :
      (∫ x in (0 : ℝ)..h, g x) =
        (∫ x in (0 : ℝ)..a, g x) + (∫ x in a..b, g x) + (∫ x in b..h, g x) := by
    rw [intervalIntegral.integral_add_adjacent_intervals
        (hg.intervalIntegrable 0 a) (hg.intervalIntegrable a b),
      intervalIntegral.integral_add_adjacent_intervals
        (hg.intervalIntegrable 0 b) (hg.intervalIntegrable b h)]
  linarith

private lemma half_le_one_sub_exp_neg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x / 2 ≤ 1 - Real.exp (-x) := by
  have hpos : 0 < x + 1 := by linarith
  have hexp : Real.exp (-x) ≤ (x + 1)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ hpos (Real.add_one_le_exp x)
  have halg : x / 2 ≤ 1 - (x + 1)⁻¹ := by
    have h1 : 1 - (x + 1)⁻¹ - x / 2 = x * (1 - x) / (2 * (x + 1)) := by
      field_simp [hpos.ne']
      ring
    have h2 : 0 ≤ x * (1 - x) / (2 * (x + 1)) := by
      exact div_nonneg (mul_nonneg hx0 (by linarith)) (by linarith)
    linarith
  linarith

private lemma deployedCost_loopGain_one (C : ℝ → ℝ) {h : ℝ} (hh : h ≠ 0) :
    deployedCost C 1 1 1 h =
      (h ^ 2 / 3) * (intervalAvgAutocov C h 0 + C 0) + intervalAvgAutocov C h 0 := by
  have hlcs : latticeCovSum C 1 h = intervalAvgAutocov C h 0 := by
    rw [latticeCovSum_def, tsum_eq_single (0 : ℤ)]
    · rw [latticeWeight_zero]
      norm_num
    · intro m hm
      rw [latticeWeight_def, sub_self, zero_pow (Int.natAbs_ne_zero.mpr hm), zero_div, zero_mul]
  rw [deployedCost_def, deployedControlPower_def, deployedSecondMoment_def, hlcs]
  field_simp [hh]
  ring

private lemma sqrt_div_64_le_one_sub_intervalAvgAutocov_sqrtExpAutocov {h : ℝ}
    (hh : 0 < h) (hh1 : h ≤ 1) :
    Real.sqrt h / 64 ≤ 1 - intervalAvgAutocov sqrtExpAutocov h 0 := by
  let f : ℝ → ℝ → ℝ := fun s s' ↦ 1 - Real.exp (-Real.sqrt |s - s'|)
  have hf_nonneg : ∀ s s' : ℝ, 0 ≤ f s s' := fun s s' ↦ by
    dsimp [f]
    have hle : Real.exp (-Real.sqrt |s - s'|) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      linarith [Real.sqrt_nonneg |s - s'|]
    linarith
  have hf_cont_inner : ∀ s : ℝ, Continuous (f s) := fun s ↦
    continuous_const.sub
      (Real.continuous_exp.comp
        (Real.continuous_sqrt.comp
          (continuous_abs.comp (continuous_const.sub continuous_id))).neg)
  have hf_cont_uncurry : Continuous (Function.uncurry f) :=
    continuous_const.sub
      (Real.continuous_exp.comp
        (Real.continuous_sqrt.comp
          (continuous_abs.comp (continuous_fst.sub continuous_snd))).neg)
  have h_outer_cont : Continuous (fun s : ℝ ↦ ∫ s' in (0 : ℝ)..h, f s s') :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hf_cont_uncurry
      continuous_const
  have h_outer_nonneg : ∀ s : ℝ, 0 ≤ ∫ s' in (0 : ℝ)..h, f s s' := fun s ↦
    intervalIntegral.integral_nonneg hh.le fun s' _ ↦ hf_nonneg s s'
  have h_repr :
      1 - intervalAvgAutocov sqrtExpAutocov h 0 =
        h⁻¹ ^ 2 * ∫ s in (0 : ℝ)..h, ∫ s' in (0 : ℝ)..h, f s s' := by
    have h_inner_eq : ∀ s : ℝ,
        (∫ s' in (0 : ℝ)..h, f s s') =
          h - ∫ s' in (0 : ℝ)..h, sqrtExpAutocov (((0 : ℤ) : ℝ) * h + s - s') := fun s ↦ by
      have hcongr :
          (fun s' : ℝ ↦ f s s') =
            fun s' : ℝ ↦ (1 : ℝ) - sqrtExpAutocov (((0 : ℤ) : ℝ) * h + s - s') := by
        funext s'
        simp [f, sqrtExpAutocov_def]
      rw [hcongr]
      have hintC :
          IntervalIntegrable (fun s' : ℝ ↦ sqrtExpAutocov (((0 : ℤ) : ℝ) * h + s - s'))
            MeasureTheory.volume 0 h :=
        (isMSContinuousAutocov_sqrtExpAutocov.continuous_autocov.comp
          (continuous_const.sub continuous_id)).intervalIntegrable 0 h
      rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable 0 h) hintC,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
    simp_rw [h_inner_eq]
    have h_uncurry_C :
        Continuous (Function.uncurry fun s s' : ℝ ↦ sqrtExpAutocov (((0 : ℤ) : ℝ) * h + s - s')) :=
      isMSContinuousAutocov_sqrtExpAutocov.continuous_autocov.comp
        ((continuous_const.add continuous_fst).sub continuous_snd)
    have h_cont_C_inner :
        Continuous (fun s : ℝ ↦ ∫ s' in (0 : ℝ)..h, sqrtExpAutocov (((0 : ℤ) : ℝ) * h + s - s')) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous h_uncurry_C
        continuous_const
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable 0 h)
        (h_cont_C_inner.intervalIntegrable 0 h),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, intervalAvgAutocov_def]
    field_simp [hh.ne']
  have h_inner_lb : ∀ s ∈ Set.Icc (0 : ℝ) (h / 4),
      h * Real.sqrt h / 16 ≤ ∫ s' in (0 : ℝ)..h, f s s' := fun s hs ↦ by
    have h_pt : ∀ s' ∈ Set.Icc (3 * h / 4) h, Real.sqrt h / 4 ≤ f s s' := fun s' hs' ↦ by
      have h_abs_ge : h / 4 ≤ |s - s'| := by
        rw [abs_of_nonpos (by linarith [hs.2, hs'.1])]
        linarith [hs.2, hs'.1]
      have h_abs_le : |s - s'| ≤ 1 := by
        rw [abs_of_nonpos (by linarith [hs.2, hs'.1])]
        linarith [hs.1, hs'.2, hh1]
      have h_sqrt_ge : Real.sqrt h / 2 ≤ Real.sqrt |s - s'| := by
        have h4 : Real.sqrt (h / 4) = Real.sqrt h / 2 := by
          rw [Real.sqrt_div hh.le, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [← h4]
        exact Real.sqrt_le_sqrt h_abs_ge
      have h_sqrt_le : Real.sqrt |s - s'| ≤ 1 := Real.sqrt_le_one.mpr h_abs_le
      have h_exp_lb : Real.sqrt |s - s'| / 2 ≤ f s s' :=
        half_le_one_sub_exp_neg (Real.sqrt_nonneg _) h_sqrt_le
      linarith
    have h_sub_int :
        h * Real.sqrt h / 16 ≤ ∫ s' in (3 * h / 4)..h, f s s' := by
      have hmono := intervalIntegral.integral_mono_on (by linarith : 3 * h / 4 ≤ h)
        (continuous_const.intervalIntegrable (μ := MeasureTheory.volume) _ _)
        ((hf_cont_inner s).intervalIntegrable (μ := MeasureTheory.volume) _ _) h_pt
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      linarith
    exact h_sub_int.trans
      (intervalIntegral_subinterval_le (hf_cont_inner s) (hf_nonneg s) (by linarith) le_rfl)
  have h_outer_lb :
      h ^ 2 * Real.sqrt h / 64 ≤ ∫ s in (0 : ℝ)..h, ∫ s' in (0 : ℝ)..h, f s s' := by
    have h_sub_int :
        h ^ 2 * Real.sqrt h / 64 ≤ ∫ s in (0 : ℝ)..(h / 4), ∫ s' in (0 : ℝ)..h, f s s' := by
      have hmono := intervalIntegral.integral_mono_on (by linarith : (0 : ℝ) ≤ h / 4)
        (continuous_const.intervalIntegrable (μ := MeasureTheory.volume) _ _)
        (h_outer_cont.intervalIntegrable (μ := MeasureTheory.volume) _ _) h_inner_lb
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
      linarith
    exact h_sub_int.trans
      (intervalIntegral_subinterval_le h_outer_cont h_outer_nonneg le_rfl (by linarith))
  rw [h_repr]
  calc
    Real.sqrt h / 64 = h⁻¹ ^ 2 * (h ^ 2 * Real.sqrt h / 64) := by field_simp [hh.ne']
    _ ≤ h⁻¹ ^ 2 * ∫ s in (0 : ℝ)..h, ∫ s' in (0 : ℝ)..h, f s s' :=
      mul_le_mul_of_nonneg_left h_outer_lb (by positivity)

/-- **Non-Lipschitz counterexample to an un-repaired `O(h)` deployed-cost rate at the learning
fixed point**:
For `C = sqrtExpAutocov` (`C(τ) = exp(-√|τ|)`), weights `q = 1`, `r = 1`, and the constant
loop-gain sequence `k_eq h = 1 / h` (`k_eq h * h = 1 → 1 ∈ (0, 2)`), all standing hypotheses of
mean-square continuity and loop-gain convergence hold (`IsMSContinuousAutocov C`, `0 < C 0`,
`k_eq h * h → 1`), yet no `M ≥ 0` satisfies
`|deployedCost C 1 1 (k_eq h * h) h - 1 * C 0| ≤ M * h` eventually as `h → 0⁺`. Thus the `O(h)`
rate in `exists_abs_deployedCost_at_fixedPoint_sub_le_mul` genuinely requires Lipschitz regularity
of `C` at the origin, whereas the `o(1)` limit `tendsto_deployedCost_at_fixedPoint` holds
unconditionally. -/
theorem cor_cost_at_fp_nonLipschitz_counterexample :
    let C := sqrtExpAutocov
    let k_eq : ℝ → ℝ := fun h ↦ 1 / h
    IsMSContinuousAutocov C ∧
    0 < C 0 ∧
    Tendsto (fun h ↦ k_eq h * h) (𝓝[>] 0) (𝓝 1) ∧
    ¬ ∃ M ≥ 0, ∀ᶠ h in 𝓝[>] (0 : ℝ),
      |deployedCost C 1 1 (k_eq h * h) h - 1 * C 0| ≤ M * h := by
  intro C k_eq
  have hC : IsMSContinuousAutocov C := isMSContinuousAutocov_sqrtExpAutocov
  have hC0 : 0 < C 0 := by simp [C]
  have hk_ev_one : ∀ᶠ h in 𝓝[>] (0 : ℝ), k_eq h * h = 1 := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    dsimp [k_eq]
    exact one_div_mul_cancel hh.ne'
  have hk_tendsto : Tendsto (fun h ↦ k_eq h * h) (𝓝[>] 0) (𝓝 1) :=
    tendsto_const_nhds.congr' (hk_ev_one.mono fun _ h ↦ h.symm)
  refine ⟨hC, hC0, hk_tendsto, ?_⟩
  rintro ⟨M, hM, h_ev⟩
  have h_small :
      ∀ᶠ h in 𝓝[>] (0 : ℝ), h ∈ Set.Ioo (0 : ℝ) (min (1 : ℝ) (1 / (128 * (M + 2)) ^ 2)) :=
    Ioo_mem_nhdsGT (lt_min zero_lt_one (by positivity))
  have h_contra_ev : ∀ᶠ h in 𝓝[>] (0 : ℝ), False := by
    filter_upwards [h_ev, h_small] with h₀ h_ub h_mem
    have hh₀_pos : 0 < h₀ := h_mem.1
    have hh₀_le_one : h₀ ≤ 1 := h_mem.2.le.trans (min_le_left _ _)
    have hh₀_le_inv : h₀ ≤ 1 / (128 * (M + 2)) ^ 2 := h_mem.2.le.trans (min_le_right _ _)
    have hk₀ : k_eq h₀ * h₀ = 1 := one_div_mul_cancel hh₀_pos.ne'
    rw [hk₀, deployedCost_loopGain_one C hh₀_pos.ne', one_mul] at h_ub
    have hR_le : intervalAvgAutocov C h₀ 0 ≤ 1 := by
      have habs := abs_intervalAvgAutocov_le hC hh₀_pos 0
      rw [show C 0 = 1 by simp [C]] at habs
      exact (le_abs_self _).trans habs
    have hgap : Real.sqrt h₀ / 64 ≤ 1 - intervalAvgAutocov C h₀ 0 :=
      sqrt_div_64_le_one_sub_intervalAvgAutocov_sqrtExpAutocov hh₀_pos hh₀_le_one
    have h_lb : Real.sqrt h₀ / 64 - h₀ ^ 2 ≤ (M : ℝ) * h₀ := by
      have hC0_eq : C 0 = 1 := by simp [C]
      rw [hC0_eq] at h_ub
      have hneg_le : -((h₀ ^ 2 / 3) * (intervalAvgAutocov C h₀ 0 + 1) +
          intervalAvgAutocov C h₀ 0 - 1) ≤ M * h₀ :=
        (neg_le_abs _).trans h_ub
      have hstate_le : (h₀ ^ 2 / 3) * (intervalAvgAutocov C h₀ 0 + 1) ≤ h₀ ^ 2 := by
        nlinarith [sq_nonneg h₀, hR_le]
      linarith
    have hh₀_sq_le : h₀ ^ 2 ≤ h₀ := by nlinarith [hh₀_pos, hh₀_le_one]
    have h_sqrt_le : Real.sqrt h₀ ≤ 1 / (128 * (M + 2)) := by
      calc
        Real.sqrt h₀ ≤ Real.sqrt (1 / (128 * (M + 2)) ^ 2) := Real.sqrt_le_sqrt hh₀_le_inv
        _ = 1 / (128 * (M + 2)) := by
          rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq (by positivity)]
    have h_sqrt_pos : 0 < Real.sqrt h₀ := Real.sqrt_pos.mpr hh₀_pos
    have h_sq_eq : Real.sqrt h₀ * Real.sqrt h₀ = h₀ := Real.mul_self_sqrt hh₀_pos.le
    have h_mul_lt : (M + 1) * Real.sqrt h₀ < 1 / 64 := by
      have h1 : (M + 1) * Real.sqrt h₀ ≤ (M + 1) * (1 / (128 * (M + 2))) :=
        mul_le_mul_of_nonneg_left h_sqrt_le (by positivity)
      have h2 : (M + 1) * (1 / (128 * (M + 2))) < 1 / 64 := by
        rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by positivity)]
        linarith
      exact h1.trans_lt h2
    have h_contra : (M + 1) * h₀ < Real.sqrt h₀ / 64 := by
      calc
        (M + 1) * h₀ = (M + 1) * (Real.sqrt h₀ * Real.sqrt h₀) := by rw [h_sq_eq]
        _ = ((M + 1) * Real.sqrt h₀) * Real.sqrt h₀ := by ring
        _ < (1 / 64) * Real.sqrt h₀ := mul_lt_mul_of_pos_right h_mul_lt h_sqrt_pos
        _ = Real.sqrt h₀ / 64 := by ring
    linarith
  obtain ⟨_, hfalse⟩ := h_contra_ev.exists
  exact hfalse

end Papers.arxiv_2608_07228

end
