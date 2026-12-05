module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Idil Gözel, "Learning Suffers More Than the Policy Class Under Partial Observability: A
Closed-Form Analysis", arXiv:2608.07228 (v1), https://arxiv.org/abs/2608.07228. Original paper
copyright (c) 2026 Idil Gözel, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Order.Interval.Set.UnorderedInterval
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2608_07228.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic
import TauCeti.Probability.Distributions.Gaussian.MixedMoments
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.OddMoments

/-!
# Partially Observed Linear-Quadratic Model and Exact Sampling Reduction

This module formalizes the continuous-time environment parameters, discrete-time zero-order-hold
learning setup, reference cost gaps, exact one-step sampling reduction (Lemma 1), stationary
observed mean-reversion identity (Lemma 2), and centered jointly Gaussian Isserlis moment
identities used throughout Idil Gözel, *"Learning Suffers More Than the Policy Class Under Partial
Observability: A Closed-Form Analysis"* (`arXiv:2608.07228v1`).

The coupled `2 × 2` continuous-time Hurwitz/Lyapunov dynamics, augmented ZOH discretization, and
continuous-time CARE optimal LQR/LQG bridge are formalized in
`Papers.«arxiv-2608.07228».CoupledDynamics`.

## Main declarations

- Core carriers and parameter functions (`LinearQuadraticModel`, `IsPositiveModel`,
  `defaultModel`, `matchedNoiseVar`, `singleModeStationaryVar`, `memoryKernel`,
  `zeroLagIntensity`, `weightedMeanDecay`, `discountFactor`, `loopGain`, `effectiveCostWeight`,
  `explorationIntensity`, `explorationRatio`, `linearPolicy`, `deployedPolicy`) imported from
  `Papers.«arxiv-2608.07228».Defs`.
- `policyClassGap`, `relativePolicyClassGap`, `learningGap`, `relativeLearningGap`,
  `totalExcessCost_decomp`, `default_reference_gaps_bounds`: reference cost-gap definitions.
- `intervalAvg`, `exact_one_step_reduction`, `exact_one_step_reduction_of_hasDerivAt`,
  `exact_one_step_reduction_deployed`, `deployed_tracking_residual_eq`,
  `deployed_tracking_residual_sq_eq`, `abs_one_sub_loopGain_lt_one_iff`: Lemma 1.
- `integral_mul_sub_eq_neg_half_integral_sub_sq`,
  `secondMoment_sub_crossMoment_eq_half_integral_sub_sq`, `crossMoment_le_secondMoment`,
  `meanReversionRHS`, `stationary_recursion_mean_reversion_decomp`,
  `stationary_recursion_mean_reversion_eq_unitroot`,
  `stationary_recursion_integral_mean_reversion_decomp`,
  `stationary_recursion_integral_mean_reversion_eq_unitroot`: Lemma 2 (algebraic and genuine
  measure-theoretic `L²` random-variable forms).
- `gaussian_integrable_sq`, `gaussian_integral_eq_zero`, `gaussian_integral_mul_eq`,
  `gaussian_integral_sq_eq`, `gaussian_integral_mul_three_eq_zero`,
  `gaussian_integral_mul_four_eq`, `gaussian_integral_pow_four_eq`,
  `gaussian_integral_sq_mul_sq_eq`, `gaussian_cov_sq_eq_two_mul_sq`: centered jointly Gaussian
  Isserlis moment corollaries derived from
  `TauCeti.Probability.Distributions.Gaussian.{MixedMoments,OddMoments}`.

## Source correspondence

- `\label{sec:model}`, `\label{sec:env}`, `\eqref{eq:sde}`: `LinearQuadraticModel`,
  `IsPositiveModel`, `defaultModel`, `matchedNoiseVar`, `singleModeStationaryVar`,
  `memoryKernel`, `zeroLagIntensity`, `weightedMeanDecay`, `discountFactor`, `loopGain`,
  `effectiveCostWeight`, `explorationIntensity`, `explorationRatio`.
- `\label{sec:algo}`, `\eqref{eq:policy}`: `linearPolicy`, `deployedPolicy`,
  `linearPolicy_zero_noise`.
- `\label{sec:refs}`, `\eqref{eq:refs}`: `policyClassGap`, `relativePolicyClassGap`,
  `learningGap`, `relativeLearningGap`, `totalExcessCost_decomp`,
  `default_reference_gaps_bounds`.
- `\label{sec:reduction}`, `\label{lem:reduction}`, `\eqref{eq:ar1}`: `intervalAvg`,
  `exact_one_step_reduction`, `exact_one_step_reduction_of_hasDerivAt`,
  `exact_one_step_reduction_deployed`, `deployed_tracking_residual_eq`,
  `deployed_tracking_residual_sq_eq`, `abs_one_sub_loopGain_lt_one_iff`.
- `\label{sec:mechanism}`, `\label{lem:unitroot}`, `\eqref{eq:unitroot}`, `\label{app:proofs}`:
  `integral_mul_sub_eq_neg_half_integral_sub_sq`,
  `secondMoment_sub_crossMoment_eq_half_integral_sub_sq`, `crossMoment_le_secondMoment`,
  `meanReversionRHS`, `stationary_recursion_mean_reversion_decomp`,
  `stationary_recursion_mean_reversion_eq_unitroot`,
  `stationary_recursion_integral_mean_reversion_decomp`,
  `stationary_recursion_integral_mean_reversion_eq_unitroot`.

## Formalization Notes

See `## Formalization Notes` in `Papers/arxiv-2608.07228/README.md` for the finite-`h` `O(h³)`
remainder in `\eqref{eq:unitroot}` (`\label{lem:unitroot}`).
-/

public section

namespace Papers.arxiv_2608_07228

open Filter MeasureTheory ProbabilityTheory Topology WithLp

/-! ### 1. Matched diffusion variance, memory kernel, and reference gaps -/

/-- Fluctuation-dissipation relation `matchedNoiseVar Θ γ c = 2 * γ * singleModeStationaryVar Θ c`.
-/
theorem matchedNoiseVar_eq_two_mul_decay_mul_stationaryVar (Θ γ c : ℝ) :
    matchedNoiseVar Θ γ c = 2 * γ * singleModeStationaryVar Θ c := by
  simp only [matchedNoiseVar_def, singleModeStationaryVar_def]; ring

/-- The matched diffusion variance `2 Θ γ c` is strictly positive for `Θ, γ, c > 0`. -/
theorem matchedNoiseVar_pos {Θ γ c : ℝ} (hΘ : 0 < Θ) (hγ : 0 < γ) (hc : 0 < c) :
    0 < matchedNoiseVar Θ γ c := by
  rw [matchedNoiseVar_def]; positivity

/-- The single-mode stationary variance `Θ c` is strictly positive for `Θ, c > 0`. -/
theorem singleModeStationaryVar_pos {Θ c : ℝ} (hΘ : 0 < Θ) (hc : 0 < c) :
    0 < singleModeStationaryVar Θ c := by
  rw [singleModeStationaryVar_def]; positivity

/-- At lag `τ = 0`, the memory kernel `K(0)` equals the zero-lag intensity `∑_{i ∈ s} c_i`. -/
@[simp]
theorem memoryKernel_zero {ι : Type*} (s : Finset ι) (c γ : ι → ℝ) :
    memoryKernel s c γ 0 = zeroLagIntensity s c := by
  simp [memoryKernel_def, zeroLagIntensity_def]

/-- Whenever all coupling weights `c i` are nonnegative on `s`, the memory kernel `K(τ)` is
nonnegative at every lag `τ`. -/
theorem memoryKernel_nonneg {ι : Type*} (s : Finset ι) (c γ : ι → ℝ)
    (hc : ∀ i ∈ s, 0 ≤ c i) (τ : ℝ) :
    0 ≤ memoryKernel s c γ τ := by
  rw [memoryKernel_def]
  exact Finset.sum_nonneg fun i hi ↦ mul_nonneg (hc i hi) (Real.exp_nonneg _)

/-- For a nonempty mode set `s` with strictly positive coupling weights `c i > 0`, the zero-lag
intensity `K(0) = ∑_{i ∈ s} c_i` is strictly positive. -/
theorem zeroLagIntensity_pos {ι : Type*} {s : Finset ι} {c : ι → ℝ}
    (hs : s.Nonempty) (hc : ∀ i ∈ s, 0 < c i) :
    0 < zeroLagIntensity s c := by
  rw [zeroLagIntensity_def]
  exact Finset.sum_pos hc hs

/-- Time derivative of the `N`-component memory kernel `K(τ) = ∑_{i ∈ s} c_i e^{-γ_i τ}` at any
lag `τ ∈ ℝ`: `K'(τ) = ∑_{i ∈ s} -(c_i γ_i) e^{-γ_i τ}`. -/
theorem hasDerivAt_memoryKernel {ι : Type*} (s : Finset ι) (c γ : ι → ℝ) (τ : ℝ) :
    HasDerivAt (memoryKernel s c γ)
      (∑ i ∈ s, -(c i * γ i) * Real.exp (-γ i * τ)) τ := by
  have hfn : memoryKernel s c γ = fun t ↦ ∑ i ∈ s, c i * Real.exp (-γ i * t) := by
    ext t; exact memoryKernel_def s c γ t
  rw [hfn]
  have hterm : ∀ i ∈ s, HasDerivAt (fun t ↦ c i * Real.exp (-γ i * t))
      (-(c i * γ i) * Real.exp (-γ i * τ)) τ := fun i _ ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ -γ i * t) (-γ i) τ := by
      simpa using (hasDerivAt_id τ).const_mul (-γ i)
    convert (hlin.exp).const_mul (c i) using 1; ring
  convert HasDerivAt.sum hterm using 1
  ext t; simp [Finset.sum_apply]

/-- At zero lag `τ = 0`, the derivative of the memory kernel is `K'(0) = -∑_{i ∈ s} c_i γ_i`. -/
theorem hasDerivAt_memoryKernel_zero {ι : Type*} (s : Finset ι) (c γ : ι → ℝ) :
    HasDerivAt (memoryKernel s c γ) (-(∑ i ∈ s, c i * γ i)) 0 := by
  convert hasDerivAt_memoryKernel s c γ 0 using 1
  simp [Finset.sum_neg_distrib]

/-- When `K(0) ≠ 0`, the slope of the memory kernel at zero lag factors as `K'(0) = -K(0) γ̄`. -/
theorem hasDerivAt_memoryKernel_zero_eq_neg_zeroLag_mul_weightedMeanDecay
    {ι : Type*} (s : Finset ι) (c γ : ι → ℝ) (hK : zeroLagIntensity s c ≠ 0) :
    HasDerivAt (memoryKernel s c γ) (-zeroLagIntensity s c * weightedMeanDecay s c γ) 0 := by
  convert hasDerivAt_memoryKernel_zero s c γ using 1
  rw [weightedMeanDecay_def]; field_simp [hK]

@[simp]
theorem memoryKernel_singleton {ι : Type*} (i₀ : ι) (c γ : ι → ℝ) (τ : ℝ) :
    memoryKernel {i₀} c γ τ = c i₀ * Real.exp (-γ i₀ * τ) := by
  simp [memoryKernel_def]

@[simp]
theorem zeroLagIntensity_singleton {ι : Type*} (i₀ : ι) (c : ι → ℝ) :
    zeroLagIntensity {i₀} c = c i₀ := by
  simp [zeroLagIntensity_def]

/-- For a single mode `{i₀}` with `c i₀ ≠ 0`, the weighted mean decay rate reduces to `γ i₀`. -/
theorem weightedMeanDecay_singleton {ι : Type*} (i₀ : ι) (c γ : ι → ℝ) (hc : c i₀ ≠ 0) :
    weightedMeanDecay {i₀} c γ = γ i₀ := by
  simp [weightedMeanDecay_def, hc]

/-- Variation-of-constants integral representation for a single linear unobserved mode
`z'(τ) = -γ z(τ) - c v(τ) + f(τ)` on `Set.uIcc 0 t`:
`z(t) = e^{-γ t} z(0) - c ∫₀^t e^{-γ (t - τ)} v(τ) dτ + ∫₀^t e^{-γ (t - τ)} f(τ) dτ`. -/
theorem mode_variation_of_constants_of_hasDerivAt {γ c t : ℝ} {z v f : ℝ → ℝ}
    (hv : IntervalIntegrable v volume 0 t) (hf : IntervalIntegrable f volume 0 t)
    (hz : ∀ τ ∈ Set.uIcc 0 t, HasDerivAt z (-γ * z τ - c * v τ + f τ) τ) :
    z t =
      Real.exp (-γ * t) * z 0 -
        c * (∫ τ in (0 : ℝ)..t, Real.exp (-γ * (t - τ)) * v τ) +
        ∫ τ in (0 : ℝ)..t, Real.exp (-γ * (t - τ)) * f τ := by
  have hcont_exp : Continuous (fun τ : ℝ ↦ Real.exp (γ * τ)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hderiv : ∀ τ ∈ Set.uIcc 0 t,
      HasDerivAt (fun s : ℝ ↦ Real.exp (γ * s) * z s)
        (Real.exp (γ * τ) * (-c * v τ + f τ)) τ := fun τ hτ ↦ by
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (γ * s)) (Real.exp (γ * τ) * γ) τ := by
      simpa using ((hasDerivAt_id τ).const_mul γ).exp
    convert hexp.mul (hz τ hτ) using 1; ring
  have hint_v : IntervalIntegrable (fun τ : ℝ ↦ Real.exp (γ * τ) * (-c * v τ)) volume 0 t :=
    (hv.const_mul (-c)).continuousOn_mul hcont_exp.continuousOn
  have hint_f : IntervalIntegrable (fun τ : ℝ ↦ Real.exp (γ * τ) * f τ) volume 0 t :=
    hf.continuousOn_mul hcont_exp.continuousOn
  have hint_rhs :
      IntervalIntegrable (fun τ : ℝ ↦ Real.exp (γ * τ) * (-c * v τ + f τ)) volume 0 t := by
    convert hint_v.add hint_f using 1; ext τ; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_rhs
  simp only [mul_zero, Real.exp_zero, one_mul] at hftc
  have hsplit :
      (∫ τ in (0 : ℝ)..t, Real.exp (γ * τ) * (-c * v τ + f τ)) =
        (∫ τ in (0 : ℝ)..t, Real.exp (γ * τ) * (-c * v τ)) +
          ∫ τ in (0 : ℝ)..t, Real.exp (γ * τ) * f τ := by
    rw [← intervalIntegral.integral_add hint_v hint_f]
    exact intervalIntegral.integral_congr fun τ _ ↦ by ring
  rw [hsplit] at hftc
  have hmul_eq : Real.exp (-γ * t) * (Real.exp (γ * t) * z t) = z t := by
    rw [← mul_assoc, ← Real.exp_add, show -γ * t + γ * t = 0 by ring, Real.exp_zero, one_mul]
  have hker_v :
      Real.exp (-γ * t) * (∫ τ in (0 : ℝ)..t, Real.exp (γ * τ) * (-c * v τ)) =
        -c * ∫ τ in (0 : ℝ)..t, Real.exp (-γ * (t - τ)) * v τ := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    rw [← mul_assoc, ← Real.exp_add, show -γ * t + γ * τ = -γ * (t - τ) by ring]; ring
  have hker_f :
      Real.exp (-γ * t) * (∫ τ in (0 : ℝ)..t, Real.exp (γ * τ) * f τ) =
        ∫ τ in (0 : ℝ)..t, Real.exp (-γ * (t - τ)) * f τ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    rw [← mul_assoc, ← Real.exp_add, show -γ * t + γ * τ = -γ * (t - τ) by ring]
  have hmul_lhs := congr_arg (fun x ↦ Real.exp (-γ * t) * x) hftc
  rw [mul_sub, hmul_eq, mul_add, hker_v, hker_f] at hmul_lhs
  linarith

/-- **Mori–Zwanzig $N$-mode memory-kernel projection** (`\label{sec:env}`, `\eqref{eq:sde}`):
marginalizing `N` unobserved linear modes `z_i'(τ) = -γ_i z_i(τ) - c_i v(τ) + f_i(τ)` yields
`∑_{i ∈ s} z_i(t) = ∑_{i ∈ s} e^{-γ_i t} z_i(0) - ∫₀^t K(t - τ) v(τ) dτ +`
`∑_{i ∈ s} ∫₀^t e^{-γ_i (t - τ)} f_i(τ) dτ`. -/
theorem mori_zwanzig_kernel_projection {ι : Type*} (s : Finset ι) (c γ : ι → ℝ) (t : ℝ)
    {z : ι → ℝ → ℝ} {v : ℝ → ℝ} {f : ι → ℝ → ℝ}
    (hv : IntervalIntegrable v volume 0 t)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume 0 t)
    (hz : ∀ i ∈ s, ∀ τ ∈ Set.uIcc 0 t,
      HasDerivAt (z i) (-γ i * z i τ - c i * v τ + f i τ) τ) :
    (∑ i ∈ s, z i t) =
      (∑ i ∈ s, Real.exp (-γ i * t) * z i 0) -
        (∫ τ in (0 : ℝ)..t, memoryKernel s c γ (t - τ) * v τ) +
        ∑ i ∈ s, ∫ τ in (0 : ℝ)..t, Real.exp (-γ i * (t - τ)) * f i τ := by
  have hint_mode : ∀ i : ι,
      IntervalIntegrable (fun τ : ℝ ↦ c i * (Real.exp (-γ i * (t - τ)) * v τ)) volume 0 t :=
    fun i ↦ (hv.continuousOn_mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn).const_mul (c i)
  have hsum_int :
      (∫ τ in (0 : ℝ)..t, memoryKernel s c γ (t - τ) * v τ) =
        ∑ i ∈ s, c i * ∫ τ in (0 : ℝ)..t, Real.exp (-γ i * (t - τ)) * v τ := by
    have hfun : (fun τ : ℝ ↦ memoryKernel s c γ (t - τ) * v τ) =
        fun τ ↦ ∑ i ∈ s, c i * (Real.exp (-γ i * (t - τ)) * v τ) := by
      ext τ; rw [memoryKernel_def, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hint_sum_eq : ∀ u : Finset ι,
        (∫ τ in (0 : ℝ)..t, ∑ i ∈ u, c i * (Real.exp (-γ i * (t - τ)) * v τ)) =
          ∑ i ∈ u, ∫ τ in (0 : ℝ)..t, c i * (Real.exp (-γ i * (t - τ)) * v τ) := by
      classical
      intro u
      induction u using Finset.induction_on with
      | empty => simp
      | @insert a u ha ih =>
        have hstep :
            (fun τ : ℝ ↦ ∑ i ∈ insert a u, c i * (Real.exp (-γ i * (t - τ)) * v τ)) =
              fun τ ↦ c a * (Real.exp (-γ a * (t - τ)) * v τ) +
                ∑ i ∈ u, c i * (Real.exp (-γ i * (t - τ)) * v τ) := by
          ext τ; exact Finset.sum_insert ha
        have hint_u : IntervalIntegrable
            (fun τ : ℝ ↦ ∑ i ∈ u, c i * (Real.exp (-γ i * (t - τ)) * v τ)) volume 0 t := by
          convert IntervalIntegrable.sum u fun i _ ↦ hint_mode i using 1
          ext τ; simp [Finset.sum_apply]
        rw [hstep, intervalIntegral.integral_add (hint_mode a) hint_u, ih, Finset.sum_insert ha]
    rw [hfun, hint_sum_eq s]
    exact Finset.sum_congr rfl fun i _ ↦ intervalIntegral.integral_const_mul _ _
  rw [hsum_int]
  calc
    (∑ i ∈ s, z i t) =
        ∑ i ∈ s, (Real.exp (-γ i * t) * z i 0 -
          c i * (∫ τ in (0 : ℝ)..t, Real.exp (-γ i * (t - τ)) * v τ) +
          ∫ τ in (0 : ℝ)..t, Real.exp (-γ i * (t - τ)) * f i τ) :=
      Finset.sum_congr rfl fun i hi ↦
        mode_variation_of_constants_of_hasDerivAt hv (hf i hi) (hz i hi)
    _ = (∑ i ∈ s, Real.exp (-γ i * t) * z i 0) -
          (∑ i ∈ s, c i * ∫ τ in (0 : ℝ)..t, Real.exp (-γ i * (t - τ)) * v τ) +
          ∑ i ∈ s, ∫ τ in (0 : ℝ)..t, Real.exp (-γ i * (t - τ)) * f i τ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]

@[simp]
theorem discountFactor_zero_left (h : ℝ) : discountFactor 0 h = 1 := by
  simp [discountFactor_def]

@[simp]
theorem discountFactor_zero_right (ρ : ℝ) : discountFactor ρ 0 = 1 := by
  simp [discountFactor_def]

/-- The per-step discount factor `β = e^{-ρ h}` is strictly positive for all `ρ, h ∈ ℝ`. -/
theorem discountFactor_pos (ρ h : ℝ) : 0 < discountFactor ρ h := by
  rw [discountFactor_def]; exact Real.exp_pos (-ρ * h)

/-- For `ρ > 0` and `h > 0`, `β = e^{-ρ h} < 1`. -/
theorem discountFactor_lt_one {ρ h : ℝ} (hρ : 0 < ρ) (hh : 0 < h) :
    discountFactor ρ h < 1 := by
  rw [discountFactor_def, Real.exp_lt_one_iff]; nlinarith

/-- For `ρ ≥ 0` and `h ≥ 0`, `β = e^{-ρ h} ≤ 1`. -/
theorem discountFactor_le_one {ρ h : ℝ} (hρ : 0 ≤ ρ) (hh : 0 ≤ h) :
    discountFactor ρ h ≤ 1 := by
  rw [discountFactor_def, Real.exp_le_one_iff]; nlinarith

/-- For `k > 0` and `h > 0`, `κ = k h > 0`. -/
theorem loopGain_pos {k h : ℝ} (hk : 0 < k) (hh : 0 < h) : 0 < loopGain k h := by
  rw [loopGain_def]; exact mul_pos hk hh

/-- For `r ≥ 0`, `q ≤ q + r k²`. -/
theorem effectiveCostWeight_ge_stateWeight {q r : ℝ} (hr : 0 ≤ r) (k : ℝ) :
    q ≤ effectiveCostWeight q r k := by
  rw [effectiveCostWeight_def]
  linarith [mul_nonneg hr (sq_nonneg k)]

/-- For `q > 0` and `r ≥ 0`, `q̃ = q + r k² > 0`. -/
theorem effectiveCostWeight_pos {q r : ℝ} (hq : 0 < q) (hr : 0 ≤ r) (k : ℝ) :
    0 < effectiveCostWeight q r k :=
  lt_of_lt_of_le hq (effectiveCostWeight_ge_stateWeight hr k)

/-- For `h ≥ 0` and `s_e ≥ 0`, `ν = h s_e ≥ 0`. -/
theorem explorationIntensity_nonneg {h s_e : ℝ} (hh : 0 ≤ h) (hs : 0 ≤ s_e) :
    0 ≤ explorationIntensity h s_e := by
  rw [explorationIntensity_def]; exact mul_nonneg hh hs

/-- For `h > 0` and `s_e > 0`, `ν = h s_e > 0`. -/
theorem explorationIntensity_pos {h s_e : ℝ} (hh : 0 < h) (hs : 0 < s_e) :
    0 < explorationIntensity h s_e := by
  rw [explorationIntensity_def]; exact mul_pos hh hs

/-- For `s_e ≥ 0`, `Θ > 0`, and `K₀ > 0`, `σ = s_e / (Θ K₀) ≥ 0`. -/
theorem explorationRatio_nonneg {s_e Θ K₀ : ℝ} (hs : 0 ≤ s_e) (hΘ : 0 < Θ) (hK : 0 < K₀) :
    0 ≤ explorationRatio s_e Θ K₀ := by
  rw [explorationRatio_def]; exact div_nonneg hs (le_of_lt (mul_pos hΘ hK))

/-- For `s_e > 0`, `Θ > 0`, and `K₀ > 0`, `σ = s_e / (Θ K₀) > 0`. -/
theorem explorationRatio_pos {s_e Θ K₀ : ℝ} (hs : 0 < s_e) (hΘ : 0 < Θ) (hK : 0 < K₀) :
    0 < explorationRatio s_e Θ K₀ := by
  rw [explorationRatio_def]; exact div_pos hs (mul_pos hΘ hK)

/-- With zero exploration realization (`η = 0`), `linearPolicy k v 0 = deployedPolicy k v`. -/
@[simp]
theorem linearPolicy_zero_noise (k v : ℝ) : linearPolicy k v 0 = deployedPolicy k v := by
  simp [linearPolicy_def, deployedPolicy_def]

/-- The additive policy-class gap `J_ml - J_opt`. -/
def policyClassGap (J_ml J_opt : ℝ) : ℝ := J_ml - J_opt

theorem policyClassGap_def (J_ml J_opt : ℝ) : policyClassGap J_ml J_opt = J_ml - J_opt := by rfl

/-- The relative policy-class gap `(J_ml - J_opt) / J_opt`. -/
noncomputable def relativePolicyClassGap (J_ml J_opt : ℝ) : ℝ := (J_ml - J_opt) / J_opt

theorem relativePolicyClassGap_def (J_ml J_opt : ℝ) :
    relativePolicyClassGap J_ml J_opt = (J_ml - J_opt) / J_opt := by rfl

/-- The additive learning gap `J_eq - J_ml`. -/
def learningGap (J_eq J_ml : ℝ) : ℝ := J_eq - J_ml

theorem learningGap_def (J_eq J_ml : ℝ) : learningGap J_eq J_ml = J_eq - J_ml := by rfl

/-- The relative learning gap `(J_eq - J_ml) / J_ml`. -/
noncomputable def relativeLearningGap (J_eq J_ml : ℝ) : ℝ := (J_eq - J_ml) / J_ml

theorem relativeLearningGap_def (J_eq J_ml : ℝ) :
    relativeLearningGap J_eq J_ml = (J_eq - J_ml) / J_ml := by rfl

/-- Additive decomposition `J_eq - J_opt = (J_ml - J_opt) + (J_eq - J_ml)`. -/
theorem totalExcessCost_decomp (J_eq J_ml J_opt : ℝ) :
    J_eq - J_opt = policyClassGap J_ml J_opt + learningGap J_eq J_ml := by
  simp only [policyClassGap_def, learningGap_def]; ring

/-- Numerical verification of the default-instance policy-class gap (`10.4%`) and learning gap
(`35.0%`) at `J_opt = 0.1989`, `J_ml = 0.2196`, and `J_eq = 0.2964` (`\eqref{eq:refs}`,
Table 2). -/
theorem default_reference_gaps_bounds :
    (104 / 1000 : ℝ) < relativePolicyClassGap (2196 / 10000) (1989 / 10000) ∧
    relativePolicyClassGap (2196 / 10000) (1989 / 10000) < 105 / 1000 ∧
    (349 / 1000 : ℝ) < relativeLearningGap (2964 / 10000) (2196 / 10000) ∧
    relativeLearningGap (2964 / 10000) (2196 / 10000) < 350 / 1000 := by
  rw [relativePolicyClassGap_def, relativeLearningGap_def]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-! ### 3. Lemma 1: Exact one-step sampling reduction under zero-order hold -/

/-- The interval average `z̄_n := h⁻¹ ∫_{n h}^{(n + 1) h} z(t) dt`. -/
noncomputable def intervalAvg (z : ℝ → ℝ) (h : ℝ) (n : ℤ) : ℝ :=
  h⁻¹ * ∫ t in (n : ℝ) * h..((n : ℝ) + 1) * h, z t

theorem intervalAvg_def (z : ℝ → ℝ) (h : ℝ) (n : ℤ) :
    intervalAvg z h n = h⁻¹ * ∫ t in (n : ℝ) * h..((n : ℝ) + 1) * h, z t := by rfl

/-- For `h ≠ 0`, `h * intervalAvg z h n = ∫_{n h}^{(n + 1) h} z(t) dt`. -/
theorem mul_intervalAvg_eq_integral (z : ℝ → ℝ) {h : ℝ} (hh : h ≠ 0) (n : ℤ) :
    h * intervalAvg z h n = ∫ t in (n : ℝ) * h..((n : ℝ) + 1) * h, z t := by
  rw [intervalAvg_def, ← mul_assoc, mul_inv_cancel₀ hh, one_mul]

/-- The interval average of a constant trajectory `t ↦ c` with `h ≠ 0` equals `c`. -/
@[simp]
theorem intervalAvg_const (c : ℝ) {h : ℝ} (hh : h ≠ 0) (n : ℤ) :
    intervalAvg (fun _ ↦ c) h n = c := by
  rw [intervalAvg_def, intervalIntegral.integral_const, smul_eq_mul,
    show ((n : ℝ) + 1) * h - (n : ℝ) * h = h by ring, ← mul_assoc, inv_mul_cancel₀ hh, one_mul]

/-- **Lemma 1 (integral formulation)**:
Under zero-order-hold control `u_n = -k v(n h) + η`, integrating `dv = (z + u) dt` over
`[n h, (n + 1) h]` yields `v((n + 1) h) = (1 - κ) v(n h) + h z̄_n + h η`. -/
theorem exact_one_step_reduction {h : ℝ} (hh : h ≠ 0) (z v : ℝ → ℝ) (k η : ℝ) (n : ℤ)
    (hz : IntervalIntegrable z volume ((n : ℝ) * h) (((n : ℝ) + 1) * h))
    (hv : v (((n : ℝ) + 1) * h) - v ((n : ℝ) * h) =
      ∫ t in (n : ℝ) * h..((n : ℝ) + 1) * h, (z t + linearPolicy k (v ((n : ℝ) * h)) η)) :
    v (((n : ℝ) + 1) * h) =
      (1 - loopGain k h) * v ((n : ℝ) * h) + h * intervalAvg z h n + h * η := by
  have hint :
      (∫ t in (n : ℝ) * h..((n : ℝ) + 1) * h, (z t + linearPolicy k (v ((n : ℝ) * h)) η)) =
        h * intervalAvg z h n + h * linearPolicy k (v ((n : ℝ) * h)) η := by
    rw [intervalIntegral.integral_add hz intervalIntegrable_const,
      ← mul_intervalAvg_eq_integral z hh n, intervalIntegral.integral_const, smul_eq_mul,
      show ((n : ℝ) + 1) * h - (n : ℝ) * h = h by ring]
  rw [hint] at hv
  simp only [loopGain_def, linearPolicy_def] at hv ⊢
  linarith

/-- **Lemma 1 (differential formulation via FTC)**:
If `v'(t) = z(t) + (-k v(n h) + η)` on `uIcc (n h) ((n + 1) h)` and `z` is interval integrable,
then `v((n + 1) h) = (1 - κ) v(n h) + h z̄_n + h η`. -/
theorem exact_one_step_reduction_of_hasDerivAt {h : ℝ} (hh : h ≠ 0) (z v : ℝ → ℝ) (k η : ℝ)
    (n : ℤ)
    (hz : IntervalIntegrable z volume ((n : ℝ) * h) (((n : ℝ) + 1) * h))
    (hv : ∀ t ∈ Set.uIcc ((n : ℝ) * h) (((n : ℝ) + 1) * h),
      HasDerivAt v (z t + linearPolicy k (v ((n : ℝ) * h)) η) t) :
    v (((n : ℝ) + 1) * h) =
      (1 - loopGain k h) * v ((n : ℝ) * h) + h * intervalAvg z h n + h * η :=
  exact_one_step_reduction hh z v k η n hz
    (intervalIntegral.integral_eq_sub_of_hasDerivAt hv (hz.add intervalIntegrable_const)).symm

/-- Deployed (`η = 0`) one-step sampling reduction `v((n + 1) h) = (1 - κ) v(n h) + h z̄_n`. -/
theorem exact_one_step_reduction_deployed {h : ℝ} (hh : h ≠ 0) (z v : ℝ → ℝ) (k : ℝ) (n : ℤ)
    (hz : IntervalIntegrable z volume ((n : ℝ) * h) (((n : ℝ) + 1) * h))
    (hv : v (((n : ℝ) + 1) * h) - v ((n : ℝ) * h) =
      ∫ t in (n : ℝ) * h..((n : ℝ) + 1) * h, (z t + deployedPolicy k (v ((n : ℝ) * h)))) :
    v (((n : ℝ) + 1) * h) =
      (1 - loopGain k h) * v ((n : ℝ) * h) + h * intervalAvg z h n := by
  have hv0 : v (((n : ℝ) + 1) * h) - v ((n : ℝ) * h) =
      ∫ t in (n : ℝ) * h..((n : ℝ) + 1) * h, (z t + linearPolicy k (v ((n : ℝ) * h)) 0) := by
    simpa [linearPolicy_zero_noise] using hv
  linarith [exact_one_step_reduction hh z v k 0 n hz hv0]

/-- Deployed tracking-residual identity `u_n + z̄_n = (v_{n+1} - v_n) / h`. -/
theorem deployed_tracking_residual_eq {h : ℝ} (hh : h ≠ 0) (z v : ℝ → ℝ) (k : ℝ) (n : ℤ)
    (hv : v (((n : ℝ) + 1) * h) =
      (1 - loopGain k h) * v ((n : ℝ) * h) + h * intervalAvg z h n) :
    deployedPolicy k (v ((n : ℝ) * h)) + intervalAvg z h n =
      (v (((n : ℝ) + 1) * h) - v ((n : ℝ) * h)) / h := by
  rw [hv, deployedPolicy_def, loopGain_def]; field_simp [hh]; ring

/-- Squared deployed tracking-residual identity `(u_n + z̄_n)² = (v_{n+1} - v_n)² / h²`. -/
theorem deployed_tracking_residual_sq_eq {h : ℝ} (hh : h ≠ 0) (z v : ℝ → ℝ) (k : ℝ) (n : ℤ)
    (hv : v (((n : ℝ) + 1) * h) =
      (1 - loopGain k h) * v ((n : ℝ) * h) + h * intervalAvg z h n) :
    (deployedPolicy k (v ((n : ℝ) * h)) + intervalAvg z h n) ^ 2 =
      (v (((n : ℝ) + 1) * h) - v ((n : ℝ) * h)) ^ 2 / h ^ 2 := by
  rw [deployed_tracking_residual_eq hh z v k n hv, div_pow]

/-- Sampled autoregressive stability interval: `|1 - κ| < 1 ↔ κ ∈ (0, 2)`. -/
theorem abs_one_sub_loopGain_lt_one_iff {κ : ℝ} :
    |1 - κ| < 1 ↔ κ ∈ Set.Ioo 0 2 := by
  rw [abs_lt, Set.mem_Ioo]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-! ### 4. Lemma 2: Stationary observed mean reversion -/

/-- For square-integrable `v, v'` with integrable `v * v'`, `(v' - v)²` is integrable. -/
theorem integrable_sub_sq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {v v' : Ω → ℝ}
    (hv2 : Integrable (fun ω ↦ (v ω) ^ 2) μ)
    (hv'2 : Integrable (fun ω ↦ (v' ω) ^ 2) μ)
    (hvv' : Integrable (fun ω ↦ v ω * v' ω) μ) :
    Integrable (fun ω ↦ (v' ω - v ω) ^ 2) μ := by
  rw [show (fun ω ↦ (v' ω - v ω) ^ 2) = fun ω ↦ ((v' ω) ^ 2 + (v ω) ^ 2) - 2 * (v ω * v' ω)
    by ext ω; ring]
  exact (hv'2.add hv2).sub (hvv'.const_mul 2)

/-- For square-integrable `v` and integrable `v * v'`, `v * (v' - v)` is integrable. -/
theorem integrable_mul_sub {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {v v' : Ω → ℝ}
    (hv2 : Integrable (fun ω ↦ (v ω) ^ 2) μ)
    (hvv' : Integrable (fun ω ↦ v ω * v' ω) μ) :
    Integrable (fun ω ↦ v ω * (v' ω - v ω)) μ := by
  rw [show (fun ω ↦ v ω * (v' ω - v ω)) = fun ω ↦ v ω * v' ω - (v ω) ^ 2 by ext ω; ring]
  exact hvv'.sub hv2

/-- **Lemma 2 (a) — Observed mean reversion** (distribution-free measure-theoretic form):
Under second-moment stationarity `∫ v'² dμ = ∫ v² dμ`,
`∫ v (v' - v) dμ = -(1 / 2) ∫ (v' - v)² dμ`. -/
theorem integral_mul_sub_eq_neg_half_integral_sub_sq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {v v' : Ω → ℝ}
    (hv2 : Integrable (fun ω ↦ (v ω) ^ 2) μ)
    (hv'2 : Integrable (fun ω ↦ (v' ω) ^ 2) μ)
    (hvv' : Integrable (fun ω ↦ v ω * v' ω) μ)
    (hstat : (∫ ω, (v' ω) ^ 2 ∂μ) = ∫ ω, (v ω) ^ 2 ∂μ) :
    (∫ ω, v ω * (v' ω - v ω) ∂μ) = -(1 / 2 : ℝ) * ∫ ω, (v' ω - v ω) ^ 2 ∂μ := by
  have hint1 : (∫ ω, v ω * (v' ω - v ω) ∂μ) = (∫ ω, v ω * v' ω ∂μ) - ∫ ω, (v ω) ^ 2 ∂μ := by
    rw [show (fun ω ↦ v ω * (v' ω - v ω)) = fun ω ↦ v ω * v' ω - (v ω) ^ 2 by ext ω; ring,
      integral_sub hvv' hv2]
  have hint2 : (∫ ω, (v' ω - v ω) ^ 2 ∂μ) =
      ((∫ ω, (v' ω) ^ 2 ∂μ) + ∫ ω, (v ω) ^ 2 ∂μ) - 2 * ∫ ω, v ω * v' ω ∂μ := by
    have hsum : Integrable (fun ω ↦ (v' ω) ^ 2 + (v ω) ^ 2) μ := hv'2.add hv2
    rw [show (fun ω ↦ (v' ω - v ω) ^ 2) = fun ω ↦ ((v' ω) ^ 2 + (v ω) ^ 2) - 2 * (v ω * v' ω)
      by ext ω; ring, integral_sub hsum (hvv'.const_mul 2), integral_add hv'2 hv2,
      integral_const_mul]
  linarith

/-- Under `∫ v'² dμ = ∫ v² dμ`, `∫ v² dμ - ∫ v v' dμ = (1 / 2) ∫ (v' - v)² dμ`. -/
theorem secondMoment_sub_crossMoment_eq_half_integral_sub_sq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {v v' : Ω → ℝ}
    (hv2 : Integrable (fun ω ↦ (v ω) ^ 2) μ)
    (hv'2 : Integrable (fun ω ↦ (v' ω) ^ 2) μ)
    (hvv' : Integrable (fun ω ↦ v ω * v' ω) μ)
    (hstat : (∫ ω, (v' ω) ^ 2 ∂μ) = ∫ ω, (v ω) ^ 2 ∂μ) :
    (∫ ω, (v ω) ^ 2 ∂μ) - (∫ ω, v ω * v' ω ∂μ) =
      (1 / 2 : ℝ) * ∫ ω, (v' ω - v ω) ^ 2 ∂μ := by
  have hint1 : (∫ ω, v ω * (v' ω - v ω) ∂μ) = (∫ ω, v ω * v' ω ∂μ) - ∫ ω, (v ω) ^ 2 ∂μ := by
    rw [show (fun ω ↦ v ω * (v' ω - v ω)) = fun ω ↦ v ω * v' ω - (v ω) ^ 2 by ext ω; ring,
      integral_sub hvv' hv2]
  linarith [integral_mul_sub_eq_neg_half_integral_sub_sq μ hv2 hv'2 hvv' hstat]

/-- Under second-moment stationarity `∫ v'² dμ = ∫ v² dμ`, `∫ v v' dμ ≤ ∫ v² dμ`. -/
theorem crossMoment_le_secondMoment {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {v v' : Ω → ℝ}
    (hv2 : Integrable (fun ω ↦ (v ω) ^ 2) μ)
    (hv'2 : Integrable (fun ω ↦ (v' ω) ^ 2) μ)
    (hvv' : Integrable (fun ω ↦ v ω * v' ω) μ)
    (hstat : (∫ ω, (v' ω) ^ 2 ∂μ) = ∫ ω, (v ω) ^ 2 ∂μ) :
    (∫ ω, v ω * v' ω ∂μ) ≤ ∫ ω, (v ω) ^ 2 ∂μ := by
  have hdiff := secondMoment_sub_crossMoment_eq_half_integral_sub_sq μ hv2 hv'2 hvv' hstat
  have hnonneg : 0 ≤ ∫ ω, (v' ω - v ω) ^ 2 ∂μ := integral_nonneg fun ω ↦ sq_nonneg _
  linarith

/-- The closed-form right-hand side `(ν h / 2) * (1 - κ / 2)⁻¹` of `\eqref{eq:unitroot}`. -/
noncomputable def meanReversionRHS (ν h κ : ℝ) : ℝ :=
  (ν * h / 2) * (1 - κ / 2)⁻¹

theorem meanReversionRHS_def (ν h κ : ℝ) :
    meanReversionRHS ν h κ = (ν * h / 2) * (1 - κ / 2)⁻¹ := by rfl

/-- Algebraic simplification of `meanReversionRHS ν h κ` to `ν * h / (2 - κ)`. -/
theorem meanReversionRHS_eq_div (ν h κ : ℝ) :
    meanReversionRHS ν h κ = ν * h / (2 - κ) := by
  rw [meanReversionRHS_def, show (1 - κ / 2 : ℝ) = (2 - κ) / 2 by ring, inv_div]; ring

/-- Evaluated at `ν = h s_e`, `meanReversionRHS (h s_e) h κ = h² s_e / (2 - κ)`. -/
theorem meanReversionRHS_explorationIntensity (h s_e κ : ℝ) :
    meanReversionRHS (explorationIntensity h s_e) h κ = h ^ 2 * s_e / (2 - κ) := by
  rw [meanReversionRHS_eq_div, explorationIntensity_def]; ring

/-- For `ν > 0`, `h > 0`, and `κ < 2`, `0 < meanReversionRHS ν h κ`. -/
theorem meanReversionRHS_pos {ν h κ : ℝ} (hν : 0 < ν) (hh : 0 < h) (hκ : κ < 2) :
    0 < meanReversionRHS ν h κ := by
  rw [meanReversionRHS_eq_div]
  exact div_pos (mul_pos hν hh) (by linarith)

/-- For `ν ≥ 0`, `h ≥ 0`, and `κ < 2`, `0 ≤ meanReversionRHS ν h κ`. -/
theorem meanReversionRHS_nonneg {ν h κ : ℝ} (hν : 0 ≤ ν) (hh : 0 ≤ h) (hκ : κ < 2) :
    0 ≤ meanReversionRHS ν h κ := by
  rw [meanReversionRHS_eq_div]
  exact div_nonneg (mul_nonneg hν hh) (by linarith)

/-- Exact algebraic second-moment balance for the sampled linear recursion. -/
theorem stationary_recursion_mean_reversion_decomp {m₂ x cov_vz cov_zz h s_e κ : ℝ}
    (hx : x = (1 - κ) * m₂ + h * cov_vz)
    (hm₂ : m₂ = (1 - κ) ^ 2 * m₂ + 2 * (1 - κ) * h * cov_vz + h ^ 2 * cov_zz + h ^ 2 * s_e)
    (hκ : κ ≠ 2) :
    m₂ - x =
      meanReversionRHS (explorationIntensity h s_e) h κ +
        h / (2 - κ) * (h * cov_zz - κ * cov_vz) := by
  rw [meanReversionRHS_explorationIntensity]
  have h2 : (2 - κ : ℝ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hκ)
  have hkey : (2 - κ) * (m₂ - x) = h ^ 2 * s_e + h * (h * cov_zz - κ * cov_vz) := by
    linear_combination hm₂ + (κ - 2) * hx
  apply mul_left_cancel₀ h2
  calc
    (2 - κ) * (m₂ - x) = h ^ 2 * s_e + h * (h * cov_zz - κ * cov_vz) := hkey
    _ = (2 - κ) * (h ^ 2 * s_e / (2 - κ) + h / (2 - κ) * (h * cov_zz - κ * cov_vz)) := by
      field_simp [h2]

/-- **Lemma 2 (b) — Algebraic evaluation** under covariance balance `κ * cov_vz = h * cov_zz`:
`m₂ - x = (ν h / 2) (1 - κ / 2)⁻¹`. -/
theorem stationary_recursion_mean_reversion_eq_unitroot {m₂ x cov_vz cov_zz h s_e κ : ℝ}
    (hx : x = (1 - κ) * m₂ + h * cov_vz)
    (hm₂ : m₂ = (1 - κ) ^ 2 * m₂ + 2 * (1 - κ) * h * cov_vz + h ^ 2 * cov_zz + h ^ 2 * s_e)
    (hbal : κ * cov_vz = h * cov_zz)
    (hκ : κ ≠ 2) :
    m₂ - x = meanReversionRHS (explorationIntensity h s_e) h κ := by
  rw [stationary_recursion_mean_reversion_decomp hx hm₂ hκ,
    show h * cov_zz - κ * cov_vz = 0 by linarith, mul_zero, add_zero]

/-- **Lemma 2 (b) — Measure-theoretic `L²` random-variable derivation**:
Given random variables `v, v', zbar, η : Ω → ℝ` on `(Ω, μ)` satisfying
`v' = (1 - κ) v + h zbar + h η`, `∫ v'² = ∫ v²`, `∫ v η = 0`, and `∫ zbar η = 0`, the cross-moment
`x = ∫ v v'` and variance `m₂ = ∫ v²` satisfy
`∫ v² - ∫ v v' = (ν h / 2)(1 - κ / 2)⁻¹ + (h / (2 - κ)) (h ∫ zbar² - κ ∫ v zbar)`. -/
theorem stationary_recursion_integral_mean_reversion_decomp {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {v v' zbar η : Ω → ℝ} {h κ : ℝ}
    (hv2 : Integrable (fun ω ↦ (v ω) ^ 2) μ)
    (hz2 : Integrable (fun ω ↦ (zbar ω) ^ 2) μ)
    (hη2 : Integrable (fun ω ↦ (η ω) ^ 2) μ)
    (hvz : Integrable (fun ω ↦ v ω * zbar ω) μ)
    (hvη : Integrable (fun ω ↦ v ω * η ω) μ)
    (hzη : Integrable (fun ω ↦ zbar ω * η ω) μ)
    (hrec : ∀ ω, v' ω = (1 - κ) * v ω + h * zbar ω + h * η ω)
    (hstat : (∫ ω, (v' ω) ^ 2 ∂μ) = ∫ ω, (v ω) ^ 2 ∂μ)
    (horth_vη : (∫ ω, v ω * η ω ∂μ) = 0)
    (horth_zη : (∫ ω, zbar ω * η ω ∂μ) = 0)
    (hκ : κ ≠ 2) :
    (∫ ω, (v ω) ^ 2 ∂μ) - (∫ ω, v ω * v' ω ∂μ) =
      meanReversionRHS (explorationIntensity h (∫ ω, (η ω) ^ 2 ∂μ)) h κ +
        h / (2 - κ) * (h * (∫ ω, (zbar ω) ^ 2 ∂μ) - κ * (∫ ω, v ω * zbar ω ∂μ)) := by
  have hx : (∫ ω, v ω * v' ω ∂μ) =
      (1 - κ) * (∫ ω, (v ω) ^ 2 ∂μ) + h * (∫ ω, v ω * zbar ω ∂μ) := by
    have hfun : (fun ω ↦ v ω * v' ω) =
        fun ω ↦ ((1 - κ) * (v ω) ^ 2 + h * (v ω * zbar ω)) + h * (v ω * η ω) := by
      ext ω; rw [hrec ω]; ring
    have hi1 : Integrable (fun ω ↦ (1 - κ) * (v ω) ^ 2 + h * (v ω * zbar ω)) μ :=
      (hv2.const_mul _).add (hvz.const_mul _)
    rw [hfun, integral_add hi1 (hvη.const_mul _),
      integral_add (hv2.const_mul _) (hvz.const_mul _), integral_const_mul, integral_const_mul,
      integral_const_mul, horth_vη]
    ring
  have hm₂ : (∫ ω, (v ω) ^ 2 ∂μ) =
      (1 - κ) ^ 2 * (∫ ω, (v ω) ^ 2 ∂μ) + 2 * (1 - κ) * h * (∫ ω, v ω * zbar ω ∂μ) +
        h ^ 2 * (∫ ω, (zbar ω) ^ 2 ∂μ) + h ^ 2 * (∫ ω, (η ω) ^ 2 ∂μ) := by
    have hfun : (fun ω ↦ (v' ω) ^ 2) = fun ω ↦
        ((((1 - κ) ^ 2 * (v ω) ^ 2 + 2 * (1 - κ) * h * (v ω * zbar ω)) +
          h ^ 2 * (zbar ω) ^ 2) + h ^ 2 * (η ω) ^ 2) +
          (2 * (1 - κ) * h * (v ω * η ω) + 2 * h ^ 2 * (zbar ω * η ω)) := by
      ext ω; rw [hrec ω]; ring
    have ha1 : Integrable (fun ω ↦ (1 - κ) ^ 2 * (v ω) ^ 2 +
        2 * (1 - κ) * h * (v ω * zbar ω)) μ := (hv2.const_mul _).add (hvz.const_mul _)
    have ha2 : Integrable (fun ω ↦ ((1 - κ) ^ 2 * (v ω) ^ 2 +
        2 * (1 - κ) * h * (v ω * zbar ω)) + h ^ 2 * (zbar ω) ^ 2) μ := ha1.add (hz2.const_mul _)
    have ha3 : Integrable (fun ω ↦ (((1 - κ) ^ 2 * (v ω) ^ 2 +
        2 * (1 - κ) * h * (v ω * zbar ω)) + h ^ 2 * (zbar ω) ^ 2) + h ^ 2 * (η ω) ^ 2) μ :=
      ha2.add (hη2.const_mul _)
    have hb : Integrable (fun ω ↦ 2 * (1 - κ) * h * (v ω * η ω) +
        2 * h ^ 2 * (zbar ω * η ω)) μ := (hvη.const_mul _).add (hzη.const_mul _)
    refine hstat.symm.trans ?_
    rw [hfun, integral_add ha3 hb, integral_add ha2 (hη2.const_mul _),
      integral_add ha1 (hz2.const_mul _), integral_add (hv2.const_mul _) (hvz.const_mul _),
      integral_add (hvη.const_mul _) (hzη.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul, horth_vη, horth_zη]
    ring
  exact stationary_recursion_mean_reversion_decomp hx hm₂ hκ

/-- **Lemma 2 (b) — Measure-theoretic evaluation** under covariance balance
`κ ∫ v zbar = h ∫ zbar²`: `∫ v² - ∫ v v' = (ν h / 2)(1 - κ / 2)⁻¹`. -/
theorem stationary_recursion_integral_mean_reversion_eq_unitroot {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {v v' zbar η : Ω → ℝ} {h κ : ℝ}
    (hv2 : Integrable (fun ω ↦ (v ω) ^ 2) μ)
    (hz2 : Integrable (fun ω ↦ (zbar ω) ^ 2) μ)
    (hη2 : Integrable (fun ω ↦ (η ω) ^ 2) μ)
    (hvz : Integrable (fun ω ↦ v ω * zbar ω) μ)
    (hvη : Integrable (fun ω ↦ v ω * η ω) μ)
    (hzη : Integrable (fun ω ↦ zbar ω * η ω) μ)
    (hrec : ∀ ω, v' ω = (1 - κ) * v ω + h * zbar ω + h * η ω)
    (hstat : (∫ ω, (v' ω) ^ 2 ∂μ) = ∫ ω, (v ω) ^ 2 ∂μ)
    (horth_vη : (∫ ω, v ω * η ω ∂μ) = 0)
    (horth_zη : (∫ ω, zbar ω * η ω ∂μ) = 0)
    (hbal : κ * (∫ ω, v ω * zbar ω ∂μ) = h * (∫ ω, (zbar ω) ^ 2 ∂μ))
    (hκ : κ ≠ 2) :
    (∫ ω, (v ω) ^ 2 ∂μ) - (∫ ω, v ω * v' ω ∂μ) =
      meanReversionRHS (explorationIntensity h (∫ ω, (η ω) ^ 2 ∂μ)) h κ := by
  rw [stationary_recursion_integral_mean_reversion_decomp μ hv2 hz2 hη2 hvz hvη hzη hrec hstat
    horth_vη horth_zη hκ,
    show h * (∫ ω, (zbar ω) ^ 2 ∂μ) - κ * (∫ ω, v ω * zbar ω ∂μ) = 0 by linarith,
    mul_zero, add_zero]

/-- Continuous-time stationary observed mean-reversion balance
`2 (cov_vz - k cov_vv) + s_e = 0 ↔ k cov_vv - cov_vz = s_e / 2`. -/
theorem continuous_time_mean_reversion_balance_iff (cov_vv cov_vz k s_e : ℝ) :
    2 * (cov_vz - k * cov_vv) + s_e = 0 ↔ k * cov_vv - cov_vz = s_e / 2 :=
  ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-! ### 5. Centered Jointly Gaussian Isserlis Moment Identities -/

section GaussianIsserlis

private lemma integrable_prod_hasLaw_mvGaussian_zero {Ω ι α : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Fintype ι] [DecidableEq ι] {X : ι → Ω → ℝ} {S : Matrix ι ι ℝ}
    (hX : HasLaw (fun ω ↦ toLp 2 (fun i ↦ X i ω)) (multivariateGaussian 0 S) P)
    (s : Finset α) (idx : α → ι) :
    Integrable (fun ω ↦ ∏ u ∈ s, X (idx u) ω) P := by
  have hint : Integrable (fun x : EuclideanSpace ℝ ι ↦ ∏ u ∈ s, x (idx u))
      (multivariateGaussian 0 S) := by
    simpa [EuclideanSpace.coe_proj] using
      IsGaussian.integrable_prod_clm (multivariateGaussian 0 S) s
        (fun u ↦ EuclideanSpace.proj (idx u)) (fun _ ↦ (0 : ℝ))
  exact hX.integrable_comp hint

private lemma integral_eval_mvGaussian_zero_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i : ι) :
    (∫ x : EuclideanSpace ℝ ι, x i ∂multivariateGaussian 0 S) = 0 := by
  have hmp := measurePreserving_eval_multivariateGaussian
    (μ := (0 : EuclideanSpace ℝ ι)) hS (i := i)
  calc
    (∫ x : EuclideanSpace ℝ ι, x i ∂multivariateGaussian 0 S)
      = ∫ y : ℝ, y ∂((multivariateGaussian 0 S).map (fun x : EuclideanSpace ℝ ι ↦ x i)) := by
          rw [integral_map (by fun_prop) (by fun_prop)]
    _ = ∫ y : ℝ, y ∂gaussianReal ((0 : EuclideanSpace ℝ ι) i) (S i i).toNNReal := by
          rw [hmp.map_eq]
    _ = (0 : EuclideanSpace ℝ ι) i := integral_id_gaussianReal
    _ = 0 := rfl

/-- Integrability of a single coordinate of a centered jointly Gaussian family. -/
theorem gaussian_integrable_coord {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype ι] [DecidableEq ι] {X : ι → Ω → ℝ} {S : Matrix ι ι ℝ}
    (hX : HasLaw (fun ω ↦ toLp 2 (fun i ↦ X i ω)) (multivariateGaussian 0 S) P) (i : ι) :
    Integrable (X i) P := by
  simpa using integrable_prod_hasLaw_mvGaussian_zero hX
    (Finset.univ : Finset (Fin 1)) (fun _ ↦ i)

/-- Integrability of any binary product `X i * X j` of a centered jointly Gaussian family. -/
theorem gaussian_integrable_mul {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype ι] [DecidableEq ι] {X : ι → Ω → ℝ} {S : Matrix ι ι ℝ}
    (hX : HasLaw (fun ω ↦ toLp 2 (fun i ↦ X i ω)) (multivariateGaussian 0 S) P) (i j : ι) :
    Integrable (fun ω ↦ X i ω * X j ω) P := by
  simpa [Fin.prod_univ_two] using integrable_prod_hasLaw_mvGaussian_zero hX
    (Finset.univ : Finset (Fin 2)) ![i, j]

/-- Integrability of the square `(X i)²` of a coordinate of a centered jointly Gaussian family. -/
theorem gaussian_integrable_sq {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype ι] [DecidableEq ι] {X : ι → Ω → ℝ} {S : Matrix ι ι ℝ}
    (hX : HasLaw (fun ω ↦ toLp 2 (fun i ↦ X i ω)) (multivariateGaussian 0 S) P) (i : ι) :
    Integrable (fun ω ↦ (X i ω) ^ 2) P := by
  simpa [sq] using gaussian_integrable_mul hX i i

/-- Integrability of any triple product `X a * X b * X c` of a centered jointly Gaussian family. -/
theorem gaussian_integrable_mul_three {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype ι] [DecidableEq ι] {X : ι → Ω → ℝ} {S : Matrix ι ι ℝ}
    (hX : HasLaw (fun ω ↦ toLp 2 (fun i ↦ X i ω)) (multivariateGaussian 0 S) P) (a b c : ι) :
    Integrable (fun ω ↦ X a ω * X b ω * X c ω) P := by
  simpa [Fin.prod_univ_three, mul_assoc] using integrable_prod_hasLaw_mvGaussian_zero hX
    (Finset.univ : Finset (Fin 3)) ![a, b, c]

/-- Integrability of any quadruple product `X a * X b * X c * X d` of a centered jointly Gaussian
family. -/
theorem gaussian_integrable_mul_four {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype ι] [DecidableEq ι] {X : ι → Ω → ℝ} {S : Matrix ι ι ℝ}
    (hX : HasLaw (fun ω ↦ toLp 2 (fun i ↦ X i ω)) (multivariateGaussian 0 S) P) (a b c d : ι) :
    Integrable (fun ω ↦ X a ω * X b ω * X c ω * X d ω) P := by
  simpa [Fin.prod_univ_four, mul_assoc] using integrable_prod_hasLaw_mvGaussian_zero hX
    (Finset.univ : Finset (Fin 4)) ![a, b, c, d]

/-- Every coordinate of a centered jointly Gaussian family has expectation zero: `∫ X i ∂P = 0`. -/
theorem gaussian_integral_eq_zero {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype ι] [DecidableEq ι] {X : ι → Ω → ℝ} {S : Matrix ι ι ℝ}
    (hX : HasLaw (fun ω ↦ toLp 2 (fun i ↦ X i ω)) (multivariateGaussian 0 S) P)
    (hS : S.PosSemidef) (i : ι) :
    (∫ ω, X i ω ∂P) = 0 := by
  have hmeas : AEStronglyMeasurable (fun x : EuclideanSpace ℝ ι ↦ x i)
      (multivariateGaussian 0 S) := by fun_prop
  calc
    (∫ ω, X i ω ∂P)
      = ∫ x : EuclideanSpace ℝ ι, x i ∂multivariateGaussian 0 S := hX.integral_comp hmeas
    _ = 0 := integral_eval_mvGaussian_zero_eq_zero hS i

/-- Second cross-moment of a centered jointly Gaussian family: `∫ X i * X j ∂P = S i j`. -/
theorem gaussian_integral_mul_eq {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype ι] [DecidableEq ι] {X : ι → Ω → ℝ} {S : Matrix ι ι ℝ}
    (hX : HasLaw (fun ω ↦ toLp 2 (fun i ↦ X i ω)) (multivariateGaussian 0 S) P)
    (hS : S.PosSemidef) (i j : ι) :
    (∫ ω, X i ω * X j ω ∂P) = S i j := by
  have hmem : ∀ k : ι, MemLp (fun x : EuclideanSpace ℝ ι ↦ x k) 2 (multivariateGaussian 0 S) :=
    fun k ↦ (memLp_two_iff_integrable_sq (by fun_prop)).mpr (by
      simpa [Fin.prod_univ_two, sq, EuclideanSpace.coe_proj] using
        IsGaussian.integrable_prod_clm (multivariateGaussian 0 S) (Finset.univ : Finset (Fin 2))
          (fun _ ↦ EuclideanSpace.proj k) (fun _ ↦ (0 : ℝ)))
  have hcov :
      cov[fun x : EuclideanSpace ℝ ι ↦ x i, fun x : EuclideanSpace ℝ ι ↦ x j;
        multivariateGaussian 0 S] = S i j :=
    covariance_eval_multivariateGaussian hS i j
  rw [covariance_eq_sub (hmem i) (hmem j),
    TauCeti.Probability.integral_eval_multivariateGaussian,
    TauCeti.Probability.integral_eval_multivariateGaussian] at hcov
  have hmeas : AEStronglyMeasurable (fun x : EuclideanSpace ℝ ι ↦ x i * x j)
      (multivariateGaussian 0 S) := by fun_prop
  calc
    (∫ ω, X i ω * X j ω ∂P)
      = ∫ x : EuclideanSpace ℝ ι, x i * x j ∂multivariateGaussian 0 S :=
          hX.integral_comp hmeas
    _ = S i j := by simpa using hcov

/-- Variance / second moment of a coordinate of a centered jointly Gaussian family:
`∫ (X i)² ∂P = S i i`. -/
theorem gaussian_integral_sq_eq {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype ι] [DecidableEq ι] {X : ι → Ω → ℝ} {S : Matrix ι ι ℝ}
    (hX : HasLaw (fun ω ↦ toLp 2 (fun i ↦ X i ω)) (multivariateGaussian 0 S) P)
    (hS : S.PosSemidef) (i : ι) :
    (∫ ω, (X i ω) ^ 2 ∂P) = S i i := by
  simpa [sq] using gaussian_integral_mul_eq hX hS i i

/-- Every triple product of a centered jointly Gaussian family has expectation zero:
`∫ X a * X b * X c ∂P = 0`. -/
theorem gaussian_integral_mul_three_eq_zero {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype ι] [DecidableEq ι] {X : ι → Ω → ℝ} {S : Matrix ι ι ℝ}
    (hX : HasLaw (fun ω ↦ toLp 2 (fun i ↦ X i ω)) (multivariateGaussian 0 S) P)
    (hS : S.PosSemidef) (a b c : ι) :
    (∫ ω, X a ω * X b ω * X c ω ∂P) = 0 := by
  have hodd := IsGaussian.integral_prod_sub_dual_eq_zero_of_odd
    (multivariateGaussian 0 S) (Finset.univ : Finset (Fin 3))
    (fun k ↦ EuclideanSpace.proj (![a, b, c] k)) (by decide)
  have hmean : ∀ k : ι,
      (multivariateGaussian 0 S)[EuclideanSpace.proj (𝕜 := ℝ) k] = 0 := by
    intro k
    change (∫ x : EuclideanSpace ℝ ι, (EuclideanSpace.proj (𝕜 := ℝ) k) x
      ∂multivariateGaussian 0 S) = 0
    simp_rw [EuclideanSpace.coe_proj]
    exact integral_eval_mvGaussian_zero_eq_zero hS k
  have hmeas : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ ι ↦ x a * x b * x c) (multivariateGaussian 0 S) := by fun_prop
  calc
    (∫ ω, X a ω * X b ω * X c ω ∂P)
      = ∫ x : EuclideanSpace ℝ ι, x a * x b * x c ∂multivariateGaussian 0 S :=
          hX.integral_comp hmeas
    _ = 0 := by
        simpa [Fin.prod_univ_three, mul_assoc, EuclideanSpace.coe_proj, hmean] using hodd

/-- **Four-factor Isserlis theorem**: for a centered jointly Gaussian family `X` with covariance
matrix `S` (`S.PosSemidef`),
`∫ X a * X b * X c * X d ∂P = S a b * S c d + S a c * S b d + S a d * S b c`. -/
theorem gaussian_integral_mul_four_eq {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype ι] [DecidableEq ι] {X : ι → Ω → ℝ} {S : Matrix ι ι ℝ}
    (hX : HasLaw (fun ω ↦ toLp 2 (fun i ↦ X i ω)) (multivariateGaussian 0 S) P)
    (hS : S.PosSemidef) (a b c d : ι) :
    (∫ ω, X a ω * X b ω * X c ω * X d ω ∂P) =
      S a b * S c d + S a c * S b d + S a d * S b c := by
  simpa using hX.integral_mul_mul_mul_sub_multivariateGaussian hS a b c d

/-- Fourth moment of a centered Gaussian coordinate: `∫ (X i)⁴ ∂P = 3 * (S i i)²`. -/
theorem gaussian_integral_pow_four_eq {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype ι] [DecidableEq ι] {X : ι → Ω → ℝ} {S : Matrix ι ι ℝ}
    (hX : HasLaw (fun ω ↦ toLp 2 (fun i ↦ X i ω)) (multivariateGaussian 0 S) P)
    (hS : S.PosSemidef) (i : ι) :
    (∫ ω, (X i ω) ^ 4 ∂P) = 3 * (S i i) ^ 2 := by
  rw [show (fun ω ↦ (X i ω) ^ 4) = fun ω ↦ X i ω * X i ω * X i ω * X i ω by ext ω; ring,
    gaussian_integral_mul_four_eq hX hS i i i i]
  ring

/-- Cross fourth moment of two coordinates of a centered jointly Gaussian family:
`∫ (X i)² * (X j)² ∂P = S i i * S j j + 2 * (S i j)²`. -/
theorem gaussian_integral_sq_mul_sq_eq {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype ι] [DecidableEq ι] {X : ι → Ω → ℝ} {S : Matrix ι ι ℝ}
    (hX : HasLaw (fun ω ↦ toLp 2 (fun i ↦ X i ω)) (multivariateGaussian 0 S) P)
    (hS : S.PosSemidef) (i j : ι) :
    (∫ ω, (X i ω) ^ 2 * (X j ω) ^ 2 ∂P) = S i i * S j j + 2 * (S i j) ^ 2 := by
  rw [show (fun ω ↦ (X i ω) ^ 2 * (X j ω) ^ 2) = fun ω ↦ X i ω * X i ω * X j ω * X j ω
    by ext ω; ring, gaussian_integral_mul_four_eq hX hS i i j j]
  ring

/-- Squared-coordinate covariance identity for a centered jointly Gaussian family:
`∫ ((X i)² - S i i) * ((X j)² - S j j) ∂P = 2 * (S i j)²`. -/
theorem gaussian_cov_sq_eq_two_mul_sq {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype ι] [DecidableEq ι] {X : ι → Ω → ℝ} {S : Matrix ι ι ℝ}
    (hX : HasLaw (fun ω ↦ toLp 2 (fun i ↦ X i ω)) (multivariateGaussian 0 S) P)
    (hS : S.PosSemidef) (i j : ι) :
    (∫ ω, ((X i ω) ^ 2 - S i i) * ((X j ω) ^ 2 - S j j) ∂P) = 2 * (S i j) ^ 2 := by
  have hfun : (fun ω ↦ ((X i ω) ^ 2 - S i i) * ((X j ω) ^ 2 - S j j)) =
      fun ω ↦ (((X i ω) ^ 2 * (X j ω) ^ 2 - S j j * (X i ω) ^ 2) - S i i * (X j ω) ^ 2) +
        S i i * S j j := by
    ext ω; ring
  have h4 : Integrable (fun ω ↦ (X i ω) ^ 2 * (X j ω) ^ 2) P := by
    rw [show (fun ω ↦ (X i ω) ^ 2 * (X j ω) ^ 2) = fun ω ↦ X i ω * X i ω * X j ω * X j ω
      by ext ω; ring]
    exact gaussian_integrable_mul_four hX i i j j
  have hs1 : Integrable (fun ω ↦ (X i ω) ^ 2 * (X j ω) ^ 2 - S j j * (X i ω) ^ 2) P :=
    h4.sub ((gaussian_integrable_sq hX i).const_mul _)
  have hs2 : Integrable
      (fun ω ↦ ((X i ω) ^ 2 * (X j ω) ^ 2 - S j j * (X i ω) ^ 2) - S i i * (X j ω) ^ 2) P :=
    hs1.sub ((gaussian_integrable_sq hX j).const_mul _)
  rw [hfun, integral_add hs2 (integrable_const _),
    integral_sub hs1 ((gaussian_integrable_sq hX j).const_mul _),
    integral_sub h4 ((gaussian_integrable_sq hX i).const_mul _),
    integral_const_mul, integral_const_mul, integral_const, smul_eq_mul,
    gaussian_integral_sq_mul_sq_eq hX hS i j, gaussian_integral_sq_eq hX hS i,
    gaussian_integral_sq_eq hX hS j]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_mul]
  ring

end GaussianIsserlis

end Papers.arxiv_2608_07228

end
