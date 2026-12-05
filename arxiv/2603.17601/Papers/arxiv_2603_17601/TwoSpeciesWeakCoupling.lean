module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rebecca M. Crossley, Carles Falcó, Ruth E.
   Baker, "An Optimal Control Approach to Nonlinear Wave Speed Selection in Reaction-Diffusion
   Equations", arXiv:2603.17601 (v1), https://arxiv.org/abs/2603.17601v1, DOI:
   https://doi.org/10.1137/26m186345x. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_17601.VariationalPrinciple

import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Two-Species Weak-Coupling Optimality System and Leading-Order Variational Principle

This module formalizes the general two-species framework of Section 4 (`\label{sec:MS}`, lines
656–714 and `\label{eq:N_vp}`–`\label{eq:N}`, lines 742–750) of `arXiv:2603.17601v1`
(`main.tex`) under standard Lean axioms. A primary motile population
`ρ₁` with state-dependent diffusivity `D(ρ₁, ρ₂)` and reaction rate `f(ρ₁, ρ₂)` degrades a
non-motile secondary field `ρ₂` via mass-action kinetics `g(ρ₁, ρ₂) = -κ * ρ₁ * ρ₂` with ahead-of-
front density `ρ₂(+∞) = ν`.

## Main declarations

- `degradationReaction`, `degradationSecondaryProfile`, `degradationSecondaryProfile_zero`,
  `hasDerivAt_degradationSecondaryProfile`, `eq_degradationSecondaryProfile_of_ode`,
  `degradationSecondaryProfile_nonneg`, `degradationSecondaryProfile_le`,
  `antitoneOn_degradationSecondaryProfile`, `tendsto_degradationSecondaryProfile_one_zero`,
  `weakCouplingParam`: mass-action degradation kinetics `g(ρ₁, ρ₂) = -κ ρ₁ ρ₂`, exact phase-plane
  secondary profile `u₂(u₁) = ν exp(-(κ / c) ∫_0^{u₁} (q / v q) dq)` and its ODE uniqueness,
  uniform `0 ≤ u₂(u₁) ≤ ν` bound, monotonicity, vanishing limit at `u₁ = 1⁻`, and weak-coupling
  parameter `ε = κ * ν / c`.
- `IsTwoSpeciesOptimalitySystem`, `twoSpecies_cubic_iff_deriv_waveHamiltonian`,
  `twoSpecies_costate_rhs_eq_neg_gradient_waveHamiltonian`, `hasDerivAt_mul_adjoint`,
  `mul_adjoint_eq_neg_integral`, `mul_adjoint_ne_printed_varphi_integral`,
  `not_forall_mul_adjoint_eq_printed_varphi_integral`: two-species Pontryagin stationarity, state,
  and costate ODEs, specialization from `OptimalControl.lean`, exact cancellation of the `(κ / c)`
  term in `d/du₁ (u₂ ω)`, repaired integral representation of `u₂(u₁) ω(u₁)` with `ϕ D v²`, and
  refutation of the unnumbered `\varphi D v²` display typo on line 694.
- `twoSpeciesOptimalSlope`, `mul_optimalSlope_sq_sub_eq_zero`, `twoSpeciesSpeedBoundQuotient`,
  `twoSpeciesSpeedBoundQuotient_eq_scalarSpeedBoundQuotient`,
  `twoSpeciesSpeedBoundQuotient_le_half_sq_speed`,
  `twoSpeciesSpeedBoundQuotient_attainingTestFunction_eq_half_sq_speed`,
  `twoSpeciesBetaNumerator`, `twoSpeciesBetaFunctional`,
  `twoSpeciesBetaFunctional_eq_betaVariationalFunctional`,
  `sSup_twoSpeciesBetaFunctional_le_half_sq_speed`,
  `sSup_twoSpeciesBetaFunctional_le_half_sq_speed_of_flux_bound`,
  `leadingOrder_secondary_ode_powerRatioTest_eq`: leading-order optimizer `v*`, two-species
  Rayleigh quotient and Beta functionals `M(β)`, `G(β)`, wave-speed lower bounds, and closed
  leading-order secondary state ODE for the power-ratio test family.

## Source correspondence

- `\label{sec:MS}`, and `ε = κ ν / c` (lines 656–670):
  `degradationReaction`, `degradationSecondaryProfile`, `hasDerivAt_degradationSecondaryProfile`,
  `eq_degradationSecondaryProfile_of_ode`, `degradationSecondaryProfile_le`,
  `tendsto_degradationSecondaryProfile_one_zero`, `weakCouplingParam`.
- `\label{eq: oc 2species v}`, and adjoint product
  identities (lines 672–699): `IsTwoSpeciesOptimalitySystem`,
  `twoSpecies_cubic_iff_deriv_waveHamiltonian`,
  `twoSpecies_costate_rhs_eq_neg_gradient_waveHamiltonian`, `hasDerivAt_mul_adjoint`,
  `mul_adjoint_eq_neg_integral`.
- `\label{eq:VP_MS}`, `\label{eq:N}`
  (lines 700–714, 742–750): `twoSpeciesOptimalSlope`, `twoSpeciesSpeedBoundQuotient`,
  `twoSpeciesSpeedBoundQuotient_le_half_sq_speed`, `twoSpeciesBetaNumerator`,
  `twoSpeciesBetaFunctional`, `sSup_twoSpeciesBetaFunctional_le_half_sq_speed`,
  `leadingOrder_secondary_ode_powerRatioTest_eq`.

## Formalization Notes

- **README.md#formalization-notes Item 7 (unnumbered display on line 694 of `arXiv:2603.17601v1`)**:
  Line 694 of
  `main.tex` prints `\varphi D v^2 - c v \varphi` inside
  `-∫_{u₁}^1 (...) dq` when integrating the preceding display
  `(u₂ ω)' = u₂ [ϕ D v² - c v φ] ∂₂ D + u₂ ∂₂(D f) φ` on line 690 (substituting `φ` for
  `ϕ = -φ'`). Disproved on explicit smooth positive data solving both the state and costate ODEs
  with `u₂(1) = 0` in `mul_adjoint_ne_printed_varphi_integral` and
  `not_forall_mul_adjoint_eq_printed_varphi_integral`; the sharp integral formula with `ϕ D v²` is
  proved in `mul_adjoint_eq_neg_integral`.
-/

public section

open Filter InnerProductSpace MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2603_17601

/-! ### 1. Mass-action degradation kinetics and exact secondary species profile -/

section DegradationProfile

/-- Mass-action degradation kinetics `g(ρ₁, ρ₂) = -κ * ρ₁ * ρ₂` for a non-motile secondary field
degraded at rate `κ` by the primary motile species. -/
def degradationReaction (κ ρ₁ ρ₂ : ℝ) : ℝ :=
  -κ * ρ₁ * ρ₂

/-- Definitional unfolding of `degradationReaction`. -/
theorem degradationReaction_def (κ ρ₁ ρ₂ : ℝ) :
    degradationReaction κ ρ₁ ρ₂ = -κ * ρ₁ * ρ₂ := by
  rfl

@[simp, grind =]
theorem degradationReaction_apply (κ ρ₁ ρ₂ : ℝ) :
    degradationReaction κ ρ₁ ρ₂ = -κ * ρ₁ * ρ₂ := by
  rfl

/-- Exact phase-plane secondary species profile
`u₂(u₁) = ν * exp (-(κ / c) * ∫ q in 0..u₁, q / v q)` solving `c * v(u₁) * u₂'(u₁) = -κ * u₁ * u₂`
with leading-edge value `u₂(0) = ν`. -/
noncomputable def degradationSecondaryProfile (κ c ν : ℝ) (v : ℝ → ℝ) (u₁ : ℝ) : ℝ :=
  ν * Real.exp (-(κ / c) * ∫ q in (0 : ℝ)..u₁, q / v q)

/-- Definitional unfolding of `degradationSecondaryProfile`. -/
theorem degradationSecondaryProfile_def (κ c ν : ℝ) (v : ℝ → ℝ) (u₁ : ℝ) :
    degradationSecondaryProfile κ c ν v u₁ =
      ν * Real.exp (-(κ / c) * ∫ q in (0 : ℝ)..u₁, q / v q) := by
  rfl

@[simp, grind =]
theorem degradationSecondaryProfile_apply (κ c ν : ℝ) (v : ℝ → ℝ) (u₁ : ℝ) :
    degradationSecondaryProfile κ c ν v u₁ =
      ν * Real.exp (-(κ / c) * ∫ q in (0 : ℝ)..u₁, q / v q) := by
  rfl

/-- At `u₁ = 0`, `degradationSecondaryProfile κ c ν v 0 = ν`. -/
theorem degradationSecondaryProfile_zero (κ c ν : ℝ) (v : ℝ → ℝ) :
    degradationSecondaryProfile κ c ν v 0 = ν := by
  simp

/-- Weak-coupling dimensionless parameter `ε = κ * ν / c`. -/
noncomputable def weakCouplingParam (κ ν c : ℝ) : ℝ :=
  κ * ν / c

/-- Definitional unfolding of `weakCouplingParam`. -/
theorem weakCouplingParam_def (κ ν c : ℝ) :
    weakCouplingParam κ ν c = κ * ν / c := by
  rfl

@[simp, grind =]
theorem weakCouplingParam_apply (κ ν c : ℝ) :
    weakCouplingParam κ ν c = κ * ν / c := by
  rfl

/-- Pointwise phase-plane derivative of `degradationSecondaryProfile`:
`d/du₁ u₂(u₁) = -(κ / c) * (u₁ * u₂(u₁) / v(u₁))`. -/
theorem hasDerivAt_degradationSecondaryProfile
    {κ c ν u₁ : ℝ} {v : ℝ → ℝ}
    (hint : IntervalIntegrable (fun q ↦ q / v q) volume 0 u₁)
    (hmeas : StronglyMeasurableAtFilter (fun q ↦ q / v q) (𝓝 u₁) volume)
    (hcont : ContinuousAt (fun q ↦ q / v q) u₁) :
    HasDerivAt (degradationSecondaryProfile κ c ν v)
      (-(κ / c) * (u₁ * degradationSecondaryProfile κ c ν v u₁ / v u₁)) u₁ := by
  have hI : HasDerivAt (fun w ↦ ∫ q in (0 : ℝ)..w, q / v q) (u₁ / v u₁) u₁ :=
    intervalIntegral.integral_hasDerivAt_right hint hmeas hcont
  refine ((((hI.const_mul (-(κ / c))).exp).const_mul ν).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  rw [degradationSecondaryProfile_apply]
  ring

/-- Uniqueness of the phase-plane secondary profile: any continuous `u₂` on `[0, b)` with
`u₂ 0 = ν` satisfying `u₂'(q) = -(κ / c) * (q * u₂ q / v q)` on `(0, b)` with continuous `q / v q`
on `[0, b)` coincides with `degradationSecondaryProfile κ c ν v` on `[0, b)`. -/
theorem eq_degradationSecondaryProfile_of_ode
    {κ c ν b : ℝ} {v u₂ : ℝ → ℝ}
    (hquot_cont : ContinuousOn (fun q ↦ q / v q) (Ico (0 : ℝ) b))
    (hu₂_cont : ContinuousOn u₂ (Ico (0 : ℝ) b))
    (hu₂_zero : u₂ 0 = ν)
    (hu₂_ode : ∀ q ∈ Ioo (0 : ℝ) b, HasDerivAt u₂ (-(κ / c) * (q * u₂ q / v q)) q) :
    ∀ u₁ ∈ Ico (0 : ℝ) b, u₂ u₁ = degradationSecondaryProfile κ c ν v u₁ := by
  intro u₁ hu₁
  rcases eq_or_lt_of_le hu₁.1 with rfl | hu₁_pos
  · rw [hu₂_zero, degradationSecondaryProfile_zero]
  · have hsub : Icc (0 : ℝ) u₁ ⊆ Ico (0 : ℝ) b := fun q hq ↦ ⟨hq.1, lt_of_le_of_lt hq.2 hu₁.2⟩
    have hq_cont_Icc : ContinuousOn (fun q ↦ q / v q) (Icc (0 : ℝ) u₁) := hquot_cont.mono hsub
    have h_iv : IntervalIntegrable (fun r ↦ r / v r) volume 0 u₁ :=
      hq_cont_Icc.intervalIntegrable_of_Icc hu₁_pos.le
    let Φ : ℝ → ℝ := fun q ↦ Real.exp ((κ / c) * ∫ r in (0 : ℝ)..q, r / v r)
    have hI_cont : ContinuousOn (fun q ↦ ∫ r in (0 : ℝ)..q, r / v r) (Icc (0 : ℝ) u₁) := by
      have hprim := intervalIntegral.continuousOn_primitive_interval' h_iv left_mem_uIcc
      rwa [uIcc_of_le hu₁_pos.le] at hprim
    have hΦ_cont : ContinuousOn Φ (Icc (0 : ℝ) u₁) :=
      Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hI_cont)
    have hg_cont : ContinuousOn (fun q ↦ u₂ q * Φ q) (Icc (0 : ℝ) u₁) :=
      (hu₂_cont.mono hsub).mul hΦ_cont
    have hg_deriv : ∀ q ∈ Ioo (0 : ℝ) u₁, HasDerivAt (fun r ↦ u₂ r * Φ r) 0 q := by
      intro q hq
      have hq_Ioo_b : q ∈ Ioo (0 : ℝ) b := ⟨hq.1, lt_of_lt_of_le hq.2 le_rfl |>.trans hu₁.2⟩
      have hnhds : Icc (0 : ℝ) u₁ ∈ 𝓝 q := Icc_mem_nhds hq.1 hq.2
      have hI_deriv : HasDerivAt (fun w ↦ ∫ r in (0 : ℝ)..w, r / v r) (q / v q) q :=
        intervalIntegral.integral_hasDerivAt_right
          ((hq_cont_Icc.mono (Icc_subset_Icc_right hq.2.le)).intervalIntegrable_of_Icc hq.1.le)
          ⟨Icc 0 u₁, hnhds, hq_cont_Icc.aestronglyMeasurable measurableSet_Icc⟩
          (hq_cont_Icc.continuousAt hnhds)
      have hΦ_deriv : HasDerivAt Φ (Φ q * ((κ / c) * (q / v q))) q := by
        refine (((hI_deriv.const_mul (κ / c)).exp).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
        dsimp [Φ]
      refine (((hu₂_ode q hq_Ioo_b).mul hΦ_deriv).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      ring
    have hint_zero := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hu₁_pos.le hg_cont
      (fun q hq ↦ (hg_deriv q hq).hasDerivWithinAt) intervalIntegrable_const
    simp only [intervalIntegral.integral_zero] at hint_zero
    have hg0 : u₂ 0 * Φ 0 = ν := by simp [Φ, hu₂_zero]
    have hprod_eq : u₂ u₁ * Φ u₁ = ν := by linarith
    rw [degradationSecondaryProfile_apply, ← hprod_eq]
    dsimp [Φ]
    rw [mul_assoc, ← Real.exp_add]
    ring_nf
    rw [Real.exp_zero, mul_one]

/-- When `0 ≤ ν`, `degradationSecondaryProfile κ c ν v u₁` is everywhere nonnegative. -/
theorem degradationSecondaryProfile_nonneg {κ c ν : ℝ} (hν : 0 ≤ ν) (v : ℝ → ℝ) (u₁ : ℝ) :
    0 ≤ degradationSecondaryProfile κ c ν v u₁ :=
  mul_nonneg hν (Real.exp_pos _).le

/-- Uniform `O(ν)` upper bound: for `0 ≤ ν`, `0 ≤ κ`, `0 < c`, `0 ≤ u₁`, and positive slope `v > 0`
on `(0, u₁)`, `degradationSecondaryProfile κ c ν v u₁ ≤ ν`. -/
theorem degradationSecondaryProfile_le
    {κ c ν u₁ : ℝ} {v : ℝ → ℝ}
    (hν : 0 ≤ ν) (hκ : 0 ≤ κ) (hc : 0 < c) (hu₁ : 0 ≤ u₁)
    (hv : ∀ q ∈ Ioo (0 : ℝ) u₁, 0 < v q) :
    degradationSecondaryProfile κ c ν v u₁ ≤ ν := by
  rw [degradationSecondaryProfile_apply]
  have hint_nonneg : 0 ≤ ∫ q in (0 : ℝ)..u₁, q / v q := by
    rw [intervalIntegral.integral_of_le hu₁, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_nonneg measurableSet_Ioo fun q hq ↦ ?_
    exact div_nonneg hq.1.le (hv q hq).le
  have hexp_le : Real.exp (-(κ / c) * ∫ q in (0 : ℝ)..u₁, q / v q) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have hκc : 0 ≤ κ / c := div_nonneg hκ hc.le
    nlinarith
  exact mul_le_of_le_one_right hν hexp_le

/-- On `[0, 1]`, `degradationSecondaryProfile κ c ν v` is antitone when `0 ≤ ν`, `0 ≤ κ`, `0 < c`,
`v > 0` on `(0, 1)`, and `q / v q` is interval-integrable across `[0, 1]`. -/
theorem antitoneOn_degradationSecondaryProfile
    {κ c ν : ℝ} {v : ℝ → ℝ}
    (hν : 0 ≤ ν) (hκ : 0 ≤ κ) (hc : 0 < c)
    (hv : ∀ q ∈ Ioo (0 : ℝ) 1, 0 < v q)
    (hint : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
      IntervalIntegrable (fun q ↦ q / v q) volume a b) :
    AntitoneOn (degradationSecondaryProfile κ c ν v) (Icc (0 : ℝ) 1) := by
  intro a ha b hb hab
  rw [degradationSecondaryProfile_apply, degradationSecondaryProfile_apply]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hν
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hint 0 ⟨le_rfl, zero_le_one⟩ a ha) (hint a ha b hb)
  have hab_nonneg : 0 ≤ ∫ q in a..b, q / v q := by
    rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_nonneg measurableSet_Ioo fun q hq ↦ ?_
    have hq_Ioo : q ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt ha.1 hq.1, lt_of_lt_of_le hq.2 hb.2⟩
    exact div_nonneg hq_Ioo.1.le (hv q hq_Ioo).le
  have hκc : 0 ≤ κ / c := div_nonneg hκ hc.le
  rw [← hsplit]
  nlinarith

/-- When `0 < κ`, `0 < c`, and `∫ q in 0..u₁, q / v q → +∞` as `u₁ → 1⁻`, the secondary profile
`degradationSecondaryProfile κ c ν v u₁` tends to `0` as `u₁ → 1⁻` (recovering `u₂(1) = 0`). -/
theorem tendsto_degradationSecondaryProfile_one_zero
    {κ c ν : ℝ} {v : ℝ → ℝ}
    (hκ : 0 < κ) (hc : 0 < c)
    (hdiv : Tendsto (fun u₁ ↦ ∫ q in (0 : ℝ)..u₁, q / v q) (𝓝[<] 1) atTop) :
    Tendsto (degradationSecondaryProfile κ c ν v) (𝓝[<] 1) (𝓝 0) := by
  have hpos : 0 < κ / c := div_pos hκ hc
  have hneg : Tendsto (fun u₁ ↦ -(κ / c) * ∫ q in (0 : ℝ)..u₁, q / v q) (𝓝[<] 1) atBot := by
    refine (tendsto_neg_atTop_atBot.comp (hdiv.const_mul_atTop hpos)).congr fun u₁ ↦ ?_
    dsimp; ring
  have hexp : Tendsto
      (fun u₁ ↦ ν * (Real.exp ∘ fun w ↦ -(κ / c) * ∫ q in (0 : ℝ)..w, q / v q) u₁)
      (𝓝[<] 1) (𝓝 0) := by
    simpa only [mul_zero] using (Real.tendsto_exp_atBot.comp hneg).const_mul ν
  exact hexp.congr fun u₁ ↦ by simp [degradationSecondaryProfile_apply]

end DegradationProfile

/-! ### 2. Two-species Pontryagin optimality system and adjoint product identity -/

section OptimalitySystemAndAdjoint

private lemma gradient_real_eq_deriv {h : ℝ → ℝ} {y : ℝ} (hd : DifferentiableAt ℝ h y) :
    gradient h y = deriv h y := by
  have hgrad : HasGradientAt h (deriv h y) y := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine hd.hasDerivAt.hasFDerivAt.congr_fderiv ?_
    ext
    simp [toDual_apply_apply]
  exact hgrad.gradient

/-- The two-species Pontryagin optimality system on `(0, 1)` for mass-action degradation kinetics
`g(u₁, u₂) = -κ * u₁ * u₂`: cubic control stationarity, secondary state ODE, and costate ODE. -/
def IsTwoSpeciesOptimalitySystem (c κ : ℝ) (D f : ℝ → ℝ → ℝ) (φ ϕ v u₂ ω : ℝ → ℝ) : Prop :=
  ∀ u₁ ∈ Ioo (0 : ℝ) 1,
    -ϕ u₁ * (D u₁ (u₂ u₁)) ^ 2 * (v u₁) ^ 3 +
        c * D u₁ (u₂ u₁) * φ u₁ * (v u₁) ^ 2 +
        (κ / c) * (ω u₁ * u₁ * u₂ u₁) = 0 ∧
      HasDerivAt u₂ (-(κ / c) * (u₁ * u₂ u₁ / v u₁)) u₁ ∧
      HasDerivAt ω
        ((ϕ u₁ * D u₁ (u₂ u₁) * (v u₁) ^ 2 - c * v u₁ * φ u₁) * deriv (D u₁) (u₂ u₁) +
          deriv (fun y ↦ D u₁ y * f u₁ y) (u₂ u₁) * φ u₁ +
          (κ / c) * (u₁ * ω u₁ / v u₁)) u₁

/-- Definitional unfolding of `IsTwoSpeciesOptimalitySystem`. -/
theorem isTwoSpeciesOptimalitySystem_def (c κ : ℝ) (D f : ℝ → ℝ → ℝ) (φ ϕ v u₂ ω : ℝ → ℝ) :
    IsTwoSpeciesOptimalitySystem c κ D f φ ϕ v u₂ ω =
      ∀ u₁ ∈ Ioo (0 : ℝ) 1,
        -ϕ u₁ * (D u₁ (u₂ u₁)) ^ 2 * (v u₁) ^ 3 +
            c * D u₁ (u₂ u₁) * φ u₁ * (v u₁) ^ 2 +
            (κ / c) * (ω u₁ * u₁ * u₂ u₁) = 0 ∧
          HasDerivAt u₂ (-(κ / c) * (u₁ * u₂ u₁ / v u₁)) u₁ ∧
          HasDerivAt ω
            ((ϕ u₁ * D u₁ (u₂ u₁) * (v u₁) ^ 2 - c * v u₁ * φ u₁) * deriv (D u₁) (u₂ u₁) +
              deriv (fun y ↦ D u₁ y * f u₁ y) (u₂ u₁) * φ u₁ +
              (κ / c) * (u₁ * ω u₁ / v u₁)) u₁ := by
  rfl

@[simp, grind =]
theorem isTwoSpeciesOptimalitySystem_iff {c κ : ℝ} {D f : ℝ → ℝ → ℝ} {φ ϕ v u₂ ω : ℝ → ℝ} :
    IsTwoSpeciesOptimalitySystem c κ D f φ ϕ v u₂ ω ↔
      ∀ u₁ ∈ Ioo (0 : ℝ) 1,
        -ϕ u₁ * (D u₁ (u₂ u₁)) ^ 2 * (v u₁) ^ 3 +
            c * D u₁ (u₂ u₁) * φ u₁ * (v u₁) ^ 2 +
            (κ / c) * (ω u₁ * u₁ * u₂ u₁) = 0 ∧
          HasDerivAt u₂ (-(κ / c) * (u₁ * u₂ u₁ / v u₁)) u₁ ∧
          HasDerivAt ω
            ((ϕ u₁ * D u₁ (u₂ u₁) * (v u₁) ^ 2 - c * v u₁ * φ u₁) * deriv (D u₁) (u₂ u₁) +
              deriv (fun y ↦ D u₁ y * f u₁ y) (u₂ u₁) * φ u₁ +
              (κ / c) * (u₁ * ω u₁ / v u₁)) u₁ := by
  exact Iff.rfl

/-- Equivalence between control stationarity `∂_v ℋ = 0` of `waveHamiltonian` on `E = ℝ` for
`degradationReaction κ` and the two-species cubic equation
`-ϕ(u₁) D² v³ + c D φ v² + (κ / c) ω u₁ u₂ = 0`. -/
theorem twoSpecies_cubic_iff_deriv_waveHamiltonian
    {c κ : ℝ} {D f : ℝ → ℝ → ℝ} {φ ϕ : ℝ → ℝ} {u₁ v u₂ ω : ℝ}
    (hc : c ≠ 0) (hv : v ≠ 0) :
    -ϕ u₁ * (D u₁ u₂) ^ 2 * v ^ 3 + c * D u₁ u₂ * φ u₁ * v ^ 2 +
        (κ / c) * (ω * u₁ * u₂) = 0 ↔
      deriv (fun w ↦ waveHamiltonian c D f (degradationReaction κ) φ ϕ u₁ w u₂ ω) v = 0 := by
  rw [waveHamiltonian_deriv_control_eq_zero_iff_cubic hc hv]
  have hinner : inner ℝ ω (degradationReaction κ u₁ u₂) / c = -((κ / c) * (ω * u₁ * u₂)) := by
    simp; ring
  rw [hinner, sub_neg_eq_add]

/-- Identification of the two-species costate ODE right-hand side with `-∇_{u₂} ℋ` from
`neg_gradient_waveHamiltonian_state` on `E = ℝ`. -/
theorem twoSpecies_costate_rhs_eq_neg_gradient_waveHamiltonian
    {c κ : ℝ} {D f : ℝ → ℝ → ℝ} {φ ϕ : ℝ → ℝ} {u₁ v u₂ ω : ℝ}
    (hD : DifferentiableAt ℝ (D u₁) u₂)
    (hf : DifferentiableAt ℝ (f u₁) u₂) :
    -gradient (fun y ↦ waveHamiltonian c D f (degradationReaction κ) φ ϕ u₁ v y ω) u₂ =
      (ϕ u₁ * D u₁ u₂ * v ^ 2 - c * v * φ u₁) * deriv (D u₁) u₂ +
        deriv (fun y ↦ D u₁ y * f u₁ y) u₂ * φ u₁ +
        (κ / c) * (u₁ * ω / v) := by
  have hg_hd : HasDerivAt (degradationReaction κ u₁) (-κ * u₁) u₂ :=
    (((hasDerivAt_id u₂).const_mul (-κ * u₁)).congr_deriv (mul_one _)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  rw [neg_gradient_waveHamiltonian_state hD hf hg_hd.differentiableAt,
    gradient_real_eq_deriv hD, gradient_real_eq_deriv (hD.fun_mul hf)]
  have hadj : (fderiv ℝ (degradationReaction κ u₁) u₂).adjoint ω = -κ * u₁ * ω := by
    refine ext_inner_left ℝ fun z ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right, hg_hd.hasFDerivAt.fderiv]
    simp; ring
  rw [hadj]
  simp only [smul_eq_mul]
  ring

/-- Product-rule cancellation in `d/du₁ (u₂ * ω)`: the `(κ / c) * u₁ * u₂ * ω / v` terms from the
secondary state and costate ODEs cancel identically, leaving
`u₂ * (ϕ * D * v² - c * v * φ) * ∂₂ D + u₂ * ∂₂(D * f) * φ`. -/
theorem hasDerivAt_mul_adjoint
    {c κ : ℝ} {D f : ℝ → ℝ → ℝ} {φ ϕ v u₂ ω : ℝ → ℝ} {u₁ : ℝ}
    (hu₂ : HasDerivAt u₂ (-(κ / c) * (u₁ * u₂ u₁ / v u₁)) u₁)
    (hω : HasDerivAt ω
      ((ϕ u₁ * D u₁ (u₂ u₁) * (v u₁) ^ 2 - c * v u₁ * φ u₁) * deriv (D u₁) (u₂ u₁) +
        deriv (fun y ↦ D u₁ y * f u₁ y) (u₂ u₁) * φ u₁ +
        (κ / c) * (u₁ * ω u₁ / v u₁)) u₁) :
    HasDerivAt (fun q ↦ u₂ q * ω q)
      (u₂ u₁ * (ϕ u₁ * D u₁ (u₂ u₁) * (v u₁) ^ 2 - c * v u₁ * φ u₁) * deriv (D u₁) (u₂ u₁) +
        u₂ u₁ * deriv (fun y ↦ D u₁ y * f u₁ y) (u₂ u₁) * φ u₁) u₁ := by
  refine ((hu₂.mul hω).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  ring

/-- Exact integral representation of the adjoint product `u₂(u₁) * ω(u₁)` when `u₂ 1 * ω 1 = 0`,
repairing the unnumbered `\varphi D v^2` display typo on line 694 with
`ϕ q * D q (u₂ q) * (v q) ^ 2`. -/
theorem mul_adjoint_eq_neg_integral
    {c κ u₁ : ℝ} {D f : ℝ → ℝ → ℝ} {φ ϕ v u₂ ω : ℝ → ℝ}
    (hu₁ : u₁ ≤ 1)
    (hcont : ContinuousOn (fun q ↦ u₂ q * ω q) (Icc u₁ 1))
    (hterm : u₂ 1 * ω 1 = 0)
    (hodes : ∀ q ∈ Ioo u₁ 1,
      HasDerivAt u₂ (-(κ / c) * (q * u₂ q / v q)) q ∧
      HasDerivAt ω
        ((ϕ q * D q (u₂ q) * (v q) ^ 2 - c * v q * φ q) * deriv (D q) (u₂ q) +
          deriv (fun y ↦ D q y * f q y) (u₂ q) * φ q +
          (κ / c) * (q * ω q / v q)) q)
    (hint : IntervalIntegrable (fun q ↦
      u₂ q * (ϕ q * D q (u₂ q) * (v q) ^ 2 - c * v q * φ q) * deriv (D q) (u₂ q) +
        u₂ q * deriv (fun y ↦ D q y * f q y) (u₂ q) * φ q) volume u₁ 1) :
    u₂ u₁ * ω u₁ = -∫ q in u₁..1,
      (u₂ q * (ϕ q * D q (u₂ q) * (v q) ^ 2 - c * v q * φ q) * deriv (D q) (u₂ q) +
        u₂ q * deriv (fun y ↦ D q y * f q y) (u₂ q) * φ q) := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hu₁ hcont
    (fun q hq ↦ (hasDerivAt_mul_adjoint (hodes q hq).1 (hodes q hq).2).hasDerivWithinAt) hint
  rw [hterm] at hftc
  linarith

/-- **Erratum disproof (line 694 `\varphi D v^2` vs `\phi D v^2`)**: whenever `u₂ * ω` satisfies
the exact integral identity `mul_adjoint_eq_neg_integral` on `[u₁, 1]` and the difference integral
`∫ q in u₁..1, u₂ q * (ϕ q - φ q) * D q (u₂ q) * (v q)² * ∂₂ D` is nonzero, the printed formula
with `φ q * D q (u₂ q) * (v q)²` is strictly unequal to `u₂ u₁ * ω u₁`. -/
theorem mul_adjoint_ne_printed_varphi_integral
    {c κ u₁ : ℝ} {D f : ℝ → ℝ → ℝ} {φ ϕ v u₂ ω : ℝ → ℝ}
    (hu₁ : u₁ ≤ 1)
    (hcont : ContinuousOn (fun q ↦ u₂ q * ω q) (Icc u₁ 1))
    (hterm : u₂ 1 * ω 1 = 0)
    (hodes : ∀ q ∈ Ioo u₁ 1,
      HasDerivAt u₂ (-(κ / c) * (q * u₂ q / v q)) q ∧
      HasDerivAt ω
        ((ϕ q * D q (u₂ q) * (v q) ^ 2 - c * v q * φ q) * deriv (D q) (u₂ q) +
          deriv (fun y ↦ D q y * f q y) (u₂ q) * φ q +
          (κ / c) * (q * ω q / v q)) q)
    (hint_true : IntervalIntegrable (fun q ↦
      u₂ q * (ϕ q * D q (u₂ q) * (v q) ^ 2 - c * v q * φ q) * deriv (D q) (u₂ q) +
        u₂ q * deriv (fun y ↦ D q y * f q y) (u₂ q) * φ q) volume u₁ 1)
    (hint_print : IntervalIntegrable (fun q ↦
      u₂ q * (φ q * D q (u₂ q) * (v q) ^ 2 - c * v q * φ q) * deriv (D q) (u₂ q) +
        u₂ q * deriv (fun y ↦ D q y * f q y) (u₂ q) * φ q) volume u₁ 1)
    (hdiff_ne : ∫ q in u₁..1,
      u₂ q * (ϕ q - φ q) * D q (u₂ q) * (v q) ^ 2 * deriv (D q) (u₂ q) ≠ 0) :
    u₂ u₁ * ω u₁ ≠ -∫ q in u₁..1,
      (u₂ q * (φ q * D q (u₂ q) * (v q) ^ 2 - c * v q * φ q) * deriv (D q) (u₂ q) +
        u₂ q * deriv (fun y ↦ D q y * f q y) (u₂ q) * φ q) := by
  rw [mul_adjoint_eq_neg_integral hu₁ hcont hterm hodes hint_true]
  intro heq
  have hsub := intervalIntegral.integral_sub hint_true hint_print
  have hcongr : (∫ q in u₁..1,
      (u₂ q * (ϕ q * D q (u₂ q) * (v q) ^ 2 - c * v q * φ q) * deriv (D q) (u₂ q) +
        u₂ q * deriv (fun y ↦ D q y * f q y) (u₂ q) * φ q) -
      (u₂ q * (φ q * D q (u₂ q) * (v q) ^ 2 - c * v q * φ q) * deriv (D q) (u₂ q) +
        u₂ q * deriv (fun y ↦ D q y * f q y) (u₂ q) * φ q)) =
      ∫ q in u₁..1, u₂ q * (ϕ q - φ q) * D q (u₂ q) * (v q) ^ 2 * deriv (D q) (u₂ q) :=
    intervalIntegral.integral_congr fun q _ ↦ by ring
  rw [hcongr] at hsub
  exact hdiff_ne (by linarith)

/-- Universal refutation on smooth positive physical data (`c = 1`, `κ = 1`, `D(q, y) = 1 + y`,
`f = 0`, `φ(q) = 1 - q`, `ϕ(q) = 1`, `v(q) = q * (1 - q)`, `u₂(q) = 1 - q` with `u₂(0) = 1` and
`u₂(1) = 0`, and polynomial costate `ω(q) = (1 - q)^5 / 6 - (1 - q)^6 / 7`) of the unnumbered
line-694 `\varphi D v^2` integral formula. -/
theorem not_forall_mul_adjoint_eq_printed_varphi_integral :
    ¬ ∀ (c κ : ℝ) (D f : ℝ → ℝ → ℝ) (φ ϕ v u₂ ω : ℝ → ℝ) (u₁ : ℝ),
      0 < c → 0 < κ → u₁ ∈ Ioo (0 : ℝ) 1 →
      (∀ q ∈ Ioo (0 : ℝ) 1, 0 < D q (u₂ q) ∧ 0 < v q ∧ 0 < φ q ∧ 0 < ϕ q ∧
        HasDerivAt φ (-ϕ q) q) →
      φ 1 = 0 → u₂ 1 = 0 →
      ContinuousOn u₂ (Icc (0 : ℝ) 1) → ContinuousOn ω (Icc (0 : ℝ) 1) →
      (∀ q ∈ Ioo (0 : ℝ) 1,
        HasDerivAt u₂ (-(κ / c) * (q * u₂ q / v q)) q ∧
        HasDerivAt ω
          ((ϕ q * D q (u₂ q) * (v q) ^ 2 - c * v q * φ q) * deriv (D q) (u₂ q) +
            deriv (fun y ↦ D q y * f q y) (u₂ q) * φ q +
            (κ / c) * (q * ω q / v q)) q) →
      u₂ u₁ * ω u₁ = -∫ q in u₁..1,
        (u₂ q * (φ q * D q (u₂ q) * (v q) ^ 2 - c * v q * φ q) * deriv (D q) (u₂ q) +
          u₂ q * deriv (fun y ↦ D q y * f q y) (u₂ q) * φ q) := by
  intro hall
  let D : ℝ → ℝ → ℝ := fun _ y ↦ 1 + y
  let f : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  let φ : ℝ → ℝ := fun q ↦ 1 - q
  let ϕ : ℝ → ℝ := fun _ ↦ 1
  let v : ℝ → ℝ := fun q ↦ q * (1 - q)
  let u₂ : ℝ → ℝ := fun q ↦ 1 - q
  let ω : ℝ → ℝ := fun q ↦ (1 - q) ^ 5 / 6 - (1 - q) ^ 6 / 7
  have hD_deriv : ∀ q y : ℝ, deriv (D q) y = 1 := fun q y ↦ by
    have hd : HasDerivAt (D q) 1 y := (hasDerivAt_id y).const_add 1
    exact hd.deriv
  have hDf_deriv : ∀ q y : ℝ, deriv (fun z ↦ D q z * f q z) y = 0 := fun q y ↦ by
    simp [f]
  have hodes : ∀ q ∈ Ioo (0 : ℝ) 1,
      HasDerivAt u₂ (-(1 / 1 : ℝ) * (q * u₂ q / v q)) q ∧
      HasDerivAt ω
        ((ϕ q * D q (u₂ q) * (v q) ^ 2 - 1 * v q * φ q) * deriv (D q) (u₂ q) +
          deriv (fun y ↦ D q y * f q y) (u₂ q) * φ q +
          (1 / 1 : ℝ) * (q * ω q / v q)) q := by
    intro q hq
    have hq0 : q ≠ 0 := hq.1.ne'
    have hq1 : 1 - q ≠ 0 := (sub_pos.mpr hq.2).ne'
    constructor
    · refine ((hasDerivAt_id q).const_sub 1).congr_deriv ?_
      dsimp only [id_eq, u₂, v]
      field_simp [hq0, hq1]
    · have hsub_hd : HasDerivAt (fun r : ℝ ↦ 1 - r) (-1) q := by
        simpa using (hasDerivAt_id q).const_sub 1
      have hω_hd : HasDerivAt ω (-5 * (1 - q) ^ 4 * (1 / 6) - -6 * (1 - q) ^ 5 * (1 / 7)) q := by
        have hp5 : HasDerivAt (fun r : ℝ ↦ (1 - r) ^ 5 / 6) (-5 * (1 - q) ^ 4 * (1 / 6)) q := by
          refine (((hsub_hd.pow 5).div_const 6).congr_of_eventuallyEq
            (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
          ring
        have hp6 : HasDerivAt (fun r : ℝ ↦ (1 - r) ^ 6 / 7) (-6 * (1 - q) ^ 5 * (1 / 7)) q := by
          refine (((hsub_hd.pow 6).div_const 7).congr_of_eventuallyEq
            (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
          ring
        exact hp5.sub hp6
      refine hω_hd.congr_deriv ?_
      rw [hD_deriv q (u₂ q), hDf_deriv q (u₂ q)]
      dsimp only [D, φ, ϕ, v, u₂, ω]
      field_simp [hq0, hq1]
      ring
  have hpos : ∀ q ∈ Ioo (0 : ℝ) 1, 0 < D q (u₂ q) ∧ 0 < v q ∧ 0 < φ q ∧ 0 < ϕ q ∧
      HasDerivAt φ (-ϕ q) q := by
    intro q hq
    have h1q : 0 < 1 - q := sub_pos.mpr hq.2
    refine ⟨by dsimp [D, u₂]; linarith [hq.1], mul_pos hq.1 h1q, h1q, one_pos, ?_⟩
    simpa [φ, ϕ] using (hasDerivAt_id q).const_sub 1
  have hbad := hall 1 1 D f φ ϕ v u₂ ω (1 / 2) one_pos one_pos ⟨by norm_num, by norm_num⟩
    hpos (by simp [φ]) (by simp [u₂]) (by fun_prop) (by fun_prop) hodes
  have hcont_prod : ContinuousOn (fun q ↦ u₂ q * ω q) (Icc (1 / 2 : ℝ) 1) := by fun_prop
  have hint_true : IntervalIntegrable (fun q ↦
      u₂ q * (ϕ q * D q (u₂ q) * (v q) ^ 2 - 1 * v q * φ q) * deriv (D q) (u₂ q) +
        u₂ q * deriv (fun y ↦ D q y * f q y) (u₂ q) * φ q) volume (1 / 2) 1 := by
    have hcont_i : Continuous (fun q : ℝ ↦
        u₂ q * (ϕ q * D q (u₂ q) * (v q) ^ 2 - 1 * v q * φ q) * 1 + u₂ q * 0 * φ q) := by
      fun_prop
    exact (hcont_i.intervalIntegrable (a := 1 / 2) (b := 1)).congr fun q _ ↦ by
      rw [hD_deriv q (u₂ q), hDf_deriv q (u₂ q)]
  have hint_print : IntervalIntegrable (fun q ↦
      u₂ q * (φ q * D q (u₂ q) * (v q) ^ 2 - 1 * v q * φ q) * deriv (D q) (u₂ q) +
        u₂ q * deriv (fun y ↦ D q y * f q y) (u₂ q) * φ q) volume (1 / 2) 1 := by
    have hcont_i : Continuous (fun q : ℝ ↦
        u₂ q * (φ q * D q (u₂ q) * (v q) ^ 2 - 1 * v q * φ q) * 1 + u₂ q * 0 * φ q) := by
      fun_prop
    exact (hcont_i.intervalIntegrable (a := 1 / 2) (b := 1)).congr fun q _ ↦ by
      rw [hD_deriv q (u₂ q), hDf_deriv q (u₂ q)]
  have hdiff_pos : 0 < ∫ q in (1 / 2 : ℝ)..1,
      u₂ q * (ϕ q - φ q) * D q (u₂ q) * (v q) ^ 2 * deriv (D q) (u₂ q) := by
    have hcongr : (∫ q in (1 / 2 : ℝ)..1,
        u₂ q * (ϕ q - φ q) * D q (u₂ q) * (v q) ^ 2 * deriv (D q) (u₂ q)) =
        ∫ q in (1 / 2 : ℝ)..1, (1 - q) ^ 3 * q ^ 3 * (2 - q) :=
      intervalIntegral.integral_congr fun q _ ↦ by
        rw [hD_deriv q (u₂ q)]; dsimp only [D, φ, ϕ, v, u₂]; ring
    rw [hcongr, intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1),
      integral_Ioc_eq_integral_Ioo]
    have hint_p : IntegrableOn (fun q : ℝ ↦ (1 - q) ^ 3 * q ^ 3 * (2 - q)) (Ioo (1 / 2 : ℝ) 1) :=
      (by fun_prop : Continuous fun q : ℝ ↦
        (1 - q) ^ 3 * q ^ 3 * (2 - q)).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hnn : ∀ᵐ q ∂volume.restrict (Ioo (1 / 2 : ℝ) 1),
        0 ≤ (1 - q) ^ 3 * q ^ 3 * (2 - q) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with q hq
      have h1 : 0 < 1 - q := sub_pos.mpr hq.2
      have h2 : 0 < q := by linarith [hq.1]
      have h3 : 0 < 2 - q := by linarith [hq.2]
      positivity
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae hnn hint_p]
    have hsupp : Ioo (1 / 2 : ℝ) 1 ⊆
        Function.support (fun q : ℝ ↦ (1 - q) ^ 3 * q ^ 3 * (2 - q)) ∩ Ioo (1 / 2 : ℝ) 1 := by
      intro q hq
      have h1 : 0 < 1 - q := sub_pos.mpr hq.2
      have h2 : 0 < q := by linarith [hq.1]
      have h3 : 0 < 2 - q := by linarith [hq.2]
      exact ⟨(by positivity : 0 < (1 - q) ^ 3 * q ^ 3 * (2 - q)).ne', hq⟩
    calc (0 : ENNReal) < volume (Ioo (1 / 2 : ℝ) 1) := by simp; norm_num
      _ ≤ volume (Function.support (fun q : ℝ ↦ (1 - q) ^ 3 * q ^ 3 * (2 - q)) ∩
            Ioo (1 / 2 : ℝ) 1) := measure_mono hsupp
  exact mul_adjoint_ne_printed_varphi_integral (by norm_num : (1 / 2 : ℝ) ≤ 1) hcont_prod
    (by simp [u₂]) (fun q hq ↦ hodes q ⟨by linarith [hq.1], hq.2⟩) hint_true hint_print
    hdiff_pos.ne' hbad

end OptimalitySystemAndAdjoint

/-! ### 3. Leading-order optimizer, two-species variational bound, and Beta functionals -/

section TwoSpeciesVariationalPrinciple

/-- Leading-order optimal phase-plane slope
`v*(u₁) = c * φ(u₁) / (D(u₁, u₂(u₁)) * ϕ(u₁))` along a secondary species profile `u₂`. -/
noncomputable def twoSpeciesOptimalSlope
    (c : ℝ) (D : ℝ → ℝ → ℝ) (φ ϕ u₂ : ℝ → ℝ) (u₁ : ℝ) : ℝ :=
  c * φ u₁ / (D u₁ (u₂ u₁) * ϕ u₁)

/-- Definitional unfolding of `twoSpeciesOptimalSlope`. -/
theorem twoSpeciesOptimalSlope_def (c : ℝ) (D : ℝ → ℝ → ℝ) (φ ϕ u₂ : ℝ → ℝ) (u₁ : ℝ) :
    twoSpeciesOptimalSlope c D φ ϕ u₂ u₁ = c * φ u₁ / (D u₁ (u₂ u₁) * ϕ u₁) := by
  rfl

@[simp, grind =]
theorem twoSpeciesOptimalSlope_apply (c : ℝ) (D : ℝ → ℝ → ℝ) (φ ϕ u₂ : ℝ → ℝ) (u₁ : ℝ) :
    twoSpeciesOptimalSlope c D φ ϕ u₂ u₁ = c * φ u₁ / (D u₁ (u₂ u₁) * ϕ u₁) := by
  rfl

/-- `twoSpeciesOptimalSlope` coincides with `scalarOptimalSlope` for the composite diffusivity
`q ↦ D q (u₂ q)`. -/
theorem twoSpeciesOptimalSlope_eq_scalarOptimalSlope
    (c : ℝ) (D : ℝ → ℝ → ℝ) (φ ϕ u₂ : ℝ → ℝ) (u₁ : ℝ) :
    twoSpeciesOptimalSlope c D φ ϕ u₂ u₁ = scalarOptimalSlope c (fun q ↦ D q (u₂ q)) φ ϕ u₁ := by
  rw [twoSpeciesOptimalSlope_apply, scalarOptimalSlope_apply]

/-- Exact vanishing of `ϕ(u₁) * D(u₁, u₂) * (v*)² - c * v* * φ(u₁) = 0` at
`v* = twoSpeciesOptimalSlope c D φ ϕ u₂ u₁` whenever `D(u₁, u₂ u₁) ≠ 0` and `ϕ u₁ ≠ 0`. -/
theorem mul_optimalSlope_sq_sub_eq_zero
    {c : ℝ} {D : ℝ → ℝ → ℝ} {φ ϕ u₂ : ℝ → ℝ} {u₁ : ℝ}
    (hD : D u₁ (u₂ u₁) ≠ 0) (hϕ : ϕ u₁ ≠ 0) :
    ϕ u₁ * D u₁ (u₂ u₁) * (twoSpeciesOptimalSlope c D φ ϕ u₂ u₁) ^ 2 -
      c * twoSpeciesOptimalSlope c D φ ϕ u₂ u₁ * φ u₁ = 0 := by
  rw [twoSpeciesOptimalSlope_apply]
  field_simp [hD, hϕ]
  ring

/-- The two-species variational Rayleigh quotient
`(∫ u₁ in (0, 1), D(u₁, u₂ u₁) * f(u₁, u₂ u₁) * φ u₁) / (∫ u₁ in (0, 1), φ(u₁)² / ϕ u₁)`. -/
noncomputable def twoSpeciesSpeedBoundQuotient (D f : ℝ → ℝ → ℝ) (u₂ φ ϕ : ℝ → ℝ) : ℝ :=
  (∫ u₁ in Ioo (0 : ℝ) 1, D u₁ (u₂ u₁) * f u₁ (u₂ u₁) * φ u₁) /
    (∫ u₁ in Ioo (0 : ℝ) 1, (φ u₁) ^ 2 / ϕ u₁)

/-- Definitional unfolding of `twoSpeciesSpeedBoundQuotient`. -/
theorem twoSpeciesSpeedBoundQuotient_def (D f : ℝ → ℝ → ℝ) (u₂ φ ϕ : ℝ → ℝ) :
    twoSpeciesSpeedBoundQuotient D f u₂ φ ϕ =
      (∫ u₁ in Ioo (0 : ℝ) 1, D u₁ (u₂ u₁) * f u₁ (u₂ u₁) * φ u₁) /
        (∫ u₁ in Ioo (0 : ℝ) 1, (φ u₁) ^ 2 / ϕ u₁) := by
  rfl

@[simp, grind =]
theorem twoSpeciesSpeedBoundQuotient_apply (D f : ℝ → ℝ → ℝ) (u₂ φ ϕ : ℝ → ℝ) :
    twoSpeciesSpeedBoundQuotient D f u₂ φ ϕ =
      (∫ u₁ in Ioo (0 : ℝ) 1, D u₁ (u₂ u₁) * f u₁ (u₂ u₁) * φ u₁) /
        (∫ u₁ in Ioo (0 : ℝ) 1, (φ u₁) ^ 2 / ϕ u₁) := by
  rfl

/-- `twoSpeciesSpeedBoundQuotient` equals `scalarSpeedBoundQuotient` evaluated on the effective
scalar diffusivity `q ↦ D q (u₂ q)` and reaction `q ↦ f q (u₂ q)`. -/
theorem twoSpeciesSpeedBoundQuotient_eq_scalarSpeedBoundQuotient
    (D f : ℝ → ℝ → ℝ) (u₂ φ ϕ : ℝ → ℝ) :
    twoSpeciesSpeedBoundQuotient D f u₂ φ ϕ =
      scalarSpeedBoundQuotient (fun q ↦ D q (u₂ q)) (fun q ↦ f q (u₂ q)) φ ϕ := by
  rw [twoSpeciesSpeedBoundQuotient_apply, scalarSpeedBoundQuotient_apply]

/-- Every solution `(v, u₂)` of `IsMultispeciesPhasePlaneODE c D f g v u₂` satisfies
`IsScalarPhasePlaneODE c (fun q ↦ D q (u₂ q)) (fun q ↦ f q (u₂ q)) v`. -/
theorem IsMultispeciesPhasePlaneODE.isScalarPhasePlaneODE {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ} {D f : ℝ → E → ℝ} {g : ℝ → E → E} {v : ℝ → ℝ} {u₂ : ℝ → E}
    (hpp : IsMultispeciesPhasePlaneODE c D f g v u₂) :
    IsScalarPhasePlaneODE c (fun q ↦ D q (u₂ q)) (fun q ↦ f q (u₂ q)) v :=
  fun q hq ↦ ⟨(hpp q hq).1, (hpp q hq).2.1⟩

/-- Exact two-species variational lower bound `twoSpeciesSpeedBoundQuotient D f u₂ φ ϕ ≤ 1 / 2 * c²`
along any phase-plane solution `(v, u₂)` of `IsMultispeciesPhasePlaneODE`. -/
theorem twoSpeciesSpeedBoundQuotient_le_half_sq_speed
    {c : ℝ} {D f g : ℝ → ℝ → ℝ} {v u₂ φ ϕ : ℝ → ℝ}
    (hpp : IsMultispeciesPhasePlaneODE c D f g v u₂)
    (hφ : ∀ u₁ ∈ Ioo (0 : ℝ) 1, HasDerivAt φ (-ϕ u₁) u₁)
    (hϕ_pos : ∀ u₁ ∈ Ioo (0 : ℝ) 1, 0 < ϕ u₁)
    (hint_num : IntegrableOn (fun u₁ ↦ D u₁ (u₂ u₁) * f u₁ (u₂ u₁) * φ u₁) (Ioo (0 : ℝ) 1))
    (hint_den : IntegrableOn (fun u₁ ↦ (φ u₁) ^ 2 / ϕ u₁) (Ioo (0 : ℝ) 1))
    (h0 : Tendsto (fun u₁ ↦ 1 / 2 * φ u₁ * (D u₁ (u₂ u₁)) ^ 2 * (v u₁) ^ 2) (𝓝[>] 0) (𝓝 0))
    (h1 : Tendsto (fun u₁ ↦ 1 / 2 * φ u₁ * (D u₁ (u₂ u₁)) ^ 2 * (v u₁) ^ 2) (𝓝[<] 1) (𝓝 0)) :
    twoSpeciesSpeedBoundQuotient D f u₂ φ ϕ ≤ 1 / 2 * c ^ 2 := by
  rw [twoSpeciesSpeedBoundQuotient_eq_scalarSpeedBoundQuotient]
  exact scalarSpeedBoundQuotient_le_half_sq_speed hpp.isScalarPhasePlaneODE hφ hϕ_pos
    hint_num hint_den h0 h1

/-- Exact attainment of `twoSpeciesSpeedBoundQuotient` at `(attainingTestFunction,
attainingTestNegDeriv)` for `q ↦ D q (u₂ q)` when `0 < c`, `0 < D`, and `0 < v` on `(0, 1)`. -/
theorem twoSpeciesSpeedBoundQuotient_attainingTestFunction_eq_half_sq_speed
    {c u_bar : ℝ} {D f g : ℝ → ℝ → ℝ} {v u₂ : ℝ → ℝ}
    (hpp : IsMultispeciesPhasePlaneODE c D f g v u₂)
    (hc : 0 < c)
    (hD_pos : ∀ u₁ ∈ Ioo (0 : ℝ) 1, 0 < D u₁ (u₂ u₁))
    (hv_pos : ∀ u₁ ∈ Ioo (0 : ℝ) 1, 0 < v u₁)
    (hu_bar : u_bar ∈ Ioo (0 : ℝ) 1)
    (hint_num : IntegrableOn
      (fun u₁ ↦ D u₁ (u₂ u₁) * f u₁ (u₂ u₁) *
        attainingTestFunction c (fun q ↦ D q (u₂ q)) v u_bar u₁)
      (Ioo (0 : ℝ) 1))
    (hint_den : IntegrableOn
      (fun u₁ ↦ (attainingTestFunction c (fun q ↦ D q (u₂ q)) v u_bar u₁) ^ 2 /
        attainingTestNegDeriv c (fun q ↦ D q (u₂ q)) v u_bar u₁)
      (Ioo (0 : ℝ) 1))
    (h0 : Tendsto (fun u₁ ↦ 1 / 2 *
      attainingTestFunction c (fun q ↦ D q (u₂ q)) v u_bar u₁ *
      (D u₁ (u₂ u₁)) ^ 2 * (v u₁) ^ 2) (𝓝[>] 0) (𝓝 0))
    (h1 : Tendsto (fun u₁ ↦ 1 / 2 *
      attainingTestFunction c (fun q ↦ D q (u₂ q)) v u_bar u₁ *
      (D u₁ (u₂ u₁)) ^ 2 * (v u₁) ^ 2) (𝓝[<] 1) (𝓝 0)) :
    twoSpeciesSpeedBoundQuotient D f u₂
      (attainingTestFunction c (fun q ↦ D q (u₂ q)) v u_bar)
      (attainingTestNegDeriv c (fun q ↦ D q (u₂ q)) v u_bar) = 1 / 2 * c ^ 2 := by
  rw [twoSpeciesSpeedBoundQuotient_eq_scalarSpeedBoundQuotient]
  exact scalarSpeedBoundQuotient_attainingTestFunction_eq_half_sq_speed
    hpp.isScalarPhasePlaneODE hc hD_pos hv_pos hu_bar hint_num hint_den h0 h1

/-- Two-species Beta numerator integral
`M(β) = ∫ u₁ in (0, 1), D(u₁, u₂ u₁) * f(u₁, u₂ u₁) * ((1 - u₁) / u₁) ^ β`. -/
noncomputable def twoSpeciesBetaNumerator (D f : ℝ → ℝ → ℝ) (u₂ : ℝ → ℝ) (β : ℝ) : ℝ :=
  ∫ u₁ in Ioo (0 : ℝ) 1, D u₁ (u₂ u₁) * f u₁ (u₂ u₁) * powerRatioTest β u₁

/-- Definitional unfolding of `twoSpeciesBetaNumerator`. -/
theorem twoSpeciesBetaNumerator_def (D f : ℝ → ℝ → ℝ) (u₂ : ℝ → ℝ) (β : ℝ) :
    twoSpeciesBetaNumerator D f u₂ β =
      ∫ u₁ in Ioo (0 : ℝ) 1, D u₁ (u₂ u₁) * f u₁ (u₂ u₁) * powerRatioTest β u₁ := by
  rfl

@[simp, grind =]
theorem twoSpeciesBetaNumerator_apply (D f : ℝ → ℝ → ℝ) (u₂ : ℝ → ℝ) (β : ℝ) :
    twoSpeciesBetaNumerator D f u₂ β =
      ∫ u₁ in Ioo (0 : ℝ) 1, D u₁ (u₂ u₁) * f u₁ (u₂ u₁) * powerRatioTest β u₁ := by
  rfl

/-- Factored integral representation of `twoSpeciesBetaNumerator` using
`u₁ ^ (-β) * (1 - u₁) ^ β` on `(0, 1)`. -/
theorem twoSpeciesBetaNumerator_eq_integral_rpow (D f : ℝ → ℝ → ℝ) (u₂ : ℝ → ℝ) (β : ℝ) :
    twoSpeciesBetaNumerator D f u₂ β =
      ∫ u₁ in Ioo (0 : ℝ) 1, D u₁ (u₂ u₁) * f u₁ (u₂ u₁) * u₁ ^ (-β) * (1 - u₁) ^ β := by
  rw [twoSpeciesBetaNumerator_apply]
  refine setIntegral_congr_fun measurableSet_Ioo fun u₁ hu₁ ↦ ?_
  rw [powerRatioTest_eq_mul_rpow β hu₁]
  ring

/-- Two-species Beta variational functional `G(β) = β * M(β) / B(2 - β, 2 + β)`. -/
noncomputable def twoSpeciesBetaFunctional (D f : ℝ → ℝ → ℝ) (u₂ : ℝ → ℝ) (β : ℝ) : ℝ :=
  β * twoSpeciesBetaNumerator D f u₂ β / ProbabilityTheory.beta (2 - β) (2 + β)

/-- Definitional unfolding of `twoSpeciesBetaFunctional`. -/
theorem twoSpeciesBetaFunctional_def (D f : ℝ → ℝ → ℝ) (u₂ : ℝ → ℝ) (β : ℝ) :
    twoSpeciesBetaFunctional D f u₂ β =
      β * twoSpeciesBetaNumerator D f u₂ β / ProbabilityTheory.beta (2 - β) (2 + β) := by
  rfl

@[simp, grind =]
theorem twoSpeciesBetaFunctional_apply (D f : ℝ → ℝ → ℝ) (u₂ : ℝ → ℝ) (β : ℝ) :
    twoSpeciesBetaFunctional D f u₂ β =
      β * twoSpeciesBetaNumerator D f u₂ β / ProbabilityTheory.beta (2 - β) (2 + β) := by
  rfl

/-- At `β = 0`, `twoSpeciesBetaFunctional D f u₂ 0 = 0`. -/
theorem twoSpeciesBetaFunctional_zero (D f : ℝ → ℝ → ℝ) (u₂ : ℝ → ℝ) :
    twoSpeciesBetaFunctional D f u₂ 0 = 0 := by
  simp

/-- `twoSpeciesBetaFunctional D f u₂` coincides identically with `betaVariationalFunctional` for
the composite diffusivity `q ↦ D q (u₂ q)` and reaction `q ↦ f q (u₂ q)`. -/
theorem twoSpeciesBetaFunctional_eq_betaVariationalFunctional
    (D f : ℝ → ℝ → ℝ) (u₂ : ℝ → ℝ) (β : ℝ) :
    twoSpeciesBetaFunctional D f u₂ β =
      betaVariationalFunctional (fun q ↦ D q (u₂ q)) (fun q ↦ f q (u₂ q)) β := by
  rw [twoSpeciesBetaFunctional_apply, twoSpeciesBetaNumerator_eq_integral_rpow,
    betaVariationalFunctional_apply]

/-- For `β ∈ (0, 2)`, `twoSpeciesBetaFunctional D f u₂ β` coincides with
`twoSpeciesSpeedBoundQuotient D f u₂ (powerRatioTest β) (powerRatioTestNegDeriv β)`. -/
theorem twoSpeciesBetaFunctional_eq_twoSpeciesSpeedBoundQuotient
    (D f : ℝ → ℝ → ℝ) (u₂ : ℝ → ℝ) {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 2) :
    twoSpeciesBetaFunctional D f u₂ β =
      twoSpeciesSpeedBoundQuotient D f u₂ (powerRatioTest β) (powerRatioTestNegDeriv β) := by
  rw [twoSpeciesBetaFunctional_eq_betaVariationalFunctional,
    betaVariationalFunctional_eq_scalarSpeedBoundQuotient _ _ hβ,
    twoSpeciesSpeedBoundQuotient_eq_scalarSpeedBoundQuotient]

/-- Supremum wave-speed lower bound `sup_{β ∈ [0, 2)} G(β) ≤ 1 / 2 * c ^ 2` for any two-species
phase-plane solution `(v, u₂)` satisfying numerator integrability and endpoint vanishing on
`(0, 2)`. -/
theorem sSup_twoSpeciesBetaFunctional_le_half_sq_speed
    {c : ℝ} {D f g : ℝ → ℝ → ℝ} {v u₂ : ℝ → ℝ}
    (hpp : IsMultispeciesPhasePlaneODE c D f g v u₂)
    (hint : ∀ β ∈ Ioo (0 : ℝ) 2,
      IntegrableOn (fun u₁ ↦ D u₁ (u₂ u₁) * f u₁ (u₂ u₁) * u₁ ^ (-β) * (1 - u₁) ^ β)
        (Ioo (0 : ℝ) 1))
    (h0 : ∀ β ∈ Ioo (0 : ℝ) 2,
      Tendsto (fun u₁ ↦ 1 / 2 * powerRatioTest β u₁ * (D u₁ (u₂ u₁)) ^ 2 * (v u₁) ^ 2)
        (𝓝[>] 0) (𝓝 0))
    (h1 : ∀ β ∈ Ioo (0 : ℝ) 2,
      Tendsto (fun u₁ ↦ 1 / 2 * powerRatioTest β u₁ * (D u₁ (u₂ u₁)) ^ 2 * (v u₁) ^ 2)
        (𝓝[<] 1) (𝓝 0)) :
    sSup (twoSpeciesBetaFunctional D f u₂ '' Ico (0 : ℝ) 2) ≤ 1 / 2 * c ^ 2 := by
  have heq : twoSpeciesBetaFunctional D f u₂ =
      betaVariationalFunctional (fun q ↦ D q (u₂ q)) (fun q ↦ f q (u₂ q)) := by
    ext β; exact twoSpeciesBetaFunctional_eq_betaVariationalFunctional D f u₂ β
  rw [heq]
  exact sSup_betaVariationalFunctional_le_half_sq_speed hpp.isScalarPhasePlaneODE hint h0 h1

/-- Endpoint-linear-bound specialization of `sSup_twoSpeciesBetaFunctional_le_half_sq_speed`. -/
theorem sSup_twoSpeciesBetaFunctional_le_half_sq_speed_of_flux_bound
    {c M_f M_p : ℝ} {D f g : ℝ → ℝ → ℝ} {v u₂ : ℝ → ℝ}
    (hpp : IsMultispeciesPhasePlaneODE c D f g v u₂)
    (hmeas : AEStronglyMeasurable (fun u₁ ↦ D u₁ (u₂ u₁) * f u₁ (u₂ u₁))
      (volume.restrict (Ioo (0 : ℝ) 1)))
    (hf_bound : ∀ u₁ ∈ Ioo (0 : ℝ) 1,
      |D u₁ (u₂ u₁) * f u₁ (u₂ u₁)| ≤ M_f * (u₁ * (1 - u₁)))
    (hp_bound : ∀ u₁ ∈ Ioo (0 : ℝ) 1,
      |D u₁ (u₂ u₁) * v u₁| ≤ M_p * (u₁ * (1 - u₁))) :
    sSup (twoSpeciesBetaFunctional D f u₂ '' Ico (0 : ℝ) 2) ≤ 1 / 2 * c ^ 2 := by
  have heq : twoSpeciesBetaFunctional D f u₂ =
      betaVariationalFunctional (fun q ↦ D q (u₂ q)) (fun q ↦ f q (u₂ q)) := by
    ext β; exact twoSpeciesBetaFunctional_eq_betaVariationalFunctional D f u₂ β
  rw [heq]
  exact sSup_betaVariationalFunctional_le_half_sq_speed_of_flux_bound hpp.isScalarPhasePlaneODE
    hmeas hf_bound hp_bound

/-- Explicit evaluation of `twoSpeciesOptimalSlope` on the power-ratio test pair
`(powerRatioTest β, powerRatioTestNegDeriv β)` for `u₁ ∈ (0, 1)` and `β ≠ 0`:
`v*(u₁) = c * u₁ * (1 - u₁) / (β * D(u₁, u₂ u₁))`. -/
theorem twoSpeciesOptimalSlope_powerRatioTest_eq
    {c β : ℝ} (D : ℝ → ℝ → ℝ) (u₂ : ℝ → ℝ) {u₁ : ℝ}
    (hβ : β ≠ 0) (hu₁ : u₁ ∈ Ioo (0 : ℝ) 1) :
    twoSpeciesOptimalSlope c D (powerRatioTest β) (powerRatioTestNegDeriv β) u₂ u₁ =
      c * u₁ * (1 - u₁) / (β * D u₁ (u₂ u₁)) := by
  have hu0 : 0 < u₁ := hu₁.1
  have hu1 : 0 < 1 - u₁ := sub_pos.mpr hu₁.2
  rw [twoSpeciesOptimalSlope_apply, powerRatioTest_eq_mul_rpow β hu₁,
    powerRatioTestNegDeriv_apply]
  have h1 : u₁ ^ (-β) = u₁ ^ (-β - 1) * u₁ := by
    calc u₁ ^ (-β) = u₁ ^ ((-β - 1) + 1) := by congr 1; ring
      _ = u₁ ^ (-β - 1) * u₁ := Real.rpow_add_one hu0.ne' (-β - 1)
  have h2 : (1 - u₁) ^ β = (1 - u₁) ^ (β - 1) * (1 - u₁) := by
    calc (1 - u₁) ^ β = (1 - u₁) ^ ((β - 1) + 1) := by congr 1; ring
      _ = (1 - u₁) ^ (β - 1) * (1 - u₁) := Real.rpow_add_one hu1.ne' (β - 1)
  have hK1 : u₁ ^ (-β - 1) ≠ 0 := (Real.rpow_pos_of_pos hu0 _).ne'
  have hK2 : (1 - u₁) ^ (β - 1) ≠ 0 := (Real.rpow_pos_of_pos hu1 _).ne'
  rw [h1, h2]
  by_cases hD : D u₁ (u₂ u₁) = 0
  · simp [hD]
  · field_simp [hβ, hD, hK1, hK2]

/-- Closed leading-order secondary state ODE right-hand side obtained by substituting
`v* = twoSpeciesOptimalSlope c D (powerRatioTest β) (powerRatioTestNegDeriv β) u₂` into
`-(κ / c) * (u₁ * u₂ u₁ / v*(u₁))` on `u₁ ∈ (0, 1)` when `c ≠ 0`, `β ≠ 0`, and `D ≠ 0`:
`du₂ / du₁ = -(κ * β / c ^ 2) * (D(u₁, u₂ u₁) * u₂ u₁ / (1 - u₁))`. -/
theorem leadingOrder_secondary_ode_powerRatioTest_eq
    {c κ β : ℝ} {D : ℝ → ℝ → ℝ} {u₂ : ℝ → ℝ} {u₁ : ℝ}
    (hc : c ≠ 0) (hβ : β ≠ 0) (hu₁ : u₁ ∈ Ioo (0 : ℝ) 1) (hD : D u₁ (u₂ u₁) ≠ 0) :
    -(κ / c) * (u₁ * u₂ u₁ /
        twoSpeciesOptimalSlope c D (powerRatioTest β) (powerRatioTestNegDeriv β) u₂ u₁) =
      -(κ * β / c ^ 2) * (D u₁ (u₂ u₁) * u₂ u₁ / (1 - u₁)) := by
  have hu0 : u₁ ≠ 0 := hu₁.1.ne'
  have hu1 : 1 - u₁ ≠ 0 := (sub_pos.mpr hu₁.2).ne'
  rw [twoSpeciesOptimalSlope_powerRatioTest_eq D u₂ hβ hu₁]
  field_simp [hc, hβ, hu0, hu1, hD]

end TwoSpeciesVariationalPrinciple

end Papers.arxiv_2603_17601
