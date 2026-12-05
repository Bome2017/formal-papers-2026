module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bodhinanda Chandra, Sachith Dunatunga, Ken
   Kamrin, "Continuum granular flow model with restitution-derived viscoelastic damping",
   arXiv:2604.21448 (v3), https://arxiv.org/abs/2604.21448v3, DOI:
   https://doi.org/10.1103/gcml-wkmk. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.DampedOscillation
public import Papers.arxiv_2604_21448.Constitutive
public import Papers.arxiv_2604_21448.SphericalMode

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Restitution–Viscosity Theory, Contact-Time Branch Cut, and High-Restitution Limit

Formalizes Section 2.2 (lines 388–488, `eq:time_component` through `rem:limit_line` /
`eq:continuum_restitution_f`) together with the spherical-compaction initial condition of Section
4.1 (line 751) and the frequency–damping semicircle law of Section 4.4 (lines 902, 918–922) from
Chandra, Dunatunga, and Kamrin (2026), `arXiv:2604.21448v3`:

1. Temporal damped harmonic oscillator solution via `ODE.underdampedRef` (`eq:time_component`,
   `eq:damping_constants`), semicircle frequency–damping relation, characteristic decay time
   quadratic depth scaling, and spatiotemporal displacement (`eq:displacement_radial_solution`).
2. Initial radial velocity (`eq:velocity_radial_initial`), zero-acceleration contact time `t_c`
   (`eq:contact_time`), release velocity (`eq:velocity_radial_tc`), and amplitude-independent
   continuum restitution (`eq:continuum_restitution_b`).
3. Non-dimensional bulk viscosity (`eq:nondimensional_viscosity`), branch-cut Heaviside formula
   (`eq:continuum_restitution_d`), removable continuity across `ϑ̃ = √2 / π`, strict decrease on
   `[0, 2 / π)`, and critical-damping limit `exp(-2)` matching `ODE.criticalDampedRef`.
4. Stretched-exponential approximation (`eq:continuum_restitution_e`), exact analytical inversion
   with `(2 / 5) ^ (π / 2)`, and closed-form bulk viscosity (`eq:tilde_theta_approx`,
   `eq:bulk_viscosity`).
5. Remark 1 (`rem:limit_line`, `eq:continuum_restitution_f`): formal refutation of the literal
   printed `2 - π^2 ϑ̃^2` equivalence on `(0, √2 / π)`, together with the sharp `4 - π^2 ϑ̃^2`
   repair derived from `t_c = π / ω̃`, exact equivalence with the printed right-hand side,
   high-restitution first-order tangency at `ϑ̃ = 0`, strict underestimation on `(0, 2 / π)`,
   saturation limit `ϑ̃ → 2 / π` as `ℰ → 0⁺`, and exact DEM SDOF analogy.

All declarations are proved under standard Lean axioms.

## Main declarations

- Temporal oscillator and spatiotemporal mode: `primaryWaveSpeed`, `temporalDecayRate`,
  `temporalOscFrequency`, `temporalOscFrequency_semicircle`, `characteristicDecayTime`,
  `characteristicDecayTime_stiffLimit`, `temporalMode`, `temporalMode_satisfies_ode`,
  `radialDisplacementSolution`, `radialVelocitySolution`, `radialAccelerationSolution`.
- Contact time and restitution derivation: `contactTimeSmooth`, `contactTimeAtan`,
  `contactTimeAtan_eq_smooth`, `radialAcceleration_zero_at_contactTime`,
  `contactTimeSmooth_unique_in_halfPeriod`, `radialVelocity_at_zero`,
  `radialVelocity_at_contactTime`, `continuumRestitution_from_velocities`.
- Non-dimensional restitution law and critical damping: `nondimBulkViscosity`, `heavisideStep`,
  `continuumRestitutionExact`, `continuumRestitutionSmooth`,
  `continuumRestitutionExact_eq_smooth`, `tendsto_continuumRestitutionExact_branchPoint`,
  `strictAntiOn_continuumRestitutionSmooth`, `tendsto_continuumRestitutionSmooth_critical`,
  `criticalDamped_restitution_eq_exp_neg_two`.
- Exponential approximation and bulk viscosity closure: `continuumRestitutionApprox`,
  `strictAntiOn_continuumRestitutionApprox`, `nondimBulkViscosityExactInv`,
  `continuumRestitutionApprox_inv_iff`, `nondimBulkViscosityApprox`,
  `bulkViscosityFromRestitution`, `bulkViscosityFromRestitution_eq_density`.
- Remark 1 Case-1 counterexample and sharp repair: `halfPeriodRestitutionPrinted`,
  `halfPeriodViscosityRHS`, `halfPeriodViscosityRHS_comp_printed`,
  `not_equiv_continuum_restitution_f_printed`, `printed_restitution_domain_nonvacuous`,
  `halfPeriodRestitutionRepaired`, `halfPeriod_restitution_from_displacement_zero`,
  `equiv_continuum_restitution_f_repaired`, `hasDerivWithinAt_continuumRestitutionSmooth_zero`,
  `hasDerivWithinAt_halfPeriodRestitutionRepaired_zero`,
  `halfPeriodRestitutionRepaired_lt_smooth`, `tendsto_halfPeriodViscosityRHS_zero_right`,
  `demKelvinVoigtDamping_eq_halfPeriodViscosityRHS`.

## Source correspondence

* `article.tex` (`arXiv:2604.21448v3`):
  - `eq:time_component`, `eq:damping_constants`, `eq:displacement_radial_solution` (lines
    388–413), Section 4.1 (line 751), Section 4.4 (lines 902, 918–922): `primaryWaveSpeed`,
    `temporalDecayRate`, `temporalOscFrequency`, `temporalOscFrequency_semicircle`,
    `characteristicDecayTime`, `temporalMode`, `temporalMode_satisfies_ode`,
    `radialDisplacementSolution`.
  - `eq:velocity_radial_initial`, `eq:contact_time`, `eq:velocity_radial_tc`,
    `eq:continuum_restitution_b` (lines 414–437): `contactTimeSmooth`, `contactTimeAtan`,
    `contactTimeAtan_eq_smooth`, `radialVelocity_at_zero`,
    `radialAcceleration_zero_at_contactTime`, `radialVelocity_at_contactTime`,
    `continuumRestitution_from_velocities`.
  - `eq:nondimensional_viscosity`, `eq:continuum_restitution_d` (lines 439–450):
    `nondimBulkViscosity`, `heavisideStep`, `continuumRestitutionExact`,
    `continuumRestitutionSmooth`, `continuumRestitutionExact_eq_smooth`,
    `strictAntiOn_continuumRestitutionSmooth`, `tendsto_continuumRestitutionSmooth_critical`.
  - `eq:continuum_restitution_e`, `eq:tilde_theta_approx`, `eq:bulk_viscosity` (lines 451–476):
    `continuumRestitutionApprox`, `nondimBulkViscosityExactInv`,
    `continuumRestitutionApprox_inv_iff`, `nondimBulkViscosityApprox`,
    `bulkViscosityFromRestitution`.
  - `rem:limit_line`, `eq:continuum_restitution_f` (lines 477–488):
    `halfPeriodRestitutionPrinted`, `halfPeriodViscosityRHS`,
    `not_equiv_continuum_restitution_f_printed`, `halfPeriodRestitutionRepaired`,
    `equiv_continuum_restitution_f_repaired`, `halfPeriodRestitutionRepaired_lt_smooth`,
    `tendsto_halfPeriodViscosityRHS_zero_right`,
    `demKelvinVoigtDamping_eq_halfPeriodViscosityRHS`.

## Formalization notes

* Remark 1, Eq. `\eqref{eq:continuum_restitution_f}` (`article.tex:480–482`): the printed left-hand
  expression writes `√(2 - π^2 ϑ̃^2)` in place of `√(4 - π^2 ϑ̃^2)` in the denominator of the
  exponent. For every `ϑ̃ ∈ (0, √2 / π)`, substituting the printed left-hand side into the printed
  right-hand side yields `√2 ϑ̃ ≠ ϑ̃` (`halfPeriodViscosityRHS_comp_printed`,
  `not_equiv_continuum_restitution_f_printed`). Evaluating the damped oscillator at the half-period
  `t_c = π / ω̃` yields `√(4 - π^2 ϑ̃^2)` (`halfPeriodRestitutionRepaired`,
  `halfPeriod_restitution_from_displacement_zero`), which restores exact equivalence with the
  printed right-hand side (`equiv_continuum_restitution_f_repaired`), first-order tangency
  `-π^2 / 2` with Eq. `\eqref{eq:continuum_restitution_d}` at `ϑ̃ = 0`, strict underestimation on
  `(0, 2 / π)`, and the saturation limit `2 / π` as `ℰ → 0⁺`. Documented in
  `Papers/arxiv_2604_21448/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2604_21448

open Filter Set
open scoped Topology

/-! ### 1. Temporal Oscillator, Semicircle Relation, and Spatiotemporal Mode -/

/-- Primary (longitudinal P-wave) speed `cp = √(M / ρ)`. -/
def primaryWaveSpeed (M ρ : ℝ) : ℝ := Real.sqrt (M / ρ)

theorem primaryWaveSpeed_def (M ρ : ℝ) : primaryWaveSpeed M ρ = Real.sqrt (M / ρ) := by rfl

@[simp]
theorem primaryWaveSpeed_apply (M ρ : ℝ) : primaryWaveSpeed M ρ = Real.sqrt (M / ρ) := by rfl

/-- Temporal oscillation decay rate `ξ̃ = k^2 ϑ / ρ` (`eq:damping_constants`). -/
def temporalDecayRate (k ϑ ρ : ℝ) : ℝ := k ^ 2 * ϑ / ρ

theorem temporalDecayRate_def (k ϑ ρ : ℝ) : temporalDecayRate k ϑ ρ = k ^ 2 * ϑ / ρ := by rfl

@[simp]
theorem temporalDecayRate_apply (k ϑ ρ : ℝ) : temporalDecayRate k ϑ ρ = k ^ 2 * ϑ / ρ := by rfl

/-- Temporal damped oscillation frequency `ω̃ = (k / 2) √(4 cp^2 - ξ̃ ϑ / ρ)`
(`eq:damping_constants`). -/
def temporalOscFrequency (k cp ξTilde ϑ ρ : ℝ) : ℝ :=
  (k / 2) * Real.sqrt (4 * cp ^ 2 - ξTilde * ϑ / ρ)

theorem temporalOscFrequency_def (k cp ξTilde ϑ ρ : ℝ) :
    temporalOscFrequency k cp ξTilde ϑ ρ =
      (k / 2) * Real.sqrt (4 * cp ^ 2 - ξTilde * ϑ / ρ) := by rfl

@[simp]
theorem temporalOscFrequency_apply (k cp ξTilde ϑ ρ : ℝ) :
    temporalOscFrequency k cp ξTilde ϑ ρ =
      (k / 2) * Real.sqrt (4 * cp ^ 2 - ξTilde * ϑ / ρ) := by rfl

/-- Characteristic exponential decay timescale `τ̃ = 2 / ξ̃ = 2 ρ / (k^2 ϑ)` (Section 4.4,
line 902). -/
def characteristicDecayTime (k ϑ ρ : ℝ) : ℝ := 2 / temporalDecayRate k ϑ ρ

theorem characteristicDecayTime_def (k ϑ ρ : ℝ) :
    characteristicDecayTime k ϑ ρ = 2 / temporalDecayRate k ϑ ρ := by rfl

/-- Quadratic scaling of `characteristicDecayTime` with characteristic domain size `a` under the
leading-order stiff-grain wavenumber `k = π / a`: `τ̃ = 2 ρ a^2 / (π^2 ϑ)`. -/
theorem characteristicDecayTime_stiffLimit {a ϑ ρ : ℝ} (ha : a ≠ 0) (hϑ : ϑ ≠ 0) (hρ : ρ ≠ 0) :
    characteristicDecayTime (Real.pi / a) ϑ ρ = 2 * ρ * a ^ 2 / (Real.pi ^ 2 * ϑ) := by
  rw [characteristicDecayTime_def, temporalDecayRate_def]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [ha, hϑ, hρ, hpi]

/-- Semicircle frequency–damping relation (`article.tex:918–922`, Fig. 12(b)): in the underdamped
regime `ξ̃ ≤ 2 k cp` with `cp = primaryWaveSpeed M ρ`, `(ω̃ / (k cp))^2 + (ξ̃ / (2 k cp))^2 = 1`. -/
theorem temporalOscFrequency_semicircle {k M ϑ ρ : ℝ} (hk : 0 < k) (hM : 0 < M) (hρ : 0 < ρ)
    (hϑ : 0 ≤ ϑ) (hunder : temporalDecayRate k ϑ ρ ≤ 2 * k * primaryWaveSpeed M ρ) :
    let cp := primaryWaveSpeed M ρ
    let ξTilde := temporalDecayRate k ϑ ρ
    let ωTilde := temporalOscFrequency k cp ξTilde ϑ ρ
    ξTilde ^ 2 / 4 + ωTilde ^ 2 = k ^ 2 * M / ρ ∧
      (ωTilde / (k * cp)) ^ 2 + (ξTilde / (2 * k * cp)) ^ 2 = 1 := by
  dsimp only
  set cp := primaryWaveSpeed M ρ
  set ξTilde := temporalDecayRate k ϑ ρ
  have hcp_sq : cp ^ 2 = M / ρ := by
    dsimp [cp]; rw [primaryWaveSpeed_def, Real.sq_sqrt (div_nonneg hM.le hρ.le)]
  have hcp_pos : 0 < cp := by
    dsimp [cp]; rw [primaryWaveSpeed_def]; exact Real.sqrt_pos.mpr (div_pos hM hρ)
  have hξ_nn : 0 ≤ ξTilde := by dsimp [ξTilde]; rw [temporalDecayRate_def]; positivity
  have hξ_prod : ξTilde * ϑ / ρ = ξTilde ^ 2 / k ^ 2 := by
    dsimp [ξTilde]; rw [temporalDecayRate_def]; field_simp [hk.ne', hρ.ne']
  have hrad_nn : 0 ≤ 4 * cp ^ 2 - ξTilde * ϑ / ρ := by
    rw [hξ_prod]
    have hsq : ξTilde ^ 2 ≤ (2 * k * cp) ^ 2 :=
      pow_le_pow_left₀ hξ_nn hunder 2
    have hdiv : ξTilde ^ 2 / k ^ 2 ≤ 4 * cp ^ 2 := by
      rw [div_le_iff₀ (sq_pos_of_pos hk)]; linarith
    linarith
  have hsum : ξTilde ^ 2 / 4 + (temporalOscFrequency k cp ξTilde ϑ ρ) ^ 2 = k ^ 2 * M / ρ := by
    rw [temporalOscFrequency_def, mul_pow, Real.sq_sqrt hrad_nn, hξ_prod, hcp_sq]
    field_simp [hk.ne', hρ.ne']
    ring
  refine ⟨hsum, ?_⟩
  have hkcp : k * cp ≠ 0 := (mul_pos hk hcp_pos).ne'
  have h4 : (k * cp) ^ 2 = k ^ 2 * M / ρ := by rw [mul_pow, hcp_sq]; ring
  calc (temporalOscFrequency k cp ξTilde ϑ ρ / (k * cp)) ^ 2 + (ξTilde / (2 * k * cp)) ^ 2
      = (ξTilde ^ 2 / 4 + (temporalOscFrequency k cp ξTilde ϑ ρ) ^ 2) / (k * cp) ^ 2 := by
          rw [div_pow, div_pow, show (2 * k * cp) ^ 2 = 4 * (k * cp) ^ 2 by ring, ← div_div,
            add_comm, ← add_div]
    _ = 1 := by rw [hsum, ← h4, div_self (pow_ne_zero 2 hkcp)]

/-- Temporal damped oscillator mode `T(t) = A₂ exp(-ξ̃ t / 2) sin(ω̃ t)` (`eq:time_component`),
expressed via canonical `ODE.underdampedRef`. -/
def temporalMode (A₂ ξTilde ωTilde t : ℝ) : ℝ :=
  A₂ * ODE.underdampedRef ξTilde ωTilde 0 t

theorem temporalMode_def (A₂ ξTilde ωTilde t : ℝ) :
    temporalMode A₂ ξTilde ωTilde t = A₂ * ODE.underdampedRef ξTilde ωTilde 0 t := by rfl

@[simp]
theorem temporalMode_apply (A₂ ξTilde ωTilde t : ℝ) :
    temporalMode A₂ ξTilde ωTilde t =
      A₂ * (Real.exp (-ξTilde * t / 2) * Real.sin (ωTilde * t)) := by
  rw [temporalMode_def, ODE.underdampedRef_apply, sub_zero]

/-- Initial displacement condition `T(0) = 0` (`article.tex:393`). -/
theorem temporalMode_zero (A₂ ξTilde ωTilde : ℝ) : temporalMode A₂ ξTilde ωTilde 0 = 0 := by
  rw [temporalMode_def, ODE.underdampedRef_left, mul_zero]

/-- First time derivative of `temporalMode`. -/
theorem hasDerivAt_temporalMode (A₂ ξTilde ωTilde t : ℝ) :
    HasDerivAt (temporalMode A₂ ξTilde ωTilde)
      (A₂ * Real.exp (-ξTilde * t / 2) *
        ((-ξTilde / 2) * Real.sin (ωTilde * t) + ωTilde * Real.cos (ωTilde * t))) t := by
  have h := (ODE.hasDerivAt_underdampedRef ξTilde ωTilde 0 t).const_mul A₂
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ rfl) |>.congr_deriv ?_
  rw [sub_zero]; ring

/-- Second time derivative of `temporalMode`. -/
theorem hasDerivAt_temporalMode_deriv (A₂ ξTilde ωTilde t : ℝ) :
    HasDerivAt
      (fun s ↦ A₂ * Real.exp (-ξTilde * s / 2) *
        ((-ξTilde / 2) * Real.sin (ωTilde * s) + ωTilde * Real.cos (ωTilde * s)))
      (A₂ * Real.exp (-ξTilde * t / 2) *
        (((ξTilde ^ 2 / 4 - ωTilde ^ 2) * Real.sin (ωTilde * t)) -
          ξTilde * ωTilde * Real.cos (ωTilde * t))) t := by
  have h := (ODE.hasDerivAt_underdampedRef_deriv ξTilde ωTilde 0 t).const_mul A₂
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_) |>.congr_deriv ?_
  · dsimp only; rw [sub_zero]; ring
  · rw [ODE.underdampedRef_apply, sub_zero]; ring

/-- `temporalMode` solves the damped temporal ODE `T̈ + (k^2 ϑ / ρ) Ṫ + (k^2 M / ρ) T = 0`
(`article.tex:389`) throughout the underdamped/critical regime. -/
theorem temporalMode_satisfies_ode {A₂ k M ϑ ρ : ℝ} (hk : 0 < k) (hM : 0 < M) (hρ : 0 < ρ)
    (hϑ : 0 ≤ ϑ) (hunder : temporalDecayRate k ϑ ρ ≤ 2 * k * primaryWaveSpeed M ρ) (t : ℝ) :
    let cp := primaryWaveSpeed M ρ
    let ξTilde := temporalDecayRate k ϑ ρ
    let ωTilde := temporalOscFrequency k cp ξTilde ϑ ρ
    let T := temporalMode A₂ ξTilde ωTilde t
    let T' := A₂ * Real.exp (-ξTilde * t / 2) *
      ((-ξTilde / 2) * Real.sin (ωTilde * t) + ωTilde * Real.cos (ωTilde * t))
    let T'' := A₂ * Real.exp (-ξTilde * t / 2) *
      (((ξTilde ^ 2 / 4 - ωTilde ^ 2) * Real.sin (ωTilde * t)) -
        ξTilde * ωTilde * Real.cos (ωTilde * t))
    T'' + k ^ 2 * (ϑ / ρ) * T' + k ^ 2 * (M / ρ) * T = 0 := by
  dsimp only
  obtain ⟨hsum, _⟩ := temporalOscFrequency_semicircle hk hM hρ hϑ hunder
  set cp := primaryWaveSpeed M ρ
  set ξTilde := temporalDecayRate k ϑ ρ
  set ωTilde := temporalOscFrequency k cp ξTilde ϑ ρ
  have hξ : k ^ 2 * (ϑ / ρ) = ξTilde := by
    dsimp [ξTilde]; rw [temporalDecayRate_def]; ring
  have hMρ : k ^ 2 * (M / ρ) = ξTilde ^ 2 / 4 + ωTilde ^ 2 := by
    calc k ^ 2 * (M / ρ) = k ^ 2 * M / ρ := by ring
      _ = ξTilde ^ 2 / 4 + ωTilde ^ 2 := hsum.symm
  rw [temporalMode_apply, hξ, hMρ]
  ring

/-- Combined radial displacement field `u_r(r, t) = A j₁(k r) exp(-ξ̃ t / 2) sin(ω̃ t)`
(`eq:displacement_radial_solution`). -/
def radialDisplacementSolution (A k ξTilde ωTilde r t : ℝ) : ℝ :=
  A * Real.sphericalBesselJ 1 (k * r) * Real.exp (-ξTilde * t / 2) * Real.sin (ωTilde * t)

theorem radialDisplacementSolution_def (A k ξTilde ωTilde r t : ℝ) :
    radialDisplacementSolution A k ξTilde ωTilde r t =
      A * Real.sphericalBesselJ 1 (k * r) * Real.exp (-ξTilde * t / 2) * Real.sin (ωTilde * t) :=
  by rfl

/-- Factorization `radialDisplacementSolution (A₁ * A₂) = radialSpatialMode A₁ * temporalMode A₂`.
-/
theorem radialDisplacementSolution_eq_mul (A₁ A₂ k ξTilde ωTilde r t : ℝ) :
    radialDisplacementSolution (A₁ * A₂) k ξTilde ωTilde r t =
      radialSpatialMode A₁ k r * temporalMode A₂ ξTilde ωTilde t := by
  rw [radialDisplacementSolution_def, radialSpatialMode_apply, temporalMode_apply]
  ring

/-- Radial velocity field `v_r(r, t) = ∂_t u_r(r, t)`. -/
def radialVelocitySolution (A k ξTilde ωTilde r t : ℝ) : ℝ :=
  A * Real.sphericalBesselJ 1 (k * r) * Real.exp (-ξTilde * t / 2) *
    ((-ξTilde / 2) * Real.sin (ωTilde * t) + ωTilde * Real.cos (ωTilde * t))

theorem radialVelocitySolution_def (A k ξTilde ωTilde r t : ℝ) :
    radialVelocitySolution A k ξTilde ωTilde r t =
      A * Real.sphericalBesselJ 1 (k * r) * Real.exp (-ξTilde * t / 2) *
        ((-ξTilde / 2) * Real.sin (ωTilde * t) + ωTilde * Real.cos (ωTilde * t)) := by rfl

/-- Radial acceleration field `a_r(r, t) = ∂_tt u_r(r, t)`. -/
def radialAccelerationSolution (A k ξTilde ωTilde r t : ℝ) : ℝ :=
  A * Real.sphericalBesselJ 1 (k * r) * Real.exp (-ξTilde * t / 2) *
    (((ξTilde ^ 2 / 4 - ωTilde ^ 2) * Real.sin (ωTilde * t)) -
      ξTilde * ωTilde * Real.cos (ωTilde * t))

theorem radialAccelerationSolution_def (A k ξTilde ωTilde r t : ℝ) :
    radialAccelerationSolution A k ξTilde ωTilde r t =
      A * Real.sphericalBesselJ 1 (k * r) * Real.exp (-ξTilde * t / 2) *
        (((ξTilde ^ 2 / 4 - ωTilde ^ 2) * Real.sin (ωTilde * t)) -
          ξTilde * ωTilde * Real.cos (ωTilde * t)) := by rfl

/-- Time derivative of `radialDisplacementSolution` equals `radialVelocitySolution`, and time
derivative of `radialVelocitySolution` equals `radialAccelerationSolution`. -/
theorem hasDerivAt_radialDisplacement_and_velocity (A k ξTilde ωTilde r t : ℝ) :
    HasDerivAt (radialDisplacementSolution A k ξTilde ωTilde r)
        (radialVelocitySolution A k ξTilde ωTilde r t) t ∧
      HasDerivAt (radialVelocitySolution A k ξTilde ωTilde r)
        (radialAccelerationSolution A k ξTilde ωTilde r t) t := by
  set c := A * Real.sphericalBesselJ 1 (k * r)
  have h1 := hasDerivAt_temporalMode c ξTilde ωTilde t
  have h2 := hasDerivAt_temporalMode_deriv c ξTilde ωTilde t
  refine ⟨?_, ?_⟩
  · refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_) |>.congr_deriv ?_
    · simp only [temporalMode_apply, radialDisplacementSolution_def, c]; ring
    · simp only [radialVelocitySolution_def, c]
  · refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_) |>.congr_deriv ?_
    · simp only [radialVelocitySolution_def, c]
    · simp only [radialAccelerationSolution_def, c]

/-! ### 2. Contact Time `t_c`, Release Velocity, and Continuum Restitution -/

/-- Initial radial velocity `v_r(r, 0) = A ω̃ j₁(k r)` (`eq:velocity_radial_initial`, Section 4.1
line 751). -/
theorem radialVelocity_at_zero (A k ξTilde ωTilde r : ℝ) :
    radialVelocitySolution A k ξTilde ωTilde r 0 =
      A * ωTilde * Real.sphericalBesselJ 1 (k * r) := by
  rw [radialVelocitySolution_def]
  simp
  ring

/-- Smooth branch-free contact time `t_c = (π - 2 arctan(ξ̃ / (2 ω̃))) / ω̃`. -/
def contactTimeSmooth (ξTilde ωTilde : ℝ) : ℝ :=
  (Real.pi - 2 * Real.arctan (ξTilde / (2 * ωTilde))) / ωTilde

theorem contactTimeSmooth_def (ξTilde ωTilde : ℝ) :
    contactTimeSmooth ξTilde ωTilde =
      (Real.pi - 2 * Real.arctan (ξTilde / (2 * ωTilde))) / ωTilde := by rfl

/-- Principal-branch arctangent contact-time expression `t_c` from `eq:contact_time`. -/
def contactTimeAtan (ξTilde ωTilde : ℝ) : ℝ :=
  (Real.pi - Real.arctan (4 * ξTilde * ωTilde / (4 * ωTilde ^ 2 - ξTilde ^ 2))) / ωTilde

theorem contactTimeAtan_def (ξTilde ωTilde : ℝ) :
    contactTimeAtan ξTilde ωTilde =
      (Real.pi - Real.arctan (4 * ξTilde * ωTilde / (4 * ωTilde ^ 2 - ξTilde ^ 2))) / ωTilde :=
  by rfl

private lemma arctan_nonneg_of_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ Real.arctan u := by
  rw [← Real.arctan_zero]
  exact Real.arctan_mono hu

private lemma sin_cos_arctan (u : ℝ) :
    0 < Real.cos (Real.arctan u) ∧
      Real.sin (Real.arctan u) = u * Real.cos (Real.arctan u) ∧
      (1 + u ^ 2) * Real.cos (Real.arctan u) ^ 2 = 1 := by
  have hcos : 0 < Real.cos (Real.arctan u) :=
    Real.cos_pos_of_mem_Ioo ⟨Real.neg_pi_div_two_lt_arctan u, Real.arctan_lt_pi_div_two u⟩
  have htan : Real.tan (Real.arctan u) = u := Real.tan_arctan u
  rw [Real.tan_eq_sin_div_cos] at htan
  have hsin : Real.sin (Real.arctan u) = u * Real.cos (Real.arctan u) :=
    (div_eq_iff hcos.ne').mp htan
  have hsq : (1 + u ^ 2) * Real.cos (Real.arctan u) ^ 2 = 1 := by
    have hid := Real.sin_sq_add_cos_sq (Real.arctan u)
    rw [hsin] at hid
    linear_combination hid
  exact ⟨hcos, hsin, hsq⟩

private lemma double_arctan_branch {u : ℝ} (hu : 0 ≤ u) :
    (u < 1 → Real.arctan (2 * u / (1 - u ^ 2)) = 2 * Real.arctan u) ∧
      (1 < u → Real.arctan (2 * u / (u ^ 2 - 1)) = Real.pi - 2 * Real.arctan u) := by
  obtain ⟨hcos, hsin, _⟩ := sin_cos_arctan u
  set φ := Real.arctan u
  have hφ0 : 0 ≤ φ := arctan_nonneg_of_nonneg hu
  have hφ_lt : φ < Real.pi / 2 := Real.arctan_lt_pi_div_two u
  have hsin2 : Real.sin (2 * φ) = 2 * u * Real.cos φ ^ 2 := by
    rw [two_mul, Real.sin_add, hsin]; ring
  have hcos2 : Real.cos (2 * φ) = (1 - u ^ 2) * Real.cos φ ^ 2 := by
    rw [two_mul, Real.cos_add, hsin]; ring
  refine ⟨fun hlt ↦ ?_, fun hgt ↦ ?_⟩
  · have h1u : 0 < 1 - u ^ 2 := by nlinarith
    have hcos2_pos : 0 < Real.cos (2 * φ) := by rw [hcos2]; positivity
    have h2φ_lt : 2 * φ < Real.pi / 2 := by
      by_contra hge
      have hcos_nonpos : Real.cos (2 * φ) ≤ 0 := by
        have hsub : 0 ≤ 2 * φ - Real.pi / 2 := sub_nonneg.mpr (not_lt.mp hge)
        have hlt_pi : 2 * φ - Real.pi / 2 ≤ Real.pi := by linarith [Real.pi_pos]
        have hsin_nn := Real.sin_nonneg_of_nonneg_of_le_pi hsub hlt_pi
        have hceq : Real.cos (2 * φ) = -Real.sin (2 * φ - Real.pi / 2) := by
          conv_lhs => rw [show 2 * φ = (2 * φ - Real.pi / 2) + Real.pi / 2 by ring]
          exact Real.cos_add_pi_div_two _
        linarith
      linarith
    have htan2 : Real.tan (2 * φ) = 2 * u / (1 - u ^ 2) := by
      rw [Real.tan_eq_sin_div_cos, hsin2, hcos2,
        div_eq_div_iff (mul_ne_zero h1u.ne' (pow_ne_zero 2 hcos.ne')) h1u.ne']
      ring
    rw [← htan2]
    exact Real.arctan_tan (by linarith [Real.pi_pos]) h2φ_lt
  · have hu1 : 0 < u ^ 2 - 1 := by nlinarith
    have hcos2_neg : Real.cos (2 * φ) < 0 := by
      rw [hcos2]
      exact mul_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos hcos)
    have h2φ_gt : Real.pi / 2 < 2 * φ := by
      by_contra hle
      have hcos_nn : 0 ≤ Real.cos (2 * φ) :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], not_lt.mp hle⟩
      linarith
    have htan_pi : Real.tan (Real.pi - 2 * φ) = 2 * u / (u ^ 2 - 1) := by
      rw [Real.tan_eq_sin_div_cos, Real.sin_pi_sub, Real.cos_pi_sub, hsin2, hcos2,
        div_eq_div_iff (neg_ne_zero.mpr (mul_ne_zero (by linarith) (pow_ne_zero 2 hcos.ne')))
          hu1.ne']
      ring
    rw [← htan_pi]
    exact Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith)

/-- Agreement of `contactTimeAtan` (`eq:contact_time`) and `contactTimeSmooth` throughout the
principal-branch domain `0 ≤ ξ̃ < 2 ω̃` (`4 ω̃^2 - ξ̃^2 > 0`). -/
theorem contactTimeAtan_eq_smooth {ξTilde ωTilde : ℝ} (hξ : 0 ≤ ξTilde)
    (hlt : ξTilde < 2 * ωTilde) :
    contactTimeAtan ξTilde ωTilde = contactTimeSmooth ξTilde ωTilde := by
  have hω : 0 < ωTilde := by linarith
  set u := ξTilde / (2 * ωTilde)
  have hu0 : 0 ≤ u := div_nonneg hξ (by positivity)
  have hu1 : u < 1 := (div_lt_one (by positivity)).mpr hlt
  have h1u_eq : 1 - u ^ 2 = (4 * ωTilde ^ 2 - ξTilde ^ 2) / (4 * ωTilde ^ 2) := by
    dsimp [u]; rw [div_pow, one_sub_div (by positivity)]; ring
  have h2u_eq : 2 * u = 4 * ξTilde * ωTilde / (4 * ωTilde ^ 2) := by
    dsimp [u]
    rw [eq_div_iff (by positivity : 4 * ωTilde ^ 2 ≠ 0)]
    calc 2 * (ξTilde / (2 * ωTilde)) * (4 * ωTilde ^ 2)
        = (2 * ωTilde * (ξTilde / (2 * ωTilde))) * (4 * ωTilde) := by ring
      _ = 4 * ξTilde * ωTilde := by
          rw [mul_div_cancel₀ _ (by positivity : 2 * ωTilde ≠ 0)]; ring
  have hquot : 4 * ξTilde * ωTilde / (4 * ωTilde ^ 2 - ξTilde ^ 2) = 2 * u / (1 - u ^ 2) := by
    rw [h2u_eq, h1u_eq, div_div_div_cancel_right₀ (by positivity)]
  rw [contactTimeAtan_def, contactTimeSmooth_def, hquot, (double_arctan_branch hu0).1 hu1]

/-- Positivity and half-period upper bound of `contactTimeSmooth`: for `0 ≤ ξ̃` and `0 < ω̃`,
`0 < contactTimeSmooth ξ̃ ω̃ ≤ π / ω̃`, with strict inequality `t_c < π / ω̃` whenever `0 < ξ̃`
(matching `t^{ve}_c < t^e_c` in Fig. 2). -/
theorem contactTimeSmooth_bounds {ξTilde ωTilde : ℝ} (hξ : 0 ≤ ξTilde) (hω : 0 < ωTilde) :
    0 < contactTimeSmooth ξTilde ωTilde ∧
      contactTimeSmooth ξTilde ωTilde ≤ Real.pi / ωTilde ∧
      (0 < ξTilde → contactTimeSmooth ξTilde ωTilde < Real.pi / ωTilde) := by
  rw [contactTimeSmooth_def]
  have hu0 : 0 ≤ ξTilde / (2 * ωTilde) := div_nonneg hξ (by positivity)
  have hφ_lt : Real.arctan (ξTilde / (2 * ωTilde)) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have hφ_nn : 0 ≤ Real.arctan (ξTilde / (2 * ωTilde)) := arctan_nonneg_of_nonneg hu0
  refine ⟨div_pos (by linarith) hω, (div_le_div_iff_of_pos_right hω).mpr (by linarith),
    fun hξ_pos ↦ (div_lt_div_iff_of_pos_right hω).mpr ?_⟩
  have hφ_pos : 0 < Real.arctan (ξTilde / (2 * ωTilde)) := by
    rw [← Real.arctan_zero]
    exact Real.arctan_strictMono (div_pos hξ_pos (by positivity))
  linarith

/-- Radial acceleration vanishes identically at `t_c = contactTimeSmooth ξ̃ ω̃`. -/
theorem radialAcceleration_zero_at_contactTime (A k r : ℝ) {ξTilde ωTilde : ℝ} (hω : 0 < ωTilde) :
    radialAccelerationSolution A k ξTilde ωTilde r (contactTimeSmooth ξTilde ωTilde) = 0 := by
  set u := ξTilde / (2 * ωTilde)
  obtain ⟨_, hsin, _⟩ := sin_cos_arctan u
  set φ := Real.arctan u
  have hωt : ωTilde * contactTimeSmooth ξTilde ωTilde = Real.pi - 2 * φ := by
    rw [contactTimeSmooth_def, mul_div_cancel₀ _ hω.ne']
  have hsin_tc : Real.sin (ωTilde * contactTimeSmooth ξTilde ωTilde) =
      2 * u * Real.cos φ ^ 2 := by
    rw [hωt, Real.sin_pi_sub, two_mul, Real.sin_add, hsin]; ring
  have hcos_tc : Real.cos (ωTilde * contactTimeSmooth ξTilde ωTilde) =
      (u ^ 2 - 1) * Real.cos φ ^ 2 := by
    rw [hωt, Real.cos_pi_sub, two_mul, Real.cos_add, hsin]; ring
  have hξ_eq : ξTilde = 2 * ωTilde * u := by dsimp [u]; rw [mul_div_cancel₀ _ (by positivity)]
  rw [radialAccelerationSolution_def, hsin_tc, hcos_tc, hξ_eq]
  ring

/-- `contactTimeSmooth ξ̃ ω̃` is the unique zero of `radialAccelerationSolution` on `(0, π / ω̃]`
whenever `0 ≤ ξ̃`, `0 < ω̃`, and `A * j₁(k r) ≠ 0`. -/
theorem contactTimeSmooth_unique_in_halfPeriod {A k r ξTilde ωTilde t : ℝ}
    (hAj : A * Real.sphericalBesselJ 1 (k * r) ≠ 0) (hξ : 0 ≤ ξTilde) (hω : 0 < ωTilde)
    (ht : t ∈ Set.Ioc 0 (Real.pi / ωTilde))
    (hacc : radialAccelerationSolution A k ξTilde ωTilde r t = 0) :
    t = contactTimeSmooth ξTilde ωTilde := by
  set u := ξTilde / (2 * ωTilde)
  obtain ⟨hcos, hsin, _⟩ := sin_cos_arctan u
  set φ := Real.arctan u
  have hξ_eq : ξTilde = 2 * ωTilde * u := by dsimp [u]; rw [mul_div_cancel₀ _ (by positivity)]
  rw [radialAccelerationSolution_def] at hacc
  have hexp : Real.exp (-ξTilde * t / 2) ≠ 0 := Real.exp_ne_zero _
  have htrig : ((ξTilde ^ 2 / 4 - ωTilde ^ 2) * Real.sin (ωTilde * t)) -
      ξTilde * ωTilde * Real.cos (ωTilde * t) = 0 :=
    (mul_eq_zero.mp hacc).resolve_left (mul_ne_zero hAj hexp)
  have hsin_shift : Real.sin (ωTilde * t + 2 * φ) = 0 := by
    have hω_sq : ωTilde ^ 2 ≠ 0 := pow_ne_zero 2 hω.ne'
    have hid : ωTilde ^ 2 * Real.sin (ωTilde * t + 2 * φ) =
        -((ξTilde ^ 2 / 4 - ωTilde ^ 2) * Real.sin (ωTilde * t) -
          ξTilde * ωTilde * Real.cos (ωTilde * t)) * Real.cos φ ^ 2 := by
      rw [Real.sin_add, two_mul, Real.sin_add, Real.cos_add, hsin, hξ_eq]
      ring
    have h0 : ωTilde ^ 2 * Real.sin (ωTilde * t + 2 * φ) = 0 := by
      rw [hid, htrig, neg_zero, zero_mul]
    exact (mul_eq_zero.mp h0).resolve_left hω_sq
  have hφ0 : 0 ≤ φ := arctan_nonneg_of_nonneg (div_nonneg hξ (by positivity))
  have hφ_lt : φ < Real.pi / 2 := Real.arctan_lt_pi_div_two u
  have hωt_pos : 0 < ωTilde * t := mul_pos hω ht.1
  have hωt_le : ωTilde * t ≤ Real.pi := by have := (le_div_iff₀ hω).mp ht.2; linarith
  have harg_pos : 0 < ωTilde * t + 2 * φ := by linarith
  have harg_lt : ωTilde * t + 2 * φ < 2 * Real.pi := by linarith
  have harg_eq_pi : ωTilde * t + 2 * φ = Real.pi := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd hsin_shift (Real.sin_pos_of_pos_of_lt_pi harg_pos hlt).ne'
    · have hsub_pos : 0 < ωTilde * t + 2 * φ - Real.pi := by linarith
      have hsub_lt : ωTilde * t + 2 * φ - Real.pi < Real.pi := by linarith
      have hsin_neg : Real.sin (ωTilde * t + 2 * φ) < 0 := by
        have hseq : Real.sin (ωTilde * t + 2 * φ) =
            -Real.sin (ωTilde * t + 2 * φ - Real.pi) := by
          conv_lhs =>
            rw [show ωTilde * t + 2 * φ = (ωTilde * t + 2 * φ - Real.pi) + Real.pi by ring]
          exact Real.sin_add_pi _
        rw [hseq]
        exact neg_lt_zero.mpr (Real.sin_pos_of_pos_of_lt_pi hsub_pos hsub_lt)
      exact absurd hsin_shift hsin_neg.ne
  rw [contactTimeSmooth_def]
  exact (eq_div_iff hω.ne').mpr (by dsimp [φ, u] at harg_eq_pi; linarith)

/-- Exact radial velocity at the release time `t_c = contactTimeSmooth ξ̃ ω̃`:
`v_r(r, t_c) = -A ω̃ j₁(k r) exp(-ξ̃ t_c / 2)` (`eq:velocity_radial_tc`). -/
theorem radialVelocity_at_contactTime (A k r : ℝ) {ξTilde ωTilde : ℝ} (hω : 0 < ωTilde) :
    let tc := contactTimeSmooth ξTilde ωTilde
    radialVelocitySolution A k ξTilde ωTilde r tc =
      -A * ωTilde * Real.sphericalBesselJ 1 (k * r) * Real.exp (-ξTilde * tc / 2) := by
  dsimp only
  set tc := contactTimeSmooth ξTilde ωTilde
  set u := ξTilde / (2 * ωTilde)
  obtain ⟨_, hsin, hsq⟩ := sin_cos_arctan u
  set φ := Real.arctan u
  have hωt : ωTilde * tc = Real.pi - 2 * φ := by
    dsimp [tc]; rw [contactTimeSmooth_def, mul_div_cancel₀ _ hω.ne']
  have hsin_tc : Real.sin (ωTilde * tc) = 2 * u * Real.cos φ ^ 2 := by
    rw [hωt, Real.sin_pi_sub, two_mul, Real.sin_add, hsin]; ring
  have hcos_tc : Real.cos (ωTilde * tc) = (u ^ 2 - 1) * Real.cos φ ^ 2 := by
    rw [hωt, Real.cos_pi_sub, two_mul, Real.cos_add, hsin]; ring
  have hξ_eq : ξTilde = 2 * ωTilde * u := by dsimp [u]; rw [mul_div_cancel₀ _ (by positivity)]
  have hbracket :
      (-ξTilde / 2) * Real.sin (ωTilde * tc) + ωTilde * Real.cos (ωTilde * tc) = -ωTilde := by
    rw [hsin_tc, hcos_tc, hξ_eq]
    linear_combination -ωTilde * hsq
  rw [radialVelocitySolution_def, hbracket]
  ring

/-- Continuum coefficient of restitution `-v_r(a, t_c) / v_r(a, 0)` cancels amplitude `A j₁(k a)`
and yields `eq:continuum_restitution_b`. -/
theorem continuumRestitution_from_velocities {A k a ξTilde ωTilde : ℝ}
    (hA : A ≠ 0) (hj : Real.sphericalBesselJ 1 (k * a) ≠ 0) (hω : 0 < ωTilde) :
    let tc := contactTimeSmooth ξTilde ωTilde;
    -radialVelocitySolution A k ξTilde ωTilde a tc /
        radialVelocitySolution A k ξTilde ωTilde a 0 =
      Real.exp (-(ξTilde / (2 * ωTilde)) *
        (Real.pi - 2 * Real.arctan (ξTilde / (2 * ωTilde)))) := by
  dsimp only
  set tc := contactTimeSmooth ξTilde ωTilde
  rw [radialVelocity_at_contactTime A k a hω, radialVelocity_at_zero]
  have hprod : A * ωTilde * Real.sphericalBesselJ 1 (k * a) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hA hω.ne') hj
  have hmul : -(-A * ωTilde * Real.sphericalBesselJ 1 (k * a) * Real.exp (-ξTilde * tc / 2)) /
      (A * ωTilde * Real.sphericalBesselJ 1 (k * a)) = Real.exp (-ξTilde * tc / 2) := by
    rw [div_eq_iff hprod]; ring
  rw [hmul]
  congr 1
  dsimp [tc]
  rw [contactTimeSmooth_def, div_mul_eq_div_div]
  ring

/-! ### 3. Non-Dimensional Bulk Viscosity, Branch Cut (`eq:continuum_restitution_d`), and Limits -/

/-- Non-dimensional bulk viscosity `ϑ̃ = ϑ / (a √(M ρ))` (`eq:nondimensional_viscosity`). -/
def nondimBulkViscosity (ϑ a M ρ : ℝ) : ℝ :=
  ϑ / (a * Real.sqrt (M * ρ))

theorem nondimBulkViscosity_def (ϑ a M ρ : ℝ) :
    nondimBulkViscosity ϑ a M ρ = ϑ / (a * Real.sqrt (M * ρ)) := by rfl

@[simp]
theorem nondimBulkViscosity_apply (ϑ a M ρ : ℝ) :
    nondimBulkViscosity ϑ a M ρ = ϑ / (a * Real.sqrt (M * ρ)) := by rfl

/-- Right-open Heaviside step function `H(x) = 1` for `x > 0` and `H(x) = 0` for `x ≤ 0`
(`article.tex:449`). -/
def heavisideStep (x : ℝ) : ℝ :=
  if 0 < x then 1 else 0

theorem heavisideStep_def (x : ℝ) : heavisideStep x = if 0 < x then 1 else 0 := by rfl

@[simp]
theorem heavisideStep_apply (x : ℝ) : heavisideStep x = if 0 < x then 1 else 0 := by rfl

/-- Literal branch-cut non-dimensional continuum restitution `ℰ̃(ϑ̃)` from
`eq:continuum_restitution_d`. -/
def continuumRestitutionExact (ϑTilde : ℝ) : ℝ :=
  Real.exp (-(ϑTilde * Real.pi *
    ((1 - heavisideStep (ϑTilde - Real.sqrt 2 / Real.pi)) * Real.pi +
      Real.arctan (ϑTilde * Real.pi * Real.sqrt (4 - ϑTilde ^ 2 * Real.pi ^ 2) /
        (ϑTilde ^ 2 * Real.pi ^ 2 - 2))) /
    Real.sqrt (4 - ϑTilde ^ 2 * Real.pi ^ 2)))

theorem continuumRestitutionExact_def (ϑTilde : ℝ) :
    continuumRestitutionExact ϑTilde =
      Real.exp (-(ϑTilde * Real.pi *
        ((1 - heavisideStep (ϑTilde - Real.sqrt 2 / Real.pi)) * Real.pi +
          Real.arctan (ϑTilde * Real.pi * Real.sqrt (4 - ϑTilde ^ 2 * Real.pi ^ 2) /
            (ϑTilde ^ 2 * Real.pi ^ 2 - 2))) /
        Real.sqrt (4 - ϑTilde ^ 2 * Real.pi ^ 2))) := by rfl

/-- Smooth unified underdamped continuum restitution `ℰ̃(ϑ̃)` free of coordinate branch cuts across
`[0, 2 / π)`. -/
def continuumRestitutionSmooth (ϑTilde : ℝ) : ℝ :=
  let u := Real.pi * ϑTilde / Real.sqrt (4 - Real.pi ^ 2 * ϑTilde ^ 2)
  Real.exp (-(u * (Real.pi - 2 * Real.arctan u)))

theorem continuumRestitutionSmooth_def (ϑTilde : ℝ) :
    continuumRestitutionSmooth ϑTilde =
      let u := Real.pi * ϑTilde / Real.sqrt (4 - Real.pi ^ 2 * ϑTilde ^ 2)
      Real.exp (-(u * (Real.pi - 2 * Real.arctan u))) := by rfl

/-- Elastic limit `ϑ̃ = 0` yields `ℰ = 1` for both `continuumRestitutionExact` and
`continuumRestitutionSmooth`. -/
theorem continuumRestitutionExact_zero :
    continuumRestitutionExact 0 = 1 ∧ continuumRestitutionSmooth 0 = 1 := by
  refine ⟨?_, ?_⟩
  · rw [continuumRestitutionExact_def]
    simp
  · rw [continuumRestitutionSmooth_def]
    simp

private lemma rad_four_pos {x : ℝ} (hx : x ∈ Set.Ico 0 (2 / Real.pi)) :
    0 < 4 - Real.pi ^ 2 * x ^ 2 := by
  have hpx : Real.pi * x < 2 := (lt_div_iff₀' Real.pi_pos).mp hx.2
  have hsq : (Real.pi * x) ^ 2 < 2 ^ 2 :=
    pow_lt_pow_left₀ hpx (mul_nonneg Real.pi_pos.le hx.1) (by decide)
  linarith

/-- Pointwise agreement of `continuumRestitutionExact` (`eq:continuum_restitution_d`) and
`continuumRestitutionSmooth` at every `ϑ̃ ∈ [0, 2 / π)` away from the removable denominator zero
`ϑ̃ = √2 / π`, together with exact derivation from `continuumRestitution_from_velocities` under
`k = π / a` and `ϑ = a √(M ρ) ϑ̃`. -/
theorem continuumRestitutionExact_eq_smooth {ϑTilde : ℝ}
    (hmem : ϑTilde ∈ Set.Ico 0 (2 / Real.pi)) (hne : ϑTilde ≠ Real.sqrt 2 / Real.pi) :
    continuumRestitutionExact ϑTilde = continuumRestitutionSmooth ϑTilde := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hprod_nn : 0 ≤ Real.pi * ϑTilde := mul_nonneg hpi.le hmem.1
  have hrad_pos : 0 < 4 - Real.pi ^ 2 * ϑTilde ^ 2 := rad_four_pos hmem
  have hrad_eq : 4 - ϑTilde ^ 2 * Real.pi ^ 2 = 4 - Real.pi ^ 2 * ϑTilde ^ 2 := by ring
  set s := Real.sqrt (4 - Real.pi ^ 2 * ϑTilde ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hrad_pos
  have hs_sq : s ^ 2 = 4 - Real.pi ^ 2 * ϑTilde ^ 2 := Real.sq_sqrt hrad_pos.le
  set u := Real.pi * ϑTilde / s
  have hu0 : 0 ≤ u := div_nonneg hprod_nn hs_pos.le
  rw [continuumRestitutionExact_def, continuumRestitutionSmooth_def]; dsimp only
  rw [hrad_eq]; congr 1
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hstep : heavisideStep (ϑTilde - Real.sqrt 2 / Real.pi) = 0 := by
      rw [heavisideStep_def]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (sub_nonpos.mpr hlt.le))
    have hsq2 : Real.pi ^ 2 * ϑTilde ^ 2 < 2 := by
      have h1 := pow_lt_pow_left₀ ((lt_div_iff₀' hpi).mp hlt) hprod_nn (by decide : 2 ≠ 0)
      rw [Real.sq_sqrt (by norm_num)] at h1; linarith
    have hu_lt : u < 1 := by
      rw [div_lt_one hs_pos, ← Real.sqrt_sq hprod_nn]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
    have h1u_eq : 1 - u ^ 2 = (2 - ϑTilde ^ 2 * Real.pi ^ 2) * 2 / s ^ 2 := by
      dsimp [u]; rw [div_pow, one_sub_div (pow_ne_zero 2 hs_pos.ne'), hs_sq]; ring
    have h2u_eq : 2 * u = 2 * Real.pi * ϑTilde * s / s ^ 2 := by
      dsimp [u]; rw [sq, mul_div_mul_right _ _ hs_pos.ne']; ring
    have harg : ϑTilde * Real.pi * s / (ϑTilde ^ 2 * Real.pi ^ 2 - 2) = -(2 * u / (1 - u ^ 2)) := by
      rw [h2u_eq, h1u_eq, div_div_div_cancel_right₀ (pow_ne_zero 2 hs_pos.ne'), ← neg_div,
        div_eq_div_iff (by linarith) (by linarith)]
      ring
    rw [hstep, sub_zero, one_mul, harg, Real.arctan_neg, (double_arctan_branch hu0).1 hu_lt]
    dsimp [u]; ring
  · have hstep : heavisideStep (ϑTilde - Real.sqrt 2 / Real.pi) = 1 := by
      rw [heavisideStep_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd (sub_pos.mpr hgt) h
    have hsq2 : 2 < Real.pi ^ 2 * ϑTilde ^ 2 := by
      have h1 := pow_lt_pow_left₀ ((div_lt_iff₀' hpi).mp hgt) (by positivity) (by decide : 2 ≠ 0)
      rw [Real.sq_sqrt (by norm_num)] at h1; linarith
    have hu_gt : 1 < u := by
      rw [one_lt_div hs_pos, ← Real.sqrt_sq hprod_nn]
      exact Real.sqrt_lt_sqrt hrad_pos.le (by linarith)
    have hu1_eq : u ^ 2 - 1 = (ϑTilde ^ 2 * Real.pi ^ 2 - 2) * 2 / s ^ 2 := by
      dsimp [u]; rw [div_pow, div_sub_one (pow_ne_zero 2 hs_pos.ne'), hs_sq]; ring
    have h2u_eq : 2 * u = 2 * Real.pi * ϑTilde * s / s ^ 2 := by
      dsimp [u]; rw [sq, mul_div_mul_right _ _ hs_pos.ne']; ring
    have harg : ϑTilde * Real.pi * s / (ϑTilde ^ 2 * Real.pi ^ 2 - 2) = 2 * u / (u ^ 2 - 1) := by
      rw [h2u_eq, hu1_eq, div_div_div_cancel_right₀ (pow_ne_zero 2 hs_pos.ne'),
        div_eq_div_iff (by linarith) (by linarith)]
      ring
    rw [hstep, sub_self, zero_mul, zero_add, harg, (double_arctan_branch hu0).2 hu_gt]
    dsimp [u]; ring

/-- Under `k = π / a` and `ϑ = a √(M ρ) ϑ̃`, the underdamped ratio `ξ̃ / (2 ω̃)` equals
`π ϑ̃ / √(4 - π^2 ϑ̃^2)` and the mode restitution equals `continuumRestitutionSmooth ϑ̃`. -/
theorem continuumRestitutionSmooth_from_mode {a M ρ ϑTilde : ℝ} (ha : 0 < a) (hM : 0 < M)
    (hρ : 0 < ρ) (hmem : ϑTilde ∈ Set.Ico 0 (2 / Real.pi)) :
    let k := Real.pi / a
    let ϑ := a * Real.sqrt (M * ρ) * ϑTilde
    let cp := primaryWaveSpeed M ρ
    let ξTilde := temporalDecayRate k ϑ ρ
    let ωTilde := temporalOscFrequency k cp ξTilde ϑ ρ
    0 < ωTilde ∧
      ξTilde / (2 * ωTilde) = Real.pi * ϑTilde / Real.sqrt (4 - Real.pi ^ 2 * ϑTilde ^ 2) ∧
      Real.exp (-(ξTilde / (2 * ωTilde)) *
        (Real.pi - 2 * Real.arctan (ξTilde / (2 * ωTilde)))) =
        continuumRestitutionSmooth ϑTilde := by
  dsimp only
  have hpi : 0 < Real.pi := Real.pi_pos
  have hrad_pos : 0 < 4 - Real.pi ^ 2 * ϑTilde ^ 2 := rad_four_pos hmem
  have hcp_sq : primaryWaveSpeed M ρ ^ 2 = M / ρ := by
    rw [primaryWaveSpeed_def, Real.sq_sqrt (div_nonneg hM.le hρ.le)]
  have hsqrt_Mρ : Real.sqrt (M * ρ) ^ 2 = M * ρ := Real.sq_sqrt (mul_pos hM hρ).le
  have hξ_eq : temporalDecayRate (Real.pi / a) (a * Real.sqrt (M * ρ) * ϑTilde) ρ =
      Real.pi ^ 2 * Real.sqrt (M * ρ) * ϑTilde / (a * ρ) := by
    rw [temporalDecayRate_def]; field_simp [ha.ne', hρ.ne']
  have hinside :
      4 * primaryWaveSpeed M ρ ^ 2 -
        temporalDecayRate (Real.pi / a) (a * Real.sqrt (M * ρ) * ϑTilde) ρ *
          (a * Real.sqrt (M * ρ) * ϑTilde) / ρ =
      (M / ρ) * (4 - Real.pi ^ 2 * ϑTilde ^ 2) := by
    rw [hcp_sq, hξ_eq]; field_simp [ha.ne', hρ.ne']
    linear_combination -Real.pi ^ 2 * ϑTilde ^ 2 * hsqrt_Mρ
  have hω_eq :
      temporalOscFrequency (Real.pi / a) (primaryWaveSpeed M ρ)
        (temporalDecayRate (Real.pi / a) (a * Real.sqrt (M * ρ) * ϑTilde) ρ)
        (a * Real.sqrt (M * ρ) * ϑTilde) ρ =
      (Real.pi / (2 * a)) * Real.sqrt (M / ρ) * Real.sqrt (4 - Real.pi ^ 2 * ϑTilde ^ 2) := by
    rw [temporalOscFrequency_def, hinside, Real.sqrt_mul (div_nonneg hM.le hρ.le)]; ring
  have hω_pos : 0 < (Real.pi / (2 * a)) * Real.sqrt (M / ρ) *
      Real.sqrt (4 - Real.pi ^ 2 * ϑTilde ^ 2) :=
    mul_pos (mul_pos (div_pos hpi (mul_pos two_pos ha)) (Real.sqrt_pos.mpr (div_pos hM hρ)))
      (Real.sqrt_pos.mpr hrad_pos)
  have hrat :
      temporalDecayRate (Real.pi / a) (a * Real.sqrt (M * ρ) * ϑTilde) ρ /
        (2 * temporalOscFrequency (Real.pi / a) (primaryWaveSpeed M ρ)
          (temporalDecayRate (Real.pi / a) (a * Real.sqrt (M * ρ) * ϑTilde) ρ)
          (a * Real.sqrt (M * ρ) * ϑTilde) ρ) =
      Real.pi * ϑTilde / Real.sqrt (4 - Real.pi ^ 2 * ϑTilde ^ 2) := by
    rw [hω_eq, hξ_eq]
    have hsqrt_div : Real.sqrt (M * ρ) = Real.sqrt (M / ρ) * ρ := by
      rw [Real.sqrt_mul hM.le, Real.sqrt_div hM.le, div_mul_eq_mul_div,
        eq_div_iff (Real.sqrt_pos.mpr hρ).ne', mul_assoc, Real.mul_self_sqrt hρ.le]
    rw [hsqrt_div]
    field_simp [ha.ne', hρ.ne', hpi.ne', (Real.sqrt_pos.mpr (div_pos hM hρ)).ne',
      (Real.sqrt_pos.mpr hrad_pos).ne']
  refine ⟨by rwa [hω_eq], hrat, ?_⟩
  rw [hrat, continuumRestitutionSmooth_def]; dsimp only; rw [neg_mul]

/-- Removable branch-point continuity of `continuumRestitutionExact` across `ϑ̃ = √2 / π`:
`continuumRestitutionExact ϑ̃ → exp(-π / 2) = continuumRestitutionSmooth (√2 / π)`. -/
theorem tendsto_continuumRestitutionExact_branchPoint :
    continuumRestitutionSmooth (Real.sqrt 2 / Real.pi) = Real.exp (-Real.pi / 2) ∧
      Tendsto continuumRestitutionExact (𝓝[≠] (Real.sqrt 2 / Real.pi))
        (𝓝 (Real.exp (-Real.pi / 2))) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hp : Real.pi * (Real.sqrt 2 / Real.pi) = Real.sqrt 2 := mul_div_cancel₀ _ hpi.ne'
  have hp2 : Real.pi ^ 2 * (Real.sqrt 2 / Real.pi) ^ 2 = 2 := by
    calc Real.pi ^ 2 * (Real.sqrt 2 / Real.pi) ^ 2
        = (Real.pi * (Real.sqrt 2 / Real.pi)) ^ 2 := by ring
      _ = 2 := by rw [hp, Real.sq_sqrt (by norm_num)]
  have hval : continuumRestitutionSmooth (Real.sqrt 2 / Real.pi) = Real.exp (-Real.pi / 2) := by
    rw [continuumRestitutionSmooth_def]; dsimp only
    have htan1 : Real.arctan 1 = Real.pi / 4 := by
      rw [← Real.tan_pi_div_four]; exact Real.arctan_tan (by linarith) (by linarith)
    rw [hp, hp2, show (4 : ℝ) - 2 = 2 by norm_num,
      div_self (Real.sqrt_pos.mpr two_pos).ne', one_mul, htan1]
    congr 1; ring
  have hcont_at : ContinuousAt continuumRestitutionSmooth (Real.sqrt 2 / Real.pi) := by
    have hsqrt_ne : Real.sqrt (4 - Real.pi ^ 2 * (Real.sqrt 2 / Real.pi) ^ 2) ≠ 0 := by
      rw [hp2]; exact Real.sqrt_ne_zero'.mpr (by norm_num)
    have hu_cont : ContinuousAt
        (fun x ↦ Real.pi * x / Real.sqrt (4 - Real.pi ^ 2 * x ^ 2)) (Real.sqrt 2 / Real.pi) := by
      refine (continuousAt_const.mul continuousAt_id).div ?_ hsqrt_ne
      exact Real.continuous_sqrt.continuousAt.comp
        (continuousAt_const.sub (continuousAt_const.mul (continuousAt_id.pow 2)))
    exact Real.continuous_exp.continuousAt.comp
      (hu_cont.mul (continuousAt_const.sub
        (continuousAt_const.mul (Real.continuous_arctan.continuousAt.comp hu_cont)))).neg
  refine ⟨hval, ?_⟩
  have htend_sm : Tendsto continuumRestitutionSmooth (𝓝[≠] (Real.sqrt 2 / Real.pi))
      (𝓝 (Real.exp (-Real.pi / 2))) := by
    rw [← hval]; exact hcont_at.tendsto.mono_left nhdsWithin_le_nhds
  refine htend_sm.congr' ?_
  have hlo : 0 < Real.sqrt 2 / Real.pi := div_pos (Real.sqrt_pos.mpr two_pos) hpi
  have hhi : Real.sqrt 2 / Real.pi < 2 / Real.pi :=
    (div_lt_div_iff_of_pos_right hpi).mpr ((Real.sqrt_lt' two_pos).mpr (by norm_num))
  filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds hlo hhi), self_mem_nhdsWithin] with x hx hne
  exact (continuumRestitutionExact_eq_smooth ⟨hx.1.le, hx.2⟩ hne).symm

private lemma arctan_inv_of_pos {u : ℝ} (hu : 0 < u) :
    Real.arctan u⁻¹ = Real.pi / 2 - Real.arctan u := by
  obtain ⟨hcos, hsin, _⟩ := sin_cos_arctan u
  set φ := Real.arctan u
  have hφ_pos : 0 < φ := by
    rw [← Real.arctan_zero]
    exact Real.arctan_strictMono hu
  have hφ_lt : φ < Real.pi / 2 := Real.arctan_lt_pi_div_two u
  have hsin_pos : 0 < Real.sin φ := by rw [hsin]; exact mul_pos hu hcos
  have htan : Real.tan (Real.pi / 2 - φ) = u⁻¹ := by
    rw [Real.tan_eq_sin_div_cos, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub, hsin,
      div_eq_iff (mul_ne_zero hu.ne' hcos.ne'), inv_mul_cancel_left₀ hu.ne']
  rw [← htan]
  exact Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith)

private lemma tendsto_mul_pi_sub_two_arctan :
    Tendsto (fun u : ℝ ↦ u * (Real.pi - 2 * Real.arctan u)) Filter.atTop (nhds 2) := by
  have hslope : Tendsto (fun s : ℝ ↦ Real.arctan s / s) (𝓝[≠] 0) (nhds 1) := by
    have hs : Tendsto (slope Real.arctan 0) (𝓝[≠] 0) (nhds 1) := by
      simpa using hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_arctan (0 : ℝ))
    have hs' : slope Real.arctan 0 = fun s ↦ Real.arctan s / s := by
      ext s; simp [slope_def_field]
    rwa [hs'] at hs
  have hinv : Tendsto (fun u : ℝ ↦ u⁻¹) Filter.atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_inv_atTop_zero
      (Filter.eventually_of_mem (eventually_gt_atTop 0) fun u hu ↦ inv_ne_zero hu.ne')
  have hcomp := (hslope.comp hinv).const_mul 2
  rw [mul_one] at hcomp
  refine hcomp.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  dsimp only [Function.comp_def]
  rw [arctan_inv_of_pos hu, div_inv_eq_mul]
  ring

private lemma strictMono_mul_pi_sub_two_arctan :
    StrictMonoOn (fun u : ℝ ↦ u * (Real.pi - 2 * Real.arctan u)) (Set.Ici 0) := by
  let g : ℝ → ℝ := fun u ↦ u * (Real.pi - 2 * Real.arctan u)
  let g' : ℝ → ℝ := fun u ↦ (Real.pi - 2 * Real.arctan u) - 2 * u / (1 + u ^ 2)
  have hd_sub : ∀ u : ℝ, HasDerivAt (fun s ↦ Real.pi - 2 * Real.arctan s)
      (-(2 / (1 + u ^ 2))) u := fun u ↦ by
    have h1 : HasDerivAt Real.arctan (1 / (1 + u ^ 2)) u := by
      simpa [one_div] using Real.hasDerivAt_arctan u
    exact ((hasDerivAt_const u Real.pi).sub (h1.const_mul 2)).congr_deriv (by ring)
  have hg_deriv : ∀ u : ℝ, HasDerivAt g (g' u) u := fun u ↦ by
    refine ((hasDerivAt_id' u).mul (hd_sub u)).congr_deriv ?_
    dsimp only [g']; ring
  have hg'_deriv : ∀ u : ℝ, HasDerivAt g' (-4 / (1 + u ^ 2) ^ 2) u := fun u ↦ by
    have h1 : 1 + u ^ 2 ≠ 0 := by positivity
    have hd_num : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 u := by
      simpa using (hasDerivAt_id' u).const_mul (2 : ℝ)
    have hd_den : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * u) u := by
      simpa using (hasDerivAt_pow 2 u).const_add (1 : ℝ)
    refine ((hd_sub u).sub (hd_num.div hd_den h1)).congr_deriv ?_
    calc -(2 / (1 + u ^ 2)) - (2 * (1 + u ^ 2) - 2 * u * (2 * u)) / (1 + u ^ 2) ^ 2
        = (-2 * (1 + u ^ 2)) / (1 + u ^ 2) ^ 2 -
            (2 * (1 + u ^ 2) - 2 * u * (2 * u)) / (1 + u ^ 2) ^ 2 := by
          congr 1; rw [← neg_div, div_eq_div_iff h1 (pow_ne_zero 2 h1)]; ring
      _ = -4 / (1 + u ^ 2) ^ 2 := by rw [← sub_div]; ring
  have hg'_anti : StrictAnti g' := fun a b hab ↦
    strictAntiOn_of_deriv_neg convex_univ
      (fun u _ ↦ (hg'_deriv u).continuousAt.continuousWithinAt)
      (fun u _ ↦ by
        rw [(hg'_deriv u).deriv]
        exact div_neg_of_neg_of_pos (by norm_num) (by positivity))
      trivial trivial hab
  have hg'_lim : Tendsto g' Filter.atTop (nhds 0) := by
    have h1 : Tendsto (fun u : ℝ ↦ Real.pi - 2 * Real.arctan u) Filter.atTop (nhds 0) := by
      have hat : Tendsto Real.arctan Filter.atTop (nhds (Real.pi / 2)) :=
        tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop
      have h := (tendsto_const_nhds (x := Real.pi)).sub (hat.const_mul (2 : ℝ))
      have h0 : Real.pi - 2 * (Real.pi / 2) = 0 := by ring
      rwa [h0] at h
    have h2 : Tendsto (fun u : ℝ ↦ 2 * u / (1 + u ^ 2)) Filter.atTop (nhds 0) := by
      have hinv2 : Tendsto (fun u : ℝ ↦ 2 * u⁻¹) Filter.atTop (nhds 0) := by
        simpa using
          (tendsto_inv_atTop_zero : Tendsto (fun u : ℝ ↦ u⁻¹) Filter.atTop (nhds 0)).const_mul 2
      refine squeeze_zero' (eventually_ge_atTop (1 : ℝ) |>.mono fun u hu ↦ by positivity)
        (eventually_ge_atTop (1 : ℝ) |>.mono fun u hu ↦ ?_) hinv2
      have hu_pos : 0 < u := by linarith
      rw [div_le_iff₀ (by positivity)]
      calc 2 * u = 2 * u⁻¹ * u ^ 2 := by rw [sq, mul_assoc, inv_mul_cancel_left₀ hu_pos.ne']
        _ ≤ 2 * u⁻¹ * (1 + u ^ 2) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hsub := h1.sub h2
    rwa [sub_zero] at hsub
  have hg'_pos : ∀ u : ℝ, 0 < g' u := fun u ↦ by
    by_contra hle
    have hlt_u1 : g' (u + 1) < g' u := hg'_anti (by linarith)
    have hneg : g' (u + 1) < 0 := lt_of_lt_of_le hlt_u1 (not_lt.mp hle)
    have hev : ∀ᶠ x in Filter.atTop, g' x < g' (u + 1) :=
      (eventually_gt_atTop (u + 1)).mono fun x hx ↦ hg'_anti hx
    have hge : ∀ᶠ x in Filter.atTop, g' (u + 1) / 2 ≤ g' x := by
      have hmem := hg'_lim.eventually (Ioo_mem_nhds (by linarith : g' (u + 1) / 2 < 0) one_pos)
      exact hmem.mono fun x hx ↦ hx.1.le
    obtain ⟨x, hx1, hx2⟩ := (hev.and hge).exists
    linarith
  exact strictMonoOn_of_deriv_pos (convex_Ici 0)
    (fun u _ ↦ (hg_deriv u).continuousAt.continuousWithinAt)
    fun u _ ↦ by rw [(hg_deriv u).deriv]; exact hg'_pos u

/-- `continuumRestitutionSmooth` is strictly decreasing (`StrictAntiOn`) on `[0, 2 / π)`. -/
theorem strictAntiOn_continuumRestitutionSmooth :
    StrictAntiOn continuumRestitutionSmooth (Set.Ico 0 (2 / Real.pi)) := by
  intro x hx y hy hxy
  have hpi : 0 < Real.pi := Real.pi_pos
  have hx_lt2 : Real.pi * x < 2 := (lt_div_iff₀' hpi).mp hx.2
  have hy_lt2 : Real.pi * y < 2 := (lt_div_iff₀' hpi).mp hy.2
  have hx_rad : 0 < 4 - Real.pi ^ 2 * x ^ 2 := by
    have : (Real.pi * x) ^ 2 < 2 ^ 2 :=
      pow_lt_pow_left₀ hx_lt2 (mul_nonneg hpi.le hx.1) (by decide)
    linarith
  have hy_rad : 0 < 4 - Real.pi ^ 2 * y ^ 2 := by
    have : (Real.pi * y) ^ 2 < 2 ^ 2 :=
      pow_lt_pow_left₀ hy_lt2 (mul_nonneg hpi.le hy.1) (by decide)
    linarith
  set ux := Real.pi * x / Real.sqrt (4 - Real.pi ^ 2 * x ^ 2)
  set uy := Real.pi * y / Real.sqrt (4 - Real.pi ^ 2 * y ^ 2)
  have hux_nn : 0 ≤ ux := div_nonneg (mul_nonneg hpi.le hx.1) (Real.sqrt_nonneg _)
  have huy_nn : 0 ≤ uy := div_nonneg (mul_nonneg hpi.le hy.1) (Real.sqrt_nonneg _)
  have hu_lt : ux < uy := by
    have hx_lt_y_sq : x ^ 2 < y ^ 2 := pow_lt_pow_left₀ hxy hx.1 (by decide)
    have hrad_le : 4 - Real.pi ^ 2 * y ^ 2 ≤ 4 - Real.pi ^ 2 * x ^ 2 := by nlinarith
    have hsqrt_le : Real.sqrt (4 - Real.pi ^ 2 * y ^ 2) ≤ Real.sqrt (4 - Real.pi ^ 2 * x ^ 2) :=
      Real.sqrt_le_sqrt hrad_le
    calc ux = Real.pi * x / Real.sqrt (4 - Real.pi ^ 2 * x ^ 2) := rfl
      _ ≤ Real.pi * x / Real.sqrt (4 - Real.pi ^ 2 * y ^ 2) :=
          div_le_div_of_nonneg_left (mul_nonneg hpi.le hx.1) (Real.sqrt_pos.mpr hy_rad) hsqrt_le
      _ < Real.pi * y / Real.sqrt (4 - Real.pi ^ 2 * y ^ 2) :=
          (div_lt_div_iff_of_pos_right (Real.sqrt_pos.mpr hy_rad)).mpr
            (mul_lt_mul_of_pos_left hxy hpi)
  have hg_lt := strictMono_mul_pi_sub_two_arctan hux_nn huy_nn hu_lt
  rw [continuumRestitutionSmooth_def, continuumRestitutionSmooth_def]
  exact Real.exp_lt_exp.mpr (neg_lt_neg hg_lt)

/-- Critical-damping limit: as `ϑ̃ → (2 / π)⁻`, `continuumRestitutionSmooth ϑ̃ → exp(-2)`. -/
theorem tendsto_continuumRestitutionSmooth_critical :
    Tendsto continuumRestitutionSmooth (𝓝[<] (2 / Real.pi)) (𝓝 (Real.exp (-2))) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hrad_lim : Tendsto (fun x : ℝ ↦ 4 - Real.pi ^ 2 * x ^ 2) (𝓝[<] (2 / Real.pi)) (𝓝[>] 0) := by
    have h0 : Tendsto (fun x : ℝ ↦ 4 - Real.pi ^ 2 * x ^ 2) (𝓝[<] (2 / Real.pi)) (nhds 0) := by
      have hc : Continuous (fun x : ℝ ↦ 4 - Real.pi ^ 2 * x ^ 2) := by fun_prop
      have hval : 4 - Real.pi ^ 2 * (2 / Real.pi) ^ 2 = 0 := by field_simp [hpi.ne']; ring
      simpa [hval] using (hc.tendsto (2 / Real.pi)).mono_left nhdsWithin_le_nhds
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h0 ?_
    have hmem : Set.Ioo 0 (2 / Real.pi) ∈ 𝓝[<] (2 / Real.pi) :=
      Ioo_mem_nhdsLT (div_pos two_pos hpi)
    filter_upwards [hmem] with x hx
    exact rad_four_pos ⟨hx.1.le, hx.2⟩
  have hsqrt_lim : Tendsto (fun x : ℝ ↦ Real.sqrt (4 - Real.pi ^ 2 * x ^ 2))
      (𝓝[<] (2 / Real.pi)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc := (Real.continuous_sqrt.tendsto 0).comp
        (tendsto_nhds_of_tendsto_nhdsWithin hrad_lim)
      rwa [Real.sqrt_zero] at hc
    · filter_upwards [hrad_lim.eventually self_mem_nhdsWithin] with x hx
      exact Real.sqrt_pos.mpr hx
  have hinv_sqrt : Tendsto (fun x : ℝ ↦ (Real.sqrt (4 - Real.pi ^ 2 * x ^ 2))⁻¹)
      (𝓝[<] (2 / Real.pi)) Filter.atTop :=
    tendsto_inv_nhdsGT_zero.comp hsqrt_lim
  have hnum_lim : Tendsto (fun x : ℝ ↦ Real.pi * x) (𝓝[<] (2 / Real.pi)) (nhds 2) := by
    have hc : Continuous (fun x : ℝ ↦ Real.pi * x) := by fun_prop
    have hv : Real.pi * (2 / Real.pi) = 2 := mul_div_cancel₀ _ hpi.ne'
    simpa [hv] using (hc.tendsto (2 / Real.pi)).mono_left nhdsWithin_le_nhds
  have hu_atTop : Tendsto (fun x : ℝ ↦ Real.pi * x / Real.sqrt (4 - Real.pi ^ 2 * x ^ 2))
      (𝓝[<] (2 / Real.pi)) Filter.atTop := by
    simpa [div_eq_mul_inv] using hnum_lim.pos_mul_atTop two_pos hinv_sqrt
  have hexp_lim := Real.continuous_exp.continuousAt.tendsto.comp
    (tendsto_mul_pi_sub_two_arctan.comp hu_atTop).neg
  exact hexp_lim.congr fun x ↦ (continuumRestitutionSmooth_def x).symm

/-- Exact critical-damping restitution from `ODE.criticalDampedRef`: at critical damping
`c = ξ̃ > 0`, `T(t) = A₂ t exp(-c t / 2)` has unique zero acceleration at `t_c = 4 / c`, where
`-Ṫ(t_c) / Ṫ(0) = exp(-2)`. -/
theorem criticalDamped_restitution_eq_exp_neg_two {A₂ c : ℝ} (hA : A₂ ≠ 0) (hc : 0 < c) :
    let T := fun t ↦ A₂ * ODE.criticalDampedRef c t
    let T' := fun t ↦ A₂ * (1 - c * t / 2) * Real.exp (-c * t / 2)
    let T'' := fun t ↦ A₂ * (c ^ 2 * t / 4 - c) * Real.exp (-c * t / 2)
    let tc := 4 / c
    (∀ t, HasDerivAt T (T' t) t) ∧
      (∀ t, HasDerivAt T' (T'' t) t) ∧
      T'' tc = 0 ∧
      -T' tc / T' 0 = Real.exp (-2) := by
  dsimp only
  have hexp_at : ∀ t, HasDerivAt (fun s ↦ Real.exp (-c * s / 2))
      ((-c / 2) * Real.exp (-c * t / 2)) t := fun t ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ -c * s / 2) (-c / 2) t := by
      refine (((hasDerivAt_id' t).const_mul (-c)).div_const 2).congr_deriv ?_; ring
    refine ((Real.hasDerivAt_exp (-c * t / 2)).comp t hlin).congr_deriv ?_; ring
  have hd1 : ∀ t, HasDerivAt (fun s ↦ A₂ * ODE.criticalDampedRef c s)
      (A₂ * (1 - c * t / 2) * Real.exp (-c * t / 2)) t := fun t ↦ by
    have hprod := ((hasDerivAt_id' t).mul (hexp_at t)).const_mul A₂
    refine hprod.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_) |>.congr_deriv ?_
    · simp only [ODE.criticalDampedRef_apply, Pi.mul_apply]
    · ring
  have hd2 : ∀ t, HasDerivAt (fun s ↦ A₂ * (1 - c * s / 2) * Real.exp (-c * s / 2))
      (A₂ * (c ^ 2 * t / 4 - c) * Real.exp (-c * t / 2)) t := fun t ↦ by
    have hlin1 : HasDerivAt (fun s : ℝ ↦ A₂ * (1 - c * s / 2)) (-A₂ * c / 2) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ c * s / 2) (c / 2) t := by
        refine (((hasDerivAt_id' t).const_mul c).div_const 2).congr_deriv ?_; ring
      refine ((hasDerivAt_const t (1 : ℝ)).sub h1 |>.const_mul A₂).congr_deriv ?_; ring
    refine (hlin1.mul (hexp_at t)).congr_deriv ?_; ring
  refine ⟨hd1, hd2, ?_, ?_⟩
  · have h0 : c ^ 2 * (4 / c) / 4 - c = 0 := by
      rw [sq, mul_assoc, mul_div_cancel₀ _ hc.ne', mul_div_cancel_right₀ _ (by norm_num), sub_self]
    rw [h0, mul_zero, zero_mul]
  · have hexp_tc : -c * (4 / c) / 2 = -2 := by
      rw [neg_mul, mul_div_cancel₀ _ hc.ne']; norm_num
    have h1_tc : 1 - c * (4 / c) / 2 = -1 := by
      rw [mul_div_cancel₀ _ hc.ne']; norm_num
    rw [hexp_tc, h1_tc]
    simp only [mul_zero, zero_div, sub_zero, mul_one, Real.exp_zero]
    rw [div_eq_iff hA]; ring

/-! ### 4. Stretched-Exponential Approximation and Bulk Viscosity Closure -/

/-- Stretched-exponential continuum restitution approximation `exp(-(5 / 2) ϑ̃^(2 / π))`
(`eq:continuum_restitution_e`). -/
def continuumRestitutionApprox (ϑTilde : ℝ) : ℝ :=
  Real.exp (-(5 / 2 : ℝ) * ϑTilde ^ (2 / Real.pi))

theorem continuumRestitutionApprox_def (ϑTilde : ℝ) :
    continuumRestitutionApprox ϑTilde = Real.exp (-(5 / 2 : ℝ) * ϑTilde ^ (2 / Real.pi)) := by rfl

@[simp]
theorem continuumRestitutionApprox_apply (ϑTilde : ℝ) :
    continuumRestitutionApprox ϑTilde = Real.exp (-(5 / 2 : ℝ) * ϑTilde ^ (2 / Real.pi)) := by rfl

/-- Boundary value `continuumRestitutionApprox 0 = 1` and strict decrease on `[0, ∞)`. -/
theorem strictAntiOn_continuumRestitutionApprox :
    continuumRestitutionApprox 0 = 1 ∧
      StrictAntiOn continuumRestitutionApprox (Set.Ici 0) := by
  have hp : 0 < 2 / Real.pi := div_pos two_pos Real.pi_pos
  refine ⟨by rw [continuumRestitutionApprox_def, Real.zero_rpow hp.ne', mul_zero, Real.exp_zero],
    fun x hx y hy hxy ↦ ?_⟩
  rw [continuumRestitutionApprox_def, continuumRestitutionApprox_def, Real.exp_lt_exp]
  have hrpow : x ^ (2 / Real.pi) < y ^ (2 / Real.pi) := Real.rpow_lt_rpow hx hxy hp
  linarith

/-- Exact analytical inverse `(2 / 5) ^ (π / 2) * |ln ℰ| ^ (π / 2)` of
`continuumRestitutionApprox`. -/
def nondimBulkViscosityExactInv (E : ℝ) : ℝ :=
  (2 / 5 : ℝ) ^ (Real.pi / 2) * |Real.log E| ^ (Real.pi / 2)

theorem nondimBulkViscosityExactInv_def (E : ℝ) :
    nondimBulkViscosityExactInv E =
      (2 / 5 : ℝ) ^ (Real.pi / 2) * |Real.log E| ^ (Real.pi / 2) := by rfl

/-- Two-sided exact equivalence
`ℰ = continuumRestitutionApprox ϑ̃ ↔ ϑ̃ = nondimBulkViscosityExactInv ℰ` for `ϑ̃ ≥ 0` and
`ℰ ∈ (0, 1]`. -/
theorem continuumRestitutionApprox_inv_iff {ϑTilde E : ℝ} (hϑ : 0 ≤ ϑTilde)
    (hE : E ∈ Set.Ioc 0 1) :
    E = continuumRestitutionApprox ϑTilde ↔ ϑTilde = nondimBulkViscosityExactInv E := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hexp_prod : (2 / Real.pi) * (Real.pi / 2) = 1 := by field_simp [hpi]
  have hexp_prod' : (Real.pi / 2) * (2 / Real.pi) = 1 := by field_simp [hpi]
  constructor
  · intro h
    have hlog : Real.log E = -(5 / 2 : ℝ) * ϑTilde ^ (2 / Real.pi) := by
      rw [h, continuumRestitutionApprox_def, Real.log_exp]
    have hrpow_nn : 0 ≤ ϑTilde ^ (2 / Real.pi) := Real.rpow_nonneg hϑ _
    have habs : |Real.log E| = (5 / 2 : ℝ) * ϑTilde ^ (2 / Real.pi) := by
      rw [hlog, show -(5 / 2 : ℝ) * ϑTilde ^ (2 / Real.pi) =
        -((5 / 2 : ℝ) * ϑTilde ^ (2 / Real.pi)) by ring, abs_neg,
        abs_of_nonneg (mul_nonneg (by norm_num) hrpow_nn)]
    rw [nondimBulkViscosityExactInv_def, habs,
      ← Real.mul_rpow (by norm_num) (mul_nonneg (by norm_num) hrpow_nn)]
    have hcancel : (2 / 5 : ℝ) * ((5 / 2 : ℝ) * ϑTilde ^ (2 / Real.pi)) =
        ϑTilde ^ (2 / Real.pi) := by ring
    rw [hcancel, ← Real.rpow_mul hϑ, hexp_prod, Real.rpow_one]
  · intro h
    have hlog_nonpos : Real.log E ≤ 0 := Real.log_nonpos hE.1.le hE.2
    have habs : |Real.log E| = -Real.log E := abs_of_nonpos hlog_nonpos
    rw [h, continuumRestitutionApprox_def, nondimBulkViscosityExactInv_def,
      Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (abs_nonneg _), hexp_prod',
      Real.rpow_one, Real.rpow_one, habs]
    have hlin : -(5 / 2 : ℝ) * ((2 / 5 : ℝ) * -Real.log E) = Real.log E := by ring
    rw [hlin, Real.exp_log hE.1]

/-- Three-significant-digit rounded non-dimensional viscosity `0.237 |ln ℰ| ^ (π / 2)`
(`eq:tilde_theta_approx`). -/
def nondimBulkViscosityApprox (E : ℝ) : ℝ :=
  (237 / 1000 : ℝ) * |Real.log E| ^ (Real.pi / 2)

theorem nondimBulkViscosityApprox_def (E : ℝ) :
    nondimBulkViscosityApprox E = (237 / 1000 : ℝ) * |Real.log E| ^ (Real.pi / 2) := by rfl

@[simp]
theorem nondimBulkViscosityApprox_apply (E : ℝ) :
    nondimBulkViscosityApprox E = (237 / 1000 : ℝ) * |Real.log E| ^ (Real.pi / 2) := by rfl

/-- Continuum bulk viscosity closure `ϑ = 0.237 d √(M φ ρs) |ln e| ^ (π / 2)`
(`eq:bulk_viscosity`). -/
def bulkViscosityFromRestitution (d M φ ρs e : ℝ) : ℝ :=
  (237 / 1000 : ℝ) * d * Real.sqrt (M * φ * ρs) * |Real.log e| ^ (Real.pi / 2)

theorem bulkViscosityFromRestitution_def (d M φ ρs e : ℝ) :
    bulkViscosityFromRestitution d M φ ρs e =
      (237 / 1000 : ℝ) * d * Real.sqrt (M * φ * ρs) * |Real.log e| ^ (Real.pi / 2) := by rfl

@[simp]
theorem bulkViscosityFromRestitution_apply (d M φ ρs e : ℝ) :
    bulkViscosityFromRestitution d M φ ρs e =
      (237 / 1000 : ℝ) * d * Real.sqrt (M * φ * ρs) * |Real.log e| ^ (Real.pi / 2) := by rfl

/-- Consistency between `bulkViscosityFromRestitution`, `nondimBulkViscosityApprox` at `a = d`,
and the bulk-density form in Table 1 (`ρ = φ ρs`, `article.tex:587`), plus non-negativity. -/
theorem bulkViscosityFromRestitution_eq_density {d M φ ρs ρ e : ℝ} (hd : 0 ≤ d)
    (hρ : ρ = φ * ρs) :
    0 ≤ bulkViscosityFromRestitution d M φ ρs e ∧
      bulkViscosityFromRestitution d M φ ρs e =
        d * Real.sqrt (M * ρ) * nondimBulkViscosityApprox e := by
  rw [bulkViscosityFromRestitution_def, nondimBulkViscosityApprox_def, hρ]
  have hmul : M * (φ * ρs) = M * φ * ρs := by ring
  rw [hmul]
  refine ⟨?_, by ring⟩
  have hrpow : 0 ≤ |Real.log e| ^ (Real.pi / 2) := Real.rpow_nonneg (abs_nonneg _) _
  positivity

/-! ### 5. Remark 1 (`eq:continuum_restitution_f`): Disproof of Printed LHS and Sharp Repair -/

/-- Literal printed left-hand expression `exp(-π^2 ϑ̃ / √(2 - π^2 ϑ̃^2))` of
`eq:continuum_restitution_f` (`article.tex:481`). -/
def halfPeriodRestitutionPrinted (ϑTilde : ℝ) : ℝ :=
  Real.exp (-(Real.pi ^ 2 * ϑTilde / Real.sqrt (2 - Real.pi ^ 2 * ϑTilde ^ 2)))

theorem halfPeriodRestitutionPrinted_def (ϑTilde : ℝ) :
    halfPeriodRestitutionPrinted ϑTilde =
      Real.exp (-(Real.pi ^ 2 * ϑTilde / Real.sqrt (2 - Real.pi ^ 2 * ϑTilde ^ 2))) := by rfl

/-- Printed right-hand expression `2 |ln ℰ| / (π √(π^2 + (ln ℰ)^2))` of
`eq:continuum_restitution_f` (`article.tex:481`). -/
def halfPeriodViscosityRHS (E : ℝ) : ℝ :=
  2 * |Real.log E| / (Real.pi * Real.sqrt (Real.pi ^ 2 + Real.log E ^ 2))

theorem halfPeriodViscosityRHS_def (E : ℝ) :
    halfPeriodViscosityRHS E =
      2 * |Real.log E| / (Real.pi * Real.sqrt (Real.pi ^ 2 + Real.log E ^ 2)) := by rfl

/-- Non-vacuity of the positive interior parameter domain `ϑ̃ ∈ (0, √2 / π)` and `ℰ ∈ (0, 1)` for
the Remark 1 relation. -/
theorem printed_restitution_domain_nonvacuous :
    ∃ ϑTilde E : ℝ, ϑTilde ∈ Set.Ioo 0 (Real.sqrt 2 / Real.pi) ∧ E ∈ Set.Ioo 0 1 ∧
      E = halfPeriodRestitutionPrinted ϑTilde := by
  let ϑTilde := 1 / Real.pi
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1_lt : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt zero_le_one]; norm_num
  have hmem : ϑTilde ∈ Set.Ioo 0 (Real.sqrt 2 / Real.pi) :=
    ⟨div_pos one_pos hpi, (div_lt_div_iff_of_pos_right hpi).mpr h1_lt⟩
  have hrad : 0 < 2 - Real.pi ^ 2 * ϑTilde ^ 2 := by
    dsimp [ϑTilde]; rw [div_pow, one_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hpi.ne')]; norm_num
  have hL_pos : 0 < Real.pi ^ 2 * ϑTilde / Real.sqrt (2 - Real.pi ^ 2 * ϑTilde ^ 2) :=
    div_pos (mul_pos (pow_pos hpi 2) hmem.1) (Real.sqrt_pos.mpr hrad)
  refine ⟨ϑTilde, halfPeriodRestitutionPrinted ϑTilde, hmem, ?_, rfl⟩
  rw [halfPeriodRestitutionPrinted_def]
  exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hL_pos)⟩

/-- Exact round-trip evaluation of `halfPeriodViscosityRHS` on `halfPeriodRestitutionPrinted`: for
every `ϑ̃ ∈ (0, √2 / π)`, `halfPeriodViscosityRHS (halfPeriodRestitutionPrinted ϑ̃) = √2 ϑ̃`. -/
theorem halfPeriodViscosityRHS_comp_printed {ϑTilde : ℝ}
    (hmem : ϑTilde ∈ Set.Ioo 0 (Real.sqrt 2 / Real.pi)) :
    halfPeriodViscosityRHS (halfPeriodRestitutionPrinted ϑTilde) = Real.sqrt 2 * ϑTilde := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hp_lt : Real.pi * ϑTilde < Real.sqrt 2 := (lt_div_iff₀' hpi).mp hmem.2
  have hrad_pos : 0 < 2 - Real.pi ^ 2 * ϑTilde ^ 2 := by
    have h1 : (Real.pi * ϑTilde) ^ 2 < Real.sqrt 2 ^ 2 :=
      pow_lt_pow_left₀ hp_lt (mul_pos hpi hmem.1).le (by decide)
    rw [Real.sq_sqrt (by norm_num)] at h1
    linarith
  set s := Real.sqrt (2 - Real.pi ^ 2 * ϑTilde ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hrad_pos
  have hs_sq : s ^ 2 = 2 - Real.pi ^ 2 * ϑTilde ^ 2 := Real.sq_sqrt hrad_pos.le
  set L := Real.pi ^ 2 * ϑTilde / s
  have hL_pos : 0 < L := div_pos (mul_pos (pow_pos hpi 2) hmem.1) hs_pos
  rw [halfPeriodViscosityRHS_def, halfPeriodRestitutionPrinted_def, Real.log_exp]
  have habs : |-(L)| = L := by rw [abs_neg, abs_of_pos hL_pos]
  have hsqL : (-L) ^ 2 = L ^ 2 := neg_sq L
  have hsum : Real.pi ^ 2 + L ^ 2 = (Real.sqrt 2 * Real.pi / s) ^ 2 := by
    dsimp [L]
    rw [div_pow, div_pow, eq_div_iff (pow_ne_zero 2 hs_pos.ne'), add_mul,
      div_mul_cancel₀ _ (pow_ne_zero 2 hs_pos.ne'), hs_sq, mul_pow (Real.sqrt 2) Real.pi,
      Real.sq_sqrt (by norm_num)]
    ring
  have hsqrt : Real.sqrt (Real.pi ^ 2 + L ^ 2) = Real.sqrt 2 * Real.pi / s := by
    rw [hsum, Real.sqrt_sq (by positivity)]
  change 2 * |-(L)| / (Real.pi * Real.sqrt (Real.pi ^ 2 + (-L) ^ 2)) = Real.sqrt 2 * ϑTilde
  rw [habs, hsqL, hsqrt]
  have hrt2 : (Real.sqrt 2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hden_ne : Real.pi * (Real.sqrt 2 * Real.pi / s) ≠ 0 :=
    mul_ne_zero hpi.ne' (div_ne_zero (mul_ne_zero hrt2 hpi.ne') hs_pos.ne')
  rw [div_eq_iff hden_ne]
  dsimp [L]
  calc 2 * (Real.pi ^ 2 * ϑTilde / s)
      = (Real.sqrt 2 * Real.sqrt 2) * (Real.pi ^ 2 * ϑTilde / s) := by
          rw [Real.mul_self_sqrt (by norm_num)]
    _ = Real.sqrt 2 * ϑTilde * (Real.pi * (Real.sqrt 2 * Real.pi / s)) := by ring

/-- Disproof of the literal printed equivalence in `eq:continuum_restitution_f`
(`article.tex:480–482`): for every positive interior viscosity `ϑ̃ ∈ (0, √2 / π)` and restitution
`ℰ ∈ (0, 1)`, the two printed sides cannot hold simultaneously, and the claimed equivalence is
false on `(0, √2 / π) × (0, 1)`. -/
theorem not_equiv_continuum_restitution_f_printed :
    (∀ ϑTilde ∈ Set.Ioo 0 (Real.sqrt 2 / Real.pi), ∀ E : ℝ,
      ¬(E = halfPeriodRestitutionPrinted ϑTilde ∧ ϑTilde = halfPeriodViscosityRHS E)) ∧
    ¬(∀ ϑTilde ∈ Set.Ioo 0 (Real.sqrt 2 / Real.pi), ∀ E ∈ Set.Ioo (0 : ℝ) 1,
      (E = halfPeriodRestitutionPrinted ϑTilde ↔ ϑTilde = halfPeriodViscosityRHS E)) := by
  have h1_lt : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt zero_le_one]; norm_num
  have hno_both : ∀ ϑTilde ∈ Set.Ioo 0 (Real.sqrt 2 / Real.pi), ∀ E : ℝ,
      ¬(E = halfPeriodRestitutionPrinted ϑTilde ∧ ϑTilde = halfPeriodViscosityRHS E) := by
    intro ϑTilde hmem E ⟨hE, hϑ⟩
    rw [hE, halfPeriodViscosityRHS_comp_printed hmem] at hϑ
    have : 0 < (Real.sqrt 2 - 1) * ϑTilde := mul_pos (sub_pos.mpr h1_lt) hmem.1
    linarith
  refine ⟨hno_both, fun hall ↦ ?_⟩
  obtain ⟨ϑTilde, E, hmem, hE_mem, hE_eq⟩ := printed_restitution_domain_nonvacuous
  exact hno_both ϑTilde hmem E ⟨hE_eq, (hall ϑTilde hmem E hE_mem).mp hE_eq⟩

/-- Repaired half-period restitution formula `exp(-π^2 ϑ̃ / √(4 - π^2 ϑ̃^2))` replacing `2` by `4`
under the radical in `eq:continuum_restitution_f`. -/
def halfPeriodRestitutionRepaired (ϑTilde : ℝ) : ℝ :=
  Real.exp (-(Real.pi ^ 2 * ϑTilde / Real.sqrt (4 - Real.pi ^ 2 * ϑTilde ^ 2)))

theorem halfPeriodRestitutionRepaired_def (ϑTilde : ℝ) :
    halfPeriodRestitutionRepaired ϑTilde =
      Real.exp (-(Real.pi ^ 2 * ϑTilde / Real.sqrt (4 - Real.pi ^ 2 * ϑTilde ^ 2))) := by rfl

/-- Derivation of `halfPeriodRestitutionRepaired` from the half-period displacement zero
`t_c^e = π / ω̃` (`u_r(r, t_c^e) = 0`, `article.tex:485`). -/
theorem halfPeriod_restitution_from_displacement_zero {A a M ρ ϑTilde : ℝ}
    (hA : A ≠ 0) (ha : 0 < a) (hM : 0 < M) (hρ : 0 < ρ)
    (hmem : ϑTilde ∈ Set.Ico 0 (2 / Real.pi)) :
    let k := Real.pi / a
    let ϑ := a * Real.sqrt (M * ρ) * ϑTilde
    let cp := primaryWaveSpeed M ρ
    let ξTilde := temporalDecayRate k ϑ ρ
    let ωTilde := temporalOscFrequency k cp ξTilde ϑ ρ
    let tce := Real.pi / ωTilde
    radialDisplacementSolution A k ξTilde ωTilde a tce = 0 ∧
      -radialVelocitySolution A k ξTilde ωTilde a tce /
          radialVelocitySolution A k ξTilde ωTilde a 0 =
        halfPeriodRestitutionRepaired ϑTilde := by
  dsimp only
  obtain ⟨hω_pos, hrat, _⟩ := continuumRestitutionSmooth_from_mode ha hM hρ hmem
  set k := Real.pi / a
  set ϑ := a * Real.sqrt (M * ρ) * ϑTilde
  set cp := primaryWaveSpeed M ρ
  set ξTilde := temporalDecayRate k ϑ ρ
  set ωTilde := temporalOscFrequency k cp ξTilde ϑ ρ
  set tce := Real.pi / ωTilde
  have hωt : ωTilde * tce = Real.pi := mul_div_cancel₀ _ hω_pos.ne'
  have hka : k * a = Real.pi := div_mul_cancel₀ _ ha.ne'
  refine ⟨?_, ?_⟩
  · rw [radialDisplacementSolution_def, hωt, Real.sin_pi, mul_zero]
  · rw [radialVelocity_at_zero, radialVelocitySolution_def, hωt, Real.sin_pi, Real.cos_pi]
    simp only [mul_zero, zero_add]
    have hj : Real.sphericalBesselJ 1 Real.pi ≠ 0 := by
      rw [Real.sphericalBesselJ_one_eq Real.pi_ne_zero, Real.sin_pi, Real.cos_pi,
        show (0 : ℝ) / Real.pi ^ 2 - -1 / Real.pi = 1 / Real.pi by ring]
      exact (div_pos one_pos Real.pi_pos).ne'
    have hmul : -(A * Real.sphericalBesselJ 1 (k * a) * Real.exp (-ξTilde * tce / 2) *
        (ωTilde * -1)) / (A * ωTilde * Real.sphericalBesselJ 1 (k * a)) =
        Real.exp (-ξTilde * tce / 2) := by
      rw [div_eq_iff (mul_ne_zero (mul_ne_zero hA hω_pos.ne') (by rwa [hka]))]; ring
    rw [hmul, halfPeriodRestitutionRepaired_def]; congr 1
    have h1 : -ξTilde * tce / 2 = -(ξTilde / (2 * ωTilde) * Real.pi) := by
      dsimp [tce]; rw [div_mul_eq_div_div]; ring
    rw [h1, hrat]; ring

/-- Exact repaired equivalence (`⇔`) of `eq:continuum_restitution_f` across the full underdamped
domain `ϑ̃ ∈ [0, 2 / π)` and `ℰ ∈ (0, 1]`. -/
theorem equiv_continuum_restitution_f_repaired {ϑTilde E : ℝ}
    (hϑ : ϑTilde ∈ Set.Ico 0 (2 / Real.pi)) (hE : E ∈ Set.Ioc 0 1) :
    E = halfPeriodRestitutionRepaired ϑTilde ↔ ϑTilde = halfPeriodViscosityRHS E := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hp_lt : Real.pi * ϑTilde < 2 := (lt_div_iff₀' hpi).mp hϑ.2
  have hp_nn : 0 ≤ Real.pi * ϑTilde := mul_nonneg hpi.le hϑ.1
  have hrad_pos : 0 < 4 - Real.pi ^ 2 * ϑTilde ^ 2 := by
    have : (Real.pi * ϑTilde) ^ 2 < 2 ^ 2 := pow_lt_pow_left₀ hp_lt hp_nn (by decide)
    linarith
  set s := Real.sqrt (4 - Real.pi ^ 2 * ϑTilde ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hrad_pos
  have hs_sq : s ^ 2 = 4 - Real.pi ^ 2 * ϑTilde ^ 2 := Real.sq_sqrt hrad_pos.le
  constructor
  · intro h
    set L := Real.pi ^ 2 * ϑTilde / s
    have hL_nn : 0 ≤ L := div_nonneg (mul_nonneg (pow_pos hpi 2).le hϑ.1) hs_pos.le
    rw [h, halfPeriodViscosityRHS_def, halfPeriodRestitutionRepaired_def, Real.log_exp]
    have habs : |-(L)| = L := by rw [abs_neg, abs_of_nonneg hL_nn]
    have hsqL : (-L) ^ 2 = L ^ 2 := neg_sq L
    have hsum : Real.pi ^ 2 + L ^ 2 = (2 * Real.pi / s) ^ 2 := by
      dsimp [L]
      rw [div_pow, div_pow, eq_div_iff (pow_ne_zero 2 hs_pos.ne'), add_mul,
        div_mul_cancel₀ _ (pow_ne_zero 2 hs_pos.ne'), hs_sq]
      ring
    have hsqrt : Real.sqrt (Real.pi ^ 2 + L ^ 2) = 2 * Real.pi / s := by
      rw [hsum, Real.sqrt_sq (by positivity)]
    change ϑTilde = 2 * |-(L)| / (Real.pi * Real.sqrt (Real.pi ^ 2 + (-L) ^ 2))
    rw [habs, hsqL, hsqrt]
    dsimp [L]
    rw [eq_div_iff (mul_ne_zero hpi.ne' (div_ne_zero (mul_ne_zero two_ne_zero hpi.ne') hs_pos.ne'))]
    ring
  · intro h
    set L := -Real.log E
    have hlog_np : Real.log E ≤ 0 := Real.log_nonpos hE.1.le hE.2
    have habs : |Real.log E| = L := abs_of_nonpos hlog_np
    have hden_pos : 0 < Real.sqrt (Real.pi ^ 2 + Real.log E ^ 2) :=
      Real.sqrt_pos.mpr (by positivity)
    have hden_sq : Real.sqrt (Real.pi ^ 2 + Real.log E ^ 2) ^ 2 = Real.pi ^ 2 + L ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]; dsimp [L]; ring
    rw [h, halfPeriodRestitutionRepaired_def, halfPeriodViscosityRHS_def, habs]
    have hrad_L :
        4 - Real.pi ^ 2 * (2 * L / (Real.pi * Real.sqrt (Real.pi ^ 2 + Real.log E ^ 2))) ^ 2 =
          (2 * Real.pi / Real.sqrt (Real.pi ^ 2 + Real.log E ^ 2)) ^ 2 := by
      field_simp [hpi.ne', hden_pos.ne']
      linear_combination 4 * hden_sq
    have hsqrt_L :
        Real.sqrt
          (4 - Real.pi ^ 2 * (2 * L / (Real.pi * Real.sqrt (Real.pi ^ 2 + Real.log E ^ 2))) ^ 2) =
          2 * Real.pi / Real.sqrt (Real.pi ^ 2 + Real.log E ^ 2) := by
      rw [hrad_L, Real.sqrt_sq (by positivity)]
    rw [hsqrt_L]
    have hexp_eq :
        -(Real.pi ^ 2 * (2 * L / (Real.pi * Real.sqrt (Real.pi ^ 2 + Real.log E ^ 2))) /
          (2 * Real.pi / Real.sqrt (Real.pi ^ 2 + Real.log E ^ 2))) = Real.log E := by
      dsimp [L]
      field_simp [hpi.ne', hden_pos.ne']
    rw [hexp_eq, Real.exp_log hE.1]

private lemma hasDerivAt_sqrt_four_sub_pi_sq_zero :
    Real.sqrt (4 - Real.pi ^ 2 * (0 : ℝ) ^ 2) = 2 ∧
      HasDerivAt (fun x : ℝ ↦ Real.sqrt (4 - Real.pi ^ 2 * x ^ 2)) 0 0 := by
  have hsqrt0 : Real.sqrt (4 - Real.pi ^ 2 * (0 : ℝ) ^ 2) = 2 := by
    rw [show (4 : ℝ) - Real.pi ^ 2 * (0 : ℝ) ^ 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hd_rad : HasDerivAt (fun x : ℝ ↦ 4 - Real.pi ^ 2 * x ^ 2) 0 (0 : ℝ) := by
    refine ((hasDerivAt_const (0 : ℝ) (4 : ℝ)).sub
      ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (Real.pi ^ 2))).congr_deriv ?_; ring
  have hsq_deriv : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (4 - Real.pi ^ 2 * (0 : ℝ) ^ 2)))
      (4 - Real.pi ^ 2 * (0 : ℝ) ^ 2) := Real.hasDerivAt_sqrt (by norm_num)
  exact ⟨hsqrt0, (hsq_deriv.comp (0 : ℝ) hd_rad).congr_deriv (by ring)⟩

/-- First-order high-restitution (`ϑ̃ → 0⁺`) derivative of `continuumRestitutionSmooth` at `0`:
`dℰ̃/dϑ̃|_{0⁺} = -π^2 / 2`. -/
theorem hasDerivWithinAt_continuumRestitutionSmooth_zero :
    HasDerivWithinAt continuumRestitutionSmooth (-Real.pi ^ 2 / 2) (Set.Ici 0) 0 := by
  obtain ⟨hsqrt0, hd_sqrt⟩ := hasDerivAt_sqrt_four_sub_pi_sq_zero
  have hd_u : HasDerivAt (fun x : ℝ ↦ Real.pi * x / Real.sqrt (4 - Real.pi ^ 2 * x ^ 2))
      (Real.pi / 2) (0 : ℝ) := by
    have hnum : HasDerivAt (fun x : ℝ ↦ Real.pi * x) Real.pi (0 : ℝ) := by
      simpa using (hasDerivAt_id' (0 : ℝ)).const_mul Real.pi
    refine (hnum.div hd_sqrt (by rw [hsqrt0]; norm_num)).congr_deriv ?_
    rw [hsqrt0]; ring
  have hu0 : Real.pi * (0 : ℝ) / Real.sqrt (4 - Real.pi ^ 2 * (0 : ℝ) ^ 2) = 0 := by simp
  have hd_atan : HasDerivAt
      (fun x : ℝ ↦ Real.pi -
        2 * Real.arctan (Real.pi * x / Real.sqrt (4 - Real.pi ^ 2 * x ^ 2)))
      (-Real.pi) (0 : ℝ) := by
    have hat0 : HasDerivAt Real.arctan 1 (0 : ℝ) := by simpa using Real.hasDerivAt_arctan (0 : ℝ)
    rw [← hu0] at hat0
    have hat := hat0.comp (0 : ℝ) hd_u
    refine ((hasDerivAt_const (0 : ℝ) Real.pi).sub (hat.const_mul 2)).congr_deriv ?_
    ring
  have hd_prod : HasDerivAt
      (fun x : ℝ ↦ -((Real.pi * x / Real.sqrt (4 - Real.pi ^ 2 * x ^ 2)) *
        (Real.pi - 2 * Real.arctan (Real.pi * x / Real.sqrt (4 - Real.pi ^ 2 * x ^ 2)))))
      (-Real.pi ^ 2 / 2) (0 : ℝ) := by
    refine (hd_u.mul hd_atan).neg.congr_deriv ?_
    rw [hu0, Real.arctan_zero]; ring
  have hd_exp : HasDerivAt continuumRestitutionSmooth (-Real.pi ^ 2 / 2) (0 : ℝ) := by
    have h0 : -((Real.pi * (0 : ℝ) / Real.sqrt (4 - Real.pi ^ 2 * (0 : ℝ) ^ 2)) *
        (Real.pi - 2 * Real.arctan (Real.pi * (0 : ℝ) /
          Real.sqrt (4 - Real.pi ^ 2 * (0 : ℝ) ^ 2)))) = 0 := by simp
    have hexp0 : HasDerivAt Real.exp 1 (0 : ℝ) := by simpa using Real.hasDerivAt_exp (0 : ℝ)
    rw [← h0] at hexp0
    have hc := hexp0.comp (0 : ℝ) hd_prod
    refine hc.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ (continuumRestitutionSmooth_def s).symm)
      |>.congr_deriv ?_
    ring
  exact hd_exp.hasDerivWithinAt

/-- Matching first-order high-restitution (`ϑ̃ → 0⁺`) derivative of `halfPeriodRestitutionRepaired`
at `0`: `dℰ/dϑ̃|_{0⁺} = -π^2 / 2`, confirming asymptotic coincidence in Remark 1. -/
theorem hasDerivWithinAt_halfPeriodRestitutionRepaired_zero :
    HasDerivWithinAt halfPeriodRestitutionRepaired (-Real.pi ^ 2 / 2) (Set.Ici 0) 0 := by
  obtain ⟨hsqrt0, hd_sqrt⟩ := hasDerivAt_sqrt_four_sub_pi_sq_zero
  have hd_quot : HasDerivAt
      (fun x : ℝ ↦ -(Real.pi ^ 2 * x / Real.sqrt (4 - Real.pi ^ 2 * x ^ 2)))
      (-Real.pi ^ 2 / 2) (0 : ℝ) := by
    have hnum : HasDerivAt (fun x : ℝ ↦ Real.pi ^ 2 * x) (Real.pi ^ 2) (0 : ℝ) := by
      simpa using (hasDerivAt_id' (0 : ℝ)).const_mul (Real.pi ^ 2)
    refine (hnum.div hd_sqrt (by rw [hsqrt0]; norm_num)).neg.congr_deriv ?_
    rw [hsqrt0]; ring
  have h0 : -(Real.pi ^ 2 * (0 : ℝ) / Real.sqrt (4 - Real.pi ^ 2 * (0 : ℝ) ^ 2)) = 0 := by simp
  have hd_exp : HasDerivAt halfPeriodRestitutionRepaired (-Real.pi ^ 2 / 2) (0 : ℝ) := by
    have hexp0 : HasDerivAt Real.exp 1 (0 : ℝ) := by simpa using Real.hasDerivAt_exp (0 : ℝ)
    rw [← h0] at hexp0
    have hc := hexp0.comp (0 : ℝ) hd_quot
    refine hc.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ (halfPeriodRestitutionRepaired_def s).symm)
      |>.congr_deriv ?_
    ring
  exact hd_exp.hasDerivWithinAt

/-- Strict underestimation at positive bulk viscosity (`article.tex:487`): for every
`ϑ̃ ∈ (0, 2 / π)`, `halfPeriodRestitutionRepaired ϑ̃ < continuumRestitutionSmooth ϑ̃`. -/
theorem halfPeriodRestitutionRepaired_lt_smooth {ϑTilde : ℝ}
    (hmem : ϑTilde ∈ Set.Ioo 0 (2 / Real.pi)) :
    halfPeriodRestitutionRepaired ϑTilde < continuumRestitutionSmooth ϑTilde := by
  have hrad_pos : 0 < 4 - Real.pi ^ 2 * ϑTilde ^ 2 := rad_four_pos ⟨hmem.1.le, hmem.2⟩
  set u := Real.pi * ϑTilde / Real.sqrt (4 - Real.pi ^ 2 * ϑTilde ^ 2)
  have hu_pos : 0 < u := div_pos (mul_pos Real.pi_pos hmem.1) (Real.sqrt_pos.mpr hrad_pos)
  have hat_pos : 0 < Real.arctan u := by
    rw [← Real.arctan_zero]; exact Real.arctan_strictMono hu_pos
  rw [halfPeriodRestitutionRepaired_def, continuumRestitutionSmooth_def]; dsimp only
  rw [Real.exp_lt_exp]
  have hrew : Real.pi ^ 2 * ϑTilde / Real.sqrt (4 - Real.pi ^ 2 * ϑTilde ^ 2) = u * Real.pi := by
    dsimp [u]; ring
  rw [hrew]; nlinarith

/-- Finite maximum viscosity saturation limit (`article.tex:487`): as `ℰ → 0⁺`,
`halfPeriodViscosityRHS ℰ → 2 / π`. -/
theorem tendsto_halfPeriodViscosityRHS_zero_right :
    Tendsto halfPeriodViscosityRHS (𝓝[>] 0) (𝓝 (2 / Real.pi)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hlog_top : Tendsto (fun E : ℝ ↦ -Real.log E) (𝓝[>] 0) Filter.atTop :=
    Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have hrad_one : Tendsto (fun L : ℝ ↦ Real.sqrt (1 + Real.pi ^ 2 * (L ^ 2)⁻¹))
      Filter.atTop (nhds 1) := by
    have hinv : Tendsto (fun L : ℝ ↦ (L ^ 2)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by decide : 2 ≠ 0))
    have hsum1 : Tendsto (fun L : ℝ ↦ 1 + Real.pi ^ 2 * (L ^ 2)⁻¹) Filter.atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hinv.const_mul (Real.pi ^ 2))
    have hrt1 := (Real.continuous_sqrt.tendsto 1).comp hsum1
    rw [Real.sqrt_one] at hrt1
    exact hrt1.congr fun _ ↦ rfl
  have hquo : Tendsto (fun L : ℝ ↦ 2 / (Real.pi * Real.sqrt (1 + Real.pi ^ 2 * (L ^ 2)⁻¹)))
      Filter.atTop (nhds (2 / Real.pi)) := by
    have hd := hrad_one.const_mul Real.pi
    rw [mul_one] at hd
    exact tendsto_const_nhds.div hd hpi.ne'
  have hcomp := hquo.comp hlog_top
  refine hcomp.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with E hE
  dsimp only [Function.comp_def]
  rw [halfPeriodViscosityRHS_def]
  have hlog_neg : Real.log E < 0 := Real.log_neg hE.1 hE.2
  set L := -Real.log E
  have hL_pos : 0 < L := neg_pos.mpr hlog_neg
  have habs : |Real.log E| = L := abs_of_neg hlog_neg
  have hsq : Real.log E ^ 2 = L ^ 2 := by dsimp [L]; ring
  have hrad_eq : Real.pi ^ 2 + L ^ 2 = L ^ 2 * (1 + Real.pi ^ 2 * (L ^ 2)⁻¹) := by
    field_simp [hL_pos.ne']; ring
  rw [habs, hsq, hrad_eq, Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hL_pos.le]
  field_simp [hpi.ne', hL_pos.ne',
    (Real.sqrt_pos.mpr (by positivity : 0 < 1 + Real.pi ^ 2 * (L ^ 2)⁻¹)).ne']

/-- Exact DEM Kelvin–Voigt analogy (`article.tex:485`): the normalized DEM damping factor
`c_n / √(k_n m̃)` equals `π * halfPeriodViscosityRHS e` whenever `k_n m̃ > 0`. -/
theorem demKelvinVoigtDamping_eq_halfPeriodViscosityRHS {kn mEff e : ℝ}
    (hkm : 0 < kn * mEff) :
    demKelvinVoigtDamping kn mEff e / Real.sqrt (kn * mEff) =
      Real.pi * halfPeriodViscosityRHS e := by
  rw [demKelvinVoigtDamping_apply, halfPeriodViscosityRHS_def]
  have hs : Real.sqrt (kn * mEff) ≠ 0 := (Real.sqrt_pos.mpr hkm).ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hadd : Real.log e ^ 2 + Real.pi ^ 2 = Real.pi ^ 2 + Real.log e ^ 2 := add_comm _ _
  rw [hadd]
  field_simp [hs, hpi]

end Papers.arxiv_2604_21448
