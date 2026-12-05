module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bogna Jaszczak-Dyka, Łukasz Płociniczak,
   "A Unified Model for Blood and Lymph Flow with Coupled Nonsmooth Biochemical Dynamics",
   arXiv:2603.00779, https://arxiv.org/abs/2603.00779. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2603_00779.FluidModel

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Cross-Sectional Averaging, Valve Boundary Conditions, and Lymphatic Flow Benchmarks

Formalization of Sections 2.4–2.5 and Table 1 parameter scales of Jaszczak-Dyka and Płociniczak,
*A Unified Model for Blood and Lymph Flow with Coupled Nonsmooth Biochemical Dynamics*
(`arXiv:2603.00779v1`), building on `Papers.«arxiv-2603.00779».FluidModel`.

## Main declarations

1. **Cross-sectional averaging and Boussinesq shape factor**: `crossSectionAvg`,
   `crossSectionAvg_eq_cylindrical`, `averaged_mass_conservation`, `area_flux_mass_conservation`,
   `IsNormalizedVelocityProfile`, `shapeFactor`, `powerLawProfile`, `shapeFactor_powerLawProfile`,
   `shapeFactor_poiseuille`, `powerLawProfile_isNormalized`, `crossSectionAvg_profile_eq`,
   `crossSectionAvg_sq_profile_eq`, and `poiseuilleAxialVel_eq_profile`.
2. **Averaged PDE systems (`(U, R)` and area–flux `(A, Q)`)**:
   `SatisfiesAveragedFlowSystem`, `SatisfiesDimAveragedFlowSystem`, `SatisfiesAreaFluxFlowSystem`,
   `averaged_axial_momentum_identity`, `averagedFlowSystem_from_cylindrical`,
   `dimAveragedFlowSystem_rescaling_iff`, and `areaFluxFlowSystem_iff_dimAveraged`.
3. **Valve boundary conditions and wall shear-stress equivalence (Section 2.5)**:
   `valveRadiusP`, `valveRadiusC`, `poiseuilleWallShearStress`, `valveRadiusP_bounds`,
   `valveRadiusC_bounds`, `poiseuilleWallShearStress_eq_neg_wall_deriv`,
   `dp_eq_of_poiseuilleWallShearStress`, `valveRadiusP_eq_of_wallShearStress`,
   `valveRadiusP_lt_iff_wallShearStress`, `valveRadiusP_mono_dp`, `valveRadiusC_anti_C`, and
   `valveRadiusP_eq_valveRadiusC_of_shear_calcium_relation`.
4. **Collecting lymphatic vessel parameter and flow benchmarks**: `lymphaticScaleBenchmark`,
   `lymphaticScaleBenchmark_numbers`, `lymphaticDimensionlessRegime_inhabited`,
   `poiseuille_satisfiesScaledCylindricalNS`, and `movingBoundary_benchmark`.

## Source correspondence

- Specification source: `main.tex` (`arXiv:2603.00779v1`),
  Sections 2.4–2.5.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2603_00779

open Filter MeasureTheory Metric Set Topology
open scoped Interval

/-! ### 1. Cross-Sectional Averaging and Boussinesq Shape Factor -/

/-- Cross-sectional average `(2 / R^2) * ∫ r in 0..R, g r * r` of an axisymmetric profile `g`. -/
def crossSectionAvg (R : ℝ) (g : ℝ → ℝ) : ℝ :=
  (2 / R ^ 2) * ∫ r in (0 : ℝ)..R, g r * r

@[simp, grind =]
theorem crossSectionAvg_apply (R : ℝ) (g : ℝ → ℝ) :
    crossSectionAvg R g = (2 / R ^ 2) * ∫ r in (0 : ℝ)..R, g r * r := rfl

/-- Equivalence between `crossSectionAvg` and the cylindrical integral
`(1 / (π * R^2)) * ∫ θ in 0..2π, ∫ r in 0..R, g r * r`. -/
theorem crossSectionAvg_eq_cylindrical {R : ℝ} (hR : R ≠ 0) (g : ℝ → ℝ) :
    crossSectionAvg R g =
      (1 / (Real.pi * R ^ 2)) *
        ∫ _ in (0 : ℝ)..(2 * Real.pi), ∫ r in (0 : ℝ)..R, g r * r := by
  rw [crossSectionAvg_apply, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp

/-- Averaged conservation of mass `(R^2)_t + (U * R^2)_x = 0` from moving-boundary mass
conservation with `U x t = crossSectionAvg (R x t) (u x t)`. -/
theorem averaged_mass_conservation {u : ℝ → ℝ → ℝ → ℝ} {R : ℝ → ℝ → ℝ} {x₀ t₀ : ℝ}
    (hR_pos : 0 < R x₀ t₀)
    (hRx : HasDerivAt (fun x ↦ R x t₀) (dx2 R x₀ t₀) x₀)
    (hRt : HasDerivAt (fun t ↦ R x₀ t) (dt2 R x₀ t₀) t₀)
    (h_mass : R x₀ t₀ * dt2 R x₀ t₀ + deriv (fun x ↦ ∫ r in (0 : ℝ)..R x t₀, r * u x t₀ r) x₀ = 0) :
    let U : ℝ → ℝ → ℝ := fun x t ↦ crossSectionAvg (R x t) (u x t)
    dt2 (fun x t ↦ R x t ^ 2) x₀ t₀ + dx2 (fun x t ↦ U x t * R x t ^ 2) x₀ t₀ = 0 := by
  intro U
  have h_dt_R2 : dt2 (fun x t ↦ R x t ^ 2) x₀ t₀ = 2 * R x₀ t₀ * dt2 R x₀ t₀ := by
    rw [dt2_apply]; convert (hRt.fun_pow 2).deriv using 1; ring
  have h_UR2_ev : (fun x ↦ U x t₀ * R x t₀ ^ 2) =ᶠ[𝓝 x₀]
      (fun x ↦ 2 * ∫ r in (0 : ℝ)..R x t₀, r * u x t₀ r) := by
    filter_upwards [hRx.continuousAt.tendsto (Ioi_mem_nhds hR_pos)] with x (hx : 0 < R x t₀)
    change crossSectionAvg (R x t₀) (u x t₀) * R x t₀ ^ 2 = _
    rw [crossSectionAvg_apply]
    have hR0 : R x t₀ ≠ 0 := hx.ne'
    rw [intervalIntegral.integral_congr (fun r _ ↦ mul_comm (u x t₀ r) r)]; field_simp
  have h_dx_UR2 : dx2 (fun x t ↦ U x t * R x t ^ 2) x₀ t₀ =
      2 * deriv (fun x ↦ ∫ r in (0 : ℝ)..R x t₀, r * u x t₀ r) x₀ := by
    rw [dx2_apply, h_UR2_ev.deriv_eq, deriv_const_mul_field]
  rw [h_dt_R2, h_dx_UR2]; linarith

/-- Cross-sectional area `A = π R^2` and volumetric flux `Q = U A` satisfy `A_t + Q_x = 0`
whenever `(R^2)_t + (U * R^2)_x = 0`. -/
theorem area_flux_mass_conservation {U R : ℝ → ℝ → ℝ} {x₀ t₀ : ℝ}
    (hR2 : DifferentiableAt ℝ (fun t ↦ R x₀ t ^ 2) t₀)
    (hUR2 : DifferentiableAt ℝ (fun x ↦ U x t₀ * R x t₀ ^ 2) x₀)
    (h_avg : dt2 (fun x t ↦ R x t ^ 2) x₀ t₀ + dx2 (fun x t ↦ U x t * R x t ^ 2) x₀ t₀ = 0) :
    let A : ℝ → ℝ → ℝ := fun x t ↦ Real.pi * R x t ^ 2
    let Q : ℝ → ℝ → ℝ := fun x t ↦ U x t * A x t
    dt2 A x₀ t₀ + dx2 Q x₀ t₀ = 0 := by
  intro A Q
  have h1 : dt2 A x₀ t₀ = Real.pi * dt2 (fun x t ↦ R x t ^ 2) x₀ t₀ := by
    rw [dt2_apply, dt2_apply]; exact deriv_const_mul Real.pi hR2
  have h2 : dx2 Q x₀ t₀ = Real.pi * dx2 (fun x t ↦ U x t * R x t ^ 2) x₀ t₀ := by
    have hfun : (fun x ↦ Q x t₀) = fun x ↦ Real.pi * (U x t₀ * R x t₀ ^ 2) := by
      ext x; dsimp [Q, A]; ring
    rw [dx2_apply, hfun, dx2_apply]; exact deriv_const_mul Real.pi hUR2
  rw [h1, h2, ← mul_add, h_avg, mul_zero]

/-- Normalized axisymmetric velocity profile `ψ : ℝ → ℝ` satisfying `∫_0^1 ψ(z) z dz = 1/2`,
`ψ(1) = 0`, and `ψ'(0) = 0`, guarded by continuity on `[0, 1]` and differentiability at `0`. -/
def IsNormalizedVelocityProfile (ψ : ℝ → ℝ) : Prop :=
  (∫ z in (0 : ℝ)..1, ψ z * z = 1 / 2) ∧
  ψ 1 = 0 ∧
  deriv ψ 0 = 0 ∧
  ContinuousOn ψ (Set.Icc 0 1) ∧
  DifferentiableAt ℝ ψ 0

theorem IsNormalizedVelocityProfile_def (ψ : ℝ → ℝ) :
    IsNormalizedVelocityProfile ψ ↔
      (∫ z in (0 : ℝ)..1, ψ z * z = 1 / 2) ∧
      ψ 1 = 0 ∧
      deriv ψ 0 = 0 ∧
      ContinuousOn ψ (Set.Icc 0 1) ∧
      DifferentiableAt ℝ ψ 0 := Iff.rfl

/-- Boussinesq momentum shape factor `α = 2 * ∫_0^1 ψ(z)^2 z dz` such that
`u²_avg = α * u_avg^2`. -/
def shapeFactor (ψ : ℝ → ℝ) : ℝ :=
  2 * ∫ z in (0 : ℝ)..1, ψ z ^ 2 * z

@[simp, grind =]
theorem shapeFactor_apply (ψ : ℝ → ℝ) :
    shapeFactor ψ = 2 * ∫ z in (0 : ℝ)..1, ψ z ^ 2 * z := rfl

/-- Power-law velocity profile `ψ_γ(z) = ((2 + γ) / γ) * (1 - z ^ γ)` for `γ > 0`. -/
def powerLawProfile (γ z : ℝ) : ℝ := ((2 + γ) / γ) * (1 - z ^ γ)

@[simp, grind =]
theorem powerLawProfile_apply (γ z : ℝ) :
    powerLawProfile γ z = ((2 + γ) / γ) * (1 - z ^ γ) := rfl

private lemma integral_rpow_unit {p : ℝ} (hp : -1 < p) :
    ∫ z in (0 : ℝ)..1, z ^ p = 1 / (p + 1) := by
  rw [integral_rpow (Or.inl hp), Real.one_rpow, Real.zero_rpow (by linarith)]; ring

/-- Normalization `∫_0^1 powerLawProfile γ z * z dz = 1 / 2` for every `γ > 0`. -/
theorem powerLawProfile_integral_eq {γ : ℝ} (hγ : 0 < γ) :
    ∫ z in (0 : ℝ)..1, powerLawProfile γ z * z = 1 / 2 := by
  have h_eq : Set.EqOn (fun z ↦ powerLawProfile γ z * z)
      (fun z ↦ ((2 + γ) / γ) * (z - z ^ (γ + 1))) (Set.Icc 0 1) := by
    intro z hz; dsimp only
    rw [powerLawProfile_apply, Real.rpow_add_one' hz.1 (by linarith)]; ring
  have hint1 : IntervalIntegrable (fun z : ℝ ↦ z) volume 0 1 := continuous_id.intervalIntegrable 0 1
  have hint2 : IntervalIntegrable (fun z : ℝ ↦ z ^ (γ + 1)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  rw [intervalIntegral.integral_congr (by simpa [uIcc_of_le zero_le_one] using h_eq),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hint1 hint2,
    integral_id, integral_rpow_unit (by linarith)]
  field_simp; ring

/-- Exact Boussinesq shape factor `shapeFactor (powerLawProfile γ) = (2 + γ) / (1 + γ)`
for `γ > 0`. -/
theorem shapeFactor_powerLawProfile {γ : ℝ} (hγ : 0 < γ) :
    shapeFactor (powerLawProfile γ) = (2 + γ) / (1 + γ) := by
  rw [shapeFactor_apply]
  have h_eq : Set.EqOn (fun z ↦ powerLawProfile γ z ^ 2 * z)
      (fun z ↦ ((2 + γ) / γ) ^ 2 * (z - 2 * z ^ (γ + 1) + z ^ (2 * γ + 1)))
      (Set.Icc 0 1) := by
    intro z hz; dsimp only
    rw [powerLawProfile_apply, Real.rpow_add_one' hz.1 (by linarith),
      show 2 * γ + 1 = γ * 2 + 1 by ring, Real.rpow_add_one' hz.1 (by linarith),
      Real.rpow_mul hz.1, Real.rpow_two]; ring
  have hint1 : IntervalIntegrable (fun z : ℝ ↦ z) volume 0 1 := continuous_id.intervalIntegrable 0 1
  have hint2 : IntervalIntegrable (fun z : ℝ ↦ 2 * z ^ (γ + 1)) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul 2
  have hint3 : IntervalIntegrable (fun z : ℝ ↦ z ^ (2 * γ + 1)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  rw [intervalIntegral.integral_congr (by simpa [uIcc_of_le zero_le_one] using h_eq),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hint1.sub hint2) hint3,
    intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul,
    integral_id, integral_rpow_unit (by linarith), integral_rpow_unit (by linarith)]
  field_simp; ring

/-- Classical Poiseuille Boussinesq shape factor `shapeFactor (powerLawProfile 2) = 4 / 3`. -/
theorem shapeFactor_poiseuille : shapeFactor (powerLawProfile 2) = 4 / 3 := by
  rw [shapeFactor_powerLawProfile (by norm_num)]; norm_num

/-- Power-law profile `γ > 1` (in particular Poiseuille `γ = 2`) is a normalized velocity
profile. -/
theorem powerLawProfile_isNormalized {γ : ℝ} (hγ : 1 < γ) :
    IsNormalizedVelocityProfile (powerLawProfile γ) := by
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ
  have h0 : HasDerivAt (fun z : ℝ ↦ z ^ γ) 0 0 := by
    convert Real.hasDerivAt_rpow_const (p := γ) (Or.inr hγ.le) using 1
    simp [Real.zero_rpow (sub_ne_zero.mpr hγ.ne')]
  have hd : HasDerivAt (fun z : ℝ ↦ ((2 + γ) / γ) * (1 - z ^ γ)) 0 0 := by
    simpa using ((hasDerivAt_const 0 (1 : ℝ)).fun_sub h0).const_mul ((2 + γ) / γ)
  have hcont : ContinuousOn (powerLawProfile γ) (Set.Icc 0 1) := by
    have hfun : powerLawProfile γ = fun z : ℝ ↦ ((2 + γ) / γ) * (1 - z ^ γ) :=
      funext (powerLawProfile_apply γ)
    rw [hfun]
    exact continuousOn_const.mul (continuousOn_const.sub
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hγ_pos.le))
  refine ⟨powerLawProfile_integral_eq hγ_pos, by simp [powerLawProfile_apply], hd.deriv, hcont,
    hd.differentiableAt⟩

/-- Cross-sectional average of `r ↦ U * ψ(r / R)` equals `U` for a normalized profile `ψ`. -/
theorem crossSectionAvg_profile_eq {R U : ℝ} (hR : 0 < R) {ψ : ℝ → ℝ}
    (hψ_int : ∫ z in (0 : ℝ)..1, ψ z * z = 1 / 2) :
    crossSectionAvg R (fun r ↦ U * ψ (r / R)) = U := by
  rw [crossSectionAvg_apply]
  have hfun : (fun r ↦ U * ψ (r / R) * r) = fun r ↦ (U * R) * (ψ (r / R) * (r / R)) := by
    ext r; field_simp
  rw [hfun, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div (fun z ↦ ψ z * z) hR.ne',
    zero_div, div_self hR.ne', smul_eq_mul, hψ_int]
  field_simp

/-- Cross-sectional average of `r ↦ (U * ψ(r / R))^2` equals `shapeFactor ψ * U^2`. -/
theorem crossSectionAvg_sq_profile_eq {R U : ℝ} (hR : 0 < R) (ψ : ℝ → ℝ) :
    crossSectionAvg R (fun r ↦ (U * ψ (r / R)) ^ 2) = shapeFactor ψ * U ^ 2 := by
  rw [crossSectionAvg_apply, shapeFactor_apply]
  have hfun : (fun r ↦ (U * ψ (r / R)) ^ 2 * r) =
      fun r ↦ (U ^ 2 * R) * (ψ (r / R) ^ 2 * (r / R)) := by
    ext r; field_simp
  rw [hfun, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div (fun z ↦ ψ z ^ 2 * z) hR.ne',
    zero_div, div_self hR.ne', smul_eq_mul]
  field_simp

/-- Poiseuille axial velocity written in normalized profile form `U * powerLawProfile 2 (r / R)`. -/
theorem poiseuilleAxialVel_eq_profile (px R r : ℝ) :
    poiseuilleAxialVel px R r = (-px * R ^ 2 / 8) * powerLawProfile 2 (r / R) := by
  rw [poiseuilleAxialVel_apply, powerLawProfile_apply]; norm_num; ring

/-! ### 2. Averaged Nondimensional, Dimensional, and Area–Flux PDE Systems -/

/-- Nondimensional averaged mass and momentum PDE system for mean velocity `U` and radius `R`,
guarded by positive radius `0 < R x t` and classical differentiability of all occurring
derivatives. -/
def SatisfiesAveragedFlowSystem (ε Re τ σ α psiDeriv1 : ℝ) (φ : ℝ → ℝ)
    (Ω : Set (ℝ × ℝ)) (U R : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t, (x, t) ∈ Ω →
    0 < R x t ∧
    DifferentiableAt ℝ (fun b ↦ R x b ^ 2) t ∧
    DifferentiableAt ℝ (fun a ↦ U a t * R a t ^ 2) x ∧
    DifferentiableAt ℝ (fun b ↦ R x b ^ 2 * U x b) t ∧
    DifferentiableAt ℝ (fun a ↦ R a t ^ 2 * U a t ^ 2) x ∧
    DifferentiableAt ℝ φ (R x t) ∧
    DifferentiableAt ℝ (fun a ↦ R a t) x ∧
    DifferentiableAt ℝ (fun a ↦ dx2 R a t) x ∧
    DifferentiableAt ℝ (fun a ↦ dxx2 R a t) x ∧
    dt2 (fun a b ↦ R a b ^ 2) x t + dx2 (fun a b ↦ U a b * R a b ^ 2) x t = 0 ∧
    ε ^ 2 * Re *
        (dt2 (fun a b ↦ R a b ^ 2 * U a b) x t + α * dx2 (fun a b ↦ R a b ^ 2 * U a b ^ 2) x t) =
      -(R x t ^ 2) *
        (τ * deriv φ (R x t) * dx2 R x t -
          σ * dx2 R x t * dxx2 R x t - σ * R x t * dxxx2 R x t) +
        2 * psiDeriv1 * U x t

theorem SatisfiesAveragedFlowSystem_def (ε Re τ σ α psiDeriv1 : ℝ) (φ : ℝ → ℝ)
    (Ω : Set (ℝ × ℝ)) (U R : ℝ → ℝ → ℝ) :
    SatisfiesAveragedFlowSystem ε Re τ σ α psiDeriv1 φ Ω U R ↔
      ∀ x t, (x, t) ∈ Ω →
        0 < R x t ∧
        DifferentiableAt ℝ (fun b ↦ R x b ^ 2) t ∧
        DifferentiableAt ℝ (fun a ↦ U a t * R a t ^ 2) x ∧
        DifferentiableAt ℝ (fun b ↦ R x b ^ 2 * U x b) t ∧
        DifferentiableAt ℝ (fun a ↦ R a t ^ 2 * U a t ^ 2) x ∧
        DifferentiableAt ℝ φ (R x t) ∧
        DifferentiableAt ℝ (fun a ↦ R a t) x ∧
        DifferentiableAt ℝ (fun a ↦ dx2 R a t) x ∧
        DifferentiableAt ℝ (fun a ↦ dxx2 R a t) x ∧
        dt2 (fun a b ↦ R a b ^ 2) x t + dx2 (fun a b ↦ U a b * R a b ^ 2) x t = 0 ∧
        ε ^ 2 * Re *
            (dt2 (fun a b ↦ R a b ^ 2 * U a b) x t +
              α * dx2 (fun a b ↦ R a b ^ 2 * U a b ^ 2) x t) =
          -(R x t ^ 2) *
            (τ * deriv φ (R x t) * dx2 R x t -
              σ * dx2 R x t * dxx2 R x t - σ * R x t * dxxx2 R x t) +
            2 * psiDeriv1 * U x t := Iff.rfl

/-- Exact dimensional averaged mass and momentum PDE system for mean velocity `U` and radius `R`,
guarded by `ρ ≠ 0`, `R₀ ≠ 0`, positive radius `0 < R x t`, and classical differentiability of all
occurring derivatives. -/
def SatisfiesDimAveragedFlowSystem (ρ ν G R₀ T α psiDeriv1 : ℝ) (φ : ℝ → ℝ)
    (Ω : Set (ℝ × ℝ)) (U R : ℝ → ℝ → ℝ) : Prop :=
  ρ ≠ 0 ∧ R₀ ≠ 0 ∧
  ∀ x t, (x, t) ∈ Ω →
    0 < R x t ∧
    DifferentiableAt ℝ (fun b ↦ R x b ^ 2) t ∧
    DifferentiableAt ℝ (fun a ↦ U a t * R a t ^ 2) x ∧
    DifferentiableAt ℝ (fun b ↦ U x b * R x b ^ 2) t ∧
    DifferentiableAt ℝ (fun a ↦ U a t ^ 2 * R a t ^ 2) x ∧
    DifferentiableAt ℝ φ (R x t / R₀) ∧
    DifferentiableAt ℝ (fun a ↦ R a t) x ∧
    DifferentiableAt ℝ (fun a ↦ dx2 R a t) x ∧
    DifferentiableAt ℝ (fun a ↦ dxx2 R a t) x ∧
    dt2 (fun a b ↦ R a b ^ 2) x t + dx2 (fun a b ↦ U a b * R a b ^ 2) x t = 0 ∧
    dt2 (fun a b ↦ U a b * R a b ^ 2) x t + α * dx2 (fun a b ↦ U a b ^ 2 * R a b ^ 2) x t =
      -(R x t ^ 2 / ρ) *
        ((G / R₀) * deriv φ (R x t / R₀) * dx2 R x t -
          T * dx2 R x t * dxx2 R x t - T * R x t * dxxx2 R x t) +
        2 * ν * psiDeriv1 * U x t

theorem SatisfiesDimAveragedFlowSystem_def (ρ ν G R₀ T α psiDeriv1 : ℝ) (φ : ℝ → ℝ)
    (Ω : Set (ℝ × ℝ)) (U R : ℝ → ℝ → ℝ) :
    SatisfiesDimAveragedFlowSystem ρ ν G R₀ T α psiDeriv1 φ Ω U R ↔
      ρ ≠ 0 ∧ R₀ ≠ 0 ∧
      ∀ x t, (x, t) ∈ Ω →
        0 < R x t ∧
        DifferentiableAt ℝ (fun b ↦ R x b ^ 2) t ∧
        DifferentiableAt ℝ (fun a ↦ U a t * R a t ^ 2) x ∧
        DifferentiableAt ℝ (fun b ↦ U x b * R x b ^ 2) t ∧
        DifferentiableAt ℝ (fun a ↦ U a t ^ 2 * R a t ^ 2) x ∧
        DifferentiableAt ℝ φ (R x t / R₀) ∧
        DifferentiableAt ℝ (fun a ↦ R a t) x ∧
        DifferentiableAt ℝ (fun a ↦ dx2 R a t) x ∧
        DifferentiableAt ℝ (fun a ↦ dxx2 R a t) x ∧
        dt2 (fun a b ↦ R a b ^ 2) x t + dx2 (fun a b ↦ U a b * R a b ^ 2) x t = 0 ∧
        dt2 (fun a b ↦ U a b * R a b ^ 2) x t + α * dx2 (fun a b ↦ U a b ^ 2 * R a b ^ 2) x t =
          -(R x t ^ 2 / ρ) *
            ((G / R₀) * deriv φ (R x t / R₀) * dx2 R x t -
              T * dx2 R x t * dxx2 R x t - T * R x t * dxxx2 R x t) +
            2 * ν * psiDeriv1 * U x t := Iff.rfl

/-- Area–flux (`A = π R^2`, `Q = U A`) formulation of the dimensional averaged flow system,
guarded by `ρ ≠ 0`, `R₀ ≠ 0`, positive radius `0 < R x t`, and classical differentiability of all
occurring derivatives. -/
def SatisfiesAreaFluxFlowSystem (ρ ν G R₀ T α psiDeriv1 : ℝ) (φ : ℝ → ℝ)
    (Ω : Set (ℝ × ℝ)) (U R : ℝ → ℝ → ℝ) : Prop :=
  let A : ℝ → ℝ → ℝ := fun a b ↦ Real.pi * R a b ^ 2
  let Q : ℝ → ℝ → ℝ := fun a b ↦ U a b * A a b
  ρ ≠ 0 ∧ R₀ ≠ 0 ∧
  ∀ x t, (x, t) ∈ Ω →
    0 < R x t ∧
    DifferentiableAt ℝ (fun b ↦ R x b ^ 2) t ∧
    DifferentiableAt ℝ (fun a ↦ U a t * R a t ^ 2) x ∧
    DifferentiableAt ℝ (fun b ↦ U x b * R x b ^ 2) t ∧
    DifferentiableAt ℝ (fun a ↦ U a t ^ 2 * R a t ^ 2) x ∧
    DifferentiableAt ℝ φ (R x t / R₀) ∧
    DifferentiableAt ℝ (fun a ↦ R a t) x ∧
    DifferentiableAt ℝ (fun a ↦ dx2 R a t) x ∧
    DifferentiableAt ℝ (fun a ↦ dxx2 R a t) x ∧
    dt2 A x t + dx2 Q x t = 0 ∧
    dt2 Q x t + α * dx2 (fun a b ↦ U a b * Q a b) x t =
      -(1 / ρ) * A x t *
        ((G / R₀) * deriv φ (R x t / R₀) * dx2 R x t -
          T * dx2 R x t * dxx2 R x t - T * R x t * dxxx2 R x t) +
        2 * Real.pi * ν * psiDeriv1 * (Q x t / A x t)

theorem SatisfiesAreaFluxFlowSystem_def (ρ ν G R₀ T α psiDeriv1 : ℝ) (φ : ℝ → ℝ)
    (Ω : Set (ℝ × ℝ)) (U R : ℝ → ℝ → ℝ) :
    SatisfiesAreaFluxFlowSystem ρ ν G R₀ T α psiDeriv1 φ Ω U R ↔
      let A : ℝ → ℝ → ℝ := fun a b ↦ Real.pi * R a b ^ 2
      let Q : ℝ → ℝ → ℝ := fun a b ↦ U a b * A a b
      ρ ≠ 0 ∧ R₀ ≠ 0 ∧
      ∀ x t, (x, t) ∈ Ω →
        0 < R x t ∧
        DifferentiableAt ℝ (fun b ↦ R x b ^ 2) t ∧
        DifferentiableAt ℝ (fun a ↦ U a t * R a t ^ 2) x ∧
        DifferentiableAt ℝ (fun b ↦ U x b * R x b ^ 2) t ∧
        DifferentiableAt ℝ (fun a ↦ U a t ^ 2 * R a t ^ 2) x ∧
        DifferentiableAt ℝ φ (R x t / R₀) ∧
        DifferentiableAt ℝ (fun a ↦ R a t) x ∧
        DifferentiableAt ℝ (fun a ↦ dx2 R a t) x ∧
        DifferentiableAt ℝ (fun a ↦ dxx2 R a t) x ∧
        dt2 A x t + dx2 Q x t = 0 ∧
        dt2 Q x t + α * dx2 (fun a b ↦ U a b * Q a b) x t =
          -(1 / ρ) * A x t *
            ((G / R₀) * deriv φ (R x t / R₀) * dx2 R x t -
              T * dx2 R x t * dxx2 R x t - T * R x t * dxxx2 R x t) +
            2 * Real.pi * ν * psiDeriv1 * (Q x t / A x t) := Iff.rfl

/-- Averaged axial momentum identity
`(1 / 2) * ε^2 * Re * ((R^2 * u_avg)_t + (R^2 * (u^2)_avg)_x) = -(1 / 2) * R^2 * p_x + R * u_r(R)`
derived by radial integration of the scaled axial Navier–Stokes momentum equation (with `O(ε^2)`
axial diffusion omitted) and integration by parts via the continuity and kinematic equations. -/
theorem averaged_axial_momentum_identity
    {ε Re : ℝ} {u v : ℝ → ℝ → ℝ → ℝ} {px : ℝ → ℝ → ℝ} {R : ℝ → ℝ → ℝ}
    {x₀ t₀ M : ℝ} {ux ut : Set ℝ}
    (hux : ux ∈ 𝓝 x₀) (hut : ut ∈ 𝓝 t₀) (hR_pos : 0 < R x₀ t₀) (hRM : R x₀ t₀ < M)
    (hRx : HasDerivAt (fun x ↦ R x t₀) (dx2 R x₀ t₀) x₀)
    (hRt : HasDerivAt (fun t ↦ R x₀ t) (dt2 R x₀ t₀) t₀)
    (hux_cont : ContinuousOn (fun q : ℝ × ℝ ↦ u q.1 t₀ q.2) (ux ×ˢ Set.Icc 0 M))
    (hut_cont : ContinuousOn (fun q : ℝ × ℝ ↦ u x₀ q.1 q.2) (ut ×ˢ Set.Icc 0 M))
    (hux_d_cont : ContinuousOn (fun q : ℝ × ℝ ↦ dx u q.1 t₀ q.2) (ux ×ˢ Set.Icc 0 M))
    (hut_d_cont : ContinuousOn (fun q : ℝ × ℝ ↦ dt u x₀ q.1 q.2) (ut ×ˢ Set.Icc 0 M))
    (hu_xderiv : ∀ x ∈ ux, ∀ r ∈ Set.Icc 0 M, HasDerivAt (fun y ↦ u y t₀ r) (dx u x t₀ r) x)
    (hu_tderiv : ∀ t ∈ ut, ∀ r ∈ Set.Icc 0 M, HasDerivAt (fun s ↦ u x₀ s r) (dt u x₀ t r) t)
    (hu_r_diff : ∀ r ∈ Set.Ioo 0 (R x₀ t₀), DifferentiableAt ℝ (u x₀ t₀) r)
    (hur_cont : ContinuousOn (dr u x₀ t₀) (Set.Icc 0 (R x₀ t₀)))
    (hur_deriv : ∀ r ∈ Set.Ioo 0 (R x₀ t₀), DifferentiableAt ℝ (fun s ↦ s * dr u x₀ t₀ s) r)
    (hv_cont : ContinuousOn (v x₀ t₀) (Set.Icc 0 (R x₀ t₀)))
    (hv_deriv : ∀ r ∈ Set.Ioo 0 (R x₀ t₀), DifferentiableAt ℝ (fun s ↦ s * v x₀ t₀ s) r)
    (h_mom : ∀ r ∈ Set.Ioo 0 (R x₀ t₀),
      ε ^ 2 * Re * (dt u x₀ t₀ r + u x₀ t₀ r * dx u x₀ t₀ r + v x₀ t₀ r * dr u x₀ t₀ r) =
        -px x₀ t₀ + (1 / r) * deriv (fun s ↦ s * dr u x₀ t₀ s) r)
    (h_cont : ∀ r ∈ Set.Ioo 0 (R x₀ t₀),
      dx u x₀ t₀ r + (1 / r) * deriv (fun s ↦ s * v x₀ t₀ s) r = 0)
    (h_kin : dt2 R x₀ t₀ + u x₀ t₀ (R x₀ t₀) * dx2 R x₀ t₀ = v x₀ t₀ (R x₀ t₀)) :
    let uBar : ℝ → ℝ → ℝ := fun x t ↦ crossSectionAvg (R x t) (u x t)
    let uSqBar : ℝ → ℝ → ℝ := fun x t ↦ crossSectionAvg (R x t) (fun r ↦ u x t r ^ 2)
    (1 / 2 : ℝ) * ε ^ 2 * Re *
        (dt2 (fun x t ↦ R x t ^ 2 * uBar x t) x₀ t₀ +
          dx2 (fun x t ↦ R x t ^ 2 * uSqBar x t) x₀ t₀) =
      -(1 / 2 : ℝ) * R x₀ t₀ ^ 2 * px x₀ t₀ + R x₀ t₀ * dr u x₀ t₀ (R x₀ t₀) := by
  intro uBar uSqBar
  have h_leib_t := hasDerivAt_intervalIntegral_upper
    (f := fun t r ↦ r * u x₀ t r) (fx := fun t r ↦ r * dt u x₀ t r)
    hut le_rfl hR_pos.le hR_pos hRM hRt
    (continuousOn_snd.fun_mul hut_cont) (continuousOn_snd.fun_mul hut_d_cont)
    (fun t ht r hr ↦ (hu_tderiv t ht r hr).const_mul r)
  have h_leib_x := hasDerivAt_intervalIntegral_upper
    (f := fun x r ↦ r * u x t₀ r ^ 2) (fx := fun x r ↦ r * (2 * u x t₀ r * dx u x t₀ r))
    hux le_rfl hR_pos.le hR_pos hRM hRx
    (continuousOn_snd.fun_mul (hux_cont.pow 2))
    (continuousOn_snd.fun_mul ((continuousOn_const.mul hux_cont).mul hux_d_cont))
    (fun x hx r hr ↦ by
      have hp := (hu_xderiv x hx r hr).fun_pow 2
      have hp' : HasDerivAt (fun y ↦ u y t₀ r ^ 2) (2 * u x t₀ r * dx u x t₀ r) x := by
        simpa [mul_comm, mul_assoc] using hp
      exact hp'.const_mul r)
  have h_dt_R2u : dt2 (fun x t ↦ R x t ^ 2 * uBar x t) x₀ t₀ =
      2 * (R x₀ t₀ * u x₀ t₀ (R x₀ t₀) * dt2 R x₀ t₀ +
        ∫ r in (0 : ℝ)..R x₀ t₀, r * dt u x₀ t₀ r) := by
    have hev : (fun t ↦ R x₀ t ^ 2 * uBar x₀ t) =ᶠ[𝓝 t₀]
        (fun t ↦ 2 * ∫ r in (0 : ℝ)..R x₀ t, r * u x₀ t r) := by
      filter_upwards [hRt.continuousAt.tendsto (Ioi_mem_nhds hR_pos)] with t (ht : 0 < R x₀ t)
      change R x₀ t ^ 2 * crossSectionAvg (R x₀ t) (u x₀ t) = _
      rw [crossSectionAvg_apply]
      have hR0 : R x₀ t ≠ 0 := ht.ne'
      rw [intervalIntegral.integral_congr (fun r _ ↦ mul_comm (u x₀ t r) r)]; field_simp
    rw [dt2_apply, hev.deriv_eq, deriv_const_mul_field, h_leib_t.deriv]
  have h_dx_R2u2 : dx2 (fun x t ↦ R x t ^ 2 * uSqBar x t) x₀ t₀ =
      2 * (R x₀ t₀ * u x₀ t₀ (R x₀ t₀) ^ 2 * dx2 R x₀ t₀ +
        ∫ r in (0 : ℝ)..R x₀ t₀, r * (2 * u x₀ t₀ r * dx u x₀ t₀ r)) := by
    have hev : (fun x ↦ R x t₀ ^ 2 * uSqBar x t₀) =ᶠ[𝓝 x₀]
        (fun x ↦ 2 * ∫ r in (0 : ℝ)..R x t₀, r * u x t₀ r ^ 2) := by
      filter_upwards [hRx.continuousAt.tendsto (Ioi_mem_nhds hR_pos)] with x (hx : 0 < R x t₀)
      change R x t₀ ^ 2 * crossSectionAvg (R x t₀) (fun r ↦ u x t₀ r ^ 2) = _
      rw [crossSectionAvg_apply]
      have hR0 : R x t₀ ≠ 0 := hx.ne'
      rw [intervalIntegral.integral_congr (fun r _ ↦ mul_comm (u x t₀ r ^ 2) r)]; field_simp
    rw [dx2_apply, hev.deriv_eq, deriv_const_mul_field, h_leib_x.deriv]
  have hIcc_sub : [[(0 : ℝ), R x₀ t₀]] ⊆ Set.Icc 0 M :=
    uIcc_subset_Icc ⟨le_rfl, hR_pos.le.trans hRM.le⟩ ⟨hR_pos.le, hRM.le⟩
  have hu0_cont : ContinuousOn (u x₀ t₀) (Set.Icc 0 (R x₀ t₀)) :=
    hux_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun r hr ↦ ⟨mem_of_mem_nhds hux, hIcc_sub (uIcc_of_le hR_pos.le ▸ hr)⟩)
  have hux0_cont : ContinuousOn (dx u x₀ t₀) (Set.Icc 0 (R x₀ t₀)) :=
    hux_d_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun r hr ↦ ⟨mem_of_mem_nhds hux, hIcc_sub (uIcc_of_le hR_pos.le ▸ hr)⟩)
  have hut0_cont : ContinuousOn (dt u x₀ t₀) (Set.Icc 0 (R x₀ t₀)) :=
    hut_d_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun r hr ↦ ⟨mem_of_mem_nhds hut, hIcc_sub (uIcc_of_le hR_pos.le ▸ hr)⟩)
  have hint_ut : IntervalIntegrable (fun r ↦ r * dt u x₀ t₀ r) volume 0 (R x₀ t₀) :=
    ((continuous_id.continuousOn.mul hut0_cont).mono
      (by rw [uIcc_of_le hR_pos.le])).intervalIntegrable
  have hint_uux : IntervalIntegrable (fun r ↦ r * u x₀ t₀ r * dx u x₀ t₀ r) volume 0 (R x₀ t₀) :=
    (((continuous_id.continuousOn.mul hu0_cont).mul hux0_cont).mono
      (by rw [uIcc_of_le hR_pos.le])).intervalIntegrable
  have h_vu_deriv : ∀ r ∈ Set.Ioo 0 (R x₀ t₀),
      HasDerivAt (fun s ↦ s * v x₀ t₀ s * u x₀ t₀ s)
        (r * v x₀ t₀ r * dr u x₀ t₀ r - r * u x₀ t₀ r * dx u x₀ t₀ r) r := by
    intro r hr
    have h_prod := (hv_deriv r hr).hasDerivAt.fun_mul (hu_r_diff r hr).hasDerivAt
    have hc := congrArg (fun z ↦ r * z) (h_cont r hr)
    rw [mul_add, ← mul_assoc, mul_one_div_cancel hr.1.ne', one_mul, mul_zero] at hc
    have h_rv_deriv : deriv (fun s ↦ s * v x₀ t₀ s) r = -(r * dx u x₀ t₀ r) := by linarith
    rw [h_rv_deriv] at h_prod
    have h_eq : -(r * dx u x₀ t₀ r) * u x₀ t₀ r + r * v x₀ t₀ r * deriv (u x₀ t₀) r =
        r * v x₀ t₀ r * dr u x₀ t₀ r - r * u x₀ t₀ r * dx u x₀ t₀ r := by
      rw [dr_apply]; ring
    rwa [h_eq] at h_prod
  have hint_vu_d : IntervalIntegrable
      (fun r ↦ r * v x₀ t₀ r * dr u x₀ t₀ r - r * u x₀ t₀ r * dx u x₀ t₀ r) volume 0 (R x₀ t₀) :=
    ((((continuous_id.continuousOn.mul hv_cont).mul hur_cont).sub
      ((continuous_id.continuousOn.mul hu0_cont).mul hux0_cont)).mono
      (by rw [uIcc_of_le hR_pos.le])).intervalIntegrable
  have h_ftc_vu := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR_pos.le
    ((continuousOn_id.fun_mul hv_cont).fun_mul hu0_cont) h_vu_deriv hint_vu_d
  simp only [id_eq, zero_mul, sub_zero] at h_ftc_vu
  have hint_vur : IntervalIntegrable (fun r ↦ r * v x₀ t₀ r * dr u x₀ t₀ r) volume 0 (R x₀ t₀) :=
    (((continuous_id.continuousOn.mul hv_cont).mul hur_cont).mono
      (by rw [uIcc_of_le hR_pos.le])).intervalIntegrable
  rw [intervalIntegral.integral_sub hint_vur hint_uux] at h_ftc_vu
  have h_int_vur : ∫ r in (0 : ℝ)..R x₀ t₀, r * v x₀ t₀ r * dr u x₀ t₀ r =
      R x₀ t₀ * v x₀ t₀ (R x₀ t₀) * u x₀ t₀ (R x₀ t₀) +
        ∫ r in (0 : ℝ)..R x₀ t₀, r * u x₀ t₀ r * dx u x₀ t₀ r := by linarith
  have h_lhs_int : ∫ r in (0 : ℝ)..R x₀ t₀,
      ε ^ 2 * Re * (r * dt u x₀ t₀ r + r * u x₀ t₀ r * dx u x₀ t₀ r +
        r * v x₀ t₀ r * dr u x₀ t₀ r) =
      (1 / 2 : ℝ) * ε ^ 2 * Re *
        (dt2 (fun x t ↦ R x t ^ 2 * uBar x t) x₀ t₀ +
          dx2 (fun x t ↦ R x t ^ 2 * uSqBar x t) x₀ t₀) := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hint_ut.add hint_uux) hint_vur,
      intervalIntegral.integral_add hint_ut hint_uux, h_int_vur]
    have h2 : ∫ r in (0 : ℝ)..R x₀ t₀, r * (2 * u x₀ t₀ r * dx u x₀ t₀ r) =
        2 * ∫ r in (0 : ℝ)..R x₀ t₀, r * u x₀ t₀ r * dx u x₀ t₀ r := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr (fun r _ ↦ by ring)
    rw [h_dt_R2u, h_dx_R2u2, h2, ← h_kin]; ring
  have h_rhs_eq : Set.EqOn
      (fun r ↦ ε ^ 2 * Re * (r * dt u x₀ t₀ r + r * u x₀ t₀ r * dx u x₀ t₀ r +
        r * v x₀ t₀ r * dr u x₀ t₀ r))
      (fun r ↦ -(px x₀ t₀ * r) + deriv (fun s ↦ s * dr u x₀ t₀ s) r)
      (Set.Ioo 0 (R x₀ t₀)) := by
    intro r hr
    have hm := congrArg (fun z ↦ r * z) (h_mom r hr)
    have hr0 : r ≠ 0 := hr.1.ne'
    have h1 : r * (-px x₀ t₀ + 1 / r * deriv (fun s ↦ s * dr u x₀ t₀ s) r) =
        -(px x₀ t₀ * r) + deriv (fun s ↦ s * dr u x₀ t₀ s) r := by field_simp
    rw [h1] at hm; linarith
  have hint_lhs : IntervalIntegrable
      (fun r ↦ ε ^ 2 * Re * (r * dt u x₀ t₀ r + r * u x₀ t₀ r * dx u x₀ t₀ r +
        r * v x₀ t₀ r * dr u x₀ t₀ r)) volume 0 (R x₀ t₀) :=
    ((hint_ut.add hint_uux).add hint_vur).const_mul _
  have hint_pxr : IntervalIntegrable (fun r ↦ -(px x₀ t₀ * r)) volume 0 (R x₀ t₀) :=
    (continuous_id.const_mul (px x₀ t₀)).neg.intervalIntegrable 0 (R x₀ t₀)
  have hint_rur_d : IntervalIntegrable (fun r ↦ deriv (fun s ↦ s * dr u x₀ t₀ s) r)
      volume 0 (R x₀ t₀) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR_pos.le,
      integrableOn_Ioc_iff_integrableOn_Ioo]
    have hsub := hint_lhs.sub hint_pxr
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR_pos.le,
      integrableOn_Ioc_iff_integrableOn_Ioo] at hsub
    exact hsub.congr_fun (fun r hr ↦ by
      change ε ^ 2 * Re * (r * dt u x₀ t₀ r + r * u x₀ t₀ r * dx u x₀ t₀ r +
        r * v x₀ t₀ r * dr u x₀ t₀ r) - -(px x₀ t₀ * r) = deriv (fun s ↦ s * dr u x₀ t₀ s) r
      linarith [h_rhs_eq hr]) measurableSet_Ioo
  have h_ftc_rur : ∫ r in (0 : ℝ)..R x₀ t₀, deriv (fun s ↦ s * dr u x₀ t₀ s) r =
      R x₀ t₀ * dr u x₀ t₀ (R x₀ t₀) := by
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR_pos.le
      (continuous_id.continuousOn.mul hur_cont) (fun r hr ↦ (hur_deriv r hr).hasDerivAt) hint_rur_d
  have h_int_eq : ∫ r in (0 : ℝ)..R x₀ t₀,
      ε ^ 2 * Re * (r * dt u x₀ t₀ r + r * u x₀ t₀ r * dx u x₀ t₀ r +
        r * v x₀ t₀ r * dr u x₀ t₀ r) =
      ∫ r in (0 : ℝ)..R x₀ t₀, (-(px x₀ t₀ * r) + deriv (fun s ↦ s * dr u x₀ t₀ s) r) := by
    simp_rw [intervalIntegral.integral_of_le hR_pos.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo h_rhs_eq
  rw [h_lhs_int, intervalIntegral.integral_add hint_pxr hint_rur_d,
    intervalIntegral.integral_neg, intervalIntegral.integral_const_mul, integral_id,
    h_ftc_rur] at h_int_eq
  rw [h_int_eq]; ring

/-- Derivation of the nondimensional averaged flow system `SatisfiesAveragedFlowSystem` from
averaged mass conservation, the averaged axial momentum identity, velocity profile ansatz
`u(x, t, r) = U(x, t) * ψ(r / R(x, t))`, and the scaled constitutive law. -/
theorem averagedFlowSystem_from_cylindrical
    {ε Re τ σ : ℝ} {φ ψ : ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    {u : ℝ → ℝ → ℝ → ℝ} {U R : ℝ → ℝ → ℝ}
    (hR_pos : ∀ x t, (x, t) ∈ Ω → 0 < R x t)
    (h_reg : ∀ x t, (x, t) ∈ Ω →
      DifferentiableAt ℝ (fun b ↦ R x b ^ 2) t ∧
      DifferentiableAt ℝ (fun a ↦ U a t * R a t ^ 2) x ∧
      DifferentiableAt ℝ (fun b ↦ R x b ^ 2 * U x b) t ∧
      DifferentiableAt ℝ (fun a ↦ R a t ^ 2 * U a t ^ 2) x ∧
      DifferentiableAt ℝ φ (R x t) ∧
      DifferentiableAt ℝ (fun a ↦ R a t) x ∧
      DifferentiableAt ℝ (fun a ↦ dx2 R a t) x ∧
      DifferentiableAt ℝ (fun a ↦ dxx2 R a t) x)
    (h_mass : ∀ x t, (x, t) ∈ Ω →
      dt2 (fun a b ↦ R a b ^ 2) x t + dx2 (fun a b ↦ U a b * R a b ^ 2) x t = 0)
    (h_mom : ∀ x t, (x, t) ∈ Ω →
      (1 / 2 : ℝ) * ε ^ 2 * Re *
          (dt2 (fun a b ↦ R a b ^ 2 * U a b) x t +
            dx2 (fun a b ↦ R a b ^ 2 * (shapeFactor ψ * U a b ^ 2)) x t) =
        -(1 / 2 : ℝ) * R x t ^ 2 *
          (τ * deriv φ (R x t) * dx2 R x t -
            σ * dx2 R x t * dxx2 R x t - σ * R x t * dxxx2 R x t) +
          R x t * dr u x t (R x t))
    (h_prof : ∀ x t, (x, t) ∈ Ω → dr u x t (R x t) = U x t * deriv ψ 1 / R x t) :
    SatisfiesAveragedFlowSystem ε Re τ σ (shapeFactor ψ) (deriv ψ 1) φ Ω U R := by
  intro x t hxt
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ := h_reg x t hxt
  refine ⟨hR_pos x t hxt, r1, r2, r3, r4, r5, r6, r7, r8, h_mass x t hxt, ?_⟩
  have hm := congrArg (fun z ↦ 2 * z) (h_mom x t hxt)
  have h_dx : dx2 (fun a b ↦ R a b ^ 2 * (shapeFactor ψ * U a b ^ 2)) x t =
      shapeFactor ψ * dx2 (fun a b ↦ R a b ^ 2 * U a b ^ 2) x t := by
    have hfun : (fun a ↦ R a t ^ 2 * (shapeFactor ψ * U a t ^ 2)) =
        fun a ↦ shapeFactor ψ * (R a t ^ 2 * U a t ^ 2) := by ext a; ring
    rw [dx2_apply, hfun, dx2_apply]; exact deriv_const_mul (shapeFactor ψ) r4
  have h_wall : 2 * (R x t * dr u x t (R x t)) = 2 * deriv ψ 1 * U x t := by
    rw [h_prof x t hxt]; have hR0 := (hR_pos x t hxt).ne'; field_simp
  rw [h_dx] at hm; linarith

private lemma scale2_dx_div_diff_iff {d L T0 : ℝ} (hL : L ≠ 0) (hd : d ≠ 0)
    (g : ℝ → ℝ → ℝ) (x t : ℝ) :
    DifferentiableAt ℝ (fun s ↦ dx2 (fun a b ↦ g (L * a) (T0 * b) / d) s t) x ↔
      DifferentiableAt ℝ (fun s ↦ dx2 g s (T0 * t)) (L * x) := by
  have hfun : (fun s ↦ dx2 (fun a b ↦ g (L * a) (T0 * b) / d) s t) =
      fun s ↦ dx2 g (L * s) (T0 * t) / (d / L) := by
    ext s; rw [dx2_apply, dx2_apply, deriv_comp_const_mul_div (fun y ↦ g y (T0 * t)) hL]
    field_simp [hL, hd]
  rw [hfun]
  exact differentiableAt_comp_const_mul_div_iff
    (g := fun s ↦ dx2 g s (T0 * t)) hL (div_ne_zero hd hL)

private lemma scale2_dxx_div_diff_iff {d L T0 : ℝ} (hL : L ≠ 0) (hd : d ≠ 0)
    (g : ℝ → ℝ → ℝ) (x t : ℝ) :
    DifferentiableAt ℝ (fun s ↦ dxx2 (fun a b ↦ g (L * a) (T0 * b) / d) s t) x ↔
      DifferentiableAt ℝ (fun s ↦ dxx2 g s (T0 * t)) (L * x) := by
  have hfun : (fun s ↦ dxx2 (fun a b ↦ g (L * a) (T0 * b) / d) s t) =
      fun s ↦ dxx2 g (L * s) (T0 * t) / (d / L ^ 2) := by
    ext s; rw [scale2_dxx_div hL]; field_simp [hL, hd]
  rw [hfun]
  exact differentiableAt_comp_const_mul_div_iff
    (g := fun s ↦ dxx2 g s (T0 * t)) hL (div_ne_zero hd (pow_ne_zero 2 hL))

/-- Equivalence between the nondimensional averaged flow system and the exact dimensional
averaged flow system under lubrication rescaling, preserving radius positivity and full
differentiability. -/
theorem dimAveragedFlowSystem_rescaling_iff {ρ ν G R₀ T L V_x α psiDeriv1 : ℝ}
    (hρ : 0 < ρ) (hL : 0 < L) (hR₀ : 0 < R₀) (hV : 0 < V_x) (hν : 0 < ν) (hT : T ≠ 0)
    {φ : ℝ → ℝ} {Ω : Set (ℝ × ℝ)} {U R : ℝ → ℝ → ℝ} :
    SatisfiesDimAveragedFlowSystem ρ ν G R₀ T α psiDeriv1 φ Ω U R ↔
      SatisfiesAveragedFlowSystem (aspectRatio R₀ L) (reynoldsNumber L V_x ν)
        (tubeNumber R₀ L V_x ν G ρ) (scaledTension R₀ L ρ ν V_x T) α psiDeriv1 φ
        (scaleDomain L V_x Ω) (fun x t ↦ U (L * x) ((L / V_x) * t) / V_x)
        (scaleRadius R₀ L V_x R) := by
  set U' : ℝ → ℝ → ℝ := fun x t ↦ U (L * x) ((L / V_x) * t) / V_x
  set R' : ℝ → ℝ → ℝ := scaleRadius R₀ L V_x R
  have hc_t : L / V_x ≠ 0 := div_ne_zero hL.ne' hV.ne'
  have hR'_unfold : R' = fun a b ↦ R (L * a) ((L / V_x) * b) / R₀ := rfl
  have h_dt_R2 : ∀ x' t', dt2 (fun a b ↦ R' a b ^ 2) x' t' =
      (L / (R₀ ^ 2 * V_x)) * dt2 (fun a b ↦ R a b ^ 2) (L * x') ((L / V_x) * t') := by
    intro x' t'
    have hfun : (fun a b ↦ R' a b ^ 2) =
        fun a b ↦ (R (L * a) ((L / V_x) * b) ^ 2) / R₀ ^ 2 := by
      ext a b; rw [hR'_unfold]; ring
    rw [hfun, scale2_dt_div hc_t (fun a b ↦ R a b ^ 2)]; ring
  have h_dx_UR2 : ∀ x' t', dx2 (fun a b ↦ U' a b * R' a b ^ 2) x' t' =
      (L / (R₀ ^ 2 * V_x)) * dx2 (fun a b ↦ U a b * R a b ^ 2) (L * x') ((L / V_x) * t') := by
    intro x' t'
    have hfun : (fun a b ↦ U' a b * R' a b ^ 2) =
        fun a b ↦ (U (L * a) ((L / V_x) * b) * R (L * a) ((L / V_x) * b) ^ 2) / (V_x * R₀ ^ 2) := by
      ext a b; dsimp [U']; rw [hR'_unfold]; ring
    rw [hfun, scale2_dx_div hL.ne' (fun a b ↦ U a b * R a b ^ 2)]; ring
  have h_dt_R2U : ∀ x' t', dt2 (fun a b ↦ R' a b ^ 2 * U' a b) x' t' =
      (L / (R₀ ^ 2 * V_x ^ 2)) * dt2 (fun a b ↦ U a b * R a b ^ 2) (L * x') ((L / V_x) * t') := by
    intro x' t'
    have hfun : (fun a b ↦ R' a b ^ 2 * U' a b) =
        fun a b ↦ (U (L * a) ((L / V_x) * b) * R (L * a) ((L / V_x) * b) ^ 2) / (R₀ ^ 2 * V_x) := by
      ext a b; dsimp [U']; rw [hR'_unfold]; ring
    rw [hfun, scale2_dt_div hc_t (fun a b ↦ U a b * R a b ^ 2)]; ring
  have h_dx_R2U2 : ∀ x' t', dx2 (fun a b ↦ R' a b ^ 2 * U' a b ^ 2) x' t' =
      (L / (R₀ ^ 2 * V_x ^ 2)) *
        dx2 (fun a b ↦ U a b ^ 2 * R a b ^ 2) (L * x') ((L / V_x) * t') := by
    intro x' t'
    have hfun : (fun a b ↦ R' a b ^ 2 * U' a b ^ 2) =
        fun a b ↦ (U (L * a) ((L / V_x) * b) ^ 2 * R (L * a) ((L / V_x) * b) ^ 2) /
          (R₀ ^ 2 * V_x ^ 2) := by
      ext a b; dsimp [U']; rw [hR'_unfold]; ring
    rw [hfun, scale2_dx_div hL.ne' (fun a b ↦ U a b ^ 2 * R a b ^ 2)]
  have h_eps2Re : aspectRatio R₀ L ^ 2 * reynoldsNumber L V_x ν * (L / (R₀ ^ 2 * V_x ^ 2)) =
      1 / (ν * V_x) := by rw [aspectRatio_apply, reynoldsNumber_apply]; field_simp
  have h_tau : aspectRatio R₀ L ^ 2 * reynoldsNumber L V_x ν * (G / (ρ * V_x ^ 2)) * (L / R₀) =
      (1 / (ν * V_x)) * (R₀ ^ 2 * (G / (ρ * R₀))) := by
    rw [aspectRatio_apply, reynoldsNumber_apply]; field_simp
  have h_sig : scaledTension R₀ L ρ ν V_x T * (L ^ 3 / R₀ ^ 2) =
      (1 / (ν * V_x)) * (R₀ ^ 2 * (T / ρ)) := by
    rw [scaledTension_eq hL.ne' hρ.ne' hν.ne' hV.ne' hT]; field_simp
  have h_reg : ∀ x' t',
      (0 < R' x' t' ↔ 0 < R (L * x') ((L / V_x) * t')) ∧
      (DifferentiableAt ℝ (fun b ↦ R' x' b ^ 2) t' ↔
        DifferentiableAt ℝ (fun b ↦ R (L * x') b ^ 2) ((L / V_x) * t')) ∧
      (DifferentiableAt ℝ (fun a ↦ U' a t' * R' a t' ^ 2) x' ↔
        DifferentiableAt ℝ (fun a ↦ U a ((L / V_x) * t') * R a ((L / V_x) * t') ^ 2) (L * x')) ∧
      (DifferentiableAt ℝ (fun b ↦ R' x' b ^ 2 * U' x' b) t' ↔
        DifferentiableAt ℝ (fun b ↦ U (L * x') b * R (L * x') b ^ 2) ((L / V_x) * t')) ∧
      (DifferentiableAt ℝ (fun a ↦ R' a t' ^ 2 * U' a t' ^ 2) x' ↔
        DifferentiableAt ℝ
          (fun a ↦ U a ((L / V_x) * t') ^ 2 * R a ((L / V_x) * t') ^ 2) (L * x')) ∧
      (DifferentiableAt ℝ φ (R' x' t') ↔
        DifferentiableAt ℝ φ (R (L * x') ((L / V_x) * t') / R₀)) ∧
      (DifferentiableAt ℝ (fun a ↦ R' a t') x' ↔
        DifferentiableAt ℝ (fun a ↦ R a ((L / V_x) * t')) (L * x')) ∧
      (DifferentiableAt ℝ (fun a ↦ dx2 R' a t') x' ↔
        DifferentiableAt ℝ (fun a ↦ dx2 R a ((L / V_x) * t')) (L * x')) ∧
      (DifferentiableAt ℝ (fun a ↦ dxx2 R' a t') x' ↔
        DifferentiableAt ℝ (fun a ↦ dxx2 R a ((L / V_x) * t')) (L * x')) := by
    intro x' t'
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [show R' x' t' = R (L * x') ((L / V_x) * t') / R₀ from rfl, div_pos_iff]
      exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h2 ↦ absurd hR₀ (not_lt.mpr h2.2.le)),
        fun h ↦ Or.inl ⟨h, hR₀⟩⟩
    · have hfun : (fun b ↦ R' x' b ^ 2) = fun b ↦ R (L * x') ((L / V_x) * b) ^ 2 / R₀ ^ 2 := by
        ext b; rw [hR'_unfold]; ring
      rw [hfun]
      exact differentiableAt_comp_const_mul_div_iff
        (g := fun s ↦ R (L * x') s ^ 2) hc_t (pow_ne_zero 2 hR₀.ne')
    · have hfun : (fun a ↦ U' a t' * R' a t' ^ 2) =
          fun a ↦ (U (L * a) ((L / V_x) * t') * R (L * a) ((L / V_x) * t') ^ 2) /
            (V_x * R₀ ^ 2) := by
        ext a; dsimp [U']; rw [hR'_unfold]; ring
      rw [hfun]
      exact differentiableAt_comp_const_mul_div_iff
        (g := fun s ↦ U s ((L / V_x) * t') * R s ((L / V_x) * t') ^ 2)
        hL.ne' (mul_ne_zero hV.ne' (pow_ne_zero 2 hR₀.ne'))
    · have hfun : (fun b ↦ R' x' b ^ 2 * U' x' b) =
          fun b ↦ (U (L * x') ((L / V_x) * b) * R (L * x') ((L / V_x) * b) ^ 2) /
            (R₀ ^ 2 * V_x) := by
        ext b; dsimp [U']; rw [hR'_unfold]; ring
      rw [hfun]
      exact differentiableAt_comp_const_mul_div_iff
        (g := fun s ↦ U (L * x') s * R (L * x') s ^ 2)
        hc_t (mul_ne_zero (pow_ne_zero 2 hR₀.ne') hV.ne')
    · have hfun : (fun a ↦ R' a t' ^ 2 * U' a t' ^ 2) =
          fun a ↦ (U (L * a) ((L / V_x) * t') ^ 2 * R (L * a) ((L / V_x) * t') ^ 2) /
            (R₀ ^ 2 * V_x ^ 2) := by
        ext a; dsimp [U']; rw [hR'_unfold]; ring
      rw [hfun]
      exact differentiableAt_comp_const_mul_div_iff
        (g := fun s ↦ U s ((L / V_x) * t') ^ 2 * R s ((L / V_x) * t') ^ 2)
        hL.ne' (mul_ne_zero (pow_ne_zero 2 hR₀.ne') (pow_ne_zero 2 hV.ne'))
    · rfl
    · rw [hR'_unfold]
      exact differentiableAt_comp_const_mul_div_iff
        (g := fun s ↦ R s ((L / V_x) * t')) hL.ne' hR₀.ne'
    · rw [hR'_unfold]; exact scale2_dx_div_diff_iff hL.ne' hR₀.ne' R x' t'
    · rw [hR'_unfold]; exact scale2_dxx_div_diff_iff hL.ne' hR₀.ne' R x' t'
  have h_pt : ∀ x' t',
      (dt2 (fun a b ↦ R' a b ^ 2) x' t' + dx2 (fun a b ↦ U' a b * R' a b ^ 2) x' t' = 0 ∧
       aspectRatio R₀ L ^ 2 * reynoldsNumber L V_x ν *
         (dt2 (fun a b ↦ R' a b ^ 2 * U' a b) x' t' +
           α * dx2 (fun a b ↦ R' a b ^ 2 * U' a b ^ 2) x' t') =
         -(R' x' t' ^ 2) * (tubeNumber R₀ L V_x ν G ρ * deriv φ (R' x' t') * dx2 R' x' t' -
           scaledTension R₀ L ρ ν V_x T * dx2 R' x' t' * dxx2 R' x' t' -
           scaledTension R₀ L ρ ν V_x T * R' x' t' * dxxx2 R' x' t') +
           2 * psiDeriv1 * U' x' t') ↔
      (dt2 (fun a b ↦ R a b ^ 2) (L * x') ((L / V_x) * t') +
         dx2 (fun a b ↦ U a b * R a b ^ 2) (L * x') ((L / V_x) * t') = 0 ∧
       dt2 (fun a b ↦ U a b * R a b ^ 2) (L * x') ((L / V_x) * t') +
         α * dx2 (fun a b ↦ U a b ^ 2 * R a b ^ 2) (L * x') ((L / V_x) * t') =
         -(R (L * x') ((L / V_x) * t') ^ 2 / ρ) *
           ((G / R₀) * deriv φ (R (L * x') ((L / V_x) * t') / R₀) *
             dx2 R (L * x') ((L / V_x) * t') -
             T * dx2 R (L * x') ((L / V_x) * t') * dxx2 R (L * x') ((L / V_x) * t') -
             T * R (L * x') ((L / V_x) * t') * dxxx2 R (L * x') ((L / V_x) * t')) +
           2 * ν * psiDeriv1 * U (L * x') ((L / V_x) * t')) := by
    intro x' t'
    rw [h_dt_R2, h_dx_UR2, h_dt_R2U, h_dx_R2U2, ← mul_add, mul_left_comm α _ _, ← mul_add,
      ← mul_assoc, h_eps2Re, hR'_unfold]
    simp only [U', scale2_dx_div hL.ne' R, scale2_dxx_div hL.ne' R, scale2_dxxx_div hL.ne' R,
      tubeNumber_apply]
    set Rval := R (L * x') ((L / V_x) * t')
    set Rx := dx2 R (L * x') ((L / V_x) * t')
    set Rxx := dxx2 R (L * x') ((L / V_x) * t')
    set Rxxx := dxxx2 R (L * x') ((L / V_x) * t')
    set Uval := U (L * x') ((L / V_x) * t')
    set dφ := deriv φ (Rval / R₀)
    have h_rhs : -(Rval / R₀) ^ 2 *
          (aspectRatio R₀ L ^ 2 * reynoldsNumber L V_x ν * (G / (ρ * V_x ^ 2)) * dφ *
            ((L / R₀) * Rx) -
            scaledTension R₀ L ρ ν V_x T * ((L / R₀) * Rx) * ((L ^ 2 / R₀) * Rxx) -
            scaledTension R₀ L ρ ν V_x T * (Rval / R₀) * ((L ^ 3 / R₀) * Rxxx)) +
          2 * psiDeriv1 * (Uval / V_x) =
        (1 / (ν * V_x)) * (-(Rval ^ 2 / ρ) *
          ((G / R₀) * dφ * Rx - T * Rx * Rxx - T * Rval * Rxxx) + 2 * ν * psiDeriv1 * Uval) := by
      calc _ = -(Rval / R₀) ^ 2 *
              ((aspectRatio R₀ L ^ 2 * reynoldsNumber L V_x ν * (G / (ρ * V_x ^ 2)) * (L / R₀)) *
                dφ * Rx -
                (scaledTension R₀ L ρ ν V_x T * (L ^ 3 / R₀ ^ 2)) * (Rx * Rxx + Rval * Rxxx)) +
              2 * psiDeriv1 * (Uval / V_x) := by ring
        _ = -(Rval / R₀) ^ 2 *
              (((1 / (ν * V_x)) * (R₀ ^ 2 * (G / (ρ * R₀)))) * dφ * Rx -
                ((1 / (ν * V_x)) * (R₀ ^ 2 * (T / ρ))) * (Rx * Rxx + Rval * Rxxx)) +
              2 * psiDeriv1 * (Uval / V_x) := by rw [h_tau, h_sig]
        _ = _ := by field_simp; ring
    rw [h_rhs]
    exact and_congr
      (mul_eq_zero_iff_left (div_pos hL (mul_pos (sq_pos_of_pos hR₀) hV)).ne')
      (mul_left_cancel_iff_of_pos (one_div_pos.mpr (mul_pos hν hV)))
  rw [SatisfiesDimAveragedFlowSystem_def, SatisfiesAveragedFlowSystem_def]
  constructor
  · rintro ⟨_, _, hS⟩ x' t' hxt; rw [mem_scaleDomain_iff] at hxt
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, eq1, eq2⟩ := hS (L * x') ((L / V_x) * t') hxt
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := h_reg x' t'
    obtain ⟨eq1', eq2'⟩ := (h_pt x' t').mpr ⟨eq1, eq2⟩
    exact ⟨e1.mpr g1, e2.mpr g2, e3.mpr g3, e4.mpr g4, e5.mpr g5, e6.mpr g6, e7.mpr g7,
      e8.mpr g8, e9.mpr g9, eq1', eq2'⟩
  · intro hS
    refine ⟨hρ.ne', hR₀.ne', fun x t hxt ↦ ?_⟩
    set x' := x / L; set t' := (V_x / L) * t
    have hx : L * x' = x := mul_div_cancel₀ x hL.ne'
    have ht : (L / V_x) * t' = t := by dsimp [t']; field_simp
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, eq1, eq2⟩ :=
      hS x' t' (by rw [mem_scaleDomain_iff, hx, ht]; exact hxt)
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := h_reg x' t'
    have heq := (h_pt x' t').mp ⟨eq1, eq2⟩
    rw [hx, ht] at e1 e2 e3 e4 e5 e6 e7 e8 e9 heq
    exact ⟨e1.mp g1, e2.mp g2, e3.mp g3, e4.mp g4, e5.mp g5, e6.mp g6, e7.mp g7,
      e8.mp g8, e9.mp g9, heq.1, heq.2⟩

/-- Equivalence between the dimensional `(U, R)` system and the area–flux `(A, Q)` system. -/
theorem areaFluxFlowSystem_iff_dimAveraged {ρ ν G R₀ T α psiDeriv1 : ℝ}
    {φ : ℝ → ℝ} {Ω : Set (ℝ × ℝ)} {U R : ℝ → ℝ → ℝ} :
    SatisfiesAreaFluxFlowSystem ρ ν G R₀ T α psiDeriv1 φ Ω U R ↔
      SatisfiesDimAveragedFlowSystem ρ ν G R₀ T α psiDeriv1 φ Ω U R := by
  have h_pt : ∀ x t,
      0 < R x t →
      DifferentiableAt ℝ (fun s ↦ R x s ^ 2) t →
      DifferentiableAt ℝ (fun s ↦ U x s * R x s ^ 2) t →
      DifferentiableAt ℝ (fun s ↦ U s t * R s t ^ 2) x →
      DifferentiableAt ℝ (fun s ↦ U s t ^ 2 * R s t ^ 2) x →
      ((dt2 (fun a b ↦ Real.pi * R a b ^ 2) x t +
         dx2 (fun a b ↦ U a b * (Real.pi * R a b ^ 2)) x t = 0 ∧
       dt2 (fun a b ↦ U a b * (Real.pi * R a b ^ 2)) x t +
         α * dx2 (fun a b ↦ U a b * (U a b * (Real.pi * R a b ^ 2))) x t =
         -(1 / ρ) * (Real.pi * R x t ^ 2) *
           ((G / R₀) * deriv φ (R x t / R₀) * dx2 R x t -
             T * dx2 R x t * dxx2 R x t - T * R x t * dxxx2 R x t) +
           2 * Real.pi * ν * psiDeriv1 *
             (U x t * (Real.pi * R x t ^ 2) / (Real.pi * R x t ^ 2))) ↔
      (dt2 (fun a b ↦ R a b ^ 2) x t + dx2 (fun a b ↦ U a b * R a b ^ 2) x t = 0 ∧
       dt2 (fun a b ↦ U a b * R a b ^ 2) x t + α * dx2 (fun a b ↦ U a b ^ 2 * R a b ^ 2) x t =
         -(R x t ^ 2 / ρ) *
           ((G / R₀) * deriv φ (R x t / R₀) * dx2 R x t -
             T * dx2 R x t * dxx2 R x t - T * R x t * dxxx2 R x t) +
           2 * ν * psiDeriv1 * U x t)) := by
    intro x t hR_pos h1 h2 h3 h4
    have hR0 : R x t ≠ 0 := hR_pos.ne'
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hA_dt : dt2 (fun a b ↦ Real.pi * R a b ^ 2) x t =
        Real.pi * dt2 (fun a b ↦ R a b ^ 2) x t := by
      rw [dt2_apply, dt2_apply]; exact deriv_const_mul Real.pi h1
    have hQ_dx : dx2 (fun a b ↦ U a b * (Real.pi * R a b ^ 2)) x t =
        Real.pi * dx2 (fun a b ↦ U a b * R a b ^ 2) x t := by
      have hfun : (fun s ↦ U s t * (Real.pi * R s t ^ 2)) =
          fun s ↦ Real.pi * (U s t * R s t ^ 2) := by ext s; ring
      rw [dx2_apply, hfun, dx2_apply]; exact deriv_const_mul Real.pi h3
    have hQ_dt : dt2 (fun a b ↦ U a b * (Real.pi * R a b ^ 2)) x t =
        Real.pi * dt2 (fun a b ↦ U a b * R a b ^ 2) x t := by
      have hfun : (fun s ↦ U x s * (Real.pi * R x s ^ 2)) =
          fun s ↦ Real.pi * (U x s * R x s ^ 2) := by ext s; ring
      rw [dt2_apply, hfun, dt2_apply]; exact deriv_const_mul Real.pi h2
    have hUQ_dx : dx2 (fun a b ↦ U a b * (U a b * (Real.pi * R a b ^ 2))) x t =
        Real.pi * dx2 (fun a b ↦ U a b ^ 2 * R a b ^ 2) x t := by
      have hfun : (fun s ↦ U s t * (U s t * (Real.pi * R s t ^ 2))) =
          fun s ↦ Real.pi * (U s t ^ 2 * R s t ^ 2) := by ext s; ring
      rw [dx2_apply, hfun, dx2_apply]; exact deriv_const_mul Real.pi h4
    have hA_ne : Real.pi * R x t ^ 2 ≠ 0 := mul_ne_zero hpi (pow_ne_zero 2 hR0)
    have hQ_div : U x t * (Real.pi * R x t ^ 2) / (Real.pi * R x t ^ 2) = U x t :=
      mul_div_cancel_right₀ (U x t) hA_ne
    rw [hA_dt, hQ_dx, hQ_dt, hUQ_dx, hQ_div]
    have h_lhs1 : Real.pi * dt2 (fun a b ↦ R a b ^ 2) x t +
        Real.pi * dx2 (fun a b ↦ U a b * R a b ^ 2) x t =
        Real.pi * (dt2 (fun a b ↦ R a b ^ 2) x t + dx2 (fun a b ↦ U a b * R a b ^ 2) x t) := by ring
    have h_lhs2 : Real.pi * dt2 (fun a b ↦ U a b * R a b ^ 2) x t +
        α * (Real.pi * dx2 (fun a b ↦ U a b ^ 2 * R a b ^ 2) x t) =
        Real.pi * (dt2 (fun a b ↦ U a b * R a b ^ 2) x t +
          α * dx2 (fun a b ↦ U a b ^ 2 * R a b ^ 2) x t) := by ring
    have h_rhs2 : -(1 / ρ) * (Real.pi * R x t ^ 2) *
          ((G / R₀) * deriv φ (R x t / R₀) * dx2 R x t -
            T * dx2 R x t * dxx2 R x t - T * R x t * dxxx2 R x t) +
          2 * Real.pi * ν * psiDeriv1 * U x t =
        Real.pi * (-(R x t ^ 2 / ρ) *
          ((G / R₀) * deriv φ (R x t / R₀) * dx2 R x t -
            T * dx2 R x t * dxx2 R x t - T * R x t * dxxx2 R x t) +
          2 * ν * psiDeriv1 * U x t) := by ring
    rw [h_lhs1, h_lhs2, h_rhs2]
    exact and_congr (mul_eq_zero_iff_left hpi) (mul_left_cancel_iff_of_pos Real.pi_pos)
  rw [SatisfiesAreaFluxFlowSystem_def, SatisfiesDimAveragedFlowSystem_def]
  constructor
  · rintro ⟨hρ, hR₀, hA⟩
    refine ⟨hρ, hR₀, fun x t hxt ↦ ?_⟩
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, eq1, eq2⟩ := hA x t hxt
    obtain ⟨eq1', eq2'⟩ := (h_pt x t g1 g2 g4 g3 g5).mp ⟨eq1, eq2⟩
    exact ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, eq1', eq2'⟩
  · rintro ⟨hρ, hR₀, hD⟩
    refine ⟨hρ, hR₀, fun x t hxt ↦ ?_⟩
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, eq1, eq2⟩ := hD x t hxt
    obtain ⟨eq1', eq2'⟩ := (h_pt x t g1 g2 g4 g3 g5).mpr ⟨eq1, eq2⟩
    exact ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, eq1', eq2'⟩

/-! ### 3. Valve Boundary Conditions and Wall Shear-Stress Equivalence (Section 2.5) -/

/-- Pressure-triggered lymphangion valve boundary radius `R_- + (R_+ - R_-) * f(Δp - P)`. -/
def valveRadiusP (R_minus R_plus : ℝ) (f : ℝ → ℝ) (dp P : ℝ) : ℝ :=
  R_minus + (R_plus - R_minus) * f (dp - P)

/-- Calcium-triggered lymphangion valve boundary radius `R_- + (R_+ - R_-) * (1 - f(C - C₀))`. -/
def valveRadiusC (R_minus R_plus : ℝ) (f : ℝ → ℝ) (C C₀ : ℝ) : ℝ :=
  R_minus + (R_plus - R_minus) * (1 - f (C - C₀))

/-- Poiseuille wall shear stress `σ = -R * Δp / (2 * L)`. -/
def poiseuilleWallShearStress (R dp L : ℝ) : ℝ := -(R * dp / (2 * L))

@[simp, grind =]
theorem valveRadiusP_apply (R_minus R_plus : ℝ) (f : ℝ → ℝ) (dp P : ℝ) :
    valveRadiusP R_minus R_plus f dp P = R_minus + (R_plus - R_minus) * f (dp - P) := rfl

@[simp, grind =]
theorem valveRadiusC_apply (R_minus R_plus : ℝ) (f : ℝ → ℝ) (C C₀ : ℝ) :
    valveRadiusC R_minus R_plus f C C₀ = R_minus + (R_plus - R_minus) * (1 - f (C - C₀)) := rfl

@[simp, grind =]
theorem poiseuilleWallShearStress_apply (R dp L : ℝ) :
    poiseuilleWallShearStress R dp L = -(R * dp / (2 * L)) := rfl

/-- Valve radius bounds `R_- ≤ valveRadiusP ≤ R_+` when `R_- ≤ R_+` and `0 ≤ f(Δp - P) ≤ 1`. -/
theorem valveRadiusP_bounds {R_minus R_plus dp P : ℝ} {f : ℝ → ℝ}
    (hR : R_minus ≤ R_plus) (hf0 : 0 ≤ f (dp - P)) (hf1 : f (dp - P) ≤ 1) :
    R_minus ≤ valveRadiusP R_minus R_plus f dp P ∧
      valveRadiusP R_minus R_plus f dp P ≤ R_plus := by
  rw [valveRadiusP_apply]
  have hdiff : 0 ≤ R_plus - R_minus := sub_nonneg.mpr hR
  exact ⟨by linarith [mul_nonneg hdiff hf0], by linarith [mul_le_of_le_one_right hdiff hf1]⟩

/-- Valve radius bounds `R_- ≤ valveRadiusC ≤ R_+` when `R_- ≤ R_+` and `0 ≤ f(C - C₀) ≤ 1`. -/
theorem valveRadiusC_bounds {R_minus R_plus C C₀ : ℝ} {f : ℝ → ℝ}
    (hR : R_minus ≤ R_plus) (hf0 : 0 ≤ f (C - C₀)) (hf1 : f (C - C₀) ≤ 1) :
    R_minus ≤ valveRadiusC R_minus R_plus f C C₀ ∧
      valveRadiusC R_minus R_plus f C C₀ ≤ R_plus := by
  rw [valveRadiusC_apply]
  have hdiff : 0 ≤ R_plus - R_minus := sub_nonneg.mpr hR
  exact ⟨by linarith [mul_nonneg hdiff (sub_nonneg.mpr hf1)],
    by linarith [mul_le_of_le_one_right hdiff (sub_le_self 1 hf0)]⟩

/-- Poiseuille wall shear stress equals `-u_r|_{r=R}` for linear pressure gradient
`p_x = Δp / L` when `R ≠ 0` and `L ≠ 0`. -/
theorem poiseuilleWallShearStress_eq_neg_wall_deriv {R dp L : ℝ} (hR : R ≠ 0) (hL : L ≠ 0) :
    poiseuilleWallShearStress R dp L = -deriv (poiseuilleAxialVel (dp / L) R) R := by
  rw [poiseuilleWallShearStress_apply, (poiseuilleAxialVel_hasDerivAt (dp / L) hR R).deriv]
  field_simp [hL]

/-- Inversion of the Poiseuille wall shear-stress relation `σ = -R * Δp / (2 * L)`: when `R ≠ 0`
and `L ≠ 0`, the pressure drop equals `Δp = -2 * L * σ / R`. -/
theorem dp_eq_of_poiseuilleWallShearStress {R dp L σ : ℝ} (hR : R ≠ 0) (hL : L ≠ 0)
    (hσ : σ = poiseuilleWallShearStress R dp L) :
    dp = -(2 * L * σ / R) := by
  rw [poiseuilleWallShearStress_apply] at hσ
  field_simp [hR, hL] at hσ ⊢
  linarith

/-- Substituting `σ = -R * Δp / (2 * L)` expresses the pressure-triggered valve radius
`valveRadiusP` identically in terms of wall shear stress `σ` (`R ≠ 0`, `L ≠ 0`). -/
theorem valveRadiusP_eq_of_wallShearStress {R_minus R_plus R dp L P σ : ℝ} {f : ℝ → ℝ}
    (hR : R ≠ 0) (hL : L ≠ 0) (hσ : σ = poiseuilleWallShearStress R dp L) :
    valveRadiusP R_minus R_plus f dp P =
      valveRadiusP R_minus R_plus f (-(2 * L * σ / R)) P := by
  rw [dp_eq_of_poiseuilleWallShearStress hR hL hσ]

/-- Equivalence between pressure-drop opening threshold `P < Δp` and Poiseuille wall shear-stress
threshold `σ < -R * P / (2 * L)` when `0 < R` and `0 < L`. -/
theorem valveRadiusP_lt_iff_wallShearStress {R dp L P σ : ℝ}
    (hR : 0 < R) (hL : 0 < L) (hσ : σ = poiseuilleWallShearStress R dp L) :
    P < dp ↔ σ < -(R * P / (2 * L)) := by
  rw [hσ, poiseuilleWallShearStress_apply]
  have hRL : 0 < 2 * L := by positivity
  constructor <;> intro h
  · rw [neg_lt_neg_iff]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left h hR) hRL
  · rw [neg_lt_neg_iff] at h
    have hmul := (div_lt_div_iff_of_pos_right hRL).mp h
    exact (mul_lt_mul_iff_of_pos_left hR).mp hmul

/-- Monotonicity of `valveRadiusP` in the pressure difference `dp` when `R_- ≤ R_+` and
`Monotone f`. -/
theorem valveRadiusP_mono_dp {R_minus R_plus P dp₁ dp₂ : ℝ} {f : ℝ → ℝ}
    (hR : R_minus ≤ R_plus) (hf : Monotone f) (hdp : dp₁ ≤ dp₂) :
    valveRadiusP R_minus R_plus f dp₁ P ≤ valveRadiusP R_minus R_plus f dp₂ P := by
  rw [valveRadiusP_apply, valveRadiusP_apply]
  exact add_le_add_right
    (mul_le_mul_of_nonneg_left (hf (sub_le_sub_right hdp P)) (sub_nonneg.mpr hR)) R_minus

/-- Antitonicity of `valveRadiusC` in calcium concentration `C` when `R_- ≤ R_+` and
`Monotone f`. -/
theorem valveRadiusC_anti_C {R_minus R_plus C₀ C₁ C₂ : ℝ} {f : ℝ → ℝ}
    (hR : R_minus ≤ R_plus) (hf : Monotone f) (hC : C₁ ≤ C₂) :
    valveRadiusC R_minus R_plus f C₂ C₀ ≤ valveRadiusC R_minus R_plus f C₁ C₀ := by
  rw [valveRadiusC_apply, valveRadiusC_apply]
  exact add_le_add_right
    (mul_le_mul_of_nonneg_left (sub_le_sub_left (hf (sub_le_sub_right hC C₀)) 1)
      (sub_nonneg.mpr hR)) R_minus

/-- Exact modeling equivalence between the pressure-triggered valve law `valveRadiusP` and the
calcium-triggered valve law `valveRadiusC` linked through wall shear stress `σ = -R * Δp / (2 * L)`
whenever `f(-(2 * L * σ / R) - P) = 1 - g(C - C₀)`. -/
theorem valveRadiusP_eq_valveRadiusC_of_shear_calcium_relation
    {R_minus R_plus R dp L P σ C C₀ : ℝ} {f g : ℝ → ℝ}
    (hR : R ≠ 0) (hL : L ≠ 0) (hσ : σ = poiseuilleWallShearStress R dp L)
    (h_link : f (-(2 * L * σ / R) - P) = 1 - g (C - C₀)) :
    valveRadiusP R_minus R_plus f dp P = valveRadiusC R_minus R_plus g C C₀ := by
  rw [valveRadiusP_eq_of_wallShearStress hR hL hσ, valveRadiusP_apply, valveRadiusC_apply, h_link]

/-! ### 4. Concrete Collecting-Lymphatic Parameter Scales and Exact Flow Benchmarks -/

/-- Typical physical scale benchmark for a collecting lymphatic vessel (SI units):
`R₀ = 60 μm`, `L = 3 mm`, `V_x = 0.5 cm/s`, `ρ = 998 kg/m^3`, `ν = 10^-3 / 998 m^2/s`. -/
def lymphaticScaleBenchmark : (ℝ × ℝ × ℝ × ℝ × ℝ) :=
  (6e-5, 3e-3, 5e-3, 998, 1e-3 / 998)

/-- The collecting lymphatic benchmark has aspect ratio `ε = 0.02` and Reynolds number
`Re = 14.97 ∈ [0.045, 16]`. -/
theorem lymphaticScaleBenchmark_numbers :
    aspectRatio 6e-5 3e-3 = 0.02 ∧
      reynoldsNumber 3e-3 5e-3 (1e-3 / 998) = 14.97 ∧
      radialReynoldsNumber 6e-5 5e-3 (1e-3 / 998) = 0.2994 := by
  norm_num [aspectRatio_apply, reynoldsNumber_apply, radialReynoldsNumber_apply]

/-- Dimensionless lymphatic wall elasticity and tension parameters `τ = 32.7`,
`σ = 3.48e-3`, `Ca = 2.21e-5` correspond to positive dimensional stretching modulus `G > 0`
and tube tension `T > 0`. -/
theorem lymphaticDimensionlessRegime_inhabited :
    (∃ G T : ℝ, 0 < G ∧ 0 < T ∧
      tubeNumber 6e-5 3e-3 5e-3 (1e-3 / 998) G 998 = 32.7 ∧
      scaledTension 6e-5 3e-3 998 (1e-3 / 998) 5e-3 T = 3.48e-3) ∧
    (∃ T_ca : ℝ, 0 < T_ca ∧
      capillaryNumber 998 (1e-3 / 998) 5e-3 T_ca 3e-3 = 2.21e-5) := by
  refine ⟨⟨32.7 * pressureScale 998 5e-3 6e-5 3e-3 (1e-3 / 998),
      3.48e-3 * 998 * (1e-3 / 998) * 5e-3 * (3e-3 : ℝ) ^ 3 / (6e-5 : ℝ) ^ 4,
      ?_, ?_, ?_, ?_⟩,
    ⟨998 * (1e-3 / 998) * 5e-3 / (2.21e-5 * 3e-3), by norm_num, ?_⟩⟩
  · rw [pressureScale_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  · norm_num
  · rw [tubeNumber_eq_div_pressureScale
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    have hP : pressureScale 998 5e-3 6e-5 3e-3 (1e-3 / 998) ≠ 0 := by
      rw [pressureScale_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
      norm_num
    field_simp
  · rw [scaledTension_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    field_simp
  · rw [capillaryNumber_apply]; norm_num

/-- Exact steady Poiseuille solution of the full nonlinear scaled cylindrical Navier–Stokes
equations for arbitrary `ε, Re, R₀ > 0` and axial pressure gradient `px`. -/
theorem poiseuille_satisfiesScaledCylindricalNS {ε Re R₀ : ℝ} (hR₀ : 0 < R₀) (px p_in : ℝ) :
    SatisfiesScaledCylindricalNS ε Re Set.univ
      (fun _ _ r ↦ poiseuilleAxialVel px R₀ r)
      (fun _ _ _ ↦ 0)
      (fun x _ _ ↦ p_in + px * x)
      (fun _ _ ↦ R₀) ∧
    SatisfiesWallNoSlip Set.univ
      (fun _ _ r ↦ poiseuilleAxialVel px R₀ r) (fun _ _ _ ↦ 0) (fun _ _ ↦ R₀) ∧
    SatisfiesCenterlineSymmetry Set.univ (fun _ _ r ↦ poiseuilleAxialVel px R₀ r) := by
  rw [SatisfiesScaledCylindricalNS_def, SatisfiesWallNoSlip_def, SatisfiesCenterlineSymmetry_def]
  refine ⟨⟨fun _ _ _ ↦ hR₀, ?_⟩, fun _ _ _ ↦ ⟨poiseuilleAxialVel_wall px hR₀.ne', rfl⟩,
    fun x t _ ↦ ⟨(poiseuilleAxialVel_hasDerivAt px hR₀.ne' 0).differentiableAt,
      by rw [dr_apply]; exact poiseuilleAxialVel_centerline px R₀⟩⟩
  intro x t _ r hr0 _
  have h_dru : dr (fun _ _ r ↦ poiseuilleAxialVel px R₀ r) x t r = px * r / 2 := by
    rw [dr_apply, (poiseuilleAxialVel_hasDerivAt px hR₀.ne' r).deriv]
  have h_dxu_fn : dx (fun _ _ r ↦ poiseuilleAxialVel px R₀ r) = fun _ _ _ ↦ 0 := by
    ext a b c; rw [dx_apply, deriv_const]
  have h_dru_fn : dr (fun _ _ r ↦ poiseuilleAxialVel px R₀ r) x t = fun s ↦ px * s / 2 := by
    ext s; rw [dr_apply, (poiseuilleAxialVel_hasDerivAt px hR₀.ne' s).deriv]
  have h_drv_fn : dr (fun _ _ (_ : ℝ) ↦ (0 : ℝ)) x t = fun _ ↦ 0 := by
    ext s; rw [dr_apply, deriv_const]
  have h_dxv_fn : dx (fun _ _ (_ : ℝ) ↦ (0 : ℝ)) = fun _ _ _ ↦ 0 := by
    ext a b c; rw [dx_apply, deriv_const]
  have h_dxp : dx (fun x _ _ ↦ p_in + px * x) x t r = px := by
    rw [dx_apply]
    exact (by simpa using (hasDerivAt_const x p_in).fun_add ((hasDerivAt_id x).const_mul px) :
      HasDerivAt (fun s : ℝ ↦ p_in + px * s) px x).deriv
  have h_lap : (1 / r) * deriv (fun s ↦ s * dr (fun _ _ r ↦ poiseuilleAxialVel px R₀ r) x t s) r =
      px := poiseuilleAxialVel_solves_ode px hR₀.ne' hr0.ne'
  have h0 : (fun _ : ℝ ↦ (0 : ℝ)) = Function.const ℝ 0 := rfl
  refine ⟨differentiableAt_const _, differentiableAt_const _, ?_, ?_, ?_, ?_,
    differentiableAt_const _, differentiableAt_const _, ?_, differentiableAt_const _, ?_,
    ?_, ?_, differentiableAt_const _, ?_, ?_, ?_⟩
  · rw [h_dxu_fn]; exact differentiableAt_const _
  · exact (poiseuilleAxialVel_hasDerivAt px hR₀.ne' r).differentiableAt
  · rw [h_dru_fn]; exact (differentiableAt_id.const_mul px).div_const 2
  · rw [h_dru_fn]; exact differentiableAt_id.mul ((differentiableAt_id.const_mul px).div_const 2)
  · rw [h_dxv_fn]; exact differentiableAt_const _
  · rw [h_drv_fn]; exact differentiableAt_const _
  · simp
  · exact ((hasDerivAt_const x p_in).fun_add ((hasDerivAt_id x).const_mul px)).differentiableAt
  · rw [h_dxp, h_lap, dxx_apply, h_dxu_fn, dt_apply, deriv_const, dx_apply, deriv_const, h_dru]
    dsimp only; ring
  · simp [dt_apply, dx_apply, dr_apply, dxx_apply, drr_apply, h0]
  · simp [dx_apply]

/-- Unsteady, spatially non-uniform moving-boundary witness `R(x, t) = 2 + x + t` (`R_t = 1 ≠ 0`,
`R_x = 1 ≠ 0`) on `{(x, t) | 0 < x ∧ 0 < t}` satisfying cylindrical continuity, axial wall
no-slip, centerline symmetry, and the moving-wall kinematic boundary condition. -/
theorem movingBoundary_benchmark :
    let Ω : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 < q.1 ∧ 0 < q.2}
    let R : ℝ → ℝ → ℝ := fun x t ↦ 2 + x + t
    let u : ℝ → ℝ → ℝ → ℝ := fun x t r ↦ -2 * (1 - (r / R x t) ^ 2)
    let v : ℝ → ℝ → ℝ → ℝ := fun x t r ↦ (r / R x t) ^ 3
    (∀ x t, (x, t) ∈ Ω → ∀ r, 0 < r → r < R x t →
      dx u x t r + (1 / r) * deriv (fun s ↦ s * v x t s) r = 0) ∧
    SatisfiesAxialWallNoSlip Ω u R ∧
    SatisfiesCenterlineSymmetry Ω u ∧
    SatisfiesKinematicBC Ω u v R := by
  intro Ω R u v
  rw [SatisfiesAxialWallNoSlip_def, SatisfiesCenterlineSymmetry_def, SatisfiesKinematicBC_def]
  have hR_pos : ∀ x t, (x, t) ∈ Ω → 0 < R x t := fun x t hxt ↦ by dsimp [R]; linarith [hxt.1, hxt.2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x t hxt r _ _
    have hR0 : R x t ≠ 0 := (hR_pos x t hxt).ne'
    have hRx : HasDerivAt (fun s ↦ R s t) 1 x := by
      have h1 : HasDerivAt (fun s : ℝ ↦ 2 + s + t) (0 + 1 + 0) x :=
        ((hasDerivAt_const x (2 : ℝ)).fun_add (hasDerivAt_id x)).fun_add (hasDerivAt_const x t)
      convert h1 using 1; ring
    have h_dxu : dx u x t r = -4 * r ^ 2 / R x t ^ 3 := by
      rw [dx_apply]
      have hdiv : HasDerivAt (fun s ↦ r / R s t) (-r * 1 / R x t ^ 2) x := by
        simpa using (hasDerivAt_const x r).fun_div hRx hR0
      have hu_d := ((hasDerivAt_const x (1 : ℝ)).fun_sub (hdiv.fun_pow 2)).const_mul (-2 : ℝ)
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one] at hu_d
      rw [hu_d.deriv]; field_simp; ring
    have h_rv : (1 / r) * deriv (fun s ↦ s * v x t s) r = 4 * r ^ 2 / R x t ^ 3 := by
      have hfun : (fun s ↦ s * v x t s) = fun s ↦ s ^ 4 / R x t ^ 3 := by
        ext s; dsimp [v]; rw [div_pow]; ring
      rw [hfun, (by simpa using (hasDerivAt_pow 4 r).div_const (R x t ^ 3) :
        HasDerivAt (fun s : ℝ ↦ s ^ 4 / R x t ^ 3) ((4 * r ^ 3) / R x t ^ 3) r).deriv]; field_simp
    rw [h_dxu, h_rv]; ring
  · intro x t hxt; dsimp [u]; rw [div_self (hR_pos x t hxt).ne', one_pow, sub_self, mul_zero]
  · intro x t hxt; rw [dr_apply]
    have hfun : u x t = fun s ↦ -2 + (2 / R x t ^ 2) * s ^ 2 := by
      ext s; dsimp [u]; have hR0 := (hR_pos x t hxt).ne'; field_simp; ring
    have hu_d : HasDerivAt (fun s ↦ -2 + (2 / R x t ^ 2) * s ^ 2)
        ((2 / R x t ^ 2) * (2 * 0)) 0 := by
      simpa using ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (2 / R x t ^ 2)).const_add (-2 : ℝ)
    rw [hfun]
    exact ⟨hu_d.differentiableAt, by rw [hu_d.deriv]; ring⟩
  · intro x t hxt
    have hR0 : R x t ≠ 0 := (hR_pos x t hxt).ne'
    have h_dt_has : HasDerivAt (fun s ↦ R x s) 1 t := by
      simpa using (hasDerivAt_const t (2 + x)).fun_add (hasDerivAt_id t)
    have h_dx_has : HasDerivAt (fun s ↦ R s t) 1 x := by
      have h1 : HasDerivAt (fun s : ℝ ↦ 2 + s + t) (0 + 1 + 0) x :=
        ((hasDerivAt_const x (2 : ℝ)).fun_add (hasDerivAt_id x)).fun_add (hasDerivAt_const x t)
      convert h1 using 1; ring
    have h_dt : dt2 R x t = 1 := by rw [dt2_apply, h_dt_has.deriv]
    have huR : u x t (R x t) = 0 := by dsimp [u]; rw [div_self hR0, one_pow, sub_self, mul_zero]
    have hvR : v x t (R x t) = 1 := by dsimp [v]; rw [div_self hR0, one_pow]
    refine ⟨h_dt_has.differentiableAt, h_dx_has.differentiableAt, ?_⟩
    rw [h_dt, huR, hvR, zero_mul, add_zero]

end Papers.arxiv_2603_00779

end
